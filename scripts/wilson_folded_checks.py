#!/usr/bin/env python3
"""Finite checks for the reversible likelihood and folded ring estimates."""
from pathlib import Path
from random import Random
from itertools import combinations_with_replacement, product
from flint import fmpq as Q, fmpq_mat as Mat, arb, ctx
import argparse
import json

OUT = Path(__file__).resolve().parents[1]/'data/wilson_folded_checks.json'
if not __debug__:
    raise RuntimeError('assertions required')


def tr(K):
    return sum(K[i,i] for i in range(K.nrows()))


def tv(U,V):
    return sum(abs(x-y) for x,y in zip(U.entries(),V.entries()))/2


def compose(U,V):
    n=U.nrows()
    W=Mat(n,n)
    for i in range(n):
        s=sum(V[i,j] for j in range(n))
        for j in range(n):
            W[i,j]=V[i,j]/s
    return U*W


def centered(U):
    I=range(U.nrows())
    assert U==U.transpose() and sum(U.entries())==1
    w=[sum(U[i,j] for j in I) for i in I]
    C=Mat([[U[i,j]-w[i]*w[j] for j in I] for i in I])
    return w,C


def approx_equal(x,y):
    assert arb(x-y).contains(0) and abs(arb(x-y))<arb('1e-55')


def positive(x):
    # Covers rational zeros appearing in perfectly symmetric examples.
    assert x>=0 or (arb(x).contains(0) and abs(arb(x))<arb('1e-55'))


def likelihood(U,out):
    w,C=centered(U)
    n=len(w)
    I=range(n)
    T=compose(U,U)
    de=tv(U,T)
    cov=Q(0)
    for bits in product((-1,1),repeat=n):
        X=Mat([bits])
        a=(X*C*X.transpose())[0,0]
        assert a>=0
        cov=max(cov,a)
        out['decisions']+=1
    k=[[U[i,j]/(w[i]*w[j]) for j in I] for i in I]
    mass=Q(0)
    for median,i,j in sorted((k[i][j],i,j) for i in I for j in I):
        mass+=U[i,j]
        if mass>=Q(1,2):
            break
    def clip(t):
        v=arb(t/median).log()
        if v>1: return arb(1)
        if v< -1: return arb(-1)
        assert abs(v)<1
        return v
    L=[[clip(k[i][j]) for j in I] for i in I]
    drift=sq=loss=swap=arb(0)
    for i,j,l in product(I,repeat=3):
        a,c=k[i][j],k[i][l]
        p=arb(U[i,j]*U[j,l]/w[j])
        diff=L[i][j]-L[i][l]
        drift+=p*diff
        sq+=p*diff*diff
        loss+=p*(1-c/a)*diff/2
        swap+=p*max(0,1-c/a)
        out['triples']+=1
    approx_equal(drift,loss)
    positive(loss-sq/5)
    positive(2*de-loss)
    positive(3*cov+180*de-sum(U[i,j]*L[i][j]**2 for i,j in product(I,repeat=2)))
    row_tv=sum(U[j,l]*sum(w[i]*abs(k[i][j]-k[i][l]) for i in I)/2
               for j,l in product(I,repeat=2))
    approx_equal(swap,arb(row_tv))
    positive(2*arb(3*cov+181*de).sqrt()-swap)
    v=[[arb(k[i][j]).sqrt() for j in I] for i in I]
    affinity=sum(w[i]*w[j]*v[i][j] for i,j in product(I,repeat=2))
    norm=sum(w[j]*sum(w[i]*v[i][j] for i in I)**2 for j in I)
    inner=arb(0)
    for i,j in product(I,repeat=2):
        dot=sum(w[l]*v[i][l]*v[j][l] for l in I)
        inner+=C[i,j]*dot
    positive(affinity-norm)
    positive(arb.pi()*cov/2-inner)
    positive(2*arb(3*cov+181*de).sqrt()+arb.pi()*cov/2-(1-affinity))
    out['chains']+=1
    return cov,de,affinity


def joint(K,n,indices):
    I=range(K.nrows())
    a,b,c,d=indices
    assert 0<=a<b<c<d<8
    A,B,C,D=[K**(h*n//8) for h in (b-a,c-b,d-c,8+a-d)]
    z=tr(K**n)
    pairs=list(product(I,repeat=2))
    return Mat([[A[i,j]*B[j,k]*C[k,l]*D[l,i]/z for j,k in pairs]
                for i,l in pairs])


def quotient(U,N):
    pairs=list(product(range(N),repeat=2))
    ids={p:i for i,p in enumerate(combinations_with_replacement(range(N),2))}
    m=len(ids)
    A=Mat(m,m)
    idx=[ids[tuple(sorted(p))] for p in pairs]
    for i,j in product(range(N*N),repeat=2):
        A[idx[i],idx[j]]+=U[i,j]
    return A

def ring(K,n,out):
    N=K.nrows()
    U=joint(K,n,(0,2,4,6))
    AB,BC,AC=[joint(K,n,ix) for ix in [(0,1,6,7),(1,2,5,6),(0,2,5,7)]]
    assert compose(AB,BC)==AC
    Q2=compose(U,U)
    E=max(tv(U,A) for A in (AB,BC,AC))
    assert tv(U,Q2)<=4*E
    R=quotient(U,N)
    assert quotient(Q2,N)==compose(R,R)
    D,de,aff=likelihood(R,out)
    assert de<=tv(U,Q2)
    # Each transfer here is stochastic, so its Perron eigenvalue is one.
    Z=arb(tr(K**n))
    Y=Z.log()
    # Monotonicity controls the whole deviation from the left endpoint.
    y0,y1=[arb(tr(K**(n*i//4))).log() for i in (1,7)]
    # A sufficient upper bound on the departure from constant y0.
    eta=y0-y1
    assert eta>0 and E<24*eta.sqrt()
    def two(lag):
        A,B=K**lag,K**(n-lag)
        return Mat([[A[i,j]*B[i,j]/tr(K**n) for j in range(N)] for i in range(N)])
    gap=tv(two(n//4),two(n//2))/2
    assert gap<24*eta.sqrt()
    assert aff<1/Z.sqrt()+(2*arb(gap)).sqrt()+arb('1e-54')
    if eta<1:
        assert 1-1/Z.sqrt()<4*arb(D).sqrt()+2*D+300*eta.sqrt().sqrt()
        out['affine_tests']+=1
    out['folds']+=1


def main():
    p=argparse.ArgumentParser()
    p.add_argument('--write',action='store_true')
    args=p.parse_args()
    rng=Random(271717)
    ctx.prec=384
    out=dict(chains=0,decisions=0,folds=0,affine_tests=0,triples=0)
    for N in (2,3,4,5,6,7):
        I=range(N)
        for scale in (1,40,10**9,10**21):
            M=Mat([[rng.randint(1,8) for _ in I] for _ in I])
            V=M*M.transpose()
            for i in I:
                V[i,i]+=scale*(1+i)
            likelihood(V/sum(V.entries()),out)
            if N>4:
                continue
            U=M+M.transpose()
            s=2*scale*max(sum(U[i,j] for j in I) for i in I)
            K=Mat([[U[i,j] if i!=j else s-sum(U[i,l] for l in I if i!=l)
                    for j in I] for i in I])/s
            for n in (16,32):
                ring(K,n,out)
    body=json.dumps(out,sort_keys=True,indent=2)+'\n'
    if args.write:
        OUT.write_text(body)
    assert body==OUT.read_text()
    print(body)


if __name__=='__main__':
    main()
