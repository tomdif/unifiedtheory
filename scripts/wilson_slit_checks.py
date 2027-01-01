#!/usr/bin/env python3
"""Finite cut-pair checks and interval arithmetic for the fixed thresholds."""
import argparse
from pathlib import Path
from itertools import product, combinations_with_replacement
from flint import fmpq as Q, fmpq_mat as Mat, arb, ctx
from random import Random
import json

OUT = Path(__file__).resolve().parents[1]/'data/wilson_slit_checks.json'
if not __debug__:
    raise RuntimeError("Assertions required")


def trace(K):
    return sum(K[i,i] for i in range(K.nrows()))


def sign(K,n,g,out):
    # K has Perron eigenvalue 1 since it is symmetric stochastic.
    N = K.nrows()
    d = range(N)
    U,V=K**g,K**(n-g)
    A=K**n
    Z=trace(A)
    w = [A[i,i]/Z for i in d]
    def cov(f):
        return sum(f[i]*f[j]*(U[i,j]*V[i,j]/Z-w[i]*w[j]) for i,j in product(d,repeat=2))
    S = max(cov(v) for v in product((-1,1),repeat=N))
    lower = 1-Q(1)/Z-(1-arb(Z/trace(V))).sqrt()
    smooth = 1-Q(1)/Z-(2*Q(g,n)*arb(trace(K**(n//2))).log()).sqrt()
    assert S>lower and lower>smooth
    gauss=arb(0)
    for i,j in product(d,repeat=2):
        u=arb(U[i,j]*V[i,j]/Z)
        if i==j:
            phi=arb(1)
        else:
            R=V[i,j]/arb(V[i,i]*V[j,j]).sqrt()
            assert R>0 and R<1
            phi=2*R.asin()/arb.pi()
            assert 1-(1-R).sqrt()<phi and phi<R
        gauss+=(u-w[i]*w[j])*phi
    assert gauss>lower and gauss<S
    out['gaussian_signs'] += 1
    out['sign_vectors'] += 2**N
    return S


def opposite(K,n,l,out):
    d=range(K.nrows())
    pairs=list(combinations_with_replacement(d,2))
    p=len(pairs)
    P={x:i for i,x in enumerate(pairs)}
    C=Mat(p,p)
    w=[Q(0)]*p
    U=K**l
    V=K**(n//2-l)
    z=trace(K**n)
    for a,b,c,e in product(d,repeat=4):
        q=U[a,b]*V[b,c]*U[c,e]*V[e,a]/z
        i=P[tuple(sorted((a,b)))]
        j=P[tuple(sorted((c,e)))]
        C[i,j]+=q
        w[i]+=q
    assert C==C.transpose() and sum(w)==1
    for i,j in product(range(p),repeat=2):
        C[i,j]-=w[i]*w[j]
    assert all(sum(C[i,j] for i in range(p))==0 for j in range(p))
    def quadratic(f):
        x=Mat([f])
        return (x*C*x.transpose())[0,0]
    D=Q(0)
    for f in product((0,1),repeat=p):
        # Positivity of the form justifies maximizing at sign vectors.
        a=quadratic(f)
        assert a>=0 and quadratic([2*x-1 for x in f])==4*a
        D=max(D,4*a)
        out['symmetric_events']+=1
    return D


def matrices(n,rng):
    d=range(n)
    for k in (1,9,100000):
        U=Mat([[rng.randrange(1,8) for j in d] for i in d])
        W=U+U.transpose()
        s=k*2*max(sum(W[i,j] for j in d) for i in d)
        # Strictly diagonally dominant, hence positive definite.
        yield Mat([[W[i,j] if i!=j else s-sum(W[i,l] for l in d if i!=l)
                    for j in d] for i in d])/s


def constants(precision,out):
    ctx.prec=precision
    delta=arb('1e-18')
    e=arb('0.005')
    root=(21*delta/e).sqrt()
    cap=arb(1024)*arb(65).sqrt()
    assert cap<8256 and root<arb('0.00000007')
    assert 2*cap*root<arb('0.0012')
    assert (1/e).log()<arb('5.3')
    assert arb('5.302')/arb('0.998')<6
    assert 2*cap*root*arb(7).sqrt()<arb('.004')
    assert (e/(4*delta)).log()>30
    assert (29/(8256*arb(7).sqrt())).tanh()>arb('.001')
    u=arb('2.1e-11')
    assert 2*u*(57-u.log()) < arb('1e-7')
    assert arb('-0.0000016').exp()>arb('.9369')
    assert 4800000*delta.sqrt()<arb('0.00481')
    assert 4800000*arb('4e-15').sqrt()<arb('0.31')
    out['precision_bits'].append(precision)


def main():
    p=argparse.ArgumentParser()
    p.add_argument('--write',action='store_true')
    args=p.parse_args()
    out = dict(gaussian_signs=0,sign_vectors=0,symmetric_events=0,
               strict_inclusions=0,cut_geometries=0,precision_bits=[])
    rng=Random(271701)
    ctx.prec=400
    for n in (2,3,4):
        for K in matrices(n,rng):
            for length in (16,32):
                short=opposite(K,length,length//4,out)
                for g in (2,length//4):
                    S=sign(K,length,g,out)
                    long=opposite(K,length,length//2-g,out)
                    assert 2*long>=S and long>=short
                    out['strict_inclusions']+=int(long>short)
                    out['cut_geometries']+=1
    for prec in (128,256,384):
        constants(prec,out)
    body=json.dumps(out,sort_keys=True,indent=2)+'\n'
    if args.write:
        OUT.write_text(body)
    assert body==OUT.read_text()
    print(body)


if __name__=='__main__':
    main()
