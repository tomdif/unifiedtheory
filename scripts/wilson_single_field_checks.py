"""Test the four-cut mechanism on positive finite transfer matrices."""
import argparse
from collections import Counter
import json
from pathlib import Path
import numpy as np
from fractions import Fraction as Q
from itertools import product
from collections import defaultdict
from flint import arb, ctx

if not __debug__:
    raise RuntimeError("Use assertions")

OUT=Path(__file__).resolve().parents[1]/"data/wilson_single_field_checks.json"


def R(x):
    return arb(int(x.numerator))/int(x.denominator)


def entropy(P,w):
    # Information between a label and the current state. P[label,row] is joint.
    pi=P.sum(axis=1)
    return sum(R(x)*(R(x/(v*y))).log()
               for v,row in zip(pi,P) for y,x in zip(w,row) if x)


def tv(p,q):
    return sum(abs(a-b) for a,b in zip(p.flatten(),q.flatten()))/2


def laws(M,m,u,cnt):
    n=len(M)
    B=lambda k:np.linalg.matrix_power(M,k)
    U,F,T,H=map(B,[u,m-u,m,m+u])
    d=np.diag(B(2*m))
    Z=sum(d)
    words=list(product(range(n),repeat=4))
    w=np.array([Q(U[a,b]*F[b,c]*U[c,e]*F[e,a],Z)
                for a,b,c,e in words],dtype=object)
    assert sum(w)==1 and min(w)>0
    def rows(i):
        r=defaultdict(list)
        for j,v in enumerate(words):
            r[v[:i]+v[i+1:]].append(j)
        return list(r.values())
    P=[]
    for i in range(4):
        D=np.zeros((len(w),len(w)),dtype=object)
        for ls in rows(i):
            g=sum(w[ls])
            for j in ls:
                D[j,ls]=w[ls]/g
        assert np.array_equal(w@D,w)
        P.append(D)
    joint=lambda i,j:np.array([[sum(s for s,t in zip(w,words)
                                      if t[i]==a and t[j]==b)
                                for b in range(n)] for a in range(n)],dtype=object)
    opposite=joint(2,0)
    off=joint(1,2)
    assert np.array_equal(opposite,T*T/Q(Z))
    assert np.array_equal(off,F*H/Q(Z))
    # marginals for I(B;C | A,D).
    def mass(ls):
        r=defaultdict(Q)
        for z,t in zip(w,words):
            r[tuple(t[i] for i in ls)]+=z
        return r
    AD,ABD,ACD=mass([0,3]),mass([0,1,3]),mass([0,2,3])
    cost=arb(0)
    beta=Q()
    for s,(a,b,c,e) in zip(w,words):
        prod_mu=ABD[a,b,e]*ACD[a,c,e]/AD[a,e]
        h=s/prod_mu
        assert h==Q(F[b,c]*H[a,e],T[b,e]*T[a,c])
        cost+=R(s)*R(h).log()
        beta+=abs(s-prod_mu)/2
        cnt["conditional ratio identities"]+=1
    diff=entropy(off,d/Q(Z))-entropy(opposite,d/Q(Z))
    assert (cost-diff).contains(0) and abs(cost-diff)<arb("1e-30")
    assert cost>=0 and R(2*beta**2)<=cost
    for i in [0,1]:
        for j in [2,3]:
            # Expected TV error under a transposition, with initial state kept.
            l=P[i]@P[j]
            r=P[j]@P[i]
            z=tv(l*w[:,None],r*w[:,None])
            assert z<=2*beta
            if j==i+2:
                assert z==0
            cnt["averaged swaps"]+=1
    return n,words,w,P,opposite,beta


def experiment(M,m,u,cnt):
    n,words,w,P,opposite,beta=laws(M,m,u,cnt)
    c=np.array([[int(t[2]==j) for t in words] for j in range(n)])
    a=np.array([[int(t[0]==j) for t in words] for j in range(n)])
    init=c*w[None,:]
    assert np.array_equal(init@a.T,opposite)
    def project(seq):
        p=init
        for j in seq:
            p=p@P[j]
        return p@a.T
    seqs=[(2,3,1,0),(2,0,3,1,2,0),(2,3,0,1,0,3,1,2)]
    if n==2:
        seqs.extend((2,)+s for s in product(range(4),repeat=3))
    for seq in seqs:
        inv=sum((x>=2 and y<2) for k,x in enumerate(seq) for y in seq[k+1:])
        b=project(sorted(seq,key=lambda i:i//2))
        assert np.array_equal(b,opposite)
        assert tv(project(seq),b)<=2*inv*beta
        cnt["reordered words"]+=1

    # E sum_i Var_i(sqrt conditional label density) and the one-step
    # information drop. Reference factors for the label cancel.
    J=init@P[2]
    S=sum(P)/Q(4)
    for t in range(3):
        assert np.array_equal(J.sum(axis=0),w)
        loss=entropy(J,w)-entropy(J@S,w)
        y=J/w[None,:]
        energy=arb(0)
        for row in y:
            x=np.array([R(v).sqrt() for v in row],dtype=object)
            for j in range(len(w)):
                for k in range(len(w)):
                    h=w[j]*S[j,k]
                    if h:
                        dx=x[j]-x[k]
                        energy+=R(h)*dx*dx/2
        assert loss>energy and energy>0, (M,m,u,t,loss,energy,J.dtype,S.dtype)
        cnt["entropy dissipation intervals"]+=1
        J=J@S


def run_tests(cnt):
    ctx.prec=220
    cases=[[[i,1],[1,i+1]] for i in [3,5,8,12,21,34]]
    cases.extend([[[9,1,3],[1,8,1],[3,1,8]], [[13,2,1],[2,11,2],[1,2,12]]])
    for grid in cases:
        M=np.array(grid,dtype=object)
        for m,u in ([(4,1),(6,2),(9,3)] if len(M)==2 else [(4,1),(6,2)]):
            experiment(M,m,u,cnt)
            cnt["rings"]+=1


def main():
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument("--write",action="store_true")
    args=p.parse_args()
    cnt=Counter()
    run_tests(cnt)
    s=json.dumps({"counts":cnt, "scope":"rational finite laws and 220-bit interval entropy checks only"},sort_keys=True,indent=2)+"\n"
    if args.write:
        OUT.write_text(s)
    assert OUT.read_text()==s
    print(s)


if __name__=="__main__":
    main()

