"""Finite tests of event losses, channel comparison and alternating cut projections."""
import argparse
from collections import Counter
import json
from pathlib import Path
import numpy as np
from itertools import product
from fractions import Fraction as Q
from random import Random
from collections import defaultdict
from functools import lru_cache
from math import prod

if not __debug__:
    raise RuntimeError("Use assertions")

OUT=Path(__file__).resolve().parents[1]/"data/wilson_strip_checks.json"


def check_pair(cnt, rng, n, m, p, eps):
    pi,nu=p.sum(axis=1),p.sum(axis=0)
    pp=p/nu[None,:]
    assert np.array_equal(pp@nu,pi)
    tau=Q(1,2)
    for ev in product([0,1],repeat=n):
        a=pi@ev
        if 0<a<=Q(1,2):
            t=np.array(ev,dtype=object)@pp
            opt=sum(y*min(b,1-b) for y,b in zip(nu,t))
            x=sum(y*2*b*(1-b) for y,b in zip(nu,t))
            if a>=eps:
                tau=min(tau,opt/a)
            assert opt<=x<=2*opt
            if n+m<=9:
                assert min(sum(p[i,j] for i in range(n) for j in range(m)
                               if ev[i]!=pred[j])
                           for pred in product([0,1],repeat=m)) == opt
                cnt["Bayes optima"]+=1
            cnt["events"]+=1
    assert tau>0
    def channel(a,b):
        ch=np.array([[rng.randrange(1,20) for j in range(b)]
                     for i in range(a)],dtype=object)
        return ch/(ch.sum(axis=1)[:,None]*Q(1))
    L,M=channel(n,n+1),channel(m,m+1)
    T=L.T@p@M
    assert T.sum()==1
    def energies(P,f):
        s,t=P.sum(axis=1),P.sum(axis=0)
        return (s@(f*f)-(s@f)**2, s@(f*f)-t@((f@P/t)**2))
    def vals(size):
        return np.array([Q(rng.randrange(-11,12),11) for _ in range(size)])
    for _ in range(20):
        f=vals(n)
        v,e=energies(p,f)
        assert v<=8*e/(tau*tau)+16*eps
        g=vals(n+1)
        x,y=energies(T,g)
        b=L@g
        vv,ee=energies(p,b)
        r=pi@(L@(g*g)-b*b)
        assert r>=0 and x==r+vv and y>=r+ee
        assert x<=8*y/(tau*tau)+16*eps
        cnt["channel and variance checks"]+=1
    cnt["input tables"]+=1


def cycle(cnt,q):
    # X_i=+/-1. Transfer weights (1+r_i X_i X_{i+1})/2 with
    # possibly different tick lengths on edges. Walsh basis.
    rho=[Q(10,11)**(1+(i%3==0)) for i in range(q)]
    z=1+prod(rho)
    @lru_cache(None)
    def moment(S):
        if len(S)%2: return Q()
        a,b,k=Q(1),Q(1),0
        for i,r in enumerate(rho):
            k ^= int(i in S)
            if k: a *= r
            else: b *= r
        return (a+b)/z
    def apply(F):
        out=defaultdict(Q)
        for S,x in F.items():
            # Conditional mean of X_i is linear in its neighbors.
            res={frozenset():x}
            for i in S:
                l,r=rho[i-1],rho[i]
                a=l*(1-r*r)/(1-l*l*r*r)
                b=r*(1-l*l)/(1-l*l*r*r)
                for u,v in product([1,-1],repeat=2):
                    assert a*u+b*v==(l*u+r*v)/(1+l*r*u*v)
                w=defaultdict(Q)
                for A,val in res.items():
                    w[A^{(i-1)%q}]+=val*a
                    w[A^{(i+1)%q}]+=val*b
                res=w
            for A,val in res.items():
                out[A]+=val
        return out

    def cov(F,G):
        return sum(x*y*(moment(S^T)-moment(S)*moment(T))
                   for S,x in F.items() for T,y in G.items())
    def func(i,j):
        return {frozenset([i]):Q(3,9),frozenset([j]):Q(-1,9),
                frozenset([i,j]):Q(5,9)}
    for order in [(0,1,2,3),(0,2,1,3)]:
        i,j,k,l=[v*(q//4) for v in order]
        F,G=func(i,j),func(k,l)
        v=cov(F,G)
        A,B=F,G
        for _ in range(q//8-1):
            A,B=apply(A),apply(B)
            assert cov(A,B)==v
            cnt["two moving supports"]+=1
        A=F
        for _ in range(q//4-1):
            A=apply(A)
            assert cov(A,G)==v
            cnt["one moving support"]+=1
        # Continue past contact. Equality cannot be presumed at all times.
        for _ in range(4):
            A=apply(A)
        assert cov(A,G)!=v
        cnt["past contact controls"]+=1
    cnt["cycles"]+=1


def run(cnt):
    rng=Random(98161)
    for n,m in [(3,4),(5,4),(6,6),(8,3)]:
        for e in range(4):
            a=np.array([[rng.randrange(1,40)+(i==j)*10**e
                        for j in range(m)] for i in range(n)],dtype=object)
            P=a/Q(a.sum())
            check_pair(cnt,rng,n,m,P,Q(1,10**(e+1)))
    for q in [16,32,48,64]:
        cycle(cnt,q)


def main():
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument("--write",action="store_true")
    args=p.parse_args()
    cnt=Counter()
    run(cnt)
    s=json.dumps({"counts":cnt, "scope":"rational finite laws and inhomogeneous binary cycles only"},sort_keys=True,indent=2)+"\n"
    if args.write:
        OUT.write_text(s)
    assert OUT.read_text()==s
    print(s)


if __name__=="__main__":
    main()

