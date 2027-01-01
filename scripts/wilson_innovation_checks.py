#!/usr/bin/env python3
"""Exact finite checks for the two-fraction residual argument."""
from pathlib import Path
from itertools import product
from collections import defaultdict
from flint import fmpq as Q, fmpq_mat as Mat
from random import Random
import json
import argparse

OUT=Path(__file__).resolve().parents[1]/'data/wilson_innovation_checks.json'
if not __debug__:
    raise RuntimeError('assertions required')


def binary(t):
    return Mat([[1+t,1-t],[1-t,1+t]])/2


def trace(A):
    return sum(A[i,i] for i in range(A.nrows()))


def moments(K,states,A,i,w,s):
    # Revealed indices 0..i together with an extra cut w, after the grid.
    n=len(next(iter(states)))
    assert n<=w<s
    L,R=K**(w-n+1),K**(s-w)
    den,num=defaultdict(lambda: Q(0)),defaultdict(lambda: Q(0))
    for x,wt in states.items():
        for z in range(K.nrows()):
            p=wt*L[x[-1],z]*R[z,x[0]]
            key=(x[:i+1],z)
            den[key]+=p
            num[key]+=p*A[x]
    assert sum(den.values())==1
    return sum(num[k]**2/den[k] for k in den)


def make(K,n,s):
    T=K**(s-n+1)
    Z=trace(K**s)
    states={}
    W={}
    for x in product(range(K.nrows()),repeat=n):
        v=Q(1)/Z
        for a,b in zip(x,x[1:]):
            v*=K[a,b]
        states[x]=v
        W[x]=v*T[x[-1],x[0]]
    assert sum(W.values())==1
    return states,W


def average(K,F,n,stop=None):
    d=range(K.nrows())
    G={}
    for x,h in F.items():
        v=Q(0)
        for j in range(1,n-1):
            if j==stop:
                v+=h
                continue
            w=[K[x[j-1],a]*K[a,x[j+1]] for a in d]
            v+=sum(w[a]*F[x[:j]+(a,)+x[j+1:]] for a in d)/sum(w)
        G[x]=v/(n-2)
    return G


def stopping(t,rng,out):
    K=binary(t)
    n,s=7,32
    states,W=make(K,n,s)
    f={z:Q(rng.randint(-11,11),11) for z in product(range(2),repeat=2)}
    F={x:f[x[2:4]] for x in W}
    partial={j:F for j in (4,5)}
    rho=t/(1+t*t)
    for _ in range(7):
        F=average(K,F,n)
        for j in (4,5):
            partial[j]=average(K,partial[j],n,j)
            G=partial[j]
            values={}
            for x in W:
                if x[:j+1] in values:
                    assert values[x[:j+1]]==G[x]
                values[x[:j+1]]=G[x]
            err=sum(W[x]*(G[x]-F[x])**2 for x in W)
            residual=sum(W[x]*F[x]**2 for x in W)-moments(K,states,F,j,s//2+j,s)
            assert 0<=residual<=err
            assert err*(1-4*rho**2)<=4*t**(2*(j-3))
            out['barriers']+=1
        for i in (2,3,4,5):
            earlier=moments(K,states,F,i-2,s//2+i-2,s)
            later=moments(K,states,F,i-2,s//2+i,s)
            assert earlier>=later
            out['strict_moves']+=int(earlier>later)
            out['moving_comparisons']+=1
    return states,W


def deletion(t,rng,states,W,out):
    K=binary(t)
    s=32
    for i in (2,3,4,5):
        w=s//2+i
        keep=[j for j in range(7) if j not in (i-1,i)]
        A={z:Q(rng.randint(-9,9),9) for z in product(range(2),repeat=5)}
        H={x:A[tuple(x[j] for j in keep)] for x in states}
        full=sum(W[x]*H[x]**2 for x in states)
        r0,r1,r2=[full-moments(K,states,H,j,w,s) for j in (i-2,i,i+1)]
        c=1/(1+t**2+t**4)
        x,y=r0-r1,r1-r2
        assert x>=0 and y>=0 and x*x<=(1-c)*x*(x+y)
        assert r1>=c*r0+(1-c)*r2
        assert r1>=c*(full-moments(K,states,H,i-2,w-2,s))
        out['innovations']+=1
        out['nontrivial_gains']+=int(x>0)

def spatial_moves(rng,out):
    for n in (2,3):
        for _ in range(3):
            N=5
            K=Mat([[rng.randint(1,8) for _ in range(n)] for _ in range(n)])
            K=K*K.transpose()+Mat([[int(i==j) for j in range(n)] for i in range(n)])
            states,W=make(K,N,24)
            F={x:Q(rng.randint(-8,8),8) for x in W}
            for i in (0,1,2):
                p=[moments(K,states,F,i,w,24) for w in range(9,17)]
                for a,b in zip(p,p[1:]):
                    assert a>=b
                    out['strict_moves']+=int(a>b)
                    out['moving_comparisons']+=1


def main():
    parser=argparse.ArgumentParser()
    parser.add_argument('--write',action='store_true')
    args=parser.parse_args()
    out=dict(barriers=0,strict_moves=0,moving_comparisons=0,innovations=0,
             nontrivial_gains=0,thresholds=0)
    rng=Random(271742)
    for t in (Q(1,8),Q(1,3),Q(1,2),Q(4,5),Q(99,100)):
        for _ in range(3):
            states,W=stopping(t,rng,out)
            deletion(t,rng,states,W,out)
    spatial_moves(rng,out)
    for i in range(1,1000):
        r=Q(i,1000)
        rho=r/(1+r*r)
        v=r*r
        c=v*v/(1+v+v*v)
        assert c/(1-c)*(1+v)==v*v
        assert c<r**4 and 0<rho<Q(1,2)
        if i==500:
            assert (rho,c,r**4)==(Q(2,5),Q(1,21),Q(1,16))
        out['thresholds']+=1
    body=json.dumps(out,sort_keys=True,indent=2)+'\n'
    if args.write:
        OUT.write_text(body)
    assert OUT.read_text()==body
    print(body)


if __name__=='__main__':
    main()
