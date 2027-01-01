#!/usr/bin/env python3
"""Exact finite conditioning tests and scale calculations in the fixed-box proof."""
from pathlib import Path
from itertools import product, combinations
from flint import fmpq as Q, arb, ctx
from random import Random
import argparse
import json

if not __debug__:
    raise RuntimeError('requires assertions')
OUT=Path(__file__).resolve().parents[1]/'data/wilson_small_box_tests.json'


def signals(n):
    return list(product((-1,1),repeat=n))


def projection(n,rng,cnt):
    z,x,y=signals(4),signals(3),signals(n)
    w={u:Q(rng.randrange(1,17)) for u in z}
    ss=sum(w.values())
    w={u:v/ss for u,v in w.items()}
    h={u:Q(rng.randrange(-9,10),9) for u in z}
    # z -> x -> y has shared inputs for the second observation.
    def channel(u,v,t):
        p=Q(1)
        for a,i in enumerate(v):
            p*=(1+t*i*u[a]*u[(a+1)%len(u)])/2
        return p
    def tag(v):
        return (v[0]*v[1],v[2]*v[0],v[1]*v[2])
    tx=Q(rng.randrange(1,8),9)
    wx={(u,v):w[u]*channel(u,v,tx) for u in z for v in x}
    assert sum(wx.values())==1
    X={v:sum(wx[u,v] for u in z) for v in x}
    H={v:sum(wx[u,v]*h[u] for u in z)/X[v] for v in x}
    t=[Q(rng.randrange(1,10),11) for _ in range(n)]
    for b in y:
        def likelihood(v,shift,j):
            L=Q(1)
            for i,bit in enumerate(b):
                q=t[i]+(shift if i==j else 0)
                L*=(1+q*tag(v)[i]*bit)/2
            return L
        l={v:likelihood(v,0,0) for v in x}
        Z=sum(l[v]*X[v] for v in x)
        ff=sum(l[v]*X[v]*H[v] for v in x)/Z
        assert ff==sum(wx[u,v]*l[v]*h[u] for u,v in wx)/Z
        for j in range(n):
            def at(t0):
                g={v:likelihood(v,t0,j) for v in x}
                return (sum(g[v]*X[v] for v in x),sum(g[v]*X[v]*H[v] for v in x))
            s=Q(1,64)
            a,c=at(-s)
            d,e=at(s)
            # numerator and denominator are affine, so this is an exact derivative.
            deriv=((e-c)-ff*(d-a))/(2*s*Z)
            score={v:b[j]*tag(v)[j]/(1+t[j]*b[j]*tag(v)[j]) for v in x}
            cov=sum((H[v]-ff)*l[v]*X[v]*score[v] for v in x)/Z
            assert deriv==cov
            cnt['score']+=1
            cnt['nonzero_scores']+=int(cov!=0)
    for size in (1,2,3):
        for inds in combinations(range(3),size):
            def key(v):
                return tuple(u for i,u in enumerate(v) if i not in inds)
            for r in {key(v) for v in x}:
                loc=[v for v in x if key(v)==r]
                N=len(loc)
                wt=sum(X[v] for v in loc)
                mu=sum(X[v]*H[v] for v in loc)/wt
                q=sum(H[v] for v in loc)/N
                lhs=sum(X[v]*abs(H[v]-mu) for v in loc)
                rhs=sum(X[v]*abs(H[v]-q) for v in loc)
                def gradient(v):
                    return sum(abs(H[v]-H[v[:i]+(-v[i],)+v[i+1:]]) for i in inds)
                tv=sum(X[v]*gradient(v) for v in loc)/2
                assert lhs<=2*rhs
                assert min(X[v] for v in loc)*rhs<=max(X[v] for v in loc)*tv
                cnt['blocks']+=1


def scales(rng,cnt):
    for n in (1,2,4,9,16,50,200):
        for _ in range(35):
            # Use logs. Absolute sizes of the grid and inverse coupling need
            # not be exponentiated in the product check.
            u=arb(rng.randrange(50,200))
            b0=u
            s=arb(0)
            for i in range(n):
                b=100+u/10
                r=1000+arb(rng.randrange(1,1001))/1000
                s-=204*b.log()
                u+=r*b.log()
                assert s>-(u-b0)*204/1000
                cnt['steps']+=1
            assert s+u/2>u*37/125
            cnt['strings']+=1
    for _ in range(1000):
        n=rng.randrange(1,25)
        y=Q(-rng.randrange(1,10**8))
        c=Q(0)
        p=Q(1)
        z=y
        for j in range(n):
            a=Q(rng.randrange(0,101),100)
            b=Q(rng.randrange(0,501),100)
            c+=b
            p*=a
            z=b+a*z-Q(rng.randrange(0,51),100)
        assert z<=c+p*y
        cnt['affine']+=1


def main():
    p=argparse.ArgumentParser()
    p.add_argument('--write',action='store_true')
    o=p.parse_args()
    cnt=dict.fromkeys(('score','nonzero_scores','blocks','strings','steps','affine'),0)
    rng=Random(271804)
    for _ in range(10):
        for n in (1,2,3):
            projection(n,rng,cnt)
    for prec in (128,224,384):
        ctx.prec=prec
        scales(rng,cnt)
    body=json.dumps(cnt,sort_keys=True,indent=2)+'\n'
    if o.write:
        OUT.write_text(body)
    assert OUT.read_text()==body
    print(body)


if __name__=='__main__':
    main()
