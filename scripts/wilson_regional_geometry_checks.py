#!/usr/bin/env python3
"""Exact finite geometry and exponent checks for coupled regional moves."""
from random import Random
from itertools import product
from fractions import Fraction as Q
from pathlib import Path
import json
import argparse

if not __debug__:
    raise RuntimeError("assertions required")
OUT=Path(__file__).resolve().parents[1]/'data/wilson_regional_geometry_checks.json'


def torus(n,d,rng,counts):
    # Two-dimensional torus, hyperedges are max-metric balls.
    def rho(x,y):
        u,v=abs(x[0]-y[0]),abs(x[1]-y[1])
        return max(min(u,n-u),min(v,n-v))
    def ball(x,r):
        return {((x[0]+a)%n,(x[1]+b)%n)
                for a,b in product(range(-r,r+1),repeat=2)}
    sites=list(product(range(n),repeat=2))
    zero=(0,0)
    # A cube or its complement.
    inside=rng.randrange(2)
    w=n//6
    dist={x:max(0,rho(x,zero)-w) if inside else max(0,w+1-rho(x,zero))
          for x in sites}

    def classify(edges,local=False):
        p={x:x for x in sites} if not local else {x:x for a in edges for x in a}
        def root(k):
            while k!=p[k]:
                p[k]=p[p[k]]
                k=p[k]
            return k
        for edge in edges:
            u=next(iter(edge))
            for v in edge:
                p[root(v)]=root(u)
        blocks={}
        for x in p:
            blocks.setdefault(root(x),[]).append(x)
        # For a small set compare all pairs. Usually a witness is found early.
        cl={}
        for c in blocks.values():
            lg=any(rho(u,v)>=d for u in c for v in c)
            value=None if lg else any(dist[u]==0 for u in c)
            for x in c:
                cl[x]=value
        return cl

    def sample():
        density=rng.choice((3,7,12,22))
        centers=[x for x in sites if rng.randrange(100)<density]
        radii=[1+rng.randrange(2) for x in centers]
        edges=[ball(x,r) for x,r in zip(centers,radii)]
        cl=classify(edges)
        tall=[(a,r) for a,r in zip(edges,radii) if cl[next(iter(a))] is None]
        counts['ball_labels']+=len(edges)
        counts['large_labels']+=len(tall)
        counts['small_labels']+=len(edges)-len(tall)
        # Check local decisions on selected sites after erasing distant labels.
        for x in rng.sample(sites,10):
            c=classify([a for a,y in zip(edges,centers) if rho(x,y)<=2*d],True)
            assert c.get(x,dist[x]==0)==cl[x]
            counts['local_restrictions']+=1
        cuts=[]
        for r in range(d,2*d+1):
            dec={x:(dist[x]<=r if b is None else b) for x,b in cl.items()}
            assert all((dist[x]!=0 or b) and (not b or dist[x]<=3*d)
                       for x,b in dec.items())
            cost=sum(len({dec[u] for u in a})>1 for a in edges)
            assert cost==sum(len({dec[u] for u in a})>1 for a,j in tall)
            counts['cut_labels']+=cost
            cuts.append(cost)
        total=sum(2*r for a,r in tall)
        assert sum(cuts)<=total
        return cuts,total
    p,s=sample()
    q,t=sample()
    i=min(range(d+1),key=lambda i:p[i]+q[i])
    assert (p[i]+q[i])*(d+1)<=s+t
    counts['joint_layers']+=1
    if p[i]+q[i]:
        counts['nonempty_joint_cuts']+=1


def colors(counts):
    # a=1000. Test positions at and around half-open nearest-site ties.
    # R varies independently. The adversary gets the whole 16-step loss.
    for v in product((-500,-499,-377,0,1,499,500),repeat=4):
        loss=625-max(map(abs,v))-16
        assert loss>0
        counts['offsets']+=1
        for z in product(range(2),repeat=4):
            p=tuple(1000*x+y for x,y in zip(z,v))
            R=max(0,max(map(abs,p))-18)
            assert max(1000*x for x in z)<=R+2000
            assert max(abs(x-1000*y) for x,y in zip(p,z))<=500
            counts['parity_positions']+=1
    for step in product(range(-2,3),repeat=4):
        if any(step):
            assert 2000*max(map(abs,step))>2*(875+2)
            counts['separations']+=1

def costs(counts):
    k0=10**6
    d=Q(1,200)
    # epsilon=1 gives coefficients for general epsilon by homogeneity.
    budget=10*d+16*Q(31,10)*200/k0
    assert budget<Q(1,2)
    assert 8*d<1
    for b in range(2,101):
        M=7
        M1=b**51*M
        M2=b**51*M1
        assert M+(b**49)*M<=M1
        assert M+b**49*(M+M1)<=M2
        assert M+b**49*(M+M1+M2)<=b**200*M
        counts['scales']+=1
    # A finite positive matrix calculation for (1) of seed alignment:
    # for a tridiagonal stationary quadratic, influence of a terminal
    # source shift is exactly a ratio of leading principal determinants.
    for a in range(3,11):
        prev,cur=0,1
        for n in range(1,70):
            prev,cur=cur,a*cur-prev
            assert 0<Q(1,cur)<=Q(1,(a-1)**n)
            counts['inverse_bounds']+=1


def main():
    ap=argparse.ArgumentParser(description=__doc__)
    ap.add_argument('--write',action='store_true')
    args=ap.parse_args()
    rng=Random(271932)
    c=dict.fromkeys(('ball_labels','large_labels','small_labels','local_restrictions',
                     'cut_labels','joint_layers','nonempty_joint_cuts','offsets',
                     'parity_positions','separations','scales','inverse_bounds'),0)
    for _ in range(12):
        torus(64,7,rng,c)
    colors(c)
    costs(c)
    assert min(c.values())>0
    body=json.dumps(c,sort_keys=True,indent=2)+'\n'
    if args.write:
        OUT.write_text(body)
    assert OUT.read_text()==body
    print(c)


if __name__=='__main__':
    main()
