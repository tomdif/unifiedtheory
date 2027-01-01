#!/usr/bin/env python3
"""Exact checks on separator, agreement, propagation, and contour estimates."""
import argparse
from collections import Counter
from fractions import Fraction as F
from itertools import product, combinations
from math import prod
from pathlib import Path
from random import Random
import json

if not __debug__:
    raise RuntimeError("Enable assertions")
OUT=Path(__file__).resolve().parents[1]/'data/wilson_guard_checks.json'


def marginal(p,keys):
    m=Counter()
    for x,v in p.items():
        m[tuple(x[i] for i in keys)]+=v
    return m


def discrepancy(p,a,b,c):
    """Mean conditional TV to the product of the indicated marginals."""
    r=marginal(p,c+a+b)
    u=marginal(p,c+a)
    v=marginal(p,c+b)
    t=marginal(p,c)
    i=len(c)
    j=i+len(a)
    assert len(r)==(1<<len(c+a+b))
    return sum(F(abs(w*t[x[:i]]-u[x[:j]]*v[x[:i]+x[j:]]),t[x[:i]])
               for x,w in r.items())/(2*sum(p.values()))


def pairs(k,s,t):
    """Nearest-neighbor hidden binary ring with conditionally noisy observations."""
    p=Counter()
    vals=list(product(range(2),repeat=k))
    for x in vals:
        weight=s**sum(x[i]==x[i-1] for i in range(k))
        for y in vals:
            z=weight*t**sum(a==b for a,b in zip(x,y))
            p[y+x[0:1]+x[k//2:k//2+1]]+=z
    return p


def separation(p,k):
    middle=[k,k+1]
    wall=[0,k//2]
    left=list(range(1,k//2))
    right=list(range(k//2+1,k))
    count=0
    best=F(0)
    for mask in range(1<<len(left+right)):
        extra=[v for i,v in enumerate(left+right) if mask>>i&1]
        w=wall+extra
        a=[v for v in left if v not in w]
        b=[v for v in right if v not in w]
        if not a or not b:
            continue
        assert discrepancy(p,a,b,w+middle)==0
        before=discrepancy(p,a,b,w)
        after=discrepancy(p,a,middle,w)
        remote=discrepancy(p,a+b,middle,w)
        assert 0<before<=after<=remote
        if not extra:
            base=remote
        assert before<=2*base
        best=max(best,before/base)
        count+=1
    return count,best


def parity(p,k):
    g=marginal(p,list(range(0,k,2))+list(range(1,k,2)))
    n=2**(k//2)
    m=k//2
    cells=list(product(range(2),repeat=m))
    matrix=[[g[x+y] for y in cells] for x in cells]
    total=sum(g.values())
    rows=list(map(sum,matrix))
    cols=list(map(sum,zip(*matrix)))
    assert rows==cols
    subsets=[[i for i in range(n) if mask>>i&1] for mask in range(1<<n)]
    sums=[sum(rows[i] for i in sub) for sub in subsets]
    cross=[[sum(matrix[i][j] for i in sub) for j in range(n)] for sub in subsets]
    phi=F(1)
    checked=0
    for i,(a,row) in enumerate(zip(sums,cross)):
        for b,S in zip(sums,subsets):
            if 16*(a+b)<total or a+b>total:
                continue
            diff=a+b-2*sum(row[j] for j in S)
            assert diff>0
            phi=min(phi,F(diff,a+b))
            if 2*diff<a+b:
                assert 2*min(a,total-a)>=a+b-diff
                assert sum(F(v*(c-v),c) for v,c in zip(row,cols))<=diff
            checked+=1
    return checked,phi


def variance(p,f,keys):
    m=marginal(p,keys)
    u=Counter()
    for x,w in p.items():
        u[tuple(x[i] for i in keys)]+=w*f[x]
    return (sum(w*f[x]**2 for x,w in p.items())
            -sum(F(a*a,m[y]) for y,a in u.items()))/sum(p.values())


def propagation(p,k,rng):
    ix=list(range(k))
    m=marginal(p,ix)
    mass=sum(m.values())
    eps=F()
    parity_sets=[ix[::2],ix[1::2]]
    nonneighbors=[]
    for i in ix:
        rest=[j for j in ix if j!=i]
        nn=[j for j in rest if (i-j)%k not in (1,k-1)]
        for mask in range(1<<len(nn)):
            b=[v for z,v in enumerate(nn) if mask>>z&1]
            w=[j for j in rest if j not in b]
            eps=max(eps,discrepancy(m,[i],b,w))
        nonneighbors.extend((i,j) for j in nn if i<j)
    count=0
    for trial in range(10):
        f={x:rng.choice([-1,1]) for x in m}
        d=[]
        ene=F()
        for i in ix:
            leave=[j for j in ix if j!=i]
            cond=marginal(m,leave)
            num=marginal({x:v*f[x] for x,v in m.items()},leave)
            y={x:x[:i]+x[i+1:] for x in m}
            d.append({x:f[x]-F(num[y[x]],cond[y[x]]) for x in m})
            ene+=variance(m,f,leave)
        for i,j in nonneighbors:
            val=sum(v*d[i][x]*d[j][x] for x,v in m.items())/mass
            assert val>=-16*eps
            count+=1
        R=sum(variance(m,f,s) for s in parity_sets)
        assert ene+2*k*k*eps>=R
        # Direct weighted derivative, without computing eigenvectors.
        w=[min(i,k-i)**2 for i in ix]
        z=lambda x:sum(a[x] for a in d)
        direct=-2*sum(v*z(x)*sum(b*b*a[x] for a,b in zip(d,w))
                      for x,v in m.items())
        norm=-2*sum(v*sum(b*a[x] for a,b in zip(d,w))**2 for x,v in m.items())
        cost=-2*sum((w[i]-w[j])**2*sum(v*d[i][x]*d[j][x] for x,v in m.items())
                    for i,j in combinations(ix,2))
        assert direct==norm+cost
    return count

def contour_counts():
    q=F(1,4096)
    assert 1-(1-F(1,2**14))**3<q
    assert q*(1+F(1,2**52)*q**-4)**2 < F(1,2048)
    assert 32**2*(F(1,2**360)+F(1,2**179))<F(1,2**166)
    assert 3*F(1,2**27)<F(1,100)
    v=F(1,100)
    series=2*v**4*(5-4*v)/(1-v)**2
    assert series<F(1,100)
    assert 4*3*100<2048
    # Exact union bound at 16.  Use exp(.49) >= 1+.49+.49^2/2.
    r=16
    b=F(2*r**2,512**(r//2))
    x=F(49,100)
    bad=b+b*b+b**3+2/(1+x+x*x/2)**r
    tv=8*r*r*F(51,100)**(r*r)
    assert tv<F(1,10**63) and bad<F(1,900)
    # Enumerate the dual cycle space on a 3 by 3 torus. A zero total
    # crossing parity is equivalent to being a primal cut.
    r=3
    edges=[(r*i+j,r*((i+1)%r)+j) for i in range(r) for j in range(r)]
    edges+=[(r*i+j,r*i+(j+1)%r) for i in range(r) for j in range(r)]
    cut={sum((((a>>i)^(a>>j))&1)<<z for z,(i,j) in enumerate(edges))
         for a in range(1<<(r*r))}
    xcycle=sum(1<<(i*r) for i in range(r))
    ycycle=sum(1<<(r*r+j) for j in range(r))
    def even(m):
        return m.bit_count()%2==0 if hasattr(int,'bit_count') else bin(m).count('1')%2==0
    faces=[(1<<(i*r+j))|(1<<(i*r+(j+1)%r))|
           (1<<(r*r+i*r+j))|(1<<(r*r+((i+1)%r)*r+j))
           for i in range(r) for j in range(r)]
    sectors=Counter()
    for m in range(1<<len(edges)):
        if not all(even(m&f) for f in faces):
            continue
        label=(even(m&xcycle),even(m&ycycle))
        assert (m in cut)==all(label)
        sectors[label]+=1
    assert len(sectors)==4 and set(sectors.values())=={256}
    return sum(sectors.values())


def run():
    rng=Random(20261227)
    splits=agreements=crosses=0
    best=F()
    phis=[]
    for k,s,t in [(4,2,5),(6,7,3),(6,9,20),(8,5,4),(8,12,35)]:
        p=pairs(k,s,t)
        n,rat=separation(p,k)
        splits+=n
        best=max(best,rat)
        if k<=6:
            a,phi=parity(p,k)
            agreements+=a
            phis.append(str(phi))
        crosses+=propagation(p,k,rng)
    for j in range(1,201):
        u=F(j+3)
        k=260*u+8*j
        theta=8*u/k
        t=k*k/(256*u)
        phi=26*u/k
        assert 0<theta<=1 and 0<phi<=F(1,10)
        assert theta*k/4-4*theta*theta*t==u
        assert 2*phi**2/(4+phi**2)*t>=u
        assert 64*k**2*k**-8*(t/2)**2<=1
    return dict(averaged_splits=splits,largest_ratio=str(best),
                parity_pairs=agreements,conductances=phis,
                nonneighbor_products=crosses,weighted_derivatives=50,
                torus_even_graphs=contour_counts(),clock_checks=200)


def main():
    ap=argparse.ArgumentParser()
    ap.add_argument('--write',action='store_true')
    args=ap.parse_args()
    result=run()
    body=json.dumps(result,sort_keys=True,indent=2)+'\n'
    if args.write:
        OUT.write_text(body)
    assert OUT.read_text()==body
    print(body)


if __name__=='__main__':
    main()

