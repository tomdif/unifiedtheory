"""Finite checks for polynomial winding readings and conditional reflections."""
import argparse
from collections import Counter
import json
from pathlib import Path
import numpy as np
from fractions import Fraction as Fr
from itertools import product
from math import comb, factorial
from wilson_endpoint_response_checks import qmul, unit


if not __debug__:
    raise RuntimeError("Use assertions")

OUT=Path(__file__).resolve().parents[1]/"data/wilson_winding_band_checks.json"


def staircase(l,h,j,left,right):
    w=2**h
    def side(pivots):
        x=y=0
        out=[]
        for i,b in enumerate(pivots,1):
            a=j//(2**(h-i))
            out.extend((k,y,0) for k in range(x,b))
            out.extend((b,k,1) for k in range(y,a))
            x,y=b,a
        return out,x
    a,x=side(left)
    b,xr=side(right)
    return a+[(k,j,0) for k in range(x,l-xr)]+[
        (l-k-int(i==0),y,i) for k,y,i in reversed(b)]


def paths(cnt):
    for l,h in [(8,0),(17,1),(37,2),(67,3)]:
        w=2**h
        pivots=list(product(*(range(2**i,2**(i+1)) for i in range(h))))
        load=Counter()
        for j,p,q in product(range(w),pivots,pivots):
            line=staircase(l,h,j,p,q)
            assert len(line)==len(set(line))==l+2*j
            assert all(0<x<l for x,y,i in line if i==1)
            assert [x for x,y,i in line if i==0]==list(range(l))
            load.update(line)
            cnt["planar_staircases"]+=1
        n=w*len(pivots)**2
        assert sum(k*k for k in load.values())<=10*(l//w+h+1)*n*n
        cnt["exact_load_checks"]+=1


def normalization(cnt):
    for d,j in product(range(17),range(65)):
        v=Fr(j,64)
        p=sum(Fr(comb(2*k,k),4**k)*(1-v)**k for k in range(d+1))
        loss=1-v*p**2
        assert 0<=loss<=2**(d+2)*(1-v)**(d+1)
        cnt["exact_polynomial_normalizations"]+=1


def factorials(cnt):
    # Check the ordered derivative list calculation without floating point.
    base=19
    for n in range(1,7):
        polys=[[1,3+k,7+2*k,4+k] for k in range(n)]
        rhs=Fr(1)
        for p in polys:
            rhs*=sum(Fr(a,factorial(j)*base**j) for j,a in enumerate(p))
        lhs=Fr(0)
        for orders in product(range(4),repeat=n):
            s=sum(orders)
            copies=factorial(s)
            weight=1
            for p,j in zip(polys,orders):
                copies//=factorial(j)
                weight*=p[j]
            lhs+=Fr(copies*weight,factorial(s)*base**s)
            cnt["multinomial_contributions"]+=1
        assert lhs==rhs


def adj(q):
    inv=q*np.array([1.,-1.,-1.,-1.])
    return np.column_stack([qmul(qmul(q,x),inv)[1:] for x in np.eye(4)[1:]])


def reflection(cnt):
    rng=np.random.default_rng(2311)
    inv=np.array([1.,-1.,-1.,-1.])
    for _ in range(130):
        a=[unit(rng.normal(size=4))*rng.uniform(.1,1.) for j in range(6)]
        prob=rng.dirichlet(np.ones(len(a)))
        m=rng.uniform(0,1,size=len(a))
        lhs=0.
        base=0.
        for i,j in product(range(len(a)),repeat=2):
            v=qmul(a[i],a[j]*inv)
            p=prob[i]*prob[j]*m[i]*m[j]
            lhs+=4*p*v[0]**2
            base+=p*(v@v)
        s=sum(prob[i]*m[i]*adj(x) for i,x in enumerate(a))
        assert abs(lhs-base-np.sum(s*s))<1e-12
        assert lhs>=base-1e-12
        cnt["weighted_reflected_half_pairs"]+=len(a)**2
        cnt["conditional_gram_identities"]+=1


def long_step(cnt):
    rng=np.random.default_rng(247)
    for n in range(4,34,2):
        for _ in range(12):
            x=rng.uniform(.1,1.,size=6)
            x[0]=1.
            y=rng.normal(size=(6,6))
            a=y+y.T
            def value(s):
                return np.sum((a*a)*np.outer(x**s,x**(n-s)))
            v0=value(0)
            for s in range(1,n):
                assert v0-value(s)<=s*(v0-value(1))+1e-10
                cnt["positive_transfer_shifts"]+=1


def main():
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument("--write",action="store_true")
    args=p.parse_args()
    cnt=Counter()
    paths(cnt)
    normalization(cnt)
    factorials(cnt)
    reflection(cnt)
    long_step(cnt)
    s=json.dumps({"counts":cnt, "scope":"finite polynomial and reflection controls only, no spectral inference from samples"},sort_keys=True,indent=2)+"\n"
    if args.write:
        OUT.write_text(s)
    assert OUT.read_text()==s
    print(s)


if __name__=="__main__":
    main()

