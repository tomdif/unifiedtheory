"""Heat information identity, quaternion orbit integrals and gap thresholds."""
import argparse
from collections import Counter
import json
from pathlib import Path
import numpy as np
from fractions import Fraction as F
from itertools import product, combinations
from math import comb

if not __debug__:
    raise RuntimeError("Use assertions")

OUT=Path(__file__).resolve().parents[1]/"data/wilson_two_heat_checks.json"


def coefficients(cnt):
    for k in range(160):
        a=F(comb(2*k,k),(k+1)*4**k)
        b=F(comb(2*k+2,k+1),(k+2)*4**(k+1))
        assert (2*k+1)*(a-b)==3*b
        assert F(comb(2*k+2,2),18*(k+1)**2)*(a-b)**2==b*b/((2*k+1)*(2*k+2))
        cnt["cycle_coefficients"]+=1
    for r,u in [(48,8698),(47,8000),(44,7000)]:
        x=F(r*r,57600)
        lo=1-x+x*x/2-x**3/6-F(1,20000)
        assert lo>0 and lo*lo*(1+F(u,100000))>1
        cnt["thresholds"]+=1
    assert 18*20000**2<10**10


def integrate(cnt):
    # Haar on a quaternion scalar via the Chebyshev second-kind rule.
    theta=np.arange(1,49)*np.pi/49
    x,w=np.cos(theta),2./49*np.sin(theta)**2
    xy=x[:,None]*x[None,:]
    ww=w[:,None]*w[None,:]
    G=ww*(1-x[:,None]**2)*(1-x[None,:]**2)
    for e in (-.88,-.44,.21,.64,.84):
        direct=np.sum(ww*(1+e*xy)*np.log1p(e*xy))
        # u=exp(-3ms), v=exp(-3nt) in the two-time integral.
        t,w0=np.polynomial.legendre.leggauss(30)
        value=0.
        for u,wu in zip((1+t)/2,w0/2):
            for v,wv in zip((1+t)/2,w0/2):
                value+=(2./9)*e**2*wu*wv*u*v*np.sum(G/(1+e*u*v*xy)**3)
        assert abs(value-direct)<1.e-11,(direct,value)
        cnt["haar_integrals"]+=1


def mul(u,v):
    u,v=np.broadcast_arrays(u,v)
    return np.concatenate([u[...,:1]*v[...,:1]-np.sum(u[...,1:]*v[...,1:],axis=-1,keepdims=True),
                           u[...,:1]*v[...,1:]+u[...,1:]*v[...,:1]+np.cross(u[...,1:],v[...,1:])],axis=-1)


def inv(x):
    return x*np.array([1.,-1.,-1.,-1.])


def orbit(cnt):
    rng=np.random.default_rng(27)
    g=np.concatenate([np.eye(4),-np.eye(4)])
    t=g[np.array(list(product(range(8),repeat=4)))]
    for _ in range(24):
        a=rng.normal(size=(8,4))
        a/=np.linalg.norm(a,axis=-1)[:,None]
        z=np.ones(len(t))
        X=Y=np.array([1.,0.,0.,0.])
        for i in range(4):
            x,y=a[i],a[4+i]
            X=mul(X,x)
            Y=mul(Y,y)
            z*=4*mul(mul(y,t[:,(i+1)%4]),inv(mul(t[:,i],x)))[:,0]
        assert abs(np.mean(z)-4*X[0]*Y[0])<1.e-11
        cnt["orbit_quadratures"]+=1

def leaf_test(cnt):
    origin=(0,0,0,0)
    top=(1,0,0,0)
    def neighbors(x):
        return {tuple(a+(k==j)*s for j,a in enumerate(x))
                for k in range(4) for s in (-1,1)}
    S=neighbors(origin)|neighbors(top)
    edges={tuple(sorted((x,y))) for x in S for y in neighbors(x)}
    edges.remove((origin,top))
    for k in range(4):
        num=0
        for support in combinations(edges,k):
            degree=Counter((origin,top))
            for a,b in support:
                degree[a]+=1
                degree[b]+=1
            if all(v!=1 or x not in S for x,v in degree.items()):
                num+=1
            cnt["edge_selections"]+=1
        assert num==(6 if k==3 else 0)
        cnt["four_edge_survivors"]+=num




def main():
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument("--write",action="store_true")
    args=p.parse_args()
    cnt=Counter()
    coefficients(cnt)
    integrate(cnt)
    orbit(cnt)
    leaf_test(cnt)
    s=json.dumps({"counts":cnt, "scope":"Finite information calculations only. No Wilson smallness test certified."},sort_keys=True,indent=2)+"\n"
    if args.write:
        OUT.write_text(s)
    assert OUT.read_text()==s
    print(s)


if __name__=="__main__":
    main()

