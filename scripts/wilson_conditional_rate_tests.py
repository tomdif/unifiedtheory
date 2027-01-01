"""Check the bare box obstruction and localization constants."""
import argparse
from collections import Counter
import json
from pathlib import Path
import numpy as np
from fractions import Fraction as Q
from math import factorial, pi, sqrt
from itertools import product

if not __debug__:
    raise RuntimeError("Use assertions")

OUT=Path(__file__).resolve().parents[1]/"data/wilson_conditional_rate_tests.json"


def atan_bounds(k):
    a=sum(Q((-1)**i,(2*i+1)*k**(2*i+1)) for i in range(16))
    return a,a+Q(1,33*k**33)


def pi_bounds():
    # Tangent addition with angles in the first quadrant.
    a,b=atan_bounds(5)
    c,d=atan_bounds(239)
    p,q=16*a-4*d,16*b-4*c
    assert 3<p<q<Q(22,7)
    z=Q(1,5)
    z=2*z/(1-z*z)
    z=2*z/(1-z*z)
    assert z>1 and (z-Q(1,239))/(1+z*Q(1,239))==1
    return p,q


def sin_bounds(x):
    p,q=pi_bounds()
    l,r=x*p,x*q
    assert 0<l<r<1
    def sn(t,n):
        return sum((-1)**i*t**(2*i+1)/factorial(2*i+1) for i in range(n))
    return sn(l,6),sn(r,7)


def upper_bounds(n,c):
    d=n-1+c
    r=c/d
    p,q=pi_bounds()
    a,b=sin_bounds(r)
    e,f=sin_bounds((c-1)/d)
    g,h=sin_bounds(1/d)
    jl=n*r+a*e/(q*h)
    jr=n*r+b*f/(p*g)
    assert 0<jl<jr<2
    return n*r**3*jl**3,n*r**3*jr**3


def thresholds(cnt):
    tab=json.loads((OUT.parent/"wilson_cube_threshold_checks.json").read_text())
    assert sorted(map(int,tab))==[6,8,10,12,16,20,24,32,48,64]
    for sn,row in tab.items():
        n=int(sn)
        a=Q(row["critical"])
        v=row["rates"]
        # Recreate beta/B_0 directly from the recorded correction.
        assert len(v)==n
        beta=1+sum(map(Q,row["coefficients"]))-Q(row["alpha"])
        den=Q(sum(v)**2,n*sum(t*t for t in v))**4
        assert beta==Q(row["beta"]) and beta/den==a
        c=Q(3,2)
        d=n-1+c
        r=c/d
        l,u=upper_bounds(n,c)
        assert 1/(1+Q(2,3)*(d/(c-1))**2)<l<u<16*r**2<a
        cnt["exact thresholds"]+=1
        if n>=24:
            assert Q(64,(n+1)**2)<a
            cnt["all widths via multiplicity"]+=1
        if n==32:
            assert Q(10616,10**6)<l<u<Q(10618,10**6)
            assert 16*r**2==Q(144,4225)<Q(3409,100000)
            assert Q(64,1089)<Q(5877,100000)<Q(62415,10**6)<a
            cnt["bracket at n=32"]+=1


def partition(n,L,w):
    m=(n-1)*L+w
    d=min(L,w-L+1)
    p=np.zeros((m,n))
    x=np.arange(1,m+1)
    p[:,0]=1
    for j in range(n-1):
        a=np.clip((x-(j+1)*L)/d,0.,1.)
        f=np.sin(pi*a/2)**2
        p[:,j]-=f
        p[:,j+1]+=f
    assert np.allclose(p.sum(axis=1),1.,rtol=0.,atol=1.e-14)
    assert p.min()>=-2.e-15
    for j in range(n):
        sel=(x<1+j*L)|(x>j*L+w)
        assert np.max(np.abs(p[sel,j]))<1.e-14
    return p,d


def profiles(cnt):
    for n,L in product([2,3,6,12,32],[3,5,9,24]):
        for w in range(L+1,2*L+1):
            p,d=partition(n,L,w)
            for a in [1,0.8,0.5,0.25,0.125]:
                tail=np.sqrt(np.maximum(0,1-a*(p*p).sum(axis=1)))
                c=np.column_stack([sqrt(a)*p,tail])
                assert np.allclose((c*c).sum(axis=1),1,atol=5e-15,rtol=0)
                assert np.linalg.norm(np.diff(c,axis=0),axis=1).max()<=pi/(sqrt(2)*d)+1e-13
                cnt["completed profiles"]+=1


def flat(cnt):
    # Exact row computation of d1^* d1+d0 d0^* on relative links.
    def shift(x,i,h=1):
        return x[:i]+(x[i]+h,)+x[i+1:]
    for m in [1,2,3,4,5]:
        I=set(product(range(1,m+1),repeat=4))
        F={(x,i) for x in I for i in range(4)}|{(shift(x,i,-1),i) for x in I for i in range(4)}
        T={e:Counter() for e in F}
        def add(pairs):
            pairs=[(e,a) for e,a in pairs if e in F]
            for e,a in pairs:
                for f,b in pairs:
                    T[e][f]+=a*b
        for x in I:
            add([((x,j),1) for j in range(4)]+[((shift(x,j,-1),j),-1) for j in range(4)])
        for x in product(range(m+2),repeat=4):
            for i in range(4):
                for j in range(i+1,4):
                    if max(x[i],x[j])<=m:
                        add([((x,i),1),((shift(x,i),j),1),((shift(x,j),i),-1),((x,j),-1)])
        for e in F:
            x,i=e
            lap=Counter({e:8-(x[i] in [0,m])})
            for j,h in product(range(4),[-1,1]):
                f=(shift(x,j,h),i)
                if f in F:
                    lap[f]-=1
            assert all(T[e][f]==lap[f] for f in set(T[e])|set(lap))
            cnt["integer relative Laplacian rows"]+=1


def main():
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument("--write",action="store_true")
    args=p.parse_args()
    cnt=Counter()
    thresholds(cnt)
    profiles(cnt)
    flat(cnt)
    s=json.dumps({"counts":cnt, "scope":"exact rational comparisons and integer Laplacian rows, numerical partition diagnostics"},sort_keys=True,indent=2)+"\n"
    if args.write:
        OUT.write_text(s)
    assert OUT.read_text()==s
    print(s)


if __name__=="__main__":
    main()

