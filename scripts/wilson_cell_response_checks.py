"""D4 exit profiles, finite projected Gibbs estimates and Gaussian controls."""
import argparse
from collections import Counter
import json
from pathlib import Path
import numpy as np
from fractions import Fraction as F
from itertools import product
from math import isqrt, lcm
import sympy as sp

if not __debug__:
    raise RuntimeError("Use assertions")

OUT=Path(__file__).resolve().parents[1]/"data/wilson_cell_response_checks.json"


def norm(x):
    return sum(t*t for t in x)


def ball(n):
    m=isqrt(2*n)
    return [x for x in product(range(-m,m+1),repeat=4)
            if sum(x)%2==0 and norm(x)<=2*n]


def plus(x,y):
    return tuple(a+b for a,b in zip(x,y))


def orbit(x):
    return tuple(sorted(map(abs,x)))


roots=[x for x in ball(1) if norm(x)==2]
assert len(roots)==24 and sum(bool(x[0]) for x in roots)==12


def exit_profile(n,cnt):
    d=ball(n)
    orbits=sorted(set(map(orbit,d)))
    A=24*sp.eye(len(orbits))
    for i,v in enumerate(orbits):
        for u in roots:
            w=orbit(plus(u,v))
            if w in orbits:
                A[i,orbits.index(w)]-=1
    p=dict(zip(orbits,[F(int(x.p),int(x.q)) for x in A.inv()*(24*sp.ones(len(orbits),1))]))
    den=lcm(*(x.denominator for x in p.values()))
    f={x:int(p[orbit(x)]*den) for x in d}
    for x,val in f.items():
        assert 24*(val-den)==sum(f.get(plus(x,u),0) for u in roots)
        cnt["walk_equations"]+=1
    S=sum(f.values())
    M=sum(v*v for v in f.values())
    c=M-S*den
    if n==1:
        assert F(S,den)==F(128,3) and F(c,den**2)==F(280,9)
    if n<=6:
        C=Counter()
        for (a,b,h,z),w in f.items():
            for (j,k,l,m),v in f.items():
                C[(a-j,b-k,h-l,z-m)]+=w*v
        c2=C[(2,0,0,0)]
        assert c2+M>=2*c and M>c>0
        for x,y in C.items():
            if not norm(x):
                assert y==M
            else:
                assert y<=c
            if norm(x)==2:
                assert y==c
            if norm(x)==4:
                assert y==c2
            cnt["autocorrelation_offsets"]+=1
    return d,np.array([f[x]/den for x in d])


def gaussian(d,p,cnt):
    X=np.array(d)
    W=(np.sum((X[:,None,:]-X[None,:,:])**2,axis=2)==2)/24.
    for eps in (0.,0.01,0.4):
        B=(1+eps)*np.eye(len(p))-W
        L=np.linalg.cholesky(B)
        A=(L.T*p)@L/(1+eps)
        u=np.linalg.solve(L,np.ones(len(p)))
        assert min(np.linalg.eigvalsh(A))>=(1+eps*min(p))/(1+eps)-1.e-10
        vals=[u@u,u@A@np.linalg.solve(np.eye(len(p))+A,u),
              u@(2*A-A@A)@u]
        if not eps:
            assert np.allclose(vals,[sum(p),sum(p)/2,sum(p)],atol=1.e-9,rtol=0)
        else:
            assert vals[0]*(1+eps)<sum(p)
        cnt["finite_gaussian_patches"]+=1


def gibbs(cnt):
    rng=np.random.default_rng(23764)
    # Eight main labels around the origin, two auxiliary spins with
    # centers 0 and (1,1,1,1)/2. Subtract e_1 for D4 coordinates.
    centers=np.vstack((np.eye(4,dtype=int),-np.eye(4,dtype=int)))
    near=(np.sum((centers[:,None]-centers[None,:])**2,axis=2)==2)
    near2=(np.sum((centers[:,None]-centers[None,:])**2,axis=2)==4)
    n=10
    z=2*((np.arange(1<<n)[:,None]>>np.arange(n))&1)-1
    def mean(x,j):
        flip=np.arange(1<<n)^(1<<j)
        weight=(m/(m+m[flip]))[:,None]
        return weight*x+(1-weight)*x[flip]
    def P(x):
        return mean(mean(x,8),9)
    for b in (0.1,0.4,1.,2.):
        C=np.zeros((10,10))
        C[:8,:8]=np.triu(near)
        C[:8,8]=1
        C[:4,9]=1
        C*=rng.normal(size=C.shape)
        l=b*(np.sum((z@C)*z,axis=1)+z@rng.normal(size=n))
        m=np.exp(l-l.max())
        m/=sum(m)
        for _ in range(12):
            h=np.tile(rng.normal(size=256),4)[:,None]
            q=np.hstack([h-mean(h,i) for i in range(8)])
            T=P(q)
            a=mean(q,9)-T
            a2=mean(q,8)-T
            both=q-T-a-a2
            def gram(x):
                return x.T@(m[:,None]*x)
            assert np.allclose(T,mean(mean(q,9),8),atol=1.e-12)
            assert np.allclose(gram(q),gram(T)+gram(a)+gram(a2)+gram(both),atol=1.e-11)
            assert np.max(abs(a2[:,4:]))<1.e-10
            assert np.min(gram(q)[near2])>=-1.e-11
            assert np.min((gram(T)+gram(a))[near2])>=-1.e-11
            # Autocorrelation on this star for the 25-point profile.
            M=F(664,9)
            c=F(280,9)
            c2=F(150,9)
            mat=np.eye(8)*float(M)+near*float(c)+near2*float(c2)
            assert np.sum(gram(T)*mat)<=float(c)*np.sum(gram(T))+float(M-c)*np.trace(gram(q))+1.e-10
            cnt["two_ball_gibbs_tests"]+=1


def main():
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument("--write",action="store_true")
    args=p.parse_args()
    cnt=Counter()
    for n in range(1,9):
        d,p=exit_profile(n,cnt)
        if n<=3:
            gaussian(d,p,cnt)
    pts=ball(38)
    assert sum(max(0,19-norm(x)//2) for x in pts)==22507
    assert len(pts)==14449
    cnt["padded_labels"]=len(pts)
    from itertools import combinations_with_replacement
    for v in combinations_with_replacement(range(64,-1,-1),4):
        if not 64>=v[0]>=v[1]>=v[2]>=v[3] or v[0]+v[1]>64:
            continue
        if v[0]<=61 and sum(v)<=122:
            cnt["normalized_grid_main"]+=1
        else:
            assert min(norm(plus(v,(-64,0,0,0))),norm(plus(v,(-32,)*4)))<=14**2
            cnt["normalized_grid_ball"]+=1
    gibbs(cnt)
    s=json.dumps({"counts":cnt, "scope":"D4 profiles and finite comparisons only. No continuum test verified."},sort_keys=True,indent=2)+"\n"
    if args.write:
        OUT.write_text(s)
    assert OUT.read_text()==s
    print(s)


if __name__=="__main__":
    main()

