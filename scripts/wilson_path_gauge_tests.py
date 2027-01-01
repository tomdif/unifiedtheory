"""Uniform overlap increments, lazy averaging and the finite gauge correction."""
import argparse
from collections import Counter
import json
from pathlib import Path
import numpy as np
from fractions import Fraction
from math import comb
from scipy.spatial.transform import Rotation

if not __debug__:
    raise RuntimeError("Use assertions")

OUT=Path(__file__).resolve().parents[1]/"data/wilson_path_gauge_tests.json"


def lazy(cnt):
    for n in range(81):
        p=[Fraction(comb(2*n,n+j),4**n) for j in range(n+1)]+[Fraction(0)]
        weights=[(2*j+1)*(p[j]-p[j+1]) for j in range(n+1)]
        assert sum(weights)==1 and min(weights)>=0
        for k in range(n+1):
            assert sum(weights[j]/(2*j+1) for j in range(k,n+1))==p[k]
            cnt["exact_mixture_atoms"]+=1
        assert sum(float(a)*(2*j+1)**(-3/8) for j,a in enumerate(weights))<=float(p[0])**(3/8)+1e-12
        cnt["average_power_bounds"]+=1
    for s in (3,6,12,24):
        for j in range(1,s+1):
            a=2*s-1
            assert 0<=a**4-(a-j)**4<=4*j*a**3
            cnt["overlap_losses"]+=1


def gauge(cnt):
    rng=np.random.default_rng(625741)
    n=5
    X=rng.normal(size=(4,n,n,n,n,3))
    d=lambda t,i:np.roll(t,-1,axis=i)-t
    dt=lambda t,i:np.roll(t,1,axis=i)-t
    H=lambda t:t-sum(dt(d(t,i),i) for i in range(4))/16
    for k in (1,3,9,25):
        def L(t):
            w=0.
            for _ in range(k):
                w+=t/16
                t=H(t)
            return w
        phi=L(sum(dt(X[i],i) for i in range(4)))
        C=np.stack([sum(dt(L(d(X[j],i)-d(X[i],j)),i)
                          for i in range(4)) for j in range(4)])
        expected=np.stack([X[i]-d(phi,i) for i in range(4)])
        for i in range(4):
            low=X[i]
            for _ in range(k):
                low=H(low)
            assert np.max(abs(C[i]+low-expected[i]))<1e-11
            cnt["finite_hodge_decompositions"]+=1
        # Compare actual quaternion conjugation by the linear potential.
        def exp(a):
            return Rotation.from_rotvec(2*a.reshape(-1,3))
        for i in range(4):
            errors=[]
            for h in (1.e-3,1.e-4):
                g=exp(h*phi)
                u=g*exp(h*X[i])*exp(-h*np.roll(phi,-1,axis=i))
                a=u.as_quat()
                y=a[:,:3]*np.sign(a[:,3:])/h
                errors.append(np.linalg.norm(y.reshape(X[i].shape)-expected[i]))
            assert errors[1]<.11*errors[0]
            cnt["nonlinear_first_order_gauge_changes"]+=1


def main():
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument("--write",action="store_true")
    args=p.parse_args()
    cnt=Counter()
    lazy(cnt)
    gauge(cnt)
    s=json.dumps({"counts":cnt, "scope":"finite diagnostics only"},sort_keys=True,indent=2)+"\n"
    if args.write:
        OUT.write_text(s)
    assert OUT.read_text()==s
    print(s)


if __name__=="__main__":
    main()

