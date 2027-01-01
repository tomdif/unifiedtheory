"""Finite conditional gauge derivatives, Gaussian Stein factors, and stationary rate identities."""
import argparse
from collections import Counter
import json
from pathlib import Path
import numpy as np
from fractions import Fraction as Q
from wilson_relative_coulomb_tests import cube,block,cross

if not __debug__:
    raise RuntimeError("Use assertions")

OUT=Path(__file__).resolve().parents[1]/"data/wilson_relative_response_tests.json"


def gauge(cnt):
    rng=np.random.default_rng(866)
    for d,m in ((3,2),(4,1),(4,2)):
        d0,_,free,_,vi=cube(d,m)
        D=np.kron(d0,np.eye(3))
        P=np.eye(len(D))-D@np.linalg.solve(D.T@D,D.T)
        a=P@rng.normal(size=len(D))
        a/=np.linalg.norm(a)
        v=rng.normal(size=len(D))
        for scale in (1e-5,.01,.18):
            X=scale*(P@rng.normal(size=len(D))).reshape(-1,3)
            T=np.zeros_like(D)
            L=[]
            for j,((x,i),w) in enumerate(zip(free,X)):
                B=2*cross(w)
                t=2*np.linalg.norm(w)
                R=np.eye(3)+.5*np.sinc(t/(2*np.pi))**2*B+(t-np.sin(t))/t**3*B@B
                L.append(R)
                ij=slice(3*j,3*j+3)
                T[ij]=np.linalg.solve(R,D[ij])
                y=tuple(x[r]+(r==i) for r in range(d))
                if y in vi:
                    T[ij,3*vi[y]:3*vi[y]+3]+=B
            L=block(L)
            xi=np.linalg.solve(L,v)
            theta=np.linalg.solve(D.T@T,D.T@xi)
            dot=xi-T@theta
            assert np.linalg.norm(D.T@dot)<1e-10
            # Compare scalar differential to dual solution.
            grad=np.linalg.solve(L.T,a-D@np.linalg.solve(T.T@D,T.T@a))
            assert abs(grad@v-a@dot)<1e-10
            assert np.linalg.norm(grad@L@T)<1e-10
            assert np.linalg.norm(P@L.T@grad-a)<1e-10
            cnt["gauge_direction_and_dual"]+=1


def rates(cnt):
    rng=np.random.default_rng(971)
    for i in range(48):
        K=rng.uniform(.01,.32)
        w=np.exp(rng.uniform(-13,2,30))
        C=1/(w+K)
        j=K*w*C
        a=np.sqrt(K*C)
        assert np.max(abs(C*np.sqrt(w)+a*K*C/np.sqrt(j)-1/np.sqrt(w)))<1e-10
        cnt["two_level_stein_factors"]+=1
        n=rng.integers(8,100)
        rates=rng.uniform(0,100,n)
        mass=rng.uniform(0,1,n)
        mass/=sum(mass)
        r=rng.uniform(.1,20)
        t=rng.uniform(.1,1)
        sem=np.exp(-t*rates)
        perturb=mass@(sem-np.exp(-t*r))**2
        rho=.3
        tail=np.sum(mass[abs(rates-r)>rho])
        assert perturb+1e-11>=tail*np.exp(-2*t*r)*(1-np.exp(-t*rho))**2
        cnt["laplace_window_bounds"]+=1

    B=Q(1,2000)
    A=Q(1,5000)
    increment=2*(A+B)
    small=-Q(3,2000)
    assert increment==Q(7,5000)
    assert small+B+Q(1,1000)==0
    assert Q(3,4)*small+Q(1,4)*increment==-Q(31,40000)
    assert -Q(31,40000)<-Q(3,4000)
    cnt["curvature_powers"]+=4


def main():
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument("--write",action="store_true")
    args=p.parse_args()
    cnt=Counter()
    gauge(cnt)
    rates(cnt)
    s=json.dumps({"counts":cnt, "scope":"finite diagnostics only"},sort_keys=True,indent=2)+"\n"
    if args.write:
        OUT.write_text(s)
    assert OUT.read_text()==s
    print(s)


if __name__=="__main__":
    main()

