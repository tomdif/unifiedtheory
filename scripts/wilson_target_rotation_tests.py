"""Random target circles, Haar compression and alternating differences on quaternions."""
import argparse
from collections import Counter
import json
from pathlib import Path
import numpy as np
from itertools import combinations
from scipy.integrate import quad


if not __debug__:
    raise RuntimeError("Use assertions")

OUT=Path(__file__).resolve().parents[1]/"data/wilson_target_rotation_tests.json"


def norm(x):
    return np.sqrt(np.sum(x*x,axis=-1,keepdims=True))


def unit(x):
    return x/norm(x)


def mul(a,b):
    u=a[...,0:1]*b[...,0:1]-np.sum(a[...,1:]*b[...,1:],axis=-1,keepdims=True)
    v=a[...,0:1]*b[...,1:]+a[...,1:]*b[...,0:1]+np.cross(a[...,1:],b[...,1:])
    return np.concatenate([u,v],axis=-1)


def inv(a):
    return a*np.array([1,-1,-1,-1])


def cayley(v):
    t=np.sum(v*v,axis=-1,keepdims=True)*.25
    return np.concatenate([1-t,v],axis=-1)/(1+t)


def rot(y,z,w,t):
    return (y+z+(y-z)*np.cos(t)+norm(y-z)*w*np.sin(t))*.5


def test_rotation(rng,cnt):
    n=256
    y=unit(rng.normal(size=(n,4)))
    z=unit(rng.normal(size=(n,4)))
    v=unit(z-np.sum(z*y,axis=-1,keepdims=True)*y)
    w=rng.normal(size=(n,4))
    w=unit(w-np.sum(y*w,axis=-1,keepdims=True)*y-np.sum(v*w,axis=-1,keepdims=True)*v)
    z[0]=y[0]
    z[1]=-y[1]
    for t in [0.,.02,1.,2.15,np.pi,-np.pi]:
        q=rot(y,z,w,t)
        assert np.max(abs(norm(q)-1.))<1.e-12
        assert np.max(abs(norm(q-z)-norm(y-z)*np.cos(t/2)))<1.e-12
        if abs(t)==np.pi:
            assert np.max(abs(q-z))<1.e-12
        cnt["circle_positions"]+=n
    for t in [.01,.25,.6,1.,1.5,2.5,3.]:
        c=np.cos(t/2)
        for d in [0,2,5,7,12]:
            actual=quad(lambda u:np.sqrt(1-u*u)*u*u*(c*u)**d,0,1,epsabs=1.e-14,epsrel=1.e-12)[0]
            density=quad(lambda v:v**(d+2)*c**(-3)*np.sqrt(max(0.,1-v*v/(c*c))),0,c,
                         epsabs=1.e-14,epsrel=1.e-12)[0]
            assert abs(actual-density)<1.e-12
            cnt["radial_moments"]+=1
    return y,z,w


def f(X):
    x=X[...,0]
    u=X[...,1]
    return x[...,0]*u[...,1]+u[...,2]*u[...,3]**2+x[...,2]*u[...,0]-3*x[...,1]+4


def mixed(y,z,indices):
    out=0.
    for s in range(len(indices)+1):
        for J in combinations(indices,s):
            x=y.copy()
            if s:
                x[list(J)]=z[list(J)]
            out+=(-1)**(len(indices)-s)*f(x)
    return out

def test_diff(rng,samples,cnt):
    support=[(),(0,),(1,),(2,),(3,),(0,1),(0,2),(2,3)]
    for i in range(0,128,4):
        y,z,w=[u[i:i+4] for u in samples]
        val=0.
        for s in range(5):
            for I in combinations(range(4),s):
                g=mixed(y,z,I)
                val+=g
                if I not in support:
                    assert abs(g)<1.e-12
                    cnt["vanishing_differences"]+=1
        assert abs(val-f(z))<1.e-12
        cnt["difference_sums"]+=1
        a=rng.uniform(-1.,1.,size=(4,1))
        def realface(u):
            X=rot(y,z,w,u*a)
            return mul(mul(X[0],X[1]),inv(mul(X[3],X[2])))[0]
        eps=1.e-5
        l=(realface(eps)-realface(-eps))/(2*eps)
        for t in [-2.,-.4,.01,.3,1.]:
            assert abs(realface(t)-realface(0)-l*t)<=2*t*t*float(np.sum(a*a))+1.e-8
            cnt["second_order_checks"]+=1


def main():
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument("--write",action="store_true")
    args=p.parse_args()
    cnt=Counter()
    rng=np.random.default_rng(70806)
    test_diff(rng,test_rotation(rng,cnt),cnt)
    s=json.dumps({"counts":cnt, "scope":"finite diagnostics only"},sort_keys=True,indent=2)+"\n"
    if args.write:
        OUT.write_text(s)
    assert OUT.read_text()==s
    print(s)


if __name__=="__main__":
    main()

