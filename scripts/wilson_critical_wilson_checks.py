"""Finite controls for the critical Wilson moment and charge estimates."""
import argparse
from collections import Counter
import json
from pathlib import Path
import numpy as np
from itertools import product
from math import pi

if not __debug__:
    raise RuntimeError("Use assertions")

OUT=Path(__file__).resolve().parents[1]/"data/wilson_critical_wilson_checks.json"


def pair_spectrum(beta,n):
    # Aligned A=B=5e. Integrate relative S2 angles analytically and discretize
    # latitude in [0,pi]. The three kernels correspond to angular l=0,1,2.
    x,w=np.polynomial.legendre.leggauss(n)
    theta=(x+1)*pi/2
    c=np.cos(theta)
    s=np.sin(theta)
    m=np.log(w*s*s)
    t=beta*np.outer(s,s)
    logz=t+np.log(-np.expm1(-2*t))-np.log(2*t)
    ll=beta*(5*(c[:,None]+c[None,:])+np.outer(c,c)-11)
    ll+=m[:,None]+m[None,:]+logz
    logp=np.logaddexp.reduce(ll,axis=1)
    K=np.exp(ll-(logp[:,None]+logp[None,:])/2)
    L1=1/np.tanh(t)-1/t
    L2=1-3*L1/t
    mask=t<0.03
    u=t[mask]
    L1[mask]=u*(1/3-u**2/45+2*u**4/945-u**6/4725)
    L2[mask]=u**2*(1/15-2*u**2/315+u**4/1575)
    spec=[np.linalg.svd(mat,compute_uv=False) for mat in (K,K*L1,K*L2)]
    assert abs(spec[0][0]-1)<2e-10
    return np.array([spec[1][0],spec[0][1],spec[2][0],spec[1][1]])


def pair_checks(cnt):
    for beta in [1,2,4,8,16,32,64,128,256]:
        v=pair_spectrum(beta,96)
        v2=pair_spectrum(beta,144)
        np.testing.assert_allclose(v,v2,atol=2e-8,rtol=5e-7)
        assert v[0]>max(v[1:]) and max(v[1:])<0.06
        assert abs(v[0]-1/6)<0.08/beta
        assert max(abs(v[1:3]-1/36))<0.04/beta
        cnt["latitude_spectrum_comparisons"]+=1


def link_geometry(cnt):
    # Twice the midpoint displacement. Index by axis and twice midpoint.
    unit=np.eye(4,dtype=int)
    for mu in range(4):
        i=unit[mu]
        offsets=[]
        for nu in range(4):
            if mu==nu:
                continue
            for sign in [-1,1]:
                offsets.extend([(mu,nu,i+2*sign*unit[nu]),
                                (nu,nu,sign*unit[nu]),
                                (nu,nu,2*i+sign*unit[nu])])
        assert len(offsets)==18
        for axis,nu,j in offsets:
            assert sum((i-j)**2)==(4 if axis==mu else 2)
            for t in range(4):
                if t in (mu,nu):
                    continue
                for sign in [-1,1]:
                    k=i+2*sign*unit[t]
                    assert sum((i-k)**2)==4
                    assert sum((k-j)**2) >= 6
                    cnt["third_link_choices"]+=1
            for a in product(range(-2,3),repeat=4):
                r=2*np.array(a)+unit[0]
                wi=4+sum((r-i)**2)
                wj=4+sum((r-j)**2)
                assert wi<=3*wj and wj<=3*wi
                cnt["neighbor_weight_pairs"]+=1

def mul(x,y):
    return np.r_[x[0]*y[0]-x[1:]@y[1:],
                  x[0]*y[1:]+y[0]*x[1:]+np.cross(x[1:],y[1:])]


def inv(x):
    return np.r_[x[0],-x[1:]]


def triples(cnt,rng):
    def unit():
        x=rng.normal(size=4)
        return x/np.linalg.norm(x)
    for _ in range(180):
        i,j,l,r,m=[unit() for _ in range(5)]
        V=mul(mul(l,j),inv(r))
        M=mul(mul(l,m),inv(r))
        back=mul(mul(l,mul(j,inv(m))),inv(l))
        np.testing.assert_allclose(mul(V,inv(M)),back,atol=2.e-14)
        face=mul(mul(mul(i,r),inv(j)),inv(l))
        assert abs(face[0]-i@V)<1.e-14
        x=unit()
        y=unit()
        b=unit()
        A=6*i-j
        B=6*j-i
        def price(u,v):
            return A@u+B@v+u@v
        dx=x-i
        dy=y-j
        assert abs(price(x,y)-price(i,j)+3*(dx@dx+dy@dy)-dx@dy)<1.e-13
        def coeff(g):
            return mul(mul(g,b),inv(g))[1:]
        cas=0.
        eps=1.e-5
        for e in np.eye(3):
            v=(coeff(np.r_[np.cos(eps),np.sin(eps)*e])-
               coeff(np.r_[np.cos(eps),-np.sin(eps)*e]))/(2*eps)
            cas+=v@v
        assert abs(cas-8*(b[1:]@b[1:]))<2.e-8
        cnt["quaternion_frame_and_charge_samples"]+=1


def virial(cnt,rng):
    for n in range(3,32):
        x=rng.normal(size=(n,4))
        f=rng.normal(size=n)
        K=rng.normal(size=(n,n))
        K=K+K.T
        d=x[None,:,:]-x[:,None,:]
        v=x*f[:,None]
        dv=v[None,:,:]-v[:,None,:]
        linear=np.sum(K[:,:,None]*d*dv)
        assert abs(linear+2*np.sum(K[:,:,None]*d*v[:,None,:]))<2e-10
        change=x[None,:,:]*(f[None,:]-f[:,None])[:,:,None]
        np.testing.assert_allclose(dv,d*f[:,None,None]+change,atol=1e-13)
        cnt["symmetrized_moment_systems"]+=1


def main():
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument("--write",action="store_true")
    args=p.parse_args()
    cnt=Counter()
    rng=np.random.default_rng(681230)
    pair_checks(cnt)
    link_geometry(cnt)
    triples(cnt,rng)
    virial(cnt,rng)
    s=json.dumps({"counts":cnt, "scope":"finite identities and aligned two-spin quadratures only"},sort_keys=True,indent=2)+"\n"
    if args.write:
        OUT.write_text(s)
    assert OUT.read_text()==s
    print(s)


if __name__=="__main__":
    main()

