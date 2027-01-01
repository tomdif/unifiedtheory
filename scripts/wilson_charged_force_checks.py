"""Deterministic finite checks of the column identities and spectral estimates."""
import argparse
from collections import Counter
import json
from pathlib import Path
import numpy as np
from itertools import product, permutations
from math import factorial
from numpy.polynomial.legendre import leggauss
from scipy.special import ive, iv, ivp

if not __debug__:
    raise RuntimeError("Use assertions")

OUT=Path(__file__).resolve().parents[1]/"data/wilson_charged_force_checks.json"


def sphere(c):
    # 600-cell. Check every degree-ten moment, hence all even degrees <= 10.
    pts=list(np.eye(4))+list(-np.eye(4))
    pts.extend(np.array(a)*0.5 for a in product((-1,1),repeat=4))
    g=(1+5**0.5)/2
    for p in permutations(range(4)):
        if sum(p[j]>p[i] for i in range(4) for j in range(i))%2:
            continue
        for x,y,z in product((-1,1),repeat=3):
            pts.append(0.5*np.array([0,x,g*y,z/g])[list(p)])
    a=np.array(pts)
    assert len(set(map(tuple,a)))==120
    assert set(map(tuple,a))==set(map(tuple,-a))
    assert np.max(abs(np.linalg.norm(a,axis=1)-1))<1e-14
    for u in product(range(11),repeat=4):
        if sum(u)!=10:
            continue
        exact=0.
        if all(s%2==0 for s in u):
            exact=1/factorial(6)
            for s in u:
                exact*=factorial(s)/factorial(s//2)/2**s
        assert abs(np.mean(np.prod(a**u,axis=1))-exact)<2e-15
        c['spherical moments']+=1
    return a


def mul(x,y):
    x,y=np.broadcast_arrays(x,y)
    return np.concatenate(((x[...,0]*y[...,0]-np.sum(x[...,1:]*y[...,1:],axis=-1))[...,None],
        x[...,0,None]*y[...,1:]+x[...,1:]*y[...,0,None]+np.cross(x[...,1:],y[...,1:])),axis=-1)


def inv(x):
    return x*np.array([1.,-1.,-1.,-1.])


def unit(r,n):
    x=r.standard_normal((n,4))
    return x/np.linalg.norm(x,axis=1)[:,None]


def deriv(x):
    return mul(np.eye(4)[None,1:],x[:,None,:])


def central(b,x,d=0):
    # Q and its first two derivatives by positive Gaussian quadrature in t.
    u,w=leggauss(48)
    t=b*(u+1)/2
    a=w*ive(1,t)/(2*b*ive(1,b))*(t-b)**d
    return sum(s*np.exp((r-b)*(1+x)) for r,s in zip(t,a))


def radial(c):
    u,w=leggauss(96)
    x=np.linspace(-1,1,25)
    for b in [0.05,0.4,1.,1.5,6.,19.,64.]:
        m=ive(2,b)/ive(1,b)
        q=[central(b,x,d) for d in range(3)]
        assert np.min(q[0])>0 and np.max(q[0])<2/b
        lap=(1-x*x)*(b*b*q[0]+2*b*q[1]+q[2])-3*x*(b*q[0]+q[1])
        assert np.max(abs(lap+x-m))<2.e-11
        c['radial inverses']+=len(x)
        t=b*(u+1)/2
        for l in range(17):
            v=np.sum(w*ive(1,t)*ive(l+1,t)*np.exp(2*(t-b))/t)/(2*ive(1,b)*ive(l+1,b))
            if l==0:
                v0=v
            assert 1/(b*(l+2*b+2))<=v<=v0+1e-9
            z=ivp(l+1,b)/iv(l+1,b)-1/b
            assert abs(l*(l+2)*v-z+m)<2.e-9
            if l==2:
                assert 0<ive(3,b)/ive(1,b)<=(2*b)/(2*b+7)+1e-14
            c['harmonic scores']+=1


def line(c,r,p,b,k):
    # Open spatial-link column. Keep both outside endpoints, all temporal
    # connectors, and all other spatial links fixed. Times i=0,..,2k+3
    # correspond to -k-1,..,k+2 in the note.
    n=2*k+4
    pts=[unit(r,1)]+[mul(p,x) for x in unit(r,n-2)]+[unit(r,1)]
    u,w=unit(r,n-1),unit(r,n-1)
    frames=[np.array([1.,0,0,0])]
    for v in u:
        frames.append(mul(frames[-1],v))
    def lift(i,f):
        h=mul(inv(frames[k+1]),frames[i])
        return mul(mul(h,np.concatenate([np.zeros_like(f[...,:1]),f],axis=-1)),inv(h))[...,1:]
    x=[]
    F=[]
    for i in range(n-1):
        y=mul(mul(u[i],pts[i+1]),inv(w[i]))
        x.append(pts[i]@y.T)
        F.append(lift(i,b*np.einsum('iad,jd->ija',deriv(pts[i]),y)))
    s=[unit(r,4).sum(axis=0) for _ in pts]
    a=[t@h/4 for t,h in zip(pts,s)]
    B=[lift(i,b*(deriv(t)@h)/2) for i,(t,h) in enumerate(zip(pts,s))]
    weights=[np.exp(4*b*v)/len(v) for v in a]
    kernels=[np.exp(b*z) for z in x]
    left=[weights[0]]
    right=[weights[-1]]
    for i in range(n-1):
        left.append((left[-1]@kernels[i])*weights[i+1])
        j=n-2-i
        right.append((kernels[j]@right[-1])*weights[j])
    right=right[::-1]
    i=k+1
    pair=left[i][:,None]*kernels[i]*right[i+1][None,:]
    pair/=pair.sum()
    # Conditional means of the two full sums, traversed from the exterior.
    l=-F[0][0]
    for j in range(1,i):
        v=left[j][:,None]*kernels[j]
        l=(v.T@(l+2*B[j]))/v.sum(axis=0)[:,None]
    rr=F[-1][:,0]
    for j in range(n-2,i+1,-1):
        v=kernels[j-1]*right[j][None,:]
        rr=(v@(rr+2*B[j]))/v.sum(axis=1)[:,None]
    lhs=3*b*pair.sum(axis=1)@a[i]
    # l, rr omit the two center spatial forces. The backward term l
    # is already at time 0. The forward term for (8) must include time 1
    # but end at F_k, one step earlier than (9).
    rf=F[n-3]
    v=kernels[n-3]*right[n-2][None,:]
    f=(rf*v[...,None]).sum(axis=1)/v.sum(axis=1)[:,None]
    for j in range(n-4,i-1,-1):
        v=kernels[j]*right[j+1][None,:]
        f=(v@(f+2*B[j+1]))/v.sum(axis=1)[:,None]
    rhs=pair.sum(axis=1)@np.sum(B[i]*(B[i]+(l+f)/2),axis=-1)
    assert abs(lhs-rhs)<5e-8,(k,b,'magnetic',lhs,rhs)
    expected=np.sum(pair*x[i])-ive(2,b)/ive(1,b)
    calc=np.sum(pair*central(b,x[i])*((l+2*B[i])@(rr+2*B[i+1]).T))
    assert abs(calc-expected)<5e-8,(k,b,'kinetic',expected,calc)
    c['magnetic columns']+=1
    c['kinetic columns']+=1

def spectrum(c,r,p,b):
    # Fixed one-link magnetic source, breaking gauge symmetry. The exact
    # commutator and virial rule still apply. No charged norm is assumed here.
    n=len(p)
    h=unit(r,4).sum(axis=0)
    x=p@p.T
    mag=p@h
    mv=np.exp(b*mag/2)
    T=np.exp(b*x)*mv[:,None]*mv[None,:]/n
    eig,U=np.linalg.eigh(T)
    rho=eig[-1]
    psi=U[:,-1]
    if psi[0]<0:
        psi=-psi
    assert psi.min()>0
    P=T*psi[None,:]/(rho*psi[:,None])
    B=b*(deriv(p)@h)/2
    F=b*np.einsum('iad,jd->ija',deriv(p),p)
    d=psi[:,None]*(B+(P[:,:,None]*F).sum(axis=1))
    coef=U.T@d
    force=U.T@(B*psi[:,None])
    z=eig/rho
    assert np.max(abs((1-z[:,None])*coef-(1+z[:,None])*force))<5.e-8
    assert abs(3*b/4*((psi*psi)@mag)-np.sum(d*B*psi[:,None]))<5.e-8
    mu=np.sum(psi[:,None]*T*psi[None,:]*x)/rho
    m=ive(2,b)/ive(1,b)
    v=d+B*psi[:,None]
    q=T*central(b,x)
    check=np.sum(v*(q@v))/rho
    assert abs((mu-m)-check)<5.e-8,(mu-m,check)
    cas=3*b*x-b*b*(1-x*x)
    modeled=np.sum(4*z[:,None]*coef**2/(1+z[:,None])**2)
    direct=(psi@(T*cas)@psi)/rho
    assert abs(direct-modeled)<5.e-8
    c['single-link spectral identities']+=4
    for j in range(2,8):
        v=U[:,-j]
        f=v/psi
        # Differentiate the interpolated transfer on the first variable.
        df=(P[:,:,None]*(f[None,:,None]-z[-j]*f[:,None,None])*F).sum(axis=1)/z[-j]
        assert np.sum((psi[:,None]*(P@df))**2)<=18*b*(1-z[-j]**2)+1e-7
        c['projected gradient bounds']+=1


def main():
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument("--write",action="store_true")
    args=p.parse_args()
    cnt=Counter()
    p=sphere(cnt)
    r=np.random.default_rng(9127531)
    radial(cnt)
    for b in [0.09,0.14,0.19,0.22]:
        for k in range(5):
            line(cnt,r,p,b,k)
        spectrum(cnt,r,p,b)
    s=json.dumps({"counts":cnt, "scope":"Deterministic quadrature and finite-dimensional checks. The sources in the spectral control break gauge symmetry. No estimate of a neutral gap."},sort_keys=True,indent=2)+"\n"
    if args.write:
        OUT.write_text(s)
    assert OUT.read_text()==s
    print(s)


if __name__=="__main__":
    main()

