#!/usr/bin/env python3
"""Independent controls for the sphere reveal identities. No Wilson gap input or simulation."""
from argparse import ArgumentParser
from pathlib import Path
from math import pi, log, exp
import json
import os

for k in ('VECLIB_MAXIMUM_THREADS','OMP_NUM_THREADS','OPENBLAS_NUM_THREADS'):
    os.environ[k]='1'

import numpy as np
from scipy.integrate import solve_bvp
from scipy.special import ive, kve, roots_legendre, roots_chebyu
from flint import arb as A, ctx

def sphere(n):
    x,q=roots_chebyu(n)
    return x,q*(2/pi)

def w(r):
    r=np.abs(r)
    with np.errstate(divide='ignore',invalid='ignore'):
        return np.where(r>0,2*ive(1,r)*np.exp(r)/r,1.)

def radial(h,ops,n=96,cut=None):
    """L(x) = sum exp(h_i x_0) ops_i on a unit quaternion signal."""
    h=np.asarray(h,dtype=float)
    ops=np.asarray(ops,dtype=float)
    mass=np.trace(ops,axis1=1,axis2=2)
    gram=np.einsum('aij,bij->ab',ops,ops)
    c=w(h)
    A0=c@mass
    G0=np.sqrt(c@gram@c)
    h0=G0/A0
    x,q=sphere(64)
    x=x[:,None]
    def at(r):
        d=2*r*h*x+h*h
        t=np.sqrt(np.maximum(r*r+d,0))
        if np.isinf(r):
            raise ArithmeticError
        if r==0:
            coeff=w(h)
        else:
            coeff=np.exp(d/(t+r))*(ive(1,t)/t)/(ive(1,r)/r)
        # Two components suffice since all tilt axes are collinear.
        factor=ive(2,t)/(ive(1,t)*t)
        means=np.stack([factor*(r*x+h),factor*(r*np.sqrt(1-x*x))],axis=2)
        density=coeff@mass
        b=(coeff@gram)*coeff
        norm2=b.sum(1)
        ratio=np.sqrt(norm2)/density
        # Subtract one common mean before differencing to resolve the r^-2 tail.
        mu=means-means[:,0:1,:]
        avg1=np.einsum('bi,bik->bk',coeff*mass,mu)/density[:,None]
        avg2=np.einsum('bi,bik->bk',b,mu)/norm2[:,None]
        centered=mu-avg2[:,None,:]
        weighted=coeff[:,:,None]*centered
        C=np.einsum('aik,ij,ajk->a',weighted,gram,weighted)/norm2
        d2=np.sum((avg1-avg2)**2,axis=1)
        assert min(C)>-1e-12 and max(C)<1+1e-12
        assert max(ratio)<1+2e-12 and min(ratio)>0
        return (q*density/A0)@np.stack([ratio*C,C-d2,C,ratio,np.log(ratio)],axis=1)
    if cut is None:
        coeff=np.exp(h*x)
        dens=coeff@mass
        ratio=np.sqrt(((coeff@gram)*coeff).sum(1))/dens
        ends=(q*dens/A0)@np.stack([ratio,np.log(ratio)],axis=1)
    else:
        ends=at(cut)[3:]
    direct=ends-np.array([h0,log(h0)])
    nodes,weights=roots_legendre(n)
    acc=np.zeros(3)
    for u,v in zip((nodes+1)/2,weights/2):
        if cut is None:
            r=u/(1-u)
            v/=(1-u)**2
        else:
            r=u*cut
            v*=cut
        kernel=r*ive(1,r)*kve(1,r)
        if cut is not None:
            kernel-=r*ive(1,r)**2*(kve(1,cut)/ive(1,cut))*exp(2*(r-cut))
        assert 0<=kernel<=min(r/2,.5)+1e-12
        acc+=v*kernel*at(r)[:3]
    error=max(np.abs(acc[:2]-direct))
    assert error<2e-9,(n,error,direct,acc)
    return dict(R=cut,initial_ratio=h0,direct=direct.tolist(),integrals=acc.tolist(),
                error=float(error))

def controls():
    # Rank-one endpoint operators and a mixed endpoint family.
    spec=[([-4,0,4],np.array([[1,.3],[.25,1.2]])),
          ([-2.5,0,2.5],np.array([[.8,0],[0,1.1]])),
          ([-6,0,6],np.array([[.4,.8],[.3,1.2]]))]
    cases=[]
    for h,v in spec:
        u,t=v
        matrices=np.array([np.outer(u,u),np.outer(u,t)+np.outer(t,u),np.outer(t,t)])
        for mixed in (False,True):
            if mixed:
                matrices=matrices+np.eye(2)[None,:,:]*np.array([.2,1,.7])[:,None,None]
            rad=[radial(h,matrices,cut=r) for r in (.75,8.,35.,None)]
            assert min(np.diff([row['direct'][0] for row in rad]))>=-1e-12
            if not mixed:
                assert abs(rad[-1]['initial_ratio']+rad[-1]['direct'][0]-1)<2e-13
            cases.append(dict(axes=h,mixed=mixed,tests=rad))
    return cases

def exit_bvp(a,b,c):
    # Two observations +/-1 with weighted projector inner product c.
    # Solve the stopped drift-diffusion problem without the closed form solution.
    def rhs(t,y):
        u=a*np.exp(t)
        v=b*np.exp(-t)
        mu=(u-v)/(u+v)
        denom=u*u+v*v+2*a*b*c
        cross=(u*u+v*v-2*a*b*c)/denom
        C=cross-((u*u-v*v)/denom)**2
        return np.array([y[1], C*y[0]-2*mu*y[1]])
    def boundary(left,right):
        return np.array([left[0]-1,right[0]-1])
    t=np.linspace(-16.,16.,101)
    result=solve_bvp(rhs,boundary,t,np.array([0*t+1,0*t]),tol=1e-10,max_nodes=20000)
    assert result.success
    exact=np.sqrt(a*a+b*b+2*a*b*c)/(a+b)
    num=float(result.sol(0)[0])
    assert abs(num-exact)<1e-9
    return dict(weights=[a,b],overlap_square=c,exact=float(exact),stopped=num)

def field_cutoff(N,b,bits):
    ctx.prec=bits
    p=A.pi()
    m=3*N**3
    d=A(1)/m
    b=A(b)
    k=4
    while (3*b*(1+2/p*(3*A(k)).log())+2*(7*b-(d.log())))/k>=1:
        k+=1
    D=A(1).exp()*k+6*b
    rho=A(1)/20
    R=1
    while True:
        al=3*p*p*D*D/(4*R*(1-rho)**(A(5)/2))*(9*p*p*b*b/(2*rho*R)).exp()
        if al<A(1)/20:
            break
        R*=2
    H=A(65013165841)/10**12
    cap=(1-al)*(1-(-H/2).exp())-al*m*d*d/2
    return dict(N=N,m=m,b=int(b.unique_fmpz()),inv_delta=m,inv_a=k,R=R,
                alpha_upper_1e12=int((al*10**12).ceil().unique_fmpz()),
                J_allowed_1e12=int((cap*10**12).floor().unique_fmpz()))

def wall():
    # Spherical tilted vectors in a real finite transfer space.
    rng=np.random.default_rng(123)
    T=rng.uniform(.1,1,(7,7))
    T=T@T.T+np.eye(7)
    T/=np.linalg.eigvalsh(T)[-1]
    X=rng.normal(size=(7,4))
    X/=np.linalg.norm(X,axis=1)[:,None]
    eps=1.8
    errors=[]
    for n in (1,2,5,7,13,20):
        l,U=np.linalg.eigh(T)
        op=(U*l**(n/2))@U.T
        for angle in (.123,.234,.345):
            def raw(t):
                return np.exp(eps*(X[:,0]*np.cos(t)+X[:,1]*np.sin(t)))
            def q(t):
                f=op@raw(t)
                return f/np.linalg.norm(f)
            v=raw(angle)
            w=v*(-X[:,0]*np.sin(angle)+X[:,1]*np.cos(angle))
            a=U.T@v
            c=U.T@w
            cov=np.sum((l[:,None]*l[None,:])**n*(a[:,None]*c[None,:]-a[None,:]*c[:,None])**2)
            cov/=2*(l**n@a**2)**2
            step=.00001
            error=abs(np.sum(((q(angle+step)-q(angle-step))/(2*step))**2)/eps**2-cov)
            errors.append(error)
    assert max(errors)<1e-9
    return dict(trials=len(errors),max_error=float(max(errors)))

if __name__=='__main__':
    parser=ArgumentParser(description=__doc__)
    parser.add_argument('--write',action='store_true')
    args=parser.parse_args()
    caps=[[field_cutoff(n,b,bits) for n,b in [(1524,3),(4096,4),(2**20,8)]]
          for bits in (160,256)]
    assert caps[0]==caps[1]
    tests=controls()
    record=dict(radial=tests,scalar_bounds=caps[0],wall=wall(),
                gaussian=[exit_bvp(*x) for x in [(1,1,0),(1,1,.3),(.2,2,.9),(3,1,.6)]])
    if args.write:
        path=Path(__file__).resolve().parents[1]/'data/wilson_slice_reveal.json'
        path.write_text(json.dumps(record,indent=2,sort_keys=True,allow_nan=False)+'\n')
    print('worst radial error',max(z['error'] for t in tests for z in t['tests']))
    for key in ('scalar_bounds','wall','gaussian'):
        print(key,record[key])
