#!/usr/bin/env python3
"""Controls for ONE_BUTTON_SPHERE.md. No libraries beyond NumPy.

The order-12 Samelson theorem is an input. Finite examples illustrate
the consequences, not a numerical computation of a homotopy group.
"""
from pathlib import Path
from math import atan2, pi, comb, degrees
import json
import numpy as np

ROOT=Path(__file__).resolve().parents[1]


def unit(x):
    return x/np.linalg.norm(x,axis=-1,keepdims=True)


def mul(p,q):
    a,v=p[...,0:1],p[...,1:]
    b,w=q[...,0:1],q[...,1:]
    return np.concatenate([a*b-np.sum(v*w,axis=-1,keepdims=True),
                           a*w+b*v+np.cross(v,w)],axis=-1)


def inv(p):
    return p*np.array([1.,-1.,-1.,-1.])


def power(p,k):
    if k<0:
        return power(inv(p),-k)
    ans=np.zeros_like(p)
    ans[...,0]=1.
    for _ in range(k):
        ans=mul(ans,p)
    return ans


def distance(p,q):
    return 2*np.arctan2(np.linalg.norm(p-q,axis=-1),np.linalg.norm(p+q,axis=-1))


def combine(p,q,c):
    bracket=mul(mul(p,q),mul(inv(p),inv(q)))
    return mul(mul(p,q),power(bracket,c))


def binary():
    one,i,j,k=np.eye(4)
    samples=np.linspace(-np.pi,np.pi,301)
    p=np.cos(samples[:,None])*one+np.sin(samples[:,None])*i
    q=np.cos(4.5*samples[:,None])*one+np.sin(4.5*samples[:,None])*i
    rows=[]
    for c in range(12):
        h=lambda x,y: combine(x,y,c)
        np.testing.assert_allclose(h(i,one),i)
        np.testing.assert_allclose(h(one,j),j)
        errors=[]
        for b in (2,3):
            first=power(h(i,j),b)
            second=h(power(i,b),power(j,b))
            np.testing.assert_array_equal(first,-second)
            assert abs(distance(first,second)-pi)<1.e-14
            errors.append(float(distance(power(h(p,q),b),h(power(p,b),power(q,b))).max()))
        assert max(errors)<1.e-12
        rows.append(dict(class_mod_12=c,orthogonal_degrees=[180,180],
                         same_circle_max_error_rad=max(errors)))
    # A small continuous left translation makes the axis tests imperfect
    # but preserves their degrees. It moves the antipodal witness.
    angle=pi/180
    a=np.cos(angle)*one+np.sin(angle)*i
    f=lambda x,y: mul(a,mul(x,y))
    at_first=degrees(distance(power(f(i,j),2),f(power(i,2),power(j,2))))
    # For f(x,y)=a*x*y the exact equation is x*y*a*x*y=-x*x*y*y.
    # Fix x=i. The choice of y can instead be found after changing x.
    x=np.cos(angle/2)*i+np.sin(angle/2)*one
    y=j
    # y*a*x = -x*y is equivalent to conj_y(a*x)=-x.
    assert abs(distance(power(f(x,y),2),f(power(x,2),power(y,2)))-pi)<1.e-12
    return dict(classes=rows,translated=dict(axis_error_deg=1,
                old_witness_deg=at_first,new_witness_deg=180))


def residues():
    # Integral normal form with commutator [x,y]=xyx^-1y^-1.
    def add(u,v):
        m,n,c=u
        a,b,d=v
        return m+a,n+b,(c+d-n*a)%12
    table=[]
    for k in range(2,26):
        found=set()
        for m in range(1,12,2):
            for n in range(1,12,2):
                for c in range(12):
                    p=(0,0,0)
                    for _ in range(k):
                        p=add(p,(m,n,c))
                    r=(p[2]-k*k*c)%12
                    assert r==(-comb(k,2)*(m*n+2*c))%12
                    found.add(r)
        assert (0 in found)==(k%8 in (0,1))
        table.append(dict(button=k,possible=sorted(found)))
    return table


def deform(q,tau,regular):
    # Stretch one imaginary axis. The latitude and pole are unchanged.
    w=q[...,1:]
    r=np.linalg.norm(w,axis=-1,keepdims=True)
    strength=tau*r*r/(r*r+tau*tau) if regular else tau
    target=w.copy()
    target[...,0:1]*=1.+strength
    d=np.linalg.norm(target,axis=-1,keepdims=True)
    return np.concatenate([q[...,0:1],target*r/np.where(d>0,d,1.)],axis=-1)


def smooth_controls():
    e,i,j,k=np.eye(4)
    # Sample directions and logarithmically small polar angles.
    angle=np.linspace(0,pi/2,49)
    U=np.cos(angle[:,None])*i+np.sin(angle[:,None])*j
    t=np.r_[0.,np.geomspace(1.e-6,pi/2,512),np.linspace(pi/2,pi,257)]
    q=(np.cos(t[:,None,None])*e+np.sin(t[:,None,None])*U).reshape((-1,4))
    witness=np.stack([(i+j)/np.sqrt(2),(i-j)/np.sqrt(2)])
    rows=[]
    for l in range(1,9):
        tau=2.**(-l)
        f=lambda x: deform(x,tau,True)
        h=lambda x: deform(x,tau,False)
        def error(F):
            return float(distance(F(mul(q,q)),mul(F(q),F(q))).max())
        defect=error(f)
        assert defect<tau*tau+1.e-13 and error(h)<5.e-14
        assert np.all(distance(f(q),q)<=np.linalg.norm(q[:,1:],axis=-1)**2/2+2.e-14)
        a,b=f(witness)
        floor=(pi/2-distance(a,b))/2
        assert floor>=tau/8 and abs(floor-atan2(tau,2*(1+tau*tau)+tau))<1.e-13
        rows.append(dict(tau=tau,uniform_defect_ceiling_deg=degrees(tau**2),
                         sampled_max_deg=degrees(defect),
                         distance_from_every_isometry_at_least_deg=degrees(floor)))
    return rows


def shell():
    # A relative rotation of two directions in R^4. Surface measure
    # projects to uniform squared radius in the rotating two-plane.
    nodes,weights=np.polynomial.legendre.leggauss(96)
    z=(1+nodes)/2
    rows=[]
    for angle in (0.,15.,30.,45.,60.,75.):
        c=np.cos(angle*pi/180)
        bound=1. if angle==0. else 3*(c**(-5/3)-1)/(5*(1-c))
        check=(weights/2)@(1-(1-c)*z)**(-8/3)
        assert abs(bound-check)<1.e-11
        rows.append(dict(angle=angle,min_shell_ratio=float(bound)))
    return rows


def main():
    result=dict(binary=binary(),residues=residues(),smooth=smooth_controls(),shell=shell())
    path=ROOT/'data'/'one_button_sphere.json'
    path.parent.mkdir(exist_ok=True)
    path.write_text(json.dumps(result,indent=2,allow_nan=False)+'\n')
    print('Quaternion, central residues, continuous distortion and smooth controls passed.')


if __name__=='__main__':
    main()
