"""Test the regulated Ward identity on a four-edge cycle with independent cutoffs."""
import argparse
from collections import Counter
import json
from pathlib import Path
import numpy as np
from itertools import product

if not __debug__:
    raise RuntimeError("Use assertions")

OUT=Path(__file__).resolve().parents[1]/"data/wilson_regulated_gauge_checks.json"

def rotation_matrix(v):
    a,b,c=np.moveaxis(v,-1,0)
    z=0*a
    return np.stack([z,-c,b,c,z,-a,-b,a,z],axis=-1).reshape(v.shape+(3,))


def diag(z):
    h=z.shape[0]
    return (z[:,:, :, None,:]*np.eye(4)[None,:,None,:,None]).reshape(h,12,12)


def scalar_holonomy(z):
    t=np.sqrt((z*z).sum(axis=-1))
    s=np.cos(t)
    v=z*(np.sin(t)/t)[:,:,None]
    a,b=s[:,0],v[:,0]
    for i in range(1,4):
        x,y=s[:,i],v[:,i]
        a,b=a*x-(b*y).sum(axis=-1),a[:,None]*y+x[:,None]*b+np.cross(b,y)
    return a


def small_det(v):
    # These matrices are close to identity. Check every pivot.
    q=v.copy()
    a=np.ones(len(v),dtype=v.dtype)
    for j in range(v.shape[1]):
        pivot=q[:,j,j]
        assert np.min(abs(pivot))>.50
        a*=pivot
        q[:,j+1:,j+1:]-=(q[:,j+1:,j,None]/pivot[:,None,None])*q[:,None,j,j+1:]
    assert np.all(np.isfinite(a))
    return a


def check(cnt,rng,n,g,tau,tb,gradient):
    # D has head minus tail along each side in the positive circuit.
    id4=np.eye(4)
    D=np.kron(np.roll(id4,-1,axis=0)-id4,np.eye(3))
    H=np.kron(np.ones((4,4)),np.eye(3))
    lp=np.eye(4)-np.ones((4,4))/4
    a=rng.normal(size=(4,4))
    a=lp@(a.T@a+4*id4)@lp
    G=np.kron(.14*a/np.linalg.norm(a,2),np.eye(3))
    U=G@D.T
    P=tb*H/4
    M=np.eye(12)-D@U-P
    N=np.eye(12)-U@D
    assert np.max(abs(P@D))<1e-15
    # Use a noncommuting vertex filter to check the trace ordering.
    assert np.max(abs(N-N.T))>1e-4
    w=rng.normal(size=12)
    x=rng.normal(size=12)*.55
    if gradient:
        x=D@x
    u,v=np.polynomial.hermite_e.hermegauss(n)
    grid=np.array(list(product(range(n),repeat=3)))
    y=np.tile(u[grid]*np.sqrt(tb)/4,(1,4))
    weights=np.prod(v[grid],axis=-1)/(2*np.pi)**1.5
    assert np.max(abs((y.T*weights)@y-tb*H/16))<1e-13

    def value(xx):
        z=xx+y
        gz=g*z.reshape(-1,4,3)
        t=np.sqrt((gz*gz).sum(axis=-1))
        A=rotation_matrix(gz)
        R=(1-t/np.tan(t))/(t*t)
        Q=diag(A)@abs(D)+diag((A@A)*R[:,:,None,None])@D
        L=np.linalg.inv(np.eye(12)+U@Q)
        xi=L@w
        B=(Q@xi[:,:,None])[:,:,0]
        T=diag(rotation_matrix(2*g*xi.reshape(-1,4,3)))@L
        vertex=np.trace(N@T,axis1=-2,axis2=-1)
        S=(1+tau)*(1-scalar_holonomy(gz))/g**2
        S-=((z@H)*z).sum(axis=-1)/2
        jac=np.prod((np.sin(t)/t)**2,axis=-1)
        dens=weights*jac*np.exp(-S)*small_det(np.eye(12)+U@Q)
        Z=np.sum(dens)
        return -np.log(Z),dens@B/Z,dens@vertex/Z,B,-np.log(dens),vertex
    _,B,J,sample,_,jac=value(x)
    h=2e-15
    vals=[value(x+1j*h*d) for d in np.eye(12)]
    F=np.array([q[0].imag/h for q in vals])
    db=np.stack([q[1].imag/h for q in vals],axis=-1)
    der=np.stack([q[3].imag/h for q in vals],axis=-1)
    log=np.stack([q[4].imag/h for q in vals],axis=-1)
    K=D@w+sample@(np.eye(12)-D@U).T
    left=((log+(x+y)@H)*K).sum(axis=-1)
    right=np.trace((np.eye(12)-D@U)@der,axis1=-2,axis2=-1)+jac
    assert np.max(abs(left-right))<3e-12,np.max(abs(left-right))
    cnt["local_divergence_samples"]+=len(left)
    lhs=F@(D@w+M@B)+(H@x)@B
    rhs=np.trace(M@db)+J
    assert abs(lhs-rhs)<2e-9,(lhs,rhs,abs(lhs-rhs))
    assert abs(J)>1e-7 and abs(np.trace(M@db))>1e-7
    cnt["integrated_ward_quadratures"]+=1
    cnt["nonzero_cutoff_terms"]+=2
    if gradient:
        cnt["longitudinal_quadratures"]+=1
    else:
        assert abs((H@x)@B)>1e-6
        cnt["general_quadratures"]+=1

def main():
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument("--write",action="store_true")
    args=p.parse_args()
    cnt=Counter()
    rng=np.random.default_rng(99772)
    for gradient in (True,False):
        for g,tau,tb in [(.18,.0,.65),(.24,.03,.40),(.12,-.06,.77)]:
            n=18 if not gradient and g==.24 else 10
            check(cnt,rng,n,g,tau,tb,gradient)
    s=json.dumps({"counts":cnt, "scope":"Complex derivatives and Gaussian quadrature on a single plaquette. No analytic estimates certified."},sort_keys=True,indent=2)+"\n"
    if args.write:
        OUT.write_text(s)
    assert OUT.read_text()==s
    print(s)


if __name__=="__main__":
    main()

