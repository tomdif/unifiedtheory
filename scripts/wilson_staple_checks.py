#!/usr/bin/env python3
"""Independent link derivatives, sharpness examples and exact path-polynomial checks."""
import argparse
import json
from itertools import combinations,product
from pathlib import Path
import numpy as np
import sympy as sym

OUT=Path(__file__).resolve().parents[1]/'data/wilson_staple_checks.json'
if not __debug__:
    raise RuntimeError("Enable assertions")


def exact():
    x,l,u=sym.symbols('x l u')
    q=l**2*(l-(l-1)*x)-(l+1)*(1+x)*(l*x-l+1)**2
    assert sym.expand(q.subs(l,3+u)-(
        (1-x)*x**2*u**3+(-10*x**3+8*x**2+2*x+1)*u**2+
        (-33*x**3+19*x**2+11*x+7)*u-36*x**3+12*x**2+14*x+11))==0
    for a,b,c,d in [(10,8,2,1),(33,19,11,7),(36,12,14,11)]:
        assert 4*b*d>c*c and a>b and d>0 and d+c+b>=a
    assert sym.expand(2-x-2*(1+x)*(x-sym.Rational(1,2))**2-
                      (1-x)*(2*x**2+2*x+sym.Rational(3,2)))==0
    assert sym.expand(2*(3-2*x)-(1+x)*(3*x-2)**2-(1-x)*(9*x*x+6*x+2))==0
    d,e,a,b,c,z=sym.symbols('d e a b c z')
    # Planar and normal Hessian terms without radical choices.
    q=a*a+b*b
    g=-(c*a*b)
    assert sym.expand((1+c*c)*q-(1-c*c)*q-4*c*g-2*c*c*(a+b)**2)==0
    assert sym.expand(q-2*c*g-2*a*b*(1-c*c)-(q-2*(1-2*c*c)*a*b))==0
    assert sym.expand((1+c*c)*q-4*c*a*b-
                      ((1-c)**2*(a+b)**2+(1+c)**2*(a-b)**2)/2)==0
    assert sym.expand(q-2*c*z-2*d*e+c*c*q-d*d-e*e-
                      2*(c*z-d*e)-((1+c*c)*q-d*d-e*e-4*c*z))==0
    return 7


def mul(x,y):
    a,b=x[...,0:1],y[...,0:1]
    X,Y=x[...,1:],y[...,1:]
    return np.concatenate((a*b-(X*Y).sum(-1,keepdims=True),a*Y+b*X+np.cross(X,Y)),axis=-1)


def unit(q):
    return q/np.linalg.norm(q,axis=-1,keepdims=True)


def prod(links):
    r=np.array([1.,0,0,0])
    for p in links:
        r=mul(r,p)
    return r


def direct(U):
    # Differentiate the raw product with generators inserted before distinct links.
    m,l,_=U.shape
    S=np.array([prod(row) for row in U])
    dim=3*m*l
    R=np.zeros((dim,dim))
    B=np.eye(4)[1:]
    deriv=[]
    for row in U:
        deriv.append([mul(mul(prod(row[:p]),B),prod(row[p:])) for p in range(l)])
    deriv=np.array(deriv)
    for (i,p),(j,q) in combinations(product(range(m),range(l)),2):
        a=3*(l*i+p)
        b=3*(l*j+q)
        c=deriv[i,p]
        d=deriv[j,q]
        if i!=j:
            block=2*((S[i]@S[j])*(c@d.T)+np.outer(c@S[j],d@S[i]))
        else:
            # Mixed second derivative for two different links of one product.
            v=mul(mul(prod(U[i,:p]),B),prod(U[i,p:q]))
            w=mul(B,prod(U[i,q:]))
            T=mul(v[:,None,:],w[None,:,:])
            other=np.delete(S,i,axis=0)
            block=2*((c@other.T)@(other@d.T)+T@(other.T@(other@S[i])))
        R[a:a+3,b:b+3]=block
        R[b:b+3,a:a+3]=block.T
    return R,S,deriv


def outer(a,b):
    return a[...,None]*b[...,None,:]


def wedge(a,b):
    return outer(a,b)-outer(b,a)


def check_path(U,H,S,D,rng):
    m,l,_=U.shape
    x=rng.normal(size=(m,l,3))
    u=np.einsum('ipa,ipab->ipb',x,D)
    # Right trivialize each site to evaluate its tangent cross products.
    def tr(v):
        return mul(v,S[:,None,:]*np.array([1,-1,-1,-1]))[...,1:]
    v=u.sum(1)/np.sqrt(l)
    z=u-v[:,None,:]/np.sqrt(l)
    T=outer(S,v)+outer(v,S)
    W=wedge(S,v).sum(0)
    G=S.T@S
    g=(S*(S@G)).sum(1)
    V=(v*v).sum()
    Z=(z*z).sum()
    Hs=(T.sum(0)**2).sum()+2*((v@G*v).sum()-g@((v*v).sum(1)))
    d=2*m*V-(T.sum(0)**2).sum()
    e=2*m*V-Hs
    C=S@S.T
    B=v@S.T
    Q=(v*v).sum(1)
    R=(1+C*C)*(Q[:,None]+Q[None,:])-B*B-B.T*B.T-4*C*(v@v.T)
    assert R.min()>-1e-10 and abs(R.sum()+(W*W).sum()-e)<1e-8
    def area(y):
        return np.cross(y.cumsum(1)-y,y).sum(1)
    f=tr((S@G)[:,None,:])[:,0]
    c=4*(f*area(tr(u))).sum()
    diag=2*((1-g)@((z*z).sum((1,2)))+((z@G)*z).sum())
    val=(l-1)*Hs+(2*m-2)*V-d-diag+c
    assert abs(x.ravel()@H@x.ravel()-val)<1e-8
    sigma=np.sqrt((l*l-1)/3)
    a=np.einsum('ipb,p->ib',z,(2*np.arange(1,l+1)-l-1)/(np.sqrt(l)*sigma))
    psi=(f*np.cross(tr(v[:,None])[:,0],tr(a[:,None])[:,0])).sum()
    cz=4*(f*area(tr(z))).sum()
    assert abs(c-cz-4*sigma*psi)<1e-9
    assert abs(cz)<=m*Z/np.tan(np.pi/l)+1e-10
    assert abs(4*sigma*psi)<=d+(l-1)*e+m*Z*(1.5 if l==2 else 4*(l-1)/3)+1e-8
    # Determinant compensation, checked in oriented four-dimensional coordinates.
    rho=(l-1)/l
    def det(A,B,C,D):
        return np.linalg.det(np.stack([A,B,C,D]))
    cross=sum(det(S[i],v[i],S[j],a[j]) for i in range(m) for j in range(m))
    t=sum(det(S[i],S[j],C[i,j]*v[i]-rho*v[j],a[i])
          -det(S[i],S[j],C[i,j]*v[j]-rho*v[i],a[j])
          for i,j in combinations(range(m),2))
    assert abs(psi-rho*cross-t)<1e-9
    assert 4*sigma*abs(t)<=d+(l-1)*R.sum()+(m-1)*Z*(1 if l==2 else 2*(l-1)/3)+1e-8


def main():
    ap=argparse.ArgumentParser()
    ap.add_argument('--write',action='store_true')
    args=ap.parse_args()
    rng=np.random.default_rng(2026122716)
    counts={'polynomials':exact(),'matrices':0,'lower_equalities':0,
            'upper_equalities':0,'forms':0,'mixed_blocks':0}
    for m,l in product([2,3,4,6,8],[2,3,4,5,8]):
        for k in range(7):
            U=unit(rng.normal(size=(m,l,4)))
            if k==0:
                U=np.tile(np.array([1.,0,0,0]),(m,l,1))
            if k==1:
                U=np.tile(np.array([1.,0,0,0]),(m,l,1))
                U[m//2:,0]=np.array([0.,1.,0,0])
            if k==2:
                U=unit(np.array([1.,0,0,0])+U*1.e-5)
            H,S,D=direct(U)
            lo=-(2*m*(l-1)+2)
            hi=2*m*l-2
            eig=np.linalg.eigvalsh(H)
            counts['matrices']+=1
            counts['mixed_blocks']+=(m*l)*(m*l-1)//2
            assert lo-1e-8<=eig[0] and eig[-1]<=hi+1e-8
            if k==0:
                assert abs(eig[0]-lo)<1e-8
                counts['lower_equalities']+=1
            if k==1 and m%2==0:
                assert abs(eig[-1]-hi)<1e-8
                counts['upper_equalities']+=1
            for _ in range(3):
                check_path(U,H,S,D,rng)
                counts['forms']+=1
    body=json.dumps(counts,sort_keys=True,indent=2)+'\n'
    if args.write:
        OUT.write_text(body)
    assert OUT.read_text()==body
    print(body)


if __name__=='__main__':
    main()
