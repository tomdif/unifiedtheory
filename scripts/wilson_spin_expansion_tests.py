"""Wilson geodesic Hessian, gauge identity and short-wavelength coefficient checks."""
import argparse
from collections import Counter
import json
from pathlib import Path
import numpy as np
from itertools import combinations
from scipy.spatial.transform import Rotation

if not __debug__:
    raise RuntimeError("Use assertions")

OUT=Path(__file__).resolve().parents[1]/"data/wilson_spin_expansion_tests.json"


def quat(a):
    t=np.linalg.norm(a,axis=-1,keepdims=True)
    return np.concatenate((np.cos(t),np.sinc(t/np.pi)*a),axis=-1)


def dagger(a):
    return a*np.array([1.,-1.,-1.,-1.])


def mul(a,b):
    c,d=a[...,0:1],b[...,0:1]
    x,y=a[...,1:],b[...,1:]
    return np.concatenate((c*d-np.sum(x*y,axis=-1,keepdims=True),
                           c*y+d*x+np.cross(x,y)),axis=-1)


def mv(R,v):
    return np.einsum("...ij,...j->...i",R,v)


def dot(a,b):
    return (a*b).sum(axis=-1)


def tr(a):
    return float(np.sum(a))


def links(n,d):
    x=np.arange(n**d).reshape((n,)*d)
    return np.array([np.roll(x,-1,axis=i).ravel() for i in range(d)])


def exact(U,f,S,check=True):
    d,m=f.shape[:2]
    T=np.argsort(S,axis=1)
    R=Rotation.from_quat(np.roll(U,-1,axis=2).reshape(-1,4)).as_matrix().reshape(d,m,3,3)
    D=np.array([[f[i]-mv(R[l],f[i,S[l]]) for i in range(d)] for l in range(d)])
    div=sum(f[i]-mv(R[i].transpose(0,2,1),f[i])[T[i]] for i in range(d))
    Q=tr(D**2)
    H=0.
    for i,j in combinations(range(d),2):
        # Direct propagation of value, derivative and second derivative.
        ids=np.arange(m)
        p=np.zeros((m,4))
        p[:,0]=1
        pd=np.zeros_like(p)
        pdd=np.zeros_like(p)
        for k,a,neg in ((i,ids,False),(j,S[i],False),(i,S[j],True),(j,ids,True)):
            t=U[k,a]
            r=f[k,a]
            dt=mul(np.column_stack((np.zeros(m),r)),t)
            ddt=-dot(r,r)[:,None]*t
            if neg:
                t,dt,ddt=dagger(t),dagger(dt),dagger(ddt)
            pdd=mul(pdd,t)+2*mul(pd,dt)+mul(p,ddt)
            pd=mul(pd,t)+mul(p,dt)
            p=mul(p,t)
        H-=tr(pdd[:,0])
        x,y=f[i],f[j]
        z,r=D[j,i],D[i,j]
        c,b=x-z,y-r
        s,F=p[:,0],p[:,1:]
        spin=2*dot(F,2*np.cross(x,y)+np.cross(z,x)+np.cross(y,r)-np.cross(z,r))
        sym=dot(z-r,z-r)
        if check:
            assert np.max(abs(-pdd[:,0]-s*sym-spin)) < 5.e-12
        Q+=tr((s-1)*sym+spin+4*s*dot(F,np.cross(c,b))+
              4*(dot(F,c)*dot(F,b)-dot(F,F)*dot(c,b)))
    if check:
        assert abs(Q-H-tr(div**2))<3e-11*(1+abs(Q)+abs(H))
    return H,div,Q


def expansion(X,f,S,h):
    d,m=X.shape[:2]
    T=np.argsort(S,axis=1)
    A=np.array([[-2*np.cross(X[l],f[i]) for i in range(d)] for l in range(d)])
    q=np.array([[(f[i]-f[i,S[l]])/h for i in range(d)] for l in range(d)])
    R=sum(2*np.cross(X[i,T[i]],f[i]) for i in range(d))
    q0=sum((f[i]-f[i,T[i]])/h for i in range(d))
    out=tr((q+A)**2)
    for i,j in combinations(range(d),2):
        vs=[X[i],X[j,S[i]],-X[i,S[j]],-X[j]]
        Z=sum(vs)
        Q=sum(np.cross(x,y) for x,y in combinations(vs,2))
        out+=8*tr(dot(Q,np.cross(f[i],f[j])))
        out+=4*tr(dot(Z,f[i])*dot(Z,f[j])-dot(Z,Z)*dot(f[i],f[j]))
        out+=2*tr((A[j,i]+q[j,i])*np.cross(Z,-f[i]+2*f[j]))
        out+=2*tr((A[i,j]+q[i,j])*np.cross(Z,f[j]-2*f[i]))
        for l,K in ((i,X[j,S[i]]),(j,-X[i,S[j]])):
            out+=8*tr(q[l,j]*np.cross(K,f[i])-q[l,i]*np.cross(K,f[j]))
    return out,q0+R

def tests(cnt):
    rng=np.random.default_rng(292885)
    for d,n in ((3,4),(4,3)):
        S=links(n,d)
        m=n**d
        for _ in range(12):
            X=rng.normal(size=(d,m,3))
            f=rng.normal(size=X.shape)
            U=quat(X)
            H,B,Q=exact(U,f,S)
            cnt["direct_face_second_derivatives"]+=d*(d-1)*m//2
            t=rng.normal(size=(m,3))
            R=Rotation.from_quat(np.roll(U,-1,axis=2).reshape(-1,4)).as_matrix().reshape(d,m,3,3)
            grad=t[None,:,:]-mv(R,t[S])
            assert abs(tr(grad*f)-tr(B*t))<1.e-10
            cnt["gauge_adjoints"]+=1
            g=quat(t)
            w=mul(mul(g,U),dagger(g[S]))
            y=mul(mul(g,np.concatenate((np.zeros((d,m,1)),f),axis=2)),dagger(g))[...,1:]
            H1,B1,Q1=exact(w,y,S)
            assert abs(H1-H)+abs(Q1-Q)<1e-8
            cnt["gauge_invariance_and_commutator"]+=1
            c=rng.normal(size=(d,1,3))
            # The order-one cell value after symmetrizing h and -h
            # removes the odd error. Use exp(h X) for the first variation.
            a=[]
            for h in (0.005,0.0005):
                e=[]
                for k in (-h,h):
                    v=c+k*f
                    H,B,Q=exact(quat(k*X),v,S)
                    q0,b0=expansion(X,v,S,k)
                    e.append(((Q/k**2-q0)/m,(B/k-b0)))
                a.append((abs(e[0][0]+e[1][0]),np.linalg.norm(e[0][1]+e[1][1])))
            assert a[1][0] < a[0][0]/40+1.e-7
            assert a[1][1] < a[0][1]/40+1.e-7
            cnt["cell_form_and_divergence_limits"]+=1


def main():
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument("--write",action="store_true")
    args=p.parse_args()
    cnt=Counter()
    tests(cnt)
    s=json.dumps({"counts":cnt, "scope":"finite diagnostics only"},sort_keys=True,indent=2)+"\n"
    if args.write:
        OUT.write_text(s)
    assert OUT.read_text()==s
    print(s)


if __name__=="__main__":
    main()

