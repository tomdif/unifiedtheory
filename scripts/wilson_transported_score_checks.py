"""Finite checks of the cofactor, common anchors, nonlinear score and free Green identities."""
import argparse
from collections import Counter
import json
from pathlib import Path
import numpy as np
from itertools import product


if not __debug__:
    raise RuntimeError("Use assertions")

OUT=Path(__file__).resolve().parents[1]/"data/wilson_transported_score_checks.json"

def check(x,y,eps=2e-10):
    err=np.max(np.abs(x-y))
    assert err<eps,err


def dot(a,b):
    return np.sum(a*b,axis=-1)


def quat(a,b):
    s=a[...,0]*b[...,0]-dot(a[...,1:],b[...,1:])
    v=a[...,0,None]*b[...,1:]+b[...,0,None]*a[...,1:]+np.cross(a[...,1:],b[...,1:])
    return np.concatenate((s[...,None],v),axis=-1)


def cross(e):
    x,y,z=e
    return np.array([[0.,-z,y],[z,0.,-x],[-y,x,0.]])


def random_rot(rng):
    A,_=np.linalg.qr(rng.normal(size=(3,3)))
    return A*np.linalg.det(A)



def cofactor(cnt,rng):
    for j in range(150):
        v=rng.random(6)
        T=sum(w*random_rot(rng) for w in v/v.sum())
        if j%2==0:
            T[:,2]=0
        cof=np.array([np.cross(T[:,i-2],T[:,i-1]) for i in range(3)]).T
        a=b=0.
        for e in np.eye(3):
            check(T.T@cross(e)@T,cross(cof.T@e))
            a+=np.linalg.norm(T.T@cross(e)@T)**2
            b+=np.linalg.norm(cross(T.T@e))**2
            cnt["matched_cofactor_axes"]+=1
        assert a<=np.linalg.norm(T,2)**2*b+1e-12
        assert a<b


def anchors(cnt,rng):
    def weights(y,s):
        z=np.sign(y)*np.maximum(np.abs(y)-s,0)
        base=z//s
        t=(z-base*s)/s
        out={}
        for bits in product([0,1],repeat=4):
            p=np.prod(np.where(bits,t,1-t))
            if p:
                out[tuple(s*(base+bits))]=p
        return out
    for _ in range(300):
        y=rng.integers(-250,251,4)
        s=int(rng.integers(2,25))
        a=weights(y,s)
        check(sum(a.values()),1)
        for z in a:
            assert np.max(abs(y-z))<=2*s
            check(np.sum(abs(y-z))+np.sum(np.abs(z)),np.sum(abs(y)))
        for d in np.eye(4,dtype=int):
            b=weights(y+d,s)
            assert sum(abs(a.get(z,0)-b.get(z,0)) for z in a.keys()|b.keys())<=2/s+1e-12
            cnt["adjacent_anchors"]+=1


def inv(q):
    return q*np.array([1,-1,-1,-1])


def imaginary(x):
    return np.concatenate([np.zeros_like(x[...,:1]),x],axis=-1)


def unit(q):
    return q/np.linalg.norm(q,axis=-1,keepdims=True)


def adj(q,v):
    return quat(quat(q,imaginary(v)),inv(q))[...,1:]


def strip(cnt,rng):
    for d in (1,2,7,15,33):
        for _ in range(20):
            x=unit(rng.normal(size=(d,4)))
            y=unit(x+.05*rng.normal(size=(d,4)))
            P=Q=W=np.eye(4)[0]
            total=np.zeros(4)
            tail=budget=0.
            for X,Y in zip(x,y):
                term=quat(quat(P,quat(Y,inv(X))),inv(P))
                W=quat(W,term)
                delta=term-np.eye(4)[0]
                total+=delta
                budget+=tail*np.linalg.norm(delta)
                tail+=np.linalg.norm(delta)
                P=quat(P,X)
                Q=quat(Q,Y)
            check(W,quat(Q,inv(P)))
            assert np.linalg.norm(W-np.eye(4)[0]-total)<=budget+2e-12
            cnt["strip_products"]+=1

def force(U):
    def shift(a,i):
        return np.roll(a,-1,axis=i)
    Sigma=np.zeros_like(U)
    for i in range(4):
        for j in range(4):
            if i==j:
                continue
            Ui,Uj=U[...,i,:],U[...,j,:]
            plus=quat(quat(Uj,shift(Ui,j)),inv(shift(Uj,i)))
            minus=quat(quat(inv(Uj),Ui),shift(Uj,i))
            Sigma[...,i,:]+=plus+np.roll(minus,1,axis=j)
    return quat(U,inv(Sigma))[...,1:]


def nonlinear(cnt,rng):
    for n in (3,4,6):
        shape=(n,)*4
        for scale in (.01,.25,2.):
            U=unit(np.eye(4)[0]+scale*rng.normal(size=(*shape,4,4)))
            X=force(U)
            div=sum(X[...,i,:]-np.roll(adj(inv(U[...,i,:]),X[...,i,:]),1,axis=i)
                    for i in range(4))
            check(div,0)
            cnt["nonlinear_conservation_sites"]+=n**4
            a=rng.normal(size=(*shape,3))
            def move(t):
                h=unit(np.eye(4)[0]+t*imaginary(a))
                return np.stack([quat(quat(h,U[...,i,:]),inv(np.roll(h,-1,axis=i)))
                                 for i in range(4)],axis=-2)
            step=1e-5
            Vp,Vm=move(step),move(-step)
            check((force(Vp)-force(Vm))/(2*step),2*np.cross(a[...,None,:],X),1e-6)
            cnt["nonlinear_gauge_derivatives"]+=4*n**4
        axes=tuple(range(4))
        w=np.arange(n)*2*np.pi/n
        d=np.exp(1j*np.stack(np.meshgrid(*([w]*4),indexing="ij"),axis=-1))-1
        lam=np.sum(abs(d)**2,axis=-1)
        P=1-lam/12
        B=rng.normal(size=(*shape,4,3))
        b=np.fft.fftn(B,axes=axes)
        div=sum(np.roll(B[...,i,:],1,axis=i)-B[...,i,:] for i in range(4))
        check(np.fft.fftn(div,axes=axes),(np.conj(d)[...,None,:]@b)[...,0,:])
        def D(a):
            return np.stack([np.roll(a,-1,axis=i)-a for i in range(4)],axis=-2)
        def lap(a):
            return sum(2*a-np.roll(a,-1,axis=i)-np.roll(a,1,axis=i) for i in range(4))
        for m in (1,3,9,30):
            g=sum(P**k for k in range(m))/12
            def apply(sym,x):
                return np.fft.ifftn(sym.reshape(shape+(1,)*(x.ndim-4))*np.fft.fftn(x,axes=axes),axes=axes).real
            H=apply(g,B)
            divH=sum(np.roll(H[...,i,:],1,axis=i)-H[...,i,:] for i in range(4))
            check(lap(H)-D(divH), B-apply(P**m,B)-D(apply(g,div)))
            cnt["walk_stencil_slots"]+=4*n**4


def main():
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument("--write",action="store_true")
    args=p.parse_args()
    cnt=Counter()
    rng=np.random.default_rng(953)
    cofactor(cnt,rng)
    anchors(cnt,rng)
    strip(cnt,rng)
    nonlinear(cnt,rng)
    s=json.dumps({"counts":cnt, "scope":"finite identities and geometry, no asymptotic or physical mass certification"},sort_keys=True,indent=2)+"\n"
    if args.write:
        OUT.write_text(s)
    assert OUT.read_text()==s
    print(s)


if __name__=="__main__":
    main()

