"""Finite controls for Wilson angular integration, force pairs and the transverse Gaussian comparison."""
import argparse
from collections import Counter
import json
from pathlib import Path
import numpy as np
from itertools import product


if not __debug__:
    raise RuntimeError("Use assertions")

OUT=Path(__file__).resolve().parents[1]/"data/wilson_rotation_current_checks.json"


def check(x,y,eps=2e-10):
    err=np.max(np.abs(x-y))
    assert err<eps,err


def dot(a,b):
    return np.sum(a*b,axis=-1)


def quat(a,b):
    s=a[...,0]*b[...,0]-dot(a[...,1:],b[...,1:])
    v=a[...,0,None]*b[...,1:]+b[...,0,None]*a[...,1:]+np.cross(a[...,1:],b[...,1:])
    return np.concatenate((s[...,None],v),axis=-1)


def sphere(cnt,rng):
    u,w=np.polynomial.legendre.leggauss(20)
    ang=np.arange(40)*2*np.pi/40
    x,a,b=np.meshgrid((1+u)/2,ang,ang,indexing="ij")
    q=np.stack([np.sqrt(x)*np.cos(a),np.sqrt(x)*np.sin(a),
                np.sqrt(1-x)*np.cos(b),np.sqrt(1-x)*np.sin(b)],axis=-1).reshape(-1,4)
    wt=np.broadcast_to(w[:,None,None],x.shape).ravel()
    T=quat(np.eye(4)[None,1:],q[:,None,:])
    check(np.linalg.det(np.concatenate([q[:,None,:],T],axis=1)),1)
    t=q[:,0]
    e=np.array([0.,0.,1.])
    cyc=[(1,2,0),(2,0,1),(0,1,2)]
    for varying in (False,True):
        A=rng.normal(size=(4,3)) if varying else np.zeros((4,3))
        a=q@A+e
        da=T@A
        L=rng.normal(size=(4,3))
        f=q@L
        df=T@L
        alpha=dot(2*np.cross(e,f)[:,None,:],df)
        rot=np.column_stack([np.zeros(len(q)),2*np.cross(a,q[:,1:])])
        eta=dot(T[:,:,1:],a[:,None,:])
        main=extra=0
        for j,k,i in cyc:
            check(np.linalg.det(np.stack([q,rot,T[:,j],T[:,k]],axis=1)),
                  2*(T[:,j,0]*eta[:,k]-T[:,k,0]*eta[:,j]))
            main+=4*dot(np.cross(e,df[:,j]),df[:,k])*eta[:,i]
            extra+=alpha[:,i]*(dot(da[:,j],T[:,k,1:])-dot(da[:,k],T[:,j,1:]))
        lhs=dot(2*np.cross(e,f),rot@L)
        for r in (0.,.01,1.,6.,17.):
            H=-np.expm1(-r*(1+t))/r if r else 1+t
            p=wt*np.exp(r*(t-1))
            p/=p.sum()
            check(p@lhs,p@(2*H*(main-extra)))
            if varying and r==1:
                assert abs(p@(2*H*extra))>1e-3
            cnt["conditional_Stokes"]+=1
        s=rng.normal(size=4)
        z=np.column_stack([2*dot(q[:,1:],np.cross(a,s[1:])),
                           2*np.cross(a,s[0]*q[:,1:]-q[:,0,None]*s[1:])])
        check(dot(q,z),0)
        for j,k,i in cyc:
            check(np.linalg.det(np.stack([q,z,T[:,j],T[:,k]],axis=1)),
                  2*(eta[:,k]*(T[:,j]@s)-eta[:,j]*(T[:,k]@s)))
            cnt["diagonal_quaternion_points"]+=len(q)


def two_link(cnt,rng):
    # Independent circle orbits with the exact shared-face interaction.
    g=np.arange(64)*2*np.pi/64
    for _ in range(8):
        def orbit(angle):
            u=rng.normal(size=4)
            u/=np.linalg.norm(u)
            a=rng.normal(size=3)
            a/=np.linalg.norm(a)
            v=quat(np.r_[0.,a],u)
            c,s=np.cos(angle)[...,None],np.sin(angle)[...,None]
            return c*u+s*v,c*v-s*u
        p,dp=orbit(g[:,None])
        q,dq=orbit(g[None,:])
        a,b=rng.normal(size=(2,4))
        L,M=rng.normal(size=(2,4,3))
        e=rng.normal(size=3)
        S=-dot(p,q)-p@a-q@b
        Jp=-dot(dp,q)-dp@a
        Jq=-dot(p,dq)-dq@b
        f=p@L+q@M
        lhs=Jp*dot(2*np.cross(e,f),dq@M)-Jq*dot(2*np.cross(e,f),dp@L)
        rhs=4*dot(np.cross(e,dp@L),dq@M)
        for beta in (.25,1.,3.):
            w=np.exp(-beta*(S-S.min()))
            w/=w.sum()
            check(np.sum(w*lhs),np.sum(w*rhs)/beta)
            cnt["cofacial_pair_integrals"]+=1

def green_rows(cnt,rng):
    for side,n in [(2,5),(3,6),(3,7)]:
        pts=np.array(list(product(range(side),repeat=4)))
        m=len(pts)
        near=np.sum(np.abs(pts[:,None]-pts[None,:]),axis=2)==1
        K=8*np.eye(m)-near
        G=np.linalg.inv(K)
        G=(G+G.T)/2
        a,b=np.where(np.triu(near,1))
        x=np.arange(n)*2*np.pi/n
        sym=np.stack(np.meshgrid(*([x]*4),indexing="ij"),axis=-1)
        lam=np.sum(2-2*np.cos(sym),axis=-1)
        g=np.divide(1.,lam,out=np.zeros_like(lam),where=lam>0)
        pxx=g.mean()
        for phi in (np.ones(m),rng.normal(size=m)):
            B=.5*(phi[:,None]+phi[None,:])*G
            D=(phi[:,None]-phi[None,:])*G
            jumps=((phi[a]-phi[b])**2)[None,:]
            edge=np.sum(G[:,a]*G[:,b]*jumps,axis=-1)
            check(np.diag(D@K@D.T),edge)
            rows=np.zeros((m,n,n,n,n))
            delta=np.zeros_like(rows)
            idx=tuple((pts+1).T)
            rows[(slice(None),*idx)]=B
            delta[(np.arange(m),*idx)]=phi
            axes=(1,2,3,4)
            V=np.fft.fftn(delta,axes=axes)-lam*np.fft.fftn(rows,axes=axes)
            actual=np.sum(abs(V)**2*g,axis=axes)/n**4
            bdry=phi**2*(pxx-np.diag(G))+2*phi*np.sum(B,axis=-1)/n**4
            check(actual,bdry+edge/4)
            cnt["Dirichlet_green_rows"]+=m
            cnt["periodic_residual_rows"]+=m
            if np.all(phi==1):
                assert np.max(np.abs(bdry-phi**2*(pxx-np.diag(G))))>1e-5


def lattice(cnt,rng):
    for n in (3,4,6,8):
        shape=(n,)*4
        u=rng.normal(size=(*shape,4,3))
        a=np.fft.fftn(u,axes=(0,1,2,3))
        x=np.arange(n)*2*np.pi/n
        d=np.exp(1j*np.stack(np.meshgrid(*([x]*4),indexing="ij"),axis=-1))-1
        lam=np.sum(abs(d)**2,axis=-1)
        longitudinal=np.conj(d)[...,None,:]@a
        dd=d[...,None]*longitudinal
        k=lam[...,None,None]
        p=a-np.divide(dd,k,out=np.zeros_like(a),where=k>0)
        p[0,0,0,0]=0
        check(np.conj(d)[...,None,:]@p,0)
        check(k*p,k*a-dd)
        for j in (1,4,13):
            geom=sum((1-k/12)**r for r in range(j))
            check(a-geom*(k*a-dd)/12,(1-k/12)**j*p+(a-p))
            cnt["damped_fourier_modes"]+=n**4
        if n>4:
            continue
        h=1e-5
        U=np.concatenate([np.ones_like(u[...,:1]),h*u],axis=-1)
        U/=np.linalg.norm(U,axis=-1,keepdims=True)
        def inv(q):
            return q*np.array([1,-1,-1,-1])
        def shift(q,i):
            return np.roll(q,-1,axis=i)
        Sigma=np.zeros_like(U)
        for i in range(4):
            for j in range(4):
                if i==j:
                    continue
                Ui,Uj=U[...,i,:],U[...,j,:]
                plus=quat(quat(Uj,shift(Ui,j)),inv(shift(Uj,i)))
                minus=quat(quat(inv(Uj),Ui),shift(Uj,i))
                Sigma[...,i,:]+=plus+np.roll(minus,1,axis=j)
        J=quat(U,inv(Sigma))[...,1:]/h
        diag=(Sigma[...,:1]*U[...,1:]-U[...,:1]*Sigma[...,1:])/h
        theory=np.fft.ifftn(k*a-dd,axes=(0,1,2,3)).real
        check(J,theory,2e-3)
        check(diag,theory,2e-3)
        nextU=6*U+Sigma
        nextU/=np.linalg.norm(nextU,axis=-1,keepdims=True)
        check(nextU[...,1:]/h,u-theory/12,2e-4)
        cnt["link_force_linearizations"]+=4*n**4



def rooted(cnt,rng):
    # Parallel links at separate tails, with paths along transverse axes.
    shape=(4,)*4
    def inv(q):
        return q*np.array([1,-1,-1,-1])
    def adj(q,v):
        return quat(quat(q,np.r_[0.,v]),inv(q))[1:]
    def norm(q):
        return q/np.linalg.norm(q,axis=-1,keepdims=True)
    def shifted(x,i,t=1):
        y=list(x)
        y[i]=(y[i]+t)%4
        return tuple(y)
    def staple(U,x):
        v=np.zeros(4)
        for j in range(1,4):
            p=shifted(x,j,-1)
            v+=quat(quat(U[x][j],U[shifted(x,j)][0]),inv(U[shifted(x,0)][j]))
            v+=quat(quat(inv(U[p][j]),U[p][0]),U[shifted(p,0)][j])
        return v
    def transform(U,h):
        return np.stack([quat(quat(h,U[...,j,:]),inv(np.roll(h,-1,axis=j)))
                         for j in range(4)],axis=-2)
    root=(0,0,0,0)
    y,z=shifted(root,1),shifted(root,2)
    e=np.array([0.,1.,0.])
    def get(U,e,paths=True):
        Y=U[y][0]
        s=staple(U,y)
        J=quat(U[z][0],inv(staple(U,z)))[1:]
        if paths:
            py,pz=U[root][1],U[root][2]
            a=adj(inv(py),e)
            pair=adj(inv(py),2*np.cross(e,adj(pz,J)))
            m=norm(s)
            q=quat(Y,inv(m))
            diag=np.linalg.norm(s)*quat(np.r_[0.,2*np.cross(a,q[1:])],m)
        else:
            pair=2*np.cross(e,J)
            diag=np.r_[2*Y[1:]@np.cross(e,s[1:]),2*np.cross(e,s[0]*Y[1:]-Y[0]*s[1:])]
        return np.stack([quat(np.r_[0.,pair],Y),diag])
    def pull(T,h):
        return quat(quat(inv(h[y]),T),h[shifted(y,0)])
    for _ in range(20):
        U=norm(rng.normal(size=(*shape,4,4)))
        h=norm(rng.normal(size=(*shape,4)))
        check(pull(get(transform(U,h),adj(h[root],e)),h),get(U,e))
        cnt["rooted_gauge_covariance"]+=1
        projected=[]
        fixed=[]
        for sign in (-1.,1.):
            for a in np.eye(4):
                h0=np.zeros_like(h)
                h0[...,0]=1.
                h0[z]=a
                h0[shifted(y,0)]=sign*np.eye(4)[0]
                V=transform(U,h0)
                fixed.append(pull(get(V,e,False),h0))
                projected.append(pull(get(V,e),h0))
        check(np.mean(fixed,axis=0),0)
        check(np.mean(projected,axis=0),get(U,e))
        cnt["gauge_projection_pairs"]+=1
        d=rng.normal(size=(*shape,4,4))
        d[...,0]=0
        step=1e-6
        def deriv(paths):
            def at(t):
                return pull(get(transform(norm(np.eye(4)[0]+t*d),h),
                                adj(h[root],e),paths),h)
            return (at(step)-at(-step))/(2*step)
        a0=norm(np.eye(4)[0]+step*d)
        a1=norm(np.eye(4)[0]-step*d)
        direct=(get(a0,e,False)-get(a1,e,False))/(2*step)
        check(deriv(True),direct,2e-8)
        cnt["pure_gauge_differentials"]+=1


def main():
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument("--write",action="store_true")
    args=p.parse_args()
    cnt=Counter()
    rng=np.random.default_rng(938)
    sphere(cnt,rng)
    two_link(cnt,rng)
    green_rows(cnt,rng)
    lattice(cnt,rng)
    rooted(cnt,rng)
    s=json.dumps({"counts":cnt, "scope":"finite identities and quadratures only, no interacting residual or mass bound"},sort_keys=True,indent=2)+"\n"
    if args.write:
        OUT.write_text(s)
    assert OUT.read_text()==s
    print(s)


if __name__=="__main__":
    main()

