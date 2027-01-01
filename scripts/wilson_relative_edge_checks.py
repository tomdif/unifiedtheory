"""Finite geometry, Ward matrices and spatial projections for free-link Wilson boxes."""
import argparse
from collections import Counter
import json
from pathlib import Path
import numpy as np


if not __debug__:
    raise RuntimeError("Use assertions")

OUT=Path(__file__).resolve().parents[1]/"data/wilson_relative_edge_checks.json"


def shifted(f,i,sign=1):
    return np.roll(f,-sign,i)


def rotations(rng,shape):
    z=rng.normal(size=(*shape,4))
    z/=np.linalg.norm(z,axis=-1,keepdims=True)
    x=z[...,1:]
    return np.eye(3)+2*cross(x)@(cross(x)+z[...,0,None,None]*np.eye(3))


def cross(x):
    return np.cross(x[...,None,:],np.eye(3)).swapaxes(-2,-1)


def norm2(x):
    return np.sum(x*x)


def geometry(cnt):
    rng=np.random.default_rng(38017)
    for m in (2,3,4,7):
        d=4
        shape=(m+5,)*d
        coords=np.indices(shape)-2
        inside=np.all((coords>=1)&(coords<=m),axis=0)
        F=np.stack([inside | shifted(inside,i) for i in range(d)])
        clip=np.ones((d,d,*shape),dtype=bool)
        for i in range(d):
            clip[i,i]=F[i]&shifted(F[i],i)
        for rep in range(3):
            f=F[...,None]*rng.normal(size=(d,*shape,3))
            R=rotations(rng,(d,*shape))
            # ordinary and covariant arrays
            q=np.array([[f[i]-shifted(f[i],j) for i in range(d)] for j in range(d)])
            G=np.array([[f[i]-np.einsum('...ij,...j->...i',R[j],shifted(f[i],j))
                         for i in range(d)] for j in range(d)])
            div=sum(f[i]-shifted(np.einsum('...ji,...j->...i',R[i],f[i]),i,-1)
                    for i in range(d))
            assert abs(norm2(G[~clip])-norm2(div[~inside]))<1e-9
            cnt["quaternion_boundary_identity"]+=1
            q*=clip[...,None]
            ordinary=sum(f[i]-shifted(f[i],i,-1) for i in range(d))
            jq=-sum(shifted(q[i,i],i,-1) for i in range(d))
            assert norm2(jq-inside[...,None]*ordinary)<1e-20
            cnt["interior_ordinary_divergence"]+=1
            for i in range(d):
                for j in range(i+1,d):
                    c=np.cross(f[i],f[j])
                    for k in (i,j):
                        dc=np.cross(q[k,i],f[j])+np.cross(f[i],q[k,j])-np.cross(q[k,i],q[k,j])
                        assert norm2(dc-c+shifted(c,k))<1e-19
                        cnt["boundary_cross_products"]+=1
            y=np.zeros_like(f)
            y[0,...,0]=F[0]*np.prod(np.sin(np.pi*coords[1:]/(m+1)),axis=0)
            energy=sum(norm2((y[0]-shifted(y[0],j))[clip[j,0]]) for j in range(d))
            assert abs(energy/norm2(y)-12*np.sin(np.pi/(2*m+2))**2)<1e-12
            assert norm2((y[0]-shifted(y[0],0,-1))[inside])==0
            cnt["relative_flat_constants"]+=1
        P=2*np.pi*np.indices(shape).reshape(d,-1).T/(m+5)
        g=np.exp(1j*P)-1
        w=np.sum(abs(g)**2,axis=1)
        den=np.where(w>0,w,1.)
        grad=g[:,:,None]*g.conj()[:,None,:]/den[:,None,None]
        def J(v):
            return -np.sum((1+g.conj())*np.diagonal(v,axis1=1,axis2=2),axis=1)
        def Js(v):
            return -np.eye(d)[None,:,:]*((1+g)*v[:,None])[:,:,None]
        def ip(v,z):
            return np.vdot(v,z).real
        a=np.fft.fftn(q[...,0],axes=(2,3,4,5),norm="ortho").reshape(d,d,-1).transpose(2,0,1)
        for n in (1,2,4):
            h=(1-w/16)**n
            p=1-h
            W=rng.normal(size=a.shape)+1j*rng.normal(size=a.shape)
            r=rng.normal(size=len(p))+1j*rng.normal(size=len(p))
            U=p[:,None,None]*(grad@W)
            V=p[:,None,None]*(grad@Js(r))
            defect=p[:,None,None]*(a-grad@a)
            assert abs(ip(a,W)-ip(a,U)-ip(a,h[:,None,None]*W)-ip(defect,W))<1e-8
            assert abs(ip(a+U,V)-ip(J(a+U),p*r)+ip(defect,Js(r)))<1e-8
            assert abs(ip(V,V)-ip(p*r,p*r))<1e-8
            cnt["defective_full_projection_triples"]+=1


def ward(cnt):
    rng=np.random.default_rng(9327)
    for d in (3,4):
        m=2
        verts={x:a for a,x in enumerate(np.ndindex((m,)*d))}
        edges=[]
        for x in verts:
            for i in range(d):
                y=list(x)
                y[i]+=1
                edges.append((verts[x],verts.get(tuple(y))))
                if x[i]==0:
                    edges.append((None,verts[x]))
        k=3*len(verts)
        D=np.zeros((3*len(edges),k))
        C=np.zeros_like(D)
        for z,(x,y) in enumerate(edges):
            if x is not None:
                D[3*z:3*z+3,3*x:3*x+3]=np.eye(3)
                C[3*z:3*z+3,3*x:3*x+3]=np.eye(3)
            if y is not None:
                R=rotations(rng,())
                D[3*z:3*z+3,3*y:3*y+3]=-R
                C[3*z:3*z+3,3*y:3*y+3]=R
        L=D.T@D
        assert np.min(np.linalg.eigvalsh(L))>0
        inv=np.linalg.solve(L,D.T)
        Q0=D@inv
        f=rng.normal(size=len(D))
        f=f-Q0@f
        assert np.linalg.norm(D.T@f)<1e-10
        B=-np.einsum("lij,ljk->lik",cross(f.reshape(-1,3)),C.reshape(-1,3,k)).reshape(-1,k)
        assert np.linalg.norm(D.T@B-B.T@D)<1e-10
        W0=B@inv
        H=np.eye(len(f))-Q0
        N=W0+W0.T-Q0@W0+H@rng.normal(size=Q0.shape)@H
        assert np.linalg.norm(N@D-B)+np.linalg.norm(N.T@D-B)<1e-9
        for n in (1,2,7,25):
            A=sum(np.linalg.matrix_power(np.eye(k)-L/16,j) for j in range(n))/16
            W=B@A@D.T
            M=W+W.T-D@A@D.T@W
            assert np.linalg.norm(M.T-M)<1e-10
            assert abs(np.sum(N*M)-2*np.trace(B.T@B@A)+np.sum(W.T*W))<1e-9
            cnt["free_ward_trace"]+=1


def main():
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument("--write",action="store_true")
    args=p.parse_args()
    cnt=Counter()
    geometry(cnt)
    ward(cnt)
    s=json.dumps({"counts":cnt, "scope":"finite diagnostics only"},sort_keys=True,indent=2)+"\n"
    if args.write:
        OUT.write_text(s)
    assert OUT.read_text()==s
    print(s)


if __name__=="__main__":
    main()

