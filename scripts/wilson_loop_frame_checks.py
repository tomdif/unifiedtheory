#!/usr/bin/env python3
"""Finite tests of loop frames and the residual sign ambiguity on slices and slabs."""
import argparse
import json
from itertools import product
from pathlib import Path
from random import Random
import numpy as np

OUT=Path(__file__).resolve().parents[1]/'data/wilson_loop_frame_checks.json'
if not __debug__:
    raise RuntimeError('Enable assertions')


def mul(q,p):
    a,b=q[...,:1],p[...,:1]
    v,w=q[...,1:],p[...,1:]
    return np.concatenate((a*b-(v*w).sum(-1,keepdims=True),a*w+b*v+np.cross(v,w)),axis=-1)


def inv(q):
    return q*np.array([1,-1,-1,-1])


def rotate(q):
    axis=np.eye(4)[1:]
    u=q[...,None,:]
    z=mul(mul(u,axis),inv(u))[...,1:]
    return z.swapaxes(-1,-2)


def normalize(v):
    return v/np.linalg.norm(v,axis=-1,keepdims=True)


def inverse_root(g):
    d,p=np.linalg.eigh(g)
    assert d.min()>0
    return (p*(1/np.sqrt(d))[...,None,:])@p.swapaxes(-1,-2)


def polar(v):
    u,_,t=np.linalg.svd(v)
    return u@t


def orient(M):
    return np.sign(np.linalg.det(M))[...,None,None]*M


def geometry(s,T):
    sites=list(product(range(s),range(s),range(s),range(T)))
    idx={x:i for i,x in enumerate(sites)}
    edges={}
    to=[]
    for x in sites:
        for j in range(3+(x[3]+1<T)):
            y=list(x)
            y[j]=(y[j]+1)%s if j<3 else y[j]+1
            edges[idx[x],j]=len(to)
            to.append((idx[x],idx[tuple(y)]))
    plaq=[]
    for i in range(len(sites)):
        for a,b in [(0,1),(0,2),(1,2)]:
            e=edges[i,a]
            f=edges[i,b]
            plaq.append((e,edges[to[e][1],b],edges[to[f][1],a],f))
    for i in range(len(sites)):
        if (i,3) in edges:
            for a in range(3):
                e=edges[i,a]
                f=edges[i,3]
                plaq.append((e,edges[to[e][1],3],edges[to[f][1],a],f))
    return sites,np.array(to),np.array(plaq)


def eliminate(eq):
    piv={}
    for row,b in eq:
        while row:
            j=row.bit_length()-1
            if j not in piv:
                piv[j]=row,b
                break
            u,v=piv[j]
            row^=u
            b^=v
        else:
            assert b==0
    value=0
    for j,(row,b) in sorted(piv.items()):
        if bin(row&value).count('1')%2!=b:
            value|=1<<j
    return value,len(piv)


def signs(sites,edges,faces,bits):
    system=[(sum(1<<int(j) for j in face),int(b)) for face,b in zip(faces,bits)]
    val,rank=eliminate(system)
    assert rank==len(edges)-len(sites)-2
    return np.array([(-1)**((val>>i)&1) for i in range(len(edges))])


def check_flat(sites,edges,flags):
    # Solve directly for site signs and the three seam periods.
    n=len(sites)
    eq=[]
    for (j,k),sgn in zip(edges,flags):
        coeff=(1<<int(j))^(1<<int(k))
        for mu in range(3):
            if sites[k][mu]<sites[j][mu]:
                coeff^=1<<(n+mu)
        eq.append((coeff,int(sgn<0)))
    _,rank=eliminate(eq)
    assert rank==n+2


def plaquette(U,f):
    return mul(mul(U[f[:,0]],U[f[:,1]]),inv(mul(U[f[:,3]],U[f[:,2]])))


def trial(s,T,rng,stats):
    sites,edges,faces=geometry(s,T)
    n=len(sites)
    m=len(edges)
    x,y=edges.T
    U=normalize(rng.normal(size=(m,4)))
    W=normalize(rng.normal(size=(n,4)))
    Z=mul(mul(W[x],U),inv(W[y]))
    raw=plaquette(U,faces)
    R=plaquette(Z,faces)
    assert np.max(abs(raw[:,0]-R[:,0]))<1e-12
    A=raw[:3*n].reshape((n,3,4))
    P=A[:,:,None]
    Q=A[:,None,:]
    E=U[:,None,None,:]
    Y=mul(mul(E,Q[y]),inv(E))
    # The loop measurements below are all computed by quaternion multiplication.
    gram_loop=mul(P,Q)[...,0]
    gram_inv=mul(P,inv(Q))[...,0]
    cross_loop=mul(P[x],Y)[...,0]
    cross_inv=mul(P[x],inv(Y))[...,0]
    z=A[...,0]
    for adjoint in [False,True]:
        V=(A[...,1:]*((z[...,None]) if adjoint else 1)).swapaxes(-1,-2)
        d=np.linalg.svd(V,compute_uv=False)
        stats["frames"]+=n
        assert d.min()>1e-9
        at=polar(V)
        sol=orient(at)
        target=sol[x].swapaxes(-1,-2)@rotate(U)@sol[y]
        for bits in [None,44]:
            def get(t):
                return t if bits is None else np.floor(t*(2**bits))/(2**bits)
            if adjoint:
                gram=(get(gram_inv**2)-get(gram_loop**2))/4
                scalar=get(z**2)
                diag=scalar*(1-scalar)
                C=(get(cross_inv**2)-get(cross_loop**2))/4
            else:
                scalar=get(z)
                gram=scalar[:,:,None]*scalar[:,None,:]-get(gram_loop)
                diag=1-scalar**2
                C=scalar[x,:,None]*scalar[y,None,:]-get(cross_loop)
            gram=(gram+gram.swapaxes(-1,-2))/2
            gram[:,np.arange(3),np.arange(3)]=diag
            assert np.max(abs(gram-V.swapaxes(-1,-2)@V))<1e-11
            assert np.max(abs(C-V[x].swapaxes(-1,-2)@rotate(U)@V[y]))<1e-11
            u=inverse_root(gram)
            H=polar(u[x]@C@u[y])
            err=np.max(abs(orient(H)-target),axis=(1,2))
            zmin=np.minimum(d[x,-1],d[y,-1])
            assert np.max(err*zmin**2)<1e-10
            assert np.max(err)<0.03
            stats["link_comparisons"]+=m
            stats["reflections"]+=int(np.sum(np.linalg.det(H)<0))
    # Rotate to arbitrary vertex gauges, lose the lift signs, solve the
    # plaquette signs, and check the difference by an independent vertex system.
    for j in range(4):
        flips=1-2*rng.integers(0,2,size=m)
        lift=Z*flips[:,None]
        p=plaquette(lift,faces)
        assert np.min(abs(raw[:,0]))>1e-10
        sol=signs(sites,edges,faces,(p[:,0]*raw[:,0]<0))
        recovered=plaquette(lift*sol[:,None],faces)
        assert np.max(abs(recovered[:,0]-raw[:,0]))<1e-12
        check_flat(sites,edges,flips*sol)
        stats["sign_systems"]+=1
        stats["plaquette_checks"]+=len(faces)

def exact_components(rng,n=256):
    for _ in range(n):
        q=[rng.randint(-500,500) for _ in range(4)]
        p=[rng.randint(-500,500) for _ in range(4)]
        d=sum(i*j for i,j in zip(q[1:],p[1:]))
        a=q[0]*p[0]
        assert (a+d)**2-(a-d)**2==4*a*d
        w=[q[0]*x for x in q[1:]]
        v=[p[0]*x for x in p[1:]]
        assert sum(x*y for x,y in zip(w,v))==a*d
        assert sum(x*x for x in w)==q[0]**2*(sum(x*x for x in q)-q[0]**2)
    return n


def main():
    ap=argparse.ArgumentParser()
    ap.add_argument('--write',action='store_true')
    args=ap.parse_args()
    rng=np.random.default_rng(20261227)
    stats=dict(components=exact_components(Random(994)),frames=0,link_comparisons=0,
               reflections=0,sign_systems=0,plaquette_checks=0)
    for s in [4,5]:
        for T in [1,2,3]:
            trial(s,T,rng,stats)
    assert stats['reflections']>0
    out=json.dumps(stats,indent=2,sort_keys=True)+'\n'
    if args.write:
        OUT.write_text(out)
    assert OUT.read_text()==out
    print(out)


if __name__=='__main__':
    main()

