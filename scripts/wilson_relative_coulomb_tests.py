"""Finite relative Hodge identities, actual boundary source, and quaternion log slice Jacobian."""
import argparse
from collections import Counter
import json
from pathlib import Path
import numpy as np
from itertools import product, combinations

if not __debug__:
    raise RuntimeError("Use assertions")

OUT=Path(__file__).resolve().parents[1]/"data/wilson_relative_coulomb_tests.json"


def neighbor(x,i,step=1):
    return tuple(z+step*(j==i) for j,z in enumerate(x))


def cube(d,m):
    l=m+1
    verts=list(product(range(l+1),repeat=d))
    interior=[x for x in verts if min(x)>0 and max(x)<l]
    vi={x:j for j,x in enumerate(interior)}
    edges=[(x,i) for x in verts for i in range(d) if x[i]<l]
    free=[(x,i) for x,i in edges if x in vi or neighbor(x,i) in vi]
    fixed=[e for e in edges if e not in free]
    ei={e:j for j,e in enumerate(free+fixed)}
    d0=np.zeros((len(free),len(vi)))
    for j,(x,i) in enumerate(free):
        y=neighbor(x,i)
        if y in vi:
            d0[j,vi[y]]=1
        if x in vi:
            d0[j,vi[x]]=-1
    rows=[]
    for x in verts:
        for i,j in combinations(range(d),2):
            if x[i]>=l or x[j]>=l:
                continue
            row=np.zeros(len(ei))
            row[[ei[x,i],ei[neighbor(x,i),j],ei[neighbor(x,j),i],ei[x,j]]]=[1,1,-1,-1]
            rows.append(row)
    return d0,np.array(rows),free,fixed,vi


def boundary(d,m,free,fixed):
    ei={e:j for j,e in enumerate(free)}
    out=np.zeros((len(free),len(fixed)))
    for k,(x,i) in enumerate(fixed):
        # One fixed tangent, viewed from every incident boundary plane.
        for j in range(d):
            if j==i or x[j] not in (0,m+1):
                continue
            eps=1 if x[j]==0 else -1
            z=neighbor(x,j,eps)
            if (z,i) in ei:
                out[ei[z,i],k]-=1
            tail=x if eps==1 else z
            for y,sign in ((tail,-eps),(neighbor(tail,i),eps)):
                if (y,j) in ei:
                    out[ei[y,j],k]+=sign
    return out


def delta(d,m,free):
    ei={e:j for j,e in enumerate(free)}
    out=np.zeros((len(free),len(free)))
    for k,(x,i) in enumerate(free):
        for j in range(d):
            for s in (-1,1):
                y=neighbor(x,j,s)
                if (y,i) in ei:
                    out[k,ei[y,i]]-=1
                elif j==i:
                    continue
                out[k,k]+=1
    return out


def relative(cnt):
    for d,m in ((2,1),(2,3),(3,2),(3,3),(4,1),(4,2),(4,3)):
        d0,curl,free,fixed,vi=cube(d,m)
        D=curl[:,:len(free)]
        Q=curl[:,len(free):]
        assert np.count_nonzero(D@d0)==0
        assert np.array_equal(D.T@Q,boundary(d,m,free,fixed))
        A=delta(d,m,free)
        assert np.array_equal(A,D.T@D+d0@d0.T)
        assert np.array_equal(A@d0,d0@(d0.T@d0))
        assert abs(np.linalg.eigvalsh(A)[0]-4*(d-1)*np.sin(np.pi/(2*m+2))**2)<1e-11
        cnt["free_curl_and_normal_boundary_sources"]+=1
        cnt["relative_laplacian_incidences"]+=1
        cnt["lowest_kinetic_levels"]+=1


def cross(x):
    return np.cross(x,np.eye(3)).T


def block(L):
    n=len(L)
    return np.einsum("lm,lij->limj",np.eye(n),np.array(L)).reshape(3*n,3*n)


def jacobian(cnt):
    rng=np.random.default_rng(1619)
    for d,m in ((2,3),(3,2),(4,1),(4,2)):
        d0,_,free,_,vi=cube(d,m)
        d0=np.kron(d0,np.eye(3))
        n=d0.shape[1]
        E=np.linalg.qr(d0,mode="complete")[0][:,n:]
        A=d0.T@d0
        w,q=np.linalg.eigh(A)
        inv=(q*w**(-.5))@q.T
        for scale in (.01,.12,.28):
            logs=(E@rng.normal(size=E.shape[1])).reshape(-1,3)*scale
            L=[]
            T=np.zeros_like(d0)
            V=np.zeros_like(d0)
            for k,((x,i),a) in enumerate(zip(free,logs)):
                B=2*cross(a)
                th=2*np.linalg.norm(a)
                rot=np.eye(3)+np.sin(th)/th*B+(1-np.cos(th))/th**2*(B@B)
                J=np.eye(3)+(1-np.cos(th))/th**2*B+(th-np.sin(th))/th**3*(B@B)
                assert np.max(abs(rot-np.eye(3)-J@B))<1e-12
                L.append(J)
                ix=slice(3*k,3*k+3)
                T[ix]=np.linalg.solve(J,d0[ix])
                y=neighbor(x,i)
                if x in vi:
                    V[ix,3*vi[x]:3*vi[x]+3]=np.eye(3)
                if y in vi:
                    iy=slice(3*vi[y],3*vi[y]+3)
                    V[ix,iy]=-rot
                    T[ix,iy]+=B
            L=block(L)
            assert np.linalg.norm(L@T+V)<1e-10
            M=inv@d0.T@T@inv
            assert np.linalg.norm(M-M.T)<1e-10
            assert np.linalg.eigvalsh(M)[0]>0
            lhs=np.linalg.slogdet(np.c_[L@E,V])[1]
            rhs=np.linalg.slogdet(L)[1]+np.linalg.slogdet(M)[1]+.5*np.linalg.slogdet(A)[1]
            assert abs(lhs-rhs)<1e-9
            cnt["free_gauge_volume_jacobians"]+=1
            cnt["log_gauge_differentials"]+=1


def main():
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument("--write",action="store_true")
    args=p.parse_args()
    cnt=Counter()
    relative(cnt)
    jacobian(cnt)
    s=json.dumps({"counts":cnt, "scope":"finite diagnostics only"},sort_keys=True,indent=2)+"\n"
    if args.write:
        OUT.write_text(s)
    assert OUT.read_text()==s
    print(s)


if __name__=="__main__":
    main()

