"""Gauge covariance and product rule checks for projected and overlapping frames."""
import argparse
from collections import Counter
import json
from pathlib import Path
import numpy as np
from functools import lru_cache
from itertools import product
from scipy.spatial.transform import Rotation
from scipy.linalg import cho_factor, cho_solve

if not __debug__:
    raise RuntimeError("Use assertions")

OUT=Path(__file__).resolve().parents[1]/"data/wilson_frame_patching_tests.json"


def add(x,z):
    return tuple(a+b for a,b in zip(x,z))


def rect(d,s):
    return tuple(product(range(-s,s+1),repeat=d))


def layout(d,s):
    g=rect(d,s)
    ids={v:i for i,v in enumerate(g)}
    edges=[(v,i) for v in g for i in range(d) if v[i]<s]
    us=np.eye(d,dtype=int)
    start=np.array([ids[v] for v,i in edges])
    end=np.array([ids[add(v,us[i])] for v,i in edges])
    D=np.eye(len(g))[end]-np.eye(len(g))[start]
    anchor=ids[(0,)*d]
    M=D.T@D
    M[anchor,anchor]+=1
    solver=cho_solve(cho_factor(M),D.T)
    return g,ids,edges,start,end,D,solver


def patch_tests(cnt,d,s,steps):
    rng=np.random.default_rng(2109+d)
    g,ids,edges,start,end,D,solver=layout(d,s)
    us=np.eye(d,dtype=int)
    y=(0,)*d
    eye=np.eye(3)
    scale=1000.

    @lru_cache(None)
    def gauge(v):
        return Rotation.random(random_state=rng).as_matrix()

    @lru_cache(None)
    def link(v,i,j):
        if j:
            return gauge(v)@link(v,i,0)@gauge(add(v,us[i])).T
        return Rotation.from_rotvec(rng.normal(size=3)*2/scale).as_matrix()

    @lru_cache(None)
    def P(x,z,j):
        out=eye
        v=z
        for i in range(d):
            while v[i]<x[i]:
                out=link(v,i,j).T@out
                v=add(v,us[i])
            while v[i]>x[i]:
                v=add(v,-us[i])
                out=link(v,i,j)@out
        assert v==x
        return out

    @lru_cache(None)
    def base(z,j):
        p=np.array([P(add(v,z),z,j).T for v in g])
        U=np.array([link(add(v,z),i,j) for v,i in edges])
        R=p[start]@U@p[end].transpose(0,2,1)
        q=Rotation.from_matrix(R).as_quat()
        assert min(q[:,3])>0.
        a=q[:,:3]*scale
        h=solver@a
        proj=a-D@h
        assert np.linalg.norm(D.T@proj)<1e-9
        out=(Rotation.from_rotvec(h*2/scale).as_matrix()@p).transpose(0,2,1)
        left=out[start]-U@out[end]
        ratio=np.linalg.norm(left)**2*scale**2/(8*np.linalg.norm(proj)**2)
        assert abs(ratio-1)<0.03
        cnt["projected_patches"]+=1
        return out

    @lru_cache(None)
    def A(x,z,j,r):
        if r==s:
            return base(z,j)[ids[tuple(a-b for a,b in zip(x,z))]]
        w=rect(d,r//2-1)
        pts=[add(x,v) for v in w]
        return sum(A(x,t,j,r//2)@P(t,z,j) for t in pts)/len(w)

    for r in [s*2**k for k in range(1,steps+1)]:
        for v in (y,tuple(-1 for i in range(d))):
            for i in range(d):
                x=add(v,us[i])
                U=link(v,i,0)
                w=rect(d,r//2-1)
                a={add(v,t) for t in w}
                b={add(x,t) for t in w}
                assert len(a^b)*(r-1)==2*len(w)
                du=A(v,y,0,r)-U@A(x,y,0,r)
                lead=sum((A(v,t,0,r//2)-U@A(x,t,0,r//2))@P(t,y,0)
                         for t in a)/len(w)
                err=sum(((t in a)-(t in b))*(A(x,t,0,r//2)@P(t,y,0)-P(x,y,0))
                        for t in a^b)/len(w)
                assert np.linalg.norm(du-lead-U@err)<1.e-12
                cnt["overlap_product_rules"]+=1
                for u in (x,v):
                    r0=A(u,y,0,r)
                    r1=A(u,y,1,r)
                    assert np.linalg.norm(gauge(u)@r0@gauge(y).T-r1)<1.e-11
                    assert np.linalg.norm(r0,2)<1+1e-12
                    cnt["endpoint_covariance_and_contraction"]+=1
                f=rng.normal(size=3)
                t=rng.normal(size=3)
                d0=A(v,y,0,r).T@f-A(x,y,0,r).T@t
                d1=A(v,y,0,r).T@(f-U@t)+du.T@(U@t)
                assert np.linalg.norm(d0-d1)<1.e-12
                cnt["coordinate_difference_rules"]+=1


def main():
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument("--write",action="store_true")
    args=p.parse_args()
    cnt=Counter()
    patch_tests(cnt,3,2,2)
    patch_tests(cnt,4,1,2)
    s=json.dumps({"counts":cnt, "scope":"finite diagnostics only"},sort_keys=True,indent=2)+"\n"
    if args.write:
        OUT.write_text(s)
    assert OUT.read_text()==s
    print(s)


if __name__=="__main__":
    main()

