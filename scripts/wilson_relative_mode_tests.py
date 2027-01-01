"""Discrete relative one-form and two-form modes, including all zero frequencies."""
import argparse
from collections import Counter
import json
from pathlib import Path
import numpy as np
from wilson_relative_coulomb_tests import cube,delta
from itertools import combinations,product

if not __debug__:
    raise RuntimeError("Use assertions")

OUT=Path(__file__).resolve().parents[1]/"data/wilson_relative_mode_tests.json"


def modes(cnt):
    d=4
    for m in (1,2,3):
        l=m+1
        d0,curl,free,_,_=cube(d,m)
        D=curl[:,:len(free)]
        used=np.any(D!=0,axis=1)
        D=D[used,:]
        Delta=delta(d,m,free)
        faces=[]
        for x in product(range(l+1),repeat=d):
            for i,j in combinations(range(d),2):
                if x[i]>=l or x[j]>=l:
                    continue
                if all(0<x[k]<l for k in range(d) if k not in (i,j)):
                    faces.append((x,i,j))
        assert len(faces)==len(D)
        def basis(q,X,I):
            X=np.asarray(X)
            c=np.where(q>0,np.sqrt(2.),1.)
            p=np.pi*q/l
            return np.prod(np.where(I,np.cos(p*(X+.5))*c,np.sqrt(2.)*np.sin(p*X)),axis=1)/l**2
        epos=np.array([v[0] for v in free])
        elabel=np.eye(4,dtype=bool)[[v[1] for v in free]]
        fpos=np.array([v[0] for v in faces])
        flabel=np.zeros_like(fpos,dtype=bool)
        for z,(_,i,j) in enumerate(faces):
            flabel[z,[i,j]]=True
        A=[]
        B=[]
        zeros=0
        for qt in product(range(l),repeat=d):
            q=np.array(qt)
            if np.count_nonzero(q)<2:
                continue
            s=2*np.sin(np.pi*q/(2*l))
            f0=basis(q,fpos,flabel)
            F={}
            for i,j in combinations(range(d),2):
                if any(q[k]==0 for k in range(d) if k not in (i,j)):
                    F[i,j]=np.zeros(len(faces))
                    continue
                f=f0*flabel[:,i]*flabel[:,j]
                B.append(f)
                F[i,j]=f
            if np.count_nonzero(q)<3:
                continue
            e0=basis(q,epos,elabel)
            a=[]
            for i in range(d):
                if any(q[k]==0 for k in range(d) if k!=i):
                    a.append(np.zeros(len(free)))
                    continue
                v=e0*elabel[:,i]
                A.append(v)
                a.append(v)
                face=sum(F[k,j]*((s[k] if j==i else 0)-(s[j] if k==i else 0))
                         for k,j in combinations(range(d),2))
                assert np.linalg.norm(D@v-face)<1e-11
                assert np.linalg.norm(Delta@v-v*np.dot(s,s))<1e-11
                cnt["discrete_exterior_derivatives"]+=1
                cnt["kinetic_eigenvectors"]+=1
            if (q==0).any():
                assert np.linalg.norm(d0.T@np.sum(a,axis=0))<1e-11
                if max(q)==1:
                    zeros+=1
                cnt["one_zero_divergence_free"]+=1
            else:
                X=np.array(list(product(range(1,m+1),repeat=d)))
                theta=basis(q,X,np.zeros_like(X,dtype=bool))
                assert np.linalg.norm(d0@theta-s@np.stack(a))<1e-11
                cnt["gradient_polarizations"]+=1
        for bl,dim in ((A,len(free)),(B,len(faces))):
            B0=np.stack(bl)
            assert B0.shape==(dim,dim)
            assert np.linalg.norm(B0@B0.T-np.eye(dim))<1e-9
            cnt["complete_mode_bases"]+=1
        assert zeros==4
        cnt["four_lowest_modes_per_color"]+=1


def main():
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument("--write",action="store_true")
    args=p.parse_args()
    cnt=Counter()
    modes(cnt)
    s=json.dumps({"counts":cnt, "scope":"finite diagnostics only"},sort_keys=True,indent=2)+"\n"
    if args.write:
        OUT.write_text(s)
    assert OUT.read_text()==s
    print(s)


if __name__=="__main__":
    main()

