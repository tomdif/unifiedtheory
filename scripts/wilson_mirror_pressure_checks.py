"""Mirror cells, variational tilts, disjoint conditional entropy and doubling."""
import argparse
from collections import Counter
import json
from pathlib import Path
import numpy as np
from itertools import product
from math import log,exp

if not __debug__:
    raise RuntimeError("Use assertions")

OUT=Path(__file__).resolve().parents[1]/"data/wilson_mirror_pressure_checks.json"


def divergence(a,b):
    return float((a*np.log(a/b)).sum())


def probabilities(rng,m):
    x=rng.uniform(.01,1.,size=m)
    return x/x.sum()


def entropy(cnt):
    rng=np.random.default_rng(3572)
    for n in range(2,18):
        for _ in range(21):
            x=probabilities(rng,n)
            y=probabilities(rng,n)
            V=rng.uniform(-1,1,n)
            t=rng.uniform(.05,5)
            weights=x*np.exp(t*V)
            z=weights.sum()
            rho=weights/z
            rhs=V@rho-divergence(rho,x)/t
            lhs=V@y-divergence(y,x)/t
            assert abs(rhs-log(z)/t)<2e-12
            assert abs(rhs-lhs-divergence(y,rho)/t)<2e-12
            assert lhs<=rhs+1e-12
            cnt["variational_competitors"]+=1
            A=V>0
            assert y[A].sum()<=2*x[A].sum()+divergence(y,x)+1e-12
            assert x[A].sum()<=2*y[A].sum()+2*divergence(y,x)+1e-12
            cnt["event_comparisons"]+=2
    for d in range(2,9):
        for _ in range(40):
            base=np.stack([probabilities(rng,2) for k in range(d)])
            comp=probabilities(rng,2**d)
            inds=np.array(list(product(range(2),repeat=d)))
            marginal=np.array([comp[inds[:,j]==1].sum() for j in range(d)])
            mar=np.stack([1-marginal,marginal],axis=1)
            ref=np.prod(base[np.arange(d),inds],axis=1)
            joint=np.prod(mar[np.arange(d),inds],axis=1)
            gap=divergence(comp,ref)-sum(divergence(a,b) for a,b in zip(mar,base))
            assert abs(gap-divergence(comp,joint))<5e-12 and gap>=-1e-12
            cnt["conditional_product_identities"]+=1


def diagonal(cnt):
    for n2 in [1,2]:
        n=np.array([1.,0.,0.,0.]) if n2==1 else np.array([1.,-1.,0.,0.])
        for r in [1,2,4,8]:
            a=16*r+16
            for k in [2,3,7]:
                period=2*k*a
                for h in range(period):
                    x=np.array([h,2,3,5],dtype=int)
                    if n2==2:
                        x[0]+=2
                    assert x@n==h
                    height=h%a
                    if not (a/4<=height<=3*a/4):
                        continue
                    xn=x-2*height*n/n2
                    assert np.all(xn==np.round(xn))
                    assert a/4<=xn@n%a<=3*a/4
                    assert np.linalg.norm(x-xn)<=2*a
                    shift=period*n/n2
                    y=x-2*h*n/n2
                    assert (y-(x-2*(h-period//2)*n/n2)+shift==0).all()
                    assert min(height,a-height)>2*r
                    cnt["marked_centers"]+=1
                assert sum(1 for h in range(period) if a/4<=h%a<=3*a/4)>=period/2
                cnt["mask_densities"]+=1

def reflected_z2(cnt):
    # Z2 Wilson comparison on the quotient by (2,-2),(2,2), eight sites.
    sites=[(h,s) for h in range(4) for s in range(4) if h%2==s%2]
    def p(x):
        return x[0]%4,x[1]%4
    def refl(x):
        return p((-x[0],x[1]))
    edges=[]
    faces=[]
    for h,s in sites:
        x=(h,s)
        y=p((h+1,s+1))
        z=p((h-1,s+1))
        w=p((h,s+2))
        edges.extend([(x,y),(x,z)])
        faces.append([(x,y),(y,w),(z,w),(x,z)])
    assert len(set(edges))==16
    low=[e for e in edges if all(x[0]<=2 for x in e)]
    high=[tuple(map(refl,e)) for e in low]
    assert len(low)==8 and set(low+high)==set(edges)
    cuts=[0,0,0]
    for f in faces:
        a=sum(e in low for e in f)
        cuts[a//2]+=1
    assert cuts==[2,4,2]
    Y=np.arange(2**16,dtype=np.int64)
    edge_sign={e:1-2*((Y>>i)&1) for i,e in enumerate(low+high)}
    base=np.ones(len(Y),dtype=np.int64)
    for f in faces:
        g=np.prod([edge_sign[e] for e in f],axis=0)
        base*=4+g
    for mark in ([],[low[0]],[low[2],low[6]],low[:6]):
        q=np.ones(len(Y),dtype=np.int64)
        w=np.ones(len(Y),dtype=np.int64)
        for e in mark:
            q*=edge_sign[e]
            w*=edge_sign[tuple(map(refl,e))]
        mat=(base*(3+q)*(3+w)).reshape(256,256)
        assert (mat==mat.T).all()
        eig=np.linalg.eigvalsh(mat/mat.sum())
        assert min(eig)>-1e-12
        assert sum(eig>1e-10)>2
        cnt["reflected_z2_gram_eigenvalues"]+=len(eig)
        cnt["z2_configurations"]+=len(Y)
        for i in range(40):
            a=np.cos((np.arange(256)+1)*(i+1)*.15)
            assert -(a@mat@a)/mat.sum()<=1e-12
            cnt["odd_reflection_tests"]+=1


def main():
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument("--write",action="store_true")
    args=p.parse_args()
    cnt=Counter()
    entropy(cnt)
    diagonal(cnt)
    reflected_z2(cnt)
    s=json.dumps({"counts":cnt, "scope":"Finite Z2 mirror controls and entropy calculations only."},sort_keys=True,indent=2)+"\n"
    if args.write:
        OUT.write_text(s)
    assert OUT.read_text()==s
    print(s)


if __name__=="__main__":
    main()

