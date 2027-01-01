"""Penalized angular tests and reflections in the six two-form coordinates."""
import argparse
from collections import Counter
import json
from pathlib import Path
import numpy as np
from itertools import combinations,product

if not __debug__:
    raise RuntimeError("Use assertions")

OUT=Path(__file__).resolve().parents[1]/"data/wilson_penalized_gram_checks.json"


idx=list(combinations(range(4),2))
ps=[(0,i,j) for i,j in combinations(range(6),2)]
ps+=[(1,i,j) for i,j in combinations(range(6),2) if set(idx[i]) & set(idx[j])]
eta=1/(24*len(ps))


def reflect(x,p):
    ty,i,j=p
    swap=sorted(set(idx[i])^set(idx[j]))
    O=np.eye(4)
    if ty:
        a,b=swap
        O[[a,b]]=O[[b,a]]
    else:
        O[swap[0],swap[0]]=-1
    M=np.array([[O[a,c]*O[b,d]-O[a,d]*O[b,c] for c,d in idx] for a,b in idx])
    return M@x


def W(x,a,l):
    N=(x*x).sum()
    if N==0:
        return np.zeros(len(ps)),np.zeros(len(ps)),0
    G=x@x.T/N
    t=np.exp(min(0,(np.sqrt(N)-a)/l))
    w=np.array([(G[i,j] if k==0 else G[i,i]-G[j,j]) for k,i,j in ps])*t
    p=w*w-eta*t*t
    return w,p,t


def check(cnt):
    rng=np.random.default_rng(61215)
    assert len(ps)==27
    for z in (0,.1,2.5,5,30):
        for d in (1,2,3):
            for _ in range(10):
                x=rng.normal(size=(6,3))
                if d<3:
                    x[:,d:]=0
                x*=z/np.linalg.norm(x)
                w,p,t=W(x,5,1)
                assert 24*p.sum()+1e-12>=t*t
                assert np.max(abs(p))<=1+1e-14
                cnt["penalized_rank_tests"]+=1
                for i,mark in enumerate(ps):
                    y=reflect(x,mark)
                    a,b,s=W(y,5,1)
                    assert abs(a[i]+w[i])<2e-13
                    assert abs(b[i]-p[i])<2e-13
                    assert abs(s-t)<2e-13
                    cnt["reflection_parities"]+=1
                for a,l,eps in product((12,100),(1,2),(.4,.01,.0001)):
                    Q=np.linalg.qr(rng.normal(size=(3,3)))[0]
                    e=rng.normal(size=(6,3))
                    y=(x+eps*l*e/np.linalg.norm(e))@Q
                    u,_,s=W(y,a,l)
                    v,_,t=W(x,a,l)
                    diff=(u-v)**2
                    assert np.max(diff)<=100*eps**2*t*t+4*np.exp(-a/l)+1e-15
                    cnt["angular_comparisons"]+=len(ps)
    # Independently perturb nearly orthogonal rows of maximal rank.
    for _ in range(100):
        X=np.linalg.qr(rng.normal(size=(6,3)))[0]
        w,p,t=W(X,6,1)
        assert abs(np.trace((X@X.T)@(X@X.T))-3)<1e-12
        assert t*t<=24*p.sum()+1e-15
        if min(p)<0:
            cnt["negative_individual_penalties"]+=1
        cnt["rank_three_frames"]+=1
    assert cnt["negative_individual_penalties"]>80


def main():
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument("--write",action="store_true")
    args=p.parse_args()
    cnt=Counter()
    check(cnt)
    s=json.dumps({"counts":cnt, "scope":"Floating point angular checks for bounded six-vector tests only."},sort_keys=True,indent=2)+"\n"
    if args.write:
        OUT.write_text(s)
    assert OUT.read_text()==s
    print(s)


if __name__=="__main__":
    main()

