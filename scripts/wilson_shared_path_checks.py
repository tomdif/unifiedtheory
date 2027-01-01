"""Check reciprocal path loads with a common prefix and arbitrary endpoints."""
import argparse
from collections import Counter
import json
from pathlib import Path
import numpy as np
from itertools import product

if not __debug__:
    raise RuntimeError("Use assertions")

OUT=Path(__file__).resolve().parents[1]/"data/wilson_shared_path_checks.json"


def check(s,rng,cnt):
    vertices=list(product(range(s),repeat=4))
    pts=np.asarray(vertices)
    n=len(pts)
    idx={x:i for i,x in enumerate(vertices)}
    dist=1.+np.max(abs(pts[:,None]-pts[None,:]),axis=2)
    K2,K3=dist**(-2),dist**(-3)
    # Force a shared segment through a prescribed link even for endpoints
    # near the root. Each row is allowed a bounded number of visits.
    visits=np.zeros_like(K2)
    for j,x in enumerate(pts):
        y=np.zeros(4,dtype=int)
        for k,z in [(0,s-1),*((k,x[k]) for k in rng.permutation(4))]:
            while y[k]!=z:
                visits[j,idx[tuple(y)]]+=1
                y[k]+=np.sign(z-y[k])
        assert np.array_equal(y,x)
    assert visits[:,0].sum()>=n
    cnt["shared_root_occurrences"]+=int(visits[:,0].sum())
    pairs=K3@K3
    c=np.max(pairs/K2)
    for loads in (visits,visits+K3+K3[0],visits+K3[rng.permutation(n)]):
        A=loads@K3
        row=np.sum(A*A,axis=1)
        weighted=np.max(loads@K2,axis=1)
        assert np.all(row<=c*weighted*loads.sum(axis=1)+1e-10)
        cnt['kernel_row_bounds']+=n
        for w in (np.ones(n)/n,rng.random(n)/n,
                  np.abs(rng.integers(-1,2,size=n))/n):
            recip=np.sum((w[:,None]*A)*(w[None,:]*A.T))
            budget=max(w)*w.sum()*max(row)
            assert recip<=np.dot(w,(A*A)@w)+1e-12<=budget+2e-12
            cnt["reciprocal_squares"]+=1
            g=s**(-100/99)
            theta=s**(-40/99)
            R=(g*s**3/theta)*(K3.T@(w[:,None]*loads))
            direct=np.dot(w,((loads@R)*K3).sum(axis=1))/s
            assert abs(direct-recip*g*s*s/theta)<2e-12
            eq=g*s**3/theta*np.dot(w*K3.sum(axis=1),loads.sum(axis=1))
            assert abs(R.sum()-eq)<1e-9
            assert np.max(R.sum(axis=1))<=g*s**3/theta*max(w@K3)*max(loads.sum(axis=1))+1e-9
            cnt['shared_derivative_identities']+=2


def main():
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument("--write",action="store_true")
    args=p.parse_args()
    cnt=Counter()
    rng=np.random.default_rng(421256)
    for s in (2,3,4,5):
        check(s,rng,cnt)
    s=json.dumps({"counts":cnt, "scope":"Finite path kernel rows and shared derivative double sums only."},sort_keys=True,indent=2)+"\n"
    if args.write:
        OUT.write_text(s)
    assert OUT.read_text()==s
    print(s)


if __name__=="__main__":
    main()

