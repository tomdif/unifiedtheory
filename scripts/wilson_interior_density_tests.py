"""Interior forest Gaussian, harmonic mean and covariance tests in four dimensions."""
import argparse
from collections import Counter
import json
from pathlib import Path
import numpy as np
from itertools import combinations
from scipy.sparse import csr_matrix
from scipy.sparse.linalg import splu

if not __debug__:
    raise RuntimeError("Use assertions")

OUT=Path(__file__).resolve().parents[1]/"data/wilson_interior_density_tests.json"


def test(cnt,n):
    d=4
    x=np.indices((n,)*d).reshape(d,-1).T
    interior=np.all((x>0)&(x<n-1),axis=1)
    a,i=np.where(x<n-1)
    b=a+n**(d-1-i)
    free=interior[a]|interior[b]
    idx=-np.ones((n**d,d),int)
    idx[a,i]=np.arange(len(a))
    us=np.eye(d,dtype=int)
    units=n**np.arange(d-1,-1,-1)
    fields=[]
    row=[]
    col=[]
    val=[]
    for j,k in combinations(range(d),2):
        z=np.flatnonzero((x[:,j]<n-1)&(x[:,k]<n-1))
        row.extend(np.repeat(np.arange(len(z))+len(fields),4))
        col.extend(np.column_stack((idx[z,j],idx[z+units[j],k],
                                     idx[z+units[k],j],idx[z,k])).ravel())
        val.extend([1.,1.,-1.,-1.]*len(z))
        fields.extend((int(v),j,k) for v in z)
    C=csr_matrix((val,(row,col)),shape=(len(fields),len(a)))
    rows={v:j for j,v in enumerate(fields)}
    rng=np.random.default_rng(8123+n)
    r=rng.normal(size=len(a))
    r[free]=0
    F=C[:,free]
    Cov=[]
    means=[]
    chosen=np.array([t for t,(v,j,k) in enumerate(fields)
                     if np.all(abs(x[v]-n//2)<=1) and x[v,j]<n-2 and x[v,k]<n-2])
    chosen=chosen[:43]
    for k in (0,1,3):
        mask=free&~((i==k)&interior[b])
        assert free.sum()-mask.sum()==interior.sum()
        A=C[:,mask]
        chol=splu((A.T@A).tocsc())
        H=C@r-A@chol.solve(A.T@(C@r))
        assert np.linalg.norm(F.T@H)<1.e-9
        V=A[chosen]
        R=V@chol.solve(V.toarray().T)
        assert max(np.linalg.eigvalsh(R))<1+1e-9
        Cov.append(R)
        means.append(H)
        cnt["forest_co_closed_means"]+=1
        for t,(v,j,l) in enumerate(fields):
            if interior[v] and x[v,j]<n-2 and x[v,l]<n-2:
                Lap=8*H[t]-sum(H[rows[v+u,j,l]]+H[rows[v-u,j,l]] for u in units)
                assert abs(Lap)<1.e-9
                cnt["interior_harmonic_entries"]+=1
    for H,R in zip(means,Cov):
        assert np.linalg.norm(H-means[0])+np.linalg.norm(R-Cov[0])<1.e-9
        cnt["forest_changes"]+=1
    V=F[chosen]
    P=V.T.toarray()
    for _ in range(12):
        P-=F.T@(F@P)/16
        Z=V@P
        assert min(np.linalg.eigvalsh(Z))>-1.e-10
        cnt["monotone_covariance_increments"]+=1
    a=V.T.toarray()
    b=np.zeros_like(a)
    for _ in range(12):
        b+=a/16
        a-=F.T@(F@a)/16
    assert np.min(np.linalg.eigvalsh(Cov[0]-V@b))>-1e-10
    cnt["lower_filter_comparisons"]+=1


def main():
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument("--write",action="store_true")
    args=p.parse_args()
    cnt=Counter()
    for n in (4,5,6):
        test(cnt,n)
    s=json.dumps({"counts":cnt, "scope":"finite diagnostics only"},sort_keys=True,indent=2)+"\n"
    if args.write:
        OUT.write_text(s)
    assert OUT.read_text()==s
    print(s)


if __name__=="__main__":
    main()

