"""Exact positivity obstruction for the reflected trace."""
import argparse
from collections import Counter
import json
from pathlib import Path
import numpy as np


if not __debug__:
    raise RuntimeError("Use assertions")

OUT=Path(__file__).resolve().parents[1]/"data/wilson_klein_counterexample_checks.json"


def example(x,y,z,epsilon):
    one=np.ones((5,5),dtype=object)
    E=np.identity(5,dtype=object)
    a,b=E[0],E[1]
    v=E[2:,:]
    T=np.zeros((25,25),dtype=object)
    for i in range(3):
        p,q=v[i],v[(i+1)%3]
        M=np.stack([x*a+y*p,x*b+y*q,z*(p+q)],axis=1)
        L=M@M.T+epsilon*(E+one)
        T+=np.kron(L,L)
    return T


def test(cnt):
    R=np.arange(25).reshape(5,5).T.flatten()
    for x,y,z,e in [(3,2,2,0),(300,200,200,1),(700,500,300,1)]:
        T=example(x,y,z,e)
        assert np.array_equal(T,T.T) and np.array_equal(T,T[R,:][:,R])
        assert (T>=0).all()
        if e: assert (T>0).all()
        A=T@T
        A=A@A
        A=A@A
        tr=int(np.trace(A[R]))
        q=int(np.sum(A*A))
        v=A@np.ones(25,dtype=object)
        p=int(v@v)
        r=int(v@A@v)
        assert 0<1000*tr*p<969*r
        assert 1000**2*tr**2<969**2*q
        cnt["exact_rayleigh_obstructions"]+=1
        cnt["exact_trace_obstructions"]+=1
        if e: cnt["strictly_positive_models"]+=1
        if x==3:
            cnt["trace_at_eight"]=tr
            cnt["trace_at_sixteen"]=q
            cnt["rayleigh_numerator"]=r
            cnt["rayleigh_denominator"]=p


def main():
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument("--write",action="store_true")
    args=p.parse_args()
    cnt=Counter()
    test(cnt)
    s=json.dumps({"counts":cnt, "scope":"exact comparison for finite positive matrix models only"},sort_keys=True,indent=2)+"\n"
    if args.write:
        OUT.write_text(s)
    assert OUT.read_text()==s
    print(s)


if __name__=="__main__":
    main()

