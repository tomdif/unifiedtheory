"""Quadratic-score bound on convex restrictions and exact Gaussian variance split."""
import argparse
from collections import Counter
import json
from pathlib import Path
import numpy as np
from numpy.polynomial.legendre import leggauss

if not __debug__:
    raise RuntimeError("Use assertions")

OUT=Path(__file__).resolve().parents[1]/"data/wilson_convex_score_tests.json"


def score(cnt):
    # Product grid on a rectangle. The posterior need not be even.
    x,w=leggauss(88)
    rng=np.random.default_rng(1847)
    for j in range(24):
        P=rng.normal(size=(2,2))
        H=P.T@P+.45*np.eye(2)
        C=np.linalg.inv(H)
        D=rng.normal(size=(2,2))
        D=D+D.T
        a=rng.normal(size=2)
        b=rng.normal(size=2)
        u=rng.normal(size=2)
        center=rng.uniform(-1,1,2)
        radius=rng.uniform(.3,3,2)
        X=center+radius*np.stack(np.meshgrid(x,x),axis=2).reshape(-1,2)
        p=np.outer(w,w).ravel()*np.exp(-.5*np.sum((X@H)*X,axis=1)+X@u-.2*(X@b)**4)
        p/=p.sum()
        mean=p@X
        g=X@D+a
        grad=p@g
        Q=np.sum(X*(g+a),axis=1)/2.
        variance=p@(Q-p@Q)**2
        bound=grad@C@grad+.5*p@np.sum(((g-grad)@C)*(g-grad),axis=1)
        trace=grad@C@grad+.5*np.trace(C@D@C@D)
        assert variance<=bound+1e-9
        assert bound<=trace+1e-9
        cnt["convex_quadratic_scores"]+=1


def split(cnt):
    rng=np.random.default_rng(3267)
    for n in (2,10,32,50):
        D=rng.normal(size=(n,n))/np.sqrt(n)
        D=D.T@D+.3*np.eye(n)
        E=rng.normal(size=(n,n))/np.sqrt(n)
        E=.02*(E+E.T)
        T=D+E
        for k in (.03,.2,.4,1.2,3.7):
            C=np.linalg.inv(D+k*np.eye(n))
            A=np.linalg.inv(T+k*np.eye(n))
            posterior=k*np.eye(n)-k*k*A
            rhs=k*D@C+k*k*C@(E-E@A@E)@C
            assert np.linalg.norm(posterior-rhs)<1e-10
            assert np.linalg.norm(posterior-np.linalg.inv(np.linalg.inv(T)+np.eye(n)/k))<1e-10
            exact=A+k*k*A@np.linalg.solve(posterior,A)
            assert np.linalg.norm(exact-np.linalg.inv(T))<1e-10
            cnt["smoothed_gaussian_curvatures"]+=1
            cnt["posterior_marginal_splits"]+=1


def main():
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument("--write",action="store_true")
    args=p.parse_args()
    cnt=Counter()
    score(cnt)
    split(cnt)
    s=json.dumps({"counts":cnt, "scope":"finite diagnostics only"},sort_keys=True,indent=2)+"\n"
    if args.write:
        OUT.write_text(s)
    assert OUT.read_text()==s
    print(s)


if __name__=="__main__":
    main()

