"""Posterior and marginal normalization tests for the logarithmic projection comparison."""
import argparse
from collections import Counter
import json
from pathlib import Path
import numpy as np
from numpy.polynomial.legendre import leggauss

if not __debug__:
    raise RuntimeError("Use assertions")

OUT=Path(__file__).resolve().parents[1]/"data/wilson_log_projection_tests.json"


def responses(cnt):
    rng=np.random.default_rng(812274)
    for n in (6,12,24,40):
        for k in (1e-4,.03,.25):
            lam=np.exp(rng.uniform(-9.,2.,n))
            C=1/(lam+k)
            S=np.sqrt(lam*C)
            A=np.sqrt(k*C)
            D=k*C*np.sqrt(lam)
            J=k*lam*C
            E=rng.normal(size=(n,n))
            E=.0001*(E+E.T)/np.sqrt(n)
            H=np.diag(J)+D[:,None]*E*D[None,:]
            R=np.sqrt(lam)[:,None]*(np.eye(n)-H/k)/np.sqrt(J)[None,:]-np.diag(A)
            assert np.max(abs(R+(S**2)[:,None]*E*A[None,:]))<1e-9
            assert np.linalg.norm(R,ord=2)<=np.linalg.norm(E,ord=2)+1e-9
            cnt["factored_response"]+=1
            P=np.linalg.qr(rng.normal(size=(n,4)))[0].T
            rows=np.c_[P*S,P*A]
            assert np.linalg.norm(rows@rows.T-np.eye(4))<1e-11
            cnt["joint_orthogonal_coordinates"]+=1
            # Generate exact Gaussian target and noisy/pinned covariances.
            K=rng.normal(size=(n,n))
            precision=np.sqrt(lam)[:,None]*(np.eye(n)+.001*K@K.T/n)*np.sqrt(lam)[None,:]
            post=np.linalg.inv(precision+k*np.eye(n))
            V=np.linalg.inv(precision)+np.eye(n)/k
            H2=np.linalg.inv(V)
            assert np.linalg.norm(H2-k*np.eye(n)+k*k*post)<1e-10
            Ctotal=post+k*k*post@V@post
            assert np.linalg.norm(Ctotal-np.linalg.inv(precision))<1e-7
            cnt["full_posterior_marginal_identity"]+=1


def quadratic(cnt):
    x,w=leggauss(128)
    X=9*np.stack(np.meshgrid(x,x),axis=2).reshape(-1,2)
    rng=np.random.default_rng(8347)
    w=np.outer(w,w).ravel()
    for rep in range(24):
        t=rng.uniform(.003,.07)
        v=rng.normal(size=2)
        v/=np.linalg.norm(v)
        b=rng.uniform(-1,1,2)
        p=w*np.exp(-.5*np.sum(X**2,axis=1)+X@b+t*np.sin(X@v))
        p/=p.sum()
        Y=X-p@X
        r=X-b-t*np.cos(X@v)[:,None]*v-Y
        D=rng.normal(size=(2,2))
        D=.5*(D+D.T)
        Z=Y@D
        Q=.5*np.sum(Y*Z,axis=1)
        Q-=p@Q
        left=2*(p@(Q**2))+p@(Q*np.sum(r*Z,axis=1))
        right=p@np.sum(Z**2,axis=1)
        assert abs(left-right)<1e-9
        assert np.linalg.norm((p*Q)@(Y+r))<1e-10
        cnt["reverse_quadratic_score"]+=1
        cnt["mixed_score"]+=1


def main():
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument("--write",action="store_true")
    args=p.parse_args()
    cnt=Counter()
    responses(cnt)
    quadratic(cnt)
    s=json.dumps({"counts":cnt, "scope":"finite diagnostics only"},sort_keys=True,indent=2)+"\n"
    if args.write:
        OUT.write_text(s)
    assert OUT.read_text()==s
    print(s)


if __name__=="__main__":
    main()

