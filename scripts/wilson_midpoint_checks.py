"""Local comparison, recovery and spectral checks on finite models."""
import argparse
from collections import Counter
import json
from pathlib import Path
import numpy as np
from itertools import product
from math import comb, exp, log, sqrt
from fractions import Fraction as F

if not __debug__:
    raise RuntimeError("Use assertions")

OUT=Path(__file__).resolve().parents[1]/"data/wilson_midpoint_checks.json"

def reflected(cnt, rng):
    for n,h in product((2,4,8),(4,8,12)):
        x = rng.random((n,n))
        T = x @ x.T + rng.uniform(.1,2)*np.eye(n)
        T /= np.linalg.eigvalsh(T)[-1]
        power = lambda k: np.linalg.matrix_power(T, k)
        # A mark need not be reflection symmetric.
        A = power(h//4) @ (power(h//2)*rng.random(T.shape)) @ power(h//4)
        for L in range(h,20*h,2):
            w = h
            M = A
            z = np.trace(power(L))
            expected = lambda B,k: np.trace(B @ power(L-k))/z
            p = expected(M,w)
            while 2*w <= L:
                before = expected(M,w)
                M = M @ M.T
                w *= 2
                after = expected(M,w)
                assert before**2 <= after+1e-11
                cnt["reflection_doublings"] += 1
            assert w <= L < 2*w
            assert p**(w//h) <= expected(M,w)+1e-10
            assert (L/w)**4 < 16
            # direct one-axis comparison
            short = np.trace(A)/np.trace(power(h))
            assert p <= np.trace(power(h))*sqrt(short)+1e-10
            cnt["irregular_periods"] += 1


def projection(cnt, rng):
    # Coordinates are X_0, X_1, X_2. The outside record in this
    # algebra test consists of the parity of X_0 and of X_1.
    for d in (3,4,6):
        for _ in range(15):
            B = rng.random((d,d))
            B = B @ B.T + np.eye(d)
            pi = B.sum(1)/B.sum()
            P = B/B.sum(1)[:,None]
            Q = np.diag(np.sqrt(pi)) @ P @ np.diag(1/np.sqrt(pi))
            eig,U = np.linalg.eigh(Q)
            atoms = list(product(range(d), repeat=3))
            p = np.array([pi[i]*P[i,j]*P[j,k] for i,j,k in atoms])
            I = np.eye(d)[[i for i,j,k in atoms]]
            J = np.eye(4)[[(i%2)*2+j%2 for i,j,k in atoms]]
            D = np.eye(len(p))-J @ ((J.T*p)/(J.T @ p)[:,None])
            np.testing.assert_allclose(D @ D,D,atol=1e-12)
            F0 = rng.uniform(-1,1,d)
            G = np.array([(P @ P @ F0)[k] for i,j,k in atoms])
            loss = (p @ (I @ F0-G)**2)
            np.testing.assert_allclose(loss, pi @ (F0*(F0-np.linalg.matrix_power(P,4) @ F0)))
            v = p @ (D @ (I @ F0))**2
            if loss < v/4:
                assert p @ (D @ G)**2 >= v/4-1e-12
            z = rng.uniform(-1,1,len(p))
            g = (I.T @ (p*(D @ z)))/pi
            assert abs(pi @ g)<1e-12
            for T in (1,2,4,16,48):
                f = np.linalg.matrix_power(P,T) @ g/2
                res = D @ (I @ f)
                corr = 2*(pi @ (g*f))
                np.testing.assert_allclose(corr,2*p @ (z*res),atol=1e-12)
                assert corr <= 2*sqrt(p @ res**2)+1e-12
                energy = -np.log(np.minimum(eig,1))
                mass = (U.T @ (np.sqrt(pi)*g))**2
                assert mass[energy<=1/T].sum() <= exp(1)*corr+1e-11
                assert pi @ (f*(f-np.linalg.matrix_power(P,4) @ f)) <= 1/(2*exp(1)*T)+1e-12
                cnt["transfer_projections"] += 1
            cnt["conditional_paths"] += 1


def slow(cnt):
    def moment(n):
        # Two possible signals with unbiased prior and conditional error 1/5.
        v = F(0)
        for k in range(n+1):
            plus,minus = 4**k,4**(n-k)
            v += F(comb(n,k)*(plus-minus)**2,2*5**n*(plus+minus))
        return v
    m = F(3,5)
    for n in (2,3,4,6,8,12,16,24,32,48,64,96):
        s,so = moment(n),moment(n-1)
        rho = F(n-1,n)
        q = rho*s
        weight = m*m/s
        assert 0 < q < 1 and 0 < so <= s < 1
        assert 1-weight*q**4 >= 1-m*m
        residual_overlap = m*(1-so)
        assert residual_overlap**2/s <= 1-m*m*so
        assert 1-s <= F(4,5)**n
        if n == 96:
            assert q > F(989,1000)
            assert weight >= F(9,25)
            assert residual_overlap**2/s < F(1,10**16)
        cnt["slow_sign_models"] += 1

    # Every nonempty support set for seven factors. Conditional images
    # for distinct support sets are orthogonal.
    for k in (1,2,3,4):
        for mask in range(1,128):
            sizes = [2**j for j in range(1,8) if mask & (1<<(j-1))]
            if min(sizes) <= k:
                continue
            q,retained,loss = F(1),F(1),F(0)
            for n in sizes:
                s = moment(n)
                q *= (1-F(1,n))*s
                retained *= moment(n-k)/s
                loss += F(4,5)**(n-k)/s
            assert 0 < q < 1
            assert 1-retained <= loss
            assert 1-q >= F(1,min(sizes))
            cnt["product_signal_subspaces"] += 1


def main():
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument("--write",action="store_true")
    args=p.parse_args()
    cnt=Counter()
    rng=np.random.default_rng(261228)
    reflected(cnt,rng)
    projection(cnt,rng)
    slow(cnt)
    s=json.dumps({"counts":cnt, "scope":"small positive transfer matrices and an exact hidden-sign example, not Yang-Mills"},sort_keys=True,indent=2)+"\n"
    if args.write:
        OUT.write_text(s)
    assert OUT.read_text()==s
    print(s)


if __name__=="__main__":
    main()

