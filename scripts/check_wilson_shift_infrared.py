"""Deterministic finite tests of estimates in WILSON_SHIFT_INFRARED.md."""
from fractions import Fraction as F
from itertools import product
import json
import numpy as np

rng = np.random.default_rng(31122026)
results = {}


def tr_norm(x):
    return np.linalg.svd(x, compute_uv=False).sum()


def power(x, t):
    ev, u = np.linalg.eigh(x)
    return (u * np.maximum(ev, 0)**t) @ u.conj().T


def check_padding():
    n = 0
    for size in range(2, 10):
        for q in [2, 4, 6, 10, 16]:
            for r in range(7):
                m = rng.normal(size=(size, size)) + 1j*rng.normal(size=(size, size))
                b = m / np.linalg.norm(m, 2)
                f = rng.random((size, size))
                Q = np.eye(size) + f @ f.T / size
                Q /= np.linalg.norm(Q, 2)
                a = 2 + r
                L = (a+1)*q + (r+1)
                e = L/q - a
                left = sum(np.linalg.svd(b @ power(Q, e), compute_uv=False)**q)
                right = np.trace(np.linalg.matrix_power(b.conj().T @ b, q//2)
                                 @ np.linalg.matrix_power(Q, L-q*a)).real
                assert left <= right + 1e-10
                assert F(q, 2)*(1-F(1, q)) > 0
                pdual = F(q, q-1)
                assert pdual*(1-F(1, q)) == 1
                n += 1
    return n


def check_geometry():
    count = 0
    for h in range(1, 9):
        k = 2**h
        for a in range(10, 50):
            P = 8*k*a+4*(a % (2*k))
            H = P//(8*k)
            intervals = [(H, 2*H)]
            R = 2*H
            for _ in range(h):
                assert R < P//2
                intervals = [(R+H+lo, R+H+hi) for lo, hi in intervals] + [
                    (R+H-hi, R+H-lo) for lo, hi in intervals]
                R = 2*R+H
            intervals.sort()
            assert intervals[0][0] == H and intervals[-1][1] == R < P//2
            assert len(intervals) == k and R == (3*k-1)*H
            assert all(b[0]-a[1] >= 2*H for a, b in zip(intervals, intervals[1:]))
            assert 4*k > 3*k
            for D in [1, 3, P+1]:
                L = P*D
                q = 2*k+2
                u = L//(2*q)
                assert q*u < L and F(u, 2) >= F(L, 5*q)
                assert L-q*u >= u
                assert F(L, q)-u > 0
                count += 1
    return count


def check_variation_and_projection():
    count = 0
    for n, L, d in product(range(2, 8), [20, 36, 64], [1, 3, 8]):
        H = rng.random((n, n))
        Q = H @ H.T
        Q = np.eye(n) + Q / np.linalg.norm(Q, 2) / L
        Q /= np.linalg.norm(Q, 2)
        qd = np.linalg.matrix_power(Q, d)
        ql = np.linalg.matrix_power(Q, L)
        q0 = np.linalg.matrix_power(Q, L-d)
        z = np.trace(ql)
        a = np.sqrt(np.diag(ql)/z)
        thermal = qd*q0/z
        signed_error = thermal - qd*np.outer(a, a)
        bound = np.trace(q0)/z - np.trace(ql @ qd)/z
        assert np.abs(signed_error).sum() <= bound + 1e-10
        for m in [4, 13, 29]:
            X = rng.uniform(-1, 1, (n, m))
            Y = rng.uniform(-1, 1, (n, m))
            assert tr_norm(X.T @ signed_error @ Y) <= m*bound + 1e-9
            U = power(qd, 0.5) @ (a[:, None] * X)
            K = X.T @ thermal @ X
            proj = np.diag(np.arange(n) < n//2)
            r = np.linalg.matrix_rank(proj @ U)
            assert np.linalg.norm(proj @ U)**2 <= (
                r*np.linalg.norm(K, 2)+tr_norm(K-U.T @ U)+1e-9)
            count += 1
    return count


def check_thermal():
    count = 0
    for n, eta, t in product(range(2, 30), [.02, .25, .49], [.25, .5, .9]):
        seq = rng.random(n)**6
        p = np.sort(seq/seq.sum())[::-1]
        r = np.searchsorted(np.cumsum(p), 1-eta) + 1
        re = sum(p**t)**(1/(1-t))
        assert r <= eta**(-1/(1-t))*re
        keep = p[:r][p[:r] >= eta/r]
        assert keep.sum() >= 1-2*eta-1e-10
        count += 1
    return count


if __name__ == "__main__":
    results["one_sided_schatten_tests"] = check_padding()
    results["reflection_and_slab_placements"] = check_geometry()
    results["thermal_truncations"] = check_thermal()
    results["trace_norm_and_projection_tests"] = check_variation_and_projection()
    results["scope"] = "Finite examples only. No spectral or pressure input for Wilson."
    print(json.dumps(results, indent=2, sort_keys=True))
