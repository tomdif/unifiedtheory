"""Finite checks for WILSON_RAY_INFRARED.md, no continuum inference."""
from fractions import Fraction as F
from itertools import product
import json
import math
import numpy as np


def placements():
    cases = points = 0
    for cell_count, d, parity, orientation in product(
            [1024, 1028, 1536, 2052, 3072, 4096, 8280, 16448],
            [1, 3, 5, 13, 81], [0, 1], [-1, 1]):
        L = cell_count*d
        q = 2*(cell_count//512)
        a = d*(2+parity)
        width = d*(cell_count//8)
        assert L % 4 == (a-parity) % 2 == 0
        assert q*a <= F(3*L, 256) < width
        assert F(L, 2*q) >= 128*d
        start = (width//(3*d))*d
        assert start > 0 and start+(q-1)*a < width
        # For each diagonal reflection the next center moves by (a,+/-a).
        C = [(start+i*a, start+i*a if orientation == 1 else width-start-i*a)
             for i in range(q)]
        Ct = [(j*width+(t if j % 2 == 0 else width-t), x)
              for j in range(4) for t, x in C]
        Cx = [(t, j*width+(x if j % 2 == 0 else width-x))
              for j in range(2) for t, x in Ct]
        assert len(set(Cx)) == 8*q
        assert all(0 < t < L and 0 < x < L and t % d == x % d == 0
                   for t, x in Cx)
        points += len(Cx)
        # (L,-L) - 2 (L/2,L/2) = (0,-2L).
        assert (L-2*(L//2), -L-2*(L//2)) == (0, -2*L)
        assert F(1, 4)+F(3, 4) == 1 and F(3, 4)*F(L, 3) == F(L, 4)
        assert F(L, 2) + F(3*L, 2) == 2*L
        cases += 1
    return cases, points


def harmonic():
    count = 0
    for W in [0, 1, 3, 10, 100, 1e5, 1e25, 1e100]:
        J = 1 + math.log(2+W)
        K = 4
        y = math.pi*K*J/4
        # 1/cosh(y) <= 2 exp(-y) avoids overflow at huge W.
        for r in range(51):
            u = math.pi*r/400
            v = math.sqrt(max(0, (math.pi/8)**2-u*u))
            bound = 2*math.sqrt(2)*(1+W)*math.cos(u)*math.cosh(v)*math.exp(-y)
            assert 0 <= bound <= 1
            assert math.sqrt(2)*math.cos(math.pi*r/200) >= 1-1e-14
            count += 1
    return count


def finite_matrices():
    rng = np.random.default_rng(311219)
    count = 0
    for n, m, power in product(range(2, 12), (2, 7, 14), (2, 4, 8, 10)):
        W = rng.normal(size=(n, n))
        Q = np.eye(n) + W.T @ W / n
        Q /= np.linalg.norm(Q, 2)
        ev, V = np.linalg.eigh(Q)
        def op(s):
            return (V * ev**s) @ V.T
        B = rng.normal(size=(n, n)) + 1j*rng.normal(size=(n, n))
        B /= np.linalg.norm(B, 2)
        l = 2*power + 1
        left = np.sum(np.linalg.svd(B @ op(l/power), compute_uv=False)**power)
        right = np.trace(np.linalg.matrix_power(B.conj().T @ B, power//2)
                         @ op(l)).real
        assert left <= right + 1e-10
        A = rng.normal(size=(n, m)) + 1j*rng.normal(size=(n, m))
        C = A[::2]
        K = A.conj().T @ A
        Kr = C.conj().T @ C
        assert np.trace(Kr).real**2 <= np.linalg.matrix_rank(C)*np.sum(abs(K)**2)+1e-9
        assert np.sum(ev**(l/2)) <= (np.sum(ev**(l/3))**.75
                                       * np.sum(ev**l)**.25 + 1e-10)
        count += 1
    return count


if __name__ == '__main__':
    geometry, centers = placements()
    print(json.dumps(dict(
        scope="Finite geometry and scalar/matrix tests only",
        aligned_centers=centers, tilings=geometry,
        majorant_checks=harmonic(), matrix_checks=finite_matrices()),
        sort_keys=True, indent=2))
