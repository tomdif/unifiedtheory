"""Finite checks for WILSON_LONG_STRIPS.md.  No continuum or Wilson gap input.

The integer computations check path loads, high commutator coefficients,
and normal ordering. Matrix tests are numerical stress controls, with
only counts retained so the record is independent of BLAS rounding.
"""

import argparse
import collections
import itertools as it
import json
import math
from fractions import Fraction as Q
from pathlib import Path

import numpy as np

if not __debug__:
    raise RuntimeError("Assertions required")


def skew_controls():
    rng = np.random.default_rng(1580971)
    count = 0

    def norm(M, p):
        return np.linalg.norm(np.linalg.svd(M, compute_uv=False), ord=p)

    for n, rank in [(2, 1), (2, 2), (5, 1), (5, 4), (5, 5), (17, 12), (17, 17)]:
        for k in range(8):

            def array(cols):
                return rng.normal(size=(n, cols)) + 1j * rng.normal(size=(n, cols))

            x = array(rank)
            mat = x @ x.conj().T
            y = array(n)
            skew = y - y.conj().T
            for p in (2, 2.25, 3, 4, 8, 17, 56):
                T = mat / norm(mat, p)
                for b in (0.0, 0.0001, 0.01, 0.2, 0.7, 1.0, 3.0):
                    D = (b / norm(skew, p)) * skew
                    u, a, vh = np.linalg.svd(T + D)
                    v = vh.conj().T
                    h, g = (u + v) / 2, (u - v) / 2
                    S = norm(T + D, p)
                    assert np.linalg.norm(h, ord=2) <= 1 + 1e-12
                    omega = np.dot((a / S) ** p, np.sum(abs(g) ** 2, axis=0))
                    assert -1e-12 <= omega <= 1 + 1e-12
                    assert S <= 1 - omega / 2 + 2 * b * math.sqrt(omega) + 1e-11
                    assert S <= 1 + 2 * b * b + 1e-11
                    count += 1
    return count


def fock():
    # One-variable example [A,A*]=1. Compare the normal symbol of
    # (F(A*)-F(A))^n with a direct number-basis multiplication.
    F = {1: -2, 2: 1, 3: 3}
    base = {(j, 0): c for j, c in F.items()}
    base.update({(0, j): -c for j, c in F.items()})

    def normal_product(a, b):
        c = collections.Counter()
        for (r, s), v in a.items():
            for (i, j), w in b.items():
                for l in range(min(s, i) + 1):
                    c[r + i - l, s + j - l] += (
                        v * w * math.comb(s, l) * math.comb(i, l) * math.factorial(l)
                    )
        return {ij: x for ij, x in c.items() if x}

    def evaluate(d, k):
        out = collections.Counter()
        for (r, s), v in d.items():
            if k >= s:
                out[k - s + r] += v * math.perm(k, s)
        return {i: j for i, j in out.items() if j}

    def raw(coeff):
        out = collections.Counter()
        for k, d in coeff.items():
            for r, a in F.items():
                out[k + r] += a * d
                if k >= r:
                    out[k - r] -= a * d * math.perm(k, r)
        return {i: j for i, j in out.items() if j}

    state = [{k: 1} for k in range(32)]
    poly = {(0, 0): 1}
    count = 0
    for n in range(1, 11):
        poly = normal_product(poly, base)
        state = [raw(x) for x in state]
        for k, x in enumerate(state):
            assert evaluate(poly, k) == x
            if n % 2 == 0:
                assert ((-1) ** (n // 2)) * x.get(k, 0) >= 0
            count += 1
        assert all(poly.get((s, r), 0) == (-1) ** n * c for (r, s), c in poly.items())
    return count


def matmul(a, b):
    return [[sum(x * y for x, y in zip(row, col)) for col in zip(*b)] for row in a]


def taylor():
    # Exact unnormalized Taylor coefficients multiplied by j!
    F = [-3, 0, 1, 4, 9]
    T = [[1 + (i - 2) * (j - 2) + (i == j) for i in range(5)] for j in range(5)]

    def comm(mat, j):
        return [[(F[a] - F[b]) ** j * mat[a][b] for b in range(5)] for a in range(5)]

    def add(mats):
        return [[sum(c * mat[i][j] for c, mat in mats) for j in range(5)] for i in range(5)]

    derivatives = [comm(T, j) for j in range(9)]
    out = derivatives
    ref = T
    count = 0
    for k in range(2, 16):
        out = [
            add([(math.comb(j, l), matmul(out[l], derivatives[j - l])) for l in range(j + 1)])
            for j in range(9)
        ]
        ref = matmul(ref, T)
        for j in range(9):
            assert out[j] == comm(ref, j)
            count += 1
    return count


def loads(h, l):
    w = 2**h

    # Probability a random pivot x_i is at most x
    def prob(i, x):
        if i == 0:
            return Q(int(x >= 0))
        r = 2 ** (i - 1)
        return Q(min(r, max(0, x + 1 - r)), r)

    # Each run is a uniform height below its dyadic scale. The inner
    # product of two such height distributions is 1/max(scale_i,scale_j).
    horizontal = Q(0)
    for x in range(l):
        a = collections.Counter()
        a[h] += prob(h, x) * prob(h, l - x - 1)
        for t in [x, l - x - 1]:
            if 0 <= t < w:
                for i in range(h):
                    a[i] += prob(i, t) * (1 - prob(i + 1, t))
        assert sum(a.values()) == 1
        horizontal += sum(pi * pj / (2 ** max(i, j)) for i, pi in a.items() for j, pj in a.items())
    vertical = Q(0)
    for i in range(1, h + 1):
        r = 2 ** (i - 1)
        for y in range(2 * r):
            count = min(2 * r, 2 * y + 2) - y - 1
            vertical += 2 * r * Q(count, 2 * r * r) ** 2
    assert horizontal <= 3 * (Q(l, w) + 4 * h)
    assert vertical <= 4 * h
    return horizontal + vertical


def brute(h, l):
    w = 2**h
    # All heights and independent left and right pivots.
    sets = [range(2**i, 2 ** (i + 1)) for i in range(h)]
    counter = collections.Counter()
    num = 0
    for args in it.product(range(w), *sets, *sets):
        y = [args[0] // (2 ** (h - i)) for i in range(h + 1)]
        a = [0] + list(args[1 : h + 1])
        b = [0] + list(args[1 + h :])
        path = []
        for xx, k in [(a, 0), (b, 1)]:
            for i in range(h):
                for z in range(xx[i], xx[i + 1]):
                    path.append(("x", l - 1 - z if k else z, y[i]))
                for z in range(y[i], y[i + 1]):
                    path.append(("y", l - xx[i + 1] if k else xx[i + 1], z))
        for z in range(a[-1], l - b[-1]):
            path.append(("x", z, y[h]))
        assert len(set(path)) == len(path) == l + 2 * y[h]
        counter.update(path)
        num += 1
    return sum(Q(n, num) ** 2 for n in counter.values())


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--check", action="store_true")
    args = ap.parse_args()
    values = []
    for h in range(10):
        l = 8 * (2**h) + 3
        x = loads(h, l)
        if h <= 3:
            assert brute(h, l) == x
        values.append({"w": 2**h, "l": l, "squared_load": str(x)})
    result = {
        "matrix_stress_numerical": skew_controls(),
        "number_basis_states": fock(),
        "power_coefficients": taylor(),
        "exact_path_loads": values,
    }
    record = json.dumps(result, indent=2, sort_keys=True) + "\n"
    path = Path(__file__).resolve().parents[1] / "data" / "wilson_long_strips.json"
    if args.check:
        assert path.read_text() == record
        print("Verified", path.name)
    else:
        print(record, end="")


if __name__ == "__main__":
    main()
