"""Controls for WILSON_CURVATURE_AVERAGES.md and WILSON_LONG_WARD.md.

The cyclic comparisons, frame identities, and Ward exponent checks
use integers or fractions. Spectral tests are independent numerical checks.
No estimate for a physical Wilson purity is supplied by this program.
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


def mult(q, r):
    a, b, c, d = q
    x, y, z, w = r
    return (
        a * x - b * y - c * z - d * w,
        a * y + b * x + c * w - d * z,
        a * z - b * w + c * x + d * y,
        a * w + b * z - c * y + d * x,
    )


def star(q):
    a, b, c, d = q
    return (a, -b, -c, -d)


def rot(q, u):
    return mult(mult(q, u), star(q))


def frames():
    # The symmetrized velocity has two rotations of the same imaginary part.
    quats = [(1, 0, 0, 0), (0, 0, 1, 0), (Q(1, 2),) * 4, (Q(2, 5), Q(1, 5), Q(2, 5), Q(4, 5))]
    axes = [(0, 1, 0, 0), (0, 0, 1, 0), (0, 0, 0, 1)]

    def dot(x, y):
        return sum(a * b for a, b in zip(x, y))

    count = 0
    for x, y, p, q, u in it.product(quats, quats, quats, quats, axes):
        for z, w in ((x, p), (y, q)):
            v = mult(rot(star(w), u), z)
            assert dot(v, tuple(b - a for a, b in zip(x, y))) == dot(u, rot(w, mult(y, star(x))))
            count += 1
    return count


def cycles():
    # u u^t with positive entries, no square root or spectral rounding.
    count = 0
    for n in (2, 3, 4):
        T = np.array(
            [[1 + 3 * (i == j) + (i + 1) * (j + 1) for i in range(n)] for j in range(n)], dtype=object
        )
        for p in (4, 6, 8, 10, 12, 16):
            for l in (0, 1, 2):
                A = np.array(
                    [[abs(i - j) * (1 + (i + j) * l) for i in range(n)] for j in range(n)],
                    dtype=object,
                )
                high = T * A ** (6 * p)
                low = T * A ** (6 * (p - 1))
                trace = lambda x: sum(x.diagonal())
                power = np.linalg.matrix_power
                assert 0 < trace(power(low, p)) <= trace(power(high, p - 1) @ T)
                assert Q(4 * p, 6 * (p - 1)) + Q(6, 60) <= 1
                count += 1
    return count


def normal_product(a, b):
    c = collections.Counter()
    for (i, j), v in a.items():
        for (r, s), w in b.items():
            for k in range(min(j, r) + 1):
                c[i + r - k, j + s - k] += v * w * math.comb(j, k) * math.perm(r, k)
    return {p: x for p, x in c.items() if x}


def spectral():
    def kpoly(poly, x):
        return sum(a * x[:, None] ** i * x[None, :] ** j for (i, j), a in poly.items())

    # Skew polynomials involving both variables. The commutator is one.
    count = 0
    for sym in [
        {(1, 0): 1, (0, 1): -1},
        {(2, 1): 1, (1, 2): -1, (0, 1): 1, (1, 0): -1},
        {(3, 0): 1, (0, 3): -1, (1, 2): 2, (2, 1): -2},
    ]:
        P = {(0, 0): 1}
        for _ in range(6):
            P = normal_product(P, sym)
        for n, r in it.product([2, 3, 5, 11], [0.3, 0.9, 1.7]):
            x = r * np.linspace(-1, 1, n)
            A = np.exp(-((x[:, None] - x[None, :]) ** 2) / 2)
            F = kpoly(sym, x)
            C = A * F**6
            E = C - A * kpoly(P, x)
            assert np.linalg.norm(E - E.T) <= 1e-10 * max(1.0, np.linalg.norm(E))
            assert min(np.linalg.eigvalsh(E - C)) >= -1e-10 * max(1.0, np.linalg.norm(E))
            for p in (4, 6, 8, 14):
                W = np.linalg.norm(np.linalg.eigvalsh(A), ord=p)
                RHS = np.linalg.norm(np.linalg.eigvalsh(E), ord=p) / W
                # Homogeneous normalization avoids overflow.
                trace = np.trace(np.linalg.matrix_power(C / W, p - 1) @ (A / W))
                M = trace ** (1 / (6 * (p - 1)))
                assert M**6 <= RHS + 1e-10 * max(1, RHS)
                for j in (1, 2):
                    norm = np.linalg.norm(np.linalg.svd(A * F**j, compute_uv=False), ord=p) / W
                    assert norm <= M**j + 1e-10 * max(1, M**j)
                count += 1
    return count


def groups():
    # Signed paths with time last, on all coordinates in a transverse cube.
    count = 0
    maxratio = Q(0)
    for R in (1, 2, 4, 8, 16):
        tables = collections.defaultdict(set)
        for pt in it.product(range(-R, R + 1), repeat=3):
            for leg in range(3):
                t = abs(pt[leg])
                pos = 0
                for j in range(t.bit_length() - 1, -1, -1):
                    d = 1 << j
                    if t & d:
                        assert pos % d == 0
                        tables[leg, d].add((pt[:leg], pt[leg] < 0, pos))
                        pos += d
                assert pos == t
            count += 1
        for (leg, d), S in tables.items():
            ratio = Q(len(S) * d, R**3)
            assert ratio <= 18
            maxratio = max(maxratio, ratio)
    return count, str(maxratio)


def ward():
    # Linear exponents with scale R, B>=R^2, s=R^x.
    # Endpoint testing is exact for each affine exponent.
    costs = {
        "direct_high": lambda x: -4,
        "linear_link": lambda x: max(-4 - x, -4),
        "cross_remainder": lambda x: -4 - x / 2,
        "cross_derivative": lambda x: -4 - x / 2,
        "incidence": lambda x: max(-4 - x, -4),
        "direct_face": lambda x: -4 - x,
        "frame_V0": lambda x: -4 - x / 2,
        "direct_V1": lambda x: -4,
        "frame_V1": lambda x: 2 * x - 6,
    }
    for f in costs.values():
        for x in [Q(0), Q(1)]:
            assert f(x) <= -4
    for i in range(12):
        r = 4**i
        b = r * r
        assert Q(r**6, b**4) <= Q(1, r * r)
        assert Q(r**2, b * b) <= Q(1, r * r)
    # A single Laplace exponent for each monomial, using eta <= log(2R)/R^2.
    degrees = {}
    for n in range(4, 8):
        for i in range(2, n // 2 + 1):
            j = n - i
            power = max(0, 4 - i) + max(0, 4 - j)
            assert n + power >= 8
            degrees[f"{i},{j}"] = [n, power]
    return {"costs": sorted(costs), "exponents_B_eta": degrees}


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--check", action="store_true")
    args = ap.parse_args()
    result = {
        "frame_identities": frames(),
        "cyclic_products": cycles(),
        "spectral_controls_numerical": spectral(),
        "prefix_groups": groups(),
        "ward": ward(),
    }
    record = json.dumps(result, indent=2, sort_keys=True) + "\n"
    path = Path(__file__).resolve().parents[1] / "data" / "wilson_curvature_averages.json"
    if args.check:
        assert path.read_text() == record
        print("Verified", path.name)
    else:
        print(record, end="")


if __name__ == "__main__":
    main()
