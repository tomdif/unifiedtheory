"""Exact pointwise Gaussian certificate for WILSON_SYM19_ZONE.

Needs python-flint 0.6 and NumPy. All signs use integer operations.
The optional --write flag updates the counts. Run without -O.
"""

import os

for k in ("VECLIB_MAXIMUM_THREADS", "OPENBLAS_NUM_THREADS", "OMP_NUM_THREADS", "MKL_NUM_THREADS"):
    os.environ[k] = "1"
import argparse
from fractions import Fraction
from itertools import product
import json
from math import comb
from pathlib import Path
import numpy as np
from flint import fmpz_mpoly as Z

OUT = Path(__file__).resolve().parents[1] / "data" / "wilson_sym19_zone.json"
t = Z.gens(4)
one = t[0] ** 0
zero = one - one
I = range(4)


def sm(terms):
    return sum(terms, zero)


T = sm(t)
u = [x * (one - x) for x in t]
U = sm(u)


def branch(mask):
    # P and its square are scaled by 17 and 289, respectively.
    y = [(one - x if bit else x) for x, bit in zip(t, mask)]
    z = sm(y)
    P = []
    for i in I:
        v = [y[j] * ((z - y[i] - y[j]) * (-6) + 14) if i != j else zero for j in I]
        v[i] = -sm(v) + 17
        P.append(v)
    M = [[sm(P[i][k] * P[k][j] for k in I) for j in I] for i in (0, 1)]
    F = [sm(row[j] * (one - y[j]) for j in I) for row in M]
    N = [M[i][j] // y[j] for i, j in ((0, 1), (1, 2))]
    for idx, (i, j) in enumerate(((0, 1), (1, 2))):
        assert not (N[idx] * y[j] - M[i][j])
    return z, F, N


def cheb(m):
    # D(z) = 7^m T_m((9-4z)/7), |D|<=7^m on [1/2,4].
    def polynomial(z):
        a, b = one, z * (-4) + 9
        for _ in range(1, m):
            a, b = b, b * (z * (-8) + 18) - a * 49
        return b

    b = polynomial(t[0])
    c = int(b(0, 0, 0, 0))
    d = -next(int(b.coefficient(i)) for i in range(len(b)) if b.exponent_tuple(i)[0] == 1)
    h = 7**m
    assert d > 0 and c > h and c * c > h * (c + 4 * d)

    def eval_at(z):
        b = polynomial(z)
        v = -b + c
        p = v // z
        r = -b * (z * d + c) + c * c
        q = r // (z * z)
        assert not (p * z - v) and not (q * z * z - r)
        return p, q

    return eval_at, c - h, c + h, c * c - h * (c + 4 * d), c * c + h * (c + 4 * d)


def box(F):
    # Substitute t_i=x_i/(2+2 x_i) and clear the exact coordinate degrees.
    terms = [(tuple(map(int, F.exponent_tuple(i))), int(F.coefficient(i))) for i in range(len(F))]
    assert len(set(k for k, v in terms)) == len(terms)
    dims = tuple(max(k[i] for k, v in terms) + 1 for i in I)
    a = np.zeros(dims, dtype=object)
    for k, v in terms:
        a[k] = v
    # NumPy object arrays hold Python integers throughout.
    for i, d in enumerate(dims):
        H = np.array(
            [
                [comb(d - 1 - j, l - j) * 2 ** (d - 1 - j) if j <= l else 0 for l in range(d)]
                for j in range(d)
            ],
            dtype=object,
        )
        a = np.moveaxis(np.moveaxis(a, i, -1) @ H, -1, i)
    assert all(type(v) is int for v in a.flat)
    assert min(a.flat) >= 0
    # Independent direct evaluation after clearing at (1,1,1,1).
    expected = sum(v * 4 ** (sum(dims) - 4 - sum(k)) for k, v in terms)
    assert sum(a.flat) == expected
    return dict(
        shape=list(dims),
        terms=len(terms),
        coefficients=int(a.size),
        zeros=int(np.count_nonzero(a == 0)),
        negative=0,
    )


def replay():
    assert __debug__
    # gn/gd controls the range of R. eps = 1/err.
    m, gn, gd, err = 14, 11, 10, 10000
    inv, lo, hi, lo2, hi2 = cheb(m)
    rows = [branch(x) for x in product((0, 1), repeat=4)]
    _, f, n = rows[0]
    A = zero
    B = zero
    L = zero
    M = [zero, zero]
    for z, F, N in rows[1:]:
        p, q = inv(z)
        q = q * (z * 2 - T)
        A += p * F[0]
        B += p * F[1]
        L += q * F[0]
        for i in (0, 1):
            M[i] += q * N[i]
    # Upper bound F_0-F_1 using nonnegative F on all branches.
    G = (T * (289 * gn) - (f[0] - f[1]) * gd) * (lo * hi) - T * (A * hi - B * lo) * gd
    result = {"range": box(G)}
    # Multiply the desired lower bound by 16*T*U*289*(32+224*T).
    # Also clear gn/gd, 1/err, 2/19 and the two polynomial denominators.
    fixed = 19 * 2 * err
    const = (
        T * U * (289 * (64 * err - 19 * err - 16 * 19 * 2))
        + (T * u[0] * 289 - U * (one * 289 - f[0])) * fixed
    )
    for i in (0, 1):
        term = (const - U * U * n[i] * fixed) * (lo2 * hi2) + T * U * (
            L * lo2 - U * M[i] * hi2
        ) * fixed
        val = term * (T * 224 + 32) * (4 * gd * gd) - (T**3) * (-T + 32) * (
            289 * gn * gn * fixed * lo2 * hi2
        )
        result["incident" if i == 0 else "disjoint"] = box(val)
    a = (
        Fraction(2, 19)
        - Fraction(7, 68)
        + sum(Fraction(comb(3, k) * (17 - k * (20 - 6 * k)) ** 2, 8 * k * 289) for k in (1, 2, 3))
    )
    assert a - Fraction(1, 32) == Fraction(445, 527136)
    return dict(
        scope="Wave 28 sym19 Gaussian symbol only",
        polynomials=result,
        denominators=[str(x) for x in (lo, hi, lo2, hi2)],
        total=sum(v["coefficients"] for v in result.values()),
        gamma_1000=str(-4 * a),
        gamma_1100=str(-4 * a + Fraction(1, 8)),
    )


if __name__ == "__main__":
    parser = argparse.ArgumentParser()
    parser.add_argument("--write", action="store_true")
    args = parser.parse_args()
    record = replay()
    if args.write:
        OUT.write_text(json.dumps(record, sort_keys=True, indent=2) + "\n")
    else:
        assert record == json.loads(OUT.read_text())
    print(record)
