#!/usr/bin/env python3
"""Rational witness against a uniform four-link gap of 5/6 at every b >= .737.

See WILSON_FOUR_LINKS.md. All matrices have rational entries. Uses python-flint.
"""
import argparse
from collections import defaultdict
from functools import lru_cache
from itertools import product
import json
from math import comb, factorial
from pathlib import Path

from flint import fmpq as Q, fmpq_mat as Mat

RECORD = Path(__file__).resolve().parents[1] / "data" / "wilson_face_obstruction.json"
B0 = Q(737, 1000)
H = 5 * B0
DEG = 28
# 4 - 7917/2500 = 2083/2500
TARGET = Q(7917, 2500)
WORDS = [
    (1,),
    (2,),
    (3,),
    (1, 2),
    (2, 1),
    (2, 3),
    (3, 2),
    (1, 3),
    (3, 1),
    (1, 2, 3),
    (2, 3, 1),
    (3, 1, 2),
]
COEFF = [1000, 994, 1000, 119, 3, 119, 3, 36, 71, 192, 6, 6]


def eigenvalue(n):
    return n * (n + 2)


def eye(size):
    return Mat([[int(i == j) for i in range(size)] for j in range(size)])


def states(n, t):
    # polynomial basis in V_n tensor C^2 tensor C^2, total index t
    return [(t - p - q, p, q) for p, q in product([0, 1], repeat=2) if 0 <= t - p - q <= n]


def projectors(n, t, r, s):
    v = states(n, t)
    dim = len(v)
    I = eye(dim)
    active = [0] + ([1] if r else []) + ([2] if s else [])
    degrees = [n, 1, 1]
    cas = Mat(dim, dim)
    for j, x in enumerate(v):
        w = sum(degrees[a] - 2 * x[a] for a in active)
        cas[j, j] += w * (w + 2)
        # 4 F E in the monomial basis, with E lowering the index
        for a in active:
            if x[a] == 0:
                continue
            y = list(x)
            y[a] -= 1
            for b in active:
                if y[b] >= degrees[b]:
                    continue
                z = y.copy()
                z[b] += 1
                cas[v.index(tuple(z)), j] += 4 * x[a] * (degrees[b] - y[b])
    possible = [n]
    for _ in range(r + s):
        possible = sorted({j for l in possible for j in (l + 1, l - 1) if j >= 0})
    out = {}
    for l in possible:
        z = I
        for k in possible:
            if k != l:
                z = z * (cas - I * eigenvalue(k)) / (eigenvalue(l) - eigenvalue(k))
        assert cas * z == z * eigenvalue(l)
        out[l] = z
    assert sum(out.values(), Mat(dim, dim)) == I
    return out


def factors(m, n, t):
    dim = len(states(n, t))
    fs = {}
    for a, b in product([0, 1], repeat=2):
        V = sum((p * m[l] for l, p in projectors(n, t, a, b).items()), Mat(dim, dim))
        for i, j in product(range(a + 1), range(b + 1)):
            W = Mat(V)
            for k, (_, x, y) in enumerate(states(n, t)):
                if (x * i + y * j) % 2:
                    for l in range(dim):
                        W[k, l] = -W[k, l]
            fs[a, i, b, j] = W
    return fs


def key(w, u, j):
    # Both words follow the cyclic order from their marked initial letters.
    v = tuple((a + j) % 4 for a in u)
    z = tuple((int(i in w), int(i == w[0]), int(i in v), int(i == v[0])) for i in range(4))
    swapped = tuple(x[2:] + x[:2] for x in z)
    return min(x[i:] + x[:i] for i in range(4) for x in (z, swapped))


def traces(m):
    # Fourier data for 2500 sum G_0 G_j - 7917 G_0^2. Combine cyclically
    # identical traces and exchange the two defining representations.
    weights = defaultdict(int)
    for a, w in zip(COEFF, WORDS):
        assert tuple(sorted(w, key=lambda j: (j - w[0]) % 4)) == w
        for b, u in zip(COEFF, WORDS):
            for j in range(4):
                weights[key(w, u, j)] += a * b * (2500 - 7917 * int(j == 0))
    data = []
    for n in range(DEG + 3):
        val = Q(0)
        for t in range(n + 3):
            f = factors(m, n, t)
            for k, coeff in weights.items():
                mat = f[k[0]] * f[k[1]] * f[k[2]] * f[k[3]]
                val -= coeff * sum(mat[i, i] for i in range(mat.nrows())) / 4
        data.append(val * (n + 1) * (-1) ** n)
    return data


def moment(n, k):
    if k < n:
        return Q(0)
    return Q(factorial(k) * factorial(k + 2), factorial(k - n) * factorial(k + n + 2))


def run():
    # Taylor polynomial for the field, expanded in SU(2) characters.
    trunc = [H**j / factorial(j) for j in range(DEG + 1)]
    eps = H ** (DEG + 1) / factorial(DEG + 1) / (1 - H / (DEG + 2))
    assert H < DEG + 2 and sum(trunc) + eps < 40
    m = []
    for n in range(DEG + 5):
        val = Q(0)
        for j in range(n, DEG + 1, 2):
            a = (j - n) // 2
            mult = comb(j, a) - (comb(j, a - 1) if a else 0)
            val += trunc[j] * mult / (2**j * (n + 1))
        m.append(val)
    assert len(COEFF) == len(WORDS) and TARGET == Q(7917, 2500)
    err = 4 * 40**3 * eps * sum(map(abs, COEFF)) ** 2 * (7917 - 2500 + 3 * 2500)
    data = traces(m)
    low = lambda k: sum(v * moment(n, k) for n, v in enumerate(data)) - err
    # All n>DEG+2 vanish identically for the polynomial. The same field
    # remainder works for every normalized tilted Haar probability.
    K = 4
    tail = sum(min(v, v * moment(n, K)) for n, v in enumerate(data)) - err
    assert tail > 0
    assert all(low(k) > 0 for k in range(1, K))
    # Integrate the positive-exponent expansion through order 12 at B0.
    partial = Q(0)
    power = Q(1)
    for k in range(13):
        partial += power * low(k)
        power = power * B0 * (2 * k + 3) / ((k + 1) * (k + 3))
    assert partial > 0 and 4 - TARGET < Q(5, 6)
    return dict(
        b_min=str(B0),
        field=str(H),
        gap_strict_upper=str(4 - TARGET),
        words=WORDS,
        coefficients=COEFF,
        taylor_degree=DEG,
        largest_spin_label=len(data) - 1,
        four_field_error_ceil=int(err.ceil()),
        lower_moment_floors=[int(low(k).floor()) for k in range(K)],
        uniform_k_ge_4_floor=int(tail.floor()),
        exponential_order12_floor=int(partial.floor()),
        max_denominator_bits=max(int(v.q).bit_length() for v in data),
    )


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run without -O")
    p = argparse.ArgumentParser()
    p.add_argument("--write", action="store_true")
    args = p.parse_args()
    out = json.dumps(run(), indent=2) + "\n"
    if args.write:
        RECORD.write_text(out)
    else:
        assert out == RECORD.read_text()
    print(out, end="")
