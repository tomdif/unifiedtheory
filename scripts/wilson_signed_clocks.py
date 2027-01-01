"""Finite checks for WILSON_SIGNED_CLOCKS.md using exact rational arithmetic.

Run python3 -B scripts/wilson_signed_clocks.py --write to store the results.
"""

from argparse import ArgumentParser
from fractions import Fraction as F
from itertools import product
from math import prod, factorial
from pathlib import Path
import json

if not __debug__:
    raise RuntimeError("Assertions required")


def determinant(matrix):
    a = [[F(x) for x in row] for row in matrix]
    n = len(a)
    assert all(len(row) == n for row in a)
    out = F(1)
    for j in range(n):
        i = next((i for i in range(j, n) if a[i][j]), n)
        if i == n:
            return F(0)
        if i != j:
            a[j], a[i] = a[i], a[j]
            out *= -1
        out *= a[j][j]
        for i in range(j + 1, n):
            t = a[i][j] / a[j][j]
            for k in range(j + 1, n):
                a[i][k] -= t * a[j][k]
    return out


def elementary(p):
    e = [F(1)]
    for n in range(1, len(p)):
        e.append(sum((-1) ** (k - 1) * e[n - k] * p[k] for k in range(1, n + 1)) / n)
    return e


def toeplitz(m, e):
    return [[e[m + 1 + i - j] for j in range(m + 1)] for i in range(m + 1)]


def count(N, d):
    a = [1] + [0] * N
    for k in range(1, d + 1):
        for j in range(k, N + 1):
            a[j] += a[j - k]
    return a[N] - 1


def row(m):
    d, N = 2 * m + 1, (m + 1) ** 2
    e = elementary([0, 1] + [0] * (d - 1))
    assert e == [F(1, factorial(k)) for k in range(1 + d)]
    c = determinant(toeplitz(m, e))
    assert c == prod(F(factorial(i), factorial(m + 1 + i)) for i in range(m + 1)) > 0
    cases = anchors = 0
    for sign in product([-1, 1], repeat=m):
        for x in [list(range(1, m + 1)), [i % 3 for i in range(m)]]:
            e = elementary([sum(s * b**k for s, b in zip(sign, x)) for k in range(1 + d)])
            a = toeplitz(m, e)
            # Construct the denominator independently, check both it and the determinant.
            den = [1] + [0] * m
            for s, b in zip(sign, x):
                if s < 0:
                    for j in range(m, 0, -1):
                        den[j] += b * den[j - 1]
            for r in a:
                assert sum(xi * yi for xi, yi in zip(r, den)) == 0
            assert determinant(a) == 0
            cases += 1
            if sign[-1] == 1:
                roots = [F(b, m + 2) for b in x[:-1]]
                theta = F(1, m + 2)
                assert all(0 <= r <= 1 - theta for r in roots)
                values = [1 + sum(s * r**k for s, r in zip(sign, roots)) for k in range(1, m + 1)]
                assert max(map(abs, values)) >= (theta / 2) ** (m - 1)
                for r in roots:
                    values = [b - r * a for a, b in zip(values, values[1:])]
                assert values == [prod(1 - r for r in roots)]
                anchors += 1
    return dict(
        m=m, d=d, N=N, L=count(N, d), leading=str(c), signed_cases=cases, vacuum_cases=anchors
    )


def two_signs(m):
    d = 2 * m + 1
    cases = anchors = 0
    for sign in product([-1, 1], repeat=2 * m):
        if sum(sign) != 0:
            continue
        for x in [list(range(1, 2 * m + 1)), [i % 3 for i in range(2 * m)]]:
            e = elementary([sum(s * b**k for s, b in zip(sign, x)) for k in range(1 + d)])
            assert determinant(toeplitz(m, e)) == 0
            cases += 1
            theta = F(1, 2 * m + 1)
            roots = [F(b, 2 * m + 1) for s, b in zip(sign, x) if s < 0]
            assert all(0 <= r <= 1 - theta for r in roots)
            positive = [F(b, 2 * m + 1) for s, b in zip(sign, x) if s > 0]
            # Include a second term identical to the vacuum in the positive list.
            positive[0] = F(1)
            vals = [
                sum(r**k for r in positive + [1]) - sum(r**k for r in roots) for k in range(1, 1 + d)
            ]
            assert max(map(abs, vals)) >= (theta / 2) ** (2 * m)
            for r in roots + roots:
                vals = [b - r * a for a, b in zip(vals, vals[1:])]
            assert vals[0] == sum(t * prod((t - r) ** 2 for r in roots) for t in positive + [1])
            assert vals[0] >= theta ** (2 * m)
            anchors += 1
    return dict(m=m, signed_cases=cases, double_filter_cases=anchors)


def main():
    rows = [row(m) for m in range(1, 9)]
    m, d = 4, 9
    xi, kappa = F(1, 10**14), F(1, 10**10)
    q, N = F(1, 10**6), 25
    assert F(7, 8 * d * d - 1) / 200 - xi > q
    assert (q - xi) / (4 * d * d) - xi > 2 * kappa
    assert (q - xi) / 8 - xi > 2 * kappa
    assert (2 * N - 1) * xi < kappa / 4
    assert rows[3]["L"] == 1290
    return dict(
        per_sign=two_signs(m), rows=rows, xi=str(xi), kappa=str(kappa), lower_gap_fraction=str(q)
    )


if __name__ == "__main__":
    p = ArgumentParser()
    p.add_argument("--write", action="store_true")
    text = json.dumps(main(), sort_keys=True, indent=2) + "\n"
    if p.parse_args().write:
        (Path(__file__).resolve().parents[1] / "data" / "wilson_signed_clocks.json").write_text(text)
    print(text, end="")
