"""Exact finite-transfer tests for WILSON_THERMAL_COLUMNS. No float operations."""

import argparse
from fractions import Fraction as Q
import json
from pathlib import Path
from random import Random

if not __debug__:
    raise RuntimeError("Run without -O")
OUT = Path(__file__).resolve().parents[1] / "data/wilson_thermal_columns.json"


def check(diag, A, L, width, t):
    """A may be non-Hermitian. Zero-gap marks are padded on both sides."""
    size = len(diag)
    idx = range(size)
    assert diag[0] == 1 and max(diag[1:]) < 1 and min(diag) > 0
    assert L % 2 == 0 and L > 2 * (2 * width + t)
    Z = sum(x**L for x in diag)
    p = [x**L / Z for x in diag]
    mu = sum(A[i][i] * diag[i] ** (L - width) for i in idx) / Z
    A = [[A[i][j] - (mu * diag[i] ** width if i == j else 0) for j in idx] for i in idx]
    m = [
        [A[i][j] ** 2 * diag[j] ** (-2 * width) * (diag[i] / diag[j]) ** t for j in idx] for i in idx
    ]
    R = [sum(row[j] for row in m) for j in idx]
    C = sum(x * y for x, y in zip(p, R))
    B = [[sum(A[k][i] * A[k][j] * diag[k] ** t for k in idx) for j in idx] for i in idx]
    H = L // 2 - 2 * width - t

    def four(gap):
        return (
            sum(B[i][j] ** 2 * diag[i] ** gap * diag[j] ** (2 * H - gap) for i in idx for j in idx)
            / Z
        )

    cap = four(H)
    assert cap <= four(1) <= four(0)
    assert C == sum(B[i][i] * diag[i] ** (L - 2 * width - t) for i in idx) / Z
    assert C * C + sum(x * (y - C) ** 2 for x, y in zip(p, R)) <= cap
    for mask in range(1 << size):
        keep = [i for i in idx if (mask >> i) & 1]
        prob = sum(p[i] for i in keep)
        c = sum(p[i] * R[i] for i in keep)
        assert c * c <= prob * cap
        assert (c - prob * C) ** 2 <= prob * (1 - prob) * (cap - C * C)
    # e^(-g) = highest excited eigenvalue. Strict signed energy threshold.
    r = max(diag[1:])
    low = sum(p[j] * m[i][j] for j in idx for i in idx if diag[i] > r * diag[j])
    err = Z * (Z - 1) * cap
    assert low * low <= err
    c0 = sum(p[j] * m[i][j] * (diag[j] / diag[i]) ** t for j in idx for i in idx)
    assert max(0, C - r**t * c0) ** 2 <= err
    return 1 << size


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("--write", action="store_true")
    args = parser.parse_args()
    rng = Random(262612)
    n = cases = 0
    for size in range(2, 8):
        for rep in range(16):
            diag = [Q(1)] + [Q(rng.randint(1, 11), 12) for i in range(1, size)]
            if rep % 4 == 0:
                diag[1:] = [Q(999, 1000)] * (size - 1)
            A = [[Q(rng.randint(-4, 4), rng.randint(1, 4)) for _ in diag] for _ in diag]
            if rep % 5 == 0:
                A = [[x if i == j else Q(0) for j, x in enumerate(row)] for i, row in enumerate(A)]
            for t in (0, 1, 3):
                cases += check(diag, A, 20, 2, t)
                n += 1
    # Sharpness of the square root in the general positive-transfer inequality.
    # K = diag(1,1/2), zero-width multiplication by an indicator of state 1.
    # Both the two-copy and the four-copy moments equal its probability.
    rare = []
    for L in (4, 8, 16, 32, 64):
        p = Q(1, 1 + 2**L)
        r = Q(1, 2)
        Z = 1 + r**L
        moment = r**L / Z
        copies = ((r ** (L // 2)) ** 2) / Z
        assert moment**2 == p * copies and moment > p * copies
        rare.append([L, p.denominator])
    record = dict(exact_clock_tests=n, column_subsets=cases, rare_L_inverse_probability=rare)
    blob = json.dumps(record, indent=2) + "\n"
    if args.write:
        OUT.write_text(blob)
    assert OUT.read_text() == blob
    print(blob, end="")


if __name__ == "__main__":
    main()
