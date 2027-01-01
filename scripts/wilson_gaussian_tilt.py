"""Independent checks for WILSON_GAUSSIAN_TILT. Uses no external input files."""

from fractions import Fraction as Rat
from itertools import combinations, product
from pathlib import Path
from math import prod
import argparse
import json
from flint import arb, ctx

if not __debug__:
    raise RuntimeError("Assertions are required")
OUT = Path(__file__).resolve().parents[1] / "data/wilson_gaussian_tilt.json"


def contractions():
    vertices = tuple(range(4))
    edges = tuple(combinations(vertices, 2))

    def eps(t):
        i, j, k = t
        return (j - i) * (k - i) * (k - j) // 2

    values = []
    for colors in product(range(3), repeat=6):
        weight = prod(eps([c for e, c in zip(edges, colors) if v in e]) for v in vertices)
        if weight:
            values.append(weight)
    assert values == [1] * 6
    assert all(
        any((i in s) != (j in s) for i, j in edges)
        for k in (1, 2, 3)
        for s in combinations(vertices, k)
    )
    return len(values)


def pin():
    # Noncommuting directions. In real quaternion coordinates i sigma_a
    # the vector part of the product is x0 y + y0 x - x cross y.
    def mul(a, b):
        a0, i, j, k = a
        b0, p, q, r = b
        return [
            a0 * b0 - i * p - j * q - k * r,
            a0 * p + i * b0 - j * r + k * q,
            a0 * q + j * b0 - k * p + i * r,
            a0 * r + k * b0 - i * q + j * p,
        ]

    zero = [Rat(0)] * 4
    unit = [Rat(1)] + zero[1:]

    def axis(i, sign=1):
        u = zero.copy()
        u[i] = Rat(sign)
        return [unit, u, [-x / 2 for x in unit], [-x / 6 for x in u]]

    def series(a, b):
        return [[sum(v) for v in zip(*(mul(a[i], b[n - i]) for i in range(n + 1)))] for n in range(4)]

    P = series(axis(1), axis(2))
    Q = series(axis(3, -1), P)
    assert P[2][3] == -1
    cost = [Rat(i == 0) - x[0] for i, x in enumerate(Q)]
    assert cost == [0, 0, Rat(3, 2), 1]
    return list(map(str, cost))


def ceiling(x, n):
    return int((x * 10**n).ceil().unique_fmpz())


def verify(bits):
    ctx.prec = bits
    a, M, c = arb(22) / 100, arb(461) / 100, arb(5) / 4
    A = 6 * c
    assert arb(101) / 1000 < M and arb(1) / 10 < a
    assert arb(1) / 10 + (arb(88) / 10).exp() / 1000 < 7
    assert arb(3) * 8 * a > 5
    # Test just the cubic cumulant against the comment in MH4L
    # using the larger (24*c*g)^2 rather than the implemented 4*(6*c*g)^2.
    b = arb(10) ** 80
    R = (8 * a * b.log()).sqrt()
    g = R**2 / b.sqrt() + 2 * R**3 / (3 * b) + R**4 / (3 * b * b.sqrt())
    eps = 4 * R**3 / (3 * b.sqrt()) + 2 * R**4 / (3 * b) + 4 * R**5 / (15 * b * b.sqrt())
    w = (24 * c * g) ** 2 * 27
    proposed = 16 * (4 * (1 + 6 * c * eps)).exp() * w**3
    cumulant = arb(6) / (10**18 * 8**4 * b**2)
    assert cumulant > proposed * 10**10
    rows = []
    for b0, goal in (
        (55000, ".019415"),
        (3000000, ".00014102"),
        (5400000, ".00007628"),
        (1291983382, ".0000002960"),
        (600000000000, ".0000000006338"),
    ):
        b = arb(b0)
        R = (8 * a * b.log()).sqrt()
        rho = M * A * R / b.sqrt()
        tail = 2 * arb(2).sqrt() / b**2
        assert b.log() > 1 and R <= 2 * b.sqrt() and 0 < rho < 1 and 0 < tail < 1
        L = -4 * (1 - tail).log() + (60 * c * a**2 + 3 * a) / b
        U = 60 * c * a**2 / b + 30 * M * A**2 * a**2 / (b * (1 - rho))
        assert L < U < arb(goal)
        rows.append(
            dict(
                b=b0,
                rho_e12=ceiling(rho, 12),
                lower_cost_e18=ceiling(L, 18),
                upper_cost_e18=ceiling(U, 18),
            )
        )
    return dict(
        cubic_log10_ratio_floor=int(
            ((cumulant / proposed).log() / arb(10).log()).floor().unique_fmpz()
        ),
        uniform_bounds=rows,
    )


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--write", action="store_true")
    args = ap.parse_args()
    checked = verify(160)
    assert checked == verify(256)
    report = dict(colorings=contractions(), pin_cost=pin(), **checked)
    blob = json.dumps(report, indent=2) + "\n"
    if args.write:
        OUT.write_text(blob)
    assert OUT.read_text() == blob
    print(blob, end="")


if __name__ == "__main__":
    main()
