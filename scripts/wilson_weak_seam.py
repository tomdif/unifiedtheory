#!/usr/bin/env python3
"""Finite bounds for WILSON_WEAK_SEAM.md. Requires python-flint."""
import argparse, json
from math import comb
from itertools import combinations
from pathlib import Path
from flint import arb as A, ctx
from wilson_scalar_flow import directed, h2
from wilson_seam_charge import arc

PATH = Path(__file__).resolve().parents[1] / "data" / "wilson_weak_seam.json"
CLOCKS = [
    (512, 96),
    (1024, 64),
    (2048, 52),
    (4096, 44),
    (8192, 40),
    (16384, 38),
    (32768, 35),
    (65536, 34),
]


def graph_check():
    # Lift all squares incident to the origin and check their induced graphs
    # and length-two shortcuts.
    zero = (0, 0, 0)

    def neighbors(x):
        return {
            tuple(c + s * int(i == j) for j, c in enumerate(x)) for i in range(3) for s in [-1, 1]
        }

    n = 0
    for a, b in combinations(neighbors(zero), 2):
        for c in neighbors(a) & neighbors(b) - {zero}:
            S = {zero, a, b, c}
            assert len(S) == 4
            assert all(len(neighbors(x) & S) == 2 for x in S)
            assert all((neighbors(x) & neighbors(y)) <= S for x, y in combinations(S, 2))
            n += 1
    assert n == 12
    # Series of W=1+z W^5. The nonempty extra attachments are counted
    # with the derivative of W^(4k) after removing degrees 0,1,2.
    for k in range(4, 30, 2):
        for m, expected in enumerate([1, 4 * k, 18 * k + 8 * k * k]):
            assert 4 * k * comb(4 * k + 5 * m, m) == expected * (4 * k + 5 * m)


def G(x, j):
    # Euler derivatives of G=3x^4+(625/2)x^6/(1-25x^2).
    assert 0 < x and 5 * x < 1 and 0 <= j <= 3
    y = 25 * x * x
    f = [
        1 / (1 - y),
        y / (1 - y) ** 2,
        y * (1 + y) / (1 - y) ** 3,
        y * (1 + 4 * y + y * y) / (1 - y) ** 4,
    ]
    return 3 * x**4 * 4**j + A(625) / 2 * x**6 * sum(
        comb(j, k) * 6 ** (j - k) * 2**k * f[k] for k in range(j + 1)
    )


def constants(g, d):
    assert 0 < g <= A(1) / 32 and d in [2, 4]
    c = (3 * g * g / d).exp()
    x = g * c / d
    z = g * g.exp() * c
    w = A(9) / 8
    assert 1 + z * w**5 < w
    for _ in range(10):
        w = 1 + z * w**5
    assert 1 < w < A(5) / 4
    v = (w - 1) / (5 - 4 * w)
    D, E, F = (G(z, j) for j in (1, 2, 3))
    H = (1 + 4 * v) * G(z * w**4, 1) - D - 4 * z * (D + E) - z * z * (36 * D + 34 * E + 8 * F)
    assert H > 0
    h = (g / d) ** 4
    ph = (4 + 2 * h) / (1 - h) ** 4 if d == 4 else 2 / (1 - h) ** 2
    cycles = ph * G(x, 1) / g**4
    other = (1 + g / d) * H / g**4
    return cycles + other, cycles, other


def rates(L, c, d, cut):
    b = A(23) / 10
    V = (4 * L) ** 3
    g = A(cut) / L
    lam = b * c * (A(L).log() / (L - 1)) ** 2
    kappa = (3 if d == 4 else (-12 * g).exp()) - 6 * g
    assert kappa > lam > 0
    D, dc, do = constants(g, d)
    a = 2 * V * D
    p = (A(24) / kappa).sqrt()
    q = (72 * V / kappa).sqrt() * p * (1 + p * g / kappa.sqrt()) * lam.sqrt() / (kappa - lam)
    angle = V * D * g**4 / 4
    cov = b * (V * D) ** 2 * g**7 / 7
    W = b * (a * a * g**7 / 7 + 2 * a * q * g**5 / 5 + q * q * g**3 / 3)
    assert W >= 4 * cov
    return g, lam, kappa, dc, do, D, angle, cov, W


def evaluate(L, c, d, cut):
    g, lam, kappa, dc, do, D, angle, cov, W = rates(L, c, d, cut)
    b = A(23) / 10
    rec = dict(
        half_clock=L,
        d=d,
        L_times_g=cut,
        coefficient=c,
        s_cut_lower=directed(g / b - A("1e-30"), 13),
        lambda_upper=directed(lam, 13, True),
        kappa_lower=directed(kappa - A("1e-30"), 12),
        cycles_upper=directed(dc.upper(), 13, True),
        other_upper=directed(do.upper(), 13, True),
        D_upper=directed(D.upper(), 13, True),
        angle_upper=directed(angle.upper(), 13, True),
        cov_integral_upper=directed(cov.upper(), 13, True),
        W_upper=directed(W.upper(), 13, True),
    )
    if d == 4:
        theta = ((-h2(A(11)) / 4).exp()).acos()
        budget = 2 * (theta - arc(L, c).sqrt() - angle)
        rec["has_remaining_budget"] = bool(budget > 0)
        rec["remaining_speed_lower"] = directed(budget, 12) if budget > 0 else None
        rec["original_W_budget_cleared_on_cut"] = bool(
            W < 4 * (1 - (-h2(A(11)) / 2).exp() - arc(L, c))
        )
    return rec


def run():
    graph_check()
    return dict(
        su2=[evaluate(L, c, 4, cut) for L, c in CLOCKS for cut in ["1", "2.3"]],
        circle=[evaluate(L, c, 2, cut) for L, c in CLOCKS for cut in ["1", "2.3"]],
        small=[
            dict(g=g, cycle=directed(p, 8, True), other=directed(r, 8, True))
            for g in ["0.0001", "0.001", "0.01", "0.03"]
            for _, p, r in [constants(A(g), 4)]
        ],
    )


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("assertions required")
    ap = argparse.ArgumentParser()
    ap.add_argument("--bits", type=int, default=192)
    ap.add_argument("--write", action="store_true")
    args = ap.parse_args()
    ctx.prec = args.bits
    out = json.dumps(run(), indent=2) + "\n"
    if args.write:
        PATH.write_text(out)
    else:
        assert PATH.read_text() == out
    print(out, end="")
