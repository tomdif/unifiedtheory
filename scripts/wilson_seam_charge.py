#!/usr/bin/env python3
"""Arithmetic for WILSON_SEAM_CHARGE.md. No spectral data are assumed observed."""
import argparse, json
from fractions import Fraction as F
from math import factorial
from pathlib import Path
from flint import arb as A, ctx
from wilson_scalar_flow import test_box, directed, h2

PATH = Path(__file__).resolve().parents[1] / "data" / "wilson_seam_charge.json"


def algebra():
    # Test all first nine Poisson products by their exact factorial moments.
    # C_0=1, C_1=n-t, C_2=n(n-1)-2tn+t^2.
    for t in [F(1, 19), F(1, 2), F(7, 2), F(8), F(250)]:
        raw = [1, t, t**2 + t, t**3 + 3 * t**2 + t, t**4 + 6 * t**3 + 7 * t**2 + t]
        C = [[1], [-t, 1], [t**2, -1 - 2 * t, 1]]
        for i, p in enumerate(C):
            for j, q in enumerate(C):
                assert sum(a * b * raw[r + s] for r, a in enumerate(p) for s, b in enumerate(q)) == (
                    factorial(i) * t**i if i == j else 0
                )
    # Product differences applied to f(n)=1_{n=k} at n=0.
    from math import comb

    def difference(i, j, k):
        return sum(
            comb(i, r) * comb(j, s) * (-1) ** (i + j - r - s)
            for r in range(i + 1)
            for s in range(j + 1)
            if r - s == k
        )

    for i in range(2):
        for j in range(2):
            for k in range(-4, 5):
                assert (
                    difference(i + 1, j + 1, k) + difference(i + 1, j, k) + difference(i, j + 1, k)
                    == 0
                )


def fisher(mu):
    t = A(mu) / 2
    low = 1 / (2 + 1 / (2 * t))
    high = 1 / (2 + 1 / (2 * t) - 1 / (1 + t + t * t))
    assert 0 < low < high < A(1) / 2
    return dict(mu=mu, lower=directed(low.lower(), 14), upper=directed(high.upper(), 14, True))


CIRCLES = {
    512: ("1.39", "0.016", 8, "2.89"),
    1024: ("0.89", "0.0063", 10, "2.76"),
    2048: ("0.58", "0.0026", 11, "2.85"),
    4096: ("0.38", "0.001", 13, "2.72"),
    8192: ("0.25", "0.00042", 14, "2.78"),
    16384: ("0.164", "0.00016", 16, "2.68"),
    32768: ("0.108", "0.000067", 17, "2.73"),
    65536: ("0.071", "0.000028", 18, "2.78"),
}


def arc(L, c):
    q, d, k, y = CIRCLES[L]
    b = A(23) / 10
    Q, delta, y = A(q) * b, A(d) * b, A(y)
    lam = b * c * (A(L).log() / (L - 1)) ** 2
    assert Q > lam + delta and y >= 1
    mu = (1 + (Q - lam - delta) / (3 * b)).acosh()
    root = (lam / Q).sqrt()
    H = (L - 1) * mu - k * y
    assert H > 0
    phi = (1 + lam / Q) * (H * root).cosh() * ((root * y).sinh() / (root * y)) ** k
    coeff = 2 * Q / (Q - lam) / delta / y**k
    return (4 * L) ** 3 * (3 * b + 42 * b * b * coeff) / phi


def criterion(L, c):
    row = test_box(L, c)
    B = arc(L, c)
    assert 0 < B < A(row["angle_squared_upper"])
    theta = ((-h2(A(11)) / 4).exp()).acos()
    budget = 2 * (theta - B.sqrt())
    assert budget > 0
    b = A(23) / 10
    speed = 2 * (3 * A.pi() ** 2 / 11) * b / L
    v = (6 * b * (4 * L) ** 3).sqrt()
    # Allow an extra 0.001 in the sum of all residual speeds.
    extra = A("0.001")
    combined = B.sqrt() + (speed / A(2).sqrt() + extra) / 2
    return dict(
        half_clock=L,
        coefficient=c,
        circle=CIRCLES[L],
        B_upper=directed(B, 17, True),
        lambda_sufficient=row["required_scalar_lambda_upper"],
        angle=directed(theta, 12),
        high_path=directed(B.sqrt(), 12, True),
        speed_budget=directed(budget, 12),
        log_variation_budget=directed(A(2).sqrt() * budget, 12),
        illustrative_log_variation=directed(speed, 12, True),
        angle_plus_residual=directed(combined, 12, True),
        passes_if_hypotheses_hold=bool(combined < theta),
        heat_ratio_sufficient=directed(extra / v, 17),
    )


def example(L, k):
    z = A(k) / 2
    P = z.exp()
    # p=1/(1+exp(k/2)).
    p = 1 / (1 + P)
    a = A(k) * (1 - p)
    aa = a.exp()
    bb = (1 - p) + p * A(k).exp()
    assert aa > bb
    assert (bb - P).contains(0)
    assert (A(k) * p * A(k).exp() / bb - a).contains(0)
    ratio = bb / aa
    # In the chain with time 2L the two exceptional bonds have weight strength s.
    p1 = 2 / ((1 + ratio) ** (2 * L) + (1 - ratio) ** (2 * L))
    p0 = A(1) / 2 / (1 + ratio) ** (2 * L - 2)
    assert 0 < p0 < A(1) / 2 < p1 < 1
    ztrace = 1 + ((1 - ratio) / (1 + ratio)) ** (2 * L)
    speed = 2 * (p1.sqrt().asin() - p0.sqrt().asin())
    assert speed > A("1.56") and ztrace > A("1.99")
    return dict(
        half_clock=L,
        k=k,
        p0_upper=directed(p0, 12, True),
        p1_lower=directed(p1, 12),
        trace_lower=directed(ztrace, 12),
        length_lower=directed(speed, 10),
    )


def run():
    algebra()
    return dict(
        fisher=[fisher(mu) for mu in ["0.05", "0.5", "1", "2", "10", "100", "10000"]],
        transfer=[
            criterion(L, c)
            for L, c in [
                (512, 96),
                (1024, 64),
                (2048, 52),
                (4096, 44),
                (8192, 40),
                (16384, 38),
                (32768, 35),
                (65536, 34),
            ]
        ],
        example=example(8192, 64),
    )


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("assertions required")
    p = argparse.ArgumentParser()
    p.add_argument("--bits", type=int, default=192)
    p.add_argument("--write", action="store_true")
    args = p.parse_args()
    ctx.prec = args.bits
    out = json.dumps(run(), indent=2) + "\n"
    if args.write:
        PATH.write_text(out)
    else:
        assert PATH.read_text() == out
    print(out, end="")
