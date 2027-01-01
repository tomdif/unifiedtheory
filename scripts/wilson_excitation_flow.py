#!/usr/bin/env python3
"""Rational bounds for WILSON_EXCITATION_FLOW.md, standard library only."""
from argparse import ArgumentParser
from fractions import Fraction as F
from hashlib import sha256
from math import comb, isqrt
import json
from pathlib import Path

if not __debug__:
    raise RuntimeError("Assertions required")
HERE = Path(__file__).resolve()
OUT = HERE.parents[1] / "data" / "wilson_excitation_flow.json"
P = 10**12


def ceiling(x):
    return -((-x.numerator) // x.denominator)


def upper_sqrt(x):
    t = x * P**2
    n = isqrt(t.numerator // t.denominator) + 1
    assert (n - 1) ** 2 <= t < n**2
    return F(n, P)


def coeff(lo, hi, B):
    # Bound each F_k on the whole interval.
    assert 0 < lo <= hi and B > 0
    v = ((1 + B) / lo) ** 2
    f = [upper_sqrt(hi ** (8 - 2 * k) * (1 + v) ** k / 4) for k in range(4)]
    f.append(upper_sqrt(F(25, 16) * sum(comb(4, d) * v**d / (d + 1) for d in range(5))))
    # Ordered j-tuples of disjoint sets divided by j!.
    levels = [f]
    for j in range(1, 5):
        row = []
        for a in range(5 - j):
            row.append((4 - a) * B / j * max(levels[-1][a + t] / t for t in range(1, 6 - j - a)))
        levels.append(row)
    U = [sum(levels[j][a] for j in range(5 - a)) for a in range(5)]
    right = max(U[a] / a for a in range(1, 5))
    left = B * max(U[1:])
    D = right + left
    G = max(4 * D, U[0] / B + 3 * D)
    return G, U[0], right, left


def crossing():
    B = F(85, 1000)
    data = []
    for i in range(760, 1070):
        lo, hi = F(i, 1000), F(i + 1, 1000)
        g, source, right, left = coeff(lo, hi, B)
        top = ceiling(g * P)
        # Linear descent of u gives -d log u/dt >= (hi-lo)/(hi*duration).
        time = (hi - lo) * P**2 / (hi * top)
        ticks = time.numerator // time.denominator
        assert ticks > 0 and ticks * hi * top <= (hi - lo) * P**2
        data.append([i, top, ticks])
    duration = sum(t for i, g, t in data)
    return dict(
        B_milli=85, lower_milli=760, upper_milli=1070, duration_lower_e12=duration, segments=data
    )


def temporal_multiplier(r):
    assert 0 <= r < 1
    # k >= 1. Bound I_(k+1)(z)/(z/2)^(k+1) above, I_1(z)/(z/2) below.
    return (1 - r * r / 8) / ((1 - r * r / 12) * (1 - r * r / 4))


def disk(r):
    # Bound all complex adjacent Bessel ratios at once, using r<=3/5
    # and the uniform bound |I_(j+2)/I_(j+1)| <= r/(2j+3), j>=1.
    b = F(610, 1000)
    assert r <= F(3, 5)
    # The factorial-series bound gives |R_l| < 1 uniformly for l>=1.
    # One use of the three-term recurrence gives r/(2l+1).
    assert r * temporal_multiplier(r) / 4 < 1 and r < 1
    # Verify the sufficient difference 4(b-r) >= rb^2/6 + br^2/5.
    margin = 4 * (b - r) - r * b * b / 6 - b * r * r / 5
    return margin


def run():
    sweep = crossing()
    r = F(240, 10000)
    R = F(284, 100)
    assert P * r < sweep["duration_lower_e12"]
    A = temporal_multiplier(r)
    assert R * A * 1070 < 4 * 760
    # Lower pi bound, checked also by Machin's formula.
    lo = F(31415, 10000)
    assert (
        16 * sum((-1) ** i * F(1, (2 * i + 1) * 5 ** (2 * i + 1)) for i in range(4)) - F(4, 239) > lo
    )
    mapped = F(23995, 10**6)
    assert mapped + mapped**2 / (2 * (100 - mapped**2)) < r
    x = 3 * lo**2 * mapped / 22
    upper = 1 / x + x / 3
    assert (R / r) ** 100 > upper**139
    g, source, right, left = coeff(F(921, 1000), F(923, 1000), F(92, 1000))
    assert g < F(40, 3)
    assert 11 / (6 * lo) < F(590, 1000)
    margin = disk(F(590, 1000))
    assert margin > 0
    return dict(
        scale=P,
        flow=sweep,
        temporal_factor_upper_e12=ceiling(P * A),
        source=dict(radius_e4=240, mapped_radius_e6=23995, constant_e2=284, strip_factor_e2=556),
        short_segment=dict(
            u_milli=[921, 923],
            B_milli=92,
            upper_e12=[ceiling(P * t) for t in (g, source, right, left)],
        ),
        disk=dict(radius_milli=590, margin=str(margin)),
        script_sha256=sha256(HERE.read_bytes()).hexdigest(),
    )


if __name__ == "__main__":
    ap = ArgumentParser()
    ap.add_argument("--write", action="store_true")
    args = ap.parse_args()
    result = json.dumps(run(), indent=2, sort_keys=True) + "\n"
    if args.write:
        OUT.write_text(result)
    print(result, end="")
