#!/usr/bin/env python3
"""Rational checks for the volume-independent entropy estimate.

Uses only Python's standard library. See WILSON_STAPLE_ENTROPY.md.
"""
import argparse
from fractions import Fraction as F
from math import factorial, isqrt
import json
from pathlib import Path

RECORD = Path(__file__).resolve().parents[1] / "data" / "wilson_staple_entropy.json"


def exp_lower(x):
    assert x >= 0
    return sum(x**n / factorial(n) for n in range(61))


def exp_upper(x):
    assert 0 <= x < 62
    return exp_lower(x) + x**61 / factorial(61) / (1 - x / 62)


def cosh_upper(x):
    return sum(x ** (2 * j) / factorial(2 * j) for j in range(11)) + x**22 / factorial(22) / (
        1 - x * x / (23 * 24)
    )


def run():
    gamma = F(6, 1000)
    beta = F(7, 10)
    cos = F(173, 1000)
    m = F(1, 8)
    inv = gamma - 3 * cos * (cosh_upper(m) - 1)
    assert inv > 0 and 6 * beta**2 < 1600 * inv
    assert F(9, 2) + F(1, 2) + 32 + F(9, 4) < 40
    assert 40 + 5 * 24 * beta <= 124
    assert exp_upper(F(1)) < 3
    assert F(2, 3) ** 3 < F(1, 2) and F(3, 4) ** 3 < F(1, 2)
    # Band j is [2**j, 2**(j+1)). At most 3 splits per coordinate per band.
    small = range(6, 10)
    ds = [4 * 12 * beta * (2 ** (j + 1)) ** 3 for j in small]
    d10 = 34500000000
    assert 4 * 1600 * 2**33 < d10 * exp_lower(F(59, 8))
    assert 8 < F(2, 3) * exp_lower(F(5, 2))
    assert F(2, 3) < F(5, 6) ** 2
    D = sum(ds) + 3 * d10
    S = sum(isqrt(x.numerator // x.denominator) + 1 for x in ds) + 6 * (isqrt(d10) + 1)
    assert D < 145000000000 and S < 1410000
    assert F(61, 1024) < F(1, 2) - F(11, 25)
    assert 20 <= 61
    logP = 12 * (sum(F(1, 2 ** (j - 1) - 2) for j in small) + F(25, 11) * F(160, 1024))
    assert logP < 5 and exp_upper(F(5)) < 149
    initial = 1 + 124 * 4 * 64**4 / gamma
    final = 149 * (initial + 12 * (5 * D + 40 * S) / gamma)
    cap = 22 * 10**16
    assert final < cap
    r = 6 * beta
    one_site = 2 + (2 * r + r * r / 2 + 2) / 3
    assert one_site < F(841, 100)
    assert cap * one_site < 19 * 10**17
    return dict(
        beta=str(beta),
        wall_gap=str(gamma),
        log_amplification_upper=str(logP),
        sum_D_upper=str(D),
        sum_sqrt_D_upper=S,
        base_entropy_factor=str(initial),
        factor_before_rounding=str(final),
        entropy_factor=cap,
        single_link_LSI=str(one_site),
        gradient_LSI=19 * 10**17,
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
