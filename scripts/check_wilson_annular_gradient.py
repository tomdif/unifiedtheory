#!/usr/bin/env python3
"""Finite checks of the constants and spectral identities in WILSON_ANNULAR_GRADIENT.md."""
from fractions import Fraction as Q
from math import cos, exp, pi, sinh, tanh
import json


def verify_threshold(allowance, limit):
    r = 1 / allowance
    step = Q(1, 64)
    half = r / 2
    best = Q(0)
    for i in range(641):
        x = i * step
        term = rhs = Q(1)
        for j in range(1, 41):
            term *= 2 * x / j
            rhs += term
        correction = (2 * x / (rhs - 1)) if x else Q(1)
        dist = max(Q(0), x - half, half - x - step)
        if i == 640:
            assert x > half
        best = max(best, half**2 - dist**2 + r * correction)
    assert 16 * best < limit
    return {
        "allowance": str(allowance),
        "grid_intervals_and_tail": 641,
        "unweighted_sufficient": limit,
        "unweighted_upper_rounded_up": -(-16 * best * 10000 // 1) / 10000,
        "weighted_sufficient": -(-4 * best // 1),
        "weighted_upper_rounded_up": -(-4 * best * 10000 // 1) / 10000,
    }


def time_profile():
    runs = 0
    for n in (8, 16, 40, 128):
        for y in (0.0005, 0.05, 0.5, 2.5, 4.5):
            c = [(exp(-y*j)+exp(-y*(n-j))) / (1+exp(-y*n)) for j in range(n)]
            u = n * (1 - c[1]) / 2
            a = tanh(n*y/2) / (n*tanh(y/2))
            assert abs(a - sum(c) / n) < 1e-13
            assert abs(sinh(y)*tanh(n*y/2) - 2*sinh(y/2)**2 - 2*u/n) < 1e-12
            for k in range(n):
                freq = sum(c[j]*cos(2*pi*k*j/n) for j in range(n))/n
                exact = sinh(y)*tanh(n*y/2)/(n*(2*sinh(y/2)**2+2*(1-cos(2*pi*k/n))/2))
                assert abs(freq-exact) < 1e-12
                runs += 1
    return runs


def midpoint_budget():
    runs = 0
    for d in range(1, 51):
        for delta in range(d):
            for eps in range(delta, d+1):
                v = d-eps
                derivative = v - Q(v*v, d-delta)
                assert 0 <= derivative <= eps-delta
                runs += 1
    return runs


def main():
    print(json.dumps({
        "threshold_checks": [
            verify_threshold(Q("0.09362"), 457),
            verify_threshold(Q("0.125224"), 256),
        ],
        "finite_fourier_checks": time_profile(),
        "exact_midpoint_checks": midpoint_budget(),
        "scope": "The checks certify the scalar upper thresholds and test finite formulas. They do not prove a lower bound on the restricted Wilson form."
    }, indent=2))


if __name__ == "__main__":
    main()
