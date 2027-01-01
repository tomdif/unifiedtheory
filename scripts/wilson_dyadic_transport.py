#!/usr/bin/env python3
"""Exact arithmetic for WILSON_DYADIC_TRANSPORT.md, with JSON on stdout."""
import json
from fractions import Fraction as F
from math import comb


def add(*rows):
    out = [F(0)] * max(map(len, rows))
    for row in rows:
        for i, x in enumerate(row):
            out[i] += x
    return out


def scale(c, row):
    return [F(c) * x for x in row]


def product(*rows):
    out = [F(1)]
    for row in rows:
        temp = [F(0)] * (len(out) + len(row) - 1)
        for i, a in enumerate(out):
            for j, b in enumerate(row):
                temp[i + j] += a * b
        out = temp
    return out


def chord(k):
    # Ascending powers of v=s^(-2), with w=4(1-v)/3.
    w = [F(4, 3), F(-4, 3)]
    v = add([1], scale(-1, w))
    poly = product(*([w] * k + [v] * (3 - k)))
    poly = scale(F(comb(3, k), 2**k), poly)
    # Multiply by s^3 and integrate from 1 to 2.
    result = [F(0), F(0)]
    for i, p in enumerate(poly):
        power = 4 - 2 * i
        if power == 0:
            result[1] += p
        else:
            result[0] += p * (F(2)**power - 1) / power
    return result


def log_bounds(n):
    # log(2) = 2 atanh(1/3), with the tail bounded by a geometric series.
    z = F(1, 3)
    lower = sum(2 * z**(2*j + 1) / (2*j + 1) for j in range(n))
    return lower, lower + 2 * z**(2*n + 1) / ((2*n + 1) * (1 - z*z))


def main():
    weights = [chord(i) for i in range(4)]
    assert weights == [[F(17, 12), F(-16, 9)], [F(-7, 2), F(16, 3)],
                       [F(3), F(-4)], [F(-1, 3), F(8, 9)]]
    bounds = log_bounds(20)
    for q in bounds:
        values = [a + b*q for a, b in weights]
        assert all(x > 0 for x in values) and values[2] > values[1]
    assert F(7, 16)**3 > F(1, 12)
    assert F(1, 2) + F(3, 2)*F(11, 12) == F(15, 8)
    assert F(1, 4) + 8*F(7, 16) == F(15, 4)
    coeffs = [1, F(15, 8), F(15, 4), F(1, 2)]
    integral = add(*(scale(k, row) for k, row in zip(coeffs, weights)))
    assert integral == [F(95, 16), F(-19, 3)]
    thresholds = [F(45, 64) / (integral[0] + integral[1]*q) for q in bounds]
    for q, t in zip(bounds, thresholds):
        assert t == 135 / (76 * (15 - 16*q))
        assert F(9, 20) < F("0.4543419515130") < t < F("0.4543419515131")

    # Check the short-clock cubic and its positive quadratic minorant.
    upper = F(17, 6)
    u = [0, 1]
    cube = product(u, u, u)
    left = scale(upper, add([1], scale(F(-1, 2), cube)))
    right = add(product([1, 1], [1, 1], [1, 1]), scale(F(-15, 2), cube))
    displacement = [F(-2, 3), 1]
    square = product(displacement, displacement)
    a, b, c = F(1, 162), F(-2, 9), F(34, 9)
    expanded = add([a], scale(b, displacement),
                   product([c, F(61, 12)], square))
    assert add(left, scale(-1, right)) == expanded
    minimum = a - b*b / (4*c)
    assert minimum > 0
    short = F(15, 16) / upper
    assert short == F(45, 136)

    print(json.dumps({
        "chord_weights_constant_log2": [list(map(str, row)) for row in weights],
        "integral_constant_log2": list(map(str, integral)),
        "long_clock_strict_threshold_between": ["0.4543419515130", "0.4543419515131"],
        "short_clock_inclusive_threshold": str(short),
        "short_clock_minorant_minimum": str(minimum),
        "scope": "Arithmetic only. No estimate of Wilson integrals or spectral gap."
    }, indent=2, sort_keys=True))


if __name__ == "__main__":
    main()
