#!/usr/bin/env python3
"""Recheck the pressure comparison algebra and the half-shift counterexample."""
from fractions import Fraction as F
from math import factorial
import json

import sympy as sp


def check_pressure():
    r, s, length, scale, z = sp.symbols("r s L a z", positive=True)
    values = [0, *sp.symbols("F1 F2 F3")]

    def transport(i, v):
        return sum(sp.binomial(i, k) * v**(i - k) * values[k] for k in range(1, i + 1))

    for i in range(1, 4):
        expr = transport(i, length**2 - s**2)
        assert sp.expand(expr.subs(length, s) - values[i]) == 0
        assert sp.expand(expr.diff(length).subs(length, s) - 2*i*s*values[i-1]) == 0
    kernel = 4*s**3 * sp.integrate(6*z, (z, s, length)) / length**2
    assert sp.simplify(kernel - 12*s**3*(1 - s**2/length**2)) == 0
    # A81, and the three-pairing example, both attain (5) exactly.
    for p1, f2, c in [(scale/s**2, 2*scale*s**2, 3*scale*s**2 + scale/s**2),
                      (0, scale, 3*scale)]:
        upper = r**2/length**2*c.subs(s, r) + 3*(1-r**2/length**2)*f2.subs(s, r)
        upper += sp.integrate(kernel * p1, (s, r, length))
        assert sp.simplify(upper - c.subs(s, length)) == 0
    area_factor, residual_factor = F(1, 4), F(1, 16)
    result = {}
    for key, ratio in [("area", area_factor), ("residual", residual_factor)]:
        result[key] = {
            "pointwise_lower": str(1 - 3*ratio),
            "pointwise_upper": str(3 - ratio),
            "average_upper": str(3*(1 - ratio)),
        }
    return result


def atan_bounds(x):
    # Consecutive alternating partial sums.
    lo = sum((-1)**k*x**(2*k+1)/(2*k+1) for k in range(10))
    return lo, lo + x**21/21


def exp_bounds(x):
    assert 0 <= x <= 8
    n = 54
    lo = sum(x**k / factorial(k) for k in range(n+1))
    tail = (x**(n+1) / factorial(n+1)) / (1 - x/(n+2))
    return lo, lo + tail


def check_shift():
    a, b = F(2, 5), F(5, 8)
    assert 4*a*b == 1
    aa, ab = atan_bounds(F(1, 5))
    ba, bb = atan_bounds(F(1, 239))
    lo, hi = F(3141592653589, 10**12), F(3141592653590, 10**12)
    assert lo < 16*aa - 4*bb < 16*ab - 4*ba < hi

    def exponent(t):
        return exp_bounds(t*lo)[0], exp_bounds(t*hi)[1]

    def q(t):
        x, y = exponent(t)
        return 1/y, 1/x

    def known_terms(t, upper):
        i = int(upper)
        u = q(t)[i]
        return exponent(t/6)[i] * (1 + 4*u + 2*u**2 + 4*u**3)

    def modular_square(t, upper):
        # After inversion, theta tail and reciprocal product bounds.
        t = 1/t
        i = int(upper)
        u = q(t)[i]
        factor = 1 + 2*u
        if upper:
            assert 2*u**2 < 1
            factor += 2*u**4/(1-u)
            factor *= (1-u**2)/(1 - 2*u**2)
        return exponent(t/6)[i] * factor**2

    actual = [known_terms(a, False), known_terms(b, True),
              modular_square(a, True), modular_square(b, False)]
    bounds = [F(29501, 10000), F(22360, 10000), F(37083, 10000), F(23722, 10000)]
    assert all((x - y) * sign > 0 for x, y, sign in zip(actual, bounds, [1, -1, -1, 1]))
    gap = 2*(bounds[0] - bounds[1]) - bounds[2] + bounds[3]
    assert gap > F(9, 100)
    return {
        "first_argument": str(a),
        "second_argument": str(b),
        "known_first_lower": str(bounds[0]),
        "known_second_upper": str(bounds[1]),
        "square_first_upper": str(bounds[2]),
        "square_second_lower": str(bounds[3]),
        "strict_difference_lower": str(gap),
    }


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run without -O so that the assertions are checked.")
    print(json.dumps({
        "scope": "Symbolic pressure identities and quarter-period obstruction for the example",
        "pressure": check_pressure(),
        "shift": check_shift(),
    }, indent=2))
