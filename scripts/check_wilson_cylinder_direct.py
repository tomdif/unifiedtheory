#!/usr/bin/env python3
"""Finite checks for the partial gauge and bounds in WILSON_CYLINDER_DIRECT.md."""
from fractions import Fraction as F
from itertools import combinations
import json


def require(condition, why):
    if not condition:
        raise AssertionError(why)


def check_colours():
    colour = (0, 0, 2, 3, 3, 1, 2, 1, 1, 2, 1, 3, 3, 2, 0, 0)
    squares = 0
    for n, axis in enumerate(colour):
        require(colour[n ^ (1 << axis)] == axis, "line")
        for i, j in combinations(range(4), 2):
            count = ((axis == i) + (axis == j) +
                     (colour[n ^ (1 << j)] == i) +
                     (colour[n ^ (1 << i)] == j))
            require(count == 1, (n, i, j))
            squares += 1
    return squares


def atan_bounds(x):
    # Alternating series, through terms of degrees 11 and 13.
    low = sum((-1)**i * x**(2*i+1)/(2*i+1) for i in range(6))
    return low, low + x**13/13


def main():
    a, b = atan_bounds(F(1, 2))
    f, g = atan_bounds(F(1, 3))
    require(F(157, 50) < 4*(a+f) < 4*(b+g) < F(22, 7), "pi")
    # (1 - 1/(h+1))^h >= exp(-1), h = 180L.
    require(F(11, 4)*(180 + F(1, 500)) < 500, "seam avoidance")
    beta, rho = F(7, 40), F(27, 20)
    c = 4*beta/(3*F(157, 50))
    require(18/rho <= 12+rho and 3/rho <= 2+rho, "exceptional row")
    require((12+rho)*c < 1, "contraction")
    r = (2+rho)*c/(1-10*c)
    require(0 < r < 1 and c*(12+rho+(2+rho)*(1/r-1)) == 1, "barrier")
    n = 2048
    delta = 18*F(22, 7)*beta*rho*(2*n)**3*r**(n//2-1)
    require(delta < F(1, 100), "diameter")
    require(F(1, 40000)+F(32, n) < F(16, 700), "budget")
    print(json.dumps(dict(parity_squares_checked=check_colours(),
                          beta=str(beta), slope_bound=str(c), rate_bound=str(r),
                          terminal_short_side=n,
                          diameter_upper_rounded_up=str(F(1, 100)),
                          pressure_upper_rounded_up=str(F(1, 40000)),
                          pressure_plus_comparison_budget=str(F(1, 40000)+F(32, n))),
                     indent=2))


if __name__ == "__main__":
    main()
