"""Outward-rounded scalar certificates in WILSON_ENTROPY_SEED.md.

python-flint is required. The checks do not evaluate the Wilson partition.
"""
import json
from flint import arb as A, ctx

if not __debug__:
    raise RuntimeError("Use the regular interpreter to check inequalities")
ctx.prec = 160
r, u = A(173)/100, A(79)/100
a, rho = 1/r, A(1)/25000
xc, x0 = A("6.7384"), A("6.7797")
xl, xr = A("6.80836404451"), A("6.80836404452")


def y(x):
    return (-x).exp().log1p()


def v(x):
    return 1/(1+x.exp())


def h(x):
    return y(x)+x*v(x)


def g(x, order=r):
    return order*y(x/order)-y(x)


def slope(x):
    return v(x/r)-v(x)


def d(x):
    return 4*g(x)-r*h(x/r)+4*h(x)


def dd(x):
    return 4+(4*x*v(x)*(1-v(x))-x/r*v(x/r)*(1-v(x/r)))/slope(x)


def early():
    assert d(xl) > 0 and d(xr) < 0
    pivot = g(xl.union(xr))
    assert (-g(x0, A(2))).exp() < A(9369)/10000
    for j in range(256):
        lo = xc + (xr-xc)*j/256
        hi = xc + (xr-xc)*(j+1)/256
        assert dd(lo.union(hi)) < A("1.645")
    assert (g(x0)-pivot)*r**(A("1.645")) < g(xc)-pivot
    return {"power": "1.645", "cells": 256,
            "root_interval": ["6.80836404451", "6.80836404452"]}


def fold():
    f = r*y(xc/r)
    b1 = f/(1-a)
    for _ in range(16):
        b1 = ((f+a*b1).expm1()**r).log1p()
    b = r*f + b1
    b2 = b/(1-a)
    for _ in range(16):
        b2 = b + a*((b2.expm1()**r*rho)**(1/(1+r))).log1p()
    assert b2.expm1() < A("0.068507")
    return {"early_odds_upper": "0.068507", "iterations_per_shape": 16}


cap = A("0.068507")
c, d_exp = r/(u-a), (r-u)/(u-a)


def lower_odds(x):
    return ((y(u*x/r)-u*y(x/r))/r).expm1()


def entropy(x):
    low = lower_odds(x)
    return low*(low/cap)**d_exp*(1+c*(cap/low).log())/(1+rho)


def late():
    # f(z) = (1+c log z) z^(-d_exp) decreases and is convex
    # wherever c log z >= 10. The mean is bounded at cap/low.
    assert 0 < d_exp and 0 < c and -rho.log() > 10
    assert 11*d_exp > c and 11*d_exp*(1+d_exp) > (2*d_exp+1)*c
    assert c*(cap/lower_odds(xc)).log() > 11
    assert 0 < entropy(xc) < h(-rho.log())
    cells = 32768
    total = A(0)
    for j in range(cells):
        lo = xc + (8-xc)*j/cells
        hi = xc + (8-xc)*(j+1)/cells
        x = lo.union(hi)
        assert 0 < lower_odds(hi)
        gain = (3*r*entropy(hi)-d(x))/slope(x)
        assert gain > A("0.0095")+A("1.35")*(hi-xc), (j, str(gain))
        total += (8-xc)/(cells*gain)
    arrival = r*total.exp()
    assert arrival < 68 and xc/68 > A("0.0336")
    assert 8+d(A(8))/slope(A(8)) < A("6.26")
    # Stay above the linear solution starting on each next interval.
    for j in range(8*16, 20*16):
        t = A(j)/16
        loss = t+d(t)/slope(t)
        assert 0 < loss < t
        arrival *= (t+1/A(16)-loss)/(t-loss)
    last = 20+d(A(20))/slope(A(20))
    assert arrival < 436 and last < A("5.21")
    assert (20-A("5.21"))/436 > A("0.0336")
    return {"cells": cells, "intercept": "0.0095", "slope": "1.35",
            "reach_8": 68, "reach_20": 436, "step": "1/16",
            "last_loss": "5.21", "linear_gap": "0.0336"}


def large_boxes():
    # S is a physical multiple of the initial side. Time t approx S/r.
    s = A(100000)
    b = A("0.0336") * s/r
    assert b > 1942
    # A factor of two in the spatial changes, applied one direction at a time.
    cost = (2/(r-1))**3
    assert r*7/12 > 1 and 3*r/5 > 1
    assert 2*(s/r+1) < 120000
    assert cost*(cost*(-xc/r).exp()).exp() < 32
    assert (cost*A(-1941).exp()).expm1() < A(-1937).exp()
    assert 4900*A(-1937).exp() < A(-1928).exp()
    assert A(1928)/(s/r+1) > A(1)/30
    return {"large_multiple": 100000, "terminal_exponent": 1928,
            "uniform_floor_times_seed_side": "1/30"}


def cubes():
    q = A("1.755")
    assert r < q < 2
    coef = h(x0/q)/(4*q**3)
    assert g(x0, q)+(16-q**4)*coef > A("0.0655439")
    assert (g(x0, q)+(64**4-q**4)*coef)/64**4 > A("0.0046367")
    return {"purity": "0.9369", "two_cube_cost": "0.0655439",
            "one_cube_bulk_excess": "0.0046367", "integration_ratio": "1.755"}


def information():
    root = A("0.9369")**(A(1)/4)
    assert A("-0.015").exp()-A("0.001") > root
    limit = (A("-0.08").exp()-A("0.001"))**(-2)-1
    assert (1+limit**2)**(-2) > A("0.9369")
    return {"L1_error": "0.000001", "I_n": "0.03", "I_half": "0.16"}


if __name__ == "__main__":
    print(json.dumps({"scope": "Scalar comparisons only. No Wilson smallness assertion.",
                      "bits": ctx.prec, "initial": early(), "spatial": fold(),
                      "cuts": information(), "growth": late(), "propagation": large_boxes(), "thresholds": cubes()},
                     indent=2, sort_keys=True, allow_nan=False))
