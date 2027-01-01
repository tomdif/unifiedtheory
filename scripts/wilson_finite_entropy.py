"""Interval bounds for the integer induction in WILSON_FINITE_ENTROPY.md.

All constants here are exact integers or decimal rationals enclosed by
160-bit Arb balls. This does not estimate the input Wilson purity.
"""
import json
from fractions import Fraction
from flint import arb as A, ctx

if not __debug__:
    raise RuntimeError("Use the regular interpreter to check inequalities")
ctx.prec = 160

# n_min, purity, increment, x0, loss, start of the infinite tail, cells
ROWS = [
    (4, ".999", 2, "15.1", "14.6", "15.1", 0),
    (5, ".998", 2, "13.8", "12.8", "13.8", 0),
    (8, ".995", 2, "11.95", "9.95", "11.95", 0),
    (10, ".99", 2, "10.57", "9", "10.57", 0),
    (25, ".98", 2, "9.16", "8.5", "11", 128),
    (50, ".97", 2, "8.29", "7.5", "12", 256),
    (100, ".96", 2, "7.74", "7.2", "16", 1024),
    (1000, ".95", 2, "7.27", "6.92", "16", 4096),
    (3500, ".94", 7, "6.885", "6.81", "16", 8192),
    (35000, ".938", 7, "6.817", "6.805", "16", 32768),
]


def y(x):
    return (-x).exp().log1p()


def v(x):
    return 1/(1+x.exp())


def h(x):
    return y(x)+x*v(x)


def certify(n, purity, step, start, loss, split, cells):
    r = A(7)/4 if step == 7 else A(2)
    eps = A(step)/(2*n)
    cap = 1+eps
    diff = (9 if n == 4 else 8)*eps
    x0, ell, end = A(start), A(loss), A(split)
    assert 0 < diff < ell < x0 and x0-diff > 6
    assert cap < r and (y(x0)-2*y(x0/2)).exp() < A(purity)
    # Uniform control of the three intermediate shapes including the first step.
    for b in (A(2), r):
        z = (1-1/b)
        assert x0*z > 1
        lo = 1/(1+(-x0/b).exp())-(-z*x0).exp()
        hi = b+(1+x0)*(diff-z*x0).exp()
        assert diff*lo > (cap**3-1)*hi
        if step == 7:
            assert 2*cap/r < A("1.15")
            assert 2*(A("1.15")*b/(b-1))**3*(-ell/b).exp() < 1
    # For x below the split, compare derivative to the initial slope.
    if cells:
        assert end > x0
        for i in range(cells):
            left = x0+(end-x0)*i/cells
            right = x0+(end-x0)*(i+1)/cells
            x = left.union(right)
            scaled = (3*r*y(x/r)-cap*x*v(cap*x/r)
                      +4*cap*(h(x-diff)-y(x)))
            assert scaled+(x-ell)*(v(x/r)-v(x)) < 0, (n, i)
    else:
        assert start == split
    # On the half-line keep the shifted slope, with delta*(x-ell)
    # at most eps*(x0-ell). Each exponential majorant decreases.
    z = 1-cap/r
    assert z*end > 1
    tail = (3*r*(1+(-end/r).exp())
            +4*(1+end)*diff.exp()*((-end).exp()+(-z*end).exp())
            +(x0-ell)*(ell*eps/r).expm1())
    assert tail < ell, (n, str(tail))
    rate = (Fraction(start)-Fraction(loss))/2
    return {"n_min": n, "purity": "0"+purity, "step": step, "x0": start,
            "loss": loss, "tail_from": split, "cells": cells,
            "gap_times_n": str(rate)}


def cube_check(x0, n, d2, bulk):
    r = A(7)/4
    cap = 1+A(7)/(r*n)
    g = r*y(x0/r)-y(x0)
    slope = h(x0/r)/(r**3*(1+cap)*(1+cap**2))
    assert g-r**4*slope < 0
    for k, bound in [(2, d2), (64, bulk*64**4)]:
        assert k-A(7)/n > r
        cost = k**4*slope+(1-A(7)/(k*n))**(-4)*(g-r**4*slope)
        assert cost > bound
    # For k=2, also reach the half period before the first aligned side.
    assert 2*y(A("6.78")/2)-y(A("6.78")) > d2
    assert 2/r < A("1.15")
    assert (A("2.3")**3*A("-3.39").exp()).expm1() < A("-0.0375").exp()


if __name__ == "__main__":
    cube_check(A("6.885"), 4000, A(".0620968"), A(".00441775"))
    cube_check(A("6.817"), 40000, A(".0643217"), A(".00455974"))
    print(json.dumps({"bits": ctx.prec, "rows": [certify(*row) for row in ROWS],
                      "scope": "Conditional induction. No Wilson partition evaluated."},
                     sort_keys=True, indent=2, allow_nan=False))
