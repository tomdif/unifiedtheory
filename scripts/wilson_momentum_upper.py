"""Replay finite checks for WILSON_MOMENTUM_UPPER.md. No interacting mass claim."""
import cmath
from fractions import Fraction as Q
from itertools import product
import json
import math

import sympy as sp

if not __debug__:
    raise RuntimeError("Run without -O to check all inequalities")


def shape(a):
    return math.asinh(math.sin(math.pi*a))/math.pi


def strips():
    count = 0
    for n in (1024, 8192, 131072):
        for b in (2, 7, 16):
            width = n - 4*b
            for alpha in (0.125, 0.25, 0.375, 0.5):
                T = alpha*n
                h0 = width*shape((T-3*b)/width)
                for i, j in product(range(-4, 5), repeat=2):
                    x = i*b/4 + 1j*(h0-1)*j/4
                    mags = []
                    for sign in (-1, 1):
                        z = (T + sign*x)/2
                        transformed = cmath.log(cmath.tan(math.pi*(z-b)/width))
                        ratio = math.sinh(math.pi*abs(x.imag)/width)
                        ratio /= math.sin(math.pi*(T+sign*x.real-2*b)/width)
                        assert abs(abs(transformed.imag) - math.atan(ratio)) < 1.e-12
                        mags.append(abs(transformed.imag))
                    assert math.pi/2 - sum(mags) > 1/n
                    count += 1
    return count


def rate():
    table = []
    for ratio in (0, 0.125, 0.5, 0.75, 0.9, 0.99, 0.999):
        a = math.acos(math.sqrt(2)*ratio/math.sqrt(1+ratio**2))/math.pi
        phi = shape(a)-a*ratio
        assert phi > 0
        assert abs(math.cos(math.pi*a)/math.hypot(1, math.sin(math.pi*a))-ratio) < 1.e-12
        assert all(shape(j/8192)-j/8192*ratio <= phi+1.e-13 for j in range(4097))
        table.append([ratio, round(a, 12), round(phi, 12)])
    return table


def tick_cover():
    checked = 0
    for t, x in product(range(-64, 65), repeat=2):
        a, e = divmod(t+x, 2)
        b = a-x
        assert (a+b+e, a-b) == (t, x)
        checked += 1
    return checked


def characters():
    # Integer displacements near zero must include both parities at the cutoff.
    checked = 0
    for side in (32, 64, 128, 256):
        for width in (4, 8, 16):
            for k in range(-side//2, side//2):
                if not k:
                    continue
                phase = 2*math.pi*k/side
                avg = sum(cmath.exp(1j*j*phase) for j in range(width))/width
                assert abs(avg) <= math.pi/(width*abs(phase)) + 1.e-12
                checked += 1
    # The maximal lattice frequency aliases to a constant on even ticks.
    assert sum((-1)**j for j in range(16)) == 0
    assert sum((-1)**(2*j) for j in range(16)) == 16
    return checked


def multiplier():
    # Independently sum the two clock powers in the per-character bound.
    checked = 0
    for H, extra, i in product(range(2, 10), range(2, 23), range(0, 19)):
        d = H+2
        beta = Q(2*d+1, 2*d+3)
        P = 2*d+2+extra
        u = Q(i, 18)

        def weight(t):
            return u**(t-H)+u**(P-H-t)

        actual = weight(d)-(1+beta)*weight(d+1)+beta*weight(d+2)
        lower = (1-beta)*u**(d-H)*(1-u)*(1-u**extra)
        assert actual >= lower >= 0
        assert actual == u**(d-H)*(1-u)*((1-beta*u)-u**extra*(u-beta))
        checked += 1
    return checked


def gapless():
    # The radial density on the Euclidean unit ball is 2r.
    r, v, h = sp.symbols("r v h", positive=True)
    assert sp.integrate(2*r, (r, 0, v)) == v**2
    assert sp.integrate(sp.diff((2*r)**3, r)/r, (r, 0, v)) == 12*v**2
    # For k=4 this rational part of the exact score drops only terms
    # exponentially small in 1/h. Here h=1/q.
    rational = sum((-1)**j*math.comb(4, j)*2*h**2/(1+2*j*h)**2 for j in range(5))/16
    lead = sp.cancel(rational/h**6).subs(h, 0)
    assert lead == 2*math.factorial(5)
    return {"fourth_score_leading_coefficient": int(lead), "mass_exponent": 2}


if __name__ == "__main__":
    print(json.dumps({
        "strip_samples": strips(), "tick_placements": tick_cover(),
        "geometric_sums": characters(), "rational_multipliers": multiplier(),
        "ratio_maximizer_rate_for_unit_momentum": rate(), "gapless_control": gapless(),
        "scope": "Finite formula checks. Analytic Wilson estimates and the remaining infrared problem are outside this replay."
    }, sort_keys=True, indent=2))
