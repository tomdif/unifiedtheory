#!/usr/bin/env python3
"""Check the closed Villain comparison on small four-dimensional tori."""

from fractions import Fraction as F
from itertools import product
from math import prod

import mpmath as mp
import json
import sympy as sp


def check_flat_lift(sides):
    """Integer seams and the action split, in units of 2 pi."""
    sites = list(product(*(range(length) for length in sides)))
    winding = (2, -1, 3, -2)
    angles = {x: F((j**2 + 5*j) % 17, 17) for j, x in enumerate(sites)}
    lift = {x: (11*j**2 + 7*j) % 23 for j, x in enumerate(sites)}

    def plus(x, i):
        y = list(x)
        y[i] = (x[i]+1) % sides[i]
        return tuple(y)

    def link(x, i):
        return lift[plus(x, i)]-lift[x]+winding[i]*(x[i] == sides[i]-1)

    def potential(x):
        return angles[x]+lift[x]-sum(F(w*j, n) for w, j, n in zip(winding, x, sides))

    raw, periodic = F(0), F(0)
    for x in sites:
        for i in range(4):
            z = plus(x, i)
            for j in range(i):
                assert link(x, i)+link(z, j) == link(x, j)+link(plus(x, j), i)
            edge = angles[z]-angles[x]+link(x, i)
            gradient = potential(z)-potential(x)
            assert edge == gradient+F(winding[i], sides[i])
            raw += edge**2
            periodic += gradient**2
    harmonic = len(sites)*sum(F(w, n)**2 for w, n in zip(winding, sides))
    assert raw == periodic+harmonic
    return {"sites": len(sites), "closed_squares": 6*len(sites),
            "winding": list(winding), "harmonic_squared_norm": str(harmonic)}


def check_nonzero_curl():
    """Test the Hodge estimate in (13) on a periodic two-tick cell complex."""
    size = 16
    incidence = sp.zeros(4*size, size)
    for x in range(size):
        for i in range(4):
            incidence[4*x+i, x] = -1
            incidence[4*x+i, x ^ (1 << i)] = 1
    pinned = incidence[:, 1:]
    solve = (pinned.T*pinned).inv()*pinned.T

    def curl(v):
        return sp.Matrix([
            v[4*x+i]+v[4*(x ^ (1 << i))+j]-v[4*(x ^ (1 << j))+i]-v[4*x+j]
            for x in range(size) for i in range(4) for j in range(i)])

    ratios = []
    for seed in (1, 4, 9):
        field = sp.Matrix([(seed*j**2+7*j+seed) % 13-6 for j in range(size*4)])
        harmonic = [sum(field[4*x+i] for x in range(size))/size for i in range(4)]
        residual = field - pinned*solve*field - sp.Matrix(harmonic*size)
        assert incidence.T*residual == sp.zeros(size, 1)
        assert all(sum(residual[4*x+i] for x in range(size)) == 0 for i in range(4))
        assert curl(field) == curl(residual)
        ratio = curl(field).dot(curl(field))/residual.dot(residual)
        assert 0 < ratio <= 24
        ratios.append(str(ratio))
    return {"exact_curl_norm_ratios": ratios, "upper_bound": 24}


def theta(z):
    # Direct sum. No reciprocal transformation in the normalization check.
    limit = int(mp.ceil(mp.sqrt(130/z)))
    return 1+2*mp.fsum(mp.exp(-z*n*n) for n in range(1, limit+1))


def eigenvalues(sides):
    factors = [[4*mp.sin(mp.pi*n/size)**2 for n in range(size)] for size in sides]
    for terms in product(*factors):
        eigen = sum(terms)
        if eigen:
            yield eigen


def finite_factorization(sides):
    volume = prod(sides)
    logdet = mp.fsum(mp.log(eigen) for eigen in eigenvalues(sides))
    tests = 0
    for b in (mp.mpf("0.013"), mp.mpf("0.19"), mp.mpf("2.7")):
        winding = [mp.log(theta(2*mp.pi**2*b*volume/n**2)) for n in sides]
        direct = (mp.log(2*mp.pi*b*volume)-logdet)/2+sum(winding)
        for i, length in enumerate(sides):
            spatial = sides[:i]+sides[i+1:]
            modes = [2*mp.asinh(mp.sqrt(eigen)/2) for eigen in eigenvalues(spatial)]
            determinant = 2*mp.log(length)+2*mp.fsum(
                mp.log(2*mp.sinh(length*omega/2)) for omega in modes)
            assert abs(determinant-logdet) < mp.mpf("1e-33")
            rotor = mp.log(theta(length/(2*b*prod(spatial))))
            factored = rotor+sum(winding)-winding[i]-mp.fsum(
                length*omega/2+mp.log1p(-mp.exp(-length*omega)) for omega in modes)
            assert abs(factored-direct) < mp.mpf("1e-33")
            tests += 1
    return {"sides": list(sides), "all_axis_comparisons": tests, "absolute_tolerance": "1e-33"}


def physical_cube():
    def heat(t):
        return mp.exp(-2*t)*mp.besseli(0, 2*t)

    integral = mp.quad(lambda t: (mp.exp(-t)-heat(t)**4)/t,
                       [0, 1, 4, 16, 64, mp.inf])
    # Split the three-dimensional Epstein sum at heat parameter 1.
    def small_tail(t):
        th = 1+2*mp.fsum(mp.exp(-mp.pi*t*n*n) for n in range(1, 6))
        return (t+t**(-mp.mpf("1.5")))*(th**3-1)

    c = mp.mpf("0.75")+mp.quad(small_tail, [1, 2, 4, 8, 16, 64])/2
    assert abs(c-mp.mpf("0.83753691069608")) < mp.mpf("1e-13")
    samples = []
    error = mp.inf
    for size in (4, 8, 16, 32):
        spectrum = eigenvalues((size,)*3)
        total = mp.fsum(2*mp.asinh(mp.sqrt(x)/2) for x in spectrum)
        discrete = size*(size**3*integral-total)/2
        assert abs(discrete-c) < error
        error = abs(discrete-c)
        samples.append({"ticks_per_side": size, "vacuum": mp.nstr(discrete, 14)})
    assert error < mp.mpf("0.01")
    return {"bulk_integral": mp.nstr(integral, 16), "vacuum_limit": mp.nstr(c, 16),
            "dyadic_limit": mp.nstr(15*c/16, 16), "mesh_samples": samples}


def check_constants():
    # Spherical integral of the product of the three squared coordinates.
    angular = 2*mp.gamma(mp.mpf("1.5"))**3/mp.gamma(mp.mpf("4.5"))
    linear = angular/(2*(2*mp.pi)**3*10)
    assert abs(linear*4200*mp.pi**2-1) < mp.mpf("1e-35")
    p1 = mp.zeta(4)/mp.pi**2
    assert abs(p1-mp.pi**2/90) < mp.mpf("1e-35")
    return {"linear_band_coefficient_times_stiffness": "1/(4200*pi^2)",
            "one_period_pressure_coefficient": "pi^2/90",
            "two_cut_information_coefficient": "pi^2/1440"}


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run without -O so that assertions are checked.")
    mp.mp.dps = 42
    shape = (3, 4, 5, 6)
    print(json.dumps({
        "scope": "Closed Villain scalar comparison. This is not a Wilson mass estimate.",
        "integer_lift": check_flat_lift(shape),
        "positive_variant": check_nonzero_curl(),
        "transfer": finite_factorization(shape),
        "vacuum": physical_cube(),
        "constants": check_constants(),
    }, indent=2))
