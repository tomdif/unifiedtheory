"""Uniform interacting shear test for the cubic Weyl band. Integer integral enclosures."""

from fractions import Fraction
from math import ceil, factorial, floor, isqrt, pi

import numpy as np
from scipy.integrate import quad
from scipy.optimize import brentq


def band_integrals(size):
    k = (np.arange(size)+.5)*(pi/(2*size))
    p = np.stack(np.broadcast_arrays(*(np.sin(t) for t in np.ix_(k, k, k))), axis=-1)
    c = np.sqrt(1-p*p)
    r = np.linalg.norm(p, axis=-1)
    result = []
    diagonal = np.diag([1., 1., -2.])/np.sqrt(6.)
    shear = np.array([[0., 1., 0.], [1., 0., 0.], [0., 0., 0.]])/np.sqrt(2.)
    for s in (diagonal, shear):
        b = c * ((c*p) @ s)
        parallel = np.sum(p*b, axis=-1)/r
        transverse = np.sum(np.cross(p, b)**2, axis=-1)/r**3
        # A single off-diagonal shear reverses under an axis reflection.
        cubic = (-3*parallel*transverse/r).mean() if s is diagonal else 0.
        result.append((transverse.mean(), cubic))
    return result


def sine_square_bounds(i, n, unit):
    if i == n:
        return unit, unit
    # Classical rational bounds 333/106 < pi < 355/113. On the interior
    # each argument stays below pi/2 for the grid used here.
    low = Fraction(333, 106)*i/(2*n)
    high = Fraction(355, 113)*i/(2*n)
    def partial(t, terms):
        return sum((-1)**j*t**(2*j+1)/factorial(2*j+1) for j in range(terms))
    lo = unit*partial(low, 6)**2
    hi = unit*partial(high, 5)**2
    return lo.numerator//lo.denominator, min(unit, -(-hi.numerator//hi.denominator))


def certified_integrals(n=96):
    # Each nonnegative factor is bounded separately on each grid box.
    d, scale = 1024, 8192
    grid = [sine_square_bounds(i, n, d) for i in range(n+1)]
    low = np.array([v[0] for v in grid[:-1]], dtype=np.int64)
    high = np.array([v[1] for v in grid[1:]], dtype=np.int64)
    roots = np.array([isqrt(i*d) for i in range(3*d+1)], dtype=np.int64)
    y, z = low[:, None], low[None, :]
    Y, Z = high[:, None], high[None, :]
    totals = np.zeros((2, 2), dtype=np.int64)
    for x, X in zip(low, high):
        s, S = x+y+z, X+Y+Z
        denominator_lo = np.maximum(1, 2*d**2*s*roots[s])
        denominator_hi = 2*d**2*S*(roots[S]+1)
        dg_lo = x*y*(2*d-X-Y)**2 + x*z*(d-X)**2 + y*z*(d-Y)**2
        dg_hi = X*Y*(2*d-x-y)**2 + X*Z*(d-x)**2 + Y*Z*(d-y)**2
        diff_lo = np.maximum(0, np.maximum(x-Y, y-X))
        diff_hi = np.maximum(abs(x-Y), abs(y-X))
        of_lo = (d-X)*(d-Y)*(diff_lo**2+z*(x+y))
        of_hi = (d-x)*(d-y)*(diff_hi**2+Z*(X+Y))
        for row, (lo, hi) in enumerate(((dg_lo, dg_hi), (of_lo, of_hi))):
            lower = scale*lo//denominator_hi
            upper = (scale*hi+denominator_lo-1)//denominator_lo
            # The bound chi <= |d(k)| also handles the cell containing zero.
            radial_upper = (scale*(roots[S]+1)+d-1)//d
            upper = np.where(s == 0, radial_upper, np.minimum(upper, radial_upper))
            totals[row] += [lower.sum(), upper.sum()]
    assert totals[0, 0] > totals[1, 1]
    return totals/(n**3*scale)


def filtered_spin_contact():
    # Independent angular integrals of the exact band, including the terms
    # which determine whether the static susceptibility can become critical.
    nodes, weights = np.polynomial.legendre.leggauss(32)
    phi = np.arange(48)*2*pi/48
    transverse = np.sqrt(1-nodes[:, None]**2)
    angles = np.stack(np.broadcast_arrays(transverse*np.cos(phi), transverse*np.sin(phi),
                                         nodes[:, None]), axis=-1)
    uniaxial = np.diag([1, 1, -2])/np.sqrt(6.)
    b = angles @ uniaxial
    proj, total = np.sum(angles*b, axis=-1), np.sum(b*b, axis=-1)
    average = lambda x: weights @ x.mean(axis=1)/2
    derivatives = [average(total-proj**2), average(-3*proj*(total-proj**2)),
                   average(-3*total**2+18*proj**2*total-15*proj**4)]
    np.testing.assert_allclose(derivatives, [1/5, -6*np.trace(uniaxial**3)/35, 2/35],
                               atol=3e-15)
    c = brentq(lambda c: quad(lambda u: u*(1-c*u)**3, 0, 1)[0], 1., 3.)
    f = lambda p: 1-c*p*p
    # Radial measure p³dp in these units, with the common 1/(2π²) omitted.
    moment = lambda power: quad(lambda p: p**3*f(p)**power, 0, 1)[0]
    g = .15
    j = 2*g*g*moment(2)/5
    quartic = j/16-g**4*moment(4)/420
    assert abs(moment(3)) < 1e-14 and quartic > 0
    # Stable rationalized differences avoid subtracting the vacuum energy.
    radial, radial_weights = (nodes+1)/2, weights/2
    def energy(radius):
        t = g*radius*f(radial)
        eps = 2*t[:, None, None]*proj + t[:, None, None]**2*total
        excess = np.sqrt(1+eps)-1
        band = np.sum(radial_weights*radial**3*(weights @ excess.mean(axis=2).T)/2)
        spin = j*radius**2/(2*(1+np.sqrt(1-radius**2)))
        return spin-band
    fourth = (energy(.04)+energy(-.04))/(2*.04**4)
    assert abs(fourth/quartic-1) < .003
    for radius in (.08, .3, .7, .95):
        assert energy(radius) > 0 and energy(-radius) > 0
    print(f"Shell reversal c={c:.8f}; critical quartic {quartic:.9g}, "
          f"full finite-amplitude estimate {fourth:.9g}")


if __name__ == "__main__":
    bounds = certified_integrals()
    values = band_integrals(64)
    for name, (lo, hi), (susceptibility, cubic) in zip(("diagonal", "shear"), bounds, values):
        assert lo < susceptibility < hi
        print(f"{name}: certified [{floor(lo*1e5)/1e5:.5f}, {ceil(hi*1e5)/1e5:.5f}], "
              f"quadrature {susceptibility:.7f}")
    print(f"Diagonal uniaxial |h| cubic derivative, numerical: {values[0][1]:.8f}")
    filtered_spin_contact()
