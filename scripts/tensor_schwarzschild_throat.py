"""Checks for the proper-time throat, its curvature bound, and singlet packets."""

from functools import cache
from itertools import product
from math import comb

import numpy as np
import sympy as sp
from scipy.linalg import eigh_tridiagonal
from scipy.optimize import brentq
from scipy.sparse import diags
from scipy.sparse.linalg import expm_multiply


def check_constraint():
    radius, delta, k = sp.symbols("r delta k", positive=True)
    mass = sp.symbols("M", positive=True)
    phase = delta*k/(3*radius)
    profile = 18*radius**2*(1-sp.cos(phase))/delta**2
    angular = profile + radius*sp.diff(profile, radius)
    radial = sp.diff(profile, k)/2
    assert sp.simplify(radial + radius*sp.diff(radial, radius)
                       - sp.diff(angular, k)/2) == 0
    assert sp.simplify(sp.diff(radial, k) - sp.cos(phase)) == 0
    delta_area = delta**2/36
    speed_squared = (2*mass/radius-1)*(1-delta_area*(2*mass-radius)/radius**3)
    turning_mass = (radius + radius**3/delta_area)/2
    acceleration = (sp.diff(speed_squared, radius)/2).subs(mass, turning_mass)
    assert sp.simplify(acceleration/radius - 1/(2*radius**2)
                       - 3/(2*delta_area)) == 0


def check_curvature():
    z, u, t, v = sp.symbols("z u t v")
    # z = r_min/r and u = Delta/r_min**2. Components carry a factor Delta.
    b = 1 + u*z**2 - (1+u)*z**3
    g = (1+u)*z**3
    h = u*z**2-g
    radial_b = -z*sp.diff(b, z)
    components = [-g*b+g*radial_b/4, g*b/2, (g*b+h*radial_b)/2,
                  u*z**2*(1-b)+g*b]
    curvature = sp.expand(4*sum(mult*c**2 for mult, c in
                                zip([1, 2, 2, 1], components)))
    peak = (u**4+8*u**3+46*u**2+72*u+81)/4
    assert sp.expand(curvature.subs(z, 1)-peak) == 0
    quotient, remainder = sp.div(peak-curvature, 1-z, z)
    assert remainder == 0
    quotient = sp.Poly(quotient, z, u)
    degree_z, degree_u = quotient.degree(z), quotient.degree(u)
    # Certify positivity on [0,1]^2 by a rational change of variables.
    positive_poly = sp.Poly(sum(c*t**i*(1+t)**(degree_z-i)
                                *v**j*(1+v)**(degree_u-j)
                                for (i, j), c in quotient.terms()), t, v)
    assert (degree_z, degree_u) == (11, 4)
    assert len(positive_poly.terms()) == 60
    assert min(positive_poly.coeffs()) == sp.Rational(81, 4)
    assert peak.subs(u, 1) == 52
    print("curvature maximum at the throat certified by 60 positive coefficients")


def check_flat_vacuum_completion():
    r, mass, delta = sp.symbols("r M Delta", positive=True)
    seed = 1-2*mass/r
    lam2 = delta/(r**2+delta)
    cf = 1-lam2
    radial = sp.factor(cf+lam2*seed)
    assert sp.cancel(radial.subs(mass, 0)) == 1
    assert sp.factor(radial.subs(mass, (r+r**3/delta)/2)) == 0
    assert sp.simplify(radial.subs(r, 2*mass)-4*mass**2/(4*mass**2+delta)) == 0
    ricci = (2*(1-radial)/r**2
             -sp.diff(radial, r)*(sp.diff(seed, r)/2+2*seed/r))
    leading = sp.diff(ricci, delta).subs(delta, 0)
    assert sp.factor(leading+8*mass/r**5-18*mass**2/r**6) == 0
    refined_volume = (r**2+delta)**sp.Rational(3,2)-delta**sp.Rational(3,2)
    assert sp.simplify(3*sp.sqrt(delta)/sp.diff(refined_volume, r)-sp.sqrt(lam2)/r) == 0

    z, u = sp.symbols("z u")
    den = 1+u*z**2
    top = den-(1+u)*z**3
    g = (1+u)*z**3
    h = u*z**2-g
    derivative = -z*(sp.diff(top, z)*den-top*sp.diff(den, z))
    # These are Delta times the sectional curvatures, times den**2.
    a = -g*top*den+g*derivative/4
    c = g*top*den/2
    d = (g*top*den+h*derivative)/2
    e = (u*z**2*(den-top)+g*top)*den
    numerator = sp.expand(4*(a**2+2*c**2+2*d**2+e**2))
    peak_top = 17*u**4+40*u**3+46*u**2+72*u+81
    peak_den = 4*(1+u)**2
    quotient, remainder = sp.div(peak_top*den**4-peak_den*numerator, 1-z, z)
    assert remainder == 0
    quotient = sp.Poly(quotient, z, u)
    nz, nu = quotient.degree(z), quotient.degree(u)
    # Coefficients after z=t/(1+t), u=w/(1+w) and clearing denominators.
    coefficients = [sum(c*comb(nz-i, k-i)*comb(nu-j, l-j)
                        for (i, j), c in quotient.terms() if i <= k and j <= l)
                    for k in range(nz+1) for l in range(nu+1)]
    assert (nz, nu, min(coefficients)) == (15, 8, 81)
    assert sp.expand(81*peak_den/4-peak_top-u*(-17*u**3-40*u**2+35*u+90)) == 0
    print("flat vacuum, horizon temperature factor and sharp uniform curvature cap verified")


def check_coordinate_curvature():
    """Contract the coordinate Riemann tensor at two regular points independently."""
    time, r, theta, phi = coords = sp.symbols("t r theta phi")
    seed = 1-4/r
    b = 1-4/(r*(r**2+1))
    metric = [-seed, 1/(seed*b), r**2, r**2*sp.sin(theta)**2]

    @cache
    def connection(i, j, k):
        numerator = ((sp.diff(metric[i], coords[j]) if i == k else 0)
                     +(sp.diff(metric[i], coords[k]) if i == j else 0)
                     -(sp.diff(metric[j], coords[i]) if j == k else 0))
        return sp.cancel(numerator/(2*metric[i]))

    for radius in [2, 5]:
        point = {r: radius, theta: sp.pi/2}
        diag = [entry.subs(point) for entry in metric]
        gamma = {idx: connection(*idx).subs(point) for idx in product(range(4), repeat=3)}
        scalar = squared = 0
        for a, j, k, l in product(range(4), repeat=4):
            deriv = (sp.diff(connection(a, l, j), coords[k])
                     -sp.diff(connection(a, k, j), coords[l])).subs(point)
            mixed = deriv+sum(gamma[a,k,h]*gamma[h,l,j]-gamma[a,l,h]*gamma[h,k,j]
                              for h in range(4))
            squared += mixed**2*diag[a]/(diag[j]*diag[k]*diag[l])
            if a == k and j == l:
                scalar += mixed/diag[j]
        rb = sp.diff(b, r)
        rf = sp.diff(seed, r)
        sections = [b*sp.diff(rf, r)/2+rb*rf/4, b*rf/(2*r),
                    sp.diff(seed*b, r)/(2*r), (1-seed*b)/r**2]
        predicted = 4*sum(mult*section**2 for mult, section in zip([1, 2, 2, 1], sections))
        assert squared == predicted.subs(point)
        assert scalar == (2*(1-b)/r**2-rb*(rf/2+2*seed/r)).subs(point)


def check_exterior_trace():
    r, mass, delta = sp.symbols("r M Delta", positive=True)
    x, trace_coefficient = sp.symbols("x a", real=True)
    seed = 1-2*mass/r
    correction = -2*mass/(3*r**3)
    trace = -8*mass/r**5+18*mass**2/r**6
    trace -= 2*seed*sp.diff(correction, r, 2)
    trace -= (3*sp.diff(seed, r)+4*seed/r)*sp.diff(correction, r)
    assert sp.factor(trace+10*mass**2/r**6) == 0
    compatibility = sp.integrate(sp.sqrt(1-x)*(-8*x/4+(18-trace_coefficient)*x**2/8),
                                 (x, 0, 1))
    assert sp.solve(compatibility, trace_coefficient) == [-10]
    temp = sp.exp(delta*correction.subs(r, 2*mass))/sp.sqrt(1+delta/(4*mass**2))
    assert sp.diff(temp, delta).subs(delta, 0) == -sp.Rational(5, 24)/mass**2
    print("regular exterior lapse, anomaly normalization and temperature shift verified")


def singlet_mesh(size, step, *, flat_vacuum):
    labels = np.arange(1, 100)
    root = brentq(lambda gamma: (labels+1) @ np.exp(
        -np.pi*gamma*np.sqrt(labels*(labels+2)))-1, .25, .5, xtol=1e-15)
    pair = 2*np.pi*root*np.sqrt([3., 8.])
    areas = np.zeros(size)
    delta_area = step**2/36
    for n in range(1, size):
        target_r2 = ((step*n+delta_area**1.5)**(2/3)-delta_area
                     if flat_vacuum else (step*n)**(2/3))
        target = np.pi*target_r2
        # One candidate per number of spin-one pairs, retaining increasing area.
        limit = max(target, areas[n-1])+pair[0]
        ones = np.arange(int(limit/pair[1])+1)
        halves = np.maximum(0, np.rint((target-ones*pair[1])/pair[0]))
        strict_min = np.floor((areas[n-1]-ones*pair[1])/pair[0])+1
        values = np.maximum(halves, strict_min)*pair[0]+ones*pair[1]
        values = values[values > areas[n-1]+1e-12]
        areas[n] = values[np.argmin(abs(values-target))]
    return np.sqrt(areas/np.pi)


def check_quantum_turn(*, flat_vacuum):
    step = 4.5
    rate = 9/(2*step)
    time = .45
    target_factor = 1+4*rate**2*time**2
    errors = []
    for center in [48, 96, 192, 384]:
        n = np.arange(4*center+2)
        r = singlet_mesh(len(n), step, flat_vacuum=flat_vacuum)
        assert np.all(np.diff(r) > 0)
        indices = np.arange(center, 3*center)
        assert max(abs((r[indices+1]**3-r[indices]**3)/step-1)) < .35
        edges = (rate*r[1:]**3/step if flat_vacuum else rate*n[1:])
        next_edge = (rate*r[-1]**3/step+rate if flat_vacuum else rate*len(n))
        diagonal = np.r_[0, edges]+np.r_[edges, next_edge]+r/2
        hops = -edges
        operator = diags((hops, diagonal, hops), (-1, 0, 1), format="csr")
        packet = (-1.)**n*np.exp(-(n-center)**2/(4*center))
        packet /= np.linalg.norm(packet)
        energy = np.vdot(packet, operator@packet).real
        np.testing.assert_allclose(energy/(4*rate*center), 1, atol=.04)
        out = expm_multiply((-1j*time)*operator, packet)
        np.testing.assert_allclose(np.linalg.norm(out), 1, atol=2e-10, rtol=0)
        probability = abs(out)**2
        measured = probability @ r**3/(step*center)
        spread = np.sqrt(probability @ (r**3/(step*center)-target_factor)**2)
        errors.append(spread)
        assert abs(measured-target_factor) < .09
        assert probability[-8:].sum() < 1e-10
        print(f"center {center:3d}, scaled outgoing volume {measured:.6f}, "
              f"rms distance from limiting branch {spread:.6f}")
    assert errors[-1] < .45*errors[0]

    # The potential-free operator is multiplication by rate*x in the Laguerre basis.
    nodes, vectors = eigh_tridiagonal(rate*(2*np.arange(64)+1), -rate*np.arange(1, 64))
    for order in range(1, 9):
        moment = float(sp.factorial(order))*rate**order
        np.testing.assert_allclose(vectors[0]**2 @ nodes**order, moment, rtol=2e-12)


def check_commutator():
    cutoff = 12
    n = sp.diag(*range(cutoff))
    kin = sp.diag(*(2*j+1 for j in range(cutoff)))
    for j in range(cutoff-1):
        kin[j, j+1] = kin[j+1, j] = -(j+1)
    first = kin*n-n*kin
    residual = first*kin-kin*first-2*kin
    assert residual[:, :-1] == sp.zeros(cutoff, cutoff-1)


if __name__ == "__main__":
    check_constraint()
    check_curvature()
    check_flat_vacuum_completion()
    check_coordinate_curvature()
    check_exterior_trace()
    check_commutator()
    for flat_vacuum in [False, True]:
        print("singlet volume evolution, flat vacuum =", flat_vacuum)
        check_quantum_turn(flat_vacuum=flat_vacuum)
