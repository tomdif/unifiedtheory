"""Response of the uniform critical quintet in the isotropic Weyl cone.

This is the quadratic tangent model with the p<1 cutoff on the stress
vertex, while both shifted particle momenta remain uncut. Speeds use the
bare cone's velocity. The energy bound below applies to uniform amplitudes.
"""

from math import prod

import numpy as np
import sympy as sp
from scipy.optimize import brentq
from scipy.special import roots_legendre


g = 0.15
c = brentq(lambda x: 1/4 - x/2 + 3*x*x/8 - x**3/10, 1, 2)


def moment(power):
    return 1/(power+1) - 2*c/(power+3) + c*c/(power+5)


i1, i3 = moment(1), moment(3)
j = 2*g*g*i3/5
temporal = 1/(2*j) + g*g*i1/20
stf = [sp.diag(1, -1, 0)/sp.sqrt(2),
       sp.Matrix([[0, 0, 1], [0, 0, 0], [1, 0, 0]])/sp.sqrt(2),
       sp.diag(-1, -1, 2)/sp.sqrt(6)]


def angular_coefficients():
    x, y, z = sp.symbols('x y z')
    direction = sp.Matrix([x, y, z])

    def mean(poly):
        value = 0
        for powers, coef in sp.Poly(poly, x, y, z).terms():
            if all(power % 2 == 0 for power in powers):
                value += (coef * prod(sp.factorial2(power-1) for power in powers)
                          / sp.factorial2(sum(powers)+1))
        return value

    for s, relative in zip(stf, (13, 4, 1)):
        vector = s*direction
        u, a, b = vector.dot(vector), direction.dot(vector), vector[2]
        assert mean(u-a*a) == sp.Rational(1, 5)
        curvature = (-3*(1-z*z)*u/2 + b*b + (3-5*z*z)*a*a/2)/4
        assert mean(curvature) == -sp.Rational(relative, 210)


def susceptibility(q, s, order=96):
    """Build the scalar spectral integral from two band projectors at ±q/2."""
    nodes, weights = roots_legendre(order)
    phi = 2*np.pi*np.arange(12)/12
    planar = np.sqrt(1-nodes[:, None]**2)
    direction = np.stack(np.broadcast_arrays(planar*np.cos(phi), planar*np.sin(phi),
                                             nodes[:, None]), axis=-1)
    vector = direction @ np.array(s, dtype=float)
    u = np.sum(vector**2, axis=-1).mean(axis=1)
    a2 = (np.sum(vector*direction, axis=-1)**2).mean(axis=1)
    b2 = (vector[..., 2]**2).mean(axis=1)
    # Split the radial quadrature where a shifted momentum can vanish.
    breaks = sorted({0., q/2, min(3*q, 1.), 1.})
    radial, radial_weights = [], []
    for left, right in zip(breaks, breaks[1:]):
        radial.extend((left+right)/2 + (right-left)*nodes/2)
        radial_weights.extend((right-left)*weights/2)
    p = np.array(radial)[:, None]
    plus = np.sqrt(p*p + q*q/4 + p*q*nodes)
    minus = np.sqrt(p*p + q*q/4 - p*q*nodes)
    transition = plus + minus
    interband = ((1 + (p*p-q*q/4)/(plus*minus))*u/2
                 - (p*p*a2 - q*q*b2/4)/(plus*minus))
    assert np.min(interband) > -1e-12
    measure = (p**4 * (1-c*p*p)**2 * np.array(radial_weights)[:, None]
               * weights[None, :]/2)
    numerator = measure * interband * 2*transition

    def response(omega):
        return np.sum(numerator/(transition**2-omega**2))

    return response


def spatial_poles():
    # At ω=v q below threshold, the region p≤2q contributes O(q⁴),
    # since its p⁴dp measure is divided by an energy ≥(1-v²)q.
    # For p>2q the angular kernel has a uniform even expansion in q/p
    # with remainder O((q/p)⁴); integrating p³(q/p)⁴ gives O(q⁴|log q|).
    # Thus the quadratic expansion controls roots as q→0 at fixed v<1.
    for s, helicity, relative in zip(stf, (2, 1, 0), (13, 4, 1)):
        stiffness = i1*relative/210
        speed = np.sqrt(g*g*stiffness/temporal)
        momenta = (.04, .02, .01, .005, .0025)
        measurements, static = [], []
        for q in momenta:
            chi = susceptibility(q, s)
            static.append((i3/5-chi(0))/q**2)
            def inverse(velocity):
                return (j*j-(q*velocity)**2)/(2*j) - g*g*chi(q*velocity)
            # The inverse decreases strictly with positive ω below threshold.
            # Bracketing gives one real pole with positive oscillator weight.
            assert inverse(0) > 0 and inverse(.9) < 0
            measurements.append(brentq(inverse, 0, .9, xtol=1e-14))
        assert abs(static[-1]/stiffness-1) < 0.0006
        assert abs(measurements[-1]/speed-1) < 0.0003
        print(f"helicity {helicity}: static q² coefficient {-static[-1]:.10g} "
              f"(limit {-stiffness:.10g}); ω/q {measurements[0]:.10g} to "
              f"{measurements[-1]:.10g} (limit {speed:.10g})")


def uniform_energy_bound():
    # For unit n and Frobenius-unit STF S let u=|Sn|², a=n·Sn,
    # d=u-a², F(t)=|n+tSn|. Then F''=d/F³. Its fourth derivative is
    # d[-3u+15(a+tu)²/F²]/F⁵, with 0≤(a+tu)²/F²≤u≤1. Since |f|≤1,
    # |t|=|g r f|≤g and F≥1-g. Taylor's remainder is bounded by
    # d t⁴/(2(1-g)⁵). The radial factor ∫p³ f³ vanishes for every S;
    # the angular identities ⟨a⟩=0 and ⟨d⟩=1/5 then fix the linear and
    # quadratic terms. The spin cost j(1−√(1−r²))/2≥j r²/4+j r⁴/16
    # cancels the sea curvature at criticality. ∫p³ f⁴≤I₃.
    assert 1 < c < 2 and abs(1/4-c/2+3*c*c/8-c**3/10) < 5e-14
    exact_g = sp.Rational(3, 20)
    assert (1-exact_g)**5 > 4*exact_g**2  # the quartic coefficient divided by g²I₃ is positive
    coefficient = j/16-g**4*i3/(10*(1-g)**5)
    assert coefficient > 0
    print(f"Uniform energy excess ≥ {coefficient:.10g} r⁴ for every STF direction, "
          f"0≤r≤1; j={j:.10g}, A={temporal:.10g}")


if __name__ == '__main__':
    angular_coefficients()
    uniform_energy_bound()
    spatial_poles()
