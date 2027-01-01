"""Exact scalar checks and controls for WILSON_BAND_RIGIDITY.md."""
import json
from fractions import Fraction as Q

if not __debug__:
    raise RuntimeError('Run without -O to enable the certificate checks.')

import sympy as sp


def flat_middle():
    a, E, s = sp.symbols('a E s', positive=True)
    # Integrate the central interval and add the two geometric Laplace tails.
    raw = 2*sp.sin(a*s)/s + 2*(E*sp.cos(a*s) - s*sp.sin(a*s))/(E**2+s**2)
    factor = sp.cos(a*s) + E*sp.sin(a*s)/s
    assert sp.cancel(raw - 2*E*factor/(E**2+s**2)) == 0
    assert sp.limit(raw, s, 0) == 2*a+2/E
    assert sp.simplify(sp.limit((factor-1-a*E)/s**2, s, 0)
                       + a**2/2 + E*a**3/6) == 0
    return {'zero_frequency': '2a + 2/E', 'error_order_in_frequency': 2}


def moments():
    u, w, z, h, S = sp.symbols('u w z h S', positive=True)
    den = (z+u)*(z+w)
    assert sp.cancel(1/(z+u) - 1/(z+w) - (w-u)/den) == 0
    assert sp.cancel((w+h)/(z+w) - (u+h)/(z+u) - (w-u)*(z-h)/den) == 0
    # In (9) substitute t = 1/w and take the first-order coefficient.
    t = sp.Symbol('t')
    variables = sp.symbols('u1:4', positive=True)
    for count in range(1, 4):
        terms = variables[:count]
        product = sp.prod(1/(1+t*x) for x in terms)
        assert product.subs(t, 0) == 1
        assert sp.expand(-sp.diff(product, t).subs(t, 0)) == sum(terms)
    assert sp.cancel((z-S)**2/z - (z-2*S+S**2/z)) == 0

    # With u_1=u_2=1, two atoms can match total and inverse moment.
    # The finite-frequency lower bound in (9) detects the excess first moment.
    atoms = [(Q(1), Q(1, 4)), (Q(3), Q(3, 4))]
    assert sum(m for _, m in atoms) == 1
    assert sum(m/x for x, m in atoms) == Q(1, 2)
    first = sum(m*x for x, m in atoms)
    defect = sum(m*(x-2)**2/x for x, m in atoms)
    assert first - 2 == defect == Q(1, 2)
    clock = Q(4)
    observed = sum(m/(clock+x) for x, m in atoms)
    lower = clock/(clock+1)**2
    single = 1/(clock+2)
    assert lower-observed == Q(1, 350)
    assert observed < lower < single < 1/clock
    return {'numbers_of_transverse_variables': [1, 2, 3],
            'two_atom_test': {'argument': str(clock), 'inverse_moment': '1/2',
                              'first_moment': str(first), 'defect': str(defect),
                              'transform': str(observed), 'lower_bound': str(lower),
                              'violation': str(lower-observed), 'single_atom': str(single)}}


def shell():
    r, E, q, t, x = sp.symbols('r E q t x', positive=True)
    radial = sp.cancel(4*sp.pi*r**2/(2*r*(2*sp.pi)**3))
    band = sp.integrate(radial, (r, 0, 1))
    octave = sp.integrate(radial/r**2, (r, sp.Rational(1, 2), 1))
    assert band == 1/(8*sp.pi**2)
    assert octave == sp.log(2)/(4*sp.pi**2)
    # The angular average of the spatial phase is sin(rx)/(rx).
    kernel = sp.integrate(radial*sp.exp(-t*r)*sp.sin(r*x)/(r*x), (r, 0, sp.oo))
    assert sp.cancel(kernel - 1/(4*sp.pi**2*(t**2+x**2))) == 0
    radius = sp.sqrt(E**2-q)
    assert sp.simplify(radius*sp.diff(radius, E) - E) == 0

    # A measure on q=E^4 illustrates why the extra hypothesis matters.
    # Translation in log E preserves q. The second rectangle misses the curve.
    v, s = Q(1, 64), Q(1, 4)
    assert 0 < v**4 < v**2/16 < (s/2)**4
    assert v**2/16 < (v/2)**2/2
    return {'band_per_unit_residue': '1/(8*pi^2)',
            'octave_per_unit_residue': 'log(2)/(4*pi^2)',
            'moving_curve': {'q': 'E^4', 'v': str(v), 's': str(s),
                             'strip_half_width': str(v**2/16),
                             'first_octave_inside': True, 'second_octave_disjoint': True}}


if __name__ == '__main__':
    print(json.dumps({'flat_middle': flat_middle(), 'moments': moments(),
                      'shell': shell()}, sort_keys=True, indent=2))
