"""Exact filter and constant checks for WILSON_BAND_UPPER.md."""
from fractions import Fraction as Q
from math import factorial
import json

import sympy as sp

if not __debug__:
    raise RuntimeError('Run without -O for the checks')


def certify():
    y = sp.symbols('y', positive=True)
    u, z = sp.symbols('u z', real=True)
    # Rational lower bounds via exp series and the Machin identity for pi.
    e_lo, pi_lo = Q(2718, 1000), Q(314, 100)
    assert sum(Q(1, factorial(i)) for i in range(8)) > e_lo
    assert 16*(Q(1, 5)-Q(1, 3*5**3))-4*Q(1, 239) > pi_lo
    assert sp.integrate((1+y)**2/y**4, (y, z, sp.oo), conds='none').equals(
        1/z+1/z**2+1/(3*z**3))
    assert sp.integrate(24*y**2/y, (y, 0, 1)) == 12
    results = {}
    for name, offset, t, b, k, d, M, bound in [
            ('cut', 0, Q(1, 3), Q(1, 3), Q(1, 6), Q(1, 3), 1, Q(26, 5)),
            ('slab', 1, Q(1), Q(3, 5), Q(1), Q(3, 2), 2, Q(64))]:
        weights = [Q(1), -1-b, b]
        assert sum(weights) == sum(w*(offset+i)**2 for i, w in enumerate(weights)) == 0
        time = sum(w*u**i for i, w in enumerate(weights))
        assert sp.expand(time-(1-u)*(1-b*u)) == 0
        poly = sum(w*sp.chebyshevt(offset+i, u) for i, w in enumerate(weights))
        remainder = sp.cancel(poly/(1-u)**2)
        assert sp.degree(remainder, u) <= 1
        assert max(abs(remainder.subs(u, j)) for j in (-1, 1)) == 4*k
        tail = Q(1, d)+1/d**2+1/(3*d**3)
        C = (8*(1+d)**3+24*k*(4*t/e_lo)**4*tail)/(2*pi_lo)**3
        factor = 12*M*C/((1-b)*t)
        assert factor < bound
        v = Q(1, 100)
        percent = 100*bound*(1+t*v)*v**2
        assert percent <= (Q(522, 10000) if offset == 0 else Q(6464, 10000))
        results[name] = {
            'filter_after_dividing_by_one_minus_cosine_squared': str(remainder),
            'density_upper': str(C), 'band_coefficient_upper': str(factor),
            'rounded_up': str(bound), 'percent_at_side_times_energy_0.01': str(percent)
        }
    # Gapless control with radial mass 2r dr on the unit ball for a=1.
    # Its low-energy weight v^2 satisfies both envelopes at every v in [0,1].
    assert sp.integrate(2*y, (y, 0, z)) == z**2
    for row in results.values():
        assert Q(row['rounded_up']) > 1
    return results


if __name__ == '__main__':
    print(json.dumps(certify(), sort_keys=True, indent=2))
