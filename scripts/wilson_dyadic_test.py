"""Exact arithmetic and finite transfer consistency tests for WILSON_DYADIC_TEST.md."""
import argparse
from fractions import Fraction as F
import json
import math
from pathlib import Path

import sympy as sp

if not __debug__:
    raise RuntimeError('Run without -O to verify the inequalities')

OUTPUT = Path(__file__).resolve().parents[1] / 'data' / 'wilson_dyadic_test.json'


def chords():
    t = sp.symbols('t')
    integrals = [sp.integrate(sp.binomial(3, r)*t**r*(1-t)**(3-r), (t, 0, 1))
                 for r in range(4)]
    assert integrals == [sp.Rational(1, 4)]*4
    return list(map(str, integrals))


def sums():
    # Add bulk terms growing as n^4, including negative bulk pressure.
    checks = 0
    for bulk in (F(-93, 7), F(0), F(511, 13)):
        for n0 in (2, 6, 60):
            B = [F(2, j+1) + F(1, (j+1)**2) for j in range(32)]
            m = [(j+1)**2 for j in range(len(B))]
            log_raw = [m[j]*(v+bulk*(n0*2**j)**4) for j, v in enumerate(B)]
            delta = [log_raw[j]/m[j]-log_raw[j+1]/(16*m[j+1]) for j in range(len(B)-1)]
            assert all(v == B[j]-B[j+1]/16 and v >= 0 for j, v in enumerate(delta))
            for j in range(len(B)-1):
                for r in range(1, len(B)-j):
                    assert sum(delta[j+k]/16**k for k in range(r)) == B[j]-B[j+r]/16**r
                    lhs = sum((7*B[i]/4 + B[i+1]/8) for i in range(j, j+r))
                    assert lhs == 2*sum(delta[j:j+r]) + (B[j+r]-B[j])/4
                    checks += 1
    return checks


def toy_family(k):
    # Symmetric rectangular example Z(t,x,y,z) = k + exp(-txyz/4096).
    # Evaluate after bulk subtraction to avoid loss of precision.
    def reading(j):
        m = (j+1)**2
        # From j=5 onward the second summand is below binary64 range.
        extra = math.exp(-m*16**j/4096) if j < 5 else 0.0
        return math.log(k + extra)/m

    scores = [j*(reading(j)-reading(j+1)/16) for j in (2, 16, 256, 4096)]
    assert all(0 <= y <= x for x, y in zip(scores, scores[1:]))
    assert scores[-1] <= math.log(k)/4096 + 1e-14
    return {'multiplicity': k, 'j_times_difference': [round(t, 12) for t in scores]}


def gapless_control():
    """Section 4. Compute h from the theta integral, then change the clock axis."""
    import numpy as np
    from scipy.integrate import quad

    def theta(t):
        # theta = sum_n (-1)^n exp(-t n^2). Use its Poisson transform near zero.
        if t == 0:
            return 0.
        if t < 1:
            return 2*math.sqrt(math.pi/t)*sum(
                math.exp(-math.pi**2*(n+.5)**2/t) for n in range(7))
        return 1+2*sum((-1)**n*math.exp(-t*n*n) for n in range(8, 0, -1))

    def vacuum(shape):
        def integrand(t):
            return t*(1-math.prod(theta(x*x*t) for x in shape))
        cutoff = 50/min(shape)**2
        q, err = quad(integrand, 0., cutoff, epsabs=1e-11, epsrel=1e-11, limit=180)
        assert err < 1e-8 and q > 0
        return math.prod(shape)*q/(2*math.pi**2)

    def positive_term(shape, clock):
        v = 2*math.pi*(np.arange(-18, 18)+.5)
        x, y, z = [(v/a)**2 for a in shape]
        wp = np.sqrt(x[:, None, None]+y[None, :, None]+z[None, None, :])
        return float(np.log1p(np.exp(-clock*wp)).sum())

    logs = []
    lengths = (.8, 1., 1.25, 1.5)
    for i, t in enumerate(lengths):
        spatial = lengths[:i]+lengths[i+1:]
        logs.append(t*vacuum(spatial)+positive_term(spatial, t))
    assert max(logs)-min(logs) < 1e-9
    c = vacuum((1., 1., 1.))
    for r in (.5, 1., 2., 3.):
        assert abs(r*vacuum((r, r, r))-c) < 1e-9
    def per_clock(j):
        m = (j+1)**2
        return c+positive_term((1., 1., 1.), m)/m
    scores = [j*(per_clock(j)-per_clock(j+1)/16) for j in (1, 2, 4, 8, 16)]
    assert all(x < y for x, y in zip(scores, scores[1:]))
    assert abs(scores[-1]/16-15*c/16) < 1e-10
    return dict(log_trace_four_orientations=[round(w, 10) for w in logs],
                cube_vacuum=round(c, 10), limiting_difference=round(15*c/16, 10),
                j_times_difference=[round(x, 10) for x in scores],
                j_values=[1, 2, 4, 8, 16])


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--write', action='store_true')
    args = parser.parse_args()
    data = dict(scope="Finite scalar identities and symmetric toy spectra only. No Wilson rate.",
                gapless_control=gapless_control(), chord_integrals=chords(), telescope_cases=sums(),
                threshold=str(F(3, 4)/2), clock_examples=[toy_family(k) for k in (1, 2, 17)])
    record = json.dumps(data, indent=2, sort_keys=True, allow_nan=False) + '\n'
    if args.write:
        OUTPUT.write_text(record)
    print(record, end='')
