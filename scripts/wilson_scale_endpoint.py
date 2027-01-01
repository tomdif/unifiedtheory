"""Finite algebra checks for WILSON_SCALE_ENDPOINT.md, without field assumptions."""
import argparse
from fractions import Fraction as Rat
from itertools import product, permutations
import json
from pathlib import Path

import sympy as sp

if not __debug__:
    raise RuntimeError('Run without -O to verify the equalities.')

OUTPUT = Path(__file__).resolve().parents[1] / 'data' / 'wilson_scale_endpoint.json'


def clock_tests():
    t, x, p, r, a, b, c = sp.symbols('t x p r a b c', positive=True)
    psi = lambda v: a*v + b/v + c
    delta = lambda v: psi(1/(v*p)) - psi(v/p)
    assert sp.cancel(delta(t/x)-x*delta(t)+t*delta(x)) == 0
    assert sp.cancel(delta(r*x)-r*delta(x)-delta(r)/x) == 0
    assert sp.cancel(delta(t)-sp.Rational(2, 3)*delta(2)*(t-1/t)) == 0
    u, v = sp.symbols('u v')
    f = sp.Function('f')
    diff = f(u-v)-f(u+v)
    assert sp.simplify((sp.diff(diff, v, 3)-sp.diff(diff, v)).subs(v, 0)
                       + 2*(sp.diff(f(u), u, 3)-sp.diff(f(u), u))) == 0
    # The constant and the linear term of the per-rank difference vanish.
    z = sp.symbols('z', real=True)
    g = sp.exp(-t*z)-t*sp.exp(-z)
    assert g.subs(z, 0) == 1-t and sp.diff(g, z).subs(z, 0) == 0
    assert sp.factor(sp.diff(g, z, 2).subs(z, 0)) == t*(t-1)
    # Check the finite-rank quotient by two different times at the same volume.
    d, norm, ref = sp.symbols('d norm ref', positive=True)
    A = sp.Function('A')
    lhs = lambda s: (A(p)*s+sp.exp(-s*d/p)-ref)/norm
    rhs = lambda s: (A(1)*s+sp.exp(-s*d)-ref)/norm
    assert sp.simplify(lhs(t)-t*lhs(1)-rhs(t/p)+t*rhs(1/p)) == 0
    return dict(cocycle_identities=3, derivative_equation="f''' = f'",
                clock_difference_constant="1-t", first_derivative=0,
                second_derivative="t(t-1)", affine_cancellation=True)


def permutation_tests():
    def value(t, x, y, z):
        # Nontrivial constants for all three terms of the limiting formula.
        return 5 + 3*t*x*y*z - 7*t*x*y*z*sum(1/u**2 for u in (t, x, y, z))

    domain = [Rat(1, 4), Rat(2, 3), Rat(1), Rat(3, 2), Rat(7, 2)]
    total = 0
    for dims in product(domain, repeat=4):
        answer = value(*dims)
        for perm in permutations(dims):
            assert value(*perm) == answer
            total += 1
    for t in domain:
        assert value(t, t, t, t) == 5 + 3*t**4 - 28*t**2
    return dict(boxes=len(domain)**4, permutations_checked=total)


def trace_tests():
    points = sorted({Rat(i, j) for j in range(1, 25) for i in range(3*j+1)})
    rounded = lambda x: 3*x*x-2*x**3
    for z in points:
        assert abs(int(z >= Rat(1, 2))-rounded(z)) <= 6*z*(1-z)**2
    cases = 0
    # Include levels on both sides of 1/2, above one and exactly at zero.
    for center in (Rat(1, 2), Rat(1), Rat(2)):
        for i in range(2, 32):
            weights = [center, Rat(1, 2)-Rat(1, 2*i), Rat(1, i**2),
                       Rat(i+1, i), Rat(i-1, i), Rat(0)]
            powers = [sum(x**k for x in weights) for k in (1, 2, 3)]
            count = sum(x >= Rat(1, 2) for x in weights)
            p, q, r = powers
            assert abs(count-3*q+2*r) <= 6*(p-2*q+r)
            cases += 1
    return dict(scalar_points=len(points), finite_traces=cases)


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--write', action='store_true')
    opts = parser.parse_args()
    checks = dict(scope="Exact scalar identities only. No rectangular or continuum Wilson bound.",
                  clocks=clock_tests(), symmetry=permutation_tests(), traces=trace_tests())
    record = json.dumps(checks, sort_keys=True, indent=2, allow_nan=False) + '\n'
    if opts.write:
        OUTPUT.write_text(record)
    print(record, end='')
