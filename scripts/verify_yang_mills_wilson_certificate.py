#!/usr/bin/env python3
"""Exact residual and outward-interval Wilson certificate for a specified SU(2) IVP.

The continuum comparison theorem is proved analytically in the companion note.
This verifier uses only the Python standard library. Candidate generation is untrusted.
Coordinates: (R/2pi Z)^2, fields independent of x2, [u,v] = 2 u cross v.
Fourier coefficients and times are rational; time reconstruction is piecewise affine.
"""
from __future__ import annotations

import argparse
from collections import defaultdict
from fractions import Fraction as F
from functools import lru_cache
import hashlib
import json
from math import comb, factorial
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
ZERO = (F(0), F(0))


def cadd(a, b):
    return a[0] + b[0], a[1] + b[1]


def cmul(a, b):
    return a[0] * b[0] - a[1] * b[1], a[0] * b[1] + a[1] * b[0]


def p_add(*terms):
    out = {}
    for p in terms:
        for key, v in p.items():
            out[key] = cadd(out.get(key, ZERO), v)
    return {k: v for k, v in out.items() if v != ZERO}


def p_scale(p, a):
    return {k: (a * v[0], a * v[1]) for k, v in p.items() if a and v != ZERO}


def p_mul(p, q):
    out = {}
    for (k, t), v in p.items():
        for (l, s), w in q.items():
            key = k + l, t + s
            out[key] = cadd(out.get(key, ZERO), cmul(v, w))
    return {k: v for k, v in out.items() if v != ZERO}


def dx(p):
    return {(k, t): (-k * v[1], k * v[0]) for (k, t), v in p.items() if k}


def v_add(*vectors):
    return [p_add(*(v[j] for v in vectors)) for j in range(3)]


def v_scale(v, a):
    return [p_scale(p, a) for p in v]


def bracket(a, b):
    return [p_scale(p_add(p_mul(a[(j+1) % 3], b[(j+2) % 3]),
                         p_scale(p_mul(a[(j+2) % 3], b[(j+1) % 3]), -1)), 2)
            for j in range(3)]


def geometry(v):
    curvature = v_add([dx(p) for p in v[1]], bracket(v[0], v[1]))
    gradient = [v_scale(bracket(v[1], curvature), -1),
                v_add([dx(p) for p in curvature], bracket(v[0], curvature))]
    return curvature, gradient


def read_node(raw):
    out = [[{} for _ in range(3)] for _ in range(2)]
    for key, pair in raw.items():
        k = int(key)
        if len(pair) != 2 or any(len(v) != 3 for v in pair):
            raise ValueError('Expected two three-component connection coefficients')
        for i in range(2):
            for j in range(3):
                value = tuple(F(x) for x in pair[i][j])
                if len(value) != 2:
                    raise ValueError('Expected a complex rational coefficient')
                if value != ZERO:
                    out[i][j][k, 0] = value
    for vector in out:
        for p in vector:
            for (k, t), (re, im) in p.items():
                if p.get((-k, t), ZERO) != (re, -im):
                    raise ValueError('Fourier coefficients are not real-valued')
    return out


def time_segment(a, b):
    return [[p_add(a[i][j], {(k, 1): c for (k, _), c in
                            p_add(b[i][j], p_scale(a[i][j], -1)).items()})
             for j in range(3)] for i in range(2)]


def p_bound(p, predicate=lambda k: True):
    """Fourier l1 bound, using the Bernstein convex-hull bound in time."""
    grouped = defaultdict(dict)
    for (k, t), c in p.items():
        if predicate(k):
            grouped[k][t] = c
    total = F(0)
    for terms in grouped.values():
        d = max(terms)
        bernstein = [tuple(sum((F(comb(j, t), comb(d, t)) * terms.get(t, ZERO)[a]
                               for t in range(j+1)), F(0)) for a in range(2))
                     for j in range(d+1)]
        total += sum(max(abs(b[a]) for b in bernstein) for a in range(2))
    return total


def v_bound(v, predicate=lambda k: True):
    return sum((p_bound(p, predicate) for p in v), F(0))


def tube_slack(delta, duration, curvature, residual, radius):
    return radius - (delta + duration * residual + 4 * curvature * duration * radius
                     + F(5, 2) * duration * radius**3)


def choose_radius(delta, duration, curvature, residual):
    # Search only: every returned radius is checked by exact rational arithmetic.
    r = max(F(1, 10**14), 2 * (delta + duration * residual))
    for _ in range(80):
        if tube_slack(delta, duration, curvature, residual, r) > 0:
            return r
        r *= 2
    raise ValueError('No tube certified by the radius search')


class IV:
    """Closed intervals, endpoints are integer multiples of 2^-100."""
    scale = 1 << 100
    __slots__ = ('lo', 'hi')

    def __init__(self, value=0, *, endpoints=None):
        if endpoints is not None:
            self.lo, self.hi = endpoints
        else:
            x = F(value) * self.scale
            self.lo = x.numerator // x.denominator
            self.hi = -((-x.numerator) // x.denominator)
        if self.lo > self.hi:
            raise ValueError('Reversed interval')

    def __add__(self, other):
        other = other if isinstance(other, IV) else IV(other)
        return IV(endpoints=(self.lo + other.lo, self.hi + other.hi))

    __radd__ = __add__

    def __neg__(self):
        return IV(endpoints=(-self.hi, -self.lo))

    def __sub__(self, other):
        return self + -(other if isinstance(other, IV) else IV(other))

    def __mul__(self, other):
        other = other if isinstance(other, IV) else IV(other)
        products = [a*b for a in (self.lo, self.hi) for b in (other.lo, other.hi)]
        return IV(endpoints=(min(products)//self.scale, -((-max(products))//self.scale)))

    __rmul__ = __mul__

    def widen(self, epsilon):
        error = IV(epsilon).hi
        return IV(endpoints=(self.lo-error, self.hi+error))

    def bounds(self):
        return F(self.lo, self.scale), F(self.hi, self.scale)

    def abs_upper(self):
        return F(max(abs(self.lo), abs(self.hi)), self.scale)


@lru_cache(maxsize=None)
def trig(x, sine):
    # Taylor theorem: derivatives of real sin/cos have absolute value <= 1.
    n = 24
    offset = int(sine)
    value = sum(((-1)**j * x**(2*j+offset) / factorial(2*j+offset)
                 for j in range(n)), F(0))
    order = 2*n + offset
    return IV(value).widen(abs(x)**order / factorial(order))


def evaluate(vector, x):
    return [sum((IV(re)*trig(k*x, False) - IV(im)*trig(k*x, True)
                 for (k, t), (re, im) in p.items() if t == 0), IV(0)) for p in vector]


def qmul(a, b):
    return [a[0]*b[0] - sum((a[j]*b[j] for j in range(1, 4)), IV(0)),
            a[0]*b[1] + a[1]*b[0] + a[2]*b[3] - a[3]*b[2],
            a[0]*b[2] + a[2]*b[0] + a[3]*b[1] - a[1]*b[3],
            a[0]*b[3] + a[3]*b[0] + a[1]*b[2] - a[2]*b[1]]


def qexp(vector):
    generator = [IV(0)] + vector
    bound = sum((x.abs_upper() for x in vector), F(0))
    order = 18
    if bound >= order + 2:
        raise ValueError('Quaternion exponential tail bound is inapplicable')
    term = [IV(1), IV(0), IV(0), IV(0)]
    out = term[:]
    for k in range(1, order+1):
        term = [x * F(1, k) for x in qmul(term, generator)]
        out = [x+y for x, y in zip(out, term)]
    tail = bound**(order+1) / factorial(order+1) / (1-bound/F(order+2))
    return [x.widen(tail) for x in out]


def loop_interval(connection, subdivisions):
    if subdivisions < 1:
        raise ValueError('Positive path subdivision count required')
    # Counterclockwise unit rectangle. Vertical fields are constant in x2,
    # so each vertical transport is one exact exponential, interval enclosed.
    u = [IV(1), IV(0), IV(0), IV(0)]
    for j in range(subdivisions):
        x = F(2*j+1, 2*subdivisions)
        u = qmul(u, qexp([v*F(1, subdivisions)
                         for v in evaluate(connection[0], x)]))
    u = qmul(u, qexp(evaluate(connection[1], F(1))))
    for j in range(subdivisions):
        x = 1-F(2*j+1, 2*subdivisions)
        u = qmul(u, qexp([v*F(-1, subdivisions) for v in evaluate(connection[0], x)]))
    u = qmul(u, qexp([-v for v in evaluate(connection[1], F(0))]))
    derivative = v_bound([dx(p) for p in connection[0]])
    quadrature = derivative / (2*subdivisions)  # two horizontal sides
    return u[0], quadrature


def decimal_out(x, places=12, upper=False):
    scaled = x * 10**places
    integer = -((-scaled.numerator)//scaled.denominator) if upper else scaled.numerator//scaled.denominator
    sign = '-' if integer < 0 else ''
    integer = abs(integer)
    return f'{sign}{integer//10**places}.{integer%10**places:0{places}d}'


def bound_record(x):
    return {'rational': str(x), 'decimal_upper': decimal_out(x, upper=True)}


def certify(candidate, initial, subdivisions):
    n = candidate['cutoff']
    if not isinstance(n, int) or n < 0:
        raise ValueError('Nonnegative integer cutoff required')
    times = [F(t) for t in candidate['times']]
    nodes = [read_node(node) for node in candidate['nodes']]
    if len(nodes) != len(times) or len(times) < 2 or times[0] != 0:
        raise ValueError('Invalid time grid')
    if any(t <= s for s, t in zip(times, times[1:])):
        raise ValueError('Time grid must increase strictly')
    if any(abs(k) > n for v in nodes for a in v for p in a for (k, _) in p):
        raise ValueError('Candidate exceeds declared spatial cutoff')
    delta = sum((v_bound(v_add(nodes[0][i], v_scale(initial[i], -1)))
                 for i in range(2)), F(0))
    curvature = residual_low = residual_high = F(0)
    max_residual_mode = 0
    for s, t, a, b in zip(times, times[1:], nodes, nodes[1:]):
        v = time_segment(a, b)
        f, gradient = geometry(v)
        derivative = [v_scale(v_add(b[i], v_scale(a[i], -1)), 1/(t-s)) for i in range(2)]
        residual = [v_add(derivative[i], v_scale(gradient[i], -1)) for i in range(2)]
        curvature = max(curvature, v_bound(f))
        residual_low = max(residual_low, sum(v_bound(r, lambda k: abs(k) <= n) for r in residual))
        residual_high = max(residual_high, sum(v_bound(r, lambda k: abs(k) > n) for r in residual))
        max_residual_mode = max([max_residual_mode] +
                                [abs(k) for r in residual for p in r for k, _ in p])
    residual = residual_low + residual_high
    duration = times[-1]
    radius = choose_radius(delta, duration, curvature, residual)
    slack = tube_slack(delta, duration, curvature, residual, radius)
    if slack <= 0:
        raise ValueError('Tube polynomial did not pass')
    midpoint, quadrature = loop_interval(nodes[-1], subdivisions)
    lo, hi = midpoint.bounds()
    error = 4*radius + quadrature
    true_lo, true_hi = max(F(-1), lo-error), min(F(1), hi+error)
    if true_lo > true_hi:
        raise ValueError('Empty Wilson interval')
    return {
        'cutoff': n, 'time_segments': len(times)-1, 'duration': str(duration),
        'initial_error': bound_record(delta), 'curvature_bound': bound_record(curvature),
        'retained_mode_residual': bound_record(residual_low),
        'omitted_mode_residual': bound_record(residual_high),
        'full_residual_bound': bound_record(residual), 'max_residual_mode_checked': max_residual_mode,
        'tube_radius': bound_record(radius), 'strict_tube_slack': bound_record(slack),
        'path_subdivisions_per_horizontal_side': subdivisions,
        'path_quadrature_error': bound_record(quadrature),
        'midpoint_trace_interval': [str(lo), str(hi)],
        'midpoint_interval_width': bound_record(hi-lo),
        'continuum_trace_interval': [str(true_lo), str(true_hi)],
        'continuum_trace_decimal_outward': [decimal_out(true_lo), decimal_out(true_hi, upper=True)],
        'status': 'PASS',
    }


def self_checks():
    # Test outward arithmetic against exact fractions, including negative operands.
    checks = 0
    rationals = [F(-19, 7), F(-1, 3), F(0), F(2, 11), F(17, 5)]
    for a in rationals:
        for b in rationals:
            for actual, interval in ((a+b, IV(a)+IV(b)), (a*b, IV(a)*IV(b))):
                lo, hi = interval.bounds()
                assert lo <= actual <= hi
                checks += 1
    # Bernstein must detect the interior maximum of theta*(1-theta).
    assert p_bound({(0, 1): (F(1), F(0)), (0, 2): (F(-1), F(0))}) >= F(1, 4)
    # A constant noncommuting connection: exact curvature and negative gradient.
    a, b = F(1, 5), F(17, 100)
    v = [[{(0, 0): (a, F(0))}, {}, {}], [{}, {(0, 0): (b, F(0))}, {}]]
    f, g = geometry(v)
    assert f[2] == {(0, 0): (2*a*b, F(0))}
    assert g[0][0] == {(0, 0): (-4*a*b*b, F(0))}
    assert g[1][1] == {(0, 0): (-4*a*a*b, F(0))}
    # This deliberately large residual must fail our tube search.
    try:
        choose_radius(F(0), F(1), F(1), F(10))
    except ValueError:
        pass
    else:
        raise AssertionError('Invalid certificate accepted')
    # Flat zero connection has identity holonomy and no residual modes.
    flat = {'cutoff': 0, 'times': ['0', '1/10'], 'nodes': [{}, {}]}
    flat_report = certify(flat, read_node({}), 1)
    lo, hi = map(F, flat_report['continuum_trace_interval'])
    assert lo <= 1 <= hi and flat_report['max_residual_mode_checked'] == 0
    return checks + 6


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--candidate', type=Path, default=ROOT/'data/yang_mills_certificate_candidates.json')
    parser.add_argument('--output', type=Path, default=ROOT/'data/yang_mills_wilson_certificate_audit.json')
    parser.add_argument('--path-subdivisions', type=int, default=256)
    args = parser.parse_args()
    raw = json.loads(args.candidate.read_text())
    if raw['coordinates'] != 'angular_torus_x2_independent_su2':
        raise ValueError('Unsupported geometry')
    checks = self_checks()
    initial = read_node(raw['initial'])
    reports = []
    for candidate in raw['candidates']:
        report = certify(candidate, initial, args.path_subdivisions)
        reports.append(report)
        print(f"N={report['cutoff']}, steps={report['time_segments']}: "
              f"rho <= {report['tube_radius']['decimal_upper']}, "
              f"Wilson trace in {report['continuum_trace_decimal_outward']}", flush=True)
    output = {
        'status': 'PASS', 'arithmetic': 'exact rational residuals; outward 100-bit dyadic intervals',
        'analytic_dependency': 'NONABELIAN_WILSON_CERTIFICATE.md, relative-gauge tube theorem',
        'target': 'Classical SU(2) Yang-Mills heat IVP with the exact initial coefficients in candidate JSON',
        'loop': 'Closed counterclockwise unit rectangle at final time; normalized fundamental trace',
        'scope': 'x2-independent nonconstant two-dimensional connection; not a quantum expectation',
        'candidate_sha256': hashlib.sha256(args.candidate.read_bytes()).hexdigest(),
        'self_checks': checks, 'certificates': reports,
    }
    args.output.write_text(json.dumps(output, indent=2)+'\n')


if __name__ == '__main__':
    main()
