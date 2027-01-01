"""Exact sparse Fourier/time-polynomial algebra for the two-dimensional audit.

Scalar keys are (kx, ky, time_power); values are complex rational pairs.
This module uses only the standard library and audited interval primitives.
"""
from collections import defaultdict
from fractions import Fraction as F
from math import comb, factorial

from verify_yang_mills_wilson_certificate import (
    IV, ZERO, cadd, cmul, qmul, qexp, trig, choose_radius, tube_slack,
    decimal_out, bound_record,
)
from wilson_observable_refinement import sqrt_upper, refine


def add(*terms):
    out = {}
    for p in terms:
        for key, value in p.items():
            out[key] = cadd(out.get(key, ZERO), value)
    return {key: value for key, value in out.items() if value != ZERO}


def scale(p, factor):
    return {key: (factor*v[0], factor*v[1]) for key, v in p.items() if factor and v != ZERO}


def mul(p, q):
    out = {}
    for (x, y, t), v in p.items():
        for (a, b, s), w in q.items():
            key = x+a, y+b, t+s
            out[key] = cadd(out.get(key, ZERO), cmul(v, w))
    return {key: value for key, value in out.items() if value != ZERO}


def derivative(p, axis):
    return {key: (-key[axis]*v[1], key[axis]*v[0]) for key, v in p.items() if key[axis]}


def dt(p, duration):
    return {(x, y, t-1): (t*v[0]/duration, t*v[1]/duration)
            for (x, y, t), v in p.items() if t}


def shift_time(p, amount):
    return {(x, y, t+amount): value for (x, y, t), value in p.items()}


def vadd(*vectors):
    return [add(*(v[j] for v in vectors)) for j in range(3)]


def vscale(vector, factor):
    return [scale(p, factor) for p in vector]


def bracket(a, b):
    return [scale(add(mul(a[(j+1) % 3], b[(j+2) % 3]),
                      scale(mul(a[(j+2) % 3], b[(j+1) % 3]), -1)), 2)
            for j in range(3)]


def covariant(v, vector, axis):
    return vadd([derivative(p, axis) for p in vector], bracket(v[axis], vector))


def geometry(v):
    curvature = vadd([derivative(p, 0) for p in v[1]],
                     vscale([derivative(p, 1) for p in v[0]], -1), bracket(v[0], v[1]))
    gradient = [vscale(covariant(v, curvature, 1), -1), covariant(v, curvature, 0)]
    return curvature, gradient


def linear(v, z, curvature=None):
    curvature = geometry(v)[0] if curvature is None else curvature
    laplacian = [vadd(*(covariant(v, covariant(v, z[i], j), j) for j in range(2)))
                 for i in range(2)]
    return [vadd(laplacian[0], vscale(bracket(z[1], curvature), -2)),
            vadd(laplacian[1], vscale(bracket(z[0], curvature), 2))]


def pair_add(*pairs):
    return [vadd(*(v[i] for v in pairs)) for i in range(2)]


def pair_scale(pair, factor):
    return [vscale(v, factor) for v in pair]


def read_node(raw):
    out = [[{} for _ in range(3)] for _ in range(2)]
    seen = set()
    for key, pair in raw.items():
        k = tuple(int(x) for x in key.split(','))
        if len(k) != 2 or k in seen:
            raise ValueError('Invalid or duplicate Fourier index')
        seen.add(k)
        if len(pair) != 2 or any(len(v) != 3 for v in pair):
            raise ValueError('Expected a connection pair of three-vectors')
        for i in range(2):
            for j in range(3):
                value = tuple(F(x) for x in pair[i][j])
                if len(value) != 2:
                    raise ValueError('Expected a complex coefficient')
                if value != ZERO:
                    out[i][j][k+(0,)] = value
    for v in out:
        for p in v:
            for (x, y, t), (re, im) in p.items():
                if p.get((-x, -y, t), ZERO) != (re, -im):
                    raise ValueError('Non-real Fourier field')
    return out


def affine(a, b):
    difference = pair_add(b, pair_scale(a, -1))
    return [[add(a[i][j], shift_time(difference[i][j], 1)) for j in range(3)] for i in range(2)]


def hermite(a, b, slope_a, slope_b, duration):
    diff = pair_add(b, pair_scale(a, -1))
    beta = [a, pair_scale(slope_a, duration),
            pair_add(pair_scale(diff, 3), pair_scale(slope_a, -2*duration),
                     pair_scale(slope_b, -duration)),
            pair_add(pair_scale(diff, -2), pair_scale(slope_a, duration),
                     pair_scale(slope_b, duration))]
    return [[add(*(shift_time(beta[t][i][j], t) for t in range(4)))
             for j in range(3)] for i in range(2)]


def at_time(pair, theta):
    return [[add(*({(x, y, 0): (re*theta**t, im*theta**t)}
                   for (x, y, t), (re, im) in p.items())) for p in v] for v in pair]


def pbound(p, predicate=lambda x, y: True):
    groups = defaultdict(dict)
    for (x, y, t), c in p.items():
        if predicate(x, y):
            groups[x, y][t] = c
    total = F(0)
    for terms in groups.values():
        degree = max(terms)
        bernstein = [tuple(sum((F(comb(j, t), comb(degree, t))*terms.get(t, ZERO)[a]
                               for t in range(j+1)), F(0)) for a in range(2))
                     for j in range(degree+1)]
        total += sum(max(abs(b[a]) for b in bernstein) for a in range(2))
    return total


def vbound(v, predicate=lambda x, y: True):
    return sum((pbound(p, predicate) for p in v), F(0))


def pair_bound(pair, predicate=lambda x, y: True):
    return sum((vbound(v, predicate) for v in pair), F(0))


def evaluate(vector, x, y):
    if any(t for p in vector for _, _, t in p):
        raise ValueError('Evaluate a fixed-time polynomial only')
    return [sum((IV(re)*trig(k*x+l*y, False)-IV(im)*trig(k*x+l*y, True)
                 for (k, l, _), (re, im) in p.items()), IV(0)) for p in vector]


def loop_enclosure(connection, subdivisions):
    if subdivisions < 1:
        raise ValueError('Positive path subdivision count required')
    u = [IV(1), IV(0), IV(0), IV(0)]
    for edge in range(4):
        axis = edge % 2
        sign = 1 if edge < 2 else -1
        for j in range(subdivisions):
            s = F(2*j+1, 2*subdivisions)
            x, y = [(s, F(0)), (F(1), s), (1-s, F(1)), (F(0), 1-s)][edge]
            generator = [v*F(sign, subdivisions) for v in evaluate(connection[axis], x, y)]
            u = qmul(u, qexp(generator))
    quadrature = F(0)
    constants = []
    for axis in range(2):
        a = vbound(connection[axis])
        d1 = vbound([derivative(p, axis) for p in connection[axis]])
        d2 = vbound([derivative(derivative(p, axis), axis) for p in connection[axis]])
        # Two unit sides for each axis. See the midpoint defect proof in the note.
        quadrature += 2*((d2/24+a*d1/6)/subdivisions**2+d1*d1/F(32*subdivisions**3))
        constants.append({'A': str(a), 'D1': str(d1), 'D2': str(d2)})
    lo, hi = u[0].bounds()
    trace_lo, trace_hi, _, trace_error = refine(lo, hi, quadrature)
    return {'midpoint': (lo, hi), 'trace': (trace_lo, trace_hi),
            'operator_path_error': quadrature, 'trace_path_error': trace_error,
            'path_constants': constants}


def exp_upper(x, order=40):
    x = F(x)
    if x < 0 or x >= order+2:
        raise ValueError('Exponential bound expects 0 <= x < order+2')
    return (sum((x**k/factorial(k) for k in range(order+1)), F(0)) +
            x**(order+1)/factorial(order+1)/(1-x/F(order+2)))


def correction_bound(delta, duration, curvature, residual, radius, zeta, linear_residual, trace):
    lo, hi = trace
    minimum = F(0) if lo <= 0 <= hi else min(abs(lo), abs(hi))
    sigma = sqrt_upper(1-minimum**2)
    growth = exp_upper(4*curvature*duration)
    # Classical rigorous bounds 3 < pi < 22/7; no floating constants enter.
    energy = F(44, 7)**2*(delta**2+duration*(14*radius**4+8*curvature*radius**2+2*residual*radius))
    p1 = 4*sigma*duration*growth
    p2 = sigma*growth*sqrt_upper(16*(duration/6+sqrt_upper(duration/6)))
    terms = {'observable_Taylor': 8*(radius**2+zeta**2),
             'quadratic_PDE': 6*radius*p2*sqrt_upper(energy),
             'cubic_PDE': 4*radius**3*p1,
             'linear_residual': linear_residual*p1}
    return sum(terms.values(), F(0)), terms, {'H': energy, 'P1': p1, 'P2': p2, 'sigma': sigma}
