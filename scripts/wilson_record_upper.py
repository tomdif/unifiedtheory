#!/usr/bin/env python3
"""Finite positive-transfer checks for WILSON_RECORD_UPPER.md."""

import argparse
from fractions import Fraction as F
from functools import lru_cache
from itertools import product
import json
from math import ceil, exp, fsum, log, log1p, sqrt
from pathlib import Path

if not __debug__:
    raise RuntimeError('Run without -O to enable the certificate checks.')

OUTPUT = Path(__file__).resolve().parents[1] / 'data' / 'wilson_record_upper.json'


def binary_entropy(p):
    return -sum(x * log(x) for x in (float(p), 1 - float(p)) if x > 0)


def binary_divergence(p, q):
    assert 0 < p < 1 and 0 < q < 1
    return float(p) * log(p / q) + float(1 - p) * log((1 - p) / (1 - q))


def finite_case(weights, lam, s, r, h):
    n = range(len(weights))
    pairs = list(product(n, repeat=2))
    norm = sum(a*a for a in weights)

    @lru_cache(None)
    def k(t, x, y):
        w = F(weights[x] * weights[y], norm)
        return w + lam**t * (int(x == y) - w)

    def trace(t):
        return 1 + (len(n) - 1) * lam**t

    def laws(t):
        mu = {(x, y): k(t, x, y) * k(s - t, x, y) / trace(s) for x, y in pairs}
        nu = {(x, y): k(t, x, y)**2 / trace(2*t) for x, y in pairs}
        assert sum(mu.values()) == sum(nu.values()) == 1
        return mu, nu

    @lru_cache(None)
    def H(t):
        if t == s:
            return fsum(float(k(s, x, x) / trace(s)) * log(k(s, x, x)) for x in n)
        mu, _ = laws(t)
        return fsum(float(mu[x, y]) * log(k(t, x, y)) for x, y in pairs)

    def increment(t):
        return H(t) - H(t + 1) - H(s-1) + H(s)

    mu, nu = laws(r)
    pi = {x: k(s, x, x) / trace(s) for x in n}
    ell = {z: mu[z]/nu[z] for z in pairs}
    information = correction = divergence = 0.0
    for x, y in pairs:
        z = (x, y)
        ratio = mu[z] / (pi[x]*pi[y])
        b = k(s-r, x, y)**2 / (k(s, x, x)*k(s, y, y))
        assert ratio*ell[z] == trace(2*r)*b
        information += float(mu[z]) * log(ratio)
        correction += float(mu[z]) * abs(log(b))
        divergence += float(mu[z]) * log(ell[z])
    delta = log(trace(s-r)/trace(s))
    assert abs(information + divergence - log(trace(2*r)) - 2*(H(s-r) - H(s))) < 1e-12
    assert -1e-12 <= H(s-r) - H(s) <= delta + 1e-12
    assert correction <= 4*delta + 1e-12
    assert sum(nu[z] * ell[z]**2 for z in pairs) == trace(2*r)*trace(2*s-2*r)/trace(s)**2

    u, v, w, tu, tv = [{z: k(t, *z) for z in pairs}
                        for t in (r, s-r, r-2*h, r+2*h, s-r+2*h)]
    def dot(a, b):
        return sum(a[z]*b[z] for z in pairs)

    def norm_diff(a, b):
        return sqrt(sum((a[z] - b[z])**2 for z in pairs))

    det_sum = movement = F()
    for x, y in pairs:
        z0 = (x, y)
        projected_total = projected_mass = F()
        for a, b in pairs:
            z = (a, b)
            T = k(h, x, a)*k(h, y, b)
            det_sum += T * abs(u[z]*v[z0] - v[z]*u[z0])
            joint = u[z]*T*w[z0]/trace(2*r)
            projected_total += joint*ell[z]
            projected_mass += joint
            movement += joint*abs(ell[z] - trace(2*r)*tv[z0]/(trace(s)*tu[z0]))
        assert projected_total/projected_mass == trace(2*r)*tv[z0]/(trace(s)*tu[z0])
    bound = sqrt(2*(dot(u, u) + dot(v, v))*
                 (dot(u, u) - dot(u, tu) + dot(v, v) - dot(v, tv)))
    assert float(det_sum) <= bound + 1e-12
    lhs = float(trace(s)*movement)
    rhs = (float(det_sum) + 2*sqrt(dot(tv, tv))*norm_diff(w, tu)
           + sqrt(dot(v, v))*norm_diff(tu, u) + sqrt(dot(u, u))*norm_diff(tv, v))
    assert 0 < lhs <= rhs + 1e-12

    gate = {(x, y): F(1 + int(x == y), 3) for x, y in pairs}
    p, t = dot(mu, gate), dot(nu, gate)
    gain = binary_divergence(p, t)
    assert -1e-12 <= gain <= divergence + 1e-12
    free = log(trace(2*r)) - (2*r/s)*log(trace(s))
    for q in range(r, s//3 + 1):
        total = sum(increment(j) for j in range(r, q+1))
        assert (q-r+1)*increment(q) <= total + 1e-12
        assert total <= (s-r)*free/(s-2*r) - divergence + 1e-12

    # Signed insertion at an interior vertex of the strip.
    marked = {(x, y): sum(k(h, x, a)*(-1)**a*k(r-h, a, y) for a in n)
              for x, y in pairs}
    g = {z: marked[z]/u[z] for z in pairs}
    score = {z: g[z]**2 for z in pairs}
    p = dot(mu, score)
    t = dot(nu, score)
    assert 0 < p < 1 and 0 < t < 1
    assert dot(marked, marked) == trace(2*r)*t
    assert p >= dot(mu, g)**2
    assert binary_divergence(p, t) <= divergence + 1e-12
    upper = (r*free/(s-2*r) + binary_entropy(p) +
             float(p)*(free + log(t)) + float(1-p)*(free + log(1-t)))
    assert increment(r) <= upper + 1e-12
    assert sum(mu[z]*score[z]/ell[z] for z in pairs) == t
    return len(pairs)**2, s//3 - r + 1


def two_rate_example(side, q, mass=1.0):
    # Each species has exactly 1/side of the physical sites.
    eps = side**-6
    cutoff = ceil(5*log(side))
    assert cutoff < side and 3*q < side
    act = log1p(exp(-2*mass*q))
    tr = fsum(log1p(exp(-2*q*j/side)) for j in range(1, side+1))/side + act
    long_tr = (fsum(log1p(exp(-j)) for j in range(1, side+1))/side +
               log1p(exp(-mass*side)))
    restricted = (act + fsum(log1p(exp(-2*q*j/side)) if j <= cutoff else
                             log1p(-eps*(1-exp(-2*q*j/side)))
                             for j in range(1, side+1))/side - 2*q*long_tr/side)
    miss = side**2 * fsum((eps+(1-eps)*exp(-j))/(1+exp(-j))
                          for j in range(cutoff+1, side+1))
    assert miss <= 2/side**3
    assert -2*eps <= restricted + 2*q*long_tr/side - act <= cutoff*log(2)/side + 1e-14
    assert restricted < tr
    return {'side': side, 'clock': q, 'hidden_failure_upper': float('%.10g' % miss),
            'unrestricted': round(tr, 10), 'restricted': round(restricted, 10),
            'active_limit': round(act, 10)}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--write', action='store_true', help='also update the stored JSON record')
    args = parser.parse_args()
    tests = [finite_case(weights, lam, s, r, h)
             for weights, lam, (s, r, h) in product(
                 ((1, 2), (1, 1, 3), (1, 2, 2, 3)),
                 (F(1, 4), F(4, 5), F(19, 20)),
                 ((24, 4, 1), (36, 7, 2), (48, 11, 3)))]
    result = {
        'scope': 'Finite transfer identities and a comparison family. No Wilson decay calculation.',
        'positive_transfer_tests': len(tests),
        'inward_endpoint_configurations': sum(a for a, _ in tests),
        'increment_upper_tests': sum(b for _, b in tests),
        'two_rate_example': [two_rate_example(p, q) for p, q in
                             product((256, 4096, 65536), (1, 3, 7))],
    }
    output = json.dumps(result, sort_keys=True, indent=2) + '\n'
    if args.write:
        OUTPUT.write_text(output, encoding='utf-8')
    print(output, end='')


if __name__ == '__main__':
    main()
