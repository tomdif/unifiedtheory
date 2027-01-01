#!/usr/bin/env python3
"""Rational cut estimates, fixed-coupling star inputs and small transfer tests."""
from argparse import ArgumentParser
from fractions import Fraction as F
from math import exp, isqrt, log, sqrt, sinh
from itertools import product, combinations
import json
from pathlib import Path
from random import Random

ROOT = Path(__file__).resolve().parents[1]
DATA = ROOT/'data'/'wilson_cut_information.json'
EPS = F(1, 200)
ZETA = F(1, 10000)
TARGET = F(9369, 10000)
OLD = F(207, 10000)
SCALE = 10**12


def check(ok, msg):
    if not ok:
        raise ArithmeticError(msg)


def upward(x, scale=SCALE):
    return -((-x.numerator*scale)//x.denominator)


def root_upper(x):
    return F(isqrt((x.numerator*SCALE**2)//x.denominator)+1, SCALE)


def nlog_bounds(p):
    # -log p = 2 atanh((1-p)/(1+p)), geometrically bounded remainder.
    check(0 < p <= 1, 'log range')
    r = (1-p)/(1+p)
    lo = 2*sum(r**j/j for j in range(1, 26, 2))
    return lo, lo+2*r**27/(27*(1-r*r))


def threshold():
    lo, hi = nlog_bounds(TARGET)
    dl, dh = nlog_bounds(1-2*EPS**2)
    a, b = lo/2-2*dh, hi/2-2*dl
    digits = 10**8
    n = int(a*digits)
    check(n == 3248936 and n <= a*digits and b*digits < n+1, 'cut threshold')
    return dict(relative_error='0.005', target='0.9369', fit_plus_zeta='0.03248936',
                divergence_upper_1e12=upward(dh), combined_upper_1e12=upward(2*dh))


def star_bound(b, k, alpha, s, rho, dual=False):
    # e^x >= sum through degree 144, with rational arithmetic.
    n = 4*s
    x = (s-F(1, 2))*alpha
    check(n >= k+3 and (dual or 2*s >= k+3), 'tube embedding')
    check(0 < alpha < 1 and 3*b/2 < 1-alpha, '6g exp(alpha) < 1')
    check(x > 0 and s*alpha > 4 and 0 < rho < 1, 'monotonicity')
    term = total = F(1)
    for j in range(1, 145):
        term *= x/j
        total += term
    # e^(-2*s*alpha) <= total^(-2). Bound both marginal forcing sums.
    coefficient = 64*(s+1+1/alpha) if dual else 24/(1-1/total**2)
    I = F(upward(coefficient*b*n**3/((1-rho)*total)), SCALE)
    _, D = nlog_bounds(1-2*EPS**2)
    loss = 2*EPS*root_upper(2*I)
    bound = D+2*ZETA+(I+loss)/(1-EPS)**2
    check(bound < OLD, 'fitted information budget')
    return dict(n=n, s=s, k=k, alpha=str(alpha), rho=str(rho), I_upper_1e9=upward(I, 10**9),
                fit_plus_zeta_upper_1e9=upward(bound, 10**9))


def fixed_couplings():
    src = json.loads((ROOT/'data'/'wilson_star_gap.json').read_text())
    widths = {'0.413': (100, 82), '0.4177': (100, 113), '0.420': (256, 156),
              '0.421': (512, 258), '0.4215': (512, 304), '0.422': (1024, 632)}
    rows = {}
    for rec in src['rows']:
        b = rec['beta']
        k, s = widths[b]
        c = next(r for r in rec['certificates'] if r['length'] == k)
        check(max(c['spatial_up_1e9'], c['temporal_up_1e9']) < 999990000,
              'star contraction')
        rho = F(max(c['spatial_up_1e9'], c['temporal_up_1e9']), 10**9)
        rows[b] = star_bound(F(b), k, F(c['rate']), s, rho)
    check(rows.keys() == widths.keys(), 'star row coverage')
    return rows


def gemini_implications():
    # Treat these printed dual hypotheses as inputs, never as verified here.
    rows = {}
    for b, k, a in (('0.4220', 2048, '.175'), ('0.4225', 2560, '.145'),
                    ('0.4230', 4096, '.110'), ('0.4235', 6144, '.065'),
                    ('0.4238', 16384, '.025')):
        rows[b] = star_bound(F(b), k, F(a), k//4+1, F('0.99999'), True)
    return rows


def positive_transfer_tests():
    # A positive PSD amplitude and a dominated symmetric one. Include zero
    # entries after restriction and a nonuniform marginal.
    rng = Random(211219)
    count = 0
    for d in (2, 4, 8):
        for eps in (.005, .07, .35, 1.):
            for _ in range(8):
                B = [[rng.random()**3 for _ in range(d)] for _ in range(d)]
                A = [[sum(u*v for u, v in zip(x, y)) for y in B] for x in B]
                g = [[0.]*d for _ in range(d)]
                norm = sum(x*x for row in A for x in row)
                p = [[x*x/norm for x in row] for row in A]
                for i in range(d):
                    for j in range(i+1):
                        r = 1-eps*rng.random()
                        if eps == 1. and i != j:
                            r = 0.
                        g[i][j] = g[j][i] = p[i][j]*r*r
                acc = sum(map(sum, g))
                err2 = sum((sqrt(x)-sqrt(y))**2 for w, z in zip(g, p)
                           for x, y in zip(w, z))
                q = [[x/acc for x in row] for row in g]
                mp, mq = list(map(sum, p)), list(map(sum, q))
                I = J = IQ = D = upper = 0.
                for i in range(d):
                    for j in range(d):
                        x, y = p[i][j], q[i][j]
                        t = log(x/(mp[i]*mp[j]))
                        I += x*t
                        J += y*t
                        if y:
                            D += y*log(y/x)
                            IQ += y*log(y/(mq[i]*mq[j]))
                    upper += mq[i]*log(mq[i]/mp[i])
                tol = 1e-11
                check(abs(IQ + 2*upper - D - J) < tol, 'marginal cancellation')
                check(acc*J <= I+2*sqrt(2*err2*max(I, 0))+tol, 'negative tail')
                if err2 < .5:
                    check(D <= -log(1-2*err2)+tol, 'quadratic KL')
                pure = sum(sum(sqrt(p[i][j]*p[k][j]) for j in range(d))**2
                           for i in range(d) for k in range(d))
                check(pure+tol >= exp(-2*(D+IQ)), 'product variational comparison')
                count += 1
    return count


def pin_weights():
    comparisons = 0
    for s, rate in product((3, 4, 17, 101), (.025, .065, .35)):
        for half in (0., .5):
            approx = sum(exp(-rate*(abs(i+half)+abs(i+half-s)))
                         for i in range(-1300, s+1301))
            main = s + (1+2/(exp(2*rate)-1) if half == 0 else 1/sinh(rate))
            check(abs(approx*exp(rate*s)-main) < 1e-10, 'image convolution')
            check(main <= s+1+1/rate, 'image bound')
            for t in range(2*s):
                x = t+half
                d = abs(x-s)
                w = (exp(-rate*d)+exp(-rate*(2*s-d)))/(1-exp(-2*rate*s))
                check(w+1e-13 >= exp(-rate*d), 'periodic forcing')
                comparisons += 1
    return comparisons


def clock_cut():
    # Requires U(4;5,5,5) <= 3063/10^6. Use the parameter before the clock
    # moves, after the three spatial enlargements in WILSON_SWARM_820 §3.
    t, g, k = 359, F(21, 1000), F(306, 100)
    check(g*(t+1) > 1 and g*t+3 > 10, 'tail domain')
    check(g*t+k > 10, 'pre-clock order')
    x = g*t+k
    term = total = F(1)
    for j in range(1, 100):
        term = term*x/j
        total += term
    info = (t+1)/total
    d = nlog_bounds(1-2*EPS**2)[1]
    fit = 2*ZETA+d+(info+2*EPS*root_upper(2*info))/(1-EPS)**2
    check(info < F(8979, 10**6) and fit < F(10673, 10**6), 'pre-clock seed')
    # The extended 0.820 replay verifies B using 54 earlier clocks and a tail.
    B = F(29614, 10**6)
    centered = 2*ZETA+d+B+2*EPS*root_upper(2*B/(1-B))/(1-EPS)**2
    check(centered < F(3236, 10**5), 'centered information transfer')
    return dict(extended_clock_minimum_side=104, extended_seed_upper_1e8=300221,
                centered_fit_1e12=upward(centered), extended_information_upper_1e6=29614,
                minimum_side=2*(t+1), seed_upper_1e6=3063,
                information_upper_1e12=upward(info), fit_with_zeta_upper_1e12=upward(fit))


def patch_checks():
    # Gaussian curl in a 4D box of side 3. Orthonormalize the sparse curl
    # columns after removing the interior gradient. No random Wilson data.
    L = 3

    def step(x, i):
        return tuple(y+(k == i) for k, y in enumerate(x))

    def edges(x, i, j):
        return (((x, i), 1), ((step(x, i), j), 1),
                ((step(x, j), i), -1), ((x, j), -1))

    def interior(x):
        return all(0 < t < L for t in x)

    faces = [(x, i, j) for x in product(range(L+1), repeat=4)
             for i, j in combinations(range(4), 2) if x[i] < L and x[j] < L]
    columns = {}
    for k, (x, i, j) in enumerate(faces):
        for (v, ax), sign in edges(x, i, j):
            if interior(v) or interior(step(v, ax)):
                columns.setdefault((v, ax), {})[k] = sign
    check(len(columns) == 4*L*(L-1)**3, 'Dirichlet edge count')
    basis = []
    for col in columns.values():
        z = dict(col)
        for h in basis:
            c = sum(v*z.get(k, 0) for k, v in h.items())
            if abs(c) > 1e-14:
                for k, v in h.items():
                    z[k] = z.get(k, 0)-c*v
        norm = sqrt(sum(x*x for x in z.values()))
        if norm > 1e-10:
            basis.append({k: v/norm for k, v in z.items()})
    check(len(basis) == (3*L+1)*(L-1)**3, 'Dirichlet rank')
    middle = [k for k, (x, i, j) in enumerate(faces) if all(t == 1 for t in x)]
    diagonals = [sum(h.get(k, 0)**2 for h in basis) for k in middle]
    check(len(diagonals) == 6 and min(diagonals) > 0 and
          max(diagonals) <= .5+1e-11, 'interior diagonal')
    check(max(diagonals)-min(diagonals) < 1e-11, 'orientation symmetry')

    # Contract the quadratic quaternion term against independent colors.
    # For independent scalar contractions of either link, only equal
    # colors are paired and the cross product has zero corresponding entry.
    rng = Random(122226)
    checks = 0
    for _ in range(32):
        logs = [[rng.randrange(-20, 21) for _ in range(3)] for _ in range(4)]
        w = [rng.randrange(-20, 21) for _ in range(4)]
        for axis in range(3):
            h = [[int(c == axis)*w[k] for c in range(3)] for k in range(4)]

            def cross(a, b):
                return [a[(i+1) % 3]*b[(i+2) % 3]-a[(i+2) % 3]*b[(i+1) % 3]
                        for i in range(3)]
            y = sum(cross(logs[j], h[k])[axis]+cross(h[j], logs[k])[axis]
                    for j, k in combinations(range(4), 2))
            check(y == 0, 'color trace')
            checks += 1
    return dict(faces=len(faces), columns=len(columns), rank=len(basis),
                interior_diagonals=len(middle), color_contractions=checks)


def run():
    return dict(threshold=threshold(), zeta='0.0001', star=fixed_couplings(),
                periodic_weights=pin_weights(), patch=patch_checks(),
                conditional_clock_cut=clock_cut(),
                positive_transfer_examples=positive_transfer_tests(),
                conditional_on_gemini_dual=gemini_implications(),
                scope='The star rows use existing fixed-coupling comparisons. No continuum estimate is assumed.')


if __name__ == '__main__':
    parser = ArgumentParser(description=__doc__)
    parser.add_argument('--write', action='store_true')
    out = json.dumps(run(), indent=2, sort_keys=True)+'\n'
    if parser.parse_args().write:
        DATA.write_text(out)
    else:
        print(out, end='')
