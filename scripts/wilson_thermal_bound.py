#!/usr/bin/env python3
"""Checks for WILSON_THERMAL_BOUND.md. No continuum mass is estimated."""
if not __debug__:
    raise RuntimeError('Run without -O to enable the checks.')

import os
for name in ('OPENBLAS_NUM_THREADS', 'VECLIB_MAXIMUM_THREADS', 'MKL_NUM_THREADS', 'OMP_NUM_THREADS'):
    os.environ[name] = '1'

import argparse
import itertools
import json
import math
from pathlib import Path

import numpy as np


OUTPUT = Path(__file__).resolve().parents[1] / 'data' / 'wilson_thermal_bound.json'


def masks(side):
    """Four omitted sets. Every elementary square has all four colors."""
    choices = [z for z in itertools.product(range(2), repeat=3) if sum(z) % 2 == 0]

    def selected(x, i, z):
        j, k = (i+1) % 3, (i+2) % 3
        return (x[j]+z[j]) % 2 == 0 and (x[k]+z[k]) % 2 == 1

    def shift(x, i):
        return tuple((c+int(j == i)) % side for j, c in enumerate(x))

    points = list(itertools.product(range(side), repeat=3))
    colors = {}
    for x in points:
        for i in range(3):
            tag, = [j for j, z in enumerate(choices) if selected(x, i, z)]
            colors[x, i] = tag
    for x in points:
        for i, j in itertools.combinations(range(3), 2):
            edges = [(x, i), (x, j), (shift(x, i), j), (shift(x, j), i)]
            assert sorted(colors[e] for e in edges) == list(range(4))
    counts = [list(colors.values()).count(i) for i in range(4)]
    assert counts == [3*side**3//4]*4
    return dict(side=side, faces=3*side**3, color_counts=counts)


def normalize(x):
    return x / np.linalg.norm(x)


def trial_rotation(a, b):
    """Two quaternion trajectories, length three. All coordinates are unit."""
    s, v = (a+b)/2, (a-b)/2
    r, t = np.linalg.norm(v[1]), np.linalg.norm(v[2])
    # Complete the two orthonormal pairs even for equal or antipodal samples.
    def pair(i):
        if np.linalg.norm(s[i]) > 1e-13:
            x = normalize(s[i])
        else:
            x = np.linalg.svd(v[i:i+1])[2][-1]
        if np.linalg.norm(v[i]) > 1e-13:
            y = normalize(v[i])
        else:
            y = np.linalg.svd(x[None])[2][-1]
        return x, y

    s1, u = pair(1)
    s2, w = pair(2)
    n = np.linalg.svd(np.array([s1, u, s2]))[2][-1]
    proj = n - (n@w)*w - (n@s2)*s2
    if np.linalg.norm(proj) < 1e-12:
        m = np.linalg.svd(np.array([w, s2]))[2][-1]
    else:
        m = normalize(proj)
    assert n@m + 1e-10 >= abs(u@w)
    costs = []
    for sign in (-1, 1):
        coeff = sign*math.sqrt(3)/2
        nv = np.array([v[0], v[1]/2+coeff*r*n, -v[2]/2+coeff*t*m, -v[3]])
        c, d = s + nv, s - nv
        for z in (c, d):
            assert np.max(abs(np.linalg.norm(z, axis=1)-1)) < 1e-10
        assert np.max(abs((c+d)-(a+b))) < 1e-10
        assert np.max(abs(a[0]-c[0])) < 1e-10 and np.max(abs(b[3]-c[3])) < 1e-10

        def action(path):
            return float((path[:-1]*path[1:]).sum())

        costs.append(action(a)+action(b)-action(c)-action(d))
    assert sum(costs)/2 < 3+1e-9
    return min(costs)


def rotations():
    rng = np.random.default_rng(32984)
    cases = 3000
    largest = -10.
    for _ in range(cases):
        a, b = [[normalize(x) for x in rng.normal(size=(4, 4))] for _ in range(2)]
        largest = max(largest, trial_rotation(np.array(a), np.array(b)))
    a = np.tile([1., 0., 0., 0.], (4, 1))
    aligned = trial_rotation(a, -a)
    assert abs(aligned-3) < 1e-12 and abs(trial_rotation(a, a)) < 1e-12
    return dict(random_pairs=cases, largest_random_cost=largest, antipodal_cost=aligned)


def conditional_info(weights):
    law = weights / weights.sum()
    den = law.sum(axis=1, keepdims=True)*law.sum(axis=0, keepdims=True)
    return float((law*np.log(law*law.sum(axis=(0, 1), keepdims=True)/den)).sum())


def sign_test(beta, h):
    """Two unfrozen center spins of a spatial face with a temporal kinetic term.

    This finite analog exercises the entropy manipulations. The angle proof
    is specific to continuous SU(2) and is never used in this check.
    """
    cuts = np.array(list(itertools.product((-1., 1.), repeat=2)))
    spatial = cuts[:, 0]*cuts[:, 1]
    K = np.exp(beta*(cuts@cuts.T + (spatial[:, None]+spatial[None, :])/2))
    K /= np.linalg.eigvalsh(K)[-1]
    period, r, u = 44, 13, 7
    power = [np.linalg.matrix_power(K, j) for j in range(period+1)]
    Z = np.trace(power[-1])

    def H(j):
        return float((power[j]*power[period-j]*np.log(power[j])).sum()/Z)

    def J(t, delta):
        v = period - t - delta
        return conditional_info(power[t][:, :, None]*power[delta][None, :, :]*power[v][:, None, :])

    def slab(length, color, gap):
        matrices = []
        for row in itertools.product((-1., 1.), repeat=length+1):
            mat = np.diag((cuts[:, color] == row[0]).astype(float))
            for bit in row[1:]:
                mat = (mat@K)*(cuts[:, color] == bit)
            matrices.append(mat@power[gap])
        return np.array(matrices)

    # H_j-H_s is a conditional KL against the Perron chain.
    v = abs(np.linalg.eigh(K)[1][:, -1])
    marginal = np.diag(power[-1])/Z
    for j in range(1, period):
        W = power[period-j]*power[j]/np.diag(power[-1])[:, None]
        Q = power[period-j]*v[None, :]/v[:, None]
        value = float(np.sum(marginal[:, None]*W*np.log(W/Q)))
        assert -1e-12 < value and abs(value - H(j) + H(period)) < 1e-12
        if 2 <= j <= period-2:
            bound = math.log(np.trace(power[j//2])/Z)/(j-j//2)
            assert J(j, 1) <= bound + 1e-12
    exact = J(r, u)
    check = H(r)-H(r+u)-H(period-u)+H(period)
    assert abs(exact-check) < 1e-12
    small = J(r-2*h, 1)
    extended = J(r-2*h, u+h)
    assert -1e-12 < extended-exact <= 2*h*small+1e-12
    eps = 4*beta*math.tanh(beta)**(h-1)
    projected = []
    for j, k in itertools.product(range(2), repeat=2):
        A = slab(h, 0, r-2*h)
        B = slab(h, j, u-h)
        C = slab(2*h, k, period-r-u-h)
        weights = np.einsum('aij,bjk,cki->abc', A, B, C, optimize=True)
        assert abs(weights.sum()-Z) < 1e-11
        value = conditional_info(weights)
        assert exact - 2*h*small - 6*eps - 1e-12 <= value <= exact + 3*h*small + 2*eps + 1e-12
        projected.append(value)
    return dict(beta=beta, h=h, exact=exact, extended=extended, one_tick=small,
                projected_range=[min(projected), max(projected)])


def scales():
    """Display the conservative sufficient slab width. Natural logarithms."""
    slope = 11/(3*math.pi**2)
    assert 1.5*slope < .56
    rows = []
    for logD in (10, 50, 100, 200, 300, 500, 1000):
        beta = slope*logD
        d3 = 3*beta+6+4*math.log(8)+6*math.log1p(2*beta)
        # P=8, require eps <= 1/D. 1-tanh(x)>=exp(-2x).
        log_count = math.log(3*8**3/4) + 3*logD
        growth = math.log(math.log(4*beta) + log_count + logD)
        single = 2*beta + growth
        triple = math.log(3) + d3/2 + growth
        # h=1+ceil(exp(single)) or h=1+3*ceil(exp(triple)/3).
        upper = min(single+math.log1p(2*math.exp(-single)),
                    triple+math.log1p(4*math.exp(-triple)))
        rows.append(dict(log_D=logD, beta=beta, log_width_over_D_upper=upper-logD,
                         better_block=1 if single <= triple else 3))
    return dict(slope=slope, width_exponent=1.5*slope, P=8, tolerance='1/D', examples=rows)


def run():
    return dict(masks=[masks(j) for j in (4, 6, 8)], rotations=rotations(),
                sign_tests=[sign_test(beta, h) for beta in (.6, 1.25, 1.6) for h in (1, 2, 4)],
                scales=scales())


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--write', action='store_true')
    args = parser.parse_args()
    out = json.dumps(run(), indent=2, allow_nan=False)+'\n'
    if args.write:
        OUTPUT.write_text(out)
    print(out, end='')
