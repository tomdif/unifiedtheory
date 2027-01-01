#!/usr/bin/env python3
"""Check geometric and algebraic inputs to GrowingBlockWeakLimit.txt.

The uniform estimates are analytical. These finite checks do not certify
a numerical onset beta or sample the actual block Gibbs measure.
"""
from fractions import Fraction
import json
import math

import numpy as np

from probe_yang_mills_collective_block_limit import (
    ONE, block_geometry, fix_tree, profile_data, step,
)
from probe_yang_mills_covariant_noise import face_value
from probe_yang_mills_linearized_blocking import qexp, qinv, qmul


def root_path(v, n):
    root = (-1, -1, -1, -1)
    if all(1 <= x <= n-1 for x in v):
        order = [1, 2, 3, 0]
    elif 0 in v:
        last = v.index(0)
        order = [mu for mu in range(4) if mu != last]+[last]
    else:
        first = v.index(n)
        order = [first]+[mu for mu in range(4) if mu != first]
    path, x = [], root
    for mu in order:
        while x[mu] < v[mu]:
            path.append((x, mu))
            x = step(x, mu)
    assert x == v and len(path) <= 6*n
    return path


def logs(field):
    lengths = np.linalg.norm(field[:, 1:], axis=1)
    angles = np.arctan2(lengths, field[:, 0])
    factors = np.divide(angles, lengths, out=np.ones_like(angles), where=lengths > 1e-15)
    return factors[:, None]*field[:, 1:]


def rooted_vector(field, data, profile):
    hol = face_value(field[data['faces']])
    vector = np.zeros(3)
    for p, path in profile['paths'].items():
        transport = ONE.copy()
        for e in path:
            transport = qmul(transport, field[e])
        vector += profile['f'][p]*qmul(qmul(transport, hol[p]), qinv(transport))[1:]
    return vector


def checks():
    rng = np.random.default_rng(2026111509)
    path_rows, action_rows, expansion_rows = [], [], []
    for n in [3, 4]:
        data, profile = block_geometry(n), None
        profile = profile_data(data)
        field = np.tile(ONE, (len(data['edges']), 1))
        field[:data['inside_count']] = qexp(rng.normal(size=(data['inside_count'], 3)))
        fixed = fix_tree(field, data)
        vertices = set()
        for x, mu in data['edge_keys'][:data['inside_count']]:
            vertices.add(x)
            vertices.add(step(x, mu))
        max_error, longest = 0., 0
        paths = {}
        for v in sorted(vertices):
            path, value = root_path(v, n), ONE.copy()
            for key in path:
                e = data['edges'].get(key)
                # An edge not in the finite touched-face inventory is exterior.
                if e is not None:
                    if e < data['inside_count']:
                        assert e in data['tree']
                    value = qmul(value, fixed[e])
            paths[v] = path
            max_error = max(max_error, float(np.max(abs(value-ONE))))
            longest = max(longest, len(path))
        assert max_error < 2e-14
        loop_max = max(len(paths[x])+1+len(paths[step(x, mu)])
                       for x, mu in data['edge_keys'][:data['inside_count']])
        assert loop_max <= 13*n
        path_rows.append(dict(side=n, vertices=len(vertices), longest_root_path=longest,
                              longest_link_loop=loop_max, maximum_path_holonomy_error=max_error))
        for scale in [.001, .01, .1, 1.]:
            original = np.tile(ONE, (len(data['edges']), 1))
            original[:data['inside_count']] = qexp(scale*rng.normal(size=(data['inside_count'], 3)))
            reduced = fix_tree(original, data)
            a = logs(reduced[:data['inside_count']])
            action = float(np.sum(1-face_value(reduced[data['faces']])[:, 0]))
            norm2 = float(np.sum(a*a))
            assert norm2 <= 600000*n**8*action
            action_rows.append(dict(side=n, scale=scale, principal_log_norm2=norm2,
                                    action=action, observed_log2_over_action=norm2/action,
                                    proved_global_comparison_constant=600000*n**8))
        direction = rng.normal(size=(data['inside_count'], 3))
        direction[data['tree']] = 0.
        direction /= np.linalg.norm(direction)
        for scale in [.002, .01, .05, .5, 2.]:
            a = scale*direction
            full = np.zeros((len(data['edges']), 3))
            full[:data['inside_count']] = a
            moved = qexp(full)
            action = float(np.sum(1-face_value(moved[data['faces']])[:, 0]))
            quadratic = float(np.sum(a*(data['hessian']@a))/2)
            action_error = abs(action-quadratic)
            assert action_error <= 8*scale**3
            linear_vector = profile['ell']@a
            vector_error = float(np.linalg.norm(rooted_vector(moved, data, profile)-linear_vector))
            assert vector_error <= 72*n**6*scale**2
            expansion_rows.append(dict(side=n, principal_log_norm=scale,
                                       actual_action_remainder=action_error,
                                       proved_cubic_upper_bound=8*scale**3,
                                       rooted_vector_remainder=vector_error,
                                       proved_vector_upper_bound=72*n**6*scale**2))
    power = Fraction(1, 100)
    exponents = dict(radius_over_sqrt_beta=6*power-Fraction(1, 2),
                     density_error=18*power-Fraction(1, 2),
                     relative_variance_error=38*power-Fraction(1, 2),
                     scaled_quotient_error=44*power-Fraction(1, 2))
    assert all(v < 0 for v in exponents.values())
    assert exponents['scaled_quotient_error'] == -Fraction(3, 50)
    margin = 135/4-8*math.pi**2/3
    assert margin > 0
    return dict(status='passed', exterior_tree_paths=path_rows,
                action_log_comparison=action_rows, Taylor_remainders=expansion_rows,
                beta_exponents={k:str(v) for k,v in exponents.items()},
                threshold_margin_coefficient=margin,
                window='3 <= n <= beta^(1/100), for sufficiently large beta',
                window_proved_analytically=True,
                numerical_beta_onset_certified=False,
                Wilson_measure_sampled=False,
                larger_growing_block_sizes_controlled=False,
                physical_mass_gap_proved=False,
                physical_gaplessness_proved=False,
                lean_verified=False)


if __name__ == '__main__':
    print(json.dumps(checks(), indent=2))
