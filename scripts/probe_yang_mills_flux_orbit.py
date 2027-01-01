#!/usr/bin/env python3
"""Audit tree-coordinate transport for an entire constant-flux gauge orbit.

The original Haar prior is preserved by fixing tree links and rotating the
other links conditionally on that tree. The orbit probability bound is an
analytic change-of-variables and sphere-covering argument, not Monte Carlo.
"""
from __future__ import annotations

from fractions import Fraction
import hashlib
import itertools
import json
import math
from pathlib import Path

import numpy as np

from probe_yang_mills_covariant_noise import face_value
from probe_yang_mills_flux_instability import background, move, wide_direction, faces
from probe_yang_mills_linearized_blocking import qexp, qinv, qmul

ROOT = Path(__file__).resolve().parents[1]
PIN = ROOT/'tmp/ym-20261028-upstream/submissions/openai-20261028/submission'
ONE = np.array([1., 0., 0., 0.])


def tree_mask(n, dimension):
    mask = np.zeros((n,)*dimension+(dimension,), dtype=bool)
    for axis in range(dimension):
        index = (0,)*axis+(slice(0, n-1),)+(slice(None),)*(dimension-axis-1)+(axis,)
        mask[index] = True
    assert int(mask.sum()) == n**dimension-1
    return mask


def tree_frame(u):
    n, dimension = len(u), u.shape[-2]
    h = np.broadcast_to(ONE, (n,)*dimension+(4,)).copy()
    for axis in reversed(range(dimension)):
        for coordinate in range(1, n):
            parent = (0,)*axis+(coordinate-1,)+(slice(None),)*(dimension-axis-1)
            child = (0,)*axis+(coordinate,)+(slice(None),)*(dimension-axis-1)
            h[child] = qmul(h[parent], u[parent+(axis, slice(None))])
    return h


def gauge(u, h):
    return np.stack([qmul(qmul(h, u[..., axis, :]), qinv(np.roll(h, -1, axis=axis)))
                     for axis in range(u.shape[-2])], axis=-2)


def tree_coordinates(u):
    h = tree_frame(u)
    return h, gauge(u, h)


def lift(u2, dimension):
    if dimension == 2:
        return u2.copy()
    assert dimension == 4
    n = len(u2)
    result = np.broadcast_to(ONE, (n, n, n, n, 4, 4)).copy()
    result[..., :2, :] = u2[:, :, None, None, :, :]
    return result


def action(u):
    value = 0.
    for i, j in itertools.combinations(range(u.shape[-2]), 2):
        links = np.stack([u[..., i, :], np.roll(u[..., j, :], -1, axis=i),
                          np.roll(u[..., i, :], -1, axis=j), u[..., j, :]], axis=-2)
        value += float(.5*np.sum((face_value(links)-ONE)**2))
    return value


def template(n, dimension=2):
    base, _ = background(n)
    endpoint = move(base, wide_direction(n), 1/(4*n))
    _, endpoint_tree = tree_coordinates(endpoint)
    multiplier = qmul(endpoint_tree, qinv(base))
    multiplier[tree_mask(n, 2)] = ONE
    return lift(base, dimension), lift(endpoint_tree, dimension), lift(multiplier, dimension)


def transport(u, multiplier):
    """Exact conditional rotations; original tree coordinates are untouched."""
    h = tree_frame(u)
    local = qmul(qmul(qinv(h)[..., None, :], multiplier), h[..., None, :])
    result = qmul(local, u)
    mask = tree_mask(len(u), u.shape[-2])
    result[mask] = u[mask]
    return result


def random_units(rng, shape):
    values = rng.normal(size=shape+(4,))
    return values/np.linalg.norm(values, axis=-1)[..., None]


def endpoint_checks():
    rows = []
    for n in [8, 12, 16, 32, 64, 128]:
        base, end, multiplier = template(n)
        raw_end = move(base, wide_direction(n), 1/(4*n))
        mask = tree_mask(n, 2)
        assert np.max(np.linalg.norm(base[mask]-ONE, axis=-1)) < 1e-15
        assert np.max(np.linalg.norm(end[mask]-ONE, axis=-1)) < 1e-12
        assert np.max(np.linalg.norm(qmul(multiplier, base)-end, axis=-1)) < 1e-12
        curvature = float(np.linalg.norm(faces(raw_end)-ONE, axis=-1).max())
        assert curvature <= 10/n**2
        nonwrapping = float(np.linalg.norm(end[:, :-1, 1, :]-ONE, axis=-1).max())
        assert nonwrapping <= 10/n
        nonwrap_multiplier = float(np.linalg.norm(multiplier[:, :-1, 1, :]-ONE, axis=-1).max())
        assert nonwrap_multiplier <= 17/n
        total_rotation = float(n*n*np.linalg.norm(multiplier-ONE, axis=-1).sum())
        assert total_rotation <= 21*n**3
        drop = n*n*(action(base)-action(end))
        invariant_error = n*n*abs(action(raw_end)-action(end))
        assert drop >= 11/96 and invariant_error < 2e-8
        rows.append(dict(period=n, full_4d_action_drop=drop,
                         endpoint_tree_gauge_action_error=invariant_error,
                         maximum_endpoint_curvature_chord=curvature,
                         maximum_nonwrapping_vertical_tree_link_chord=nonwrapping,
                         maximum_nonwrapping_multiplier_chord=nonwrap_multiplier,
                         full_4d_sum_multiplier_chords=total_rotation,
                         rotation_sum_over_period_cubed=total_rotation/n**3))
    return rows


def tree_transport_checks():
    rng = np.random.default_rng(2026111371)
    rows = []
    for dimension, n in [(2, 4), (2, 8), (2, 12), (4, 4), (4, 6), (4, 8)]:
        base, endpoint, multiplier = template(n, dimension)
        mask = tree_mask(n, dimension)
        for mode in ['random', 'near_flux']:
            shape = (n,)*dimension+(dimension,)
            u = random_units(rng, shape) if mode == 'random' else qmul(qexp(.03*rng.normal(size=shape+(3,))), base)
            h, q = tree_coordinates(u)
            transformed = transport(u, multiplier)
            recovered = transport(transformed, qinv(multiplier))
            _, q_transformed = tree_coordinates(transformed)
            inverse_error = float(np.linalg.norm(recovered-u, axis=-1).max())
            coordinate_error = float(np.linalg.norm(q_transformed-qmul(multiplier, q), axis=-1).max())
            assert np.array_equal(transformed[mask], u[mask])
            assert inverse_error < 2e-12 and coordinate_error < 2e-12
            gauge_values = random_units(rng, (n,)*dimension)
            root = (0,)*dimension
            _, q_gauged = tree_coordinates(gauge(u, gauge_values))
            root_conjugated = qmul(qmul(gauge_values[root], q), qinv(gauge_values[root]))
            residual_error = float(np.linalg.norm(q_gauged-root_conjugated, axis=-1).max())
            gauge_values[root] = ONE
            equivariant_error = float(np.linalg.norm(transport(gauge(u, gauge_values), multiplier)
                                                      -gauge(transformed, gauge_values), axis=-1).max())
            assert residual_error < 2e-12 and equivariant_error < 2e-12
            action_error = abs(action(u)-action(q))
            assert action_error < 2e-8
            rows.append(dict(dimension=dimension, period=n, field_type=mode,
                             tree_edges=int(mask.sum()), off_tree_edges=int(mask.size-mask.sum()),
                             inverse_error=inverse_error, coordinate_transport_error=coordinate_error,
                             residual_root_conjugation_error=residual_error,
                             based_gauge_equivariance_error=equivariant_error,
                             gauge_action_error=action_error,
                             tree_links_preserved_exactly=True))
    return rows


def conditional_rotation_checks():
    rng = np.random.default_rng(2026111372)
    rows = []
    n, dimension = 4, 4
    _, _, multiplier = template(n, dimension)
    u = random_units(rng, (n,)*dimension+(dimension,))
    h = tree_frame(u)
    rotations = qmul(qmul(qinv(h)[..., None, :], multiplier), h[..., None, :])
    rotations = rotations[~tree_mask(n, dimension)]
    for rotation in rotations[rng.choice(len(rotations), 32, replace=False)]:
        matrix = qmul(rotation, np.eye(4)).T
        orthogonal_error = float(np.max(abs(matrix.T@matrix-np.eye(4))))
        determinant = float(np.linalg.det(matrix))
        assert orthogonal_error < 2e-13 and abs(determinant-1) < 2e-13
        rows.append(dict(orthogonality_error=orthogonal_error, determinant=determinant,
                         conditional_left_rotation_only=True))
    return rows


def orbit_neighborhood_checks():
    rng = np.random.default_rng(2026111373)
    rows = []
    for n in [4, 6, 8]:
        dimension = 4
        base, _, multiplier = template(n, dimension)
        for radius in [.01, 1/(2**18*n**4)]:
            g = random_units(rng, (n,)*dimension)
            center = gauge(base, g)
            direction = rng.normal(size=center.shape[:-1]+(3,))
            direction /= np.linalg.norm(direction, axis=-1)[..., None]
            u = qmul(qexp(radius*direction), center)
            _, q = tree_coordinates(u)
            root = (0,)*dimension
            q_center = qmul(qmul(g[root], base), qinv(g[root]))
            physical_distance = float(np.linalg.norm(u-center, axis=-1).max())
            coordinate_distance = float(np.linalg.norm(q-q_center, axis=-1).max())
            assert coordinate_distance <= (8*n-7)*physical_distance+3e-13
            if radius < .001:
                assert coordinate_distance <= 1/(2**15*n**3)+3e-13
            rows.append(dict(period=n, physical_link_distance=physical_distance,
                             rooted_coordinate_distance_to_known_orbit_point=coordinate_distance,
                             tree_lipschitz_factor=8*n-7))
    return rows


def total_rotation_lipschitz_checks():
    rng = np.random.default_rng(2026111374)
    rows = []
    for n in [4, 6, 8]:
        _, _, multiplier = template(n, 4)
        mask = tree_mask(n, 4)
        for epsilon in [.005, .03]:
            _, q = tree_coordinates(random_units(rng, (n, n, n, n, 4)))
            direction = rng.normal(size=q.shape[:-1]+(3,))
            direction /= np.linalg.norm(direction, axis=-1)[..., None]
            v = qmul(qexp(epsilon*direction), q)
            v[mask] = ONE
            distance = float(np.linalg.norm(q-v, axis=-1).max())
            gain_q = action(q)-action(qmul(multiplier, q))
            gain_v = action(v)-action(qmul(multiplier, v))
            bound = 24*distance*float(np.linalg.norm(multiplier-ONE, axis=-1).sum())
            assert abs(gain_q-gain_v) <= bound+1e-10
            rows.append(dict(period=n, coordinate_chord_distance=distance,
                             mixed_action_difference=abs(gain_q-gain_v), bound=bound))
    return rows


def color_orbit_checks():
    rng = np.random.default_rng(2026111375)
    base, _ = background(8)
    rows = []
    for _ in range(32):
        colors = random_units(rng, (2,))
        axes = qmul(qmul(colors, np.array([0., 0., 0., 1.])), qinv(colors))[..., 1:]
        first = qmul(qmul(colors[0], base), qinv(colors[0]))
        second = qmul(qmul(colors[1], base), qinv(colors[1]))
        orbit_distance = float(np.linalg.norm(first-second, axis=-1).max())
        sphere_distance = float(np.linalg.norm(axes[0]-axes[1]))
        expected = float(np.abs(base[..., 3]).max())*sphere_distance
        assert abs(orbit_distance-expected) < 2e-14 and orbit_distance <= sphere_distance+2e-14
        rows.append(dict(orbit_distance=orbit_distance, color_sphere_distance=sphere_distance,
                         exact_lipschitz_identity_error=abs(orbit_distance-expected)))
    return rows


def scalar_budgets():
    curvature = 3*Fraction(22, 7)+Fraction(1, 2)
    assert curvature < 10
    rotation = 10+7+4
    assert rotation == 21
    loss = Fraction(24*rotation, 2**14)
    gain = Fraction(11, 96)-loss
    assert gain == Fraction(515, 6144) and gain > Fraction(1, 16)
    assert 16*(2**15)**2 == 2**34
    rows = []
    for n in [8, 64, 2048, 4096]:
        for power in [1, 4, 10]:
            beta = 16*((6+power)*math.log(n)+34*math.log(2))
            log_bound = 34*math.log(2)+6*math.log(n)-beta/16
            assert abs(log_bound+power*math.log(n)) < 5e-13
            rows.append(dict(period=n, target_inverse_volume_power=power, sufficient_beta=beta,
                             log_probability_bound=log_bound))
    return dict(even_period_onset=8, curvature_chord_constant=10,
                sum_multiplier_chords_bound='21*N^3', mixed_action_lipschitz_bound='504*N^3*epsilon',
                rooted_ball_radius='1/(2^14*N^3)', guaranteed_gain=str(gain),
                rooted_orbit_tube_radius='1/(2^15*N^3)',
                physical_gauge_orbit_tube_radius='1/(2^18*N^4)',
                sphere_net_bound='16/rho^2', net_count_bound='2^34*N^6',
                gauge_orbit_probability_bound='min(1,2^34*N^6*exp(-beta/16))',
                translated_six_plane_family_probability_bound='min(1,6*2^34*N^8*exp(-beta/16))',
                inverse_power_coupling_condition='beta>=16*((6+p)*log(N)+34*log(2))', rows=rows)


def main():
    record = dict(status='tree_transport_and_flux_gauge_orbit_checks_passed',
                  endpoint_templates=endpoint_checks(), tree_transports=tree_transport_checks(),
                  conditional_rotations=conditional_rotation_checks(),
                  physical_to_rooted_neighborhoods=orbit_neighborhood_checks(),
                  total_rotation_lipschitz=total_rotation_lipschitz_checks(),
                  residual_color_orbits=color_orbit_checks(), scalar_budgets=scalar_budgets(),
                  tree_preserving_conditional_haar_map_analytic=True,
                  full_flux_gauge_orbit_tube_probability_bound_analytic=True,
                  exponentially_large_vertex_gauge_net_used=False,
                  input_dependent_gauge_fixing_assumed_haar_without_proof=False,
                  all_retained_backgrounds_probability_bounded=False,
                  evolved_density_transport_cost_bounded=False,
                  accepted_calendar_coupling_condition_verified=False,
                  original_rg_kernel_modified=False, new_statements_lean_verified=False,
                  wilson_probability_sampled=False, evolved_law_bound_proved=False, mass_gap_proved=False)
    local = ['scripts/probe_yang_mills_flux_orbit.py',
             'scripts/probe_yang_mills_flux_instability.py',
             'data/yang_mills_flux_instability_diagnostic.json',
             'scripts/probe_yang_mills_flux_prediction.py',
             'scripts/probe_yang_mills_covariant_noise.py',
             'scripts/probe_yang_mills_linearized_blocking.py',
             'external/yang_mills/SU2QuaternionBridge.lean']
    upstream = ['YM/Wilson/Law.lean', 'YM/Lattice/Path.lean', 'YM/Lattice/Faces.lean']
    sha = lambda p: hashlib.sha256(p.read_bytes()).hexdigest()
    record['source_sha256'] = {p: sha(ROOT/p) for p in local}
    record['upstream_source_sha256'] = {p: sha(PIN/p) for p in upstream}
    (ROOT/'data/yang_mills_flux_orbit_diagnostic.json').write_text(json.dumps(record, indent=2)+'\n')
    groups = ['endpoint_templates', 'tree_transports', 'conditional_rotations',
              'physical_to_rooted_neighborhoods', 'total_rotation_lipschitz', 'residual_color_orbits']
    print(json.dumps(dict(status=record['status'], cases={k: len(record[k]) for k in groups},
                          scalar_coupling_cases=len(record['scalar_budgets']['rows']),
                          mass_gap_proved=False, new_statements_lean_verified=False)))


if __name__ == '__main__':
    main()
