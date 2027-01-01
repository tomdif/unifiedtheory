#!/usr/bin/env python3
"""Audit finite path bridges and original-noise flat-slice identities.

The all-size recovery theorem in the integration README imports the vertex
collision bound proved by Benjamini--Pemantle--Peres. Enumerated/random test
paths here are NOT samples of that EIT law. Numerical samples do not prove
its tail bound, a Selected history, an adaptive transport, or the mass gap.
"""
from __future__ import annotations

import hashlib
import itertools
import json
import math
from pathlib import Path

import numpy as np
from scipy.special import ive

from probe_yang_mills_covariant_noise import second_moment_cubature
from probe_yang_mills_flux_instability import action, background, move, wide_direction
from probe_yang_mills_flux_orbit import lift, random_units
from probe_yang_mills_global_axis_response import original_noise
from probe_yang_mills_linearized_blocking import qexp, qinv, qmul
from probe_yang_mills_rooted_escape import direction, symmetric_gain

ROOT = Path(__file__).resolve().parents[1]
PIN = ROOT/'tmp/ym-20261028-upstream/submissions/openai-20261028/submission'
ONE = np.array([1., 0., 0., 0.])
COLOR = np.array([0., 0., 0., 1.])


def bridge(word):
    """Embed a positive Z^3 path, then reflect time and reverse the prefix."""
    vertex = np.zeros(3, dtype=int)
    original = [tuple(vertex)]
    point = np.zeros(3, dtype=int)
    prefix = [tuple(point)]
    for step in word:
        dy, dz = (1 if step == 0 else -1), (1 if step == 1 else -1)
        for axis, sign in [(1, dy), (2, dz), (0, 1)]:
            point = point.copy()
            point[axis] += sign
            prefix.append(tuple(point))
        vertex = vertex.copy()
        vertex[step] += 1
        original.append(tuple(vertex))
    reflected = [(2*len(word)-p[0], p[1], p[2]) for p in reversed(prefix[:-1])]
    return original, prefix+reflected


def edges(vertices, period=None):
    result = []
    for start, end in zip(vertices, vertices[1:]):
        delta = np.array(end)-start
        assert np.abs(delta).sum() == 1
        axis = int(np.flatnonzero(delta)[0])
        sign = int(delta[axis])
        source = start if sign == 1 else end
        if period is not None:
            source = tuple(int(x) % period for x in source)
        result.append(((tuple(source), axis), sign))
    return result


def check_pair(first, second):
    original, path = first
    other_original, other_path = second
    ee, ff = edges(path), edges(other_path)
    left = {e: (i, sign) for i, (e, sign) in enumerate(ee)}
    right = {e: (i, sign) for i, (e, sign) in enumerate(ff)}
    assert len(left) == len(ee) and len(right) == len(ff)
    common = left.keys() & right.keys()
    half = len(ee)//2
    first_common = sum(left[e][0] < half for e in common)
    assert len(common) == 2*first_common
    for e in common:
        i, sign = left[e]
        assert right[e] == (i, sign)
        if i < half:
            block, micro = divmod(i, 3)
            original_index = block+(micro != 0)
            assert original[original_index] == other_original[original_index]
    collisions = len(set(original) & set(other_original))
    assert len(common) <= 6*collisions
    return len(common), collisions


def geometry_checks():
    rng = np.random.default_rng(2026111410)
    rows = []
    for r in range(1, 6):
        paths = [bridge(w) for w in itertools.product(range(3), repeat=r)]
        maximum_excess = -math.inf
        for first, second in itertools.product(paths, repeat=2):
            shared, collisions = check_pair(first, second)
            maximum_excess = max(maximum_excess, shared-6*collisions)
        for _, path in paths:
            assert path[0] == (0, 0, 0) and path[-1] == (2*r, 0, 0)
            assert len(path)-1 == 6*r
            assert all(0 <= t <= 2*r and abs(y) <= r and abs(z) <= r for t, y, z in path)
        rows.append(dict(kind='exhaustive_words',prefix_length=r,paths=len(paths),
                         ordered_pairs=len(paths)**2,maximum_intersection_bound_excess=maximum_excess))
    for r in [8, 32, 128, 512]:
        for _ in range(20):
            first = bridge(rng.integers(0, 3, r))
            second = bridge(rng.integers(0, 3, r))
            check_pair(first, second)
            check_pair(first, first)
        rows.append(dict(kind='random_geometry_only',prefix_length=r,ordered_pairs=40))
    return rows


def embed_path(path, origin, axes):
    result = []
    for p in path:
        point = list(origin)
        for axis, coordinate in zip(axes, p):
            point[axis] += coordinate
        result.append(tuple(point))
    return result


def flux_link(edge, period):
    source, axis = edge
    x, y = source[:2]
    theta = 2*math.pi/period**2
    angle = theta*x if axis == 1 else -theta*period*y if axis == 0 and x == period-1 else 0.
    return np.array([math.cos(angle), 0., 0., math.sin(angle)])


def path_product(ee, links):
    result = ONE.copy()
    for edge, sign in ee:
        value = links[edge]
        result = qmul(result, value if sign == 1 else qinv(value))
    return result


def unit(value):
    norm = np.linalg.norm(value, axis=-1, keepdims=True)
    assert np.all(norm > 1e-14), 'Degenerate test; theorem uses an equivariant random fallback.'
    return value/norm


def square_legs(period, word):
    n = period//2
    _, path = bridge(word)
    assert 2*len(word) == n
    return [embed_path(path, origin, axes) for origin, axes in [
        ((0, 0, 0, 0), (0, 2, 3)), ((n, 0, 0, 0), (1, 2, 3)),
        ((0, n, 0, 0), (0, 2, 3)), ((0, 0, 0, 0), (1, 2, 3))]]


def square_product(values):
    return qmul(qmul(qmul(values[0], values[1]), qinv(values[2])), qinv(values[3]))


def torus_checks():
    rng = np.random.default_rng(2026111411)
    rows = []
    for n in [4, 8, 12, 16, 32, 128]:
        r = n//4
        words = list(itertools.product(range(3), repeat=r)) if r <= 4 else rng.integers(0, 3, (30, r))
        worst = 0.
        for word in words:
            products = []
            for vertices in square_legs(n, word):
                mod_vertices = [tuple(c % n for c in p) for p in vertices]
                assert len(set(mod_vertices)) == len(vertices)
                ee = edges(vertices, n)
                assert len({e for e, _ in ee}) == len(ee)
                links = {e: flux_link(e, n) for e, _ in ee}
                products.append(path_product(ee, links))
            worst = max(worst, float(np.linalg.norm(square_product(products)-COLOR)))
        assert worst < 2e-13
        rows.append(dict(period=n,paths_per_leg=len(words),maximum_flux_square_error=worst))
    return rows


def pair_expectation(ee, ff, centers, alpha):
    """Exact degree-two contraction in each independent original noise.

    Shared edges must occur at the same index with the same orientation.
    The 12-node cubature exactly matches the original first/second moments;
    it is not used as a substitute law for nonlinear normalized estimates.
    """
    points, weights = second_moment_cubature(alpha)
    a = float(ive(2, alpha)/ive(1, alpha))
    value = ONE.copy()
    for (e, sign), (f, other_sign) in reversed(list(zip(ee, ff))):
        if e == f:
            assert sign == other_sign
            observed = qmul(points, centers[e])
            if sign == -1:
                observed = qinv(observed)
            value = weights@qmul(qmul(observed, value), qinv(observed))
        else:
            left = centers[e] if sign == 1 else qinv(centers[e])
            right = centers[f] if other_sign == 1 else qinv(centers[f])
            value = a*a*qmul(qmul(left, value), qinv(right))
    return value


def moment_checks():
    rng = np.random.default_rng(2026111412)
    rows = []
    for r, alpha in itertools.product([1, 2, 4, 8], [1., 8., 64.]):
        worst = 0.
        for index in range(16):
            first = bridge(rng.integers(0, 3, r))
            second = first if index == 0 else bridge(rng.integers(0, 3, r))
            shared, _ = check_pair(first, second)
            ee, ff = edges(first[1]), edges(second[1])
            vertices = sorted(set(first[1]+second[1]))
            frames = dict(zip(vertices, random_units(rng, (len(vertices),))))
            centers = {}
            for (source, axis), _ in ee+ff:
                target = list(source)
                target[axis] += 1
                centers[(source, axis)] = qmul(frames[source], qinv(frames[tuple(target)]))
            a = float(ive(2, alpha)/ive(1, alpha))
            expected = a**(12*r-2*shared)*ONE
            error = float(np.linalg.norm(pair_expectation(ee, ff, centers, alpha)-expected))
            worst = max(worst, error)
        assert worst < 2e-13
        rows.append(dict(prefix_length=r,alpha=alpha,pairs=16,maximum_exact_pair_moment_error=worst))
    return rows


def recovery_checks():
    rng = np.random.default_rng(2026111413)
    rows = []
    count = 4096
    for n, alpha in itertools.product([4, 8, 12], [16., 64., 256.]):
        r = n//4
        words = list(itertools.product(range(3), repeat=r))
        paths = [square_legs(n, word) for word in words]
        ee = [[edges(p[leg], n) for p in paths] for leg in range(4)]
        all_edges = sorted({e for leg in ee for path in leg for e, _ in path})
        noise = original_noise(rng, (count, len(all_edges)), alpha)
        centers = np.array([flux_link(e, n) for e in all_edges])
        observed = qmul(noise, centers)
        links = {e: observed[:, i] for i, e in enumerate(all_edges)}
        a = float(ive(2, alpha)/ive(1, alpha))
        flat_paths = [bridge(w) for w in words]
        intersections = np.array([[check_pair(p, q)[0] for q in flat_paths] for p in flat_paths])
        exact_variance = float(np.mean(a**(-2*intersections))-1)
        raw = [sum(path_product(path, links) for path in leg)/len(words) for leg in ee]
        estimates = [unit(value) for value in raw]
        targets = [ONE, COLOR, ONE, ONE]
        worst_z = 0.
        for value, estimate, target in zip(raw, estimates, targets):
            errors = np.sum((a**(-3*n/2)*value-target)**2, axis=-1)
            # Bridge length is 3*(n/2), since the square side has length n/2.
            se = errors.std(ddof=1)/math.sqrt(count)
            worst_z = max(worst_z, abs(errors.mean()-exact_variance)/max(se, 1e-15))
            assert np.all(np.sum((estimate-target)**2, axis=-1) <= 4*errors+2e-13)
        assert worst_z < 7
        holonomy = square_product(estimates)
        axis = unit(holonomy[:, 1:])
        axis_error = np.sum((axis-np.array([0., 0., 1.]))**2, axis=-1)
        leg_error = sum(np.sum((value-target)**2, axis=-1) for value, target in zip(estimates, targets))
        assert np.all(axis_error <= 16*leg_error+2e-13)
        vertices = sorted({tuple(c % n for c in p) for item in paths for leg in item for p in leg})
        frames = dict(zip(vertices, random_units(rng, (len(vertices),))))
        changed = {}
        for e in all_edges:
            source, dimension = e
            target = list(source)
            target[dimension] = (target[dimension]+1) % n
            changed[e] = qmul(qmul(frames[source], links[e][:8]), qinv(frames[tuple(target)]))
        changed_estimates = [unit(sum(path_product(path, changed) for path in leg)/len(words)) for leg in ee]
        changed_axis = unit(square_product(changed_estimates)[:, 1:])
        root = frames[(0, 0, 0, 0)]
        original_axis = np.c_[np.zeros(8), axis[:8]]
        predicted_axis = qmul(qmul(root, original_axis), qinv(root))[:, 1:]
        covariance_error = float(np.max(abs(changed_axis-predicted_axis)))
        assert covariance_error < 3e-13
        rows.append(dict(period=n,alpha=alpha,samples=count,paths_per_leg=len(words),
                         test_path_law='uniform finite words, NOT the BPP EIT law',
                         exact_debiased_leg_mse=exact_variance,maximum_mse_standard_errors=worst_z,
                         empirical_axis_mse=float(axis_error.mean()),maximum_gauge_covariance_error=covariance_error))
    return rows


def frame_path(origin, axis, distance, detours, word):
    assert len(word) == distance//2
    _, path = bridge(word)
    vertices = embed_path(path, origin, (axis,)+tuple(detours))
    if distance % 2:
        target = list(vertices[-1])
        target[axis] += 1
        vertices.append(tuple(target))
    return vertices


def frame_checks():
    rng = np.random.default_rng(2026111414)
    rows = []
    for n in [4, 8, 16, 64]:
        worst = 0.
        targets = [(n-1,)*4, (0,)*4]+[tuple(x) for x in rng.integers(0, n, (48, 4))]
        for target in targets:
            origin = (0, 0, 0, 0)
            all_product = ONE.copy()
            for axis, detours in [(1, (2, 3)), (2, (1, 3)), (3, (1, 2)), (0, (2, 3))]:
                distance = target[axis]
                vertices = frame_path(origin, axis, distance, detours, rng.integers(0, 3, distance//2))
                ee = edges(vertices, n)
                assert len({e for e, _ in ee}) == len(ee)
                assert len({tuple(c % n for c in p) for p in vertices}) == len(vertices)
                product = path_product(ee, {e: flux_link(e, n) for e, _ in ee})
                all_product = qmul(all_product, product)
                origin = vertices[-1]
            assert origin == target
            worst = max(worst, float(np.linalg.norm(all_product-ONE)))
        assert worst < 1e-14
        rows.append(dict(period=n,vertices=len(targets),maximum_predicted_frame_error=worst))
    return rows


def rough_phase_checks():
    """Close frames with exact color axes need not retain the action gain.

    These are deterministic comparison frames, not a claimed distribution
    of errors of the path estimator. Only the insufficiency of pointwise
    accuracy alone is tested.
    """
    rows = []
    for n, delta in itertools.product([4, 8, 12, 32, 64, 128, 256], [.01, .03, .1]):
        base, _ = background(n)
        charged = wide_direction(n)
        time = 1/(4*n)
        original_gain = action(base)-.5*(action(move(base, charged, time))+action(move(base, charged, -time)))
        magnitudes = abs(charged)
        cost = 2*math.sin(2*delta)**2*n*n*float(np.sum(np.sin(time*magnitudes)**2))
        lower = n*n*math.sin(2*delta)**2/32
        assert cost >= lower-1e-14
        direct_error = None
        if n <= 12:
            field = lift(base, 4)
            tangent = direction(n, 4)
            angles = delta*((-1.)**np.arange(n)-1)
            h = qexp(np.stack([np.zeros(n), np.zeros(n), angles], axis=-1))[None, None, :, None, :]
            rotated = qmul(qmul(qinv(h)[..., None, :], tangent), h[..., None, :])
            measured = symmetric_gain(field, rotated)
            direct_error = abs(measured-(original_gain-cost))
            assert direct_error < 2e-10
            assert np.max(abs(qmul(qmul(qinv(h), COLOR), h)-COLOR)) < 2e-15
        rows.append(dict(period=n,phase_amplitude=delta,maximum_frame_squared_error=4*math.sin(delta)**2,
                         color_axis_squared_error=0.,unrotated_gain=original_gain,
                         extra_transverse_action=cost,extra_action_lower=lower,
                         rotated_gain=original_gain-cost,direct_4d_identity_error=direct_error,
                         actual_path_estimator_error_sample=False))
    assert any(r['rotated_gain'] < 0 for r in rows)
    return rows


def main():
    groups = dict(bridge_geometry=geometry_checks(),torus_geometry=torus_checks(),
                  exact_pair_moments=moment_checks(),finite_noise_examples=recovery_checks(),
                  reconstructed_frame_geometry=frame_checks(),rough_phase_obstruction=rough_phase_checks())
    local = ['scripts/probe_yang_mills_flat_slice_recovery.py',
             'scripts/probe_yang_mills_covariant_noise.py','scripts/probe_yang_mills_flux_orbit.py',
             'scripts/probe_yang_mills_global_axis_response.py','scripts/probe_yang_mills_linearized_blocking.py',
             'scripts/probe_yang_mills_flux_instability.py','scripts/probe_yang_mills_flux_prediction.py',
             'scripts/probe_yang_mills_noise_transport.py','scripts/probe_yang_mills_rooted_escape.py']
    record = dict(status='flat_slice_recovery_checks_passed',**groups,
                  proof_status='analytic argument using a cited EIT theorem, not Lean verified',
                  source_sha256={p:hashlib.sha256((ROOT/p).read_bytes()).hexdigest() for p in local},
                  upstream_source_sha256={p:hashlib.sha256((PIN/p).read_bytes()).hexdigest()
                                         for p in ['YM/Lattice/Scale.lean','YM/RG/History.lean','YM/RG/Block.lean']},
                  primary_sources=['https://arxiv.org/pdf/math/9701227','https://arxiv.org/abs/1706.08561'],
                  bpp_vertex_collision_bound_imported=True,bpp_path_law_numerically_sampled=False,
                  uniform_period_root_axis_recovery_on_unit_flux_orbit_analytic=True,
                  uniform_period_pointwise_frame_recovery_on_unit_flux_orbit_analytic=True,
                  pointwise_frame_accuracy_alone_insufficient_for_action_gain_analytic=True,
                  actual_path_estimator_spatial_error_controlled=False,
                  small_plaquette_general_predictor_recovery_proved=False,
                  adaptive_haar_transport_constructed=False,old_tree_alignment_mean_bounded=False,
                  actual_evolved_posterior_curvature_bounded=False,selected_history_constructed=False,
                  full_wilson_measure_sampled=False,new_statements_lean_verified=False,mass_gap_proved=False)
    (ROOT/'data/yang_mills_flat_slice_recovery_diagnostic.json').write_text(json.dumps(record, indent=2)+'\n')
    print(json.dumps(dict(status=record['status'],cases={k:len(v) for k,v in groups.items()},mass_gap_proved=False)))


if __name__ == '__main__':
    main()
