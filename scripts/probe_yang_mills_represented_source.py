#!/usr/bin/env python3
"""Check geometry and estimates for the original represented source density.

The source theorem consumes Rep.Lawful / Selected bounds. Numerical fields,
activities and budget values below are comparisons, not a constructed history.
No actual nonlinear lift trajectory or mass-gap certificate is computed.
"""
import functools
import hashlib
import itertools
import json
import math
from pathlib import Path

import numpy as np

from probe_yang_mills_linearized_blocking import qexp, qinv, qmul
from probe_yang_mills_covariant_noise import face_value

ROOT = Path(__file__).resolve().parents[1]
PIN = ROOT/'tmp/ym-20261028-upstream/submissions/openai-20261028/submission'
ONE = np.array([1., 0., 0., 0.])
FACES = list(itertools.combinations(range(4), 2))
CG = 128


def separation(x, y, period):
    d = abs(np.asarray(x)-np.asarray(y)) % period
    return int(np.minimum(d, period-d).max())


def cover_checks():
    rows = []
    rng = np.random.default_rng(2026111404)
    for radius, count, mode in itertools.product([1, 2], [1, 2, 4], ['line', 'bent']):
        period = 64
        centers = [np.array([period-2, 3, period-1, 5])]
        for _ in range(count-1):
            offset = np.array([2*radius+1, 0, 0, 0]) if mode == 'line' else rng.integers(-2*radius-1, 2*radius+2, 4)
            if not np.any(offset):
                offset[0] = 1
            centers.append((centers[-1]+offset) % period)
        centers = sorted(set(tuple(c) for c in centers))
        cube = np.array(list(itertools.product(range(-radius, radius+1), repeat=4)))
        union = {tuple((np.asarray(c)+d) % period) for c in centers for d in cube}
        steps = list(itertools.product([-1, 0, 1], repeat=4))
        visited = {next(iter(union))}
        stack = list(visited)
        while stack:
            at = stack.pop()
            for step in steps:
                to = tuple((at[j]+step[j]) % period for j in range(4))
                if to in union and to not in visited:
                    visited.add(to)
                    stack.append(to)
        assert visited == union
        points = np.array(list(union))
        diameter = 0
        for axis in range(4):
            v = np.unique(points[:, axis])
            distance = abs(v[:, None]-v[None, :])
            diameter = max(diameter, int(np.minimum(distance, period-distance).max()))
        bound = (2*radius+1)*len(centers)-1
        assert diameter <= bound
        rows.append(dict(period=period, native_ball_radius=radius, centers=len(centers),
                         union_sites=len(union), max_distance_graph_connected=True,
                         union_diameter=diameter, native_connected_cover_diameter_bound=bound,
                         geometry=mode, four_dimensional_periodic_geometry=True))
    return rows


def flat_gauge_checks():
    rows = []
    relative = np.array(list(itertools.product(range(-2, 3), repeat=4)))
    support = set(map(tuple, relative))
    for period, angle, anchor_mode in itertools.product([24, 48], [.03, .2, None], [0, 1]):
        time = 1/(4*period) if angle is None else angle
        anchor = np.zeros(4, int) if anchor_mode == 0 else np.array([period-1, 1, period-2, 2])
        flat_links = qexp(np.array([[0., 0., time], [0., 0., 0.], [0., 0., 0.], [0., 0., 0.]]))
        worst = 0.
        links = 0
        for at in relative:
            physical = (anchor+at) % period
            lift = (physical-anchor+period//2) % period-period//2
            frame = qexp(np.array([0., 0., time*lift[0]]))
            for axis in range(4):
                to = at+np.eye(4, dtype=int)[axis]
                if tuple(to) not in support:
                    continue
                target = (anchor+to) % period
                target_lift = (target-anchor+period//2) % period-period//2
                other = qexp(np.array([0., 0., time*target_lift[0]]))
                transformed = qmul(qmul(frame, flat_links[axis]), qinv(other))
                worst = max(worst, float(np.linalg.norm(transformed-ONE)))
                links += 1
        holonomy = qexp(np.array([0., 0., period*time]))
        assert worst < 3e-14 and 10*2 < period
        rows.append(dict(period=period, angle=time, chart_anchor=anchor.tolist(), chart_radius=2,
                         internal_edges_checked=links, local_flat_gauge_error=worst,
                         winding_holonomy_chord=float(np.linalg.norm(holonomy-ONE)),
                         global_winding_holonomy_not_discarded=True))
    return rows


def small_curvature_checks():
    rows = []
    basis = np.eye(4, dtype=int)
    for period, amplitude, radius in itertools.product([24, 48], [.001, .003], [1, 2]):
        threshold = .5
        epsilon = (4*np.pi*amplitude+2*amplitude**2)/period**2
        assert 4*CG*epsilon*(radius+1)**2 <= threshold and 10*radius < period
        anchor = np.array([period-2, 1, period-1, 3])

        @functools.lru_cache(None)
        def original_link(at, axis):
            x = (anchor+np.asarray(at)) % period
            v = np.zeros(3)
            v[axis % 3] = amplitude/period*np.cos(2*np.pi*(x[axis]+x[(axis+1) % 4])/period)
            return qexp(v)

        @functools.lru_cache(None)
        def frame(at):
            if not any(at):
                return ONE
            axis = max(i for i in range(4) if at[i])
            sign = 1 if at[axis] > 0 else -1
            previous = tuple(at[j]-(sign if j == axis else 0) for j in range(4))
            edge = original_link(previous, axis) if sign > 0 else qinv(original_link(at, axis))
            return qmul(frame(previous), edge)

        coordinates = list(itertools.product(range(-radius, radius+1), repeat=4))
        support = set(coordinates)
        logs = {}
        max_weighted = 0.
        for at in coordinates:
            for axis in range(4):
                to = tuple(np.asarray(at)+basis[axis])
                if to not in support:
                    continue
                value = qmul(qmul(frame(at), original_link(at, axis)), qinv(frame(to)))
                sine = np.linalg.norm(value[1:])
                logarithm = value[1:]*math.atan2(sine, value[0])/sine if sine else np.zeros(3)
                logs[at, axis] = logarithm
                distance = max(abs(i) for i in at)
                max_weighted = max(max_weighted, float(np.linalg.norm(logarithm)/(epsilon*(1+distance)**2)))
        assert max_weighted < CG
        maximum_angle = max(float(np.linalg.norm(v)) for v in logs.values())
        assert 4*maximum_angle <= threshold
        face_logarithms, face_originals = [], []
        for at in itertools.product(range(-radius-1, radius+2), repeat=4):
            for i, j in FACES:
                labels = [(at, i), (tuple(np.asarray(at)+basis[i]), j),
                          (tuple(np.asarray(at)+basis[j]), i), (at, j)]
                face_logarithms.append([logs.get(label, np.zeros(3)) for label in labels])
                face_originals.append([original_link(*label) for label in labels])
        face_logarithms = np.asarray(face_logarithms)
        original_chord = float(np.linalg.norm(face_value(np.asarray(face_originals))-ONE, axis=-1).max())
        assert original_chord <= epsilon+2e-13
        interpolated_chords = []
        for s in [0., .25, .5, 1.]:
            chord = float(np.linalg.norm(face_value(qexp(s*face_logarithms))-ONE, axis=-1).max())
            assert chord <= threshold and chord <= 4*maximum_angle+2e-13
            interpolated_chords.append(chord)
        # A local quartic plaquette payload has zero first and second jets at identity.
        at = (0, 0, 0, 0)
        labels = [(at, 0), (tuple(basis[0]), 1), (tuple(basis[1]), 0), (at, 1)]
        value_original = (1-face_value(np.array([original_link(*e) for e in labels]))[0])**2
        value_gauged = (1-face_value(qexp(np.array([logs[e] for e in labels])))[0])**2
        assert abs(value_original-value_gauged) < 1e-22
        maximum_direction = threshold*4
        payload_cap = max([4., *[2*(4*maximum_direction)**k+(8*maximum_direction)**k for k in range(1, 7)]])
        scaled_direction = CG*epsilon/threshold
        taylor_bound = payload_cap*scaled_direction**2/2
        assert abs(value_gauged) <= taylor_bound
        rows.append(dict(period=period, radius=radius, amplitude=amplitude,
                         original_global_curvature_upper_bound=float(epsilon), sampled_curvature=original_chord,
                         maximum_log_to_curvature_distance_squared_ratio=max_weighted,
                         proved_geometric_constant=CG, maximum_local_log_norm=maximum_angle,
                         healthy_interpolation_chords=interpolated_chords, threshold=threshold,
                         normalized_direction_factor=float(scaled_direction),
                         comparison_quartic_payload_value=float(value_gauged),
                         comparison_quartic_payload_taylor_bound=float(taylor_bound),
                         payload_not_a_selected_activity_family=True,
                         zero_extension_outside_internal_edges_included=True))
    return rows


def winding_payload_checks():
    rows = []
    for ball_radius, multiplier in itertools.product([1, 2], [4, 8, 16]):
        period = (2*ball_radius+1)*multiplier
        exponent, delta, threshold, power, order = .7, .05, .5, 2, 6
        native_cover = multiplier  # Projection lower bound and equally spaced cover coincide.
        direction_cap = threshold*(1+period//2)**power
        derivative_factor = max(2., max(1., period*direction_cap)**order)
        b = delta*math.exp(-exponent*native_cover)
        coefficient = b/derivative_factor
        angle = .25/period
        log_ratio = -coefficient*(1-math.cos(period*angle))
        flat_bound = period**4*delta*math.exp(-exponent*period/(10*(2*ball_radius+1)))
        assert abs(log_ratio) <= b <= flat_bound
        rows.append(dict(period=period, native_ball_radius=ball_radius,
                         exact_cover_number_of_full_winding_circle=native_cover,
                         payload_coefficient=coefficient, derivative_cap=b,
                         nonzero_flat_holonomy_log_ratio=log_ratio, represented_flat_bound=flat_bound,
                         gauge_invariant_winding_payload_not_a_selected_history=True))
    return rows


def budget_checks():
    rows = []
    for bits, a in itertools.product([20, 24, 28, 32, 36, 40], [1., 10.]):
        period = 2**bits
        hat_beta = 1e10+math.log(period/4)
        monitor = math.exp(math.log(math.log(hat_beta))**2)
        threshold = monitor/math.sqrt(hat_beta)
        delta = hat_beta**(-11/10)
        ball_radius = math.ceil(math.log(hat_beta)**2)
        exponent, paths, direct, order = 1., 3., .5, 9
        loop = 2*monitor**(1/order)
        epsilon = a/period**2
        radius = min(period/20, math.sqrt(threshold/(2048*epsilon)))
        assert radius >= 1 and threshold <= 1 and epsilon <= threshold
        assert 4*CG*epsilon*(radius+1)**2 <= threshold
        path_bound = a*a*(3*hat_beta*(direct+paths**2)+loop)+hat_beta*paths*(a**3/period**2+a**4/period**4)
        short_activity = 8192*delta*a*a/threshold**2
        log_tail = 4*math.log(period)+math.log(delta)-exponent*radius/(2*ball_radius+1)
        log_flat = 4*math.log(period)+math.log(delta)-exponent*period/(10*(2*ball_radius+1))
        assert delta/threshold**2 <= 1
        rows.append(dict(period=period, curvature_numerator=a, hat_beta=hat_beta,
                         threshold=threshold, native_ball_radius=ball_radius,
                         localization_radius=radius, path_channel_absolute_bound=path_bound,
                         short_regular_activity_bound=short_activity,
                         log_large_support_activity_bound=log_tail,
                         log_flat_source_bound=log_flat,
                         parameter_evaluation_not_a_constructed_calendar=True))
    return rows


def main():
    groups = dict(native_cover_geometry=cover_checks(), flat_local_gauges=flat_gauge_checks(),
                  small_curvature_local_gauges=small_curvature_checks(),
                  winding_payload_comparisons=winding_payload_checks(), source_budget_evaluations=budget_checks())
    local = ['scripts/probe_yang_mills_represented_source.py',
             'scripts/probe_yang_mills_linearized_blocking.py',
             'scripts/probe_yang_mills_covariant_noise.py',
             'scripts/probe_yang_mills_slow_lift_volume.py',
             'data/yang_mills_slow_lift_volume_diagnostic.json']
    upstream = ['YM/RG/History.lean', 'YM/RG/PathActions.lean', 'YM/RG/Activities.lean',
                'YM/RG/ActivityBounds.lean', 'YM/RG/Masks.lean', 'YM/Lattice/Support.lean',
                'YM/Lattice/Scale.lean', 'YM/Gauge/Curvature.lean', 'YM/Gauge/Colors.lean']
    sha = lambda p: hashlib.sha256(p.read_bytes()).hexdigest()
    record = dict(status='represented_source_diagnostics_passed', **groups,
                  source_sha256={p: sha(ROOT/p) for p in local},
                  upstream_source_sha256={p: sha(PIN/p) for p in upstream},
                  original_represented_density_format_retained=True,
                  native_connected_cover_tail_bound_analytic=True,
                  actual_flat_source_bound_conditional_on_original_lawful_representation=True,
                  flat_source_bound_uniform_along_selected_calendar_analytic=True,
                  su2_small_curvature_source_bound_conditional_on_original_lawful_representation=True,
                  fixed_shape_slow_flux_paired_source_bound_without_small_alpha_gate_analytic=True,
                  selected_history_constructed=False,
                  calendar_uniform_original_lift_curvature_numerator_bound_proved=False,
                  full_retained_background_or_gauge_chart_coverage_proved=False,
                  original_nonlinear_lift_trajectory_numerically_integrated=False,
                  actual_selected_density_numerically_evaluated=False,
                  new_statements_lean_verified=False, mass_gap_proved=False)
    (ROOT/'data/yang_mills_represented_source_diagnostic.json').write_text(json.dumps(record, indent=2)+'\n')
    print(json.dumps(dict(status=record['status'], cases={k: len(v) for k, v in groups.items()}, mass_gap_proved=False)))


if __name__ == '__main__':
    main()
