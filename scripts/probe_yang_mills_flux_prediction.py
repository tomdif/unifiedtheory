#!/usr/bin/env python3
"""Audit exact quantized-flux algebra for the original nonlinear predictor.

The universal result is the written analytic proof in external/yang_mills/
README.md. These checks do not solve for the selected frame. They verify
identities valid for every commuting base frame with the covariance forced
by the original minimizing branch. Required cutoffs are reported, never
substituted for the accepted kernel's unspecified positive cutoffs.
"""
from __future__ import annotations

import hashlib
import itertools
import json
import math
from pathlib import Path

import mpmath as mp
import numpy as np

from probe_yang_mills_covariant_noise import face_value, parameters, second_moment_cubature
from probe_yang_mills_linearized_blocking import qinv, qmul
from probe_yang_mills_predictor_branch import roll_marginal

ROOT = Path(__file__).resolve().parents[1]
PIN = ROOT/'tmp/ym-20261028-upstream/submissions/openai-20261028/submission'
ONE = np.array([1., 0., 0., 0.])
ORDERS = list(itertools.permutations(range(4)))
SHAPES = [(3, 4), (5, 4), (3, 8), (7, 8)]


def circle(angle):
    angle = np.asarray(angle, dtype=float)
    zero = np.zeros_like(angle)
    return np.stack([np.cos(angle), zero, zero, np.sin(angle)], axis=-1)


def route_units(start, end, order):
    """Integer line integral of A_1(x)=x_0 along an ordered axial route."""
    x = list(start)
    total = 0
    for axis in order:
        if axis == 1:
            total += x[0]*(end[1]-x[1])
        x[axis] = end[axis]
    return int(total)


def route_product(start, end, order, theta):
    """Independent signed-link quaternion multiplication on the same route."""
    x = np.array(start, dtype=int)
    value = ONE.copy()
    for axis in order:
        direction = 1 if end[axis] >= x[axis] else -1
        while x[axis] != end[axis]:
            if direction < 0:
                x[axis] -= 1
            link = circle(theta*x[0]) if axis == 1 else ONE
            value = qmul(value, link if direction > 0 else qinv(link))
            if direction > 0:
                x[axis] += 1
    return value


def axial_checks():
    rng = np.random.default_rng(2026111351)
    active_orders = [order.index(0) < order.index(1) for order in ORDERS]
    assert sum(active_orders) == 12 and len(active_orders) == 24
    rows = []
    for length, depth in SHAPES:
        radius = (depth+3)*length
        sites = [(a, b, 0, 0) for a, b in itertools.product([-radius, radius], repeat=2)]
        sites.append((0, 0, 0, 0))
        largest = 0
        checks = 0
        for x, y, axial, route in itertools.product(sites, sites, ORDERS, ORDERS):
            units = (route_units((0, 0, 0, 0), x, axial)
                     + route_units(x, y, route)
                     - route_units((0, 0, 0, 0), y, axial))
            axial_01 = axial.index(0) < axial.index(1)
            route_01 = route.index(0) < route.index(1)
            if axial_01:
                expected = (x[1] if route_01 else y[1])*(x[0]-y[0])
            else:
                expected = (y[0] if route_01 else x[0])*(y[1]-x[1])
            assert units == expected and abs(units) <= 2*radius**2
            largest = max(largest, abs(units))
            checks += 1
        assert largest == 2*radius**2
        error = 0.
        theta = 2*math.pi/(2048*length)**2
        for _ in range(16):
            x, y = rng.integers(-radius, radius+1, size=(2, 4))
            order = ORDERS[int(rng.integers(24))]
            direct = route_product(x, y, order, theta)
            error = max(error, float(np.linalg.norm(direct-circle(theta*route_units(x, y, order)))))
        assert error < 5e-13
        rows.append(dict(L=length, J=depth, radius=radius, integer_via_checks=checks,
                         exact_largest_via_phase_units=largest, signed_route_products=16,
                         maximum_signed_route_error=error, active_order_multiplicities=[12, 12]))
    return rows


def connector_checks():
    rng = np.random.default_rng(2026111352)
    rows = []
    for length, depth in SHAPES:
        n = 2048*length
        theta = 2*math.pi/n**2
        radius = (depth+3)*length
        error = 0.
        for _ in range(48):
            x = rng.integers(-2*n, 2*n+1, size=4)
            y = rng.integers(-radius, radius+1, size=4)
            # This h is an algebraic test value, NOT a solved selected frame.
            h = circle(rng.uniform(-math.pi, math.pi))
            source = qmul(h, circle(theta*length*x[0]*y[1]))
            for axis in range(4):
                target_x = x.copy()
                target_x[axis] += 1
                target = qmul(h, circle(theta*length*target_x[0]*y[1]))
                start = length*x+y
                end = start.copy()
                end[axis] += length
                travel = route_product(start, end, (axis,)+tuple(i for i in range(4) if i != axis), theta)
                actual = qmul(qmul(source, travel), qinv(target))
                angle = (-theta*length*y[1] if axis == 0 else
                         theta*length**2*x[0]+theta*length*y[0] if axis == 1 else 0.)
                error = max(error, float(np.linalg.norm(actual-circle(angle))))
        assert error < 1e-12
        rows.append(dict(L=length, J=depth, fine_period=n, connector_checks=192,
                         maximum_error=error, commuting_base_frames_are_algebraic_test_values=True,
                         selected_frame_numerically_solved=False))
    return rows


def roll_checks():
    rows = []
    for length, depth in SHAPES:
        locations, weights = roll_marginal(length, depth)
        variance = depth*(length**2-1)/12
        assert abs(weights@locations) < 1e-13
        assert abs(weights@locations**2-variance) < 2e-12
        for theta in [0., 2*math.pi/(2048*length)**2, -.001, .001, .01]:
            base = theta*length**2*17
            uniform = np.arange(-(length//2), length//2+1)
            coefficient = float(np.mean(np.cos(theta*length*uniform))**depth)
            budget = theta**2*length**2*depth*(length**2-1)/24
            assert coefficient >= 1-budget-5e-15 and budget < .5
            maximum = 0.
            for angles, expected_base in [(-theta*length*locations, 0.),
                                           (base+theta*length*locations, base)]:
                values = circle(angles)
                mean = weights@values
                target = coefficient*circle(expected_base)
                maximum = max(maximum, float(np.linalg.norm(mean-target)))
                normalized = mean/np.linalg.norm(mean)
                assert np.linalg.norm(normalized-circle(expected_base)) < 2e-14
                direct_cost = weights@(1-values@normalized)
                assert abs(direct_cost-(1-coefficient)) < 2e-14
            assert maximum < 2e-14
            rows.append(dict(L=length, J=depth, theta=theta, original_roll_variance=variance,
                             real_mean_coefficient=coefficient, predictor_cost_upper_bound=budget,
                             maximum_mean_error=maximum, normalized_mean_check=True))
    return rows


def cover_gauge_units(x, period):
    return int(period*(x[0]//period)*x[1])


def flux_link_units(x, axis, period):
    if axis == 1:
        return int(x[0] % period)
    if axis == 0 and x[0] % period == period-1:
        return int(-period*(x[1] % period))
    return 0


def neighbor(x, axis):
    result = list(x)
    result[axis] += 1
    return tuple(result)


def plaquette_links(x, axes, period):
    theta = 2*math.pi/period**2
    i, j = axes
    edges = [(x, i), (neighbor(x, i), j), (neighbor(x, j), i), (x, j)]
    return np.array([circle(theta*flux_link_units(site, axis, period)) for site, axis in edges])


def seam_checks():
    rows = []
    for length, depth in SHAPES:
        n, m = 2048*length, 2048
        theta = 2*math.pi/n**2
        values = [-2*n-1, -n, -1, 0, 1, n-1, n, 2*n+1]
        integer_checks, edge_error, face_error = 0, 0., 0.
        for x0, x1 in itertools.product(values, repeat=2):
            x = (x0, x1, -1, n)
            for axis in range(4):
                end = neighbor(x, axis)
                landau = x0 if axis == 1 else 0
                gauged = cover_gauge_units(x, n)+landau-cover_gauge_units(end, n)
                periodic = flux_link_units(x, axis, n)
                assert (gauged-periodic) % (n*n) == 0
                direct = qmul(qmul(circle(theta*cover_gauge_units(x, n)), circle(theta*landau)),
                              qinv(circle(theta*cover_gauge_units(end, n))))
                edge_error = max(edge_error, float(np.linalg.norm(direct-circle(theta*periodic))))
                integer_checks += 1
        coarse_values = [-2*m-1, -m, -1, 0, 1, m-1, m, 2*m+1]
        for x0, x1 in itertools.product(coarse_values, repeat=2):
            x = (x0, x1, -1, m)
            lx = tuple(length*v for v in x)
            assert cover_gauge_units(lx, n) == length**2*cover_gauge_units(x, m)
            for axis in range(4):
                end = neighbor(x, axis)
                lend = tuple(length*v for v in end)
                landau_prediction = length**2*x0 if axis == 1 else 0
                actual = cover_gauge_units(lx, n)+landau_prediction-cover_gauge_units(lend, n)
                expected = length**2*flux_link_units(x, axis, m)
                assert (actual-expected) % (n*n) == 0
                integer_checks += 1
            for i, j in itertools.combinations(range(4), 2):
                units = (flux_link_units(x, i, m)+flux_link_units(neighbor(x, i), j, m)
                         -flux_link_units(neighbor(x, j), i, m)-flux_link_units(x, j, m))
                expected = 1 if (i, j) == (0, 1) else 0
                assert (units-expected) % (m*m) == 0
                actual = face_value(plaquette_links(x, (i, j), m))
                target = circle(length**2*theta*expected)
                face_error = max(face_error, float(np.linalg.norm(actual-target)))
                integer_checks += 1
        assert edge_error < 1e-12 and face_error < 1e-12
        rows.append(dict(L=length, J=depth, fine_period=n, coarse_period=m,
                         exact_integer_modular_checks=integer_checks,
                         maximum_cover_gauge_error=edge_error, maximum_predicted_face_error=face_error,
                         negative_and_multiple_wrap_coordinates_checked=True,
                         cover_gauge_falsely_assumed_periodic=False))
    return rows


def action_checks():
    mp.mp.dps = 80
    rows = []
    for length, depth in SHAPES:
        previous = mp.mpf(0)
        for m in [2048, 4096, 8192, 1048576]:
            n = length*m
            theta = 2*mp.pi/n**2
            phi = length**2*theta
            fine = 2*n**4*mp.sin(theta/2)**2
            predicted = 2*m**4*mp.sin(phi/2)**2
            ratio = predicted/fine
            assert 0 < ratio < 1
            if previous:
                assert previous < ratio
            previous = ratio
            frame_budget = 2*((depth+3)*length)**2*theta
            predictor_budget = theta**2*length**2*depth*(length**2-1)/24
            rows.append(dict(L=length, J=depth, fine_period=n, coarse_period=m,
                             fine_angle=mp.nstr(theta, 40), predicted_angle=mp.nstr(phi, 40),
                             sufficient_frame_cutoff_strict_lower_bound=mp.nstr(frame_budget, 40),
                             sufficient_predictor_cutoff_strict_lower_bound=mp.nstr(predictor_budget, 40),
                             predictor_positive_mean_budget_less_than_half=bool(predictor_budget < .5),
                             total_fine_action=mp.nstr(fine, 40), total_predicted_action=mp.nstr(predicted, 40),
                             action_ratio=mp.nstr(ratio, 50), one_minus_action_ratio=mp.nstr(1-ratio, 40),
                             predicted_plaquette_chord_squared=mp.nstr(4*mp.sin(phi/2)**2, 40),
                             all_input_star_displacements_zero_by_previous_analytic_theorem=True,
                             actual_opaque_kernel_cutoffs_numerically_verified=False))
    return rows


def noise_checks():
    indices = np.array(list(itertools.product(range(12), repeat=4)))
    rows = []
    # Moderate periods make the small nonzero excess numerically resolvable.
    # The noise identity holds for any fixed prediction, regardless of branches.
    for alpha in [.1, 1., 16., 128.]:
        points, weights = second_moment_cubature(alpha)
        noise = points[indices]
        mass = np.prod(weights[indices], axis=1)
        a = parameters(alpha)[0]
        for m in [4, 8, 32]:
            phi = 2*math.pi/m**2
            for x in [(0, 0, 0, 0), (m-1, m-1, 0, 0)]:
                prediction = plaquette_links(x, (0, 1), m)
                actual = face_value(qmul(noise, prediction))
                mean = mass@actual
                expected = a**4*circle(phi)
                error = float(np.linalg.norm(mean-expected))
                chord_squared = float(mass@np.sum((actual-ONE)**2, axis=1))
                excess = chord_squared-2*(1-a**4)
                target_excess = a**4*4*math.sin(phi/2)**2
                assert error < 2e-13
                assert abs(excess-target_excess) < 2e-13 and target_excess > 0
                rows.append(dict(alpha=alpha, coarse_period=m, face_origin=x,
                                 cubature_points=len(mass), maximum_mean_error=error,
                                 noisy_chord_squared=chord_squared,
                                 excess_over_flat_prediction=target_excess,
                                 cubature_exact_for_multiaffine_mean=True,
                                 full_noise_law_sampled=False))
    return rows


def main():
    record = dict(status='original_predictor_constant_flux_algebra_checks_passed',
                  axial_routes=axial_checks(), commuting_frame_connectors=connector_checks(),
                  original_roll_means=roll_checks(), cover_gauge_and_seams=seam_checks(),
                  high_precision_actions=action_checks(), original_noise_means=noise_checks(),
                  original_predictor_flux_formula_analytic=True,
                  formula_requires_original_frame_and_best_branch_inequalities=True,
                  opaque_kernel_cutoffs_replaced=False, original_tag_weights_changed=False,
                  pointwise_predicted_curvature_control_by_centered_stars_refuted_analytic=True,
                  volume_uniform_strict_prediction_action_contraction_refuted_analytic=True,
                  original_kernel_conditional_noisy_flux_excess_formula_analytic=True,
                  selected_frame_numerically_solved=False, new_statements_lean_verified=False,
                  full_yang_mills_measure_sampled=False, retained_flux_probability_bounded=False,
                  evolved_law_bounds_proved=False, uniform_scale_iteration_proved=False,
                  mass_gap_proved=False)
    local = ['scripts/probe_yang_mills_flux_prediction.py',
             'scripts/probe_yang_mills_linearized_blocking.py',
             'scripts/probe_yang_mills_predictor_branch.py',
             'scripts/probe_yang_mills_predictor_response.py',
             'scripts/probe_yang_mills_covariant_noise.py',
             'scripts/probe_yang_mills_star_exterior.py',
             'data/yang_mills_star_exterior_diagnostic.json',
             'external/yang_mills/SU2QuaternionBridge.lean',
             'external/yang_mills/QuaternionWeightedMean.lean']
    upstream = ['YM/Lattice/Path.lean', 'YM/Lattice/Route.lean', 'YM/RG/Patch.lean',
                'YM/RG/Block.lean', 'YM/Branch/Transport.lean', 'YM/Branch/Predict.lean',
                'YM/Branch/Uniform.lean', 'YM/Branch/Pick.lean']
    sha = lambda p: hashlib.sha256(p.read_bytes()).hexdigest()
    record['source_sha256'] = {p: sha(ROOT/p) for p in local}
    record['upstream_source_sha256'] = {p: sha(PIN/p) for p in upstream}
    (ROOT/'data/yang_mills_flux_prediction_diagnostic.json').write_text(json.dumps(record, indent=2)+'\n')
    groups = ['axial_routes', 'commuting_frame_connectors', 'original_roll_means',
              'cover_gauge_and_seams', 'high_precision_actions', 'original_noise_means']
    print(json.dumps(dict(status=record['status'], case_groups={p: len(record[p]) for p in groups},
                          mass_gap_proved=False, new_statements_lean_verified=False)))


if __name__ == '__main__':
    main()
