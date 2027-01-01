#!/usr/bin/env python3
"""Check the gauge-selection reduction for a paired density transport.

The SU2 two-link loop is a solvable comparison, not the original four-
dimensional Selected law. Quadrature checks identities, not a mass gap.
"""
import hashlib
import itertools
import json
import math
from pathlib import Path

import numpy as np
from scipy import sparse
from scipy.integrate import quad
from scipy.sparse.linalg import spsolve
from scipy.special import ive, roots_jacobi

from probe_yang_mills_flux_instability import background, wide_direction
from probe_yang_mills_linearized_blocking import qexp, qinv, qmul

ROOT = Path(__file__).resolve().parents[1]
PIN = ROOT/'tmp/ym-20261028-upstream/submissions/openai-20261028/submission'


def log_h(radius):
    r = np.asarray(radius, dtype=float)
    result = np.empty_like(r)
    small = r < 1e-3
    s = r[small]**2
    result[small] = s/8-s*s/384+s*s*s/9216
    z = r[~small]
    result[~small] = z+np.log(2*ive(1, z)/z)
    return result


def stabilizer_checks():
    rows = []
    for period in [8, 16, 32, 64]:
        u, _ = background(period)
        charged = wide_direction(period)
        tangent = np.stack([np.zeros_like(charged.real), charged.real, charged.imag,
                            np.zeros_like(charged.real)], axis=-1)
        phases = np.arange(8)*np.pi/8
        rotated = []
        field_error = 0.
        for phase in phases:
            c = qexp(np.array([0., 0., phase]))
            field_error = max(field_error, float(abs(qmul(qmul(c, u), qinv(c))-u).max()))
            rotated.append(qmul(qmul(c, tangent), qinv(c)))
        average = np.mean(rotated, axis=0)
        error = float(abs(average).max())
        assert field_error < 1e-14 and error < 1e-14
        rows.append(dict(period=period, commuting_flux_stabilizer_error=field_error,
                         mean_charged_tangent_error=error,
                         original_charged_tangent_maximum=float(np.linalg.norm(tangent, axis=-1).max()),
                         original_flux_and_escape_profile_used=True,
                         two_active_coordinates_with_spectators_suppressed=True))
    return rows


def orientation_checks():
    rows = []
    for length, eta in itertools.product([2, 3, 5, 7], [.001, .01, .05]):
        value = 2*math.log(length*math.sin(eta)/math.sin(length*eta))
        second = 2*(length**2-1)/3
        assert value > 0
        rows.append(dict(power=length, displacement=eta,
                         retained_orientation_paired_log_jacobian=value,
                         averaged_velocity_paired_log_jacobian=0.,
                         exact_second_variation=second,
                         power_map_comparison_not_original_predictor=True))
    return rows


def cap_checks():
    rows = []
    for epsilon in [.01, .05, .1, .3, .7, 1.]:
        theta = 2*math.asin(epsilon/2)
        exact = (theta-math.sin(theta)*math.cos(theta))/math.pi
        integral = quad(lambda t: 2/math.pi*math.sin(t)**2, 0., theta,
                        epsabs=1e-15, epsrel=1e-13)[0]
        assert abs(exact-integral) < 2e-16 and exact <= epsilon**3
        rows.append(dict(chord_radius=epsilon, exact_haar_cap_probability=exact,
                         radial_quadrature_error=abs(exact-integral),
                         simple_cubic_upper_bound=epsilon**3))
    return rows


def entropy_checks():
    rows = []
    c0 = 9/(128*math.pi**2*math.log(8))
    for length, depth, coarse in itertools.product([3, 5], [9, 16], [16, 64, 512]):
        period = length*coarse
        epsilon = 1/period
        theta = 2*math.asin(epsilon/2)
        # Use quadrature here to avoid cancellation for very small cap volumes.
        cap = quad(lambda x: 2/math.pi*theta*math.sin(theta*x)**2, 0., 1.)[0]
        entropy = -(period**4-1)*math.log(cap)
        gamma = c0*depth*coarse**2/64
        assert entropy > gamma and entropy >= 3*(period**4-1)*math.log(period)
        rows.append(dict(block_length=length, rolls=depth, coarse_period=coarse, fine_period=period,
                         chart_chord_radius=epsilon, tree_constraint_log_inverse_fraction=entropy,
                         previously_certified_gain_coefficient=gamma,
                         gain_minus_tree_entropy=gamma-entropy,
                         parameter_comparison_not_a_verified_calendar_onset=True))
    return rows


def loop_normalizer_checks():
    x, w = roots_jacobi(128, .5, .5)
    w /= w.sum()
    rows = []
    for coupling, angle in itertools.product([.2, 1., 4., 16.], [0., .3, 1.4, math.pi]):
        radius = coupling*math.sqrt(max(0., 2+2*math.cos(angle)))
        exact = float(log_h(radius))
        # Rotational symmetry reduces the full group integral to one radial variable.
        direct = float(np.log(w@np.exp(radius*x)))
        assert abs(direct-exact) < 3e-13
        rows.append(dict(selection_coupling=coupling, loop_angle=angle,
                         log_orbit_normalizer=exact, independent_integral_error=abs(direct-exact),
                         two_link_su2_loop_comparison=True))
    return rows


def normalizer_curvature_checks():
    rows = []
    for coupling, central_sign in itertools.product([.2, 1., 4., 16.], [1, -1]):
        def value(t):
            radius = 2*coupling*(math.cos(t/2) if central_sign == 1 else abs(math.sin(t/2)))
            return float(log_h(radius))
        def second(step):
            return 2*(value(step)-value(0.))/step**2
        finite = (4*second(.001)-second(.002))/3
        expected = (-coupling*float(ive(2, 2*coupling)/ive(1, 2*coupling))/2
                    if central_sign == 1 else coupling**2/4)
        error = abs(finite-expected)
        assert error < 2e-6*(1+abs(expected))
        rows.append(dict(selection_coupling=coupling, holonomy_central_sign=central_sign,
                         exact_log_normalizer_second_derivative=expected,
                         finite_difference_error=error,
                         selection_correction_has_opposite_sign=True,
                         two_link_su2_loop_comparison=True))
    return rows


def haar_quadrature(radial, polar, azimuth):
    x, wx = roots_jacobi(radial, .5, .5)
    wx /= wx.sum()
    z, wz = np.polynomial.legendre.leggauss(polar)
    wz /= 2
    phi = 2*np.pi*np.arange(azimuth)/azimuth
    axes = np.stack([np.sqrt(1-z*z)[:, None]*np.cos(phi),
                     np.sqrt(1-z*z)[:, None]*np.sin(phi),
                     np.broadcast_to(z[:, None], (polar, azimuth))], axis=-1)
    q = np.concatenate([np.broadcast_to(x[:, None, None, None], (radial, polar, azimuth, 1)),
                        np.sqrt(1-x*x)[:, None, None, None]*axes[None, :, :, :]], axis=-1)
    weight = np.broadcast_to(wx[:, None, None]*wz[None, :, None]/azimuth, (radial, polar, azimuth))
    return q.reshape(-1, 4), weight.reshape(-1)


def joint_transport_checks():
    rows = []
    settings = [(0., .5, .3), (.7, 1., .2), (.7, 2., .4)]
    for beta, coupling, time in settings:
        refinements = []
        for resolution in [(8, 6, 12), (12, 8, 16)]:
            points, weights = haar_quadrature(*resolution)
            totals = np.zeros(4)
            mover = qexp(np.array([time, 0., 0.]))
            for start in range(0, len(points), 32):
                first = points[start:start+32, None, :]
                other = points[None, :, :]
                base = np.broadcast_to(first, (len(first), len(points), 4))
                def log_density(left):
                    loop_real = qmul(left, other)[..., 0]
                    normalizer = log_h(coupling*np.sqrt(np.maximum(0., 2+2*loop_real)))
                    return (beta*loop_real-float(log_h(beta))
                            +coupling*(left[..., 0]+other[..., 0])-normalizer)
                logs = [log_density(base), log_density(qmul(mover, base)),
                        log_density(qmul(qinv(mover), base))]
                mass = weights[start:start+32, None]*weights[None, :]
                totals += np.array([np.sum(mass*np.exp(logs[0])), np.sum(mass*np.exp(logs[1])),
                                    np.sum(mass*np.exp(logs[2])), np.sum(mass*np.exp((logs[1]+logs[2])/2))])
            refinements.append(dict(haar_points_per_link=len(points), joint_density_integral=float(totals[0]),
                                    plus_ratio_expectation=float(totals[1]), minus_ratio_expectation=float(totals[2]),
                                    paired_exponential_expectation=float(totals[3])))
        last = refinements[-1]
        error = max(abs(last[k]-1) for k in ['joint_density_integral', 'plus_ratio_expectation', 'minus_ratio_expectation'])
        assert error < 2e-8 and 0 < last['paired_exponential_expectation'] <= 1+2e-8
        rows.append(dict(source_beta=beta, selection_coupling=coupling, displacement=time,
                         refinements=refinements, maximum_normalization_error=error,
                         selection_log_normalizer_retained=True,
                         deterministic_quadrature_not_an_interval_certificate=True,
                         two_link_comparison_not_original_selected_law=True))
    return rows


def linear_compensation_checks():
    rng = np.random.default_rng(2026111407)
    rows = []
    for dimension, period in [(2, 4), (2, 8), (4, 3), (4, 4)]:
        vertices = period**dimension
        count = dimension*vertices
        indices = np.arange(vertices).reshape((period,)*dimension)
        edge = np.arange(count).reshape(vertices, dimension)
        target = np.stack([np.roll(indices, -1, axis=i).reshape(-1) for i in range(dimension)], axis=-1)
        full = sparse.coo_matrix((np.tile([-1., 1.], count),
                                  (np.repeat(edge.reshape(-1), 2),
                                   np.stack([np.repeat(np.arange(vertices), dimension), target.reshape(-1)], axis=1).reshape(-1))),
                                 shape=(count, vertices)).tocsr()
        derivative = full[:, 1:]  # Pin the root, making D*D positive definite.
        laplace = (derivative.T@derivative).tocsc()
        background = rng.normal(size=count)
        shift = spsolve(laplace, derivative.T@background)
        gauge = rng.normal(size=vertices-1)-shift
        for velocity_kind in ['mixed', 'horizontal']:
            velocity = rng.normal(size=count)
            longitudinal = spsolve(laplace, derivative.T@velocity)
            if velocity_kind == 'horizontal':
                velocity -= derivative@longitudinal
                longitudinal = spsolve(laplace, derivative.T@velocity)
            coupling, time = 1.7, .03
            def log_weight(at, phi):
                center = spsolve(laplace, derivative.T@at)
                residual = derivative@(phi+center)
                return float(-coupling*np.dot(residual, residual)/2)
            initial = log_weight(background, gauge)
            plus = log_weight(background+time*velocity, gauge)
            minus = log_weight(background-time*velocity, gauge)
            actual_pair = (plus+minus)/2-initial
            exact_pair = -coupling*time*time*np.dot(derivative@longitudinal, derivative@longitudinal)/2
            moved_plus = log_weight(background+time*velocity, gauge-time*longitudinal)
            moved_minus = log_weight(background-time*velocity, gauge+time*longitudinal)
            fixed_error = abs(actual_pair-exact_pair)
            compensated_error = max(abs(moved_plus-initial), abs(moved_minus-initial))
            assert fixed_error < 2e-10 and compensated_error < 2e-10
            if velocity_kind == 'horizontal':
                assert abs(exact_pair) < 1e-22
            rows.append(dict(spatial_dimension=dimension, period=period, sites=vertices,
                             velocity_kind=velocity_kind, fixed_gauge_paired_selection_log_ratio=actual_pair,
                             analytic_fixed_gauge_pair=exact_pair, fixed_gauge_formula_error=fixed_error,
                             compensated_selection_log_ratio_error=compensated_error,
                             root_pinned_gradient_laplacian_used=True,
                             euclidean_gaussian_gauge_comparison_not_su2_law=True))
    return rows


def tree_compensation_checks():
    rng = np.random.default_rng(2026111408)
    rows = []
    for coupling, time in itertools.product([.5, 3.], [.1, .4]):
        units = rng.normal(size=(5, 4))
        units /= np.linalg.norm(units, axis=-1, keepdims=True)
        first, other, g0, g1, _ = units
        a = np.array([0., .3, -.4, .5])
        zeta = qmul(qmul(qinv(first), a), first)
        rotation = qexp(time*zeta[1:])
        moved_other = qmul(rotation, other)
        moved_g1 = qmul(rotation, g1)
        loop = qmul(first, moved_other)
        expected_loop = qmul(qexp(time*a[1:]), qmul(first, other))
        physical = [qmul(qmul(qinv(g0), first), g1), qmul(qmul(qinv(g1), other), g0)]
        moved = [qmul(qmul(qinv(g0), first), moved_g1),
                 qmul(qmul(qinv(moved_g1), moved_other), g0)]
        physical_axis = qmul(qmul(qinv(g0), a), g0)
        expected_first = qmul(qexp(time*physical_axis[1:]), physical[0])
        error = max(float(abs(loop-expected_loop).max()), float(abs(moved[0]-expected_first).max()),
                    float(abs(moved[1]-physical[1]).max()))
        log_weight = coupling*first[0]-float(log_h(coupling))
        assert error < 2e-14
        rows.append(dict(selection_coupling=coupling, displacement=time,
                         holonomy_and_augmented_flow_error=error,
                         initial_and_final_log_tree_weight=log_weight,
                         first_link_fixed_exactly=True, conditional_off_tree_haar_rotation=True,
                         su2_cycle_compensation_not_original_canonical_lift=True))
    return rows


def main():
    groups = dict(flux_stabilizers=stabilizer_checks(), retained_orientation=orientation_checks(),
                  su2_haar_caps=cap_checks(), chart_entropy=entropy_checks(),
                  loop_orbit_normalizers=loop_normalizer_checks(),
                  loop_normalizer_curvatures=normalizer_curvature_checks(),
                  selected_joint_transports=joint_transport_checks(),
                  linear_gaussian_gauge_compensation=linear_compensation_checks(),
                  su2_tree_gauge_compensation=tree_compensation_checks())
    local = ['scripts/probe_yang_mills_gauge_selection.py', 'scripts/probe_yang_mills_calendar_lift.py',
             'scripts/probe_yang_mills_flux_instability.py', 'scripts/probe_yang_mills_flux_orbit.py',
             'scripts/probe_yang_mills_rooted_escape.py', 'scripts/probe_yang_mills_linearized_blocking.py']
    upstream = ['YM/RG/Patch.lean', 'YM/RG/History.lean', 'YM/RG/Block.lean', 'YM/Branch/Predict.lean']
    sha = lambda p: hashlib.sha256(p.read_bytes()).hexdigest()
    record = dict(status='gauge_selection_diagnostics_passed', **groups,
                  source_sha256={p: sha(ROOT/p) for p in local},
                  upstream_source_sha256={p: sha(PIN/p) for p in upstream},
                  charged_equivariant_velocity_obstruction_analytic=True,
                  exact_joint_selection_density_transport_identity_analytic=True,
                  spanning_tree_upper_bound_on_small_link_gauge_fraction_analytic=True,
                  normalized_gauge_selection_cost_is_explicit=True,
                  exact_cancellation_in_linear_gaussian_gauge_comparison=True,
                  exact_tree_gauge_compensation_identity_analytic=True,
                  original_nonabelian_compensation_with_controlled_volume_constructed=False,
                  original_four_dimensional_selection_normalizer_cost_bounded=False,
                  canonical_lift_volume_transferred_to_gauge_quotient=False,
                  typical_retained_background_coverage_proved=False,
                  numerical_comparisons_are_original_selected_history=False,
                  new_statements_lean_verified=False, mass_gap_proved=False)
    (ROOT/'data/yang_mills_gauge_selection_diagnostic.json').write_text(json.dumps(record, indent=2)+'\n')
    print(json.dumps(dict(status=record['status'], cases={k: len(v) for k, v in groups.items()}, mass_gap_proved=False)))


if __name__ == '__main__':
    main()
