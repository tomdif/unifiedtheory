#!/usr/bin/env python3
"""Check the alias-switch lower bound on the original lift-volume coefficient.

The lower bound is analytic, not certified by sampled integration. Full
original gauge-frame rows are retained with a stabilized row-space basis.
Neither a changing-calendar source bound nor the mass gap is established.
"""
import hashlib
import itertools
import json
import math
from fractions import Fraction
from pathlib import Path

import numpy as np

from probe_yang_mills_lift_volume import jets

ROOT = Path(__file__).resolve().parents[1]
PIN = ROOT/'tmp/ym-20261028-upstream/submissions/openai-20261028/submission'
C0 = 9/(128*math.pi**2*math.log(8))


def rational_constant_checks():
    tail0 = 2*Fraction(4, 7)**18*(1+Fraction(11, 136))
    tail_perp = 2*Fraction(11, 21)**18*(1+Fraction(3, 68))
    total = (1+Fraction(1, 64)+Fraction(1, 256))*(1+Fraction(1, 256))**3-1
    assert tail0 < Fraction(1, 256) and tail_perp < Fraction(1, 256)
    assert total < Fraction(1, 30)
    # pi^2<10 then implies (3 pi^2/4)*total < 1/4.
    assert Fraction(30, 4)*total < Fraction(1, 4)
    return dict(far_tail_rational=str(tail0), transverse_tail_rational=str(tail_perp),
                total_relative_alias_mass_rational=str(total),
                leakage_upper_bound_using_pi_squared_below_ten=float(Fraction(30, 4)*total),
                rank_one_robust_trace_contrast_lower_bound=1.5,
                volume_lower_bound_prefactor=C0,
                infinite_alias_tail_bounds_independent_of_block_length=True)


def alias_ratios(length, theta):
    displacement = (theta+2*np.pi*np.arange(length)+np.pi*length) % (2*np.pi*length)-np.pi*length
    distance = abs(displacement)
    main = int(np.argmin(distance))
    if theta == 0:
        ratios = np.zeros(length)
        ratios[main] = 1.
    else:
        ratios = np.sin(distance[main]/(2*length))/np.sin(distance/(2*length))
    return ratios, distance, main


def tail_checks():
    rows = []
    for length, depth in itertools.product([3, 5, 11, 101, 1001], [9, 16, 32, 64]):
        h = np.pi*np.log(8)/depth
        ratio, distance, main = alias_ratios(length, np.pi-h)
        ordered = np.argsort(distance)
        closest = int(ordered[1])
        far = float(np.sum(ratio[ordered[2:]]**(2*depth)))
        near = float(ratio[closest]**(2*depth))
        far_bound = 2*(2*np.pi/11)**(2*depth)*(1+11/(8*(2*depth-1)))
        perpendicular = []
        for theta in [0., np.pi/8, np.pi/4, np.pi/2]:
            r, _, at = alias_ratios(length, theta)
            perpendicular.append(float(np.sum(np.delete(r, at)**(2*depth))))
        perp_bound = 2*(np.pi/6)**(2*depth)*(1+3/(4*(2*depth-1)))
        assert h < np.pi/4 and near <= 1/64+2e-13
        assert far <= far_bound+2e-16 and far_bound < 1/256
        assert max(perpendicular) <= perp_bound+2e-16 and perp_bound < 1/256
        rows.append(dict(block_length=length, rolls=depth, half_transition_width=float(h),
                         nearest_competitor_squared_weight_ratio=near,
                         all_far_alias_squared_weight_ratio_sum=far,
                         infinite_far_tail_upper_bound=float(far_bound),
                         transverse_squared_weight_ratio_sums=perpendicular,
                         infinite_transverse_tail_upper_bound=float(perp_bound),
                         no_factor_growing_with_alias_count_in_tail_bound=True))
    return rows


def original_symbol(q, length, depth):
    """Original route mean, using the exact roll characteristic function.

    Repeated floating-point convolution accumulates normalization error for
    larger depths. The centered L-block characteristic function raised to J
    is the same original roll law, evaluated without that accumulation.
    """
    q = (np.atleast_2d(q)+np.pi) % (2*np.pi)-np.pi
    radius = (depth+3)*length
    box = np.sinc((2*radius+1)*q/(2*np.pi))/np.sinc(q/(2*np.pi))
    center = np.arange(length)-(length-1)/2
    roll = np.mean(np.cos(q[:, :, None]*center), axis=-1)**depth
    frame = np.zeros(q.shape, complex)
    for axis in range(4):
        others = [j for j in range(4) if j != axis]
        c0, cw = np.zeros(len(q)), np.zeros(len(q))
        for count in range(4):
            for before in itertools.combinations(others, count):
                after = [j for j in others if j not in before]
                weight = 1/(4*math.comb(3, count))
                left = np.prod(box[:, list(before)], axis=1)
                right = np.prod(roll[:, after], axis=1)
                c0 += weight*left
                cw += weight*left*right
        numerator = (box[:, axis]-1)*c0-(box[:, axis]-roll[:, axis])*cw
        den = np.expm1(1j*q[:, axis])
        frame[:, axis] = np.divide(numerator, den, out=np.zeros(len(q), complex), where=abs(den) > 1e-12)
    diagonal = np.prod(roll, axis=1)[:, None]*np.exp(1j*q[:, :, None]*np.arange(length)).sum(axis=-1)
    return diagonal[:, None, :]*np.eye(4)-np.expm1(1j*length*q)[:, :, None]*frame[:, None, :]


def symbol_checks():
    rows = []
    for length, depth in [(3, 9), (3, 16), (5, 9), (5, 16), (7, 9)]:
        modes = np.array([[0., 0., 0., 0.], [.2, -.3, .4, -.5], [1.7, -.8, .9, 2.1]])
        direct = original_symbol(modes, length, depth)
        old = jets(modes, length, depth)[0]
        error = float(abs(direct-old).max())
        assert error < 2e-11
        rows.append(dict(block_length=length, rolls=depth,
                         maximum_original_symbol_difference=error,
                         roll_characteristic_evaluated_without_repeated_convolution=True))
    return rows


def stable_rows(k, length, depth, compare_direct=False):
    """Split the exact three physical rows from the original gauge row.

    Direct SVD of B loses exponentially small transverse rows at large J.
    Build those rows from T B = T diag(W segment) before cancellation,
    divide by a common maximum roll weight, then orthogonalize the retained
    original gauge row. This is a row-basis change, not a new predictor.
    """
    aliases = np.array(list(itertools.product(range(length), repeat=4)))
    q = (np.asarray(k)+2*np.pi*aliases)/length
    dc = np.expm1(1j*np.asarray(k))
    uc = np.linalg.svd(dc[:, None], full_matrices=True)[0]
    transverse = uc[:, 1:].conj().T
    centers = np.arange(length)-(length-1)/2
    u = np.mean(np.cos(q[:, :, None]*centers), axis=-1)
    logw = depth*np.log(np.maximum(abs(u), 1e-300)).sum(axis=1)
    signed_ratio = np.prod(np.sign(u), axis=1)**depth*np.exp(logw-logw.max())
    segment = np.exp(1j*q[:, :, None]*np.arange(length)).sum(axis=-1)
    physical = (transverse[None, :, :]*segment[:, None, :]*signed_ratio[:, None, None])
    physical = physical.transpose(1, 0, 2).reshape(3, -1)
    physical_rows = np.linalg.svd(physical, full_matrices=False)[2]
    b = original_symbol(q, length, depth)
    x = b.transpose(1, 0, 2).reshape(4, -1)/length**2
    original_gauge = uc[:, 0].conj()@x
    residual = original_gauge-original_gauge@physical_rows.conj().T@physical_rows
    gauge_norm = float(np.linalg.norm(residual))
    assert gauge_norm > 1e-12
    gauge_row = residual/gauge_norm
    rows = np.concatenate([physical_rows, gauge_row[None, :]])
    orthogonality = float(abs(rows@rows.conj().T-np.eye(4)).max())
    fine_gradient = np.expm1(1j*q)
    gauge_identity = float(abs(np.einsum('aij,aj->ai', b, fine_gradient)-dc).max())
    assert orthogonality < 2e-12 and gauge_identity < 2e-10
    direct = None
    if compare_direct:
        _, singular, direct_rows = np.linalg.svd(x, full_matrices=False)
        condition = float(singular[0]/singular[-1]) if singular[-1] else None
        span_error = float(np.linalg.norm(direct_rows-direct_rows@rows.conj().T@rows))
        resolved = condition is not None and condition < 1e8
        if resolved:
            assert span_error < 2e-7
        direct = dict(condition_number=condition, span_error=span_error,
                      direct_svd_resolves_transverse_rows=resolved,
                      unresolved_direct_svd_not_used_as_a_verification=not resolved)
    return dict(rows=rows, physical_rows=physical_rows, gauge_row=gauge_row,
                gauge_norm=gauge_norm, orthogonality_error=orthogonality,
                original_gauge_identity_error=gauge_identity,
                signed_relative_weights=signed_ratio, direct_svd_comparison=direct)


def endpoint_checks():
    results = []
    cases = [(3, 9), (3, 16), (3, 32), (3, 64), (5, 9), (5, 16), (7, 9)]
    for (length, depth), transverse in itertools.product(
            cases, [[0., 0., 0.], [.4, -.7, 1.2], [np.pi/2]*3]):
        h = np.pi*np.log(8)/depth
        endpoints = []
        for sign in [-1, 1]:
            k = np.array([np.pi+sign*h, *transverse])
            data = stable_rows(k, length, depth, compare_direct=True)
            main = 0 if sign < 0 else (length-1)*length**3
            physical_trace = float(np.sum(abs(data['physical_rows'][:, :4])**2))
            trace = float(np.sum(abs(data['rows'][:, :4])**2))
            leakage = 3-float(np.sum(abs(data['physical_rows'][:, 4*main:4*main+4])**2))
            ratios = data['signed_relative_weights']
            relative_mass = float(np.sum(np.delete(ratios/ratios[main], main)**2))
            leak_bound = 3*np.pi**2/4*relative_mass
            assert leakage >= -2e-12 and leakage <= leak_bound+2e-12 and leak_bound < .25
            assert physical_trace-2e-12 <= trace <= physical_trace+1+2e-12
            endpoints.append(dict(sign=sign, alias_zero_full_projector_trace=trace,
                                  alias_zero_physical_projector_trace=physical_trace,
                                  physical_leakage_outside_dominant_alias=leakage,
                                  analytic_leakage_upper_bound=leak_bound,
                                  original_gauge_row_norm=data['gauge_norm'],
                                  row_orthogonality_error=data['orthogonality_error'],
                                  original_gauge_identity_error=data['original_gauge_identity_error'],
                                  direct_svd_comparison=data['direct_svd_comparison']))
        contrast = endpoints[0]['alias_zero_full_projector_trace']-endpoints[1]['alias_zero_full_projector_trace']
        assert contrast > 1.5
        results.append(dict(block_length=length, rolls=depth, transverse_mode=list(transverse),
                            endpoints=endpoints, full_original_projector_trace_contrast=contrast,
                            all_fine_aliases_retained=length**4,
                            original_gauge_frame_row_retained=True,
                            continuous_symbol_not_a_finite_lattice_simulation=True))
    return results


def trace_energy_checks():
    results = []
    length = 3
    for depth in [9, 16, 32]:
        h = np.pi*np.log(8)/depth
        grid = np.linspace(np.pi-h, np.pi+h, 33)
        trace = []
        for k0 in grid:
            data = stable_rows([k0, .3, .5, -.7], length, depth)
            trace.append(float(np.sum(abs(data['rows'][:, :4])**2)))
        trace = np.asarray(trace)
        difference_energy = float(np.sum(np.diff(trace)**2/np.diff(grid)))
        endpoint_bound = float((trace[-1]-trace[0])**2/(2*h))
        theorem_bound = 9/(8*h)
        assert difference_energy >= endpoint_bound-1e-12 and endpoint_bound > theorem_bound
        results.append(dict(block_length=length, rolls=depth, points=len(grid),
                            alias_zero_trace_values=trace.tolist(),
                            discrete_derivative_energy=difference_energy,
                            endpoint_cauchy_schwarz_lower_bound=endpoint_bound,
                            uniform_continuous_energy_lower_bound=theorem_bound,
                            discrete_check_not_certified_continuum_quadrature=True))
    return results


def source_budget_checks():
    rows = []
    for length, alpha in itertools.product([3, 5], [.1, 1., 10., 100.]):
        depth = max(9, math.ceil(2*alpha*length**2/C0))
        guaranteed = C0*depth/length**2
        assert guaranteed >= 2*alpha
        rows.append(dict(block_length=length, preceding_noise_alpha=alpha, sufficient_fixed_rolls=depth,
                         certified_volume_coefficient_over_L4_lower_bound=guaranteed,
                         generic_source_coefficient=alpha,
                         positive_quadratic_margin=(guaranteed-alpha)/32,
                         fixed_shape_then_large_period_only=True,
                         calendar_compatibility_or_shape_uniform_remainders_proved=False))
    return rows


def calendar_checks():
    rows = []
    for depth in [9, 16, 32, 64]:
        minimum_log_length = depth**2*np.log(2)
        log_guarantee_upper = np.log(C0*depth)-2*minimum_log_length
        assert log_guarantee_upper < -100
        rows.append(dict(rolls=depth, fits_logCost_strict_lower_bound_on_log_L=float(minimum_log_length),
                         log_upper_bound_on_this_certified_source_budget=float(log_guarantee_upper),
                         this_is_not_an_upper_bound_on_actual_volume_coefficient=True,
                         fixed_L_growth_not_an_admissible_deep_calendar=True))
    return rows


def main():
    groups = dict(original_symbol_checks=symbol_checks(), alias_weight_tails=tail_checks(),
                  original_projector_endpoints=endpoint_checks(),
                  original_projector_trace_energies=trace_energy_checks(),
                  fixed_shape_source_budgets=source_budget_checks(), calendar_budget_limits=calendar_checks())
    local = ['scripts/probe_yang_mills_volume_growth.py', 'scripts/probe_yang_mills_lift_volume.py',
             'scripts/probe_yang_mills_lift_volume_sign.py', 'scripts/probe_yang_mills_predictor_branch.py',
             'scripts/probe_yang_mills_source_seam.py']
    upstream = ['YM/RG/Patch.lean', 'YM/RG/History.lean', 'YM/RG/Block.lean',
                'YM/Branch/Transport.lean', 'YM/Branch/Predict.lean', 'YM/Lattice/Scale.lean']
    sha = lambda p: hashlib.sha256(p.read_bytes()).hexdigest()
    record = dict(status='volume_growth_diagnostics_passed', exact_constant_checks=rational_constant_checks(),
                  **groups, source_sha256={p: sha(ROOT/p) for p in local},
                  upstream_source_sha256={p: sha(PIN/p) for p in upstream},
                  explicit_volume_lower_bound_analytic_for_all_odd_L_ge_3_and_J_ge_9=True,
                  volume_lower_bound='9 L^2 J / (128 pi^2 log 8)',
                  gauge_frame_robust_alias_trace_argument_analytic=True,
                  actual_commuting_source_plus_volume_positive_for_suitable_fixed_shape_conditional_on_original_branches=True,
                  original_calendar_obstructs_fixed_L_deep_J_argument=True,
                  actual_volume_upper_bound_along_calendar_proved=False,
                  calendar_uniform_positive_density_plus_volume_proved=False,
                  actual_unrestricted_alpha_slow_flux_source_controlled=False,
                  original_nonlinear_lift_flow_numerically_integrated=False,
                  numerical_integration_used_as_proof=False, selected_history_constructed=False,
                  new_statements_lean_verified=False, mass_gap_proved=False)
    (ROOT/'data/yang_mills_volume_growth_diagnostic.json').write_text(json.dumps(record, indent=2)+'\n')
    print(json.dumps(dict(status=record['status'], cases={k: len(v) for k, v in groups.items()},
                         volume_lower_bound=record['volume_lower_bound'], mass_gap_proved=False)))


if __name__ == '__main__':
    main()
