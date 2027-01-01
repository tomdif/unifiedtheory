#!/usr/bin/env python3
"""Check ingredients of the fixed-shape slow-escape paired volume argument.

The original nonlinear Jacobian is NOT numerically integrated. Original
symbols retain all four-dimensional fine aliases; small grids are algebra
probes. Independent power maps illustrate pairing, not the YM predictor.
"""
import hashlib
import itertools
import json
import math
from pathlib import Path

import numpy as np

from probe_yang_mills_coupled_flux_lift import charged, vector
from probe_yang_mills_exact_predictor_lift import small_gauge
from probe_yang_mills_lift_volume import alias_matrices, jets
from probe_yang_mills_linearized_blocking import qexp, qinv, qmul

ROOT = Path(__file__).resolve().parents[1]
PIN = ROOT/'tmp/ym-20261028-upstream/submissions/openai-20261028/submission'


def gauged_profile(period, offset=0):
    x, y = np.indices((period, period))
    tangent = vector(charged(period, x, y, offset))
    quat = np.concatenate([np.zeros(tangent.shape[:-1]+(1,)), tangent], axis=-1)
    gauge = small_gauge(period)
    return qmul(qmul(gauge[..., None, :], quat), qinv(gauge[..., None, :]))[..., 1:]


def profile_checks():
    rows = []
    for length, coarse in itertools.product([3, 5], [16, 32, 64, 128]):
        period = length*coarse
        macro = gauged_profile(period)
        centered = gauged_profile(period, (length-1)//2)
        coarse_macro = gauged_profile(coarse)
        orthogonality = float(abs(np.sum(macro[..., 0, :]*macro[..., 1, :], axis=-1)).max())
        mean_square = float(np.mean(np.sum(macro*macro, axis=(-1, -2))))
        lipschitz = max(float(np.linalg.norm(np.roll(macro, -1, axis=axis)-macro, axis=-1).max())
                        for axis in range(2))
        centered_error = float(np.linalg.norm(centered-macro, axis=-1).max())
        root_error = float(abs(macro[::length, ::length]-coarse_macro).max())
        assert orthogonality < 3e-15 and abs(mean_square-1) < 3e-15
        assert period*lipschitz < 40 and period*centered_error < 20*length
        assert root_error < 3e-15
        # The full 4D coarse lattice repeats the displayed two-dimensional data.
        squared_generator_sum = coarse**2*np.sum((coarse_macro/(4*period))**2)
        expected = coarse**2/(16*length**2)
        assert abs(squared_generator_sum-expected) < 2e-12
        rows.append(dict(block_length=length, coarse_period=coarse, fine_period=period,
                         maximum_orthogonality_error=orthogonality,
                         macroscopic_mean_squared_norm=mean_square,
                         periodic_lipschitz_times_fine_period=period*lipschitz,
                         centered_profile_error_times_fine_period=period*centered_error,
                         exact_coarse_root_profile_error=root_error,
                         coarse_sum_squared_fine_generator=float(squared_generator_sum),
                         expected_coarse_sum=expected, all_periodic_seams_included=True))
    return rows


def flat_correction_checks():
    rows = []
    length = 3
    aliases = np.array(list(itertools.product(range(length), repeat=4)))
    for depth, coarse in itertools.product([4, 8], [16, 32, 64]):
        period = length*coarse
        v2 = gauged_profile(period, (length-1)//2)/(4*period)
        fine = np.zeros((period, period, length, length, 4, 3))
        fine[..., :2, :] = v2[:, :, None, None, :, :]
        fine_hat = np.fft.fftn(fine, axes=(0, 1, 2, 3), norm='ortho')
        del fine
        target = np.zeros((coarse, coarse, 4, 3))
        target[..., :2, :] = gauged_profile(coarse)/(4*coarse)
        target_hat = np.fft.fftn(target, axes=(0, 1), norm='ortho')
        predicted_hat = np.zeros_like(target_hat)
        correction_hat = np.zeros_like(fine_hat)
        sites = np.array(list(itertools.product(range(coarse), repeat=2)))
        worst_equation = 0.
        for start in range(0, len(sites), 32):
            at = sites[start:start+32]
            k = np.zeros((len(at), 4))
            k[:, :2] = 2*np.pi*at/coarse
            _, x, _, _, inverse, _, _, _, _ = alias_matrices(k, length, depth)
            indices = [at[:, 0, None]+coarse*aliases[None, :, 0],
                       at[:, 1, None]+coarse*aliases[None, :, 1],
                       np.broadcast_to(aliases[None, :, 2], (len(at), len(aliases))),
                       np.broadcast_to(aliases[None, :, 3], (len(at), len(aliases)))]
            inputs = fine_hat[tuple(indices)].reshape(len(at), -1, 3)
            predicted = x@inputs
            predicted_hat[at[:, 0], at[:, 1]] = predicted
            residual = target_hat[at[:, 0], at[:, 1]]-predicted
            correction = inverse@residual
            worst_equation = max(worst_equation, float(abs(x@correction-residual).max()))
            correction_hat[tuple(indices)] = correction.reshape(len(at), len(aliases), 4, 3)
        residual_field = np.fft.ifftn(target_hat-predicted_hat, axes=(0, 1), norm='ortho')
        correction_field = np.fft.ifftn(correction_hat, axes=(0, 1, 2, 3), norm='ortho')
        residual_norm = float(np.linalg.norm(residual_field, axis=-1).max())
        correction_norm = float(np.linalg.norm(correction_field, axis=-1).max())
        imaginary = float(abs(correction_field.imag).max())
        assert worst_equation < 2e-10 and imaginary < 2e-10
        assert period**2*residual_norm < 100
        assert np.all(np.isfinite(correction_field))
        rows.append(dict(block_length=length, rolls=depth, coarse_period=coarse,
                         fine_period=period, aliases_per_coarse_mode=length**4,
                         original_flat_lift_equation_error=worst_equation,
                         correction_reality_error=imaginary,
                         original_target_residual_infinity=residual_norm,
                         correction_infinity=correction_norm,
                         residual_times_fine_period_squared=period**2*residual_norm,
                         correction_times_fine_period_squared=period**2*correction_norm,
                         fine_spectator_aliases_retained=True,
                         original_calendar_patch_buffer_satisfied=False,
                         periodized_symbol_probe_not_nonlinear_flow=True))
    return rows


def directional_first_jet(q, direction, length, depth):
    result = np.zeros((len(q), 4, 4), complex)
    for axis in np.flatnonzero(direction):
        perm = np.arange(4)
        perm[0], perm[axis] = perm[axis], perm[0]
        derivative = jets(q[:, perm], length, depth)[1]
        result += direction[axis]*derivative[:, perm][:, :, perm]
    return result


def constant_trace_curvature(k, direction, length, depth):
    q, _, _, _, inverse, _, _, _, _ = alias_matrices(k, length, depth)
    e = np.tile(direction, q.shape[1])

    def divergence(time):
        shifted = q+2*time*direction
        b = jets(shifted.reshape(-1, 4), length, depth)[0]
        bp = directional_first_jet(shifted.reshape(-1, 4), direction, length, depth)
        x, xp = [z.reshape(len(q), q.shape[1], 4, 4).transpose(0, 2, 1, 3)
                 .reshape(len(q), 4, -1)/length**2 for z in (b, bp)]
        value = np.linalg.solve(x@inverse, xp@inverse+1j*(x*e)@inverse)
        return -4*np.trace(value, axis1=1, axis2=2).real

    h = 1e-4
    first = (divergence(h)-divergence(-h))/(2*h)
    second = (divergence(h/2)-divergence(-h/2))/h
    return (4*second-first)/3


def constant_tensor_checks():
    rows = []
    for coarse in [2, 4]:
        grid = np.array(list(itertools.product(2*np.pi*np.fft.fftfreq(coarse), repeat=4)))
        directions = np.array([[1, 0, 0, 0], [0, 1, 0, 0], [1, 1, 0, 0], [1, -1, 0, 0]])
        means = []
        for direction in directions:
            values = []
            for start in range(0, len(grid), 16):
                values.extend(constant_trace_curvature(grid[start:start+16], direction, 3, 4))
            means.append(float(np.mean(values)))
        scale = 1+max(abs(x) for x in means)
        axis_error = abs(means[0]-means[1])/scale
        quadratic_error = abs(means[2]+means[3]-2*(means[0]+means[1]))/scale
        assert axis_error < 2e-8 and quadratic_error < 2e-7
        rows.append(dict(coarse_period=coarse, block_length=3, rolls=4,
                         constant_common_color_curvatures=means,
                         axis_permutation_relative_error=axis_error,
                         quadratic_parallelogram_relative_error=quadratic_error,
                         mixed_direction_coefficient=(means[2]-means[3])/4,
                         mixed_direction_terms_not_assumed_zero=True,
                         original_calendar_patch_buffer_satisfied=False))
    return rows


def power_map_checks():
    rows = []
    for length, period in itertools.product([3, 5], [24, 48, 96, 192]):
        a = gauged_profile(period)/(4*period)
        # A nearby non-flat comparison input; it is not the flux background.
        u = 2*a
        source = qexp(u)
        powered = qexp(length*u)
        source_radius = np.linalg.norm(u, axis=-1)

        def log_det(radius):
            return math.log(length)+2*(math.log(length)
                   +np.log(np.sinc(length*radius/np.pi))-np.log(np.sinc(radius/np.pi)))

        logs = []
        for sign in [1, -1]:
            moved_power = qmul(qexp(sign*length*a), powered)
            radius = np.arctan2(np.linalg.norm(moved_power[..., 1:], axis=-1), moved_power[..., 0])/length
            logs.append(period**2*float(np.sum(log_det(source_radius)-log_det(radius))))
        paired = .5*sum(logs)
        leading = (length**2-1)*period**2/48
        error = abs(paired-leading)
        assert logs[1] < 0 and paired > 0 and error < .05*length**4
        rows.append(dict(power=length, period=period, signed_log_jacobians=logs,
                         paired_log_jacobian=paired, leading_positive_term=leading,
                         paired_remainder=error, negative_single_sign_present=True,
                         comparison_model_not_original_predictor=True))
    return rows


def main():
    groups = dict(slow_periodic_profiles=profile_checks(),
                  original_full_alias_corrections=flat_correction_checks(),
                  original_constant_direction_tensor=constant_tensor_checks(),
                  paired_power_map=power_map_checks())
    local = ['scripts/probe_yang_mills_slow_lift_volume.py',
             'scripts/probe_yang_mills_lift_volume.py',
             'scripts/probe_yang_mills_lift_volume_sign.py',
             'scripts/probe_yang_mills_lift_gauge_response.py',
             'scripts/probe_yang_mills_exact_predictor_lift.py',
             'scripts/probe_yang_mills_coupled_flux_lift.py',
             'scripts/probe_yang_mills_flux_instability.py',
             'scripts/probe_yang_mills_linearized_blocking.py']
    upstream = ['YM/RG/Patch.lean', 'YM/RG/Block.lean', 'YM/Branch/Transport.lean',
                'YM/Branch/Predict.lean']
    sha = lambda p: hashlib.sha256(p.read_bytes()).hexdigest()
    record = dict(status='slow_lift_volume_diagnostics_passed', **groups,
                  source_sha256={p: sha(ROOT/p) for p in local},
                  upstream_source_sha256={p: sha(PIN/p) for p in upstream},
                  fixed_shape_weighted_locality_argument_analytic=True,
                  original_slow_escape_paired_volume_asymptotic_analytic=True,
                  local_chart_positive_paired_volume_analytic=True,
                  bare_wilson_chart_event_bound_analytic=True,
                  original_nonlinear_flow_jacobian_numerically_integrated=False,
                  actual_evolved_source_cost_controlled=False,
                  typical_fluctuation_or_gauge_chart_coverage_proved=False,
                  calendar_uniform_constants_proved=False,
                  selected_history_constructed=False, new_statements_lean_verified=False,
                  mass_gap_proved=False)
    (ROOT/'data/yang_mills_slow_lift_volume_diagnostic.json').write_text(json.dumps(record, indent=2)+'\n')
    print(json.dumps(dict(status=record['status'], cases={k: len(v) for k, v in groups.items()},
                         mass_gap_proved=False)))


if __name__ == '__main__':
    main()
