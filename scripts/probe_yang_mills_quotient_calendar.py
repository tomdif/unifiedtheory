#!/usr/bin/env python3
"""Check ingredients of the quotient slow-flux and posterior estimates.

Small arrays are algebra diagnostics, not buffered original RG patches.
The original nonlinear quotient flow and Selected densities are not evaluated.
"""
import hashlib
import itertools
import json
from pathlib import Path

import numpy as np

from probe_yang_mills_exact_predictor_lift import small_gauge
from probe_yang_mills_flux_instability import background
from probe_yang_mills_linearized_blocking import qexp, qinv, qmul
from probe_yang_mills_lift_volume import jets
from probe_yang_mills_quotient_lift import forest, geometry, to_cell
from probe_yang_mills_slow_lift_volume import gauged_profile

ROOT = Path(__file__).resolve().parents[1]
PIN = ROOT/'tmp/ym-20261028-upstream/submissions/openai-20261028/submission'


def imaginary(v):
    return np.concatenate([np.zeros(v.shape[:-1]+(1,)), v], axis=-1)


def adjoint(q, v):
    return qmul(qmul(q, imaginary(v)), qinv(q))[..., 1:]


def axis_geometry(k, length, depth, axis):
    """Differentiate the original predictor in axis, keeping the forest fixed."""
    vertices, _, off = forest(length)
    q = (np.asarray(k)+2*np.pi*vertices)/length
    q = (q+np.pi) % (2*np.pi)-np.pi
    permutation = [axis]+[j for j in range(4) if j != axis]
    undo = np.argsort(permutation)
    symbols = [v[:, undo][:, :, undo] for v in jets(q[:, permutation], length, depth)]
    full = [to_cell(v.transpose(1, 0, 2).reshape(4, -1)/length**2, k, length)
            for v in symbols]
    b, first, second = full
    position = np.repeat(vertices[:, axis], 4)
    c = (position+np.tile(np.eye(4)[axis], length**4))[off]
    a = b[:, off]
    ap = (first-1j*b*position)[:, off]
    app = (second-2j*first*position-b*position**2)[:, off]
    u, s, rows = np.linalg.svd(a, full_matrices=False)
    inverse = (rows.conj().T/s)@u.conj().T
    c1 = ap@inverse
    curvature = -8*np.trace(app@inverse-c1@c1+1j*((ap*c)@inverse-c1@((a*c)@inverse))).real
    return dict(a=a, ap=ap, c=c, inverse=inverse, curvature=float(curvature))


def direction_checks():
    results = []
    for (length, depth), k in itertools.product([(3, 4), (3, 8), (5, 4)],
                                               [[.3, .5, -.7, .9], [2.9, .02, -.01, .04]]):
        axis_values, errors = [], []
        for axis in [0, 1]:
            data = axis_geometry(k, length, depth, axis)
            if axis == 0:
                old = geometry(k, length, depth)
                assert abs(old['curvature']-data['curvature']) < 1e-8*(1+abs(old['curvature']))
            def divergence(t):
                shifted = np.array(k)+2*length*t*np.eye(4)[axis]
                d = axis_geometry(shifted, length, depth, axis)
                inverse = data['inverse']@np.linalg.inv(d['a']@data['inverse'])
                return -4*np.trace((d['ap']+1j*d['a']*d['c'])@inverse).real
            h = 1e-5
            d1 = (divergence(h)-divergence(-h))/(2*h)
            d2 = (divergence(h/2)-divergence(-h/2))/h
            fd = (4*d2-d1)/3
            error = abs(fd-data['curvature'])/(1+abs(data['curvature']))
            assert error < 2e-6
            axis_values.append(data['curvature'])
            errors.append(error)
        results.append(dict(block_length=length, rolls=depth, mode=k,
                            direction_zero_one_curvatures=axis_values,
                            direction_fd_relative_errors=errors,
                            same_forest_for_both_directions=True,
                            direction_permutation_symmetry_not_assumed=True))
    return results


def tree_coordinates(links, velocity, length):
    """Two-coordinate field embedded constantly in the other two directions."""
    period = links.shape[0]
    g = np.zeros((period, period, 4)); g[..., 0] = 1
    zeta = np.zeros((period, period, 3))
    tree = np.zeros((period, period, 2), bool)
    for root0 in range(0, period, length):
        for root1 in range(0, period, length):
            for r1 in range(1, length):
                parent, child = (root0, root1+r1-1), (root0, root1+r1)
                g[child] = qmul(g[parent], links[parent+(1,)])
                zeta[child] = zeta[parent]+velocity[parent+(1,)]
                tree[parent+(1,)] = True
            for r0 in range(1, length):
                for r1 in range(length):
                    parent, child = (root0+r0-1, root1+r1), (root0+r0, root1+r1)
                    g[child] = qmul(g[parent], links[parent+(0,)])
                    zeta[child] = zeta[parent]+velocity[parent+(0,)]
                    tree[parent+(0,)] = True
    quotient = np.stack([qmul(qmul(g, links[..., axis, :]), qinv(np.roll(g, -1, axis=axis)))
                         for axis in range(2)], axis=-2)
    return quotient, g, zeta, tree


def plaquette_jet(links, velocity):
    derivatives = qmul(imaginary(velocity), links)
    factors = [links[..., 0, :], np.roll(links[..., 1, :], -1, axis=0),
               qinv(np.roll(links[..., 0, :], -1, axis=1)), qinv(links[..., 1, :])]
    jets = [derivatives[..., 0, :], np.roll(derivatives[..., 1, :], -1, axis=0),
            qinv(np.roll(derivatives[..., 0, :], -1, axis=1)), qinv(derivatives[..., 1, :])]
    def product(items):
        return qmul(qmul(qmul(items[0], items[1]), items[2]), items[3])
    derivative = sum(product([jets[j] if j == i else factors[j] for j in range(4)]) for i in range(4))
    return product(factors), derivative


def nonlinear_forest_checks():
    rng = np.random.default_rng(2026111416)
    results = []
    for length, coarse in itertools.product([3, 5], [8, 16, 32]):
        period = length*coarse
        original, _ = background(period)
        gauge = small_gauge(period)
        links = np.stack([qmul(qmul(gauge, original[..., axis, :]), qinv(np.roll(gauge, -1, axis=axis)))
                          for axis in range(2)], axis=-2)
        velocity = gauged_profile(period, (length-1)//2)/(4*period)
        quotient, g, zeta, tree = tree_coordinates(links, velocity, length)
        reconstructed = np.stack([qmul(qmul(qinv(g), quotient[..., axis, :]), np.roll(g, -1, axis=axis))
                                  for axis in range(2)], axis=-2)
        error = float(abs(reconstructed-links).max())
        one = np.array([1., 0., 0., 0.])
        tree_error = float(abs(quotient[tree]-one).max())
        vertical = np.stack([zeta-adjoint(quotient[..., axis, :], np.roll(zeta, -1, axis=axis))
                             for axis in range(2)], axis=-2)
        baseline = velocity+vertical
        baseline_tree = float(abs(baseline[tree]).max())
        correction = rng.normal(size=velocity.shape)/period**2
        correction[tree] = 0
        z = velocity+correction
        y = z+vertical
        p, dp_y = plaquette_jet(quotient, y)
        _, dp_z = plaquette_jet(quotient, z)
        gauge_derivative = qmul(imaginary(zeta), p)-qmul(p, imaginary(zeta))
        jet_error = float(abs(dp_y-dp_z-gauge_derivative).max())
        norm_derivative = float(abs(np.sum((p-one)*gauge_derivative, axis=-1)).max())
        original_p, _ = plaquette_jet(links, np.zeros_like(velocity))
        covariance = float(abs(p-qmul(qmul(g, original_p), qinv(g))).max())
        radius = float(np.arctan2(np.linalg.norm(quotient[..., 1:], axis=-1), quotient[..., 0]).max())
        assert max(error, tree_error, baseline_tree, jet_error, covariance) < 2e-12
        assert norm_derivative < 1e-16 and radius*coarse < 20
        # Baseline flow is exactly a left/right rotation on every free link.
        left = velocity+zeta[..., None, :]
        right = np.stack([np.roll(zeta, -1, axis=axis) for axis in range(2)], axis=-2)
        moved = qmul(qmul(qexp(left), quotient), qexp(-right))
        moved_tree = float(abs(moved[tree]-one).max())
        assert moved_tree < 2e-12
        results.append(dict(block_length=length, coarse_period=coarse, fine_period=period,
                            reconstruction_error=error, tree_identity_error=tree_error,
                            baseline_tree_velocity_error=baseline_tree,
                            baseline_exact_flow_tree_error=moved_tree,
                            plaquette_gauge_covariance_error=covariance,
                            plaquette_vertical_derivative_error=jet_error,
                            squared_chord_vertical_derivative_half=norm_derivative,
                            quotient_log_radius_times_coarse_period=radius*coarse,
                            nongauge_plaquette_speed_times_fine_period_squared=float(period**2*np.linalg.norm(dp_z, axis=-1).max()),
                            arbitrary_off_tree_correction_not_original_nonlinear_lift=True,
                            two_coordinate_field_embedded_in_four_dimensions=True))
    return results


def flat_residual_checks():
    results = []
    for length, depth, coarse in [(3, 4, 8), (3, 4, 16), (3, 4, 32), (5, 4, 8), (5, 4, 16)]:
        period = length*coarse
        profile = gauged_profile(period, (length-1)//2)/(4*period)
        blocks = profile.reshape(coarse, length, coarse, length, 2, 3).transpose(0, 2, 1, 3, 4, 5)
        fine = np.zeros((coarse, coarse, length, length, length, length, 4, 3))
        fine[..., :2, :] = blocks[:, :, :, :, None, None, :, :]
        fine_hat = np.fft.fftn(fine.reshape(coarse, coarse, -1, 3), axes=(0, 1), norm='ortho')
        del fine
        target = np.zeros((coarse, coarse, 4, 3))
        macro = gauged_profile(coarse)/(4*period)
        target[..., :2, :] = length*macro
        target_hat = np.fft.fftn(target, axes=(0, 1), norm='ortho')
        residual_hat = np.zeros_like(target_hat)
        correction_hat = np.zeros((coarse, coarse, len(forest(length)[2]), 3), complex)
        equation_error = 0.
        for i, j in itertools.product(range(coarse), repeat=2):
            k = [2*np.pi*i/coarse, 2*np.pi*j/coarse, 0., 0.]
            data = geometry(k, length, depth)
            residual = target_hat[i, j]-data['b']@fine_hat[i, j]
            correction = data['inverse']@residual
            residual_hat[i, j] = residual
            correction_hat[i, j] = correction
            equation_error = max(equation_error, float(abs(data['a']@correction-residual).max()))
        residual = np.fft.ifftn(residual_hat, axes=(0, 1), norm='ortho')
        correction = np.fft.ifftn(correction_hat, axes=(0, 1), norm='ortho')
        residual_norm = float(np.linalg.norm(residual, axis=-1).max())
        correction_norm = float(np.linalg.norm(correction, axis=-1).max())
        reality = float(abs(correction.imag).max())
        assert equation_error < 2e-9 and reality < 2e-9
        assert np.isfinite(correction_norm) and period**2*residual_norm < 200
        squared_by_direction = [float(coarse**2*np.sum(macro[..., axis, :]**2)) for axis in range(2)]
        expected = coarse**2/(32*length**2)
        assert max(abs(value-expected) for value in squared_by_direction) < 2e-11
        orthogonality = float(abs(np.sum(macro[..., 0, :]*macro[..., 1, :], axis=-1)).max())
        assert orthogonality < 1e-15
        results.append(dict(block_length=length, rolls=depth, coarse_period=coarse,
                            all_fine_aliases=length**4, quotient_lift_equation_error=equation_error,
                            quotient_correction_reality_error=reality,
                            target_residual_times_fine_period_squared=period**2*residual_norm,
                            quotient_correction_times_fine_period_squared=period**2*correction_norm,
                            squared_profile_sums_by_direction=squared_by_direction,
                            expected_each_direction_sum=expected, mixed_color_inner_product=orthogonality,
                            original_calendar_patch_buffer_satisfied=False,
                            flat_linear_operator_not_nonlinear_flow=True))
    return results


def main():
    groups = dict(fixed_forest_direction_curvatures=direction_checks(),
                  nonabelian_forest_and_plaquette_jets=nonlinear_forest_checks(),
                  original_flat_quotient_residuals=flat_residual_checks())
    local = ['scripts/probe_yang_mills_quotient_calendar.py', 'scripts/probe_yang_mills_quotient_lift.py',
             'scripts/probe_yang_mills_calendar_lift.py', 'scripts/probe_yang_mills_represented_source.py',
             'scripts/probe_yang_mills_slow_lift_volume.py', 'scripts/probe_yang_mills_lift_volume.py',
             'scripts/probe_yang_mills_exact_predictor_lift.py', 'scripts/probe_yang_mills_flux_instability.py']
    upstream = ['YM/RG/Patch.lean', 'YM/RG/History.lean', 'YM/RG/Block.lean']
    sha = lambda p: hashlib.sha256(p.read_bytes()).hexdigest()
    record = dict(status='quotient_calendar_diagnostics_passed', **groups,
                  source_sha256={p: sha(ROOT/p) for p in local},
                  upstream_source_sha256={p: sha(PIN/p) for p in upstream},
                  new_quotient_lift_unchanged=True,
                  slow_quotient_flow_calendar_estimate_analytic=True,
                  conditional_selected_thin_chart_probability_bound_analytic=True,
                  conditional_selected_thin_chart_posterior_bound_analytic=True,
                  actual_nonlinear_predictor_flow_numerically_integrated=False,
                  actual_selected_density_numerically_evaluated=False,
                  typical_retained_background_coverage_proved=False,
                  original_selected_history_constructed=False,
                  new_statements_lean_verified=False, mass_gap_proved=False)
    (ROOT/'data/yang_mills_quotient_calendar_diagnostic.json').write_text(json.dumps(record, indent=2)+'\n')
    print(json.dumps(dict(status=record['status'], cases={k: len(v) for k, v in groups.items()}, mass_gap_proved=False)))


if __name__ == '__main__':
    main()
