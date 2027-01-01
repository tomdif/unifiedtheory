#!/usr/bin/env python3
"""Compare the original frozen right inverse with a pointwise pseudoinverse.

Both use the full original predictor. The pointwise inverse defines a new
auxiliary lift, not a replacement of the pinned RG kernel. Finite grids are
periodized algebra probes; the all-scale conclusions are analytic arguments.
"""
import hashlib
import itertools
import json
import math
from pathlib import Path

import numpy as np

from probe_yang_mills_lift_volume import alias_matrices
from probe_yang_mills_volume_growth import original_symbol

ROOT = Path(__file__).resolve().parents[1]
PIN = ROOT/'tmp/ym-20261028-upstream/submissions/openai-20261028/submission'


def adjoint(a):
    return a.conj().swapaxes(-1, -2)


def log_gram(k, length, depth):
    k = np.atleast_2d(k)
    aliases = np.array(list(itertools.product(range(length), repeat=4)))
    q = (k[:, None, :]+2*np.pi*aliases)/length
    b = original_symbol(q.reshape(-1, 4), length, depth)
    x = b.reshape(len(k), len(aliases), 4, 4).transpose(0, 2, 1, 3).reshape(len(k), 4, -1)/length**2
    singular = np.linalg.svd(x, compute_uv=False)
    return 2*np.log(singular).sum(axis=1)


def geometry(k, length, depth):
    _, x, xp, xpp, inverse, e, u, singular, vh = alias_matrices(k, length, depth)
    c1, c2 = xp@inverse, xpp@inverse
    z, z1 = (x*e)@inverse, (xp*e)@inverse
    frozen = -8*np.trace(c2-c1@c1+1j*(z1-c1@z), axis1=1, axis2=2).real
    white_xp = (adjoint(u)@xp)/singular[:, :, None]
    f = white_xp-(white_xp@adjoint(vh))@vh
    ec = vh*e
    c = ec-(ec@adjoint(vh))@vh
    surplus = 8*(np.sum(abs(f)**2, axis=(1, 2))+np.sum(f*c.conj(), axis=(1, 2)).imag)
    gp = xp@adjoint(x)+x@adjoint(xp)
    gpp = xpp@adjoint(x)+2*xp@adjoint(xp)+x@adjoint(xpp)
    whiten = lambda a: (adjoint(u)@a@u)/singular[:, :, None]/singular[:, None, :]
    h1, h2 = whiten(gp), whiten(gpp)
    pointwise = -4*np.trace(h2-h1@h1, axis1=1, axis2=2).real
    inverse_prime = -inverse@c1+(adjoint(f)/singular[:, None, :])@adjoint(u)
    differentiated_trace = -8*np.trace(xpp@inverse+xp@inverse_prime, axis1=1, axis2=2).real
    return dict(x=x, xp=xp, inverse=inverse, inverse_prime=inverse_prime, frozen=frozen,
                pointwise=pointwise, surplus=surplus, differentiated_trace=differentiated_trace,
                bracket_trace=np.trace(1j*z, axis1=1, axis2=2).real,
                log_gram=2*np.log(singular).sum(axis=1))


def curvature_checks():
    rows = []
    modes = np.array([[0., 0., 0., 0.], [.3, .5, -.7, .9], [1.3, -.8, .9, 1.7]])
    for length, depth in [(3, 4), (3, 8), (5, 4), (5, 8)]:
        data = geometry(modes, length, depth)
        step = .002
        direction = np.array([1., 0., 0., 0.])
        def finite(h):
            return (log_gram(modes+h*direction, length, depth)-2*log_gram(modes, length, depth)
                    +log_gram(modes-h*direction, length, depth))/h**2
        fd = -4*length**2*(4*finite(step/2)-finite(step))/3
        tiny = 1e-5
        rp = alias_matrices(modes+length*tiny*direction, length, depth)[4]
        rm = alias_matrices(modes-length*tiny*direction, length, depth)[4]
        inverse_fd = (rp-rm)/(2*tiny)
        for i, mode in enumerate(modes):
            scale = 1+abs(data['pointwise'][i])+abs(data['frozen'][i])+abs(data['surplus'][i])
            identity_error = abs(data['pointwise'][i]-data['frozen'][i]+data['surplus'][i])/scale
            trace_error = abs(data['pointwise'][i]-data['differentiated_trace'][i])/scale
            fd_error = abs(fd[i]-data['pointwise'][i])/(1+abs(data['pointwise'][i]))
            derivative_error = float(np.linalg.norm(inverse_fd[i]-data['inverse_prime'][i])/(1+np.linalg.norm(data['inverse_prime'][i])))
            assert identity_error < 2e-9 and trace_error < 2e-9 and fd_error < 2e-5 and derivative_error < 2e-5
            assert abs(data['bracket_trace'][i]) < 1e-10
            rows.append(dict(block_length=length, rolls=depth, coarse_mode=mode.tolist(),
                             pointwise_inverse_volume_curvature=float(data['pointwise'][i]),
                             original_frozen_inverse_volume_curvature=float(data['frozen'][i]),
                             original_non_derivative_surplus=float(data['surplus'][i]),
                             curvature_difference_identity_relative_error=float(identity_error),
                             differentiated_inverse_trace_relative_error=float(trace_error),
                             independent_log_gram_finite_difference_relative_error=float(fd_error),
                             pseudoinverse_derivative_relative_error=derivative_error,
                             orthogonal_projection_skew_trace_error=float(abs(data['bracket_trace'][i])),
                             all_fine_aliases_retained=True))
    return rows


def matrix_covariance_checks():
    rng = np.random.default_rng(2026111409)
    rows = []
    for outputs, inputs in [(3, 9), (4, 16), (7, 21)]:
        a = rng.normal(size=(outputs, inputs))
        left = np.linalg.qr(rng.normal(size=(outputs, outputs)))[0]
        right = np.linalg.qr(rng.normal(size=(inputs, inputs)))[0]
        inverse = np.linalg.pinv(a)
        changed = np.linalg.pinv(left@a@right.T)
        error = float(abs(changed-right@inverse@left.T).max())
        skew = rng.normal(size=(inputs, inputs))
        skew -= skew.T
        trace = float(np.trace((inverse@a)@skew))
        assert error < 1e-13 and abs(trace) < 1e-13
        rows.append(dict(outputs=outputs, inputs=inputs, orthogonal_covariance_error=error,
                         projector_skew_trace_error=abs(trace),
                         matrix_identity_comparison_not_a_lattice_gauge_sample=True))
    return rows


def path_divergences(k, angle, length, depth):
    base_inverse = alias_matrices(k, length, depth)[4]
    shifted = np.atleast_2d(k)+np.array([2*length*angle, 0., 0., 0.])
    _, x, xp, _, pointwise, e, *_ = alias_matrices(shifted, length, depth)
    frozen = base_inverse@np.linalg.inv(x@base_inverse)
    def trace(inverse):
        return -4*np.trace((xp+1j*x*e)@inverse, axis1=1, axis2=2).real
    return trace(frozen), trace(pointwise), x, frozen, pointwise


def path_checks():
    rows = []
    nodes, weights = np.polynomial.legendre.leggauss(20)
    modes = np.array([[.3, .5, -.7, .9], [1.3, -.8, .9, 1.7]])
    for (length, depth), eta in itertools.product([(3, 4), (3, 8), (5, 4)], [.001, .005]):
        frozen_integral = np.zeros(len(modes))
        pointwise_integral = np.zeros(len(modes))
        for t, weight in zip((nodes+1)*eta/2, weights*eta/2):
            frozen, pointwise, *_ = path_divergences(modes, t, length, depth)
            frozen_integral += weight*frozen
            pointwise_integral += weight*pointwise
        exact = log_gram(modes, length, depth)-log_gram(modes+np.array([2*length*eta, 0., 0., 0.]), length, depth)
        error = float(abs(pointwise_integral-exact).max())
        assert error < 2e-10
        f, p, x, rf, rp = path_divergences(modes, eta, length, depth)
        interpolation_errors = []
        for coefficient in [-1., 0., .5, 1., 2.]:
            r = (1-coefficient)*rf+coefficient*rp
            assert abs(x@r-np.eye(4)).max() < 2e-10
            _, _, xp, _, _, e, *_ = alias_matrices(modes+np.array([2*length*eta, 0., 0., 0.]), length, depth)
            actual = -4*np.trace((xp+1j*x*e)@r, axis1=1, axis2=2).real
            interpolation_errors.append(float(abs(actual-((1-coefficient)*f+coefficient*p)).max()))
        assert max(interpolation_errors) < 2e-10
        rows.append(dict(block_length=length, rolls=depth, displacement=eta,
                         mode_count=len(modes), log_gram_ratio_identity_error=error,
                         frozen_log_jacobians=frozen_integral.tolist(),
                         pointwise_log_jacobians=pointwise_integral.tolist(),
                         right_inverse_family_coefficients=[-1., 0., .5, 1., 2.],
                         divergence_affinity_errors=interpolation_errors,
                         original_symbol_commuting_path_calculation=True,
                         arbitrary_nonlinear_flow_not_integrated=True))
    return rows


def periodic_integral_checks():
    rows = []
    for length, depth, transverse in [(3, 4, [.5, -.7, .9]), (3, 8, [.5, -.7, .9]),
                                      (5, 4, [.5, -.7, .9]), (3, 4, [0., 0., 0.])]:
        refinements = []
        for count in [32, 64, 128, 256]:
            modes = np.column_stack([2*np.pi*np.arange(count)/count, np.tile(transverse, (count, 1))])
            pointwise, frozen = [], []
            for start in range(0, count, 16):
                d = geometry(modes[start:start+16], length, depth)
                pointwise.extend(d['pointwise'])
                frozen.extend(d['frozen'])
            refinements.append(dict(points=count, pointwise_integral_estimate=float(np.mean(pointwise)),
                                    frozen_integral_estimate=float(np.mean(frozen))))
        assert abs(refinements[-1]['pointwise_integral_estimate']) < 2e-7
        rows.append(dict(block_length=length, rolls=depth, transverse_mode=transverse,
                         refinements=refinements,
                         periodic_derivative_zero_integral_proved_analytically=True,
                         quadrature_not_used_as_a_universal_certificate=True))
    return rows


def finite_grid_checks():
    rows = []
    length = 3
    for depth, coarse in itertools.product([4, 8], [2, 4, 8]):
        grid = np.array(list(itertools.product(2*np.pi*np.fft.fftfreq(coarse), repeat=4)))
        eta = 1/(4*length*coarse)
        values = np.zeros(2)
        for start in range(0, len(grid), 32):
            modes = grid[start:start+32]
            initial = log_gram(modes, length, depth)
            for at, sign in enumerate([1, -1]):
                shifted = modes+np.array([sign*2*length*eta, 0., 0., 0.])
                values[at] += np.sum(initial-log_gram(shifted, length, depth))
        error = float(abs(values[0]-values[1]))
        assert error < 2e-8*(1+abs(values).max())
        rows.append(dict(block_length=length, rolls=depth, coarse_period=coarse,
                         displacement=eta, positive_time_log_jacobian=float(values[0]),
                         negative_time_log_jacobian=float(values[1]), evenness_error=error,
                         original_patch_buffer_satisfied=False,
                         finite_periodized_probe_not_calendar_verification=True))
    return rows


def main():
    groups = dict(original_symbol_curvatures=curvature_checks(), orthogonal_covariance=matrix_covariance_checks(),
                  commuting_path_jacobians=path_checks(), periodic_derivative_integrals=periodic_integral_checks(),
                  finite_four_dimensional_grids=finite_grid_checks())
    local = ['scripts/probe_yang_mills_pointwise_lift.py', 'scripts/probe_yang_mills_lift_volume.py',
             'scripts/probe_yang_mills_volume_growth.py', 'scripts/probe_yang_mills_calendar_lift.py',
             'scripts/probe_yang_mills_slow_lift_volume.py', 'scripts/probe_yang_mills_gauge_selection.py']
    upstream = ['YM/RG/Patch.lean', 'YM/RG/History.lean', 'YM/RG/Block.lean', 'YM/Branch/Predict.lean']
    sha = lambda p: hashlib.sha256(p.read_bytes()).hexdigest()
    record = dict(status='pointwise_lift_diagnostics_passed', **groups,
                  source_sha256={p: sha(ROOT/p) for p in local},
                  upstream_source_sha256={p: sha(PIN/p) for p in upstream},
                  comparison_lift_uses_original_full_predictor=True,
                  prior_frozen_lift_not_replaced=True,
                  pointwise_lift_commuting_volume_coefficient_zero_analytic=True,
                  commuting_log_jacobian_vanishes_along_original_calendar_analytic=True,
                  affine_lift_family_volume_sign_dependence_analytic=True,
                  pointwise_slow_flux_leading_quadratic_volume_coefficient_zero_analytic=True,
                  tree_compensation_jacobian_controlled=False,
                  typical_retained_background_coverage_proved=False,
                  original_selected_history_constructed=False,
                  new_statements_lean_verified=False, mass_gap_proved=False)
    (ROOT/'data/yang_mills_pointwise_lift_diagnostic.json').write_text(json.dumps(record, indent=2)+'\n')
    print(json.dumps(dict(status=record['status'], cases={k: len(v) for k, v in groups.items()}, mass_gap_proved=False)))


if __name__ == '__main__':
    main()
