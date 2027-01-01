#!/usr/bin/env python3
"""Check exact source-curvature reduction to disjoint periodic seam currents.

The actual-output identities are analytic for gauge-invariant original RG
outputs. Computed posteriors below are explicitly comparison laws, never
the actual evolving four-dimensional input/tag posterior. No mass gap.
"""
import hashlib
import itertools
import math
from pathlib import Path
import json

import numpy as np
from scipy.special import ive, logsumexp

from probe_yang_mills_covariant_noise import second_moment_cubature
from probe_yang_mills_linearized_blocking import qexp, qinv, qmul
from probe_yang_mills_noise_transport import disk_quadrature, log_h

ROOT = Path(__file__).resolve().parents[1]
PIN = ROOT/'tmp/ym-20261028-upstream/submissions/openai-20261028/submission'
ONE = np.array([1., 0., 0., 0.])
K = np.array([0., 0., 0., 1.])


def mean_real(alpha):
    return float(ive(2, alpha)/ive(1, alpha))


def seam_geometry_checks():
    rows = []
    rng = np.random.default_rng(2026111401)
    for period in [4, 6, 8, 12]:
        for _ in range(3):
            r, s = rng.choice(period, 2, replace=False)
            time, u, v = rng.uniform(-.2, .2, 3)
            angle = np.full(period, time)
            angle[r] += period*u
            angle[s] += period*v
            gauge_angle = np.r_[0., np.cumsum(angle-time-u-v)]
            assert abs(gauge_angle[-1]) < 3e-15
            sites = np.indices((period,)*4)
            field = np.broadcast_to(ONE, (period,)*4+(4, 4)).copy()
            field[..., 0, :] = qexp(angle[sites[0]][..., None]*K[1:])
            gauge = qexp(gauge_angle[sites[0]][..., None]*K[1:])
            changed = np.stack([qmul(qmul(gauge, field[..., axis, :]),
                                         qinv(np.roll(gauge, -1, axis=axis)))
                                for axis in range(4)], axis=-2)
            target = np.broadcast_to(ONE, field.shape).copy()
            target[..., 0, :] = qexp((time+u+v)*K[1:])
            error = float(abs(changed-target).max())
            assert error < 3e-14
            rows.append(dict(period=period, seams=[int(r), int(s)],
                             base_angle=float(time), seam_parameters=[float(u), float(v)],
                             periodic_gauge_closure_error=float(abs(gauge_angle[-1])),
                             full_four_dimensional_gauge_identity_error=error))
    return rows


def mixture_checks():
    rows = []
    rng = np.random.default_rng(2026111402)
    for alpha, trial in itertools.product([.5, 2., 8., 32.], range(3)):
        centers = rng.normal(size=(9, 4, 4))
        centers /= np.linalg.norm(centers, axis=-1, keepdims=True)
        weights = rng.uniform(.1, 1., len(centers))
        weights /= weights.sum()
        angle = rng.uniform(-.2, .2, 4)
        observed = qexp(angle[:, None]*K[1:])
        logs = np.log(weights)+alpha*np.einsum('ei,hei->h', observed, centers)
        p = np.exp(logs-logsumexp(logs))
        score = np.einsum('ei,hei->he', qmul(K, observed), centers)
        covariance = float(p@(score[:, 0]*score[:, 2])-(p@score[:, 0])*(p@score[:, 2]))
        exact = alpha**2*covariance

        def value(a, b):
            angles = angle.copy()
            angles[0] += a
            angles[2] += b
            v = qexp(angles[:, None]*K[1:])
            return float(logsumexp(np.log(weights)+alpha*np.einsum('ei,hei->h', v, centers)))

        def mixed(h):
            return (value(h, h)-value(h, -h)-value(-h, h)+value(-h, -h))/(4*h*h)

        h = .001
        checked = (4*mixed(h/2)-mixed(h))/3
        error = abs(checked-exact)/(1+abs(exact))
        assert error < 3e-7
        rows.append(dict(alpha=alpha, trial=trial, latent_components=len(centers),
                         mixed_source_derivative=exact, relative_difference_error=error,
                         disjoint_observed_links=[0, 2],
                         model='finite original-noise comparison mixture; not gauge invariant or Selected'))
    return rows


def two_link_haar_checks():
    points, log_mass = disk_quadrature()
    nodes, weights = np.polynomial.legendre.leggauss(16)
    rows = []
    for alpha, angle in itertools.product([.5, 2., 8., 32.], [0., .03, .2]):
        def current_covariance(time):
            z = 2*alpha*math.cos(time)
            logs = log_mass+z*points[:, 0]
            p = np.exp(logs-logsumexp(logs))
            j0 = -math.sin(time)*points[:, 0]+math.cos(time)*points[:, 1]
            j1 = -math.sin(time)*points[:, 0]-math.cos(time)*points[:, 1]
            return float(p@(j0*j1)-(p@j0)*(p@j1))

        z = 2*alpha*math.cos(angle)
        a = mean_real(z)
        variance = 1-3*a/z-a*a
        hessian = -2*alpha*math.cos(angle)*a+4*alpha**2*math.sin(angle)**2*variance
        covariance = current_covariance(angle)
        error = abs(hessian-4*alpha**2*covariance)
        assert error < 3e-10
        integrated = 0.
        for node, weight in zip(nodes, weights):
            at = angle*(node+1)/2
            integrated += weight*(angle-at)*4*alpha**2*current_covariance(at)*angle/2
        exact = log_h(z)-log_h(2*alpha)
        assert abs(integrated-exact) < 3e-10
        rows.append(dict(alpha=alpha, angle=angle, distinct_seam_covariance=covariance,
                         source_hessian=hessian, seam_hessian_identity_error=error,
                         finite_density_difference=exact, integrated_covariance_error=abs(integrated-exact),
                         full_continuous_site_haar=True, original_su2_noise=True,
                         model='two-link flat-orbit cycle comparison, not a 4D RG output'))
    return rows


def loop_cubature_checks():
    rows = []
    epsilon = .6
    for length, alpha, phase in itertools.product([2, 3, 4], [.5, 4., 16.], [0., .25]):
        points, weights = second_moment_cubature(alpha)
        indices = np.array(list(itertools.product(range(len(points)), repeat=length)))
        observed = qexp(phase/length*K[1:])
        centers = qmul(points[indices], observed)
        holonomy = np.broadcast_to(ONE, (len(indices), 4)).copy()
        for edge in range(length):
            holonomy = qmul(holonomy, centers[:, edge, :])
        base_mass = np.prod(weights[indices], axis=1)
        tilted_mass = base_mass*(1+epsilon*holonomy[:, 0])
        normalization = float(tilted_mass.sum())
        posterior = tilted_mass/normalization
        j = np.einsum('i,hei->he', qmul(K, observed), centers)
        actual_mean = float(posterior@j[:, 0])
        actual_covariance = float(posterior@(j[:, 0]*j[:, 1])
                                  -(posterior@j[:, 0])*(posterior@j[:, 1]))
        b = epsilon*mean_real(alpha)**length
        expected_z = 1+b*math.cos(phase)
        expected_mean = -b*math.sin(phase)/(alpha*expected_z)
        expected_covariance = -b*(math.cos(phase)+b)/(alpha**2*expected_z**2)
        errors = [abs(normalization-expected_z), abs(actual_mean-expected_mean),
                  abs(actual_covariance-expected_covariance)]
        assert max(errors) < 3e-13
        rows.append(dict(cycle_length=length, alpha=alpha, total_holonomy_angle=phase,
                         density_normalization_error=errors[0], posterior_current_mean_error=errors[1],
                         disjoint_current_covariance_error=errors[2], covariance=expected_covariance,
                         original_noise_moments_through_degree_two=True,
                         cubature_not_valid_for_arbitrary_exponentials=True,
                         model='smooth winding-loop prediction prior; not the actual evolving prior'))
    return rows


def loop_scaling_checks():
    rows = []
    epsilon = .6
    nodes, weights = np.polynomial.legendre.leggauss(16)
    for period, regime in itertools.product([8, 16, 32, 64, 128, 256], ['fixed', 'growing']):
        alpha = 8. if regime == 'fixed' else float(period)
        b = epsilon*math.exp(period*math.log(mean_real(alpha)))
        eta = 1/(4*period)
        difference = period**3*math.log1p(b*(math.cos(.25)-1)/(1+b))

        def covariance(time):
            return -period**3*b*(math.cos(period*time)+b)/(alpha**2*(1+b*math.cos(period*time))**2)

        integral = sum(weight*(eta-eta*(node+1)/2)*covariance(eta*(node+1)/2)*eta/2
                       for node, weight in zip(nodes, weights))
        restored = alpha**2*period**2*integral
        error = abs(restored-difference)/(1+abs(difference))
        assert error < 2e-13
        rows.append(dict(period=period, alpha=alpha, regime=regime, winding_amplitude=b,
                         source_log_density_difference=difference,
                         negative_cost_per_N_squared=-difference/period**2,
                         negative_cost_per_N_cubed=-difference/period**3,
                         normalized_negative_seam_covariance_at_zero=-covariance(0)/period**2,
                         finite_angle_seam_reconstruction_relative_error=error,
                         full_four_dimensional_gauge_invariant_comparison=True,
                         actual_rg_prediction_prior=False))
    return rows


def main():
    groups = dict(periodic_seam_gauges=seam_geometry_checks(),
                  disjoint_mixture_derivatives=mixture_checks(),
                  continuous_cycle_posterior=two_link_haar_checks(),
                  winding_loop_posterior=loop_cubature_checks(),
                  winding_loop_scaling=loop_scaling_checks())
    local = ['scripts/probe_yang_mills_source_seam.py',
             'scripts/probe_yang_mills_lift_volume.py',
             'scripts/probe_yang_mills_lift_volume_sign.py',
             'scripts/probe_yang_mills_noise_transport.py',
             'scripts/probe_yang_mills_covariant_noise.py',
             'scripts/probe_yang_mills_linearized_blocking.py']
    upstream = ['YM/RG/Block.lean', 'YM/RG/History.lean', 'YM/Branch/Transport.lean',
                'YM/Branch/Predict.lean']
    sha = lambda p: hashlib.sha256(p.read_bytes()).hexdigest()
    record = dict(status='source_seam_diagnostics_passed', **groups,
                  source_sha256={p: sha(ROOT/p) for p in local},
                  upstream_source_sha256={p: sha(PIN/p) for p in upstream},
                  exact_actual_output_disjoint_seam_identity_analytic=True,
                  exact_actual_output_finite_angle_density_reduction_analytic=True,
                  original_input_tag_weights_retained=True,
                  latent_branch_boundaries_not_differentiated=True,
                  conditional_combined_density_volume_criterion_analytic=True,
                  actual_posterior_seam_correlation_bound_proved=False,
                  actual_source_density_cost_controlled=False,
                  calendar_uniform_constants_proved=False,
                  actual_varying_flux_escape_controlled=False,
                  selected_history_constructed=False, new_statements_lean_verified=False,
                  mass_gap_proved=False)
    (ROOT/'data/yang_mills_source_seam_diagnostic.json').write_text(json.dumps(record, indent=2)+'\n')
    print(json.dumps(dict(status=record['status'], cases={k: len(v) for k, v in groups.items()},
                         mass_gap_proved=False)))


if __name__ == '__main__':
    main()
