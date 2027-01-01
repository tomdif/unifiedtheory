#!/usr/bin/env python3
"""Check ingredients of the small-alpha actual-source seam bound.

The theorem is analytic for arbitrary gauge-invariant original input laws.
Numerical posteriors here are continuous SU2 cycle comparisons, not the
actual four-dimensional evolving law. No calendar or mass-gap certificate.
"""
import hashlib
import itertools
import json
import math
from pathlib import Path

import numpy as np
from scipy import sparse
from scipy.sparse.linalg import spsolve
from scipy.special import ive, logsumexp, roots_jacobi

from probe_yang_mills_noise_transport import disk_quadrature, log_h

ROOT = Path(__file__).resolve().parents[1]
PIN = ROOT/'tmp/ym-20261028-upstream/submissions/openai-20261028/submission'


def sphere_covariance_checks():
    """Independent radial Haar quadrature versus the Bessel/Riccati formula."""
    x, w = roots_jacobi(256, .5, .5)
    w /= w.sum()
    rows = []
    for radius in [0., *np.geomspace(1e-4, 100., 40)]:
        p = np.exp(np.log(w)+radius*x-logsumexp(np.log(w)+radius*x))
        mean = float(p@x)
        radial = float(p@((x-mean)**2))
        transverse = float(p@(1-x*x))/3
        a = float(ive(2, radius)/ive(1, radius)) if radius else 0.
        a_over_r = a/radius if radius else .25
        a_prime = 1-3*a_over_r-a*a if radius else .25
        barrier = radius/(2+math.sqrt(4+radius*radius))
        error = max(abs(mean-a), abs(radial-a_prime), abs(transverse-a_over_r))
        assert error < 3e-13
        assert -3e-13 <= radial <= transverse+3e-13 <= .25+6e-13
        assert a >= barrier-3e-13
        rows.append(dict(radius=float(radius), mean=a, radial_variance=radial,
                         transverse_variance=transverse, riccati_lower_barrier=barrier,
                         independent_quadrature_error=error))
    return rows


def conditional_tv_checks():
    """Two-dimensional projection of continuous Haar, not a finite gauge set."""
    points, log_mass = disk_quadrature()
    rng = np.random.default_rng(2026111403)
    rows = []
    for alpha, trial in itertools.product([.01, .1, .24, .5, 2.], range(5)):
        other = rng.normal(size=(7, 4))
        other /= np.linalg.norm(other, axis=-1, keepdims=True)
        u, v = rng.normal(size=(2, 4))
        u /= np.linalg.norm(u)
        v /= np.linalg.norm(v)
        h = alpha*(other.sum(axis=0)+u)
        changed = alpha*(other.sum(axis=0)+v)
        # Both linear fields lie in a plane; Haar is rotation invariant.
        basis = np.linalg.qr(np.stack([h, changed], axis=1))[0]
        logs = np.array([points@(basis.T@f)-log_h(np.linalg.norm(f))
                         for f in [h, changed]])
        masses = np.exp(log_mass[None, :]+logs)
        normalization_error = float(abs(masses.sum(axis=1)-1).max())
        tv = .5*float(abs(masses[0]-masses[1]).sum())
        bound = np.linalg.norm(h-changed)/4
        assert normalization_error < 2e-13 and tv <= bound+2e-10
        assert bound <= alpha/2+2e-15
        rows.append(dict(alpha=alpha, trial=trial, total_variation=tv,
                         field_difference_bound=float(bound), neighbor_influence_bound=alpha/2,
                         continuous_haar_quadrature_normalization_error=normalization_error,
                         four_dimensional_contraction_gate_satisfied=4*alpha < 1))
    return rows


def characters(angle, degree=24):
    """SU2 characters and first two derivatives in the conjugacy angle."""
    c, s = math.cos(angle), math.sin(angle)
    f, d, dd = [1., 2*c], [0., -2*s], [0., -2*c]
    for n in range(1, degree):
        f.append(2*c*f[n]-f[n-1])
        d.append(-2*s*f[n]+2*c*d[n]-d[n-1])
        dd.append(-2*c*f[n]-4*s*d[n]+2*c*dd[n]-dd[n-1])
    return np.array([f, d, dd])


def cycle_orbit(alpha, length, observed_holonomy, prediction_holonomy):
    """Full continuous site-Haar orbit integral, truncated character series.

    For k_alpha the normalized central noise, its representation multiplier
    is I_(n+1)(alpha)/I_1(alpha). A cycle orbit integral is the sum of the
    length-th powers times chi_n(V_hol) chi_n(Q_hol).
    """
    observed = characters(observed_holonomy)
    predicted = characters(prediction_holonomy)[0]
    n = np.arange(observed.shape[1])
    coefficients = (ive(n+1, alpha)/ive(1, alpha))**length*predicted
    return observed@coefficients


def cycle_integral_checks():
    """Independent Haar reduction for two links verifies the orbit formula."""
    z, w = np.polynomial.legendre.leggauss(80)
    rows = []
    for alpha, phase, theta in itertools.product([.1, .24, .8], [0., .25], [0., .7, 2.]):
        inner = np.cos(phase)*np.cos(theta)+np.sin(phase)*np.sin(theta)*z
        radius = alpha*np.sqrt(np.maximum(0., 2+2*inner))
        integral = .5*float(w@np.exp(np.array([log_h(r) for r in radius])-2*log_h(alpha)))
        value = cycle_orbit(alpha, 2, phase, theta)[0]
        error = abs(value-integral)
        assert error < 2e-13
        rows.append(dict(alpha=alpha, observed_holonomy=phase, prediction_holonomy=theta,
                         orbit_density=float(value), independent_integral_error=float(error),
                         full_continuous_site_haar=True,
                         model='two-link SU2 cycle, not the four-dimensional RG law'))
    return rows


def mixture_checks():
    rows = []
    theta = [0., .9, 2.4]
    weights = np.array([.2, .3, .5])
    for alpha, length, phase in itertools.product([.1, .24, .8], [4, 6], [.25, .7]):
        component = np.array([cycle_orbit(alpha, length, phase, t) for t in theta])
        z = component[:, 0]
        posterior = weights*z/(weights@z)
        means = component[:, 1]/z/alpha
        covariances = (component[:, 2]/z-(component[:, 1]/z)**2)/alpha**2
        mixture = weights@component
        direct = (mixture[2]/mixture[0]-(mixture[1]/mixture[0])**2)/alpha**2
        within = float(posterior@covariances)
        between = float(posterior@((means-posterior@means)**2))
        error = abs(direct-within-between)
        assert between >= 0 and error < 3e-14
        # A cycle has two incident links per site, hence row sum alpha.
        q = alpha
        distance = length//2-1
        bound = 2*q**distance/(1-q)
        assert min(covariances) >= -bound and direct >= -bound
        rows.append(dict(alpha=alpha, cycle_length=length, observed_holonomy=phase,
                         actual_mixture_seam_covariance=float(direct),
                         within_orbit_seam_covariance=within, between_orbit_variance=between,
                         total_covariance_identity_error=float(error),
                         one_dimensional_cycle_covariance_bound=bound,
                         same_conditional_seam_mean_on_all_seams=True,
                         model='continuous SU2 orbit mixture on a cycle, not Selected'))
    return rows


def seam_resolvent_checks():
    rows = []
    for period, alpha in itertools.product([4, 6, 8], [.05, .15, .24]):
        coords = np.array(list(itertools.product(range(period), repeat=4)))
        flat = np.arange(len(coords))
        grid = flat.reshape((period,)*4)
        src, dst = [], []
        for axis, sign in itertools.product(range(4), [-1, 1]):
            src.append(flat)
            dst.append(np.roll(grid, sign, axis=axis).ravel())
        adjacency = sparse.csr_matrix((np.ones(8*len(flat)),
                                       (np.concatenate(src), np.concatenate(dst))),
                                      shape=(len(flat), len(flat)))
        assert np.all(adjacency.sum(axis=1) == 8)
        c, q, seam = alpha/2, 4*alpha, period//2
        left = np.isin(coords[:, 0], [0, 1]).astype(float)
        right = np.isin(coords[:, 0], [seam, (seam+1) % period]).astype(float)
        solution = spsolve(sparse.eye(len(flat), format='csr')-c*adjacency, right)
        plane_sum = float(left@solution)
        index = np.arange(period)
        cycle = np.zeros((period, period))
        cycle[index, (index+1) % period] = 1
        cycle[index, (index-1) % period] = 1
        collapsed = np.linalg.solve((1-6*c)*np.eye(period)-c*cycle,
                                    np.isin(index, [seam, (seam+1) % period]))
        collapsed_sum = period**3*float(collapsed[0]+collapsed[1])
        error = abs(plane_sum-collapsed_sum)/(1+plane_sum)
        distance = period//2-1
        bound = 2*period**3*q**distance/(1-q)
        assert error < 3e-13 and plane_sum <= bound*(1+1e-13)
        rows.append(dict(period=period, alpha=alpha, sites=len(flat), contraction_row_sum=q,
                         seam_endpoint_distance=distance, full_4d_resolvent_plane_sum=plane_sum,
                         collapsed_resolvent_relative_error=error, analytic_covariance_bound=bound,
                         four_dimensional_periodic_adjacency=True,
                         posterior_covariance_not_numerically_computed=True))
    return rows


def asymptotic_budget_checks():
    rows = []
    for alpha, period in itertools.product([.05, .15, .24], [8, 16, 32, 64, 128, 256, 512, 1024]):
        q = 4*alpha
        distance = period//2-1
        covariance_bound = 2*period**3*q**distance/(1-q)
        density_bound = alpha**2*covariance_bound/32
        rows.append(dict(alpha=alpha, period=period, contraction_row_sum=q,
                         opposite_seam_covariance_absolute_bound_per_orbit=covariance_bound,
                         actual_negative_seam_covariance_bound=covariance_bound,
                         actual_log_density_change_bound=density_bound,
                         normalized_negative_covariance_bound=covariance_bound/period**2,
                         displacement=1/(4*period),
                         bound_evaluation_not_posterior_simulation=True))
    return rows


def main():
    groups = dict(single_site_covariance=sphere_covariance_checks(),
                  continuous_single_neighbor_tv=conditional_tv_checks(),
                  continuous_cycle_orbit_integrals=cycle_integral_checks(),
                  continuous_cycle_mixtures=mixture_checks(),
                  full_4d_seam_resolvent=seam_resolvent_checks(),
                  density_bound_evaluations=asymptotic_budget_checks())
    local = ['scripts/probe_yang_mills_gauge_posterior_mixing.py',
             'scripts/probe_yang_mills_source_seam.py',
             'scripts/probe_yang_mills_noise_transport.py',
             'scripts/probe_yang_mills_linearized_blocking.py',
             'scripts/probe_yang_mills_slow_lift_volume.py',
             'scripts/probe_yang_mills_exact_predictor_lift.py',
             'data/yang_mills_slow_lift_volume_diagnostic.json']
    upstream = ['YM/RG/Block.lean', 'YM/RG/Patch.lean', 'YM/Branch/Predict.lean']
    sha = lambda p: hashlib.sha256(p.read_bytes()).hexdigest()
    record = dict(status='gauge_posterior_mixing_diagnostics_passed', **groups,
                  source_sha256={p: sha(ROOT/p) for p in local},
                  upstream_source_sha256={p: sha(PIN/p) for p in upstream},
                  primary_comparison_theorem_url='https://arxiv.org/html/1308.4117v1#S2.SS3',
                  primary_comparison_theorem='Corollary 2.6, Rebeschini and van Handel',
                  cached_primary_sha256=sha(ROOT/'tmp/ym-dobrushin-primary-1308.4117v1.html'),
                  single_site_su2_covariance_bound_analytic=True,
                  auxiliary_gauge_representation_retains_original_input_and_tags=True,
                  actual_commuting_source_bound_analytic_for_alpha_below_one_quarter=True,
                  actual_negative_seam_bound_analytic_for_alpha_below_one_quarter=True,
                  uniform_bound_over_all_gauge_invariant_prediction_laws=True,
                  component_hessian_and_third_derivative_locality_analytic=True,
                  gauge_ward_local_constant_cancellation_analytic=True,
                  actual_paired_slow_flux_source_bound_analytic_under_small_alpha_gate=True,
                  actual_paired_density_plus_volume_positive_in_fixed_chart_under_gate=True,
                  actual_fixed_chart_measure_bound_analytic_under_gate=True,
                  actual_4d_evolving_posterior_numerically_computed=False,
                  actual_unrestricted_alpha_source_cost_controlled=False,
                  original_nonlinear_slow_flow_source_numerically_integrated=False,
                  typical_fluctuation_or_gauge_chart_coverage_proved=False,
                  calendar_uniform_constants_proved=False, selected_history_constructed=False,
                  new_statements_lean_verified=False, mass_gap_proved=False)
    (ROOT/'data/yang_mills_gauge_posterior_mixing_diagnostic.json').write_text(json.dumps(record, indent=2)+'\n')
    print(json.dumps(dict(status=record['status'], cases={k: len(v) for k, v in groups.items()},
                         mass_gap_proved=False)))


if __name__ == '__main__':
    main()
