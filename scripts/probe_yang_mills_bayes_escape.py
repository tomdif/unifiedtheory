#!/usr/bin/env python3
"""Audit posterior-averaged escape and the exact frame-selection cost.

Finite Q8 quadrature is an explicitly DIFFERENT comparison model. Continuous
noise samples use the original SU2 noise on one face with a finite gauge
catalog, not a four-dimensional Wilson law or the full gauge posterior.
The all-period claims are analytic Bayes/change-of-variables arguments.
"""
from __future__ import annotations

import hashlib
import itertools
import json
import math
from pathlib import Path

import numpy as np
from scipy.special import ive, logsumexp

from probe_yang_mills_covariant_noise import face_value
from probe_yang_mills_flux_orbit import random_units
from probe_yang_mills_global_axis_response import original_noise
from probe_yang_mills_linearized_blocking import qexp, qinv, qmul
from probe_yang_mills_noise_transport import disk_quadrature, log_h

ROOT = Path(__file__).resolve().parents[1]
PIN = ROOT/'tmp/ym-20261028-upstream/submissions/openai-20261028/submission'
ONE = np.array([1., 0., 0., 0.])
Q8 = np.r_[np.eye(4), -np.eye(4)]
SOURCE, TARGET = np.array([0, 1, 3, 0]), np.array([1, 2, 2, 3])
BASE = np.array([ONE, ONE, ONE, -ONE])
BASE_GENERATOR = Q8[[1, 2, 1, 2]]


def action(links):
    return 1-face_value(links)[..., 0]


def catalog():
    # C4^4 acts on a single square; it is a finite closed gauge subgroup.
    indices = np.array(list(itertools.product([0, 3, 4, 7], repeat=4)))
    frames = Q8[indices]
    centers = qmul(qmul(frames[:, SOURCE], BASE), qinv(frames[:, TARGET]))
    generators = qmul(qmul(frames[:, SOURCE], BASE_GENERATOR), qinv(frames[:, SOURCE]))
    return frames, centers, generators


def finite_group_checks():
    frames, centers, generators = catalog()
    digits = np.array(list(itertools.product(range(8), repeat=4)))
    observations = Q8[digits]
    powers = np.array([8**3, 8**2, 8, 1])
    multiplication = np.argmax(qmul(Q8[:, None], Q8[None, :])@Q8.T, axis=-1)
    generator_indices = np.argmax(generators@Q8.T, axis=-1)
    inverse_generator_indices = np.argmax(qinv(generators)@Q8.T, axis=-1)
    maps = [np.sum(multiplication[g[None, :, :], digits[:, None, :]]*powers, axis=-1)
            for g in [generator_indices, inverse_generator_indices]]
    for mapping in maps:
        assert all(np.array_equal(np.sort(mapping[:, h]), np.arange(len(digits))) for h in range(len(frames)))
    actions = action(observations)
    gains = [actions[:, None]-actions[mapping] for mapping in maps]
    symmetric = .5*(gains[0]+gains[1])
    dots = np.einsum('vei,hei->vh', observations, centers)
    base_index = int(np.argmax(BASE@Q8.T, axis=-1)@powers)
    reference_gain = float(symmetric[base_index, 0])
    assert reference_gain == 2.
    rows = []
    for alpha in [.25, 1., 4.]:
        scores = alpha*dots
        log_z = logsumexp(scores, axis=1)-math.log(len(frames))
        log_posterior = scores-logsumexp(scores, axis=1)[:, None]
        posterior = np.exp(log_posterior)
        log_partition = math.log((math.exp(alpha)+math.exp(-alpha)+6)/8)
        log_probability = log_z-4*log_partition-math.log(len(digits))
        assert abs(float(logsumexp(log_probability))) < 2e-14
        probability = np.exp(log_probability)
        # A separate finite comparison input law: orbit prior mixed with
        # independent Haar centers, whose noisy output is Haar.
        other_log_probability = np.logaddexp(math.log(.35)+log_probability,
                                            math.log(.65)-math.log(len(digits)))
        a = (math.exp(alpha)-math.exp(-alpha))/(math.exp(alpha)+math.exp(-alpha)+6)
        mean_target = a**4*reference_gain
        gain_bar = np.sum(posterior*symmetric, axis=1)
        radial_bar = np.sum(posterior*dots, axis=1)  # r_e=1 at t=pi/2.
        costs = [log_posterior-log_posterior[mapping, np.arange(len(frames))[None, :]] for mapping in maps]
        selection = np.sum(posterior*.5*(costs[0]+costs[1]), axis=1)
        mean_error = abs(float(probability@gain_bar)-mean_target)
        assert mean_error < 3e-14
        assert abs(float(probability@radial_bar)-4*a) < 1e-12
        fixed_probability = np.exp(scores[:, 0]-4*log_partition-math.log(len(digits)))
        assert abs(float(fixed_probability@gain_bar)-mean_target) < 3e-14
        for lam in [-2., -.5, .5, 2.]:
            averaged_mgf = float(logsumexp(log_probability+lam*(gain_bar-mean_target)))
            fixed_mgf = float(logsumexp(np.log(fixed_probability)+lam*(symmetric[:, 0]-mean_target)))
            assert averaged_mgf <= fixed_mgf+3e-14
        covariance_error = 0.
        for vertex in range(4):
            g = np.broadcast_to(ONE, (4, 4)).copy()
            g[vertex] = Q8[3]
            changed = qmul(qmul(g[SOURCE], observations), qinv(g[TARGET]))
            permutation = np.argmax(changed@Q8.T, axis=-1)@powers
            covariance_error = max(covariance_error, float(np.max(abs(gain_bar[permutation]-gain_bar))))
        assert covariance_error < 3e-14
        for beta in [.5, 2., 8.]:
            log_wilson = -beta*actions-logsumexp(-beta*actions)
            exact_logs = [float(logsumexp(log_wilson[:, None]+log_posterior+beta*g-c))
                          for g,c in zip(gains,costs)]
            assert max(abs(v) for v in exact_logs) < 3e-14
            jensen_log = float(logsumexp(log_wilson+beta*gain_bar-selection))
            assert jensen_log <= 3e-14
            ell = log_probability+beta*actions
            residual = np.sum(posterior*(ell[:, None]-.5*(ell[maps[0]]+ell[maps[1]])), axis=1)
            cost_error = float(np.max(abs(residual+selection-beta*gain_bar-alpha*radial_bar)))
            assert cost_error < 3e-13
            other_ell = other_log_probability+beta*actions
            other_signed_costs = [other_ell[:, None]-other_ell[mapping] for mapping in maps]
            other_exact_logs = [float(logsumexp(other_log_probability[:, None]+log_posterior
                                                +beta*g-d-c))
                                for g,d,c in zip(gains,other_signed_costs,costs)]
            assert max(abs(v) for v in other_exact_logs) < 3e-14
            other_residual = np.sum(posterior*.5*(other_signed_costs[0]+other_signed_costs[1]), axis=1)
            log_ratio = other_log_probability-log_probability
            ratio_difference = np.sum(posterior*(log_ratio[:, None]
                                                -.5*(log_ratio[maps[0]]+log_ratio[maps[1]])), axis=1)
            other_error = float(np.max(abs(other_residual+selection-beta*gain_bar
                                          -alpha*radial_bar-ratio_difference)))
            assert other_error < 3e-13
            rows.append(dict(alpha=alpha,beta=beta,observations=len(digits),latent_frames=len(frames),
                             model='finite Q8 link law and C4^4 gauge prior; NOT the original SU2 model',
                             exact_bayes_mean_error=mean_error,finite_gauge_covariance_error=covariance_error,
                             signed_change_of_variables_log_integrals=exact_logs,
                             posterior_averaged_exponential_log_integral=jensen_log,
                             maximum_matched_residual_plus_selection_identity_error=cost_error,
                             different_mixture_signed_log_integrals=other_exact_logs,
                             maximum_different_mixture_cost_identity_error=other_error,
                             mean_selection_cost=float(probability@selection),
                             mean_combined_cost=float(probability@(selection+residual))))
    return rows


def posterior_values(observed, centers, generators, alpha, time):
    scores = alpha*np.einsum('bei,hei->bh', observed, centers)
    log_posterior = scores-logsumexp(scores, axis=1)[:, None]
    posterior = np.exp(log_posterior)
    plus = qmul(qexp(time*generators[..., 1:])[None], observed[:, None])
    minus = qmul(qexp(-time*generators[..., 1:])[None], observed[:, None])
    gains = action(observed)[:, None]-.5*(action(plus)+action(minus))
    averaged = np.sum(posterior*gains, axis=1)
    assert np.all(averaged <= logsumexp(log_posterior+gains, axis=1)+3e-14)
    return averaged


def original_noise_checks():
    rng = np.random.default_rng(2026111415)
    frames, centers, generators = catalog()
    rows = []
    count = 3072
    for alpha, time in itertools.product([.5, 4., 32.], [.3, .7]):
        observed = qmul(original_noise(rng, (count, 4), alpha), BASE)
        values = np.concatenate([posterior_values(batch, centers, generators, alpha, time)
                                 for batch in np.array_split(observed, count//48)])
        a = float(ive(2, alpha)/ive(1, alpha))
        reference = float(action(BASE)-.5*(action(qmul(qexp(time*BASE_GENERATOR[:, 1:]), BASE))
                                            +action(qmul(qexp(-time*BASE_GENERATOR[:, 1:]), BASE))))
        target = a**4*reference
        se = float(values.std(ddof=1)/math.sqrt(count))
        z = abs(float(values.mean())-target)/max(se, 1e-15)
        assert z < 7
        g = frames[int(rng.integers(len(frames)))]
        changed = qmul(qmul(g[SOURCE], observed[:16]), qinv(g[TARGET]))
        changed_values = posterior_values(changed, centers, generators, alpha, time)
        gauge_error = float(np.max(abs(changed_values-values[:16])))
        assert gauge_error < 3e-14
        rows.append(dict(alpha=alpha,time=time,samples=count,exact_mean=target,
                         empirical_mean=float(values.mean()),standard_errors=z,
                         maximum_finite_gauge_covariance_error=gauge_error,
                         original_su2_noise=True,full_continuous_gauge_posterior=False,
                         geometry='single face comparison, not the 4D flux field'))
    return rows


def selection_curvature_checks():
    rng = np.random.default_rng(2026111416)
    _, centers, generators = catalog()
    rows = []
    for alpha, profile, trial in itertools.product([.5, 2., 8., 32.], ['unit', 'unequal'], range(2)):
        magnitudes = np.ones(4) if profile == 'unit' else np.array([.2, .7, .5, .9])
        tangent = generators*magnitudes[None, :, None]
        observed = random_units(rng, (4,))
        center_dots = np.einsum('ei,hei->he', observed, centers)
        scores = alpha*center_dots.sum(axis=1)
        p = np.exp(scores-logsumexp(scores))
        z0 = float(logsumexp(scores))
        velocity = qmul(tangent, observed)
        replica_score = np.einsum('hei,kei->hk', velocity, centers)
        means = replica_score@p
        variances = (replica_score**2)@p-means**2
        assert variances.min() > -2e-14
        coefficient = float(alpha**2*(p@variances))

        def cost(time):
            zs = []
            for sign in [1, -1]:
                moved = qmul(qexp(sign*time*tangent[..., 1:]), observed)
                zs.append(logsumexp(alpha*np.einsum('hei,kei->hk', moved, centers), axis=1))
            r = 2*np.sin(time*magnitudes/2)**2
            return float(alpha*np.sum(r*(p@center_dots))+p@(.5*(zs[0]+zs[1])-z0))

        step = .002
        coarse, fine = 2*cost(step)/step**2, 2*cost(step/2)/(step/2)**2
        extrapolated = (4*fine-coarse)/3
        error = abs(extrapolated-coefficient)
        assert error < 3e-5
        rows.append(dict(alpha=alpha,profile=profile,trial=trial,exact_curvature=coefficient,
                         extrapolated_curvature=extrapolated,maximum_error=error,
                         original_su2_likelihood=True,finite_frame_catalog=True))
    return rows


def forest_cost_checks():
    points, log_mass = disk_quadrature()
    rows = []
    for alpha, time in itertools.product([.1, 1., 8., 64.], [.01, .2, .7]):
        a = float(ive(2, alpha)/ive(1, alpha))
        r = 2*math.sin(time/2)**2
        weights = np.exp(log_mass+alpha*points[:, 0]-log_h(alpha))
        integrated = float(weights@(alpha*r*points[:, 0]))
        exact = alpha*a*r
        assert abs(integrated-exact) < 2e-11
        rows.append(dict(alpha=alpha,time=time,one_link_selection_cost=exact,
                         quadrature_error=abs(integrated-exact),full_haar_gauge_prior=True,
                         geometry='forest: marginal link law is exactly Haar, no Wilson faces'))
    return rows


def wide_budget_checks():
    rows = []
    for n, alpha in itertools.product([8, 16, 64, 256, 1024], [.5, 4., 64.]):
        y=(np.arange(n)+n//2)%n-n//2
        f=np.cos(math.pi*y/n)
        f[y == -n//2] = 0.
        time=1/(4*n)
        r=2*np.sin(time*f/2)**2
        total=2*n**3*float(r.sum())
        squared=2*n**3*float((r*r).sum())
        a=float(ive(2,alpha)/ive(1,alpha))
        assert n*n/64 <= total <= n*n/32+1e-11
        assert squared <= 1/1024+1e-15
        log_failure=-alpha*a*total**2/(8*squared)
        assert log_failure <= -alpha*a*n**4/32
        rows.append(dict(period=n,alpha=alpha,radial_weight_sum=total,radial_weight_square_sum=squared,
                         matched_cost_extra_lower=alpha*a*n*n/128,
                         exact_radial_failure_log_bound=log_failure,
                         simple_radial_failure_log_bound=-alpha*a*n**4/32,
                         gain_failure_log_bound=-121*alpha*a**7/2654208,
                         model='matched original-noise unit-flux orbit comparison; not a Selected history'))
    return rows


def main():
    groups=dict(finite_group_identity=finite_group_checks(),original_noise_comparison=original_noise_checks(),
                selection_curvature=selection_curvature_checks(),forest_selection_cost=forest_cost_checks(),
                uniform_wide_budgets=wide_budget_checks())
    local=['scripts/probe_yang_mills_bayes_escape.py','scripts/probe_yang_mills_covariant_noise.py',
           'scripts/probe_yang_mills_flux_orbit.py','scripts/probe_yang_mills_global_axis_response.py',
           'scripts/probe_yang_mills_linearized_blocking.py','scripts/probe_yang_mills_noise_transport.py',
           'scripts/probe_yang_mills_symmetric_escape.py','data/yang_mills_symmetric_escape_diagnostic.json',
           'scripts/probe_yang_mills_rooted_escape.py','scripts/probe_yang_mills_flat_slice_recovery.py']
    record=dict(status='bayes_escape_checks_passed',**groups,
                source_sha256={p:hashlib.sha256((ROOT/p).read_bytes()).hexdigest() for p in local},
                upstream_source_sha256={p:hashlib.sha256((PIN/p).read_bytes()).hexdigest()
                                       for p in ['YM/RG/Block.lean','YM/Next/MULTISOURCE/GradeHelp.lean']},
                gauge_invariant_noisy_flux_gain_mean_and_mgf_analytic=True,
                posterior_selection_change_of_variables_identity_analytic=True,
                posterior_selection_curvature_is_replica_variance_analytic=True,
                matched_comparison_combined_cost_has_high_probability_volume_floor_analytic=True,
                uniform_selection_cost_bound_proved=False,actual_evolved_residual_cost_bound_proved=False,
                posterior_is_actual_selected_input_posterior=False,full_gauge_posterior_computed=False,
                selected_history_constructed=False,full_wilson_measure_sampled=False,
                new_statements_lean_verified=False,mass_gap_proved=False)
    (ROOT/'data/yang_mills_bayes_escape_diagnostic.json').write_text(json.dumps(record,indent=2)+'\n')
    print(json.dumps(dict(status=record['status'],cases={k:len(v) for k,v in groups.items()},mass_gap_proved=False)))


if __name__ == '__main__':
    main()
