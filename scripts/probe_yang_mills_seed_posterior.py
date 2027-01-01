#!/usr/bin/env python3
"""Finite comparison checks for the exact uniform-seed posterior argument.

The finite fine-link distributions and factor geometry are comparisons, not
the original continuous Wilson law. The exact seed sums test zero-support
handling. Full finite spectra test the all-function variance implication;
they are not a certificate of the continuum physical mass gap.
"""
import hashlib
import json
import math
from pathlib import Path

import numpy as np
from scipy.special import logsumexp

from probe_yang_mills_linearized_blocking import qexp, qinv, qmul

ROOT = Path(__file__).resolve().parents[1]
PIN = ROOT/'tmp/ym-20261028-upstream/submissions/openai-20261028/submission'


def bits(n):
    return (np.arange(2**n)[:, None] >> np.arange(n)[None, :]) & 1


def heatbath(probability, n):
    states = np.arange(2**n)
    transition = np.zeros((2**n, 2**n))
    conditional_one = np.empty((n, 2**n))
    for i in range(n):
        zero = states & ~(1 << i)
        one = zero | (1 << i)
        p_one = probability[one]/(probability[zero]+probability[one])
        conditional_one[i] = p_one
        transition[states, zero] += (1-p_one)/n
        transition[states, one] += p_one/n
    influence = np.zeros((n, n))
    for i in range(n):
        for j in range(n):
            if i != j:
                influence[i, j] = np.max(np.abs(
                    conditional_one[i]-conditional_one[i, states ^ (1 << j)]))
    symmetric = np.sqrt(probability)[:, None]*transition/np.sqrt(probability)[None, :]
    symmetry_error = float(np.max(np.abs(symmetric-symmetric.T)))
    assert symmetry_error < 3e-16
    spectrum = np.linalg.eigvalsh((symmetric+symmetric.T)/2)
    assert abs(spectrum[-1]-1) < 2e-15 and spectrum[0] > -2e-15
    return float(1-spectrum[-2]), influence, symmetry_error


def covariance(probability, values):
    centered = values-probability@values
    return centered.T@(probability[:, None]*centered)


def seed_model_checks():
    rng = np.random.default_rng(2026111481)
    assignments = bits(6)
    fine_id = assignments[:, 0]+2*assignments[:, 1]
    outputs = np.arange(2)[None, :]
    source_supports = [{0, 1, 2, 3, 4}, {0, 1, 2, 3, 5}]
    incidence = np.array([[int(a in support) for a in range(6)] for support in source_supports])
    rows = []
    for trial in range(2):
        fine_values = qexp(rng.normal(size=(2, 2, 3)))
        fine_bits = bits(2)
        fine_price = 1-qmul(fine_values[0, fine_bits[:, 0]],
                            qinv(fine_values[1, fine_bits[:, 1]]))[:, 0]
        site_weights = np.empty((4, 2, 2))
        for u, (a, b) in enumerate(fine_bits):
            site_weights[u, 0] = [.5, .5] if a == 0 else [1., 0.]
            site_weights[u, 1] = [0., 1.] if b == 0 else [.5, .5]
        bond_weights = np.empty((4, 2, 2, 2, 2))
        for u in range(4):
            for e in range(2):
                for t0 in range(2):
                    for t1 in range(2):
                        p = [0., .5, 1.][(u+e+2*t0+t1) % 3]
                        bond_weights[u, e, t0, t1] = [p, 1-p]
        predictions = qexp(rng.normal(size=(4, 2, 2, 2, 2, 3)))
        observed = qexp(rng.normal(size=(2, 3)))

        # First interpret the last four bits as actual site and bond tags.
        tags = assignments[:, 2:4]
        bond_tags = assignments[:, 4:6]
        tag_prior = site_weights[fine_id, 0, tags[:, 0]]*site_weights[fine_id, 1, tags[:, 1]]
        tag_prior *= np.prod(bond_weights[fine_id[:, None], outputs, tags[:, 0, None],
                                         tags[:, 1, None], bond_tags], axis=1)
        direct_pred = predictions[fine_id[:, None], outputs, tags[:, 0, None],
                                  tags[:, 1, None], bond_tags]
        direct_relative = qmul(observed[None, :, :], qinv(direct_pred))
        assert np.any(tag_prior == 0.)
        assert np.max(np.abs(np.bincount(fine_id, weights=tag_prior, minlength=4)-1)) < 1e-15

        # Independently interpret the same bits as uniform seeds at .25,.75.
        site_seeds = (assignments[:, 2:4]+.5)/2
        chosen_tags = (site_seeds >= site_weights[fine_id[:, None], np.arange(2)[None, :], 0]).astype(int)
        bond_seeds = (assignments[:, 4:6]+.5)/2
        chosen_bonds = (bond_seeds >= bond_weights[fine_id[:, None], outputs,
                        chosen_tags[:, 0, None], chosen_tags[:, 1, None], 0]).astype(int)
        seed_pred = predictions[fine_id[:, None], outputs, chosen_tags[:, 0, None],
                               chosen_tags[:, 1, None], chosen_bonds]
        seed_relative = qmul(observed[None, :, :], qinv(seed_pred))
        tag_state = (fine_id+4*chosen_tags[:, 0]+8*chosen_tags[:, 1]
                     +16*chosen_bonds[:, 0]+32*chosen_bonds[:, 1])

        for beta in [.001, .02, .05]:
            for alpha in [.005, .04, .1]:
                seed_log = -beta*fine_price[fine_id]+alpha*seed_relative[..., 0].sum(axis=1)
                log_z_seed = float(logsumexp(seed_log)-math.log(64))
                seed_probability = np.exp(seed_log-logsumexp(seed_log))
                with np.errstate(divide='ignore'):
                    direct_log = np.log(tag_prior)-beta*fine_price[fine_id]
                direct_log += alpha*direct_relative[..., 0].sum(axis=1)
                log_z_direct = float(logsumexp(direct_log)-math.log(4))
                direct_probability = np.exp(direct_log-logsumexp(direct_log))
                pushed = np.bincount(tag_state, weights=seed_probability, minlength=64)
                reparam_error = float(np.max(np.abs(pushed-direct_probability)))
                partition_error = abs(log_z_seed-log_z_direct)
                assert reparam_error < 3e-16 and partition_error < 2e-15
                seed_scores = (-alpha*seed_relative[..., 1:]).reshape(64, 6)
                direct_scores = (-alpha*direct_relative[..., 1:]).reshape(64, 6)
                seed_cov = covariance(seed_probability, seed_scores)
                direct_cov = covariance(direct_probability, direct_scores)
                covariance_error = float(np.max(np.abs(seed_cov-direct_cov)))
                assert covariance_error < 3e-17

                # A bounded pair factor replaces the Wilson action in this comparison.
                C = np.zeros((6, 6))
                for support, weight in [({0, 1}, beta)]+[(v, alpha) for v in source_supports]:
                    for a in support:
                        for b in support:
                            if a != b:
                                C[a, b] += weight
                q = float(C.sum(axis=1).max())
                assert abs(q-(beta+8*alpha)) < 2e-16 and q < 1
                joint_gap, influence, sym_error = heatbath(seed_probability, 6)
                assert np.max(influence-C) < 3e-16
                assert joint_gap >= (1-q)/6-2e-15
                marginal = np.bincount(fine_id, weights=seed_probability, minlength=4)
                marginal_gap, _, _ = heatbath(marginal, 2)
                assert marginal_gap >= (1-q)/2-2e-15
                marginal_AT = 1/(2*marginal_gap)
                assert marginal_AT <= 1/(1-q)+2e-14
                D = np.linalg.inv(np.eye(6)-C)
                score_budget = alpha**2*(incidence@D@incidence.T)
                cross_norm = float(np.linalg.svd(seed_cov[:3, 3:], compute_uv=False)[0])
                assert cross_norm <= score_budget[0, 1]+1e-16
                rows.append(dict(trial=trial, beta=beta, alpha=alpha, seed_states=64,
                                 original_tag_zero_masses_retained=True,
                                 pushforward_probability_error=reparam_error,
                                 log_partition_error=partition_error,
                                 full_score_covariance_error=covariance_error,
                                 comparison_interaction_row=q,
                                 maximum_influence_bound_excess=float(np.max(influence-C)),
                                 joint_heatbath_gap=joint_gap, joint_gap_lower=(1-q)/6,
                                 marginal_heatbath_gap=marginal_gap, marginal_gap_lower=(1-q)/2,
                                 actual_marginal_variance_tensorization_constant=marginal_AT,
                                 variance_tensorization_upper=1/(1-q),
                                 full_cross_score_covariance_operator_norm=cross_norm,
                                 cross_score_covariance_upper=float(score_budget[0, 1]),
                                 heatbath_reversibility_error=sym_error,
                                 actual_original_continuous_model=False,
                                 physical_heat_operator=False))
    return rows


def original_geometry_budget_checks():
    rows = []
    s = .03
    for length, depth in [(3, 4), (5, 4), (3, 8), (7, 16)]:
        radius = (depth+3)*length
        factor_support = 4*(2*radius+2*length+3)**4+3
        factors_per_coordinate = 4*(2*depth+15)**4
        r = depth+5
        # Count containing declared noise cubes in each fine residue class.
        envelope = radius+length+1
        one_dim_counts = []
        for residue in range(length):
            positions = range(-(depth+8), depth+9)
            one_dim_counts.append(sum(abs(length*x-residue) <= envelope for x in positions))
        declared_incidence = 4*max(one_dim_counts)**4
        assert declared_incidence <= factors_per_coordinate
        assert (radius+length+1)/length <= r
        for kappa in [.01, 1.]:
            A_s = (18*math.exp(s/length)
                   +kappa*factors_per_coordinate*(factor_support-1)*math.exp(2*s*r))
            beta_star = min(1/(2*A_s), 1/(2*math.pi*kappa*math.exp(s*r)
                                            *math.sqrt(factor_support*factors_per_coordinate)))
            alpha = kappa*beta_star
            q_s = beta_star*A_s
            output_row = (math.pi**2/4*alpha**2*math.exp(2*s*r)
                          *factor_support*factors_per_coordinate/(1-q_s))
            q_zero = 18*beta_star+alpha*factors_per_coordinate*(factor_support-1)
            poincare = math.exp(12*beta_star+2*alpha*factors_per_coordinate)/(3*(1-q_zero))
            assert 0 < beta_star < 1/18 and q_s <= .5+1e-16
            assert output_row <= .125+1e-16
            rows.append(dict(length=length, depth=depth, kappa=kappa, spatial_weight=s,
                             fine_support_radius=envelope, declared_factor_support_bound=factor_support,
                             actual_declared_cube_incidence=declared_incidence,
                             noise_factor_incidence_bound=factors_per_coordinate,
                             sufficient_beta_upper=beta_star, joint_weighted_influence_upper=q_s,
                             output_weighted_influence_upper=output_row,
                             posterior_poincare_upper=poincare,
                             reference_coupling_greater_than_one_covered=False,
                             actual_continuous_posterior_sampled=False))
    return rows


def main():
    models = seed_model_checks()
    geometry = original_geometry_budget_checks()
    local = ['scripts/probe_yang_mills_seed_posterior.py',
             'scripts/probe_yang_mills_linearized_blocking.py',
             'UnifiedTheory/Clay/YangMills/FiniteFactorInfluence.lean',
             'UnifiedTheory/Clay/YangMills/ContinuousUpdateGap.lean']
    upstream = ['YM/RG/Block.lean', 'YM/RG/Patch.lean', 'YM/RG/Measurable.lean',
                'YM/Gauge/MatrixGroup.lean']
    sha = lambda p: hashlib.sha256(p.read_bytes()).hexdigest()
    record = dict(status='uniform_seed_posterior_comparison_checks_passed',
                  seed_model_checks=models, original_geometry_budget_checks=geometry,
                  source_sha256={p:sha(ROOT/p) for p in local},
                  upstream_source_sha256={p:sha(PIN/p) for p in upstream},
                  exact_original_uniform_seed_representation_analytic=True,
                  bare_posterior_tensorization_under_q0_less_than_one_analytic=True,
                  bare_posterior_full_poincare_under_q0_less_than_one_analytic=True,
                  full_score_covariance_bound_under_qs_less_than_one_analytic=True,
                  actual_output_clustering_under_qs_and_lambda_conditions_analytic=True,
                  explicit_small_beta_interval_nonempty=True,
                  reference_coupling_regime_certified=False,
                  selected_rg_intermediate_band_crossed=False,
                  retained_input_small_norm_established=False,
                  continuum_physical_heat_bound_proved=False,
                  new_statements_lean_verified=False, mass_gap_proved=False)
    (ROOT/'data/yang_mills_seed_posterior_diagnostic.json').write_text(json.dumps(record,indent=2)+'\n')
    print(json.dumps(dict(status=record['status'], seed_model_cases=len(models),
                          original_geometry_cases=len(geometry),
                          maximum_pushforward_probability_error=max(
                              r['pushforward_probability_error'] for r in models),
                          maximum_score_covariance_error=max(r['full_score_covariance_error'] for r in models),
                          mass_gap_proved=False)))


if __name__ == '__main__':
    main()
