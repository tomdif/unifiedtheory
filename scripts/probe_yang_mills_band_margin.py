#!/usr/bin/env python3
"""Independent finite checks for the band-margin reductions in the README.

All inputs in this diagnostic are comparison measures. None is claimed to be
the actual Selected RG law. The uniform residual bound and physical gap are
not proved by these checks. Cubature is used only for polynomial loop moments
for which its one-link moments are exact, never for the full output density.
"""
import hashlib
import itertools
import json
import math
from pathlib import Path

import mpmath as mp
import numpy as np
from numpy.polynomial.legendre import leggauss
from scipy.special import ive, logsumexp

from probe_yang_mills_covariant_noise import face_value, second_moment_cubature
from probe_yang_mills_linearized_blocking import qexp, qinv, qmul

ROOT = Path(__file__).resolve().parents[1]
PIN = ROOT/'tmp/ym-20261028-upstream/submissions/openai-20261028/submission'


def total_variation_checks():
    rng = np.random.default_rng(2026111471)
    sharp, general = [], []
    for width in [.01, .1, 1., 4., 16.]:
        root = math.exp(width/2)
        base = np.array([root, 1.])/(root+1)
        log_mass = np.log(base)+np.array([0., width])
        tilted = np.exp(log_mass-logsumexp(log_mass))
        tv = float(np.abs(tilted-base).sum()/2)
        bound = math.tanh(width/4)
        assert abs(tv-bound) < 5e-16
        sharp.append(dict(log_likelihood_oscillation=width, total_variation=tv,
                          sharp_bound=bound, actual_selected_input=False))
        for trial in range(4):
            base = rng.dirichlet(np.ones(19))
            h = width*rng.random(19)
            h[0], h[1] = 0., width
            log_mass = np.log(base)+h
            tilted = np.exp(log_mass-logsumexp(log_mass))
            tv = float(np.abs(tilted-base).sum()/2)
            assert tv <= bound+3e-16
            general.append(dict(log_likelihood_oscillation=width, trial=trial,
                                total_variation=tv, upper_bound=bound,
                                actual_selected_input=False))
    return sharp, general


def cross_score_checks():
    """Differentiate the log of an actual finite noise mixture at 60 digits.

The independent derivative uses the exact trigonometric left-rotation
likelihood. It does not insert a covariance formula into the differentiation.
"""
    rng = np.random.default_rng(2026111472)
    rows = []
    with mp.workdps(60):
        for alpha, trial in itertools.product([.1, 1., 8.], range(3)):
            prediction = qexp(rng.normal(size=(7, 3, 3)))
            observed = qexp(rng.normal(size=(3, 3)))
            relative = qmul(observed[None, :, :], qinv(prediction))
            prior = rng.dirichlet(np.ones(7))
            log_mass = np.log(prior)+alpha*relative[..., 0].sum(axis=1)
            posterior = np.exp(log_mass-logsumexp(log_mass))
            for i, j in [(0, 1), (0, 2), (1, 2)]:
                h, k = rng.normal(size=(2, 3))
                h, k = h/np.linalg.norm(h), k/np.linalg.norm(k)
                ri, rj = relative[:, i, 0], relative[:, j, 0]
                hi = relative[:, i, 1:]@h
                kj = relative[:, j, 1:]@k
                fixed = relative[..., 0].sum(axis=1)-ri-rj
                a_mp = mp.mpf(float(alpha))
                terms = [tuple(mp.mpf(float(x)) for x in values)
                         for values in zip(prior, ri, rj, hi, kj, fixed)]

                def log_density(t, u):
                    return mp.log(mp.fsum(
                        weight*mp.exp(a_mp*(rest+re_i*mp.cos(t)-im_i*mp.sin(t)
                                           +re_j*mp.cos(u)-im_j*mp.sin(u)))
                        for weight, re_i, re_j, im_i, im_j, rest in terms))

                derivative = float(mp.diff(log_density, (0, 0), (1, 1)))
                score_i, score_j = -alpha*hi, -alpha*kj
                covariance = float(posterior@(score_i*score_j)
                                   -(posterior@score_i)*(posterior@score_j))
                error = abs(derivative-covariance)
                assert error < 3e-13
                rows.append(dict(alpha=alpha, trial=trial, distinct_links=[i, j],
                                 log_density_cross_derivative=derivative,
                                 posterior_score_covariance=covariance,
                                 absolute_error=error, derivative_decimal_precision=60,
                                 latent_predictions=7, actual_selected_input=False))
    return rows


def flat_prediction(g):
    # Vertices: origin, +x, +x+y, +y. All links use positive orientation.
    return qmul(g[[0, 1, 3, 0]], qinv(g[[1, 2, 2, 3]]))


def plaquette_mixture_checks():
    rng = np.random.default_rng(2026111473)
    rows = []
    noise_indices = np.array(list(itertools.product(range(12), repeat=4)))
    haar_nodes = np.concatenate([np.eye(4), -np.eye(4)])
    haar_indices = np.array(list(itertools.product(range(8), repeat=4)))
    # These Haar nodes match first moments, sufficient for a simple loop
    # and a product of edge-disjoint simple loops. They are not a density rule.
    haar_loop_mean = float(face_value(haar_nodes[haar_indices])[:, 0].mean())
    assert haar_loop_mean == 0.
    x, w = leggauss(128)
    theta = (x+1)*math.pi/2
    for alpha in [.1, .5, 2., 16.]:
        a = float(ive(2, alpha)/ive(1, alpha))
        radial_weight = w*np.sin(theta)**2*np.exp(alpha*(np.cos(theta)-1))
        quadrature_a = float(radial_weight@np.cos(theta)/radial_weight.sum())
        assert abs(a-quadrature_a) < 1e-14
        points, weights = second_moment_cubature(alpha)
        noises = points[noise_indices]
        joint_weight = weights[noise_indices].prod(axis=1)
        for trial in range(3):
            predictions = [flat_prediction(qexp(rng.normal(size=(4, 3)))) for _ in range(2)]
            means = []
            for prediction in predictions:
                assert np.max(np.abs(face_value(prediction)-np.eye(4)[0])) < 1e-14
                values = face_value(qmul(noises, prediction[None, :, :]))[:, 0]
                means.append(float(joint_weight@values))
            assert max(abs(value-a**4) for value in means) < 1e-14
            # Disjoint link noises factor exactly within each component.
            mixed_mean_p = (haar_loop_mean+means[0])/2
            mixed_mean_q = (haar_loop_mean+means[1])/2
            mixed_product = (haar_loop_mean**2+means[0]*means[1])/2
            covariance = mixed_product-mixed_mean_p*mixed_mean_q
            exact = a**8/4
            assert exact > 0. and abs(covariance-exact) < 2e-15
            rows.append(dict(alpha=alpha, trial=trial, noise_mean_real=a,
                             radial_quadrature_mean=quadrature_a,
                             pure_gauge_loop_means=means, exact_pure_gauge_mean=a**4,
                             mixture_covariance=covariance, exact_covariance=exact,
                             disjoint_plaquette_noise_independence_used=True,
                             independent_mixture_components_assumed=False,
                             arbitrary_separation=True, gauge_invariant_comparison=True,
                             actual_selected_input=False))
    return rows


def main():
    sharp, general = total_variation_checks()
    scores, mixtures = cross_score_checks(), plaquette_mixture_checks()
    local = ['scripts/probe_yang_mills_band_margin.py',
             'scripts/probe_yang_mills_covariant_noise.py',
             'scripts/probe_yang_mills_linearized_blocking.py',
             'UnifiedTheory/Clay/YangMills/FiniteFactorInfluence.lean',
             'UnifiedTheory/Clay/YangMills/FiniteFactorContraction.lean']
    upstream = ['YM/RG/History.lean', 'YM/RG/Block.lean']
    sha = lambda p: hashlib.sha256(p.read_bytes()).hexdigest()
    record = dict(status='band_margin_reduction_comparison_checks_passed',
                  sharp_tilt_checks=sharp, general_tilt_checks=general,
                  cross_score_checks=scores, plaquette_mixture_checks=mixtures,
                  source_sha256={p:sha(ROOT/p) for p in local},
                  upstream_source_sha256={p:sha(PIN/p) for p in upstream},
                  written_all_boundary_mixed_oscillation_sufficient_criterion=True,
                  original_all_tag_output_cross_score_identity_analytic=True,
                  smooth_residual_geodesic_rectangle_bound_analytic=True,
                  noise_only_gauge_invariant_nonclustering_comparison_analytic=True,
                  selected_law_has_comparison_mixture=False,
                  selected_residual_weighted_norm_bound_proved=False,
                  intermediate_coupling_rg_bridge_proved=False,
                  user_product_margin_operator_comparison_proved=False,
                  uniform_physical_heat_gap_proved=False,
                  new_statements_lean_verified=False, mass_gap_proved=False)
    (ROOT/'data/yang_mills_band_margin_diagnostic.json').write_text(json.dumps(record,indent=2)+'\n')
    print(json.dumps(dict(status=record['status'], sharp_cases=len(sharp),
                          general_cases=len(general), cross_score_cases=len(scores),
                          gauge_invariant_mixture_cases=len(mixtures),
                          maximum_cross_derivative_error=max(r['absolute_error'] for r in scores),
                          mass_gap_proved=False)))


if __name__ == '__main__':
    main()
