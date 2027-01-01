#!/usr/bin/env python3
"""Check the two-sided classical escape under the original product SU2 noise.

The all-volume subgaussian and Wilson probability bounds are written proofs
in the integration README. Exact second moments below use multiaffine loop
tensors; no Wilson configurations or selected histories are sampled.
"""
from __future__ import annotations

import hashlib
import itertools
import json
import math
from pathlib import Path

import numpy as np
from scipy.special import logsumexp

from probe_yang_mills_covariant_noise import face_value, parameters, second_moment_cubature
from probe_yang_mills_flux_instability import action, background, move, wide_direction
from probe_yang_mills_linearized_blocking import qexp, qmul

ROOT = Path(__file__).resolve().parents[1]
PIN = ROOT/'tmp/ym-20261028-upstream/submissions/openai-20261028/submission'
ONE = np.array([1., 0., 0., 0.])
BASIS_INDICES = np.array(list(itertools.product(range(4), repeat=4)))
BASIS_NOISES = np.eye(4)[BASIS_INDICES]


def gain(links, positive, negative):
    base = face_value(links)[..., 0]
    plus = face_value(qmul(positive, links))[..., 0]
    minus = face_value(qmul(negative, links))[..., 0]
    return .5*((plus-base)+(minus-base))


def coefficient_tensor(prediction, positive, negative):
    # Each individual stored noise enters the real loop polynomial linearly.
    links = qmul(BASIS_NOISES, prediction[..., None, :, :])
    values = gain(links, positive[..., None, :, :], negative[..., None, :, :])
    return values.reshape(prediction.shape[:-2]+(4,)*4)


def shift(field, axis, direction=-1):
    # Background and escape are constant in the two spectator directions.
    return np.roll(field, direction, axis=axis) if axis < 2 else field


def face_links(field, i, j):
    return np.stack([field[..., i, :], shift(field[..., j, :], i),
                     shift(field[..., i, :], j), field[..., j, :]], axis=-2)


def field_tensors(n):
    u2, _ = background(n)
    charged = wide_direction(n)
    tangent = np.stack([charged.real, charged.imag, np.zeros_like(charged.real)], axis=-1)
    u = np.broadcast_to(ONE, (n, n, 4, 4)).copy()
    u[..., :2, :] = u2
    positive, negative = np.ones_like(u)*ONE, np.ones_like(u)*ONE
    positive[..., :2, :] = qexp(tangent/(4*n))
    negative[..., :2, :] = qexp(-tangent/(4*n))
    tensors = {}
    for i, j in itertools.combinations(range(4), 2):
        tensors[i, j] = coefficient_tensor(face_links(u, i, j), face_links(positive, i, j),
                                           face_links(negative, i, j))
    reference = action(u2)-.5*(action(move(u2, charged, 1/(4*n)))
                              +action(move(u2, charged, -1/(4*n))))
    from_tensor = n*n*sum(float(t[..., 0, 0, 0, 0].sum()) for t in tensors.values())
    assert abs(reference-from_tensor) < 3e-7
    assert reference >= 11/96
    return tensors, reference, abs(reference-from_tensor)


def exact_global_moments(n, alpha, tensors):
    a, b, _, _ = parameters(alpha)
    raw_second = np.array([1-3*b, b, b, b])
    centered_second = raw_second.copy()
    centered_second[0] -= a*a
    mean, residual_sum = 0., 0.
    summed_single_edge = np.zeros((n, n, 4, 4))
    minimum_local_residual = 0.
    for (i, j), tensor in tensors.items():
        local_mean = a**4*tensor[..., 0, 0, 0, 0]
        second = np.einsum('xyabcd,a,b,c,d,xyabcd->xy', tensor, raw_second,
                           raw_second, raw_second, raw_second, tensor, optimize=True)
        first = []
        for edge in range(4):
            index = (slice(None), slice(None))+tuple(slice(None) if k == edge else 0 for k in range(4))
            first.append(a**3*tensor[index])
        local_first_variance = sum(np.sum(c*c*centered_second, axis=-1) for c in first)
        residual = second-local_mean**2-local_first_variance
        minimum_local_residual = min(minimum_local_residual, float(residual.min()))
        assert residual.min() > -1e-22
        mean += float(local_mean.sum())
        residual_sum += float(residual.sum())
        summed_single_edge[..., i, :] += first[0]+shift(first[2], j, 1)
        summed_single_edge[..., j, :] += shift(first[1], i, 1)+first[3]
    # Two distinct elementary plaquettes share at most one edge for n>=3.
    # All cross-face covariances are therefore precisely the shared first
    # projections. Higher-order residuals from different faces are orthogonal.
    first_variance = float(np.sum(summed_single_edge**2*centered_second))
    variance = n*n*(residual_sum+first_variance)
    proxy = 36*a/alpha
    assert 0 <= variance <= proxy+1e-12
    return dict(mean=n*n*mean, variance=variance, subgaussian_variance_proxy=proxy,
                single_edge_projection_variance=n*n*first_variance,
                higher_order_residual_variance=n*n*residual_sum,
                minimum_local_residual=minimum_local_residual)


def local_cubature_checks():
    rng = np.random.default_rng(2026111391)
    indices = np.array(list(itertools.product(range(12), repeat=4)))
    rows = []
    for alpha in [1., 8., 64.]:
        points, weights = second_moment_cubature(alpha)
        noises = points[indices]
        mass = np.prod(weights[indices], axis=1)
        a, b, _, _ = parameters(alpha)
        second = np.array([1-3*b, b, b, b])
        for t in [1/32, .2]:
            prediction = qexp(rng.normal(size=(4, 3)))
            direction = rng.normal(size=(4, 3))
            direction /= np.maximum(1., np.linalg.norm(direction, axis=-1, keepdims=True))
            positive, negative = qexp(t*direction), qexp(-t*direction)
            tensor = coefficient_tensor(prediction, positive, negative)
            direct = gain(qmul(noises, prediction), positive, negative)
            tensor_values = np.einsum('abcd,na,nb,nc,nd->n', tensor, noises[:, 0], noises[:, 1],
                                      noises[:, 2], noises[:, 3], optimize=True)
            polynomial_error = float(np.max(abs(direct-tensor_values)))
            mean_error = abs(float(mass@direct)-a**4*tensor[0, 0, 0, 0])
            exact_second = float(np.einsum('abcd,a,b,c,d,abcd', tensor, second, second,
                                          second, second, tensor, optimize=True))
            second_error = abs(float(mass@(direct*direct))-exact_second)
            assert polynomial_error < 3e-15 and mean_error < 3e-15 and second_error < 3e-15
            rows.append(dict(alpha=alpha, escape_time=t, cubature_points=len(mass),
                             polynomial_error=polynomial_error, mean_error=mean_error,
                             second_moment_error=second_error,
                             exponential_integrals_claimed_exact=False))
    return rows


def coefficient_checks():
    rng = np.random.default_rng(2026111392)
    rows = []
    for n in [8, 16, 32, 128]:
        t = 1/(4*n)
        for edge in range(4):
            for scale in [1., .6]:
                prediction = qexp(rng.normal(size=(4, 3)))
                directions = rng.normal(size=(4, 3))
                directions /= np.maximum(1., np.linalg.norm(directions, axis=-1, keepdims=True))
                positive, negative = qexp(t*directions), qexp(-t*directions)
                noise = scale*qexp(rng.normal(size=(4, 3)))
                variations = np.broadcast_to(noise, (4, 4, 4)).copy()
                variations[:, edge, :] = np.eye(4)
                coefficient = gain(qmul(variations, prediction), positive, negative)
                norm = float(np.linalg.norm(coefficient))
                bound = 8*t*t*scale**3
                assert norm <= bound+3e-15
                rows.append(dict(period=n, selected_edge=edge, remaining_noise_norm=scale,
                                 coefficient_norm=norm, analytic_bound=bound))
    assert 4*48**2/4**4 == 36
    return rows


def posterior_curvature_checks():
    rng = np.random.default_rng(2026111393)
    rows = []
    for alpha in [1., 4., 16., 64.]:
        for edges in [2, 4]:
            centers = qexp(rng.normal(size=(3, edges, 3)))
            value = qexp(rng.normal(size=(edges, 3)))
            direction = rng.normal(size=(edges, 3))
            direction /= np.maximum(1., np.linalg.norm(direction, axis=-1, keepdims=True))
            generator = np.c_[np.zeros(edges), direction]
            norms = np.sum(direction*direction, axis=-1)
            weights = np.array([.2, .3, .5])

            def log_density(time):
                moved = qmul(qexp(time*direction), value)
                return float(logsumexp(np.log(weights)+alpha*np.einsum('ei,kei->k', moved, centers)))

            log_posterior = np.log(weights)+alpha*np.einsum('ei,kei->k', value, centers)
            posterior = np.exp(log_posterior-logsumexp(log_posterior))
            first = alpha*np.einsum('ei,kei->k', qmul(generator, value), centers)
            second = -alpha*np.einsum('e,ei,kei->k', norms, value, centers)
            radial = float(posterior@second)
            score_variance = float(posterior@(first*first)-(posterior@first)**2)
            exact = radial+score_variance
            # The sharpest mixture needs this step to resolve its posterior
            # crossover; 3e-4 leaves a visible fourth-order truncation error.
            h = 1e-4
            finite_difference = (-log_density(2*h)+16*log_density(h)-30*log_density(0)
                                 +16*log_density(-h)-log_density(-2*h))/(12*h*h)
            error = abs(finite_difference-exact)
            assert score_variance > -1e-11 and error < 8e-6
            rows.append(dict(alpha=alpha, edges=edges, negative_radial_term=radial,
                             posterior_score_variance=score_variance, exact_second_derivative=exact,
                             finite_difference_step=h, finite_difference=finite_difference,
                             finite_difference_error=error,
                             actual_selected_prediction_mixture=False))
    return rows


def main():
    rows = []
    for n in [8, 16, 32, 64]:
        tensors, classical, tensor_error = field_tensors(n)
        for alpha in [1., 4., 16., 64.]:
            a, _, _, _ = parameters(alpha)
            moments = exact_global_moments(n, alpha, tensors)
            mean_error = abs(moments['mean']-a**4*classical)
            assert mean_error < 3e-7
            rows.append(dict(period=n, alpha=alpha, classical_symmetric_action_gain=classical,
                             classical_tensor_error=tensor_error, mean_identity_error=mean_error, **moments))
    budgets = []
    for alpha in [4., 16., 128., 1e6]:
        a, _, _, _ = parameters(alpha)
        gamma = 11*a**4/192
        for beta in [16., 128., 1e6]:
            log_failure = -alpha*gamma*gamma/(72*a)
            log_wilson_probability = -beta*gamma
            budgets.append(dict(alpha=alpha, beta=beta, gain_threshold=gamma,
                                log_conditional_noise_failure_bound=log_failure,
                                log_bare_wilson_event_probability_bound=log_wilson_probability,
                                total_variation_lower_bound=max(0., 1-math.exp(log_failure)
                                                                 -math.exp(log_wilson_probability))))
    record = dict(status='symmetric_escape_noise_checks_passed', exact_global_moments=rows,
                  local_cubature=local_cubature_checks(), martingale_coefficients=coefficient_checks(),
                  posterior_log_curvature=posterior_curvature_checks(),
                  scalar_budgets=budgets,
                  symmetric_escape_noise_mgf_analytic='E exp(lambda*(G-EG)) <= exp(18*A(alpha)*lambda^2/alpha)',
                  original_noise_expected_gain_analytic='E_noise G(V)=A(alpha)^4*G(P)',
                  bare_wilson_probability_analytic='Pr(G>=gamma)<=exp(-beta*gamma)',
                  predictor_instability_preimage_reduction_analytic=True,
                  original_mixture_posterior_log_curvature_identity_analytic=True,
                  bound_uniform_in_volume_analytic=True,
                  original_input_and_tag_weights_retained=True,
                  fixed_frame_fluctuation_event_only=True,
                  full_local_gauge_orbit_union_controlled=False,
                  evolved_symmetric_residual_cost_bounded=False,
                  selected_predictor_instability_probability_bounded=False,
                  new_statements_lean_verified=False,
                  full_wilson_measure_sampled=False, mass_gap_proved=False)
    local = ['scripts/probe_yang_mills_symmetric_escape.py', 'scripts/probe_yang_mills_covariant_noise.py',
             'scripts/probe_yang_mills_flux_instability.py', 'data/yang_mills_flux_instability_diagnostic.json',
             'scripts/probe_yang_mills_linearized_blocking.py', 'data/yang_mills_linearized_blocking_diagnostic.json']
    upstream = ['YM/RG/Block.lean', 'YM/RG/Patch.lean', 'YM/Wilson/Law.lean']
    sha = lambda p: hashlib.sha256(p.read_bytes()).hexdigest()
    record['source_sha256'] = {p: sha(ROOT/p) for p in local}
    record['upstream_source_sha256'] = {p: sha(PIN/p) for p in upstream}
    (ROOT/'data/yang_mills_symmetric_escape_diagnostic.json').write_text(json.dumps(record, indent=2)+'\n')
    print(json.dumps(dict(status=record['status'], exact_global_cases=len(rows),
                          cubature_cases=len(record['local_cubature']),
                          coefficient_cases=len(record['martingale_coefficients']), budget_cases=len(budgets),
                          posterior_curvature_cases=len(record['posterior_log_curvature']),
                          maximum_mean_error=max(r['mean_identity_error'] for r in rows),
                          mass_gap_proved=False)))


if __name__ == '__main__':
    main()
