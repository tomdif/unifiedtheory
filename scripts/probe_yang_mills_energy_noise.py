#!/usr/bin/env python3
"""Exact compact-noise energy covariance and variance-loss diagnostics.

Cubature matches first and second quaternion moments, hence these multiaffine
loop means and covariances. No actual Selected input density is sampled and
no full-law covariance ceiling, iteration closure, or mass gap is claimed.
"""
import hashlib
import itertools
import json
import math
from fractions import Fraction
from pathlib import Path

import mpmath as mp
import numpy as np

from probe_yang_mills_covariant_noise import (
    differential, face_value, geometry, parameters, second_moment_cubature,
)
from probe_yang_mills_linearized_blocking import qexp, qmul

ROOT = Path(__file__).resolve().parents[1]
PIN = ROOT/'tmp/ym-20261028-upstream/submissions/openai-20261028/submission'
ONE = np.array([1., 0., 0., 0.])


def coefficients(alpha):
    a, b, _, old_r = parameters(alpha)
    radial = 1-3*b-a*a
    z, w = 1-a*a, radial-b
    d = (1-4*b)**4
    t, s = (1-d)/4, (1+3*d)/4
    r = t-4*a**6*b
    c = w*w*(6*a**4+4*a*a*w+w*w)
    floor = 12*a**4*b*b+28*a*a*b**3+20*b**4
    assert radial > 0 and -b <= w <= 1e-15 and abs(old_r-r) < 1e-14
    assert r >= floor-1e-14 and c >= 0
    return dict(a=a, b=b, radial=radial, z=z, w=w, d=d, t=t, s=s,
                r=r, c=c, positive_floor=floor, single_face_ratio=a**8/s)


def four_noise(alpha):
    points, weights = second_moment_cubature(alpha)
    index = np.array(list(itertools.product(range(len(points)), repeat=4)))
    return points[index], np.prod(weights[index], axis=1)


def local_checks():
    rng = np.random.default_rng(2026111417)
    results = []
    for alpha, scale in itertools.product([.1, 1., 16., 128.], [0., .5, 2.]):
        c = coefficients(alpha)
        a, b = c['a'], c['b']
        prediction = qexp(scale*rng.normal(size=(4, 3)))
        h = face_value(prediction); x = float(h[0])
        derivative = -np.einsum('i,eij->ej', h[1:], differential(prediction))
        noise, weights = four_noise(alpha)
        value = face_value(qmul(noise, prediction))[..., 0]
        centered = value-a**4*x
        first = a**3*(x*np.sum(noise[..., 0]-a, axis=1)
                      +np.einsum('ej,nej->n', derivative, noise[..., 1:]))
        residual = centered-first
        variance = float(weights@(centered**2))
        expected = c['t']+(c['d']-a**8)*x*x
        residual_variance = float(weights@(residual**2))
        expected_residual = c['r']+c['c']*x*x
        orthogonality = float(abs(weights@(residual*first)))
        mean_error = float(abs(weights@value-a**4*x))
        pair_norm_errors = []
        for i, j in itertools.combinations(range(4), 2):
            matrix = np.zeros((3, 3))
            for u, v in itertools.product(range(3), repeat=2):
                values = np.tile(a*ONE, (4, 1))
                values[i] = np.eye(4)[u+1]
                values[j] = np.eye(4)[v+1]
                matrix[u, v] = face_value(qmul(values, prediction))[0]
            pair_norm_errors.append(abs(float(np.sum(matrix**2))-a**4*(2+x*x)))
        assert max(mean_error, abs(variance-expected), abs(residual_variance-expected_residual),
                   orthogonality, max(pair_norm_errors)) < 3e-13
        results.append(dict(alpha=alpha, prediction_scale=scale, predicted_real_holonomy=x,
                            mean_error=mean_error, variance_identity_error=abs(variance-expected),
                            residual_variance_identity_error=abs(residual_variance-expected_residual),
                            first_residual_orthogonality_error=orthogonality,
                            pair_tensor_squared_norm_error=max(pair_norm_errors),
                            exact_residual_variance=expected_residual,
                            prediction_uniform_noise_floor=c['r'],
                            cubature_exact_through_two_powers_per_link=True))
    return results


def joint_checks():
    rng = np.random.default_rng(2026111418)
    _, edge_index, faces, _ = geometry(3)
    incidence = np.zeros((len(faces), len(edge_index)))
    incidence[np.arange(len(faces))[:, None], faces] = 1
    overlap = incidence@incidence.T
    np.fill_diagonal(overlap, 0)
    assert overlap.max() == 1
    pair_counts = {}
    for face in faces:
        for pair in itertools.combinations(sorted(face), 2):
            pair_counts[pair] = pair_counts.get(pair, 0)+1
    assert max(pair_counts.values()) == 1
    results = []
    for alpha, scale in itertools.product([1., 16., 128.], [0., 1.]):
        c = coefficients(alpha)
        a, b = c['a'], c['b']
        prediction = qexp(scale*rng.normal(size=(len(edge_index), 3)))
        h = face_value(prediction[faces]); x = h[:, 0]
        derivatives = np.stack([differential(prediction[face]) for face in faces])
        j_local = -np.einsum('fi,feij->fej', h[:, 1:], derivatives)
        j = np.zeros((len(faces), len(edge_index), 3))
        j[np.arange(len(faces))[:, None], faces] = j_local
        j = j.reshape(len(faces), -1)
        radial_matrix = x[:, None]*incidence
        covariance = a**6*(c['radial']*(radial_matrix@radial_matrix.T)+b*(j@j.T))
        covariance += np.diag(c['r']+c['c']*x*x)
        minimum = float(np.linalg.eigvalsh(covariance)[0])
        assert minimum >= c['r']-1e-12
        points, weights = second_moment_cubature(alpha)
        pairs = np.argwhere(np.triu(overlap) == 1)
        worst = 0.
        for p, q in pairs[rng.choice(len(pairs), 40, replace=False)]:
            edge = next(iter(set(faces[p]) & set(faces[q])))
            conditionals = []
            for face in [p, q]:
                local_edge = int(np.flatnonzero(faces[face] == edge)[0])
                noises = np.tile(a*ONE, (len(points), 4, 1))
                noises[:, local_edge] = points
                value = face_value(qmul(noises, prediction[faces[face]]))[..., 0]
                conditionals.append(value-a**4*x[face])
            actual = float(weights@(conditionals[0]*conditionals[1]))
            worst = max(worst, abs(actual-covariance[p, q]))
        assert worst < 3e-14
        results.append(dict(alpha=alpha, prediction_scale=scale, period=3,
                            faces=len(faces), distinct_edge_pairs=len(pair_counts),
                            maximum_edge_pair_multiplicity=max(pair_counts.values()),
                            minimum_covariance_eigenvalue=minimum, universal_floor=c['r'],
                            shared_edge_covariance_error=worst, shared_edge_pairs_checked=40,
                            actual_nonlinear_noise_about_fixed_prediction=True,
                            selected_input_not_sampled=True))
    return results


def mixture_checks():
    rng = np.random.default_rng(2026111419)
    results = []
    for alpha in [.1, 1., 4., 16., 64., 256.]:
        c = coefficients(alpha)
        noise, weights = four_noise(alpha)
        product = face_value(noise)  # Inverses leave the independent central laws unchanged.
        cases = [np.array([ONE, -ONE]), qexp(rng.normal(size=(8, 3))),
                 qexp(rng.normal(size=(8, 3))/math.sqrt(alpha))]
        for name, centers in zip(['opposite_centers', 'spread_centers', 'fluctuation_scale_centers'], cases):
            means, seconds = [], []
            for center in centers:
                value = qmul(product, center)[..., 0]
                means.append(float(weights@value)); seconds.append(float(weights@(value*value)))
            means, seconds = np.array(means), np.array(seconds)
            between = float(np.var(means))
            output = float(np.mean(seconds)-np.mean(means)**2)
            ratio = between/output
            assert ratio <= c['single_face_ratio']+3e-12
            x = centers[:, 0]
            exact = c['t']+c['d']*np.mean(x*x)-c['a']**8*np.mean(x)**2
            assert abs(output-exact) < 3e-13
            if name == 'opposite_centers':
                assert abs(ratio-c['single_face_ratio']) < 3e-12
            results.append(dict(alpha=alpha, mixture=name, centers=len(centers),
                                between_center_variance=between, actual_output_variance=output,
                                measured_ratio=ratio, universal_single_face_ratio=c['single_face_ratio'],
                                moment_identity_error=abs(output-exact),
                                sharp_over_arbitrary_prediction_mixtures=name == 'opposite_centers',
                                original_predictor_realization_of_centers_not_claimed=True))
    return results


def high_precision_checks():
    results = []
    with mp.workdps(90):
        for alpha in [16, 64, 256, 1024, 10000, 1000000]:
            a = mp.besseli(2, alpha)/mp.besseli(1, alpha)
            b = a/alpha; radial = 1-3*b-a*a; w = radial-b
            d = (1-4*b)**4; t = (1-d)/4; s = (1+3*d)/4
            r = t-4*a**6*b
            c = w*w*(6*a**4+4*a*a*w+w*w)
            scalar_variance = s-a**8
            loss = scalar_variance/s
            assert r >= 12*a**4*b*b+28*a*a*b**3+20*b**4
            assert r*alpha**2 >= 6 and 9 <= loss*alpha**2 <= 232
            assert abs(scalar_variance-(4*a**6*radial+r+c)) < mp.mpf('1e-80')
            results.append(dict(alpha=alpha, precision=90, scaled_joint_floor=float(r*alpha**2),
                                scaled_single_face_loss=float(loss*alpha**2),
                                asymptotic_targets_joint_and_single=[12, 24],
                                prediction_uniform_bound_not_a_full_mass_gap=True))
    assert 12*Fraction(29, 32)**6 > 6 and 18*Fraction(29, 32)**6 > 9
    return results


def product_check():
    records = []
    total = 0.
    for n in range(1, 2049):
        ratio = coefficients(32+n)['single_face_ratio']
        total += math.log(ratio)
        if n in [32, 128, 512, 2048]:
            records.append(dict(steps=n, product=math.exp(total)))
    lower = math.exp(-464/32)
    assert records[-1]['product'] >= lower
    return [dict(linear_noise_sequence='alpha_n=32+n', truncations=records,
                 analytic_infinite_product_lower_bound=lower,
                 illustrative_sequence_not_constructed_selected_history=True,
                 lower_bound_on_upper_bound_coefficient_not_on_correlations=True)]


def gaussian_benchmark():
    sites, edges, faces, _ = geometry(3)
    index = {x: i for i, x in enumerate(sites)}
    laplacian = 8*np.eye(len(sites))
    for i, x in enumerate(sites):
        for axis, sign in itertools.product(range(4), [-1, 1]):
            y = list(x); y[axis] = (y[axis]+sign) % 3
            laplacian[i, index[tuple(y)]] -= 1
    values, vectors = np.linalg.eigh(laplacian)
    nonzero = values > 1e-10
    green = (vectors[:, nonzero]/values[nonzero])@vectors[:, nonzero].T
    curl = np.zeros((len(faces), len(edges)))
    curl[np.arange(len(faces))[:, None], faces] = [1, 1, -1, -1]
    projection = curl@np.kron(green, np.eye(4))@curl.T
    projector_error = float(abs(projection@projection-projection).max())
    energy_covariance = 1.5*projection**2
    largest = float(np.linalg.eigvalsh(energy_covariance)[-1])
    assert projector_error < 1e-12 and largest <= 1.5+1e-12
    return [dict(period=3, faces=len(faces), curvature_projector_error=projector_error,
                 beta_squared_energy_covariance_operator_norm=largest,
                 uniform_gaussian_upper_bound=1.5,
                 massless_comparison_with_zero_modes_removed=True,
                 actual_yang_mills_law_not_identified_with_comparison=True)]


def main():
    groups = dict(local_scalar_decomposition=local_checks(), joint_scalar_covariance=joint_checks(),
                  actual_noise_mixtures=mixture_checks(), high_precision_coefficients=high_precision_checks(),
                  summable_loss_example=product_check(), massless_gaussian_benchmark=gaussian_benchmark())
    local = ['scripts/probe_yang_mills_energy_noise.py', 'scripts/probe_yang_mills_covariant_noise.py',
             'scripts/probe_yang_mills_linearized_blocking.py', 'external/yang_mills/KernelVarianceContraction.lean',
             'external/yang_mills/KernelConditionalSeparation.lean', 'external/yang_mills/LocalCovarianceIteration.lean']
    upstream = ['YM/RG/Block.lean', 'YM/RG/History.lean']
    sha = lambda p: hashlib.sha256(p.read_bytes()).hexdigest()
    record = dict(status='energy_noise_diagnostics_passed', **groups,
                  source_sha256={p: sha(ROOT/p) for p in local},
                  upstream_source_sha256={p: sha(PIN/p) for p in upstream},
                  actual_original_noise_and_tag_weights_retained=True,
                  uniform_joint_energy_noise_floor_analytic=True,
                  polynomial_single_plaquette_contraction_analytic=True,
                  conditional_full_law_covariance_ceiling_route_analytic=True,
                  summable_noise_only_loss_obstruction_analytic=True,
                  actual_full_law_energy_covariance_ceiling_proved=False,
                  observable_class_closed_under_transfer=False,
                  original_selected_history_constructed=False,
                  new_statements_lean_verified=False, mass_gap_proved=False)
    (ROOT/'data/yang_mills_energy_noise_diagnostic.json').write_text(json.dumps(record, indent=2)+'\n')
    print(json.dumps(dict(status=record['status'], cases={k: len(v) for k, v in groups.items()}, mass_gap_proved=False)))


if __name__ == '__main__':
    main()
