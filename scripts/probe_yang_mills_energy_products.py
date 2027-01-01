#!/usr/bin/env python3
"""Actual compact-noise energy-product floors and a higher-moment control.

The floor applies to original input/tag laws on edge-disjoint faces. The
counterexample uses realizable arbitrary prediction mixtures, not a Selected
law or a demonstrated image of the original predictor. It retains the full
nonlinear group noise and gauge-invariant energy observables.
"""
import hashlib
import itertools
import json
from pathlib import Path

import numpy as np

from probe_yang_mills_covariant_noise import face_value, geometry
from probe_yang_mills_energy_noise import coefficients, four_noise
from probe_yang_mills_linearized_blocking import qexp, qinv, qmul

ROOT = Path(__file__).resolve().parents[1]
PIN = ROOT/'tmp/ym-20261028-upstream/submissions/openai-20261028/submission'


def energy_moments(alpha, real_holonomy):
    c = coefficients(alpha)
    x = np.asarray(real_holonomy)
    mean = 1-c['a']**4*x
    variance = c['t']+(c['d']-c['a']**8)*x*x
    assert np.all(variance >= c['r']-1e-14)
    return mean, variance


def scalar_cubature(mean, variance):
    # Two nodes in [0,2] reproduce exactly the first two energy moments.
    second = mean*mean+variance
    high = second/mean
    probability = mean*mean/second
    assert np.all(high <= 2+1e-12) and np.all(probability > 0) and np.all(probability < 1)
    return np.stack([np.zeros_like(high), high], axis=-1), np.stack([1-probability, probability], axis=-1)


def compression_checks():
    rows = []
    for alpha in [16., 64., 256.]:
        noise, weights = four_noise(alpha)
        product = face_value(noise)
        for x in [-.8, 0., .9, 1.]:
            center = np.array([x, np.sqrt(1-x*x), 0., 0.])
            energies = 1-qmul(product, center)[..., 0]
            m, v = energy_moments(alpha, x)
            nodes, probabilities = scalar_cubature(m, v)
            error = max(abs(float(weights@energies)-m),
                        abs(float(weights@(energies*energies))-(m*m+v)),
                        abs(float(probabilities@nodes)-m),
                        abs(float(probabilities@(nodes*nodes))-(m*m+v)))
            assert error < 4e-13
            rows.append(dict(alpha=alpha, predicted_real_holonomy=x,
                             quaternion_and_scalar_moment_error=error,
                             scalar_nodes=nodes.tolist(), scalar_weights=probabilities.tolist(),
                             exact_only_for_polynomials_with_each_energy_power_at_most_two=True))
    return rows


def product_cubature(mean, variance):
    nodes, weights = scalar_cubature(mean, variance)
    bits = np.array(list(itertools.product(range(2), repeat=len(mean))))
    values = nodes[np.arange(len(mean))[None, :], bits]
    probabilities = np.prod(weights[np.arange(len(mean))[None, :], bits], axis=-1)
    return values, probabilities


def product_floor_checks():
    rng = np.random.default_rng(2026111422)
    rows = []
    for alpha, number, degree in itertools.product([16., 64.], [4, 6], [1, 2, 3]):
        mixture_weights = np.array([.2, .3, .5])
        real_centers = rng.uniform(-.8, 1., size=(3, number))
        means, variances = energy_moments(alpha, real_centers)
        center = mixture_weights@means
        subsets = np.array(list(itertools.combinations(range(number), degree)))
        average_conditional = np.zeros((len(subsets), len(subsets)))
        conditional_means = []
        minima = []
        pair_errors = []
        for weight, mean, variance in zip(mixture_weights, means, variances):
            values, probabilities = product_cubature(mean, variance)
            monomials = np.prod((values-center)[:, subsets], axis=-1)
            monomial_mean = probabilities@monomials
            centered = monomials-monomial_mean
            covariance = centered.T@(probabilities[:, None]*centered)
            if degree == 2:
                pair_errors.append(float(abs(covariance-pair_noise_covariance(mean-center, variance, subsets)).max()))
            highest = np.prod(variance[subsets], axis=-1)
            minimum = float(np.linalg.eigvalsh(covariance-np.diag(highest))[0])
            assert minimum >= -2e-12
            conditional_means.append(monomial_mean)
            average_conditional += weight*covariance
            minima.append(minimum)
        m = np.array(conditional_means)
        centered = m-mixture_weights@m
        between = centered.T@(mixture_weights[:, None]*centered)
        output = between+average_conditional
        floor = coefficients(alpha)['r']**degree
        eigen = float(np.linalg.eigvalsh(output-between)[0])
        assert eigen >= floor-2e-12
        assert not pair_errors or max(pair_errors) < 2e-12
        rows.append(dict(alpha=alpha, disjoint_faces=number, degree=degree, monomials=len(subsets),
                         minimum_top_degree_remainder_eigenvalue=min(minima),
                         actual_noise_mixture_variance_loss_minimum=eigen,
                         analytic_floor=floor,
                         exact_pair_covariance_decomposition_error=max(pair_errors) if pair_errors else None,
                         no_independence_of_prediction_centers_assumed=True,
                         original_selected_prediction_distribution_not_sampled=True))
    return rows


def pair_noise_covariance(mean, variance, pairs):
    linear = np.zeros((len(pairs), len(mean)))
    linear[np.arange(len(pairs)), pairs[:, 0]] = mean[pairs[:, 1]]
    linear[np.arange(len(pairs)), pairs[:, 1]] = mean[pairs[:, 0]]
    return (linear*variance[None, :])@linear.T+np.diag(np.prod(variance[pairs], axis=-1))


def pair_budget_checks():
    rng = np.random.default_rng(2026111425)
    rows = []
    for beta, kappa in itertools.product([16., 64.], [.5, 2.]):
        prediction = rng.uniform(0., 3., size=(8, 5))/beta
        weights = rng.dirichlet(np.ones(len(prediction)))
        mean_prediction = weights@prediction
        centered = prediction-mean_prediction
        covariance = centered.T@(weights[:, None]*centered)
        pairs = np.array(list(itertools.combinations(range(5), 2)))
        products = np.prod(centered[:, pairs], axis=-1)
        centered_products = products-weights@products
        pair_covariance = centered_products.T@(weights[:, None]*centered_products)
        m = beta*float(mean_prediction.max())
        k1 = beta**2*float(np.linalg.eigvalsh(covariance)[-1])
        k2 = beta**4*float(np.linalg.eigvalsh(pair_covariance)[-1])
        k31 = beta**3*max(float(np.linalg.eigvalsh(
            centered.T@((weights*prediction[:, i])[:, None]*centered))[-1]) for i in range(5))
        alpha = beta*kappa
        c = coefficients(alpha)
        output_means, output_variances = energy_moments(alpha, 1-prediction)
        mean = weights@output_means
        conditional_mean = output_means-mean
        assert np.max(abs(conditional_mean-c['a']**4*centered)) < 1e-14
        scalar_bound = 58/alpha**2+8*prediction/alpha
        assert np.all(output_variances <= scalar_bound+1e-13)
        noise = sum(weight*pair_noise_covariance(mm, vv, pairs)
                    for weight, mm, vv in zip(weights, conditional_mean, output_variances))
        output = c['a']**16*pair_covariance+noise
        diagonal_budget = 58**2/kappa**4+928*m/kappa**3+64*(m*m+k1)/kappa**2
        ceiling = c['a']**16*k2+c['a']**8*(116*k1/kappa**2+16*k31/kappa)+diagonal_budget
        actual = beta**4*float(np.linalg.eigvalsh(output)[-1])
        assert actual <= ceiling+1e-10
        rows.append(dict(beta=beta, kappa=kappa, disjoint_faces=5,
                         predicted_mean_budget=m, predicted_energy_covariance_budget=k1,
                         predicted_pair_covariance_budget=k2, predicted_weighted_third_moment_budget=k31,
                         beta_fourth_output_pair_covariance_norm=actual,
                         analytic_output_pair_covariance_ceiling=ceiling,
                         prediction_mixture_not_actual_selected_law=True))
    return rows


def characters(rank):
    labels = np.arange(1, 2**rank, dtype=np.int64)
    bits = np.array([[(z >> i) & 1 for i in range(rank)] for z in range(2**rank)], dtype=np.int64)
    label_bits = np.array([[(z >> i) & 1 for i in range(rank)] for z in labels], dtype=np.int64)
    signs = 1-2*((bits@label_bits.T) % 2)
    assert np.max(abs(signs.mean(axis=0))) == 0
    assert np.array_equal(signs.T@signs, 2**rank*np.eye(len(labels), dtype=np.int64))
    return labels, signs


def code_parameters(beta):
    c = coefficients(beta)  # kappa=1, predicted energies (1+sign)/beta.
    epsilon = 1/beta
    signal = c['a']**4*epsilon
    h0 = c['t']+(c['d']-c['a']**8)*((1-epsilon)**2+epsilon**2)+signal**2
    h1 = -2*(c['d']-c['a']**8)*(1-epsilon)*epsilon
    assert h0 > signal**2 and h1 >= 0
    return c, signal, h0, h1


def character_pair_checks():
    rows = []
    rng = np.random.default_rng(2026111423)
    beta = 32.
    c, signal, h0, h1 = code_parameters(beta)
    for rank in [2, 3, 4, 5]:
        labels, signs = characters(rank)
        pairs = np.array(list(itertools.combinations(labels, 2)))
        xor = pairs[:, 0] ^ pairs[:, 1]
        common = np.zeros((len(pairs), len(pairs)), dtype=int)
        shared_label = np.zeros_like(common)
        for left, right in itertools.product(range(2), repeat=2):
            equal = pairs[:, None, left] == pairs[None, :, right]
            common += equal
            shared_label += equal*pairs[:, None, left]
        between = signal**4*(xor[:, None] == xor[None, :])
        full = np.where(common == 0, between, 0.)
        one = common == 1
        full[one] = (signal**2*h1*((xor[:, None] ^ xor[None, :] ^ shared_label) == 0))[one]
        np.fill_diagonal(full, h0*h0)
        errors = []
        for p, q in rng.integers(len(pairs), size=(100, 2)):
            indices, multiplicities = np.unique(np.r_[pairs[p], pairs[q]], return_counts=True)
            conditional = np.ones(len(signs))
            for i, multiplicity in zip(indices, multiplicities):
                conditional *= signal*signs[:, i-1] if multiplicity == 1 else h0+h1*signs[:, i-1]
            errors.append(abs(float(conditional.mean())-full[p, q]))
        assert max(errors) < 1e-17
        assert np.linalg.eigvalsh(full-between)[0] > -1e-14
        block = np.flatnonzero(xor == 1)
        count = (len(labels)-1)//2
        assert len(block) == count and len(np.unique(pairs[block])) == 2*count
        output_variance = float(np.sum(full[np.ix_(block, block)])/count)
        expected = count*signal**4+h0*h0-signal**4
        assert abs(output_variance-expected) < 1e-14
        input_variance = count*signal**4
        conditional_loss = h0*h0-signal**4
        assert conditional_loss >= c['r']**2
        rows.append(dict(character_rank=rank, faces=len(labels), pairs=len(pairs), beta=beta,
                         exact_character_moment_comparison_error=max(errors),
                         beta_squared_selected_energy_covariance_norm=beta**2*h0,
                         beta_fourth_pair_covariance_lower_bound=beta**4*output_variance,
                         beta_fourth_between_prediction_pair_variance=beta**4*input_variance,
                         actual_noise_quadratic_variance_ratio=input_variance/output_variance,
                         conditional_loss=conditional_loss, degree_two_noise_floor=c['r']**2,
                         actual_group_noise_mixture_not_selected_history=True))
    return rows


def realizable_lattice_checks():
    rng = np.random.default_rng(2026111424)
    period, beta = 6, 32.
    sites, edges, faces, roots = geometry(period)
    site_index = {x: i for i, x in enumerate(sites)}
    positions = list(itertools.product(range(0, period, 3), repeat=4))
    rows = []
    for rank in [2, 3, 4]:
        labels, signs = characters(rank)
        points = positions[:len(labels)]
        changed = np.array([edges[x, 0] for x in points])
        incidence = np.stack([np.any(faces == e, axis=1) for e in changed], axis=1).astype(float)
        assert incidence.sum(axis=1).max() == 1
        assert np.all(incidence.sum(axis=0) == 6)
        selected = np.array([6*site_index[x] for x in points])
        assert len(np.unique(faces[selected])) == 4*len(labels)
        worst = 0.
        for sign in signs:
            prediction = np.zeros((len(edges), 4)); prediction[:, 0] = 1
            x = 1-(1+sign)/beta
            prediction[changed, 0] = x
            prediction[changed, 1] = np.sqrt(1-x*x)
            energies = 1-face_value(prediction[faces])[:, 0]
            expected = incidence@((1+sign)/beta)
            worst = max(worst, float(abs(energies-expected).max()))
        gauges = qexp(rng.normal(size=(len(sites), 3)))
        sources = np.repeat(np.arange(len(sites)), 4)
        targets = []
        for x in sites:
            for direction in range(4):
                y = list(x); y[direction] = (y[direction]+1) % period
                targets.append(site_index[tuple(y)])
        transformed = qmul(qmul(gauges[sources], prediction), qinv(gauges[targets]))
        gauge_error = float(abs(face_value(transformed[faces])[:, 0]-face_value(prediction[faces])[:, 0]).max())
        assert worst < 2e-14 and gauge_error < 3e-14
        rows.append(dict(character_rank=rank, period=period, selected_faces=len(labels), beta=beta,
                         geometric_prediction_energy_error=worst, gauge_invariance_error=gauge_error,
                         selected_faces_edge_disjoint=True, affected_faces_per_changed_link=6,
                         full_lattice_beta_squared_energy_covariance_ceiling=187.,
                         mixture_can_be_haar_gauge_averaged_without_changing_energy_law=True,
                         original_predictor_image_not_established=True,
                         selected_or_translation_invariant_law_not_claimed=True))
    return rows


def asymptotic_pair_checks():
    rows = []
    beta = 32.
    c, signal, h0, _ = code_parameters(beta)
    for rank in [3, 6, 10, 14, 18, 22]:
        faces = 2**rank-1
        pairs = (faces-1)//2
        between = signal**4*pairs
        loss = h0*h0-signal**4
        ratio = between/(between+loss)
        assert 0 < ratio < 1 and loss >= c['r']**2
        rows.append(dict(character_rank=rank, faces=faces, fixed_character_pairs=pairs,
                         beta=beta, exact_nonlinear_noise_variance_ratio=ratio,
                         variance_loss_fraction=loss/(between+loss),
                         full_lattice_first_degree_covariance_budget=187.,
                         required_degree_two_budget_lower_bound=beta**4*(between+loss),
                         exact_formula_not_large_lattice_simulation=True))
    return rows


def distinct_cumulant_checks():
    rows = []
    for beta in [16., 32., 128.]:
        c, signal, _, _ = code_parameters(beta)
        labels, signs = characters(3)
        chosen = [1, 2, 4, 7]  # Four distinct nonzero labels with xor zero.
        pred_centered = signs[:, np.array(chosen)-1]/beta
        pred_fourth = float(np.mean(np.prod(pred_centered, axis=1)))
        out_centered_means = c['a']**4*pred_centered
        actual_fourth = float(np.mean(np.prod(out_centered_means, axis=1)))
        # Distinct-coordinate pair covariances vanish, so these are cumulants.
        assert abs(actual_fourth-c['a']**16*pred_fourth) < 1e-18
        assert abs(actual_fourth-signal**4) < 1e-18
        rows.append(dict(beta=beta, distinct_labels=chosen,
                         predicted_connected_fourth_moment=pred_fourth,
                         actual_output_connected_fourth_moment=actual_fourth,
                         attenuation_factor=c['a']**16,
                         exact_distinct_coordinate_noise_transfer=True))
    return rows


def main():
    groups = dict(single_face_moment_compression=compression_checks(),
                  actual_noise_product_floors=product_floor_checks(),
                  actual_noise_pair_budget=pair_budget_checks(),
                  character_pair_covariances=character_pair_checks(),
                  realizable_prediction_geometry=realizable_lattice_checks(),
                  growing_pair_observable=asymptotic_pair_checks(),
                  distinct_fourth_cumulant_transfer=distinct_cumulant_checks())
    local = ['scripts/probe_yang_mills_energy_products.py', 'scripts/probe_yang_mills_energy_noise.py',
             'scripts/probe_yang_mills_covariant_noise.py', 'scripts/probe_yang_mills_linearized_blocking.py']
    upstream = ['YM/RG/Block.lean', 'YM/RG/History.lean']
    sha = lambda p: hashlib.sha256(p.read_bytes()).hexdigest()
    record = dict(status='energy_product_diagnostics_passed', **groups,
                  source_sha256={p: sha(ROOT/p) for p in local},
                  upstream_source_sha256={p: sha(PIN/p) for p in upstream},
                  actual_nonlinear_noise_fixed_degree_product_floor_analytic=True,
                  conditional_higher_moment_contraction_analytic=True,
                  exact_pair_covariance_and_weighted_third_moment_budget_analytic=True,
                  first_degree_ceiling_does_not_imply_degree_two_ceiling_for_arbitrary_prediction_mixtures=True,
                  exact_distinct_energy_cumulant_transfer_analytic=True,
                  degree_two_covariance_ceiling_for_selected_law_proved=False,
                  actual_original_predictor_realizes_counterexample=False,
                  contraction_on_original_selected_history_disproved=False,
                  overlapping_faces_or_repeated_energy_factors_handled=False,
                  observable_class_closed_under_transfer=False,
                  new_statements_lean_verified=False, mass_gap_proved=False)
    (ROOT/'data/yang_mills_energy_products_diagnostic.json').write_text(json.dumps(record, indent=2)+'\n')
    print(json.dumps(dict(status=record['status'], cases={k: len(v) for k, v in groups.items()}, mass_gap_proved=False)))


if __name__ == '__main__':
    main()
