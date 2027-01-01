#!/usr/bin/env python3
"""Actual SU2 noise third moments and reduction of the weighted-third budget.

Analytic arguments are in the external README. Finite checks do not establish
the missing prediction pair-covariance bound under a Selected history.
"""
import hashlib
import itertools
import json
import math
from fractions import Fraction
from pathlib import Path

import mpmath as mp
import numpy as np
from numpy.polynomial.legendre import leggauss

from probe_yang_mills_energy_products import characters

ROOT = Path(__file__).resolve().parents[1]
PIN = ROOT/'tmp/ym-20261028-upstream/submissions/openai-20261028/submission'


def parameters(alpha):
    x = mp.mpf(alpha)
    a = mp.besseli(2, x)/mp.besseli(1, x)
    b = a/x
    c = (1-4*b)/x
    m1 = 1-a
    m2 = 2-2*a-3*b
    m3 = 4-4*a-9*b+3*c
    second_linear = 5*b-m2
    third_linear = 7*m2-5*m3
    third_quadratic = 3*m1-12*b+18*c
    return dict(a=a, b=b, c=c, m1=m1, m2=m2, m3=m3,
                second_linear=second_linear, second_quadratic=1-4*b,
                third_linear=third_linear, third_quadratic=third_quadratic,
                third_cubic=a-6*c)


def coefficient_and_quadrature_checks():
    rows = []
    radial_nodes, radial_weights = leggauss(192)
    theta = (radial_nodes+1)*np.pi/2
    angular_nodes, angular_weights = leggauss(24)
    angular_weights /= 2
    with mp.workdps(80):
        for alpha in [.1, 1., 4., 16., 64., 256., 1024.]:
            c = parameters(alpha)
            x = mp.mpf(alpha)
            assert 0 < c['c'] <= c['b'] and c['b'] <= 1/x
            assert c['m1'] <= mp.mpf(3)/(2*x)
            assert c['m2'] <= mp.mpf(15)/(4*x*x)
            assert c['m3'] <= mp.mpf(105)/(8*x**3)
            assert c['second_linear'] <= 5/x and c['second_quadratic'] <= 1
            assert c['third_linear'] <= mp.mpf(105)/(4*x*x)
            assert c['third_quadratic'] <= mp.mpf(21)/(2*x) and c['third_cubic'] <= 1
            weights = radial_weights*np.sin(theta)**2*np.exp(alpha*(np.cos(theta)-1))
            weights /= weights.sum()
            for energy in [0., .1, 1., 2.]:
                real = 1-energy
                output_real = (real*np.cos(theta)[:, None]
                    -np.sqrt(max(0., 1-real*real))*np.sin(theta)[:, None]*angular_nodes[None, :])
                output_energy = 1-output_real
                direct = [float(np.sum(weights[:, None]*angular_weights[None, :]*output_energy**power))
                          for power in [1, 2, 3]]
                expected = [c['m1']+c['a']*energy,
                            c['m2']+c['second_linear']*energy+c['second_quadratic']*energy**2,
                            c['m3']+c['third_linear']*energy+c['third_quadratic']*energy**2+c['third_cubic']*energy**3]
                error = max(abs(d-float(e)) for d, e in zip(direct, expected))
                assert error < 3e-13
                rows.append(dict(alpha=alpha, predicted_energy=energy,
                                 radial_and_angular_recursion_error=error,
                                 one_step_third_moment=float(expected[2]),
                                 all_three_coefficient_upper_bounds_checked=True,
                                 actual_nonlinear_group_multiplication=True))
    return rows


def character_energy_moment(alpha, steps, real=1):
    x = mp.mpf(alpha); h = mp.mpf(real)
    a1 = mp.besseli(2, x)/mp.besseli(1, x)
    a2 = mp.besseli(3, x)/mp.besseli(1, x)
    a3 = mp.besseli(4, x)/mp.besseli(1, x)
    return (mp.mpf(7)/4-mp.mpf(3)/4*a2**steps
            -(mp.mpf(7)/2*a1**steps-mp.mpf(1)/2*a3**steps)*h
            +3*a2**steps*h*h-a3**steps*h**3)


def convolution_checks():
    rows = []
    with mp.workdps(80):
        for alpha in [.1, 1., 4., 16., 64., 256., 1024.]:
            c = parameters(alpha); x = mp.mpf(alpha)
            first = second = third = mp.mpf(0)
            for steps in range(1, 17):
                first, second, third = (c['m1']+c['a']*first,
                    c['m2']+c['second_linear']*first+c['second_quadratic']*second,
                    c['m3']+c['third_linear']*first+c['third_quadratic']*second+c['third_cubic']*third)
                bound1 = mp.mpf(3)*steps/(2*x)
                bound2 = mp.mpf(15)*steps**2/(4*x*x)
                bound3 = mp.mpf(105)*steps**3/(8*x**3)
                assert first <= bound1 and second <= bound2 and third <= bound3
                char = character_energy_moment(alpha, steps)
                assert abs(third-char) < mp.mpf('1e-65')
                if steps in [1, 2, 4, 8, 16]:
                    rows.append(dict(alpha=alpha, independent_noise_factors=steps,
                                     energy_third_moment=float(third), analytic_third_moment_bound=float(bound3),
                                     third_moment_character_identity_error=float(abs(third-char)),
                                     comparison_uses_actual_SU2_convolution=True))
    return rows


def nonflat_mixture_checks():
    rows = []
    with mp.workdps(80):
        for alpha in [16, 64, 256]:
            for values in [[0., 0., 0.], [0., .01, .1], [.2, 1., 2.]]:
                energies = list(map(mp.mpf, values))
                weights = list(map(mp.mpf, ['.2', '.3', '.5']))
                predicted = sum(w*e**3 for w, e in zip(weights, energies))
                output = sum(w*character_energy_moment(alpha, 4, 1-e) for w, e in zip(weights, energies))
                bound = (predicted**(mp.mpf(1)/6)+mp.mpf(840)**(mp.mpf(1)/6)/mp.sqrt(alpha))**6
                assert output <= bound
                rows.append(dict(alpha=alpha, predicted_energies=values,
                                 predicted_energy_third_moment=float(predicted),
                                 output_energy_third_moment=float(output),
                                 nonlinear_Minkowski_upper_bound=float(bound),
                                 arbitrary_prediction_mixture_not_selected_law=True))
    return rows


def centering_checks():
    rows = []
    for mean, value in itertools.product([Fraction(0), Fraction(1, 10), Fraction(1), Fraction(3)],
                                         [Fraction(0), Fraction(1, 20), Fraction(1, 2), Fraction(1), Fraction(10)]):
        remainder = value**3+mean**3-mean**2*value-abs(value-mean)**3
        if value <= mean:
            squares = value*(2*(value-3*mean/4)**2+7*mean**2/8)
        else:
            squares = mean*(3*(value-2*mean/3)**2+2*mean**2/3)
        assert remainder == squares and remainder >= 0
        rows.append(dict(mean=str(mean), value=str(value), exact_nonnegative_remainder=str(remainder)))
    return rows


def weighted_third_checks():
    rng = np.random.default_rng(2026111426)
    rows = []
    beta = 32.
    for number, shape in itertools.product([3, 5, 8], [.3, 1., 4.]):
        raw = rng.gamma(shape, 1., size=(24, number))
        energies = 2*raw/(beta+raw)
        weights = rng.dirichlet(np.ones(len(energies)))
        mean = weights@energies; centered = energies-mean
        covariance = centered.T@(weights[:, None]*centered)
        pairs = np.array(list(itertools.combinations(range(number), 2)))
        products = np.prod(centered[:, pairs], axis=-1)
        centered_products = products-weights@products
        pair_covariance = centered_products.T@(weights[:, None]*centered_products)
        m = beta*float(mean.max())
        m3 = beta**3*float((weights@energies**3).max())
        k1 = beta**2*float(np.linalg.eigvalsh(covariance)[-1])
        k2 = beta**4*float(np.linalg.eigvalsh(pair_covariance)[-1])
        k31 = beta**3*max(float(np.linalg.eigvalsh(centered.T@((weights*energies[:, i])[:, None]*centered))[-1])
                         for i in range(number))
        bound = m3+m*k1+math.sqrt(2*k1*k2)
        assert k31 <= bound+1e-10
        assert np.all(weights@abs(centered)**3 <= weights@energies**3+1e-14)
        rows.append(dict(variables=number, shape=shape, mean_budget=m, marginal_third_budget=m3,
                         covariance_budget=k1, pair_covariance_budget=k2,
                         weighted_third_budget=k31, analytic_weighted_third_bound=bound,
                         generic_finite_law_not_selected_distribution=True))
    return rows


def character_third_checks():
    rows = []
    for rank in [2, 3, 4, 5, 6]:
        labels, signs = characters(rank)
        e = 1+signs
        weighted = signs.T@(e[:, :1]*signs)/len(signs)
        expected = np.eye(len(labels))+(labels[:, None] ^ labels[None, :] == 1)
        assert np.array_equal(weighted, expected)
        norm = float(np.linalg.eigvalsh(weighted)[-1])
        assert abs(norm-2) < 1e-13 and np.all(np.mean(e**3, axis=0) == 4)
        pair_budget = (len(labels)-1)/2
        rows.append(dict(character_rank=rank, variables=len(labels), normalized_mean_budget=1,
                         normalized_marginal_third_moment=4, normalized_covariance_budget=1,
                         normalized_weighted_third_operator_norm=norm,
                         normalized_pair_covariance_operator_norm=pair_budget,
                         only_pair_budget_grows_in_this_arbitrary_prediction_control=True))
    return rows


def invariant_budget_checks():
    rows = []
    for kappa, eta in itertools.product([1., 2.], [.25, .75]):
        m, k1, m3, epsilon = 1., .5, 2., .1
        d2 = 58**2/kappa**4+928*m/kappa**3+64*(m*m+k1)/kappa**2
        b = 16/kappa*math.sqrt(2*k1*eta)
        c = epsilon+116*k1/kappa**2+16/kappa*(m3+m*k1+math.sqrt(2*k1*epsilon))+d2
        invariant = ((b+math.sqrt(b*b+4*(1-eta)*c))/(2*(1-eta)))**2
        current = invariant/2
        for _ in range(100):
            predicted = eta*current+epsilon
            current = predicted+116*k1/kappa**2+16/kappa*(m3+m*k1+math.sqrt(2*k1*predicted))+d2
            assert current <= invariant+1e-8
        rows.append(dict(kappa=kappa, assumed_prediction_contraction=eta, prediction_error=epsilon,
                         mean_budget=m, covariance_budget=k1, marginal_third_budget=m3,
                         square_root_coefficient=b, constant_coefficient=c, invariant_pair_budget=invariant,
                         actual_prediction_contraction_and_moment_hypotheses_not_proved=True))
    return rows


def source_review():
    return {
        'YM/MultiNext/SIGNED_SOURCE_CONTINUATION/PMOM.lean':
            'wiped controls vanishing real jets on polynomially positioned link variations, not probability third or fourth moments.',
        'YM/MultiNext/SIGNED_SOURCE_CONTINUATION/Orchestral.lean':
            'Amplitude is integrable domination for differentiation; its inspected interface supplies no uniform normalized moment denominator.',
        'YM/MultiNext/SIGNED_SOURCE_CONTINUATION/Factory.lean':
            'carries is an unnormalized signed-source push; inspected Chorus and Mute are additional local accuracy interfaces.',
        'YM/AnalyticNext/CONNECTED_ACTIVITY_JETS_E6/Many.lean':
            'rectangle bounds a specified multivariateGaussian sweep under an assumed covariance ceiling, with other parameters fixed.',
        'YM/AnalyticNext/CONNECTED_ACTIVITY_JETS_E6/Weaving.lean':
            'statements bounds component integrals under the Coat reference product of forest Haar and dice; no full retained-law energy cumulant conclusion is asserted here.',
        'YM/AnalyticNext/CONNECTED_ACTIVITY_JETS_E6/Fairground.lean':
            'rides and red_carpet factor component reference integrals using disjointness and Cash/Coat hypotheses.',
        'YM/RG/PathActions.lean':
            'Bounds controls path budgets and metric normalization; clipped principal action alone does not provide a global Hessian comparison for the full density.',
        'YM/RG/History.lean':
            'Rep.eval includes canonical action, additive activities and gas; Lawful alone is not a stated full-law third/fourth moment inequality.'}


def main():
    groups = dict(one_step_moment_recursions=coefficient_and_quadrature_checks(),
                  compact_noise_convolution=convolution_checks(), actual_noise_marginal_transfer=nonflat_mixture_checks(),
                  exact_positive_centering_remainders=centering_checks(), weighted_third_reduction=weighted_third_checks(),
                  character_third_control=character_third_checks(), conditional_invariant_pair_budget=invariant_budget_checks())
    reviewed = source_review()
    local = ['scripts/probe_yang_mills_third_moment.py', 'scripts/probe_yang_mills_energy_products.py',
             'scripts/probe_yang_mills_energy_noise.py']
    upstream = list(reviewed)+['YM/RG/Block.lean']
    sha = lambda p: hashlib.sha256(p.read_bytes()).hexdigest()
    record = dict(status='third_moment_diagnostics_passed', **groups,
                  source_sha256={p: sha(ROOT/p) for p in local},
                  upstream_source_sha256={p: sha(PIN/p) for p in upstream}, reviewed_source_scope=reviewed,
                  actual_SU2_noise_third_moment_bound_analytic=True,
                  actual_noise_marginal_third_moment_transfer_analytic=True,
                  weighted_third_budget_reduced_to_marginal_third_and_pair_covariance_analytic=True,
                  conditional_invariant_pair_budget_analytic=True,
                  source_review_is_scoped_not_a_global_absence_claim=True,
                  full_selected_prediction_marginal_third_moment_proved=False,
                  full_selected_prediction_pair_covariance_proved=False,
                  original_predictor_contraction_proved=False,
                  new_statements_lean_verified=False, mass_gap_proved=False)
    (ROOT/'data/yang_mills_third_moment_diagnostic.json').write_text(json.dumps(record, indent=2)+'\n')
    print(json.dumps(dict(status=record['status'], cases={k: len(v) for k, v in groups.items()}, mass_gap_proved=False)))


if __name__ == '__main__':
    main()
