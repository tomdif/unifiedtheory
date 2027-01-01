#!/usr/bin/env python3
"""Check the conditional weighted-Poincare closure of energy-pair covariance.

These are exact-moment finite checks, not a proof of the Poincare hypothesis
for a Selected Yang--Mills law. The analytic argument is in the external README.
"""
import hashlib
import itertools
import json
import math
from fractions import Fraction
from pathlib import Path

import numpy as np

ROOT = Path(__file__).resolve().parents[1]
PIN = ROOT/'tmp/ym-20261028-upstream/submissions/openai-20261028/submission'


def add(*polynomials):
    result = {}
    for poly in polynomials:
        for exponent, coefficient in poly.items():
            result[exponent] = result.get(exponent, 0.)+coefficient
    return {e: c for e, c in result.items() if c != 0}


def scale(poly, factor):
    return {e: factor*c for e, c in poly.items() if factor*c != 0}


def multiply(left, right):
    result = {}
    for a, ca in left.items():
        for b, cb in right.items():
            e = tuple(x+y for x, y in zip(a, b))
            result[e] = result.get(e, 0.)+ca*cb
    return result


def derivative(poly, coordinate):
    result = {}
    for exponent, coefficient in poly.items():
        if exponent[coordinate]:
            e = list(exponent); e[coordinate] -= 1
            result[tuple(e)] = coefficient*exponent[coordinate]
    return result


def quadratic(matrix):
    dimension = len(matrix)
    result = {}
    for i, j in itertools.product(range(dimension), repeat=2):
        exponent = [0]*dimension; exponent[i] += 1; exponent[j] += 1
        e = tuple(exponent)
        result[e] = result.get(e, 0.)+matrix[i, j]/2
    return result


def moments(law, beta):
    if law == 'gaussian':
        raw = [0 if k % 2 else math.prod(range(1, k, 2)) for k in range(9)]
    else:
        assert law == 'centered_exponential'
        raw = [sum(math.comb(k, j)*(-1)**(k-j)*math.factorial(j)
                   for j in range(k+1)) for k in range(9)]
    return [m/beta**(k/2) for k, m in enumerate(raw)]


def expectation(poly, marginal):
    return math.fsum(c*math.prod(marginal[k] for k in e) for e, c in poly.items())


def covariance(polynomials, marginal):
    means = [expectation(p, marginal) for p in polynomials]
    return np.array([[expectation(multiply(a, b), marginal)-ma*mb
                      for b, mb in zip(polynomials, means)]
                     for a, ma in zip(polynomials, means)])


def close_upper(value, bound):
    assert value <= bound+2e-10*max(1., abs(value), abs(bound)), (value, bound)


def polynomial_checks():
    rng = np.random.default_rng(2026111431)
    rows = []; sources = []
    geometries = [(1, 3, 3), (3, 3, 4), (3, 5, 4), (3, 8, 3), (2, 4, 4)]
    for p, faces, dimension in geometries:
        transform = rng.normal(size=(faces*p, dimension))
        transform /= np.linalg.svd(transform, compute_uv=False)[0]
        blocks = transform.reshape(faces, p, dimension)
        gram = transform@transform.T
        k = float(np.linalg.eigvalsh(gram)[-1])
        h = max(float(np.linalg.eigvalsh(b@b.T)[-1]) for b in blocks)
        energies = [quadratic(b.T@b) for b in blocks]
        pair_indices = list(itertools.combinations(range(faces), 2))
        for law, beta in itertools.product(['gaussian', 'centered_exponential'], [1., 32.]):
            pi_constant = 1. if law == 'gaussian' else 4.
            s = pi_constant/beta
            marginal = moments(law, beta)
            means = [expectation(e, marginal) for e in energies]
            centered = [add(e, {(0,)*dimension: -m}) for e, m in zip(energies, means)]
            products = [multiply(centered[i], centered[j]) for i, j in pair_indices]
            energy_covariance = covariance(centered, marginal)
            pair_covariance = covariance(products, marginal)
            eigenvalues, eigenvectors = np.linalg.eigh(pair_covariance)
            k1 = beta**2*float(np.linalg.eigvalsh(energy_covariance)[-1])
            k2 = beta**4*float(eigenvalues[-1])
            m3 = beta**3*max(expectation(multiply(multiply(e, e), e), marginal) for e in energies)
            bound1 = p*pi_constant**2*k*h
            bound2 = (18*p*p+4*p)*pi_constant**4*k*k*h*h
            bound3 = p*(p+6)**2/8*pi_constant**3*h**3
            close_upper(beta*max(means), p*pi_constant*h/2)
            close_upper(k1, bound1); close_upper(k2, bound2); close_upper(m3, bound3)
            rows.append(dict(colors=p, faces=faces, coordinates=dimension, law=law, beta=beta,
                             poincare_constant=pi_constant, metric_operator_bound=k, metric_block_bound=h,
                             normalized_energy_covariance=k1, energy_covariance_bound=bound1,
                             normalized_pair_covariance=k2, pair_covariance_bound=bound2,
                             normalized_marginal_third_moment=m3, marginal_third_moment_bound=bound3,
                             exact_independent_moments_through_degree_eight=True,
                             comparison_law_not_selected_distribution=True))
            coefficients = [eigenvectors[:, -1], np.eye(len(products))[0], rng.normal(size=len(products))]
            for index, a in enumerate(coefficients):
                a = a/np.linalg.norm(a)
                f = add(*(scale(poly, weight) for poly, weight in zip(products, a)))
                variance = expectation(multiply(f, f), marginal)-expectation(f, marginal)**2
                derivatives = [f]; norms = []; second_moments = []
                for order in range(1, 5):
                    derivatives = [derivative(poly, j) for poly in derivatives for j in range(dimension)]
                    norms.append(math.fsum(expectation(poly, marginal)**2 for poly in derivatives))
                    second_moments.append(math.fsum(expectation(multiply(poly, poly), marginal) for poly in derivatives))
                # Check the successive Poincare applications independently.
                close_upper(variance, s*second_moments[0])
                for order in range(3):
                    close_upper(second_moments[order]-norms[order], s*second_moments[order+1])
                assert abs(norms[2]) < 1e-20
                iterated = math.fsum(s**(j+1)*v for j, v in enumerate(norms))
                close_upper(variance, iterated)
                close_upper(norms[0], 2*p*s**3*k*k*h*h)
                close_upper(norms[1], 2*p*s*s*k*k*h*h)
                close_upper(norms[3], 18*p*p*k*k*h*h)
                close_upper(iterated, bound2/beta**4)
                sources.append(dict(colors=p, faces=faces, law=law, beta=beta, source=index,
                                    variance=variance, iterated_derivative_bound=iterated,
                                    expected_gradient_squared=norms[0], expected_hessian_squared=norms[1],
                                    expected_third_derivative_squared=norms[2], fourth_derivative_squared=norms[3],
                                    all_four_poincare_steps_checked=True,
                                    geometry_bounds_checked_separately=True))
    assert any(r['law'] == 'centered_exponential' and r['expected_gradient_squared'] > 1e-5 for r in sources)
    return rows, sources


def mixture_checks():
    rows = []
    epsilon = Fraction(1, 2)
    for p, rank in itertools.product([1, 3], range(2, 8)):
        labels = list(range(1, 2**rank)); number = len(labels)
        pairs = [(u, u ^ 1) for u in labels if u < (u ^ 1) <= number]
        count = len(pairs)
        c = p*epsilon/2
        d = Fraction(p, 2)*(1+epsilon**2)+c*c
        conditional_sums = []; conditional_variances = []; gradient_sums = []
        for z in range(2**rank):
            xi = {v: (-1)**(bin(v & z).count('1') % 2) for v in labels}
            mean_sum = c*c*sum(xi[u]*xi[v] for u, v in pairs)
            assert mean_sum == c*c*count*xi[1]
            conditional_sums.append(mean_sum)
            conditional_variances.append(sum((d+p*epsilon*xi[u])*(d+p*epsilon*xi[v])-c**4
                                             for u, v in pairs))
            gradient_sums.append(sum(p*(1+epsilon*xi[u])*(d+p*epsilon*xi[v])
                                     +p*(1+epsilon*xi[v])*(d+p*epsilon*xi[u]) for u, v in pairs))
        mean = sum(conditional_sums)/2**rank
        between = sum((x-mean)**2 for x in conditional_sums)/2**rank/count
        within = sum(conditional_variances)/2**rank/count
        gradient = sum(gradient_sums)/2**rank/count
        variance = between+within
        assert between == c**4*count and within == d*d-c**4
        assert gradient == 2*p*d and variance == c**4*count+d*d-c**4
        lower_pi = variance/gradient
        rows.append(dict(colors=p, character_rank=rank, faces=number, matching_pairs=count,
                         conditional_centered_gaussian_poincare_constant=str(1+epsilon),
                         unconditional_coordinate_covariance='I', energy_covariance_diagonal=str(d),
                         marginal_energy_third_moment=str(Fraction(p*(p+2)*(p+4), 8)*(1+3*epsilon**2)),
                         matching_pair_source_variance=str(variance), gradient_dirichlet_energy=str(gradient),
                         full_law_poincare_constant_lower_bound=str(lower_pi),
                         exact_rational_conditional_moment_identity=True,
                         smooth_positive_centered_mixture=True, not_a_selected_law_counterexample=True))
    assert any(Fraction(r['full_law_poincare_constant_lower_bound']) >
               Fraction(r['conditional_centered_gaussian_poincare_constant']) for r in rows)
    return rows


def centering_checks():
    rows = []
    for mean in [0, 1, 4]:
        variance = (Fraction(mean**2)+Fraction(1, 2))**2
        rows.append(dict(coordinate_mean=mean, unchanged_gaussian_poincare_constant=1,
                         actual_pair_variance=str(variance), centered_theorem_bound=22,
                         uncentered_law_violates_centered_conclusion=variance > 22))
    assert rows[-1]['uncentered_law_violates_centered_conclusion']
    return rows


def rank_one_checks():
    rows = []
    for p, number in itertools.product([1, 3], [2, 4, 8, 16, 64]):
        # X_i=Z/sqrt(number), Z a p-component standard Gaussian.
        exact = Fraction(p*(p+6)*(number-1), 4*number**3)
        h = Fraction(1, number)
        assert exact <= (18*p*p+4*p)*h*h
        rows.append(dict(colors=p, faces=number, metric_operator_norm=1,
                         metric_diagonal_block_norm=str(h), exact_pair_covariance_norm=str(exact),
                         ratio_to_squared_diagonal_scale=str(exact/(h*h)),
                         positive_asymptotic_ratio=str(Fraction(p*(p+6), 4))))
    return rows


def main():
    laws, sources = polynomial_checks()
    groups = dict(exact_polynomial_moment_checks=laws, iterated_derivative_checks=sources,
                  smooth_conditional_gaussian_mixtures=mixture_checks(),
                  centering_necessity=centering_checks(), rank_one_scale_checks=rank_one_checks())
    local = ['scripts/probe_yang_mills_poincare_pairs.py', 'scripts/probe_yang_mills_third_moment.py',
             'scripts/probe_yang_mills_energy_propagation.py']
    upstream = ['YM/AnalyticNext/CONNECTED_ACTIVITY_JETS_E6/Currents.lean',
                'YM/AnalyticNext/CONNECTED_ACTIVITY_JETS_E6/Many.lean', 'YM/RG/History.lean']
    sha = lambda path: hashlib.sha256(path.read_bytes()).hexdigest()
    record = dict(status='poincare_pair_diagnostics_passed', **groups,
                  source_sha256={p: sha(ROOT/p) for p in local},
                  upstream_source_sha256={p: sha(PIN/p) for p in upstream},
                  weighted_poincare_pair_covariance_implication_analytic=True,
                  no_independent_fourth_cumulant_hypothesis_in_conditional_result=True,
                  smoothing_diagonal_enters_quadratically=True,
                  conditional_gaussian_poincare_is_insufficient_for_mixture_analytic=True,
                  finite_diagnostics_are_not_a_universal_proof=True,
                  whole_selected_law_weighted_poincare_proved=False,
                  actual_nonlinear_prediction_pair_covariance_proved=False,
                  common_physical_heat_gap_proved=False,
                  new_statements_lean_verified=False, mass_gap_proved=False)
    (ROOT/'data/yang_mills_poincare_pairs_diagnostic.json').write_text(json.dumps(record, indent=2)+'\n')
    print(json.dumps(dict(status=record['status'], cases={k: len(v) for k, v in groups.items()},
                         mass_gap_proved=False)))


if __name__ == '__main__':
    main()
