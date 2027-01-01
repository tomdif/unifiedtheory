#!/usr/bin/env python3
"""Finite checks for the phase-compatible continuum-source estimate.

The reflection model is a four-site Q8 spin cycle, not a replacement for
the continuous four-dimensional Wilson law.  None of these finite checks
assert a continuum gap or the missing physical good-part bound.
"""
import itertools
import json
import math
from pathlib import Path

import numpy as np


ROOT = Path(__file__).resolve().parents[1]


def reflection_checks():
    q = np.concatenate((np.eye(4), -np.eye(4)))
    states = np.array(list(itertools.product(range(8), repeat=4)))
    spins = q[states]
    dot = np.sum(spins * np.roll(spins, -1, axis=1), axis=(1, 2))
    field = np.sum(spins[:, :, 0], axis=1)
    rng = np.random.default_rng(2026111801)
    results = []
    for beta, magnetic in ((0., 0.), (.3, 0.), (1.1, .7), (2., 2.5), (.2, 6.)):
        ex = beta * dot + magnetic * field
        weights = np.exp(ex - np.max(ex))
        weights /= weights.sum()
        kernel = np.exp(beta * (q @ q.T) + magnetic * (q[:, 0, None] + q[None, :, 0]) / 2)
        mineig = np.linalg.eigvalsh(kernel).min()
        assert mineig >= -1e-10 * np.linalg.norm(kernel)

        def expectation(f):
            return np.dot(weights, f)

        def root(f):
            values = f[states]
            replicated = expectation(values[:, 0] * values[:, 1].conj() *
                                     values[:, 2] * values[:, 3].conj())
            assert abs(replicated.imag) <= 1e-9 * max(1., abs(replicated))
            assert replicated.real >= -1e-9 * max(1., abs(replicated))
            return max(0., replicated.real) ** .25

        f = rng.normal(size=8) + 1j * rng.normal(size=8)
        g = rng.normal(size=8) + 1j * rng.normal(size=8)
        bad = (np.arange(8) == 4).astype(float)  # q=-I
        probability = float(expectation(bad[states[:, 1]]))
        rootbad = root(bad.astype(complex))
        lhs = abs(expectation(f[states[:, 0]] * g[states[:, 2]] * bad[states[:, 1]]))
        rhs = root(f) * root(g) * probability ** .25
        assert rootbad <= probability ** .25 + 1e-13
        assert lhs <= rhs + 1e-11
        first_bad = bad[states[:, 1]] + (1 - bad[states[:, 1]]) * bad[states[:, 3]]
        union_lhs = abs(expectation(f[states[:, 0]] * g[states[:, 2]] * first_bad))
        union_rhs = 2 * rhs
        assert union_lhs <= union_rhs + 1e-11
        assert root((1 - bad).astype(complex)) <= 1 + 1e-13
        results.append(dict(beta=beta, uniform_field=magnetic,
                            reflection_kernel_min_eigenvalue=float(mineig),
                            bad_probability=probability,
                            indicator_root=rootbad,
                            signed_excision_ratio=float(lhs / rhs),
                            first_bad_union_ratio=float(union_lhs / union_rhs)))
    return results


def normalization_checks():
    results = []
    K = 16
    for epsilon in (.2, .03, 1e-3, 1e-8):
        # Independent reflected cells; f=1_rare/epsilon.
        log_replicated = K * math.log(epsilon) - K * math.log(epsilon)
        root = math.exp(log_replicated / K)
        l2sq = 1 / epsilon
        separated = epsilon
        same_cell = 1.
        assert root == 1 and separated <= epsilon ** (1 / K)
        assert same_cell > epsilon ** (1 / K)
        results.append(dict(epsilon=epsilon, K=K, source_root=root,
                            ordinary_L2_squared=l2sq,
                            separated_bad_contribution=separated,
                            overlapping_bad_contribution=same_cell,
                            uniform_ordinary_L2_inferred=False))
    return results


def spectral_checks():
    energies = np.array([0., 0., .7, 1.3, 4.])
    mass = np.array([.2, .3, .1, .25, .15])
    heat = lambda t: float(np.dot(mass, np.exp(-t * energies)))
    results = []
    for t in (.4, 1., 4., 12.):
        dyadic = heat(t) - heat(2 * t)
        integral = float(np.dot(mass, np.exp(-t * energies) * (-np.expm1(-t * energies))))
        assert abs(dyadic - integral) < 1e-14
        reconstructed = sum(heat((2 ** k) * t) - heat((2 ** (k + 1)) * t) for k in range(12))
        full_ground_subtracted = heat(t) - mass[:2].sum()
        assert abs(reconstructed - full_ground_subtracted) < 2e-14
        delta = .37
        filtered = heat(t) - 2 * heat(t + delta) + heat(t + 2 * delta)
        filtered_integral = float(np.dot(mass, np.exp(-t * energies) * np.expm1(-delta * energies) ** 2))
        assert abs(filtered - filtered_integral) < 1e-14
        band = (energies >= .7) & (energies <= 1.3)
        lower = math.exp(-1.3 * t) * (-math.expm1(-.7 * t)) * mass[band].sum()
        assert dyadic + 1e-14 >= lower
        upper = .5 * math.exp(-.7 * t)
        assert dyadic <= upper + 1e-14
        results.append(dict(time=t, dyadic=dyadic, band_lower_bound=float(lower),
                            filtered_source_error=abs(filtered - filtered_integral),
                            telescoping_error=abs(reconstructed - full_ground_subtracted),
                            zero_energy_dimension=2))

    weights = np.array([.3, .7])
    means = np.array([1., 3.])
    excited_mass = np.array([1., .5])
    e = np.array([1.2, 2.])
    mean = np.dot(weights, means)
    residue = float(np.dot(weights, means ** 2) - mean ** 2)
    assert abs(residue - .84) < 1e-14
    for t in (1., 3., 10.):
        phase_heat = lambda s: means ** 2 + excited_mass * np.exp(-s * e)
        mixed = float(np.dot(weights, phase_heat(t)))
        difference = mixed - float(np.dot(weights, phase_heat(2 * t)))
        phase_difference = float(np.dot(weights, excited_mass * np.exp(-t * e) * (-np.expm1(-t * e))))
        assert abs(difference - phase_difference) < 2e-15
        assert mixed - mean ** 2 >= residue
        results.append(dict(time=t, mixed_mean_centering_residue=residue,
                            phase_barycenter_difference_error=abs(difference - phase_difference),
                            all_zero_sectors_cancelled=True))
    # A positive full-support mixture cannot hide a nonzero nonnegative phase test.
    for minority_weight in (.1, 1e-6):
        test_values = np.array([0., .4])
        expectation = float(np.dot([1 - minority_weight, minority_weight], test_values))
        assert expectation > 0
        results.append(dict(minority_phase_weight=minority_weight,
                            nonnegative_phase_test_mean=expectation,
                            full_support=True))
    return results


def limit_order_checks():
    results = []
    for epsilon in (.1, .03, .01, .001):
        def heat(t):
            return (1 - epsilon) * math.exp(-t) + epsilon * math.exp(-epsilon * t)
        times = (.4, 1., 5.)
        errors = [abs(heat(t) - math.exp(-t)) for t in times]
        dyadic_errors = [abs(heat(t) - heat(2*t) - math.exp(-t) + math.exp(-2*t)) for t in times]
        assert max(errors) <= epsilon + 1e-14
        assert max(dyadic_errors) <= 2 * epsilon + 1e-14
        # At a cutoff-dependent large time, the tiny slow component still defeats
        # an all-time e^-t estimate at that cutoff. Compute a logarithmic lower bound.
        log_ratio_lower = math.log(epsilon) - 1 + 1 / epsilon
        assert log_ratio_lower > 0
        results.append(dict(cutoff_gap=epsilon, fixed_time_max_error=max(errors),
                            fixed_time_dyadic_max_error=max(dyadic_errors),
                            cutoff_dependent_time=1/epsilon,
                            log_ratio_to_exp_minus_t_lower=log_ratio_lower))
    # Each fixed period K has zero inner limit; taking K growing with the cutoff
    # can destroy it. This is why no arbitrary diagonal is substituted.
    for n in (20, 100, 1000):
        log_probability = -float(n)
        fixed_K_error = math.exp(log_probability / 16)
        diagonal_error = math.exp(log_probability / n)
        assert abs(diagonal_error - math.exp(-1)) < 1e-14
        results.append(dict(mesh_index=n, fixed_K=16,
                            fixed_period_error=fixed_K_error,
                            diagonal_K=n, diagonal_error=diagonal_error))
    return results


def propagation_and_cap_checks():
    results = []
    c_su2 = 11 / (3 * math.pi ** 2)
    K = 16
    for beta in (10., 100., 1000., 1e5):
        h = (math.log(beta) + 2 * math.log(12) / 3 + 8) / beta
        fixed_log = math.log(h) / K
        extensive_log = beta / c_su2 + fixed_log
        assert extensive_log > 0
        results.append(dict(beta=beta, h_full=h, K=K,
                            fixed_defect_log_budget=fixed_log,
                            one_over_a_defects_log_budget=extensive_log,
                            true_error_lower_bound_claimed=False))
    for beta in (1., 3., 20., 100.):
        theta = 1 / math.sqrt(beta)
        haar_cap = (theta - math.sin(2 * theta)/2) / math.pi
        lower = theta ** 3 / 12
        assert haar_cap >= lower
        # Four free letters of angular radius theta give chord deficit <=8 theta^2.
        price = 1 - math.cos(min(math.pi, 4 * theta))
        assert price <= 8 / beta + 1e-14
        results.append(dict(beta=beta, exact_Haar_cap=haar_cap,
                            cap_lower_bound=lower, four_letter_price_upper=8/beta))
    return results


def main():
    groups = dict(reflection_chessboard=reflection_checks(),
                  renormalized_source_scope=normalization_checks(),
                  phase_compatible_spectral_algebra=spectral_checks(),
                  cutoff_volume_time_limit_order=limit_order_checks(),
                  propagation_and_full_law_cap_ledger=propagation_and_cap_checks())
    result = dict(status="PASS", counts={k:len(v) for k,v in groups.items()},
                  total_high_level_checks=sum(map(len, groups.values())),
                  checks=groups,
                  finite_models_only=True,
                  physical_good_part_exponential_bound_proved=False,
                  continuum_mass_gap_proved=False)
    target = ROOT / "tmp/ym-continuum-source-decay-diagnostic.json"
    target.write_text(json.dumps(result, indent=2) + "\n")
    print(json.dumps({k:v for k,v in result.items() if k != "checks"}, indent=2))


if __name__ == "__main__":
    main()
