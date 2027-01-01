#!/usr/bin/env python3
"""Check exact original predictor-tag means and the hard cutoff jump.

The connector examples use a marginal of the original four-dimensional
roll weights. They are not claimed to come from selected patch frames of
one fine configuration. The joint-tail calculation is conditional on a
source-law estimate, not a verification of that estimate for Yang--Mills.
"""
from __future__ import annotations

import hashlib
import itertools
import json
import math
from pathlib import Path

import numpy as np

from probe_yang_mills_linearized_blocking import qexp, qinv, qmul
from probe_yang_mills_covariant_noise import face_value, parameters, second_moment_cubature
from probe_yang_mills_predictor_response import normalized_mean

ROOT = Path(__file__).resolve().parents[1]
PIN = ROOT/'tmp/ym-20261028-upstream/submissions/openai-20261028/submission'
ONE = np.array([1., 0., 0., 0.])


def roll_marginal(length, depth):
    weights = np.array([1.])
    for _ in range(depth):
        weights = np.convolve(weights, np.ones(length)/length)
    locations = np.arange(len(weights))-(len(weights)-1)//2
    assert abs(weights.sum()-1) < 2e-15
    return locations, weights


def tag_law(weights, field, cutoff):
    predicted, radius = normalized_mean(weights, field)
    best = 1-radius < cutoff
    if best:
        # Uniform unused point tags all select the same best value.
        return predicted[None, :], np.ones(1), predicted, radius, True
    return field, weights, predicted, radius, False


def cutoff_checks():
    rows = []
    for length, depth in [(3, 4), (5, 4), (3, 8)]:
        locations, weights = roll_marginal(length, depth)
        signs = np.where(locations < 0, 1., -1.)
        p = float(weights[locations < 0].sum())
        axis = np.array([1., 2., -1.])/math.sqrt(6)
        for cutoff in [.05, .125, .25]:
            dcut = 2*cutoff-cutoff**2
            angle = math.asin(math.sqrt(dcut/(4*p*(1-p))))
            field0 = qexp(angle*signs[:, None]*axis)
            direction, radius = normalized_mean(weights, field0)
            assert abs(radius-(1-cutoff)) < 2e-15
            for alpha in [.25, 4., 64.]:
                a, _, _, _ = parameters(alpha)
                errors, slopes = [], []
                for h in [1e-3, 1e-4, 1e-5]:
                    means = []
                    for shift in [-h, h]:
                        field = qexp((angle+shift)*signs[:, None]*axis)
                        values, mass, predicted, r, best = tag_law(weights, field, cutoff)
                        assert best == (shift < 0)
                        exact_mean = (1. if best else r)*predicted
                        assert np.linalg.norm(mass@values-exact_mean) < 3e-15
                        # This cubature is exact for the linear quaternion mean.
                        noise, noise_mass = second_moment_cubature(alpha)
                        outputs = qmul(noise[:, None, :], values[None, :, :])
                        cubature_mean = np.einsum('i,j,ijc->c', noise_mass, mass, outputs)
                        assert np.linalg.norm(cubature_mean-a*exact_mean) < 3e-15
                        means.append(cubature_mean)
                    jump = float(direction@(means[0]-means[1]))
                    errors.append(abs(jump-a*cutoff))
                    slopes.append(jump/(2*math.sin(h)))
                assert errors[1] < .11*errors[0] and errors[2] < .11*errors[1]
                assert slopes[2] > 9*slopes[1] > 81*slopes[0]
                rows.append(dict(block_length=length, rolls=depth, cutoff=cutoff,
                                 alpha=alpha, negative_halfspace_mass=p,
                                 boundary_dispersion=dcut, exact_mean_jump=a*cutoff,
                                 jump_limit_errors=errors, observable_difference_quotients=slopes))
    return rows


def finite_coupling_checks():
    rng = np.random.default_rng(2026111317)
    _, weights = roll_marginal(3, 4)
    n = len(weights)
    counts = dict(best_best=0, fallback_fallback=0, crossing=0)
    worst = 0.
    for _ in range(300):
        cutoff = .125
        y = qmul(qexp(rng.normal(size=3)), qexp(rng.uniform(.02, 1)*rng.normal(size=(n, 3))))
        z = qmul(qexp(rng.normal(size=3)), qexp(rng.uniform(.02, 1)*rng.normal(size=(n, 3))))
        _, _, p, r, by = tag_law(weights, y, cutoff)
        _, _, q, s, bz = tag_law(weights, z, cutoff)
        if by and bz:
            left, right = p[None, :], q[None, :]
            mass = np.ones(1)
            formula = float(np.sum((p-q)**2))
            counts['best_best'] += 1
        elif not by and not bz:
            left, right, mass = y, z, weights
            formula = float(weights@np.sum((y-z)**2, axis=1))
            counts['fallback_fallback'] += 1
        else:
            if not by:
                y, z, p, q, r, s = z, y, q, p, s, r
            left, right, mass = np.broadcast_to(p, z.shape), z, weights
            formula = 2*(1-s)+s*float(np.sum((p-q)**2))
            mean_difference = np.sum((weights@y-weights@z)**2)
            assert formula <= 2*(1-s)+mean_difference/r+3e-14
            counts['crossing'] += 1
        measured = float(mass@np.sum((left-right)**2, axis=1))
        worst = max(worst, abs(measured-formula))
        assert abs(measured-formula) < 3e-14
        noise = qexp(rng.normal(size=(len(mass), 3)))
        noisy_cost = float(mass@np.sum((qmul(noise, left)-qmul(noise, right))**2, axis=1))
        assert abs(noisy_cost-formula) < 3e-14
    assert all(counts.values())
    return dict(cases=300, branch_cases=counts, largest_identity_error=worst)


def face_mean_checks():
    rng = np.random.default_rng(2026111318)
    locations, weights = roll_marginal(3, 4)
    p = float(weights[locations < 0].sum())
    # Since these fields depend only on the sign of the first coordinate,
    # two atoms exactly aggregate the original roll law in four dimensions.
    mass = np.array([p, 1-p])
    rows = []
    for mask in range(16):
        for trial in range(3):
            values, masses, directions, radii, factors = [], [], [], [], []
            for edge in range(4):
                angle = .8 if (mask >> edge)&1 else .1
                axis = rng.normal(size=3)
                axis /= np.linalg.norm(axis)
                field = qmul(qexp(rng.normal(size=3)), qexp(np.array([angle, -angle])[:, None]*axis))
                v, w, direction, radius, best = tag_law(mass, field, .125)
                assert best == (not bool((mask >> edge)&1))
                values.append(v); masses.append(w); directions.append(direction)
                radii.append(radius); factors.append(1. if best else radius)
            combinations = np.array(list(itertools.product(*[range(len(v)) for v in values])))
            links = np.stack([values[e][combinations[:, e]] for e in range(4)], axis=1)
            joint_mass = np.prod(np.stack([masses[e][combinations[:, e]] for e in range(4)]), axis=0)
            tag_mean = joint_mass@face_value(links)
            holonomy = face_value(np.array(directions))
            factor = float(np.prod(factors))
            error = float(np.linalg.norm(tag_mean-factor*holonomy))
            assert error < 3e-14
            for alpha in [1., 32.]:
                a, _, _, _ = parameters(alpha)
                original_energy = 2*(1-a**4*tag_mean[0])
                best_energy = 2*(1-a**4*holonomy[0])
                exact_difference = 2*a**4*(1-factor)*holonomy[0]
                assert abs(original_energy-best_energy-exact_difference) < 3e-14
                loss = sum(1-r for e, r in enumerate(radii) if (mask >> e)&1)
                assert abs(exact_difference) <= 2*a**4*loss+3e-14
                dcut = 2*.125-.125**2
                squared_loss = sum((1-r*r)**2/dcut for e, r in enumerate(radii) if (mask >> e)&1)
                assert loss <= squared_loss+3e-14
            rows.append(dict(fallback_mask=mask, trial=trial,
                             exact_tag_combinations=len(combinations), mean_identity_error=error,
                             radial_product=factor))
    return rows


def joint_boundary_budget_checks():
    rows = []
    cutoff = .125
    d = 2*cutoff-cutoff**2
    tau = 2.
    s = tau*d*d/2
    for beta in [8., 64., 256.]:
        dispersions = np.array([0., d, .9])
        masses = np.r_[0., .1*np.exp(-2*tau*beta*dispersions[1:]**2)]
        masses[0] = 1-masses[1:].sum()
        # Independent finite example: the subset source MGF is exactly
        # exp(C*|S|). The written argument does not require independence.
        c = float(math.log(masses@np.exp(tau*beta*dispersions**2)))
        bad_probability = float(masses[1:].sum())
        for number in [1, 4, 16, 64]:
            exact_log = number*math.log1p(math.expm1(s*beta)*bad_probability)
            bernoulli_log = number*math.log1p(math.expm1(s*beta)*math.exp(c-tau*beta*d*d))
            upper_log = number*math.exp(c-(tau*d*d-s)*beta)
            assert exact_log <= bernoulli_log+2e-13 and bernoulli_log <= upper_log+2e-13
            rows.append(dict(beta=beta, bonds=number, subset_source_constant=c,
                             exact_bad_count_log_mgf=exact_log, bound_log_mgf=upper_log))
    # Marginal exponential rarity alone is insufficient: all sites can
    # share the same rare event. This finite counterexample is exact.
    beta, a, s, number = 20., 1., .2, 8
    probability = math.exp(-a*beta)
    marginal = 1+math.expm1(s*beta)*probability
    joint = 1+math.expm1(s*beta*number)*probability
    assert joint > 100000*marginal**number
    counterexample = dict(beta=beta, bonds=number, common_bad_probability=probability,
                          one_bond_mgf=marginal, actual_joint_mgf=joint,
                          incorrectly_factorized_mgf=marginal**number)
    return dict(conditional_budget_cases=rows, marginal_only_counterexample=counterexample)


def minimizing_branch_margin_checks():
    rng = np.random.default_rng(2026111319)
    geometry, margins = [], []
    for length, depth in [(3, 4), (5, 4), (3, 8), (7, 12)]:
        support_radius = depth*(length//2)
        patch_radius = (depth+3)*length
        corners = np.array(list(itertools.product([-support_radius, support_radius], repeat=4)))
        for direction in range(4):
            shift = length*np.eye(4, dtype=int)[direction]
            assert np.max(np.abs(corners+shift)) <= patch_radius
            assert np.max(np.abs(shift)) <= patch_radius
        geometry.append(dict(block_length=length, rolls=depth, roll_support_radius=support_radius,
                             patch_radius=patch_radius, shifted_support_max=support_radius+length))
    _, weights = roll_marginal(3, 4)
    for cutoff in [.01, .125, .25]:
        frame_cutoff = min(1/168, math.sqrt(2*cutoff)/126)
        delta = 21*frame_cutoff
        for _ in range(100):
            directions = rng.normal(size=(3, len(weights), 3))
            directions /= np.linalg.norm(directions, axis=-1, keepdims=True)
            angles = rng.uniform(0, delta, size=(3, len(weights), 1))
            k1, k2, k3 = qexp(angles*directions)
            reference = qexp(rng.normal(size=3))
            backward_path = qexp(rng.normal(size=(len(weights), 3)))
            segment = qexp(rng.normal(size=(len(weights), 3)))
            source_at_shifted = qmul(qmul(k2, reference), qinv(backward_path))
            target = qmul(k3, qinv(backward_path))
            source = qmul(qmul(k1, source_at_shifted), qinv(segment))
            connectors = qmul(qmul(source, segment), qinv(target))
            reconstructed = qmul(qmul(qmul(k1, k2), reference), qinv(k3))
            assert np.max(np.abs(connectors-reconstructed)) < 3e-14
            distances = np.linalg.norm(connectors-reference, axis=1)
            assert distances.max() <= 3*delta+3e-14
            radius = np.linalg.norm(weights@connectors)
            bond_cost = 1-radius
            budget = (3*delta)**2/2
            assert bond_cost <= budget+3e-14 and budget <= cutoff/4+3e-14
            assert bond_cost < cutoff
            margins.append(dict(predictor_cutoff=cutoff, frame_cutoff=frame_cutoff,
                                best_bond_cost=float(bond_cost), deterministic_cost_budget=budget,
                                branch_margin_lower=3*cutoff/4))
    return dict(shifted_support_geometry=geometry, noncommuting_overlap_cases=margins,
                local_group_data_are_not_a_full_selected_patch_configuration=True)


def main():
    local = ['scripts/probe_yang_mills_predictor_branch.py',
             'scripts/probe_yang_mills_predictor_response.py',
             'scripts/probe_yang_mills_covariant_noise.py',
             'scripts/probe_yang_mills_linearized_blocking.py',
             'external/yang_mills/PredictorRadialResponse.lean',
             'external/yang_mills/CoupledFrameTransport.lean',
             'external/yang_mills/QuaternionWeightedMean.lean']
    upstream = ['YM/RG/Patch.lean', 'YM/RG/Block.lean']
    digest = lambda p: hashlib.sha256(p.read_bytes()).hexdigest()
    record = dict(schema_version=1, status='passed',
                  cutoff_cases=cutoff_checks(), finite_coupling=finite_coupling_checks(),
                  face_means=face_mean_checks(), joint_boundary_budget=joint_boundary_budget_checks(),
                  minimizing_branch_margin=minimizing_branch_margin_checks(),
                  source_sha256={name:digest(ROOT/name) for name in local},
                  upstream_source_sha256={name:digest(PIN/name) for name in upstream},
                  original_roll_weights_used=True, original_predictor_tag_rule_used=True,
                  conditional_face_mean_identity_checked=True,
                  connector_level_hard_cutoff_jump_checked=True,
                  actual_fine_configuration_realizing_cutoff_family_constructed=False,
                  actual_site_frame_tag_law_differentiated=False,
                  minimizing_frame_implies_best_predictor_lean_verified=False,
                  evolved_joint_dispersion_moment_proved=False,
                  boundary_budget_lean_verified=False, mass_gap_proved=False,
                  limitations=[
                      'The cutoff example is a connector-input obstruction to a global response bound, not yet a discontinuity example of the entire fine-to-coarse kernel.',
                      'The exact face formula conditions on the original site-frame tags and requires four distinct coarse links.',
                      'The exponentially small bad-count budget assumes a uniform source MGF for every subset of bonds. Single-bond tails do not suffice.',
                      'No multiscale closure or physical-time exponential decay is established.'])
    (ROOT/'data/yang_mills_predictor_branch_diagnostic.json').write_text(json.dumps(record, indent=2)+'\n')
    print(json.dumps(dict(status='passed', cutoff_cases=len(record['cutoff_cases']),
                          face_mean_cases=len(record['face_means']), mass_gap_proved=False)))


if __name__ == '__main__':
    main()
