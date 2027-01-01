#!/usr/bin/env python3
"""Check local tag factorization and consequences of a density-ratio bound.

The actual RG posterior estimates are analytic arguments in the README.
Finite tag graphs and spin chains below are explicitly comparison models.
No actual evolving Yang--Mills law or conditional gap is sampled here.
"""
import hashlib
import itertools
import json
import math
from pathlib import Path

import numpy as np
from numpy.polynomial.legendre import leggauss
from scipy.special import logsumexp

from probe_yang_mills_linearized_blocking import qexp, qinv, qmul

ROOT = Path(__file__).resolve().parents[1]
PIN = ROOT/'tmp/ym-20261028-upstream/submissions/openai-20261028/submission'


def tag_graph_checks():
    rng = np.random.default_rng(2026111461)
    count = 6
    bits = np.array(list(itertools.product(range(2), repeat=count)))
    observed = qexp(rng.normal(size=(count, 3)))
    # A single changed site has two incident edges in this comparison cycle.
    changed = [0, count-1]
    rows = []
    for alpha in [.1, 1., 4., 16.]:
        for trial in range(4):
            site = rng.random((count, 2))
            site /= site.sum(axis=1, keepdims=True)
            bond = rng.random((count, 2, 2, 2))
            bond /= bond.sum(axis=-1, keepdims=True)
            prediction = qexp(rng.normal(size=(count, 2, 2, 2, 3)))
            changed_site, changed_bond, changed_pred = site.copy(), bond.copy(), prediction.copy()
            # Zero masses emulate a branch-dependent change of tag support.
            changed_site[0] = [1., 0.]
            for e in changed:
                changed_bond[e] = 0.
                changed_bond[e, :, :, trial % 2] = 1.
                changed_pred[e] = qexp(rng.normal(size=(2, 2, 2, 3)))
            values, errors = [], []
            for sw, bw, pred in [(site, bond, prediction),
                                  (changed_site, changed_bond, changed_pred)]:
                relative = qmul(observed[:, None, None, None, :], qinv(pred))
                # Common one-link normalization omitted from both versions.
                noise = np.exp(alpha*relative[..., 0])
                value = 0.
                factorized = 0.
                for sites in bits:
                    site_mass = float(np.prod(sw[np.arange(count), sites]))
                    edge_weights = bw[np.arange(count), sites, np.roll(sites, -1)]
                    edge_noise = noise[np.arange(count), sites, np.roll(sites, -1)]
                    # Direct enumeration keeps every site and bond tag.
                    all_bond_mass = np.prod(edge_weights[np.arange(count)[None, :], bits], axis=1)
                    all_noise = np.prod(edge_noise[np.arange(count)[None, :], bits], axis=1)
                    value += site_mass*float(all_bond_mass@all_noise)
                    factorized += site_mass*float(np.prod(np.sum(edge_weights*edge_noise, axis=1)))
                errors.append(abs(value-factorized)/max(1., abs(value)))
                values.append(value)
            log_ratio = math.log(values[1])-math.log(values[0])
            assert max(errors) < 2e-14
            assert abs(log_ratio) <= 2*alpha*len(changed)+2e-13
            rows.append(dict(alpha=alpha, trial=trial, changed_noise_edges=len(changed),
                             total_tag_assignments=2**(2*count), log_kernel_ratio=log_ratio,
                             absolute_log_ratio_bound=2*alpha*len(changed),
                             enumeration_relative_error=max(errors),
                             zero_tag_masses_retained=True, actual_rg_kernel=False))
    return rows


def sharp_noise_ratios():
    rows = []
    # Constant predictions +V versus -V saturate the comparison, independently
    # of any normalized tag weights. This is a noise-channel comparison only.
    for alpha, affected in itertools.product([.1, 1., 4., 16.], [1, 2, 5]):
        direct_log_ratio = alpha*affected-(-alpha*affected)
        rows.append(dict(alpha=alpha, affected_edges=affected,
                         direct_log_ratio=direct_log_ratio, sharp_bound=2*alpha*affected,
                         actual_selected_prediction_pair=False))
        assert abs(direct_log_ratio-2*alpha*affected) < 1e-14
    return rows


def route_footprint_checks():
    rng = np.random.default_rng(2026111463)
    rows = []
    for length, depth in itertools.product([3, 5, 7], [4, 8, 16]):
        radius = (depth+3)*length
        envelope = radius+2*length+2
        worst = 0
        for trial, order in enumerate(itertools.permutations(range(4))):
            start = rng.integers(-radius, radius+1, size=4)
            end = rng.integers(-radius, radius+1, size=4)
            current = start.copy()
            edges = []
            for axis in order:
                step = 1 if end[axis] >= current[axis] else -1
                while current[axis] != end[axis]:
                    base = current.copy()
                    if step < 0:
                        base[axis] -= 1
                    edges.append((base, axis))
                    current[axis] += step
            assert np.array_equal(current, end)
            if not edges:
                continue
            changed_base, _ = edges[int(rng.integers(len(edges)))]
            assert np.max(abs(changed_base)) <= radius
            # Every coarse edge incident to this affected frame site must be
            # included, not just coarse edges whose direct segment was read.
            origins = [np.zeros(4, int)]+[-length*e for e in np.eye(4, dtype=int)]
            assert all(np.max(abs(x-changed_base)) <= envelope for x in origins)
            counts = [(int(math.floor((x+envelope)/length))
                       -int(math.ceil((x-envelope)/length))+1) for x in changed_base]
            edge_count = 4*math.prod(counts)
            worst = max(worst, edge_count)
            assert edge_count <= 4*(2*depth+15)**4
            # Any original rolled length-L segment also stays in the envelope.
            rolled = rng.integers(-(length//2), length//2+1, size=(depth, 4)).sum(axis=0)
            arbitrary_tag_point = rng.integers(-radius, radius+1, size=4)
            axis = trial % 4
            for start_point in [rolled, arbitrary_tag_point]:
                for a in range(length):
                    base = start_point.copy()
                    base[axis] += a
                    assert np.max(abs(base)) <= envelope
        rows.append(dict(block_length=length, roll_depth=depth, original_route_orders_tested=24,
                         maximum_envelope_edge_count=worst,
                         universal_edge_count_bound=4*(2*depth+15)**4,
                         full_lattice_enumerated=False))
    return rows


def dependent_coverage_checks():
    rows = []
    # A finite reversible spin comparison verifies the tower argument without
    # assuming independent coordinates. It is not a Yang--Mills posterior.
    for count, coupling, field in itertools.product([4, 8, 12], [0., .3, 1.], [0., .2]):
        spins = 2*np.array(list(itertools.product(range(2), repeat=count)))-1
        log_weight = coupling*np.sum(spins*np.roll(spins, -1, axis=1), axis=1)+field*spins.sum(axis=1)
        mass = np.exp(log_weight-logsumexp(log_weight))
        oscillation = 4*coupling+2*abs(field)
        p = 1/(1+math.exp(-oscillation))  # Haar/counting mass of the ball is 1/2.
        eta = 1-p
        violations = np.sum(spins < 0, axis=1)
        chart_probability = float(mass[violations == 0].sum())
        moment = float(mass@np.exp(-math.log(2)*violations))
        bound = (1-eta/2)**count
        tail = float(mass[violations <= eta*count/2].sum())
        tail_bound = math.exp(-eta*count/8)
        assert chart_probability <= p**count+3e-15
        assert moment <= bound+3e-15
        assert tail <= tail_bound+3e-15
        # Check the hypothesized single-coordinate bound directly as well.
        conditional = 1/(1+np.exp(-2*(coupling*(np.roll(spins, 1, axis=1)
                                               +np.roll(spins, -1, axis=1))+field)))
        assert conditional.max() <= p+2e-15
        rows.append(dict(coordinates=count, coupling=coupling, field=field,
                         local_log_oscillation=oscillation, one_coordinate_upper=p,
                         chart_probability=chart_probability, chart_upper=p**count,
                         bad_count_laplace=moment, bad_count_laplace_upper=bound,
                         small_bad_count_probability=tail, small_bad_count_upper=tail_bound,
                         independent_coordinates_assumed=False, yang_mills_model=False))
    return rows


def haar_ball_checks():
    x, w = leggauss(128)
    rows = []
    for radius in [.01, .1, .3, .7, math.pi/2, 2.5]:
        theta = radius*(x+1)/2
        integral = float(radius/math.pi*(w@np.sin(theta)**2))
        exact = (radius-math.sin(radius)*math.cos(radius))/math.pi
        assert abs(integral-exact) < 3e-15
        for count in [1, 16, 256]:
            rows.append(dict(radius=radius, links=count, ball_mass=exact,
                             quadrature_error=abs(integral-exact),
                             haar_chart_log_probability=count*math.log(exact),
                             product_haar_poincare_constant=1/3,
                             actual_bare_posterior=False))
    return rows


def main():
    tags, sharp = tag_graph_checks(), sharp_noise_ratios()
    geometry, coverage, haar = route_footprint_checks(), dependent_coverage_checks(), haar_ball_checks()
    local = ['scripts/probe_yang_mills_chart_coverage.py',
             'scripts/probe_yang_mills_linearized_blocking.py']
    upstream = ['YM/RG/Block.lean', 'YM/RG/Patch.lean', 'YM/RG/Measurable.lean',
                'YM/RG/History.lean', 'YM/Wilson/Law.lean']
    sha = lambda p: hashlib.sha256(p.read_bytes()).hexdigest()
    record = dict(status='local_noise_ratio_and_chart_coverage_checks_passed',
                  local_tag_graph_checks=tags, sharp_noise_channel_checks=sharp,
                  original_route_footprint_checks=geometry,
                  dependent_coordinate_coverage_checks=coverage, haar_chart_checks=haar,
                  source_sha256={p:sha(ROOT/p) for p in local},
                  upstream_source_sha256={p:sha(PIN/p) for p in upstream},
                  original_kernel_local_input_ratio_with_all_tags_analytic=True,
                  bare_posterior_single_free_link_oscillation_analytic=True,
                  bare_finite_block_conditional_poincare_analytic=True,
                  fixed_product_chart_probability_decays_with_volume_analytic=True,
                  single_return_chart_cost_grows_with_volume_analytic=True,
                  independence_of_original_posterior_claimed=False,
                  retained_input_local_oscillation_proved=False,
                  volume_uniform_approximate_tensorization_proved=False,
                  full_conditional_poincare_proved=False,
                  rare_chart_implies_no_mass_gap=False,
                  common_physical_heat_gap_proved=False,
                  new_statements_lean_verified=False, mass_gap_proved=False)
    (ROOT/'data/yang_mills_chart_coverage_diagnostic.json').write_text(json.dumps(record,indent=2)+'\n')
    print(json.dumps(dict(status=record['status'], tag_cases=len(tags), sharp_cases=len(sharp),
                          geometry_cases=len(geometry), dependent_cases=len(coverage),
                          haar_cases=len(haar), mass_gap_proved=False)))


if __name__ == '__main__':
    main()
