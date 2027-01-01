#!/usr/bin/env python3
"""Check tag-component reductions and constants of the large-patch bound.

The finite tag graphs are comparison kernels, not evaluated original frame
selections. Haar quadrature and geometry checks do not sample a Wilson law.
Actual-law statements and all remaining hypotheses are given in the README.
"""
import hashlib
import itertools
import json
import math
from pathlib import Path

import numpy as np
from numpy.polynomial.legendre import leggauss
from scipy.special import logsumexp

from probe_yang_mills_covariant_noise import face_value
from probe_yang_mills_linearized_blocking import qexp, qinv, qmul

ROOT = Path(__file__).resolve().parents[1]
PIN = ROOT/'tmp/ym-20261028-upstream/submissions/openai-20261028/submission'


def bits(n):
    return (np.arange(2**n)[:, None] >> np.arange(n)[None, :]) & 1


def components(active, edges):
    remaining, result = set(active), []
    while remaining:
        reached, frontier = set(), [min(remaining)]
        while frontier:
            x = frontier.pop()
            if x not in remaining:
                continue
            remaining.remove(x)
            reached.add(x)
            frontier += [v if u == x else u for u, v in edges
                         if (u == x and v in remaining) or (v == x and u in remaining)]
        result.append(sorted(reached))
    return result


def tag_graph_checks():
    rng = np.random.default_rng(2026111475)
    n = 8
    edges = [(i, (i+1) % n) for i in range(n)]
    left, right = np.array(edges).T
    full = bits(2*n)
    site, bond = full[:, :n], full[:, n:]
    frame = bits(n)
    rows = []
    patterns = [[], [0, 1], [0, 1, 4, 5], list(range(n))]
    for alpha, active in itertools.product([.1, 1., 4.], patterns):
        blocks = components(active, edges)
        label = {x:c for c, block in enumerate(blocks) for x in block}
        edge_label = [label.get(u, label.get(v, -1)) for u, v in edges]
        sw = rng.dirichlet(np.ones(2), size=n)
        for x in range(n):
            if x not in active:
                sw[x] = [.5, .5]
        if active:
            sw[active[0]] = [1., 0.]
        raw_mass = rng.dirichlet(np.ones(2), size=(n, 2, 2))
        raw_mass[0, 0, 0] = [0., 1.]
        raw_pred = qexp(rng.normal(size=(n, 2, 2, 2, 3)))
        mass, pred = raw_mass.copy(), raw_pred.copy()
        for e, (u, v) in enumerate(edges):
            for a, b in itertools.product(range(2), repeat=2):
                aa, bb = a if u in active else 0, b if v in active else 0
                mass[e, a, b], pred[e, a, b] = raw_mass[e, aa, bb], raw_pred[e, aa, bb]
        observed = qexp(rng.normal(size=(n, 3)))
        relative = qmul(observed[:, None, None, None, :], qinv(pred))
        noise = np.exp(alpha*relative[..., 0])
        scalar_score = -alpha*relative[..., 1]
        psi = (mass*noise).sum(axis=3)
        bond_mean = (mass*noise*scalar_score).sum(axis=3)/psi

        # Enumerate all 2^(8+8) original site and bond tags, retaining zero masses.
        eb = np.arange(n)[None, :]
        with np.errstate(divide='ignore'):
            full_log = np.log(sw[eb, site]).sum(axis=1)
            full_log += np.log(mass[eb, site[:, left], site[:, right], bond]).sum(axis=1)
        full_log += np.log(noise[eb, site[:, left], site[:, right], bond]).sum(axis=1)
        log_partition = float(logsumexp(full_log))
        posterior = np.exp(full_log-log_partition)
        score = scalar_score[eb, site[:, left], site[:, right], bond]
        mean = posterior@score
        centered_score = score-mean
        cov = centered_score.T@(posterior[:, None]*centered_score)

        # Independent bond-first reduction and component partition functions.
        with np.errstate(divide='ignore'):
            frame_log = np.log(sw[eb, frame]).sum(axis=1)
        frame_log += np.log(psi[eb, frame[:, left], frame[:, right]]).sum(axis=1)
        reduced_log_partition = float(logsumexp(frame_log))
        frame_posterior = np.exp(frame_log-reduced_log_partition)
        reduced_scores = bond_mean[eb, frame[:, left], frame[:, right]]
        reduced_mean = frame_posterior@reduced_scores
        centered_reduced = reduced_scores-reduced_mean
        reduced_cov = centered_reduced.T@(frame_posterior[:, None]*centered_reduced)
        factored_log = sum(math.log(psi[e, 0, 0]) for e in range(n) if edge_label[e] < 0)
        for c, block in enumerate(blocks):
            configurations = np.zeros((2**len(block), n), dtype=int)
            configurations[:, block] = bits(len(block))
            with np.errstate(divide='ignore'):
                log_values = np.log(sw[np.array(block)[None, :], configurations[:, block]]).sum(axis=1)
            for e, (u, v) in enumerate(edges):
                if edge_label[e] == c:
                    log_values += np.log(psi[e, configurations[:, u], configurations[:, v]])
            factored_log += float(logsumexp(log_values))
        off_diagonal = ~np.eye(n, dtype=bool)
        cross_components = np.array([[e != f and (edge_label[e] < 0
                                        or edge_label[e] != edge_label[f])
                                      for f in range(n)] for e in range(n)])
        factor_error = max(abs(log_partition-reduced_log_partition), abs(log_partition-factored_log))
        covariance_error = float(np.max(np.abs(cov-reduced_cov)[off_diagonal]))
        independent_error = float(np.max(np.abs(cov)[cross_components], initial=0))
        assert factor_error < 2e-14
        assert covariance_error < 1e-12 and independent_error < 1e-12, (
            alpha, active, covariance_error, independent_error)

        def conditional_prob(x, outside):
            values = sw[x].copy()
            for e, (u, v) in enumerate(edges):
                if u == x:
                    values *= psi[e, :, outside[v]]
                elif v == x:
                    values *= psi[e, outside[u], :]
            return values/values.sum()

        worst_influence = 0.
        for x, y in [(x, y) for u, v in edges for x, y in [(u, v), (v, u)]
                     if x in active and y in active]:
            other = [z for z in range(n) if z not in [x, y]]
            for assignment in bits(len(other)):
                exterior = np.zeros(n, dtype=int)
                exterior[other] = assignment
                exterior[y] = 0
                p0 = conditional_prob(x, exterior)
                exterior[y] = 1
                p1 = conditional_prob(x, exterior)
                worst_influence = max(worst_influence, float(np.abs(p1-p0).sum()/2))
        assert worst_influence <= math.tanh(alpha)+2e-15
        weighted_row, sufficient_row_bound = None, None
        s = .05
        if 8*math.exp(s)*math.tanh(alpha) < 1:
            distances = np.abs(np.arange(n)[:, None]-np.arange(n)[None, :])
            distances = np.minimum(distances, n-distances)
            weighted_row = float(np.max((np.exp(s*distances)*np.abs(cov)*off_diagonal).sum(axis=1)))
            sufficient_row_bound = 16*alpha**2*math.exp(s)/(1-8*math.exp(s)*math.tanh(alpha))
            assert weighted_row <= sufficient_row_bound+1e-13
        rows.append(dict(alpha=alpha, active_sites=active, component_count=len(blocks),
                         tag_assignments=2**(2*n), all_zero_masses_retained=True,
                         component_log_partition_error=factor_error,
                         off_diagonal_total_covariance_error=covariance_error,
                         disconnected_component_covariance_error=independent_error,
                         maximum_site_influence=worst_influence,
                         influence_upper_bound=math.tanh(alpha), weighted_score_row=weighted_row,
                         sufficient_four_dimensional_row_bound=sufficient_row_bound,
                         actual_original_frame_selection=False))
    return rows


def route_identity_checks():
    rng = np.random.default_rng(2026111476)
    rows = []
    for trial in range(96):
        links = qexp(rng.normal(size=(4, 3)))
        hu, hv = qexp(rng.normal(size=(2, 3)))
        a, b, c, d = links
        transport1 = qmul(qmul(hu, qmul(a, b)), qinv(hv))
        transport2 = qmul(qmul(hu, qmul(d, c)), qinv(hv))
        difference = qmul(transport1, qinv(transport2))
        holonomy = face_value(links)
        conjugate = qmul(qmul(hu, holonomy), qinv(hu))
        chord = lambda q: float(np.linalg.norm(q-np.eye(4)[0]))
        error = float(np.max(np.abs(difference-conjugate)))
        assert error < 3e-15
        assert chord(holonomy) <= chord(transport1)+chord(transport2)+1e-15
        rows.append(dict(trial=trial, conjugate_identity_error=error,
                         plaquette_chord=chord(holonomy),
                         sum_of_route_chords=chord(transport1)+chord(transport2),
                         random_frames_are_selected_minimizers=False))
    return rows


def disjoint_patch_checks():
    rows = []
    for radius in [1, 2, 3, 4, 5]:
        edges = set()
        for base in itertools.product(range(-radius, radius, 2), repeat=4):
            plus0, plus1 = list(base), list(base)
            plus0[0] += 1
            plus1[1] += 1
            face_edges = {(base, 0), (tuple(plus0), 1), (tuple(plus1), 0), (base, 1)}
            assert not edges.intersection(face_edges)
            edges.update(face_edges)
            for point, axis in face_edges:
                endpoint = list(point)
                endpoint[axis] += 1
                assert all(-radius <= x <= radius for x in point+tuple(endpoint))
        assert len(edges) == 4*radius**4
        rows.append(dict(radius=radius, selected_plaquettes=radius**4,
                         distinct_fine_edges=len(edges), edge_disjoint=True,
                         full_original_patch_evaluated=False))
    return rows


def patch_envelope_checks():
    rows = []
    for length, depth in itertools.product([3, 5, 31, 101], [4, 8, 16]):
        radius = (depth+3)*length
        envelope = 2*radius+2*length+2
        grid_origins = list(range(-envelope//length-2, envelope//length+3))
        count = sum(abs(length*x) <= envelope for x in grid_origins)
        actual_envelope_count = 4*count**4
        universal = 4*(4*depth+23)**4
        assert actual_envelope_count <= universal
        rows.append(dict(length=length, depth=depth, envelope_fine_radius=envelope,
                         envelope_coarse_edge_count=actual_envelope_count,
                         universal_coarse_edge_count=universal,
                         full_original_routes_enumerated=False))
    return rows


def posterior_branch_bounds():
    x, w = leggauss(128)
    rows = []
    for beta, gamma, depth in itertools.product([.25, 1., 2.], [1/168, .5], [4, 8]):
        theta = 2*math.asin(gamma)
        haar_tail = 1-(theta-math.sin(theta)*math.cos(theta))/math.pi
        quadrature_theta = theta+(x+1)*(math.pi-theta)/2
        tail_quad = float((math.pi-theta)/math.pi*(w@np.sin(quadrature_theta)**2))
        assert abs(tail_quad-haar_tail) < 8e-15
        eta = math.exp(-12*beta)*haar_tail
        log_good = math.log1p(-eta)
        k_patch = 4*(4*depth+23)**4
        alpha = beta  # kappa=1 comparison of explicit bound constants.
        cutoff = ((2*alpha*k_patch+math.log(10))/(-log_good))**.25/(depth+3)
        length = max(3, math.ceil(cutoff))
        length += 1-length % 2
        log_upper = min(0., 2*alpha*k_patch+((depth+3)*length)**4*log_good)
        assert log_upper <= -math.log(10)+1e-7
        rows.append(dict(beta=beta, gamma=gamma, depth=depth, kappa=1.,
                         haar_violation_probability=haar_tail, haar_tail_quadrature=tail_quad,
                         one_link_violation_lower_bound=eta, patch_noise_edge_bound=k_patch,
                         sufficient_odd_block_factor=length,
                         minimizing_branch_log_probability_upper=log_upper,
                         # Retain a conservative bound; 1-exp(log_upper) may round
                         # to one, which is not the exact finite-volume probability.
                         fallback_probability_lower=.9,
                         actual_wilson_measure_sampled=False,
                         selected_calendar_claimed_to_use_geometry=False))
    return rows


def main():
    groups = dict(tag_graph_checks=tag_graph_checks(), route_identity_checks=route_identity_checks(),
                  disjoint_patch_checks=disjoint_patch_checks(),
                  patch_envelope_checks=patch_envelope_checks(),
                  posterior_branch_bound_checks=posterior_branch_bounds())
    local = ['scripts/probe_yang_mills_tag_clusters.py',
             'scripts/probe_yang_mills_covariant_noise.py',
             'scripts/probe_yang_mills_linearized_blocking.py']
    upstream = ['YM/RG/Block.lean', 'YM/RG/Patch.lean', 'YM/RG/Measurable.lean',
                'YM/Gauge/MatrixGroup.lean', 'YM/Branch/Uniform.lean']
    sha = lambda p: hashlib.sha256(p.read_bytes()).hexdigest()
    record = dict(status='tag_component_and_large_patch_comparison_checks_passed', **groups,
                  source_sha256={p:sha(ROOT/p) for p in local},
                  upstream_source_sha256={p:sha(PIN/p) for p in upstream},
                  original_tag_component_factorization_analytic=True,
                  original_conditional_tag_covariance_decomposition_analytic=True,
                  original_small_noise_tag_covariance_row_bound_analytic=True,
                  whole_patch_original_kernel_density_ratio_analytic=True,
                  bare_posterior_minimizing_branch_rarity_at_large_L_analytic=True,
                  posterior_fallback_path_bound_established=False,
                  fine_field_residual_covariance_bound_established=False,
                  selected_calendar_has_dense_fallback_proved=False,
                  retained_input_large_patch_rarity_proved=False,
                  physical_heat_gap_proved=False,
                  new_statements_lean_verified=False, mass_gap_proved=False)
    (ROOT/'data/yang_mills_tag_clusters_diagnostic.json').write_text(json.dumps(record,indent=2)+'\n')
    print(json.dumps(dict(status=record['status'], cases={k:len(v) for k,v in groups.items()},
                          maximum_component_log_partition_error=max(
                              row['component_log_partition_error'] for row in groups['tag_graph_checks']),
                          maximum_disconnected_covariance_error=max(
                              row['disconnected_component_covariance_error'] for row in groups['tag_graph_checks']),
                          mass_gap_proved=False)))


if __name__ == '__main__':
    main()
