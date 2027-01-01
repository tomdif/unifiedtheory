#!/usr/bin/env python3
"""Exact geometry and jets for a Wilson block-decimation obstruction.

No Wilson low eigenstate, marginal sampling, or physical gap is computed.
"""
from collections import Counter, defaultdict
from fractions import Fraction
import hashlib
import json
import math
from pathlib import Path

import mpmath as mp
import numpy as np
from scipy.special import ive

from probe_yang_mills_covariant_noise import face_value, geometry
from probe_yang_mills_flat_residual import curl_matrix_apply
from probe_yang_mills_linearized_blocking import qexp, qinv, qmul
from probe_yang_mills_neutral_alignment import staple_parts
from probe_yang_mills_nonflat_hessian import inv, jet, mul
from probe_yang_mills_transport_stress import gradient


def partition(side, block):
    sites, edges, faces, roots = geometry(side)
    retained = np.zeros(len(edges), dtype=bool)
    shielded = np.zeros(len(edges), dtype=bool)
    labels = {}
    for (x, direction), e in edges.items():
        transverse = sum(x[nu] % block == 0 for nu in range(4) if nu != direction)
        retained[e] = transverse >= 1
        shielded[e] = transverse >= 2
        if not retained[e]:
            labels[e] = tuple(value//block for value in x)
    active_counts = Counter()
    dependencies = defaultdict(set)
    fully_retained = []
    face_blocks = []
    for face in faces:
        touched = {labels[int(e)] for e in face if not retained[e]}
        assert len(touched) <= 1
        face_blocks.append(touched)
        if touched:
            selected = next(iter(touched))
            active_counts[selected] += 1
            dependencies[selected].update(int(e) for e in face if retained[e])
            fully_retained.append(False)
        else:
            fully_retained.append(True)
    fully_retained = np.array(fully_retained)
    assert all(v == 4*block*(block-1)**3 for v in Counter(labels.values()).values())
    assert all(v == 6*block*block*(block-1)**2 for v in active_counts.values())
    assert all(len(v) == 24*block*(block-1)**2 for v in dependencies.values())
    assert len(active_counts) == (side//block)**4
    assert np.all(fully_retained[np.any(shielded[faces], axis=1)])
    # A retained score link meets at most two active blocks. Shielded links
    # meet none, so the exact integrated normalizers cannot depend on them.
    reverse = defaultdict(set)
    for label, links in dependencies.items():
        for e in links:
            reverse[e].add(label)
    assert all(len(value) == 2 for value in reverse.values())
    assert not any(shielded[e] for e in reverse)
    row = dict(side=side, block_side=block, links=len(edges),
               retained_links=int(retained.sum()), shielded_links=int(shielded.sum()),
               blocks=len(active_counts), interior_links_per_block=4*block*(block-1)**3,
               active_faces_per_block=6*block*block*(block-1)**2,
               boundary_score_links_per_block=24*block*(block-1)**2,
               fully_retained_faces=int(fully_retained.sum()),
               all_conditional_blocks_disjoint=True)
    return row, (sites, edges, faces, roots, retained, shielded, labels, fully_retained)


def second_action(field, tangent, faces):
    local = [jet(field[faces[:, i]], tangent[faces[:, i]]) for i in range(4)]
    value = mul(mul(mul(local[0], local[1]), inv(local[2])), inv(local[3]))
    return float(np.sum(value[2][:, 0]))


def geometric_curvature_checks():
    partitions, transverse, near = [], [], []
    for side, block in [(4, 2), (6, 3), (8, 2), (8, 4)]:
        row, data = partition(side, block)
        partitions.append(row)
        sites, edges, faces, roots, retained, shielded, labels, fully_retained = data
        center = np.zeros((len(edges), 4))
        a = np.zeros((len(edges), 3))
        plane_faces = []
        site_index = {site:i for i, site in enumerate(sites)}
        divergence = np.zeros((len(sites), 3))
        for (x, mu), e in edges.items():
            center[e, 0] = (-1)**sum(x[:mu])
            if x[2] == x[3] == 0 and mu in [0, 1]:
                a[e, 0] = (-1)**(x[0]+x[1])*(1 if mu == 0 else -1)
                assert shielded[e]
        a /= np.linalg.norm(a)
        for (x, mu), e in edges.items():
            target = list(x)
            target[mu] = (target[mu]+1) % side
            divergence[site_index[x]] += a[e]
            divergence[site_index[tuple(target)]] -= a[e]
        assert np.linalg.norm(divergence) < 1e-13
        # geometry lists (0,1) first among the six planes at each site.
        for j, root in enumerate(roots):
            if j % 6 == 0 and root[2] == root[3] == 0:
                plane_faces.append(j)
        plane_faces = faces[np.array(plane_faces)]
        assert len(plane_faces) == side*side
        assert np.all(fully_retained[np.any(np.linalg.norm(a[faces], axis=2) > 0, axis=1)])
        _, all_curl = curl_matrix_apply(a, faces)
        _, plane_curl = curl_matrix_apply(a, plane_faces)
        total = float(np.sum(all_curl*all_curl))
        planar = float(np.sum(plane_curl*plane_curl))
        assert abs(total-12) < 2e-12 and abs(planar-8) < 2e-12
        marginal_hessian = second_action(center, a, faces[fully_retained])
        assert abs(marginal_hessian-12) < 3e-12
        single = np.zeros_like(a)
        e = edges[(0, 0, 0, 0), 0]
        single[e, 0] = 1
        single_hessian = second_action(center, single, faces[fully_retained])
        assert abs(single_hessian-6) < 1e-12
        transverse.append(dict(side=side, block_side=block, unit_tangent=True,
                               gauge_divergence=float(np.linalg.norm(divergence)),
                               full_curl=total, plane_curl=planar,
                               exact_marginal_Hessian_over_beta=marginal_hessian,
                               shielded_link_Hessian_over_beta=single_hessian))
        if side == 6:
            for epsilon in [.1, .01, .001]:
                field = qmul(qexp(epsilon*a), center)
                ambient = gradient(field, plane_faces)
                norm = np.linalg.norm(ambient)
                assert norm > 0
                tangent = qmul(ambient/norm, qinv(field))[:, 1:]
                assert np.max(abs(tangent[~shielded])) < 1e-14
                value = second_action(field, tangent, faces[fully_retained])
                t = epsilon/math.sqrt(2*side*side)
                finite_exact = 8*math.cos(4*t)+4*math.cos(t)
                gradient_exact = 2*math.sqrt(2*side*side)*math.sin(4*t)
                assert abs(value-finite_exact) < 3e-12
                assert abs(norm-gradient_exact) < 2e-13
                # 1-cos u <= u^2/2 gives this coefficient, not an
                # arbitrary numerical tolerance on an unspecified O term.
                assert abs(value-12) <= 33*epsilon**2/side**2+3e-12
                near.append(dict(side=side, block_side=block, displacement=epsilon,
                                 observable='sum of plaquettes in retained plane',
                                 exact_low_eigenstate=False, marginal_Hessian_over_beta=value,
                                 finite_displacement_exact=finite_exact,
                                 finite_formula_error=abs(value-finite_exact),
                                 limiting_value=12, gradient_norm_over_displacement=norm/epsilon))
    return partitions, transverse, near


def generated_interaction_checks():
    _, data = partition(6, 3)
    _, edges, faces, _, retained, _, labels, _ = data
    e = edges[(1, 1, 1, 3), 0]
    f = edges[(1, 1, 1, 4), 0]
    g = edges[(1, 1, 1, 2), 0]
    assert retained[e] and not retained[f] and not retained[g]
    assert labels[f] != labels[g]
    assert not np.any(np.any(faces == f, axis=1) & np.any(faces == g, axis=1))
    touching = faces[np.any(faces == e, axis=1)]
    assert len(touching) == 6
    identity = np.zeros((len(edges), 4))
    identity[:, 0] = 1
    for first, second in [(.2, -.3), (.7, .1), (-.4, .5)]:
        field = identity.copy()
        field[f] = qexp(np.array([first, 0., 0.]))
        field[g] = qexp(np.array([second, 0., 0.]))
        actual = staple_parts(field, touching, e).sum(axis=0)
        predicted = 4*np.array([1., 0, 0, 0])+field[f]+field[g]
        assert np.max(abs(actual-predicted)) < 2e-15
    mp.mp.dps = 55
    rows = []
    for raw_beta in ['0.01', '.1', '1', '4', '32', '256']:
        beta = mp.mpf(raw_beta)
        def log_factor(a, b):
            real = 4+mp.cos(a)+mp.cos(b)
            imag = mp.sin(a)+mp.sin(b)
            k = beta*mp.sqrt(real*real+imag*imag)
            return mp.log(2*mp.besseli(1, k)/k)
        actual = mp.diff(log_factor, (mp.mpf(0), mp.mpf(0)), (1, 1))
        mean = mp.besseli(2, 6*beta)/mp.besseli(1, 6*beta)
        expected = beta*mean/6
        assert abs(actual-expected) < mp.mpf('1e-45')
        assert expected > 0
        rows.append(dict(beta=raw_beta, mixed_log_Hessian=mp.nstr(actual, 25),
                         exact_formula='beta m(6beta)/6',
                         ratio_to_beta=mp.nstr(actual/beta, 25),
                         identity_error=mp.nstr(abs(actual-expected), 4)))
    return dict(link_indices=[e, f, g], interior_blocks=[labels[f], labels[g]],
                full_six_staple_identity_verified=True,
                no_unintegrated_face_contains_both_interior_links=True,
                samples=rows)


def constants_and_sources():
    assert 2*6**2 == 72
    assert Fraction(1, 3)*3 == 1
    assert 2-Fraction(12, 6) == 0
    root = Path(__file__).resolve().parents[1]
    source = root/'tmp/ym-2d-lsi-2610.35286/main.tex'
    content = source.read_text()
    for key in ['eq:blockconvolution', 'lem:HessHbar', 'eq:conditionalLSI', 'eq:gradientCE']:
        assert key in content
    return dict(block_Poincare_constant='exp(12 beta m^2(m-1)^2)/3',
                lifting_constant='max(2 Kbar, K_m(1+72 Kbar beta^2 b_m))',
                source='https://arxiv.org/abs/2610.35286v1',
                source_tex_sha256=hashlib.sha256(source.read_bytes()).hexdigest(),
                source_theorem_dimension=2,
                four_dimensional_marginal_gap_proved=False)


def main():
    partitions, transverse, near = geometric_curvature_checks()
    result = dict(status='PASS', physical_mass_gap_proved=False,
                  marginal_small_Hessian_criterion_disproved_for_this_scheme=True,
                  all_block_decimation_schemes_disproved=False,
                  constants=constants_and_sources(), partitions=partitions,
                  transverse=transverse, invariant_gradient_limit=near,
                  generated_interaction=generated_interaction_checks())
    destination = Path(__file__).resolve().parents[1]/'tmp/ym-boundary-skeleton-diagnostic.json'
    destination.write_text(json.dumps(result, indent=2)+'\n')
    print(json.dumps(dict(status='PASS', diagnostic=str(destination),
                          partition_cases=len(partitions),
                          largest_lattice_links=max(row['links'] for row in partitions),
                          exact_horizontal_marginal_Hessian='12 beta',
                          generated_coupling_cases=len(result['generated_interaction']['samples']),
                          physical_mass_gap_proved=False), indent=2))


if __name__ == '__main__':
    main()
