#!/usr/bin/env python3
"""Check neighboring-update bounds and the uniform pairwise limitation.

Finite-beta conditional convergence is proved analytically in the note.
No Gaussian replacement for the unconditioned Wilson law is made here.
"""
import itertools
import json
import math

import numpy as np
import sympy as s
from scipy.linalg import eigh
from scipy.optimize import brentq

from probe_yang_mills_action_lyapunov import action_data
from probe_yang_mills_covariant_noise import face_value, geometry
from probe_yang_mills_linearized_blocking import qexp, qinv, qmul


def operator_lemma_checks():
    rng = np.random.default_rng(2026111504)
    rows, sharp = [], []
    for dimension in [3, 5, 8]:
        for trial in range(8):
            rotation, _ = np.linalg.qr(rng.normal(size=(dimension, dimension)))
            a = (rotation*rng.uniform(.03, 1., dimension))@rotation.T
            rank = dimension//2
            q = np.diag([0.]*rank+[1.]*(dimension-rank))
            b, c = a[:rank, :rank], a[rank:, :rank]
            values, vectors = np.linalg.eigh(b)
            inverse_sqrt = (vectors/np.sqrt(values))@vectors.T
            epsilon = float(np.linalg.norm(c@inverse_sqrt, ord=2)**2)
            factor = min(1., math.sqrt(epsilon))
            certificate = a@q+q@a+factor*(a+q)
            lowest = float(np.linalg.eigvalsh(certificate)[0])
            assert lowest >= -1e-13
            rows.append(dict(dimension=dimension, trial=trial, epsilon=epsilon,
                             certified_factor=factor, minimum_certificate_eigenvalue=lowest))
    for epsilon in [.01, .2, .8, .99]:
        v = np.array([math.sqrt(1-epsilon), math.sqrt(epsilon)])
        a, q = np.outer(v, v), np.diag([0., 1.])
        actual = float(eigh(a@q+q@a, a+q, eigvals_only=True)[0])
        assert abs(actual+math.sqrt(epsilon)) < 2e-14
        sharp.append(dict(epsilon=epsilon, best_anticommutator_factor=-actual,
                          predicted_factor=math.sqrt(epsilon)))
    return dict(positive_contraction_cases=rows, sharp_projection_examples=sharp)


def shifted(x, mu, amount, n):
    y = list(x)
    y[mu] = (y[mu]+amount) % n
    return tuple(y)


def block_pair(n, diagonal=False):
    sites, edges, faces, _ = geometry(n)
    x = (0, 0, 0, 0)
    y = (1, n-1, 0, 0) if diagonal else (1, 0, 0, 0)
    out_x, out_y = [edges[x, mu] for mu in range(4)], [edges[y, mu] for mu in range(4)]
    updated = out_x+out_y
    incidence = np.zeros((len(faces), 8), dtype=int)
    for slot, sign in enumerate([1, 1, -1, -1]):
        for j, e in enumerate(updated):
            incidence[faces[:, slot] == e, j] = sign
    hessian = incidence.T@incidence
    counts = (incidence != 0).sum(axis=1)
    singleton_counts = np.abs(incidence[counts == 1]).sum(axis=0)
    assert np.min(singleton_counts) >= 2
    loops = []
    for z in [x, y]:
        block_loops = []
        for mu in range(4):
            for nu in range(4):
                if nu == mu:
                    continue
                base = shifted(z, nu, -1, n)
                upper = shifted(base, mu, 1, n)
                return_edges = [edges[upper, nu], edges[base, mu], edges[base, nu]]
                if not set(return_edges) & set(updated):
                    block_loops.append([(edges[z, mu], 1), (return_edges[0], -1),
                                        (return_edges[1], -1), (return_edges[2], 1)])
                    break
            else:
                raise AssertionError('No exterior plaquette return path')
        loops.append(block_loops)
    return dict(side=n, sites=sites, edges=edges, faces=faces, x=x, y=y,
                outgoing_x=out_x, outgoing_y=out_y, updated=updated,
                hessian=hessian, singleton_counts=singleton_counts, loops=loops)


def interaction_geometry_checks():
    rows = []
    for n in [4, 5, 6]:
        sites, edges, faces, _ = geometry(n)
        x = (0, 0, 0, 0)
        out_x = [edges[x, mu] for mu in range(4)]
        touching = faces[np.any(np.isin(faces, out_x), axis=1)]
        k = np.zeros(len(edges), dtype=int)
        np.add.at(k, touching.ravel(), 1)
        counts = {3: 0, 12: 0, 1: 0}
        partners = []
        for y in sites:
            if y == x:
                continue
            out_y = [edges[y, mu] for mu in range(4)]
            r_xy = int(np.sum(k[out_y]**2))
            if not r_xy:
                continue
            y_touch = faces[np.any(np.isin(faces, out_y), axis=1)]
            ky = np.zeros(len(edges), dtype=int)
            np.add.at(ky, y_touch.ravel(), 1)
            r_yx = int(np.sum(ky[out_x]**2))
            assert (r_xy, r_yx) in [(3, 12), (12, 3), (1, 1)]
            counts[r_xy] += 1
            partners.append(dict(vertex=y, R_xy=r_xy, R_yx=r_yx))
        assert counts == {3: 4, 12: 4, 1: 12}
        rows.append(dict(side=n, interaction_count=len(partners), directed_counts=counts,
                         sum_R_xy=sum(p['R_xy'] for p in partners)))
    return rows


def gaussian_and_hessian_checks():
    rng = np.random.default_rng(2026111505)
    rows = []
    d = 7*s.eye(4)-s.ones(4)
    for diagonal in [False, True]:
        b = s.zeros(4)
        if diagonal:
            b[0, 1] = -1
            lx, ly = s.Matrix([1, 0, 0, 0]), s.Matrix([0, 1, 0, 0])
            target = s.Rational(16, 441)
        else:
            for j in range(1, 4):
                b[0, j], b[j, j] = 1, -1
            lx, ly = s.Matrix([-3, 1, 1, 1]), s.Matrix([0, 1, 1, 1])
            target = s.Rational(8, 49)
        h = d.row_join(b).col_join(b.T.row_join(d))
        covariance = h.inv()
        vx = (lx.T*covariance[:4, :4]*lx)[0]
        vy = (ly.T*covariance[4:, 4:]*ly)[0]
        cross = (lx.T*covariance[:4, 4:]*ly)[0]
        correlation_square = s.factor(cross**2/(vx*vy))
        assert correlation_square == target
        # Three independent colors: Wick gives covariance6*c^2, variances6*v^2.
        gi_covariance = 6*cross**2
        gi_variance_x, gi_variance_y = 6*vx**2, 6*vy**2
        gi_correlation_square = s.factor(gi_covariance**2/(gi_variance_x*gi_variance_y))
        assert gi_correlation_square == target**2
        precision_eigenvalues = (d.inv()*b*d.inv()*b.T).eigenvals()
        minimum_singletons, jet_errors, expansion_rows = [], [], []
        for n in [4, 6]:
            data = block_pair(n, diagonal)
            assert s.Matrix(data['hessian']) == h
            minimum_singletons.append(int(np.min(data['singleton_counts'])))
            if n != 4:
                continue
            field = np.tile([1., 0., 0., 0.], (len(data['edges']), 1))
            for trial in range(8):
                local = rng.normal(size=(8, 3))
                local /= np.linalg.norm(local)
                tangent = np.zeros((len(field), 3))
                tangent[data['updated']] = local
                direct = action_data(field, data['faces'], tangent)['second_variation']
                exact = float(np.sum(local*(data['hessian']@local)))
                assert abs(direct-exact) < 5e-14
                jet_errors.append(abs(direct-exact))
                if trial == 0:
                    for t in [.04, .02, .01, .005]:
                        moved = qexp(t*tangent)
                        action = float(np.sum(1-face_value(moved[data['faces']])[:, 0]))
                        remainder = action/t**2-exact/2
                        assert abs(remainder) < 5*t
                        expansion_rows.append(dict(t=t, scaled_action=action/t**2,
                                                   Gaussian_quadratic=exact/2, remainder=remainder))
        rows.append(dict(pair_type='diagonal' if diagonal else 'nearest',
                         precision_matrix=[list(map(int, h.row(i))) for i in range(8)],
                         variance_X=str(vx), variance_Y=str(vy), covariance_XY=str(cross),
                         GI_quadratic_correlation=str(correlation_square),
                         squared_canonical_correlations={str(k): v for k, v in precision_eigenvalues.items()},
                         minimum_single_target_faces=minimum_singletons,
                         jet_cases=len(jet_errors), maximum_jet_error=max(jet_errors),
                         actual_Wilson_action_expansion=expansion_rows))
    return rows


def loop_value(field, word):
    value = np.array([1., 0., 0., 0.])
    for e, sign in word:
        value = qmul(value, field[e] if sign == 1 else qinv(field[e]))
    return value


def gauge_invariant_witness_checks():
    rng = np.random.default_rng(2026111506)
    rows = []
    for diagonal in [False, True]:
        data = block_pair(4, diagonal)
        lx, ly = ([1, 0, 0, 0], [0, 1, 0, 0]) if diagonal else ([-3, 1, 1, 1], [0, 1, 1, 1])
        for trial in range(4):
            field = np.tile([1., 0., 0., 0.], (len(data['edges']), 1))
            field[data['updated']] = qexp(rng.normal(size=(8, 3)))
            before = []
            for words, coefficients, links in zip(data['loops'], [lx, ly],
                                                   [data['outgoing_x'], data['outgoing_y']]):
                values = np.array([loop_value(field, word) for word in words])
                assert np.max(abs(values-field[links])) < 1e-15
                vector = np.asarray(coefficients)@values[:, 1:]
                before.append(float(vector@vector))
            gauge = {x: qexp(rng.normal(size=3)) for x in data['sites']}
            transformed = field.copy()
            for (x, mu), e in data['edges'].items():
                target = shifted(x, mu, 1, 4)
                transformed[e] = qmul(qmul(gauge[x], field[e]), qinv(gauge[target]))
            after = []
            for words, coefficients in zip(data['loops'], [lx, ly]):
                values = np.array([loop_value(transformed, word) for word in words])
                vector = np.asarray(coefficients)@values[:, 1:]
                after.append(float(vector@vector))
            error = max(abs(np.array(before)-np.array(after)))
            assert error < 2e-13
            rows.append(dict(pair_type='diagonal' if diagonal else 'nearest', trial=trial,
                             GI_witness_before=before, GI_witness_after=after, error=float(error)))
    return rows


def main():
    row_sum = 8*s.Rational(8, 49)+12*s.Rational(16, 441)
    assert row_sum == s.Rational(256, 147) and row_sum > 1
    small_beta = brentq(lambda b: .5*math.exp(-36*b)-(24+16*math.sqrt(3))*b, 0, .02)
    print(json.dumps(dict(status='passed', positive_operator_lemma=operator_lemma_checks(),
                         actual_block_geometry=interaction_geometry_checks(),
                         exact_Gaussian_Wilson_limit=gaussian_and_hessian_checks(),
                         genuine_GI_witnesses=gauge_invariant_witness_checks(),
                         uniform_heatbath_pair_row_limit=str(row_sum),
                         new_star_pair_estimate_positive_below=small_beta,
                         improves_existing_strong_coupling_range=False,
                         finite_beta_pair_limit_proved_analytically=True,
                         explicit_beta_onset_for_pair_obstruction_certified=False,
                         rotation_kernel_identified_with_full_heatbath=False,
                         physical_mass_gap_proved=False, physical_gaplessness_proved=False,
                         actual_low_energy_witness_constructed=False, lean_verified=False), indent=2))


if __name__ == '__main__':
    main()
