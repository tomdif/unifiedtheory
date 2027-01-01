#!/usr/bin/env python3
"""Check mixed-link Ward coercivity and Wilson off-diagonal Hessians.

Uses independent quaternion jets for a gauge-invariant observable and
the actual full-lattice action. The global inequalities are proved in
the companion note; these checks do not establish a continuum gap.
"""
import itertools
import json
import math
from fractions import Fraction

import numpy as np

from probe_yang_mills_action_lyapunov import action_data
from probe_yang_mills_covariant_noise import adjoint, geometry
from probe_yang_mills_finite_block import differential_identities
from probe_yang_mills_gauge_hessian_coercivity import (
    cross_matrix, face, make_observable, qjet_mul, shifted)
from probe_yang_mills_linearized_blocking import qexp, qinv, qmul


def skew(matrix):
    return (matrix-matrix.T)/2


def action_jet(field, faces, supported):
    dim = 3*len(supported)
    zero1 = np.zeros((dim, 4))
    zero2 = np.zeros((dim, dim, 4))
    jets = {}
    for local, edge in enumerate(supported):
        first, second = zero1.copy(), zero2.copy()
        for axis in range(3):
            k = 3*local+axis
            first[k] = qmul(np.eye(4)[axis+1], field[edge])
            second[k, k] = -field[edge]
        jets[edge] = (field[edge], first, second)
    total_hessian = np.zeros((dim, dim))
    selected = np.any(np.isin(faces, supported), axis=1)
    for word in faces[selected]:
        out = (np.array([1., 0., 0., 0.]), zero1, zero2)
        for edge, sign in zip(word, (1, 1, -1, -1)):
            j = jets.get(edge, (field[edge], zero1, zero2))
            if sign < 0:
                j = tuple(qinv(x) for x in j)
            out = qjet_mul(out, j)
        total_hessian -= out[2][..., 0]
    return total_hessian


def main():
    symbolic_checks = differential_identities()
    origin = (0, 0, 0, 0)
    words = [face(origin, 0, 1), face(shifted(origin, 0), 0, 1),
             face(origin, 0, 2)]
    local_edges = sorted({edge for word in words for edge, _ in word})
    local_index = {e: i for i, e in enumerate(local_edges)}
    local_sites = sorted({v for x, a in local_edges for v in (x, shifted(x, a))})
    site_index = {x: i for i, x in enumerate(local_sites)}
    _, full_edges, faces, _ = geometry(4)
    supported = [full_edges[e] for e in local_edges]
    incidence = np.zeros((len(local_edges), len(local_edges)), dtype=int)
    for p in faces:
        indices = [i for i, e in enumerate(supported) if e in p]
        for i, j in itertools.permutations(indices, 2):
            incidence[i, j] += 1
    assert np.max(incidence.sum(axis=1)) <= 18
    rng = np.random.default_rng(2026111479)
    rows = []
    max_ward = max_jet = 0.
    for scale, trial in itertools.product((.03, .3, 1., 3.), range(6)):
        field = qexp(scale*rng.normal(size=(len(full_edges), 3)))
        local_field = field[supported]
        _, gradient, hessian = make_observable(local_field, local_index, words)
        d = np.zeros((3*len(local_edges), 3*len(local_sites)))
        for (x, axis), i in local_index.items():
            row = slice(3*i, 3*i+3)
            target = shifted(x, axis)
            d[row, 3*site_index[x]:3*site_index[x]+3] = np.eye(3)
            d[row, 3*site_index[target]:3*site_index[target]+3] = -adjoint(local_field[i])
        mixed = hessian.copy()
        for (x, axis), i in local_index.items():
            row = slice(3*i, 3*i+3)
            mixed[row, row] = 0
            hdiag = hessian[row, row]
            y = shifted(x, axis)
            source_sum = hessian[row]@d[:, 3*site_index[x]:3*site_index[x]+3]-hdiag
            target_sum = (hessian[row]@d[:, 3*site_index[y]:3*site_index[y]+3])@adjoint(local_field[i]).T+hdiag
            cross = cross_matrix(gradient[row])
            error = max(float(np.abs(skew(source_sum)+cross).max()),
                        float(np.abs(skew(target_sum)+cross).max()))
            max_ward = max(max_ward, error)
            assert error < 4e-12
            row_mixed = 0.
            for j in range(len(local_edges)):
                if j != i:
                    row_mixed += float(np.sum(hessian[row, 3*j:3*j+3]**2))
            assert row_mixed >= (4/7)*float(gradient[row]@gradient[row])-4e-12
        g2 = float(gradient@gradient)
        mixed2 = float(np.sum(mixed*mixed))
        assert mixed2 >= (4/7)*g2-4e-12
        sh = action_jet(field, faces, supported)
        off = sh.copy()
        for i in range(len(local_edges)):
            off[3*i:3*i+3, 3*i:3*i+3] = 0
            for j in range(len(local_edges)):
                if j != i:
                    block_norm = np.linalg.norm(sh[3*i:3*i+3, 3*j:3*j+3], 2)
                    assert block_norm <= incidence[i, j]+4e-12
        assert np.linalg.eigvalsh(off).min() >= -18-4e-12
        tangent = np.zeros((len(full_edges), 3))
        local_tangent = rng.normal(size=3*len(local_edges))
        local_tangent /= np.linalg.norm(local_tangent)
        tangent[supported] = local_tangent.reshape(-1, 3)
        independent = action_data(field, faces, tangent)['second_variation']
        jet_error = abs(independent-float(local_tangent@sh@local_tangent))
        max_jet = max(max_jet, jet_error)
        assert jet_error < 4e-12
        rows.append(dict(scale=scale, trial=trial,
                         mixed_hessian_to_gradient_ratio=mixed2/g2,
                         off_diagonal_action_minimum=float(np.linalg.eigvalsh(off).min())))
    alpha_example = Fraction(25, 7)-18*Fraction(1, 6)
    assert alpha_example == Fraction(4, 7)
    print(json.dumps(dict(
        status='passed', configurations=len(rows), supported_links=len(local_edges),
        single_link_symbolic_identities=symbolic_checks,
        maximum_mixed_ward_error=max_ward,
        maximum_independent_action_jet_error=max_jet,
        minimum_sampled_mixed_ratio=min(r['mixed_hessian_to_gradient_ratio'] for r in rows),
        proved_mixed_hessian_coefficient='4/7',
        proved_invariant_gradient_gap='25/7 - 18 beta',
        positive_window='0 <= beta < 25/126',
        gradient_to_heat_bath_bound='gamma >= alpha/(alpha+18 beta)',
        beta_1_over_6_alpha=str(alpha_example),
        beta_1_over_6_bridge_rate=math.asinh(math.sqrt(2/21)),
        physical_continuum_gap_proved=False, lean_verified=False), indent=2))


if __name__ == '__main__':
    main()
