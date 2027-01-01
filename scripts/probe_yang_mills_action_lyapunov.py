#!/usr/bin/env python3
"""Check exact Wilson stationary saddles and action-only drift signs.

These are pointwise lattice identities, not estimates of the physical gap
or violations of an integrated Poincare inequality.
"""
import json

import numpy as np

from probe_yang_mills_covariant_noise import geometry
from probe_yang_mills_energy_generator import gradients
from probe_yang_mills_nonflat_hessian import jet, mul, inv
from probe_yang_mills_gauge_hessian_coercivity import qjet_mul
from probe_yang_mills_linearized_blocking import qmul

ONE = np.array([1., 0., 0., 0.])
QI = np.array([0., 1., 0., 0.])
QJ = np.array([0., 0., 1., 0.])


def action_data(field, faces, tangent):
    hol, _, gradient = gradients(field, faces)
    jets = [jet(field[faces[:, slot]], tangent[faces[:, slot]]) for slot in range(4)]
    variation = mul(mul(mul(jets[0], jets[1]), inv(jets[2])), inv(jets[3]))
    return dict(action=float(np.sum(1-hol[:, 0])),
                gradient_max=float(np.max(np.abs(gradient))),
                laplacian=float(12*np.sum(hol[:, 0])),
                second_variation=float(-np.sum(variation[2][:, 0])),
                tangent_norm2=float(np.sum(tangent*tangent)))


def seam_checks():
    rows = []
    for n in (4, 5, 6, 8):
        sites, edges, faces, _ = geometry(n)
        field = np.tile(ONE, (len(edges), 1))
        tangent = np.zeros((len(edges), 3))
        for x in sites:
            if x[0] == n-1:
                field[edges[x, 0]] = QI
                tangent[edges[x, 0], 0] = 1
            if x[1] == n-1:
                field[edges[x, 1]] = QJ
        data = action_data(field, faces, tangent)
        assert data['action'] == 2*n*n
        assert data['gradient_max'] == 0
        assert data['laplacian'] == 72*n**4-24*n*n
        assert data['second_variation'] == -4*n*n
        assert data['tangent_norm2'] == n**3
        rows.append(dict(side=n, **data))
    return rows


def winding_jet(n):
    dim = 3*n
    out = (ONE, np.zeros((dim, 4)), np.zeros((dim, dim, 4)))
    for i in range(n):
        first, second = np.zeros((dim, 4)), np.zeros((dim, dim, 4))
        for a in range(3):
            k = 3*i+a
            first[k] = qmul(np.eye(4)[a+1], QI)
            second[k, k] = -QI
        out = qjet_mul(out, (QI, first, second))
    return tuple(x[..., 0] for x in out)


def homogeneous_checks():
    rows = []
    for n in (5, 7, 9):
        sites, edges, faces, _ = geometry(n)
        field = np.tile(ONE, (len(edges), 1))
        tangent = np.zeros((len(edges), 3))
        for x in sites:
            field[edges[x, 0]] = QI
            field[edges[x, 1]] = QJ
            tangent[edges[x, 0], 0] = 1
        data = action_data(field, faces, tangent)
        assert data['action'] == 2*n**4
        assert data['gradient_max'] == 0
        assert data['laplacian'] == 48*n**4
        assert data['second_variation'] == -4*n**4
        value, g, h = winding_jet(n)
        assert value == 0
        assert np.sum(g*g) == n
        assert np.sum(h*h) == 2*n*(n-1)
        # Sum the observable over all N^3 transverse winding lines.
        # Its gradient is the above constant tangent, up to an overall sign.
        assert np.all(g.reshape(n, 3)[:, 1:] == 0)
        assert np.all(np.abs(g.reshape(n, 3)[:, 0]) == 1)
        beta = float(n)
        gamma2_ratio = float(np.sum(h*h)/np.sum(g*g)+2
                             + beta*data['second_variation']/data['tangent_norm2'])
        assert gamma2_ratio == 2*n-4*beta < 0
        rows.append(dict(side=n, beta=beta,
                         winding_hessian_ratio=float(np.sum(h*h)/np.sum(g*g)),
                         pointwise_gamma2_ratio=gamma2_ratio, **data))
    return rows


def main():
    print(json.dumps({'status': 'passed', 'seam_backgrounds': seam_checks(),
                      'homogeneous_backgrounds': homogeneous_checks(),
                      'scope': 'pointwise identities for the actual finite Wilson action',
                      'physical_gap_decided': False,
                      'integrated_coercivity_decided': False,
                      'lean_verified': False}, indent=2))


if __name__ == '__main__':
    main()
