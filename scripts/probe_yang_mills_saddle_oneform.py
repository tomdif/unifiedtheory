#!/usr/bin/env python3
"""Audit three unstable Wilson directions and nonlinear Hessian stability.

The all-one-form coercivity and eigenfunction estimate are proved in the
accompanying note. These tests are geometric diagnostics, not spectra.
"""
import itertools
import json

import numpy as np

from probe_yang_mills_covariant_noise import geometry, adjoint, face_value
from probe_yang_mills_linearized_blocking import qmul, qinv, qexp
from probe_yang_mills_action_lyapunov import ONE, QI, QJ, action_data


def setup(n):
    sites, edges, faces, _ = geometry(n)
    field = np.tile(ONE, (len(edges), 1))
    for x in sites:
        if x[0] == n-1:
            field[edges[x, 0]] = QI
        if x[1] == n-1:
            field[edges[x, 1]] = QJ
    values = field[faces]
    a, b, c = (values[:, i] for i in range(3))
    hol = face_value(values)
    rot = np.stack([np.broadcast_to(np.eye(3), (len(faces), 3, 3)),
                    adjoint(a), -adjoint(qmul(qmul(a, b), qinv(c))),
                    -adjoint(hol)], axis=1)
    bad = [6*j for j, x in enumerate(sites) if x[0] == n-1 and x[1] == n-1]
    directions = np.zeros((3, len(edges), 3))
    for p in bad:
        for slot, e in enumerate(faces[p]):
            directions[:, e, :] += rot[p, slot]/(2*n)
    return sites, edges, faces, field, hol, rot, bad, directions


def center_checks(n):
    sites, edges, faces, field, hol, rot, bad, directions = setup(n)
    flattened = directions.reshape(3, -1)
    assert np.max(np.abs(flattened@flattened.T-np.eye(3))) < 3e-14
    assert len(set(faces[bad].ravel())) == 4*n*n
    curl = np.einsum('pfij,kpfj->kpi', rot, directions[:, faces, :])
    gram = np.einsum('p,kpi,lpi->kl', hol[:, 0], curl, curl)
    assert np.max(np.abs(gram+3*np.eye(3))) < 3e-13
    # Gauss constraint, independently checking the horizontal directions.
    site_index = {x: i for i, x in enumerate(sites)}
    divergence = np.zeros((3, len(sites), 3))
    rotations = adjoint(field)
    for (x, axis), e in edges.items():
        y = list(x)
        y[axis] = (y[axis]+1) % n
        divergence[:, site_index[x], :] += directions[:, e, :]
        divergence[:, site_index[tuple(y)], :] -= directions[:, e, :]@rotations[e]
    assert np.max(np.abs(divergence)) < 3e-14
    max_error = 0.
    for i in range(3):
        value = action_data(field, faces, directions[i])['second_variation']
        max_error = max(max_error, abs(value+3))
    for i, j in itertools.combinations(range(3), 2):
        value = action_data(field, faces, directions[i]+directions[j])['second_variation']
        max_error = max(max_error, abs(value+6))
    assert max_error < 3e-13
    return dict(side=n, negative_plaquettes=len(bad),
                hessian_gram=gram.tolist(),
                gauss_error=float(np.max(np.abs(divergence))),
                independent_jet_error=max_error)


def perturbed_checks():
    rng = np.random.default_rng(2026111467)
    rows = []
    radius = 1/128
    for n in (4, 6):
        _, edges, faces, center, _, _, _, directions = setup(n)
        for trial in range(4):
            v = rng.normal(size=(len(edges), 3))
            v /= np.linalg.norm(v, axis=1, keepdims=True)
            v *= radius*rng.uniform(.1, 1, size=(len(edges), 1))
            field = qmul(qexp(v), center)
            delta = float(np.linalg.norm(field-center, axis=1).max())
            assert delta <= radius
            directional = [action_data(field, faces, e)['second_variation']
                           for e in directions]
            assert max(directional) <= -3+96*delta+2e-12
            # Independent random direction checks of the Hessian difference.
            h = rng.normal(size=(len(edges), 3))
            h /= np.linalg.norm(h)
            q0 = action_data(center, faces, h)['second_variation']
            q1 = action_data(field, faces, h)['second_variation']
            assert q0 >= -4-2e-12
            assert abs(q1-q0) <= 96*delta+2e-12
            coefficient = -sum(directional)-4-96*delta
            assert coefficient >= 5-384*delta-2e-12
            assert coefficient >= 2-2e-12
            rows.append(dict(side=n, trial=trial, max_link_chord=delta,
                             three_direction_curvatures=directional,
                             certified_beta_coefficient=coefficient))
    return rows


def main():
    centers = [center_checks(n) for n in (4, 5, 6, 8)]
    perturbed = perturbed_checks()
    print(json.dumps({
        'status': 'passed', 'center_checks': centers,
        'perturbed_cases': len(perturbed),
        'least_tested_certified_beta_coefficient': min(r['certified_beta_coefficient'] for r in perturbed),
        'proved_neighborhood_chord_radius': '1/128',
        'proved_all_one_form_local_bound': '2 + 2 beta',
        'gradient_weighted_cutoff_cost': 65536,
        'whole_gauge_orbit_bound_proved': False,
        'continuum_gap_proved': False, 'lean_verified': False,
    }, indent=2))


if __name__ == '__main__':
    main()
