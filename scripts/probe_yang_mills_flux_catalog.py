#!/usr/bin/env python3
"""Full charged Wilson Hessians for the finite side-four flux catalog.

The spectra in this diagnostic are floating point, not interval certificates.
The ordered-word Hessian is checked against independent quaternion jets.
No physical or auxiliary spectral-gap conclusion follows from this script.
"""
import argparse
from functools import lru_cache
import itertools
import json
import math
from pathlib import Path

import numpy as np
from scipy import sparse
from scipy.sparse.linalg import eigsh
from threadpoolctl import threadpool_limits

from probe_yang_mills_covariant_noise import geometry
from probe_yang_mills_energy_generator import gradients
from probe_yang_mills_plaquette_lyapunov import word_jet
from probe_yang_mills_reducible_classification import representative, circle_field, PLANES

ROOT = Path(__file__).resolve().parents[1]


@lru_cache(None)
def lattice_data(n):
    sites, edges, faces, _ = geometry(n)
    indices = {x: j for j, x in enumerate(sites)}
    targets = []
    for x in sites:
        for mu in range(4):
            y = list(x); y[mu] = (y[mu]+1) % n
            targets.append(indices[tuple(y)])
    return sites, edges, faces, np.array(targets)


def charged_hessian(n, flux, torons):
    sites, edges, faces, targets = lattice_data(n)
    _, _, _, angles = representative(n, flux, np.array(torons, float))
    face_angles = angles[faces]
    theta = face_angles@np.array([1., 1., -1., -1.])
    # Ordered insertions I, Ad(a), -Ad(a b c^-1), -Ad(holonomy).
    transport = np.column_stack((np.ones(len(faces)),
        np.exp(2j*face_angles[:, 0]),
        -np.exp(2j*(face_angles[:, 0]+face_angles[:, 1]-face_angles[:, 2])),
        -np.exp(2j*theta)))
    ordering = np.sign(np.arange(4)[:, None]-np.arange(4)[None, :])
    coefficients = np.cos(theta)[:, None, None]+1j*np.sin(theta)[:, None, None]*ordering
    values = transport.conj()[:, :, None]*coefficients*transport[:, None, :]
    rows = np.broadcast_to(faces[:, :, None], values.shape)
    cols = np.broadcast_to(faces[:, None, :], values.shape)
    h = sparse.coo_matrix((values.ravel(), (rows.ravel(), cols.ravel())),
                          shape=(len(edges), len(edges))).tocsr()
    edge_index = np.arange(len(edges))
    d = sparse.coo_matrix((np.concatenate((np.ones(len(edges)), -np.exp(2j*angles))),
        (np.tile(edge_index, 2), np.concatenate((edge_index//4, targets)))),
        shape=(len(edges), len(sites))).tocsr()
    return h, d, angles


def flux_orbits():
    """Exact integer orbits under signed coordinate permutations and m -> -m."""
    remaining = set(itertools.product(range(-2, 3), repeat=6))
    rows = []
    permutations = list(itertools.permutations(range(4)))
    signs = list(itertools.product((-1, 1), repeat=4))
    while remaining:
        m = min(remaining)
        matrix = np.zeros((4, 4), int)
        for (i, j), value in zip(PLANES, m):
            matrix[i, j], matrix[j, i] = value, -value
        orbit = set()
        for perm, sign in itertools.product(permutations, signs):
            transformed = tuple(int(sign[i]*sign[j]*matrix[perm[i], perm[j]]) for i, j in PLANES)
            orbit.add(transformed); orbit.add(tuple(-v for v in transformed))
        assert orbit <= remaining
        remaining.difference_update(orbit)
        pfaffian = m[0]*m[5]-m[1]*m[4]+m[2]*m[3]
        rows.append(dict(flux=list(m), size=len(orbit), absolute_pfaffian=abs(pfaffian)))
    assert sum(row['size'] for row in rows) == 5**6
    # Independent Burnside count: a signed permutation cycle on the six
    # flux coordinates has five fixed choices if its sign product is +1,
    # and only the zero choice otherwise. The 768-element action need not
    # be faithful for Burnside's averaging formula to apply.
    total_fixed = 0
    for perm, sign, weyl in itertools.product(permutations, signs, (-1, 1)):
        action = []
        for i, j in PLANES:
            a, b = perm[i], perm[j]
            action.append((PLANES.index(tuple(sorted((a, b)))),
                           weyl*sign[i]*sign[j]*(1 if a < b else -1)))
        remaining_coordinates = set(range(6))
        positive_cycles = 0
        while remaining_coordinates:
            k, product = min(remaining_coordinates), 1
            while k in remaining_coordinates:
                remaining_coordinates.remove(k)
                target, factor = action[k]
                product *= factor; k = target
            positive_cycles += int(product == 1)
        total_fixed += 5**positive_cycles
    assert total_fixed == 768*len(rows)
    return rows


def validate():
    rng = np.random.default_rng(2026111551)
    records = []
    fluxes = [[0]*6, [1, 0, 0, 0, 0, 0], [1, 0, 0, 0, 0, 1],
              [2, -1, 1, -2, 0, 2], [2]*6]
    for n in (4, 5):
        for flux in fluxes:
            torons = rng.uniform(-math.pi, math.pi, 4)
            h, d, angles = charged_hessian(n, flux, torons)
            field = circle_field(angles)
            _, _, faces, _ = lattice_data(n)
            hol, _, force = gradients(field, faces)
            assert np.linalg.norm(force) < 8e-11
            hermitian_error = float(sparse.linalg.norm(h-h.conj().T))
            gauge_error = float(sparse.linalg.norm(h@d))
            assert hermitian_error < 2e-12 and gauge_error < 2e-11
            worst = 0.
            for _ in range(3):
                tangent = rng.normal(size=(len(angles), 3))
                tangent /= np.linalg.norm(tangent)
                z = tangent[:, 0]+1j*tangent[:, 1]
                neutral_curl = tangent[faces, 2]@np.array([1., 1., -1., -1.])
                expected = float(np.vdot(z, h@z).real+hol[:, 0]@(neutral_curl**2))
                _, _, second = word_jet(field, faces, tangent)
                worst = max(worst, abs(expected+float(np.sum(second[:, 0]))))
            assert worst < 2e-12
            records.append(dict(side=n, flux=flux, hermitian_error=hermitian_error,
                                gauge_null_error=gauge_error, full_jet_error=worst))
    return records


def spectral_probe(flux, torons):
    h, d, _ = charged_hessian(4, flux, torons)
    k = h+d@d.conj().T
    rng = np.random.default_rng(1234)
    v0 = rng.normal(size=k.shape[0])+1j*rng.normal(size=k.shape[0])
    eig, vec = eigsh(k, k=1, which='SA', tol=1e-9, v0=v0, maxiter=10000)
    residual = float(np.linalg.norm(k@vec[:, 0]-eig[0]*vec[:, 0]))
    assert residual < 2e-8
    return dict(torons=list(map(float, torons)), minimum_augmented_eigenvalue=float(eig[0]),
                residual=residual, gauge_component_norm=float(np.linalg.norm(d.conj().T@vec[:, 0])))


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument('--catalog', action='store_true')
    parser.add_argument('--limit', type=int)
    args = parser.parse_args()
    with threadpool_limits(limits=1):
        checks = validate()
        orbits = flux_orbits()
        if args.catalog:
            rng = np.random.default_rng(2026111552)
            selected = orbits[:args.limit] if args.limit else orbits
            for j, row in enumerate(selected):
                row['samples'] = [spectral_probe(row['flux'], torons) for torons in
                    [np.zeros(4), np.full(4, math.pi/8), rng.uniform(0., math.pi/4, 4)]]
                print(json.dumps(dict(index=j, flux=row['flux'], size=row['size'],
                    minima=[s['minimum_augmented_eigenvalue'] for s in row['samples']])), flush=True)
        data = dict(status='PASS', exact_orbit_count=len(orbits), label_count=5**6,
                    full_field_checks=checks, orbits=orbits,
                    all_torons_certified=False, actual_eigenstate_computed=False,
                    global_auxiliary_gap_proved=False, physical_mass_gap_proved=False)
        output = ROOT/'tmp/ym-flux-catalog-diagnostic.json'
        output.write_text(json.dumps(data, indent=2)+'\n')
        print(json.dumps(dict(status='PASS', exact_orbit_count=len(orbits),
                              labels=5**6, output=str(output))), flush=True)


if __name__ == '__main__':
    main()
