#!/usr/bin/env python3
"""Full Wilson checks for the exact 3D-to-4D static Hessian identity."""
from fractions import Fraction
import json
from pathlib import Path

import numpy as np
from scipy import sparse
from threadpoolctl import threadpool_limits

from probe_yang_mills_reflection_critical import lattice, hessian_matrix
from probe_yang_mills_covariant_noise import adjoint
from probe_yang_mills_energy_generator import gradients
from probe_yang_mills_linearized_blocking import qexp
from probe_yang_mills_plaquette_lyapunov import word_jet

ROOT = Path(__file__).resolve().parents[1]


def gauge_derivative(field, targets, vertices):
    rotations = adjoint(field)
    rows, cols, values = [], [], []
    for e, target in enumerate(targets):
        for i in range(3):
            rows.append(3*e+i); cols.append(3*(e//3)+i); values.append(1.)
            for j in range(3):
                rows.append(3*e+i); cols.append(3*target+j); values.append(-rotations[e, i, j])
    return sparse.coo_matrix((values, (rows, cols)), shape=(3*len(field), 3*vertices)).tocsr()


def main():
    rng = np.random.default_rng(2026111556)
    sites, edges, faces, targets, _ = lattice(4)
    _, edges4, faces4, _, _ = lattice(4, 4)
    examples = [('random', qexp(.6*rng.normal(size=(len(edges), 3)))),
                ('flat', np.tile(qexp(np.array([[0., 0., .17], [0., 0., -.3], [0., 0., .11]])), (len(sites), 1))),
                ('homogeneous_critical', np.tile(np.column_stack((np.zeros(3), np.eye(3))), (len(sites), 1)))]
    candidate = ROOT/'tmp/ym-reflection-relaxed-4.npy'
    if candidate.exists():
        examples.append(('approximate_irreducible', np.load(candidate)))
    records = []
    with threadpool_limits(limits=1):
        for name, field in examples:
            hol, force, h3 = hessian_matrix(field, faces)
            d3 = gauge_derivative(field, targets, len(sites))
            full = np.zeros((len(sites), 4, 4, 4))
            full[:, :, :3] = field.reshape(len(sites), 1, 3, 4)
            full[:, :, 3, 0] = 1.
            full = full.reshape(-1, 4)
            full_hol, _, full_force = gradients(full, faces4)
            expected_force = np.zeros((len(sites), 4, 4, 3))
            expected_force[:, :, :3] = force.reshape(len(sites), 1, 3, 3)
            force_error = float(np.max(abs(full_force-expected_force.reshape(-1, 3))))
            assert force_error < 3e-13
            assert abs(np.sum(1-full_hol[:, 0])-4*np.sum(1-hol[:, 0])) < 3e-12
            errors, augmented_errors = [], []
            for _ in range(6):
                tangent = rng.normal(size=(len(edges4), 3)); tangent /= np.linalg.norm(tangent)
                structured = tangent.reshape(len(sites), 4, 4, 3)
                spatial = structured[:, :, :3].transpose(1, 0, 2, 3).reshape(4, -1)
                temporal = structured[:, :, 3].transpose(1, 0, 2).reshape(4, -1)
                dt_spatial = spatial-np.roll(spatial, -1, axis=0)
                dt_temporal = temporal-np.roll(temporal, -1, axis=0)
                d_temporal = (d3@temporal.T).T
                div_spatial = (d3.T@spatial.T).T
                div_full = div_spatial+temporal-np.roll(temporal, 1, axis=0)
                h_spatial = float(np.sum(spatial*(h3@spatial.T).T))
                predicted = h_spatial+np.linalg.norm(dt_spatial-d_temporal)**2
                _, _, second = word_jet(full, faces4, tangent)
                actual = -float(np.sum(second[:, 0]))
                errors.append(abs(predicted-actual))
                augmented = h_spatial+np.linalg.norm(div_spatial)**2+np.linalg.norm(dt_spatial)**2
                augmented += np.linalg.norm(d_temporal)**2+np.linalg.norm(dt_temporal)**2
                augmented_errors.append(abs(actual+np.linalg.norm(div_full)**2-augmented))
            assert max(errors+augmented_errors) < 3e-12
            records.append(dict(case=name, full_force_extension_error=force_error,
                maximum_full_word_error=max(errors), maximum_augmented_block_error=max(augmented_errors),
                three_dimensional_force_norm=float(np.linalg.norm(force))))
    c = Fraction(1, 16); radius = c/576
    assert c-288*radius == c/2
    # At a quadratic saddle, the bottom one-form oscillator energy is
    # beta*(sum of negative magnitudes - largest negative magnitude).
    oscillator = []
    for negatives in ([Fraction(3)], [Fraction(3), Fraction(1, 5)],
                      [Fraction(3), Fraction(2), Fraction(1)]):
        oscillator.append(dict(negative_magnitudes=list(map(str, negatives)),
                               oneform_floor_over_beta=str(sum(negatives)-max(negatives))))
    data = dict(status='PASS', full_wilson_cases=records,
        exact_two_direction_margin=str(c/2), quadratic_saddle_examples=oscillator,
        static_index_formula='sum_j count{k: lambda_j+4 sin^2(pi k/Nt)<0}',
        index_one_wilson_example_certified=False, physical_mass_gap_proved=False,
        global_auxiliary_gap_proved=False, lean_formalized=False)
    output = ROOT/'tmp/ym-static-extension-diagnostic.json'
    output.write_text(json.dumps(data, indent=2)+'\n')
    print(json.dumps(data), flush=True)


if __name__ == '__main__':
    main()
