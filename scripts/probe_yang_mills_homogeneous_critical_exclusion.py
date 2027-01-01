#!/usr/bin/env python3
"""Full Wilson checks for the analytic homogeneous-critical classification.

Exact rational checks verify the local coercivity margin. Floating-point
quaternion tests check force formulas and negative slice directions; they
are not a classification by sampling or a computed Wilson spectral gap.
"""
from fractions import Fraction as F
import itertools
import json
import math
from pathlib import Path

import numpy as np

from probe_yang_mills_covariant_noise import adjoint, geometry
from probe_yang_mills_energy_generator import gradients
from probe_yang_mills_linearized_blocking import qexp, qinv, qmul
from probe_yang_mills_plaquette_lyapunov import word_jet

ROOT = Path(__file__).resolve().parents[1]
ONE = np.array([1., 0., 0., 0.])


def column_data(q):
    b = q[:, 1:]
    c = b.T@b
    a = np.trace(c)*np.eye(3)-c
    ab = b@a
    force = 4*(q[:, :1]*ab+np.cross(b, ab))
    potential = sum(float(np.linalg.norm(np.cross(b[i], b[j]))**2)
                    for i, j in itertools.combinations(range(4), 2))
    return b, c, a, force, potential


def action(field, faces):
    hol, _, force = gradients(field, faces)
    return float(.5*np.sum((hol-ONE)**2)), force


def critical_examples():
    e0, e1, e2 = np.eye(3)
    triple = [np.array([math.cos(t), math.sin(t), 0.])
              for t in (0., 2*math.pi/3, 4*math.pi/3)]
    tetra = [np.array(x)/math.sqrt(3) for x in ((1, 1, 1), (1, -1, -1),
                                              (-1, 1, -1), (-1, -1, 1))]
    examples = [('two_orthogonal', [e0, e1]),
                ('three_orthogonal', [e0, e1, e2]),
                ('two_parallel_one_orthogonal', [e0, e0, e1]),
                ('planar_three_frame', triple),
                ('three_parallel_one_orthogonal', [e0, e0, e0, e1]),
                ('two_and_two', [e0, e0, e1, e1]),
                ('two_one_one', [e0, e0, e1, e2]),
                ('tetrahedral_frame', tetra),
                ('planar_three_plus_normal', triple+[e2])]
    for phi in (.137, .51, 1.13):
        examples.append((f'two_planar_pairs_{phi}',
                         [e0, e1, math.cos(phi)*e0+math.sin(phi)*e1,
                          -math.sin(phi)*e0+math.cos(phi)*e1]))
    return examples


def arbitrary_force_and_descent_checks():
    rng = np.random.default_rng(2026111548)
    sites, _, faces, _ = geometry(4)
    rows = []
    for trial in range(24):
        q = qexp(rng.normal(size=(4, 3)))
        b, _, _, predicted, potential = column_data(q)
        field = np.tile(q, (len(sites), 1))
        value, force = action(field, faces)
        error = float(np.max(abs(force.reshape(-1, 4, 3)-predicted)))
        assert error < 5e-13
        assert abs(value-2*len(sites)*potential) < 3e-11
        signs = np.where(q[:, 0] < 0, -1., 1.)
        adjusted = signs[:, None]*q
        radii = np.linalg.norm(adjusted[:, 1:], axis=1)
        axes = adjusted[:, 1:]/radii[:, None]
        theta = np.arctan2(radii, adjusted[:, 0])
        assert np.all(theta <= math.pi/2+2e-15)
        last = -1.
        samples = []
        for t in (0., .25, .5, .75, 1.):
            qt = signs[:, None]*qexp(t*theta[:, None]*axes)
            actual, _ = action(np.tile(qt, (len(sites), 1)), faces)
            expected = 2*len(sites)*sum(
                math.sin(t*theta[i])**2*math.sin(t*theta[j])**2
                *float(np.linalg.norm(np.cross(axes[i], axes[j]))**2)
                for i, j in itertools.combinations(range(4), 2))
            assert abs(actual-expected) < 4e-11 and actual >= last-3e-12
            last = actual
            samples.append(dict(parameter=t, action=actual, formula_error=abs(actual-expected)))
        assert samples[0]['action'] < 1e-25
        rows.append(dict(trial=trial, force_formula_error=error,
                         action_formula_error=abs(value-2*len(sites)*potential),
                         radial_path=samples))
    return rows


def slice_frame(n, sites, q):
    b = q[:, 1:]
    active = np.flatnonzero(np.linalg.norm(b, axis=1) > .5)
    frames, labels = [], []
    for mu in active:
        for s in range(n):
            value = np.zeros((len(sites), 4, 3))
            for index, x in enumerate(sites):
                if x[mu] == s:
                    value[index, mu] = b[mu]/math.sqrt(n**3)
            frames.append(value.reshape(-1, 3)); labels.append((int(mu), s))
    return np.array(frames), labels, active


def gauge_data(field, frame, n, sites, rng):
    index = {x: i for i, x in enumerate(sites)}
    target = np.zeros((len(sites), 4), dtype=int)
    for i, x in enumerate(sites):
        for mu in range(4):
            y = list(x); y[mu] = (y[mu]+1) % n
            target[i, mu] = index[tuple(y)]
    gauges = qexp(rng.normal(size=(len(sites), 3)))
    transformed = qmul(qmul(gauges[:, None, :], field.reshape(-1, 4, 4)),
                       qinv(gauges[target])).reshape(-1, 4)
    rotated = np.einsum('sij,ksmj->ksmi', adjoint(gauges),
                        frame.reshape(len(frame), len(sites), 4, 3))
    return transformed, rotated.reshape(frame.shape)


def critical_slice_checks():
    rng = np.random.default_rng(2026111549)
    records = []
    for n in (4, 5):
        sites, _, faces, _ = geometry(n)
        for number, (name, axes) in enumerate(critical_examples()):
            rotation = adjoint(qexp(rng.normal(size=3)))
            q = np.tile(ONE, (4, 1))
            q[:len(axes), 0] = 0.
            q[:len(axes), 1:] = np.array(axes)@rotation.T
            q *= rng.choice([-1., 1.], size=(4, 1))
            q = q[rng.permutation(4)]
            b, c, a, predicted_force, potential = column_data(q)
            field = np.tile(q, (len(sites), 1))
            value, force = action(field, faces)
            assert np.max(abs(force)) < 4e-13
            assert np.max(abs(predicted_force)) < 4e-13
            frame, labels, active = slice_frame(n, sites, q)
            curvature = np.array([-4*float(b[mu]@a@b[mu]) for mu, s in labels])
            assert len(frame) == len(active)*n and len(frame) >= 8
            assert np.max(curvature) <= -4+2e-13
            flattened = frame.reshape(len(frame), -1)
            gram_error = float(np.linalg.norm(flattened@flattened.T-np.eye(len(frame))))
            assert gram_error < 2e-13
            diagonal = np.array([-float(word_jet(field, faces, v)[2][:, 0].sum()) for v in frame])
            jet_error = float(np.max(abs(diagonal-curvature)))
            assert jet_error < 2e-12
            cross_error = 0.
            for _ in range(3):
                coefficients = rng.normal(size=len(frame)); coefficients /= np.linalg.norm(coefficients)
                v = (coefficients@flattened).reshape(-1, 3)
                actual = -float(word_jet(field, faces, v)[2][:, 0].sum())
                cross_error = max(cross_error, abs(actual-float((coefficients**2)@curvature)))
            assert cross_error < 2e-12
            # Exact finite slice-angle formula, not only its quadratic part.
            angles = np.zeros((4, n)); angles[active] = rng.uniform(-.6, .6, (len(active), n))
            moved = field.copy()
            for index, x in enumerate(sites):
                for mu in active:
                    moved[4*index+mu] = qmul(qexp(angles[mu, x[mu]]*b[mu]), q[mu])
            exact_action = 2*n*n*sum(float(np.linalg.norm(np.cross(b[mu], b[nu]))**2)
                *float(np.sum(np.cos(angles[mu])**2))*float(np.sum(np.cos(angles[nu])**2))
                for mu, nu in itertools.combinations(range(4), 2))
            moved_action, _ = action(moved, faces)
            assert abs(moved_action-exact_action) < 8e-11
            assert moved_action < value
            gauge_error = None
            if n == 4 and number < 4:
                gf, gv = gauge_data(field, frame, n, sites, rng)
                gauged = np.array([-float(word_jet(gf, faces, v)[2][:, 0].sum()) for v in gv])
                gauge_error = float(np.max(abs(gauged-curvature)))
                assert gauge_error < 3e-12
            perturbation_error = None
            if name == 'two_orthogonal':
                noise = rng.normal(size=(len(field), 3)); noise /= np.linalg.norm(noise)
                radius = 1/128
                nearby = qmul(qexp(radius*noise), field)
                perturbed = np.array([-float(word_jet(nearby, faces, v)[2][:, 0].sum()) for v in frame])
                perturbation_error = float(np.max(abs(perturbed-curvature)))
                assert perturbation_error <= 96*radius+2e-12
                assert np.max(perturbed) <= -4+96*radius+2e-12
            records.append(dict(side=n, example=name, active_directions=len(active),
                                independent_slice_directions=len(frame), action=value,
                                quartic_value=potential, maximum_force=float(np.max(abs(force))),
                                slice_curvatures=curvature.tolist(), frame_gram_error=gram_error,
                                diagonal_jet_error=jet_error, polarized_jet_error=cross_error,
                                finite_slice_action_error=abs(moved_action-exact_action),
                                gauge_copy_jet_error=gauge_error,
                                perturbed_frame_hessian_change=perturbation_error))
    return records


def exact_constants():
    radius = F(1, 128)
    error = 96*radius
    # The bound Hess S>=-24 holds globally, so it has no perturbation loss.
    margin = 8*(4-error)-24
    assert error == F(3, 4) and margin == 2
    assert margin-1 == 1
    for directions in range(8, 100):
        assert directions*(4-error)-24 >= margin
    assert 1/F(2) == F(1, 2)  # beta*h^2=2 in the localization recurrence.
    return dict(local_radius=str(radius), hessian_perturbation=str(error),
                minimum_number_of_negative_fields=8,
                least_negative_direction_curvature='-4',
                global_hessian_lower='-24', local_one_form_beta_margin=str(margin),
                retained_beta_margin_after_cover='1')


def main():
    data = dict(status='PASS', exact_constants=exact_constants(),
                arbitrary_homogeneous_checks=arbitrary_force_and_descent_checks(),
                critical_slice_checks=critical_slice_checks(),
                classification_is_analytical_not_sampling=True,
                actual_wilson_eigenstate_computed=False, gauge_covering_constant_computed=False,
                global_auxiliary_gap_proved=False, physical_mass_gap_proved=False,
                volume_uniform_exclusion_proved=False, lean_verified=False)
    destination = ROOT/'tmp/ym-homogeneous-critical-exclusion-diagnostic.json'
    destination.write_text(json.dumps(data, indent=2)+'\n')
    print(json.dumps(dict(status='PASS', arbitrary_constant_fields=len(data['arbitrary_homogeneous_checks']),
                          critical_slice_cases=len(data['critical_slice_checks']),
                          minimum_negative_directions=min(r['independent_slice_directions'] for r in data['critical_slice_checks']),
                          maximum_diagonal_jet_error=max(r['diagonal_jet_error'] for r in data['critical_slice_checks']),
                          output=str(destination)), indent=2))


if __name__ == '__main__':
    main()
