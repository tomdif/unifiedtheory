#!/usr/bin/env python3
"""Exploratory index-one stationary search for the3D SU2 Wilson action.

The search reflects the force in the lowest augmented-Hessian direction.
Numerical convergence and inertia are diagnostics, never existence proofs.
"""
import argparse
import json
from pathlib import Path

import numpy as np
from scipy.linalg import eigh
from scipy.sparse.linalg import eigsh, spsolve
from threadpoolctl import threadpool_limits

from probe_yang_mills_reflection_critical import lattice, hessian_matrix
from probe_yang_mills_static_extension import gauge_derivative
from probe_yang_mills_energy_generator import gradients
from probe_yang_mills_linearized_blocking import qexp, qmul

ROOT = Path(__file__).resolve().parents[1]


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument('--seed', type=int, default=1)
    parser.add_argument('--steps', type=int, default=2400)
    parser.add_argument('--resume', action='store_true')
    args = parser.parse_args()
    rng = np.random.default_rng(2026111600+args.seed)
    sites, edges, faces, targets, _ = lattice(4)
    if args.resume:
        field = np.load(ROOT/f'tmp/ym-index-one-search-{args.seed}.npy')
    else:
        field = np.load(ROOT/'tmp/ym-reflection-relaxed-4.npy')
        field = qmul(qexp(.06*rng.normal(size=(len(edges), 3))), field)
    lowest = rng.normal(size=3*len(edges))
    history = []
    with threadpool_limits(limits=1):
        _, _, force = gradients(field, faces)
        for step in range(args.steps):
            hol, force, hessian = hessian_matrix(field, faces)
            d = gauge_derivative(field, targets, len(sites))
            augmented = hessian+d@d.T
            vals, vectors = eigsh(augmented, k=1, which='SA', v0=lowest, tol=2e-8)
            lowest = vectors[:, 0]
            norm = float(np.linalg.norm(force))
            if step % 50 == 0 or norm < 2e-6:
                row = dict(step=step, action=float(np.sum(1-hol[:, 0])),
                           force_norm=norm, lowest_augmented=float(vals[0]))
                history.append(row); print(json.dumps(row), flush=True)
            if norm < 2e-6:
                break
            direction = -force.ravel()+2*float(lowest@force.ravel())*lowest
            field = qmul(qexp(.075*direction.reshape(-1, 3)), field)
            field /= np.linalg.norm(field, axis=1)[:, None]
        # Precondition the very soft translation directions while keeping
        # ascent only in the lowest mode. This is still a proposal method.
        if np.linalg.norm(force) < .05:
            for iteration in range(120):
                hol, force, hessian = hessian_matrix(field, faces)
                old = float(np.linalg.norm(force))
                if old < 2e-12:
                    break
                d = gauge_derivative(field, targets, len(sites))
                values, vectors = eigh((hessian+d@d.T).toarray())
                projected = vectors.T@force.ravel()
                projected[0] *= -1
                direction = -(vectors@(projected/np.maximum(abs(values), 1e-5))).reshape(-1, 3)
                scale = min(1., .2/max(np.linalg.norm(direction), 1e-30))
                if iteration % 10 == 0:
                    print(json.dumps(dict(refinement=iteration, action=float(np.sum(1-hol[:, 0])),
                        force_norm=old, second_eigenvalue=float(values[1]), step_scale=scale)), flush=True)
                if values[1] < -1e-6:
                    field = qmul(qexp(scale*direction), field)
                    continue
                accepted = False
                for _ in range(20):
                    trial = qmul(qexp(scale*direction), field)
                    _, _, trial_force = gradients(trial, faces)
                    if np.linalg.norm(trial_force) < old:
                        field = trial; accepted = True; break
                    scale *= .5
                if not accepted:
                    break
        hol, force, hessian = hessian_matrix(field, faces)
        d = gauge_derivative(field, targets, len(sites))
        augmented_spectrum = eigh((hessian+d@d.T).toarray(), eigvals_only=True)
        color = eigh((d.T@d).toarray(), eigvals_only=True, subset_by_index=[0, 2])
        spectrum = eigh(hessian.toarray(), eigvals_only=True)
    result = dict(status='DIAGNOSTIC_ONLY', seed=args.seed, history=history,
        action=float(np.sum(1-hol[:, 0])), force_norm=float(np.linalg.norm(force)),
        maximum_plaquette_angle=float(np.max(np.arccos(np.clip(hol[:, 0], -1, 1)))),
        negative_eigenvalues=spectrum[spectrum < -1e-7].tolist(),
        lowest_augmented_eigenvalues=augmented_spectrum[:10].tolist(),
        smallest_color_eigenvalues=color.tolist(), exact_critical_field_certified=False,
        exact_morse_index_certified=False, physical_mass_gap_proved=False)
    output = ROOT/f'tmp/ym-index-one-search-{args.seed}.json'
    output.write_text(json.dumps(result, indent=2)+'\n')
    np.save(ROOT/f'tmp/ym-index-one-search-{args.seed}.npy', field)
    print(json.dumps({k: v for k, v in result.items() if k != 'history'}), flush=True)


if __name__ == '__main__':
    main()
