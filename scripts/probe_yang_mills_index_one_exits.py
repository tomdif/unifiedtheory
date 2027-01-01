#!/usr/bin/env python3
"""Propose descending exit paths and exact-flat endpoint approximations.

This floating-point search makes proposals only. A separate interval
checker must certify every segment before a bypass is asserted.
"""
import json
from pathlib import Path
import numpy as np
from threadpoolctl import threadpool_limits
from probe_yang_mills_reflection_critical import lattice
from probe_yang_mills_energy_generator import gradients
from probe_yang_mills_linearized_blocking import qexp, qmul, qinv

ROOT = Path(__file__).resolve().parents[1]


def flat_approximation(field):
    sites, edges, _, targets, _ = lattice(4)
    gauges = np.zeros((len(sites), 4)); gauges[0, 0] = 1
    index = {x: j for j, x in enumerate(sites)}
    for j, x in enumerate(sites[1:], 1):
        mu = next(k for k in range(3) if x[k] > 0)
        y = list(x); y[mu] -= 1; y = tuple(y)
        gauges[j] = qmul(gauges[index[y]], field[edges[y, mu]])
    winds = []
    for mu in range(3):
        p = np.array([1., 0., 0., 0.])
        for k in range(4):
            x = [0]*3; x[mu] = k
            p = qmul(p, field[edges[tuple(x), mu]])
        winds.append(p)
    winds = np.array(winds)
    _, _, axes = np.linalg.svd(winds[:, 1:], full_matrices=False)
    axis = axes[0]
    angles = np.arctan2(winds[:, 1:]@axis, winds[:, 0])
    commuting = qexp(angles[:, None]*axis)
    flat = np.zeros_like(field)
    for x in sites:
        for mu in range(3):
            e = edges[x, mu]
            h = commuting[mu] if x[mu] == 3 else np.array([1., 0., 0., 0.])
            flat[e] = qmul(qmul(qinv(gauges[e//3]), h), gauges[targets[e]])
    return flat, gauges, axis, np.column_stack((np.cos(angles), np.sin(angles)))


def main():
    certificate = json.loads((ROOT/'tmp/ym-index-one-exact-certificate.json').read_text())
    base = np.array(certificate['integer_field'], dtype=float)
    base /= np.linalg.norm(base, axis=1)[:, None]
    frame = np.array(certificate['augmented_certificate']['integer_frame'], dtype=float)
    vector = frame[:, 0].reshape(-1, 3)
    vector /= np.linalg.norm(vector)
    _, _, faces, _, _ = lattice(4)
    reports = []
    with threadpool_limits(limits=1):
        for sign in (-1, 1):
            field = qmul(qexp(sign*.002*vector), base)
            path = [field.copy()]
            initial = float(np.sum(1-gradients(field, faces)[0][:, 0]))
            for step in range(12000):
                hol, _, force = gradients(field, faces)
                action = float(np.sum(1-hol[:, 0]))
                if step % 500 == 0:
                    print(json.dumps(dict(sign=sign, step=step, action=action,
                                          force_norm=float(np.linalg.norm(force)))), flush=True)
                if action < 1e-9:
                    break
                trial = qmul(qexp(-force/16), field)
                trial /= np.linalg.norm(trial, axis=1)[:, None]
                # Store all steps: their squared lengths have a uniform
                # exact descent margin and the interval checker may thin.
                field = trial
                path.append(field.copy())
            action = float(np.sum(1-gradients(field, faces)[0][:, 0]))
            flat, gauges, axis, angles = flat_approximation(field)
            distance = np.linalg.norm(2*np.arcsin(np.minimum(1, np.linalg.norm(flat-field, axis=1)/2)))
            np.savez_compressed(ROOT/f'tmp/ym-index-one-exit-{sign}.npz', path=np.array(path),
                                gauges=gauges, axis=axis, angles=angles)
            record = dict(sign=sign, steps=len(path)-1, initial_action=initial, final_action=action,
                flat_endpoint_distance=float(distance), flat_join_action_bound=float(8*distance**2),
                exact_path_certified=False, physical_mass_gap_proved=False)
            reports.append(record); print(json.dumps(record), flush=True)
    (ROOT/'tmp/ym-index-one-exits-diagnostic.json').write_text(json.dumps(reports, indent=2)+'\n')


if __name__ == '__main__':
    main()
