#!/usr/bin/env python3
"""Falsification search for a nonlinear six-staple rotation frame.

This samples the exact normalized SU(2) Haar mean I_2(k)/I_1(k).
It is not a rigorous bound, a lattice measure simulation, or a mass-gap test.
The target staple is fixed at 1; all five other unit staples are rotated.
Selected candidates are independently reevaluated with 70-digit arithmetic.
"""
from __future__ import annotations

import hashlib
import json
from pathlib import Path

import mpmath as mp
import numpy as np
from scipy.optimize import least_squares
from scipy.special import ive

ROOT = Path(__file__).resolve().parents[1]
SEED = 20261112


def normalize(x):
    a = np.asarray(x).reshape(5, 4)
    norms = np.linalg.norm(a, axis=1, keepdims=True)
    if np.any(norms < 1e-14):
        raise ValueError("Degenerate staple parametrization")
    return a / norms


def mean_probe(beta, a):
    r = np.linalg.norm(a, axis=-1)
    k = 2 * beta * r
    coefficient = np.empty_like(r)
    small = k < 1e-3
    # I_2(k)/(r I_1(k)) = beta/2 - beta^3*r^2/12 + beta^5*r^4/48 + O(k^6).
    coefficient[small] = beta / 2 * (1 - k[small] ** 2 / 24 + k[small] ** 4 / 384)
    coefficient[~small] = ive(2, k[~small]) / ive(1, k[~small]) / r[~small]
    return coefficient * a[..., 0]


def left_axis(v, axis):
    # Quaternion i*v, j*v, or k*v in (real,i,j,k) coordinates.
    w, x, y, z = v
    return np.array([[-x, w, -z, y], [-y, z, w, -x], [-z, -y, x, w]])[axis]


def residual(beta, t, x):
    v = normalize(x)
    total = v.sum(axis=0) + np.array([1., 0., 0., 0.])
    c, s = (1 - t*t) / (1 + t*t), 2*t / (1 + t*t)
    changes = np.array([(c - 1)*u + sign*s*left_axis(u, axis)
                        for u in v for axis in range(3) for sign in [-1, 1]])
    # Difference of 2-2*mean; the constant cancels before evaluation.
    return -2 * (mean_probe(beta, total + changes) - mean_probe(beta, total[None, :])[0]) / t**2


def high_precision_energy(beta, t, v):
    mp.mp.dps = 70
    b, t = mp.mpf(str(beta)), mp.mpf(str(t))
    vv = [[mp.mpf(str(x)) for x in row] for row in v]
    vv = [[x / mp.sqrt(sum(y*y for y in row)) for x in row] for row in vv]
    a = [sum(row[j] for row in vv) + (1 if j == 0 else 0) for j in range(4)]

    def mean(z):
        r = mp.sqrt(sum(x*x for x in z))
        return mp.mpf(0) if not r else mp.besseli(2, 2*b*r) / mp.besseli(1, 2*b*r) * z[0] / r

    c, s = (1-t*t)/(1+t*t), 2*t/(1+t*t)
    base, energy = mean(a), mp.mpf(0)
    for row in vv:
        w, x, y, z = row
        for tangent in [[-x, w, -z, y], [-y, z, w, -x], [-z, -y, x, w]]:
            for sign in [-1, 1]:
                changed = [a[j] + (c-1)*row[j] + sign*s*tangent[j] for j in range(4)]
                energy += (-2*(mean(changed)-base)/t**2)**2
    return energy


def main():
    rng = np.random.default_rng(SEED)
    results = []
    for beta in [1., 3., 10., 30., 100.]:
        t = 1/(1+12*beta)
        starts = []
        for bits in range(32):
            v = np.zeros((5, 4))
            v[:, 0] = [1 if bits & (1 << i) else -1 for i in range(5)]
            starts.append(v)
        angles = 2*np.pi*np.arange(5)/5
        starts.append(np.column_stack([np.cos(angles), np.sin(angles), np.zeros((5, 2))]))
        starts += [normalize(rng.normal(size=(5, 4))) for _ in range(128)]
        scores = [(float(np.dot(r := residual(beta, t, v), r)), v) for v in starts]
        optimization = []
        for v in starts[-6:]:
            opt = least_squares(lambda x: residual(beta, t, x), v.ravel(), max_nfev=250,
                                ftol=1e-10, xtol=1e-10, gtol=1e-10)
            candidate = normalize(opt.x)
            rr = residual(beta, t, candidate)
            scores.append((float(rr @ rr), candidate))
            optimization.append({"success": bool(opt.success), "evaluations": opt.nfev,
                                 "status": int(opt.status), "scaled_energy": float(rr @ rr)})
        best, v = min(scores, key=lambda item: item[0])
        high = high_precision_energy(beta, t, v)
        discrepancy = abs(float(high)-best) / max(1., abs(float(high)))
        if discrepancy > 2e-7:
            raise AssertionError(f"Independent evaluation differs at beta={beta}: {discrepancy}")
        results.append({"beta": beta, "rotation_parameter": t,
                        "sampled_configurations": len(starts), "optimization": optimization,
                        "lowest_found_sum_squared_changes_over_t4": best,
                        "high_precision_value": str(high), "relative_discrepancy": discrepancy,
                        "five_other_staples": v.tolist()})
    record = {"status": "diagnostic_completed", "seed": SEED,
              "mass_gap_proved": False, "uniform_frame_bound_proved": False,
              "scope": "Numerical falsification search on six unit quaternion staple vectors",
              "source_sha256": hashlib.sha256(Path(__file__).read_bytes()).hexdigest(),
              "rotation_count": 30, "arithmetic_check_digits": 70,
              "limitations": ["Finite search cannot establish any positive infimum.",
                              "No lattice realization or interacting-law probability is computed.",
                              "An optimizer may stop at a local minimum or its evaluation limit.",
                              "Only beta in the recorded list and one rotation scale per beta are tested."],
              "results": results}
    path = ROOT / "data/yang_mills_response_frame_probe.json"
    path.write_text(json.dumps(record, indent=2) + "\n")
    print(json.dumps({"record": str(path), "best_scaled_energies":
                      {str(r["beta"]): r["lowest_found_sum_squared_changes_over_t4"] for r in results}}))


if __name__ == "__main__":
    main()
