#!/usr/bin/env python3
"""Check the covariance split, retained low-band error, and center filter.

Matrix examples are abstract operator diagnostics. Full Wilson checks
verify exact center transformations, not a Yang--Mills low-band estimate.
"""
import json
import math
from pathlib import Path

import numpy as np
from scipy.linalg import eigh
from threadpoolctl import threadpool_limits

from probe_yang_mills_covariant_noise import geometry
from probe_yang_mills_energy_generator import gradients
from probe_yang_mills_linearized_blocking import qexp, qmul

ROOT = Path(__file__).resolve().parents[1]


def operator_checks():
    rows = []
    for n in (12, 20, 36):
        for epsilon in (1e-2, 1e-5, 1e-8):
            weights = np.full(n-1, .35); weights[-1] = epsilon
            h = np.diag(np.r_[np.ones(n-1), epsilon])
            for j, weight in enumerate(weights):
                h[j, j] += weight; h[j+1, j+1] += weight
                h[j, j+1] -= weight; h[j+1, j] -= weight
            eigen, vectors = eigh(h)
            assert eigen[0] > 0 and eigen[1] > .9
            alpha, row_bound = .4, .7
            eta = math.acosh(1+alpha/row_bound)
            for a, b in ((0, n//2), (1, n-2), (0, n-1)):
                distance = abs(a-b)
                time = eta*distance/(2*alpha)
                fa, fb = vectors[a]/np.sqrt(eigen), vectors[b]/np.sqrt(eigen)
                covariance = float(fa@fb)
                short = float((vectors[a]*vectors[b])@(-np.expm1(-time*eigen)/eigen))
                tail = float((fa*fb)@np.exp(-time*eigen))
                assert abs(short+tail-covariance) < 1e-11*(1+abs(covariance))
                low = eigen < alpha
                defect = float(np.linalg.norm(fa[low])*np.linalg.norm(fb[low]))
                bound = (1/alpha+np.linalg.norm(fa)*np.linalg.norm(fb))*math.exp(-eta*distance/2)+defect
                assert abs(covariance) <= bound+1e-12
                # This split keeps locality on the unprojected short-time kernel.
                short_bound = math.exp(-eta*distance)*math.expm1(alpha*time)/alpha
                assert abs(short) <= short_bound+1e-12
                rows.append(dict(size=n, slow_parameter=epsilon, global_gap=float(eigen[0]),
                    source_sites=[a, b], distance=distance, covariance=covariance,
                    exact_split_error=abs(short+tail-covariance), low_scalar_overlap_product=defect,
                    certified_formula_bound=bound))
    return rows


def center_checks():
    sites, edges, faces, _ = geometry(4)
    rng = np.random.default_rng(2026111601)
    records = []
    for case in range(8):
        field = qexp(rng.normal(size=(len(edges), 3)))
        hol, _, force = gradients(field, faces)
        original_windings = []
        for mu in range(4):
            p = np.array([1., 0., 0., 0.])
            for k in range(4):
                x = [0]*4; x[mu] = k
                p = qmul(p, field[edges[tuple(x), mu]])
            original_windings.append(p[0])
        for direction in range(4):
            transformed = field.copy()
            for x in sites:
                if x[direction] == 3:
                    transformed[edges[x, direction]] *= -1
            th, _, tf = gradients(transformed, faces)
            error = float(np.max(abs(th-hol)))
            force_error = float(np.max(abs(tf-force)))
            assert error < 1e-13 and force_error < 1e-12
            winding_error = 0.
            for mu in range(4):
                p = np.array([1., 0., 0., 0.])
                for k in range(4):
                    x = [0]*4; x[mu] = k
                    p = qmul(p, transformed[edges[tuple(x), mu]])
                expected = original_windings[mu]*(-1 if mu == direction else 1)
                winding_error = max(winding_error, abs(p[0]-expected))
            assert winding_error < 1e-13
            records.append(dict(case=case, direction=direction, plaquette_error=error,
                                left_force_error=force_error, winding_character_error=winding_error))
    return records


def main():
    with threadpool_limits(limits=1):
        matrices = operator_checks()
        centers = center_checks()
    # A small GRADIENT projection alone misses inverse-energy covariance.
    counterexamples = [dict(eigenvalue=e, low_gradient_norm_squared=e,
                           low_scalar_norm_squared=1, covariance=1)
                       for e in (1e-2, 1e-6, 1e-12)]
    data = dict(status='PASS', operator_cases=matrices, full_wilson_center_cases=centers,
        gradient_overlap_counterexamples=counterexamples,
        yang_mills_low_scalar_overlap_proved=False,
        global_auxiliary_gap_proved=False, physical_mass_gap_proved=False,
        continuum_uniformity_proved=False, lean_formalized=False)
    output = ROOT/'tmp/ym-local-spectral-bridge-diagnostic.json'
    output.write_text(json.dumps(data, indent=2)+'\n')
    print(json.dumps(dict(status='PASS', operator_cases=len(matrices), center_cases=len(centers),
                          output=str(output))), flush=True)


if __name__ == '__main__':
    main()
