#!/usr/bin/env python3
"""Check the explicit discrete Sobolev and l3 gauge-chamber certificates."""
import json
import math

import numpy as np
from scipy import linalg
from threadpoolctl import threadpool_limits

from probe_yang_mills_connected_cubic import ROOT
from probe_yang_mills_transverse_correction import transverse_model
from check_yang_mills_transverse_jacobian import orbit_derivative

SOB = 2/math.sqrt(3)
EDGE_SOB = 4/3**(1/3)


def sobolev_checks():
    rng = np.random.default_rng(2026111617); rows = []
    for n in (2, 3, 5, 8):
        for trial in range(4):
            a = np.zeros((n+2, n+2, n+2, 3))
            a[1:-1, 1:-1, 1:-1] = rng.normal(size=(n, n, n, 3))
            if trial == 0:
                a[1:-1, 1:-1, 1:-1] = [1, 0, 0]
            norm = np.linalg.norm(a, axis=-1)
            energy = sum(float(np.sum(np.diff(a, axis=mu)**2)) for mu in range(3))
            l6 = float(np.sum(norm**6)**(1/6))
            u = norm**4
            variation = sum(float(np.sum(abs(np.diff(u, axis=mu)))) for mu in range(3))
            l32 = float(np.sum(u**1.5)**(2/3))
            H6 = 0.
            for mu in range(3):
                left = [slice(None)]*4; right = left.copy()
                left[mu] = slice(0, -1); right[mu] = slice(1, None)
                H6 += float(np.sum(np.linalg.norm(a[tuple(left)]+a[tuple(right)], axis=-1)**6))
            assert l32 <= variation/6+2e-10
            assert l6 <= SOB*math.sqrt(energy)+1e-12
            assert H6**(1/6) <= EDGE_SOB*math.sqrt(energy)+1e-12
            rows.append(dict(side=n, trial=trial, l1_Sobolev_ratio=l32/variation,
                             l2_Sobolev_ratio=l6/math.sqrt(energy),
                             edge_sum_Sobolev_ratio=H6**(1/6)/math.sqrt(energy)))
    return rows


def chamber_checks():
    rng = np.random.default_rng(2026111618); rows = []
    rho = .25; margin = 1-EDGE_SOB*rho-rho*rho/2
    assert margin > 0
    for n in (2, 3, 4):
        data = transverse_model(n); d = data['geometry']; Q = data['modes']
        D = np.kron(d['D'].toarray(), np.eye(3)); G = D.T@D
        chol = linalg.cholesky(G, lower=True)
        invchol = linalg.solve_triangular(chol, np.eye(len(chol)), lower=True)
        for trial in range(4):
            X = Q@rng.normal(size=(Q.shape[1], 3))
            X *= rho/(np.sum(np.linalg.norm(X, axis=1)**3)**(1/3))
            F = D.T@orbit_derivative(X, d)
            actual = float(linalg.eigvalsh(invchol@F@invchol.T)[0])
            maxfield = float(np.max(np.linalg.norm(X, axis=1)))
            stronger_margin = 1-EDGE_SOB*rho-maxfield*maxfield/2
            assert actual >= stronger_margin-3e-12
            rows.append(dict(side=n, trial=trial, l3_norm=rho,
                             l2_norm=float(np.linalg.norm(X)),
                             maximum_link_norm=maxfield, relative_FP_minimum=actual,
                             certified_lower=stronger_margin, uniform_l3_ball_lower=margin))
    return rows


def main():
    with threadpool_limits(limits=1):
        data = dict(status='PASS', exact_Sobolev_constant=SOB,
                    exact_edge_Sobolev_constant=EDGE_SOB,
                    Sobolev_cases=sobolev_checks(), l3_chamber_cases=chamber_checks())
    path = ROOT/'tmp/ym-critical-chamber-checks.json'
    path.write_text(json.dumps(data, indent=2)+'\n')
    print(json.dumps(dict(status='PASS', cases=28, path=str(path))))


if __name__ == '__main__':
    main()
