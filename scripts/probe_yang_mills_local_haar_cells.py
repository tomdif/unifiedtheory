#!/usr/bin/env python3
"""Direct local Haar cells and exact normalization diagnostics.

Positive model kernels below are algebra tests, not the Wilson vacuum.
"""
import json
import math
import numpy as np
from threadpoolctl import threadpool_limits

from probe_yang_mills_connected_cubic import ROOT
from probe_yang_mills_positive_vacuum_cells import chart


def sharp_angle_cases():
    rows = []
    for ratio in (1.1, 2., 10., 100.):
        weights = np.array([ratio/(1+ratio), 1/(1+ratio)])
        values = np.array([1., ratio])
        e0 = np.sqrt(weights)
        eh = values*e0/np.sqrt(weights@values**2)
        F0 = np.outer(e0, e0); Gh = np.outer(eh, eh)
        kappa = (ratio-1)/(ratio+1)
        angle = float(np.linalg.norm(Gh-F0, 2))
        actual = weights*values**2/(weights@values**2)
        tv = .5*float(np.sum(abs(actual-weights)))
        assert abs(angle-kappa) < 2e-14 and abs(tv-kappa) < 2e-14
        assert np.linalg.norm(Gh@eh-eh) < 3e-15
        assert np.linalg.norm(F0@e0-e0) < 3e-15
        rows.append(dict(h_ratio=ratio, projection_distance=angle,
                         conditional_total_variation=tv, sharp_tanh_bound=kappa,
                         actual_normalized_probabilities=actual.tolist()))
    return rows


def cell_moments(k, beta):
    nodes, ws = np.polynomial.legendre.leggauss(3)
    q = np.array(np.meshgrid(nodes, nodes, nodes, indexing='ij')).reshape(3, -1).T
    qw = np.prod(np.array(np.meshgrid(ws, ws, ws, indexing='ij')), axis=0).ravel()/k**3
    centers = -1+(np.arange(k)+.5)*2/k
    centers = np.array(np.meshgrid(centers, centers, centers, indexing='ij')).reshape(3, -1).T
    x = centers[:, None, :]+q[None, :, :]/k
    jac = (1+np.sum(x*x, axis=-1))**-2/(2*math.pi**2)
    weights = jac*qw
    all_moments, maxima = [], []
    for i in range(4):
        for sign in (-1, 1):
            real = chart(x, i, sign)[..., 0]
            c, s = np.cosh(beta*real), np.sinh(beta*real)
            all_moments.append(np.column_stack((np.sum(weights, axis=1),
                np.sum(weights*c, axis=1), np.sum(weights*s, axis=1),
                np.sum(weights*c*c, axis=1), np.sum(weights*s*s, axis=1),
                np.sum(weights*c*s, axis=1))))
            maxima.append(np.column_stack((c.min(axis=1), c.max(axis=1))))
    moments = np.concatenate(all_moments)
    return moments/moments[:, 0].sum(), np.concatenate(maxima)


def direct_haar_cases():
    rows = []
    for beta, k in ((.2, 4), (.2, 8), (1., 8), (1., 16), (4., 16), (4., 32)):
        m, extrema = cell_moments(k, beta)
        Z = float(m[:, 3].sum()); Y = float(m[:, 4].sum())
        assert abs(Z-Y-1) < 3e-14
        cellmass = m[:, 0]
        first = np.column_stack((m[:, 1]/math.sqrt(Z), m[:, 2]/math.sqrt(Y)))
        gram = first.T@(first/cellmass[:, None])
        residual = np.eye(2)-gram
        eigenvalue = Y/Z
        eig = np.diag([1., eigenvalue])
        actual_rho2 = max(0., float(np.linalg.eigvalsh(eig@residual@eig)[-1]))
        d = 2/k; D0 = math.exp(2*math.sqrt(3)*d)
        bound = 81*D0*beta*d*d/math.pi**2
        assert actual_rho2 <= bound+1e-13
        alpha = float(residual[0, 0])
        assert alpha <= actual_rho2+1e-13
        compressed = np.diag([1., math.sqrt(eigenvalue)])@gram@np.diag([1., math.sqrt(eigenvalue)])
        top = float(np.linalg.eigvalsh(compressed)[-1])
        assert top >= 1-alpha-1e-13
        angles = np.sqrt(np.maximum(0., 1-m[:, 1]**2/(m[:, 0]*m[:, 3])))
        ratio_bounds = (extrema[:, 1]-extrema[:, 0])/(extrema[:, 1]+extrema[:, 0])
        assert np.max(angles-ratio_bounds) < 2e-12
        kappa = math.tanh(3*math.sqrt(3)*beta*d/2)
        assert float(angles.max()) <= kappa+1e-12
        rows.append(dict(model='Positive rank-two Haar quadrature, not Wilson vacuum',
            beta=beta, subdivisions=k, fiber_rank=len(cellmass),
            direct_transfer_error_squared=actual_rho2, direct_haar_bound_squared=bound,
            actual_vacuum_loss_squared=alpha, compressed_top=top,
            compressed_top_lower=1-alpha,
            maximum_weighted_vs_haar_cell_angle=float(angles.max()),
            worst_case_tanh_ceiling=kappa))
    return rows


def perron_switch_cases():
    a = np.array([1., 1., 0., 0.])/math.sqrt(2)
    ap = np.array([1., -1., 0., 0.])/math.sqrt(2)
    b = np.array([0., 0., 1., 1.])/math.sqrt(2)
    F0 = np.outer(a, a)+np.outer(b, b)
    Q = np.eye(4)-F0
    rows = []
    for phi in (.25, .125, .0625, .03125):
        delta, epsilon = phi**4, phi**8
        u = math.cos(phi)*a+math.sin(phi)*ap
        R = np.outer(u, u)+(1-delta)*np.outer(b, b)+epsilon*(np.outer(u, b)+np.outer(b, u))
        lam = 1-delta/2+math.sqrt(delta*delta+4*epsilon*epsilon)/2
        T = R/lam
        theta = .5*math.atan2(2*epsilon, delta)
        chi = .5*math.atan2(2*epsilon*math.cos(phi), math.sin(phi)**2-delta)
        h = math.cos(theta)*u+math.sin(theta)*b
        hc = math.sin(chi)*a+math.cos(chi)*b
        C = F0@T@F0
        top = float(np.linalg.eigvalsh(C)[-1])
        assert np.min(R) > 0 and np.linalg.eigvalsh(T)[0] > -1e-14
        assert np.linalg.norm(T@h-h) < 2e-14
        assert np.linalg.norm(C@hc-top*hc) < 2e-14
        rho = float(np.linalg.norm(Q@T, 2))
        formula = math.sin(phi)*math.sqrt(1+epsilon*epsilon)/lam
        assert abs(rho-formula) < 2e-14
        alpha = float(np.linalg.norm(Q@h)**2)
        assert top >= 1-alpha-2e-14
        overlap = float(h@hc)
        assert overlap <= 3*phi**4
        # Exact weighted cell projection preserves h, unlike its Haar surrogate.
        Gh = np.outer(u, u)+np.outer(b, b)
        assert np.linalg.norm(Gh@h-h) < 2e-14
        assert abs(np.linalg.norm(Gh-F0, 2)-math.sin(phi)) < 2e-14
        rows.append(dict(model='Strictly positive four-state transfer, not Wilson',
            phi=phi, minimum_kernel_entry=float(R.min()), transfer_error=rho,
            exact_error_formula=formula, vacuum_loss_squared=alpha,
            original_to_compressed_vacuum_overlap=overlap,
            original_first_cell_mass=math.cos(theta)**2,
            normalized_compressed_first_cell_mass=math.sin(chi)**2,
            compressed_eigenvalue=top, top_lower=1-alpha,
            exact_weighted_to_haar_projection_distance=math.sin(phi)))
    return rows


def main():
    with threadpool_limits(limits=1):
        cases = dict(sharp_angle=sharp_angle_cases(), direct_haar=direct_haar_cases(),
                     perron_switch=perron_switch_cases())
    report = dict(status='PASS', counts={k: len(v) for k, v in cases.items()},
        total_high_level_checks=sum(map(len, cases.values())), cases=cases,
        scope='Analytical actual-Wilson theorem; labeled models test angle, normalization and compression algebra only.')
    (ROOT/'tmp/ym-local-haar-cells-diagnostic.json').write_text(json.dumps(report, indent=2)+'\n')
    print(json.dumps({k: v for k, v in report.items() if k != 'cases'}))


if __name__ == '__main__':
    main()
