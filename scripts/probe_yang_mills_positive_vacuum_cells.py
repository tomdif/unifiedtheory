#!/usr/bin/env python3
"""Positive vacuum cells: chart, original-word, and exact model diagnostics.

The rank-two model is not the original Wilson vacuum. It tests the
normalization, positive projection, and fast/Schur algebra independently.
"""
import json
import math
import numpy as np
from scipy.special import logsumexp
from threadpoolctl import threadpool_limits

from probe_yang_mills_connected_cubic import ROOT
from probe_yang_mills_reflection_critical import lattice
from probe_yang_mills_linearized_blocking import qexp, qmul, qinv
from probe_yang_mills_swarm_actual_vacuum import words


def chart(x, i, sign):
    q = np.empty(x.shape[:-1]+(4,))
    q[..., i] = sign
    q[..., [j for j in range(4) if j != i]] = x
    return q/np.sqrt(1+np.sum(x*x, axis=-1))[..., None]


def chart_cases():
    rng = np.random.default_rng(2026112301)
    rows = []
    for i in range(4):
        for sign in (-1, 1):
            x = rng.uniform(-1, 1, 3)
            r2 = float(x@x)
            metric = np.eye(3)/(1+r2)-np.outer(x, x)/(1+r2)**2
            step = 1e-6
            derivative = np.column_stack([(chart(x+step*v, i, sign)-chart(x-step*v, i, sign))/(2*step)
                                          for v in np.eye(3)])
            error = float(np.linalg.norm(derivative.T@derivative-metric))
            jac = float(np.sqrt(np.linalg.det(metric)))
            assert error < 3e-10
            assert abs(jac-(1+r2)**-2) < 1e-14
            assert np.linalg.norm(derivative, 2) <= 1+1e-10
            logjac_gradient = 4*np.linalg.norm(x)/(1+r2)
            assert logjac_gradient <= 2+1e-14
            rows.append(dict(patch=i, sign=sign, metric_error=error,
                             haar_jacobian=jac, log_jacobian_gradient=logjac_gradient))
    return rows


def original_word_cases():
    rng = np.random.default_rng(2026112302)
    _, edges, faces, _, _ = lattice(4, 3)
    rows = []
    field = qexp(rng.normal(size=(len(edges), 3)))
    # A positive finite temporal mixture has exactly the true Perron
    # representation's linkwise structure. It is NOT claimed to be h/w.
    latent = qexp(rng.normal(size=(13, len(edges), 3)))
    for beta in (.2, 1., 4.):
        weights = np.exp(beta*np.einsum('ei,sei->s', field, latent)-
                         logsumexp(beta*np.einsum('ei,sei->s', field, latent)))
        temporal_mean = np.einsum('s,sei->ei', weights, latent)
        for mu in range(3):
            x = [0, 0, 0]; x[mu] = 3
            e = edges[tuple(x), mu]
            touching = faces[np.any(faces == e, axis=1)]
            assert len(touching) == 4
            tangent = np.array([qmul(field[e], np.r_[0., v]) for v in np.eye(3)])
            grad_r = beta*tangent@temporal_mean[e]
            grad_s = []
            for v in np.eye(3):
                step = 1e-6
                fp, fm = field.copy(), field.copy()
                fp[e] = qmul(fp[e], qexp(step*v))
                fm[e] = qmul(fm[e], qexp(-step*v))
                grad_s.append((np.sum(1-words(fp, touching)[:, 0])-
                               np.sum(1-words(fm, touching)[:, 0]))/(2*step))
            grad_s = np.array(grad_s)
            grad_logpi = -beta*grad_s+2*grad_r
            assert np.linalg.norm(grad_s) <= 4+1e-8
            assert np.linalg.norm(grad_r) <= beta+1e-10
            assert np.linalg.norm(grad_logpi) <= 6*beta+1e-8
            rows.append(dict(beta=beta, seam_mu=mu, spatial_word_gradient=float(np.linalg.norm(grad_s)),
                temporal_mixture_gradient=float(np.linalg.norm(grad_r)),
                total_logdensity_gradient=float(np.linalg.norm(grad_logpi)), ceiling=6*beta,
                scope='Original spatial words plus a positive temporal-mixture structure; not computed Wilson h'))
    return rows


def cell_integrals(k, beta):
    # Integrate cosh/sinh moments on every chart cell. The resulting
    # quadrature defines an exact finite positive rank-two transfer.
    nodes, ws = np.polynomial.legendre.leggauss(3)
    q = np.array(np.meshgrid(nodes, nodes, nodes, indexing='ij')).reshape(3, -1).T
    qw = np.prod(np.array(np.meshgrid(ws, ws, ws, indexing='ij')), axis=0).ravel()/k**3
    centers = -1+(np.arange(k)+.5)*2/k
    centers = np.array(np.meshgrid(centers, centers, centers, indexing='ij')).reshape(3, -1).T
    x = centers[:, None, :]+q[None, :, :]/k
    jac = (1+np.sum(x*x, axis=-1))**-2/(2*math.pi**2)
    weights = jac*qw
    result = []
    for i in range(4):
        for sign in (-1, 1):
            real = chart(x, i, sign)[..., 0]
            c, s = np.cosh(beta*real), np.sinh(beta*real)
            result.append(np.column_stack((np.sum(weights, axis=1),
                np.sum(weights*c*c, axis=1), np.sum(weights*s*s, axis=1),
                np.sum(weights*c*s, axis=1))))
    moments = np.concatenate(result)
    return moments/moments[:, 0].sum()


def positive_projection_cases():
    rows = []
    for beta, k in ((.2, 4), (.2, 8), (1., 8), (1., 28), (2., 12), (2., 50)):
        moments = cell_integrals(k, beta)
        Z = float(moments[:, 1].sum()); Y = float(moments[:, 2].sum())
        assert abs(Z-Y-1) < 2e-14
        assert abs(moments[:, 3].sum()) < 1e-14
        eigenvalue = Y/Z
        cellmass = moments[:, 1]/Z
        # Normalized nonconstant mode v1=sqrt(Z/Y)tanh(beta Re q).
        cellfirst = moments[:, 3]/math.sqrt(Z*Y)
        retained_square = float(np.sum(cellfirst**2/cellmass))
        residual_square = max(0., 1-retained_square)
        retained, residual = math.sqrt(retained_square), math.sqrt(residual_square)
        eta = eigenvalue*residual
        d = 2/k
        D = math.exp((6*beta+2)*math.sqrt(3)*d)
        theorem_square = 54*D*beta*d*d/math.pi**2
        assert eta*eta <= theorem_square+1e-13
        fast = 1-eigenvalue*residual_square
        assert fast >= 1-eta-1e-14
        P = eigenvalue*np.array([[retained_square, retained*residual],
                                [retained*residual, residual_square]])
        EPE = np.diag([eigenvalue*retained_square, 0.])
        approximation = float(np.linalg.norm(P-EPE, 2))
        assert approximation <= 2*eta+1e-14
        schur = eigenvalue**2*retained_square*residual_square/fast
        assert schur <= eta**2/(1-eta)+1e-14
        power_error = float(np.linalg.norm(np.linalg.matrix_power(P, 7)-np.linalg.matrix_power(EPE, 7), 2))
        assert power_error <= 14*eta+1e-14
        rows.append(dict(model='Exact quadrature positive rank-two transfer, not Wilson vacuum',
            beta=beta, subdivisions=k, fiber_rank=len(cellmass), exact_projection_preserves_vacuum=True,
            exact_eta=eta, theorem_eta_squared=theorem_square,
            actual_fast_compression_gap=fast, fast_gap_lower=1-eta,
            transfer_approximation_error=approximation, schur_correction=schur,
            schur_ceiling=eta**2/(1-eta), seven_step_error=power_error,
            normalized_mass_error=abs(float(cellmass.sum())-1)))
    return rows


def averaging_cases():
    # Circle analogue: translating an equal-cell conditional projection
    # and averaging gives Fourier eigenvalues sinc(pi*m/k)^2. This is
    # a diagnostic of lost idempotence/rank, not an SU2 gauge theorem.
    rows = []
    for k in (2, 3, 5):
        modes = np.arange(1, 4*k+1)
        eig = np.sinc(modes/k)**2
        assert np.all(eig >= 0) and np.all(eig <= 1)
        assert eig[0] > 0 and eig[0] < 1
        assert eig[k] > 0  # A nonzero mode beyond the original cell count.
        rows.append(dict(model='Circle translation-average analogy', cell_count=k,
            first_nontrivial_eigenvalue=float(eig[0]), idempotence_defect=float(eig[0]*(1-eig[0])),
            nonzero_mode_beyond_cell_count=float(eig[k])))
    return rows


def main():
    with threadpool_limits(limits=1):
        cases = dict(chart=chart_cases(), original_words=original_word_cases(),
                     positive_projection=positive_projection_cases(), gauge_averaging_analogy=averaging_cases())
    report = dict(status='PASS', counts={k: len(v) for k, v in cases.items()},
                  total_high_level_checks=sum(map(len, cases.values())), cases=cases,
                  scope='Actual theorem is analytic; labeled models test normalization and operator algebra only.')
    (ROOT/'tmp/ym-positive-vacuum-cells-diagnostic.json').write_text(json.dumps(report, indent=2)+'\n')
    print(json.dumps({k: v for k, v in report.items() if k != 'cases'}))


if __name__ == '__main__':
    main()
