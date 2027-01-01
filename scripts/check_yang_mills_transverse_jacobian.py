#!/usr/bin/env python3
"""Check the exact local orbit Jacobian, its expansion and uniform bounds."""
import json
import math

import numpy as np
from scipy import linalg
from threadpoolctl import threadpool_limits

from probe_yang_mills_connected_cubic import ROOT
from probe_yang_mills_transverse_correction import transverse_model
from probe_yang_mills_linearized_blocking import qexp, qmul, qinv
from probe_yang_mills_pinned_transfer import geometry


def cross(v):
    x, y, z = v
    return np.array([[0., -z, y], [z, 0., -x], [-y, x, 0.]])


def orbit_derivative(X, d):
    D = np.kron(d['D'].toarray(), np.eye(3)); H = abs(D)
    skew = linalg.block_diag(*[cross(x) for x in X])
    blocks = []
    for x in X:
        theta = np.linalg.norm(x); C = cross(x)
        if theta < 1e-4:
            coefficient = 1/3+theta*theta/45+2*theta**4/945
        else:
            coefficient = (1-theta/math.tan(theta))/(theta*theta)
        blocks.append(np.eye(3)+coefficient*(C@C))
    return linalg.block_diag(*blocks)@D-skew@H


def quaternion_log(U):
    radius = np.linalg.norm(U[:, 1:], axis=1)
    angle = np.arctan2(radius, U[:, 0]); ratio = np.ones_like(radius)
    np.divide(angle, radius, out=ratio, where=radius > 1e-15)
    return U[:, 1:]*ratio[:, None]


def numeric_orbit_derivative(X, d, step):
    interior = len(d['inside']); identity = np.array([1., 0., 0., 0.])
    U = qexp(X); columns = []
    for j in range(3*interior):
        a = np.zeros((interior, 3)); a.flat[j] = step
        def transformed(sign):
            gauges = np.vstack((qexp(sign*a), identity))
            result = qmul(qmul(gauges[d['source'][:d['count']]], U),
                          qinv(gauges[d['target'][:d['count']]]))
            return quaternion_log(result).reshape(-1)
        columns.append((transformed(1)-transformed(-1))/(2*step))
    return np.stack(columns, axis=1)


def jacobian_checks():
    rng = np.random.default_rng(2026111615); rows = []; chamber = []
    C_H = math.pi*math.sqrt(3)/2
    radius = .25; margin = 1-math.sqrt(2*C_H)*radius-radius*radius/2
    for n in (2, 3):
        data = transverse_model(n); d = data['geometry']; Q = data['modes']
        D = np.kron(d['D'].toarray(), np.eye(3)); G = D.T@D
        chol = linalg.cholesky(G, lower=True)
        invchol = linalg.solve_triangular(chol, np.eye(len(chol)), lower=True)
        for trial in range(4):
            X = Q@rng.normal(size=(Q.shape[1], 3)); X /= np.linalg.norm(X)
            coefficient = -float(np.sum(X*(data['metric']@X)))
            skew = linalg.block_diag(*[cross(x) for x in X])
            F1 = -D.T@skew@abs(D)
            F2 = D.T@(skew@skew)@D/3
            log_second = (-np.sum(X*X)/3+np.trace(linalg.solve(G, F2, assume_a='pos'))-
                          .5*np.trace(linalg.solve(G, F1, assume_a='pos')@
                                      linalg.solve(G, F1, assume_a='pos')))
            quadratic_error = abs(coefficient-log_second)
            assert quadratic_error < 3e-13
            for scale in (.025, .05, .1):
                A = orbit_derivative(scale*X, d); F = D.T@A
                numeric = numeric_orbit_derivative(scale*X, d, 2e-6)
                derivative_error = float(np.max(abs(A-numeric)))
                assert derivative_error < 5e-10
                symmetry_error = float(np.max(abs(F-F.T)))
                assert symmetry_error < 3e-13
                sign, logdet = np.linalg.slogdet(F); assert sign > 0
                norm = np.linalg.norm(scale*X, axis=1)
                logdensity = float(2*np.log(np.sinc(norm/math.pi)).sum()+logdet-
                                   np.linalg.slogdet(G)[1])
                remainder = abs(logdensity-scale*scale*coefficient)
                assert remainder < .02*scale**3
                # A second, full chart determinant uses Q and the
                # numerically differentiated orbit map, not det(D^T A).
                chart = np.column_stack((np.kron(Q, np.eye(3)), numeric))
                chart0 = np.column_stack((np.kron(Q, np.eye(3)), D))
                chart_logdet = np.linalg.slogdet(chart)[1]-np.linalg.slogdet(chart0)[1]
                FP_logdet = logdet-np.linalg.slogdet(G)[1]
                chart_error = abs(float(chart_logdet-FP_logdet))
                assert chart_error < 1e-8
                rows.append(dict(side=n, trial=trial, scale=scale,
                    orbit_derivative_error=derivative_error, FP_symmetry_error=symmetry_error,
                    quadratic_metric_error=quadratic_error, logdensity_remainder=remainder,
                    remainder_over_scale_cubed=remainder/scale**3,
                    full_chart_determinant_error=chart_error))
            F = D.T@orbit_derivative(radius*X, d)
            smallest = float(linalg.eigvalsh(invchol@F@invchol.T)[0])
            assert smallest >= margin-3e-13
            chamber.append(dict(side=n, trial=trial, norm=radius,
                                relative_FP_minimum=smallest, proven_uniform_lower=margin))
    return rows, chamber


def graph_bounds():
    rows = []; C_H = math.pi*math.sqrt(3)/2
    for n in (2, 3, 4, 5, 6, 8):
        d = geometry(n); D = d['D'].toarray(); H = abs(D); G = D.T@D
        inverse = linalg.inv(G)
        vertex_max = float(np.max(np.diag(inverse)))
        h_max = float(np.max(np.einsum('ij,ij->i', H@inverse, H)))
        M = H@inverse@D.T; projection = D@inverse@D.T
        metric = np.diag((1+2*np.diag(projection))/3)-M*M.T
        Q = linalg.qr(D, mode='full')[0][:, D.shape[1]:]
        eigen = linalg.eigvalsh(Q.T@metric@Q)
        assert vertex_max <= math.pi*math.sqrt(3)/8
        assert h_max <= C_H
        assert eigen[0] >= 1/3-2e-11 and eigen[-1] <= 1+C_H
        rows.append(dict(side=n, Dirichlet_Green_diagonal_max=vertex_max,
                         h_Green_h_max=h_max, actual_projected_metric_min=float(eigen[0]),
                         actual_projected_metric_max=float(eigen[-1]),
                         proven_metric_upper=1+C_H))
    return rows


def main():
    with threadpool_limits(limits=1):
        jacobian, chamber = jacobian_checks()
        results = dict(status='PASS', finite_field_Jacobian_cases=jacobian,
                       uniform_chamber_cases=chamber, graph_bound_cases=graph_bounds())
    path = ROOT/'tmp/ym-transverse-jacobian-checks.json'
    path.write_text(json.dumps(results, indent=2)+'\n')
    print(json.dumps(dict(status='PASS', cases=sum(len(v) for k, v in results.items() if k.endswith('_cases')),
                         path=str(path))))


if __name__ == '__main__':
    main()
