#!/usr/bin/env python3
"""Exact Gaussian sewing diagnostics; never an interacting mass-gap proof."""
import json
import math
from pathlib import Path

import numpy as np
import sympy as sp
from scipy import linalg
from threadpoolctl import threadpool_limits

from probe_yang_mills_linearized_blocking import qexp, qmul, qinv

RNG = np.random.default_rng(2026111617)


def spatial_action(u):
    value = 0.
    for mu in range(3):
        for nu in range(mu+1, 3):
            word = qmul(qmul(qmul(u[..., mu, :], np.roll(u[..., nu, :], -1, axis=mu)),
                               qinv(np.roll(u[..., mu, :], -1, axis=nu))), qinv(u[..., nu, :]))
            value += float(np.sum(1-word[..., 0]))
    return value


def hessian_cases():
    rows = []
    for n, mode in ((4, 1), (5, 1), (6, 2), (7, 1), (8, 3), (9, 2)):
        x = np.arange(n)[:, None, None]
        phi = np.broadcast_to(np.cos(2*math.pi*mode*x/n), (n, n, n)).copy()
        phi /= np.linalg.norm(phi)
        tangent = np.zeros((n, n, n, 3))
        tangent[..., 1] = phi
        divergence = sum(tangent[..., mu]-np.roll(tangent[..., mu], 1, axis=mu) for mu in range(3))
        assert np.max(abs(divergence)) < 1e-14
        lam = 4*math.sin(math.pi*mode/n)**2
        X, Y = RNG.normal(size=(2, 3))
        target = lam*(X@X+Y@Y)/4+np.sum((X-Y)**2)/2
        eps = .001
        z = np.zeros((n, n, n, 3, 3)); zz = z.copy()
        z[..., 1, :] = eps*phi[..., None]*X
        zz[..., 1, :] = eps*phi[..., None]*Y
        u, v = qexp(z), qexp(zz)
        actual = (.5*(spatial_action(u)+spatial_action(v))
                  +float(np.sum(1-qmul(u, qinv(v))[..., 0])))/eps**2
        error = abs(actual-target)
        assert error < 1e-5
        rows.append(dict(side=n, mode=mode, transverse_divergence=float(np.max(abs(divergence))),
                         full_quaternion_slab_Hessian_error=error,
                         scope='Original Hessian block; no periodic Wilson weak limit asserted'))
    return rows


def exact_schur_cases():
    rows = []
    for lam, N in ((sp.Rational(1, 5), 2), (sp.Rational(1, 5), 5),
                   (sp.Rational(1), 3), (sp.Rational(2), 4), (sp.Rational(3, 7), 7)):
        A = 1+lam/2
        H = sp.zeros(N+1)
        for i in range(N):
            H[i, i] += A; H[i+1, i+1] += A
            H[i, i+1] = H[i+1, i] = -1
        ii = list(range(1, N)); bb = [0, N]
        internal = H.extract(ii, ii)
        schur = H.extract(bb, bb)-H.extract(bb, ii)*internal.inv()*H.extract(ii, bb)
        u = [sp.Integer(1), 2*A]
        for j in range(2, N):
            u.append(2*A*u[-1]-u[-2])
        d, b = A-u[N-2]/u[N-1], 1/u[N-1]
        assert internal.det() == u[N-1]
        assert schur == sp.Matrix([[d, -b], [-b, d]])
        rows.append(dict(lambda_value=str(lam), steps=N, exact_internal_determinant=str(internal.det()),
                         exact_boundary_diagonal=str(d), exact_boundary_cross=str(-b)))
    return rows


def coefficients(lam, N):
    theta = 2*math.asinh(math.sqrt(lam)/2)
    omega = math.sinh(theta)
    d = omega/math.tanh(N*theta)
    b = omega/math.sinh(N*theta)
    log_c = (N-1)*math.log(2*math.pi)/2+.5*(math.log(omega)-math.log(math.sinh(N*theta)))
    return theta, omega, d, b, log_c


def sewing_cases():
    rows = []
    for lam, N, M in ((.01, 1, 2), (.1, 2, 5), (1., 3, 4), (2., 4, 6), (.003, 7, 9)):
        th, om, dn, bn, cn = coefficients(lam, N)
        _, _, dm, bm, cm = coefficients(lam, M)
        _, _, ds, bs, cs = coefficients(lam, N+M)
        errors = [abs(dn-bn*bn/(dn+dm)-ds), abs(dm-bm*bm/(dn+dm)-ds),
                  abs(bn*bm/(dn+dm)-bs), abs(cn+cm+.5*math.log(2*math.pi/(dn+dm))-cs)]
        vacuum_error = abs(dn-bn*bn/(dn+om)-om)
        root_error = abs(cn+.5*math.log(2*math.pi/(dn+om))-N*(math.log(2*math.pi)-th)/2)
        assert max(errors+[vacuum_error, root_error]) < 1e-12
        a = .013
        singlet_ratio = math.exp(-2*N*th)
        physical_error = abs(-math.log(singlet_ratio)/(N*a)-2*th/a)
        assert physical_error < 1e-11
        rows.append(dict(lambda_value=lam, first_length=N, second_length=M,
                         complete_sewing_error=max(errors), Perron_vector_error=vacuum_error,
                         log_Perron_root_error=root_error, singlet_ratio=singlet_ratio,
                         physical_rate_invariance_error=physical_error))
    return rows


def zero_cases():
    rows = []
    for N, M in ((1, 2), (2, 7), (5, 11)):
        dn, dm = sp.Rational(1, N), sp.Rational(1, M)
        diag = dn-dn**2/(dn+dm); cross = -dn*dm/(dn+dm)
        result = sp.Matrix([[diag, cross], [cross, dm-dm**2/(dn+dm)]])
        target = sp.Matrix([[1, -1], [-1, 1]])/(N+M)
        assert result == target and result*sp.ones(2, 1) == sp.zeros(2, 1)
        rows.append(dict(N=N, M=M, sewn_precision=str(result), constant_mode='exact zero',
                         scope='Zero-frequency kernel identity, no L2 Perron vacuum'))
    return rows


def mass_budget_cases():
    rows = []
    for q, r in ((.98, .7), (.9, .8), (.8, .4), (.99, .95)):
        O, _ = np.linalg.qr(RNG.normal(size=(5, 5)))
        G = np.diag([1., q, .2, .1, .01])
        T = O@np.diag([1., r, r/2, r/3, r/4])@O.T
        h = O[:, 0]
        v = np.array([-h[1], h[0], 0., 0., 0.]); v /= np.linalg.norm(v)
        norm = np.max(abs(linalg.eigvalsh(T-G)))
        assert abs(v@h) < 1e-14 and v@G@v >= q-1e-14 and v@T@v <= r+1e-14
        assert norm >= q-r-1e-14
        rows.append(dict(reference_singlet_ratio=q, actual_centered_ratio=r,
                         moving_vacuum_overlap=float(abs(h[0])), actual_operator_distance=float(norm),
                         necessary_distance=q-r, scope='Finite noncommuting verification of min-max inequality'))
    return rows


def physical_limit_cases():
    rows = []
    for a, N, p, m in ((.01, 100, .1, 1.), (.005, 200, .1, 1.), (.001, 1000, .01, 1.)):
        theta = 2*math.asinh(math.sin(a*p/2))
        q = math.exp(-2*N*theta); target = math.exp(-2*N*a*p)
        assert abs(q-target) < a*a
        rows.append(dict(spacing=a, steps=N, physical_step=N*a, physical_momentum=p,
                         Gaussian_ratio=q, continuum_ratio=target,
                         necessary_mass_budget=max(0., q-math.exp(-m*N*a))))
    return rows


def main():
    with threadpool_limits(limits=1):
        cases = dict(original_transverse_Hessian=hessian_cases(), exact_Schur=exact_schur_cases(),
                     full_sewing_and_vacuum=sewing_cases(), zero_frequency=zero_cases(),
                     moving_vacuum_mass_budget=mass_budget_cases(), physical_limit=physical_limit_cases())
    result = dict(status='PASS', high_level_checks=sum(map(len, cases.values())),
                  counts={k: len(v) for k, v in cases.items()}, cases=cases,
                  interacting_periodic_Gaussian_limit_proved=False,
                  physical_continuum_mass_gap_proved=False)
    path = Path(__file__).resolve().parents[1]/'tmp/ym-gaussian-sewing-diagnostic.json'
    path.write_text(json.dumps(result, indent=2)+'\n')
    print(json.dumps(dict(status='PASS', high_level_checks=result['high_level_checks'], path=str(path))))


if __name__ == '__main__':
    main()
