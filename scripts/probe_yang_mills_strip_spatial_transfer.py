#!/usr/bin/env python3
"""Original strip factorization, Gaussian spectrum, and transfer diagnostics.

Finite Q8 spectra are separately labeled; they are not continuous SU2 spectra.
"""
import itertools
import json
import math
from fractions import Fraction
from pathlib import Path

import numpy as np
from scipy import linalg
from scipy.special import ive, logsumexp, roots_jacobi
from threadpoolctl import threadpool_limits

from probe_yang_mills_linearized_blocking import qexp, qmul, qinv
from probe_yang_mills_spatial_overlap_refinement import strip_geometry, slab_action

ONE = np.array([1., 0., 0., 0.])
RNG = np.random.default_rng(2026111616)


def haar(shape):
    q = RNG.normal(size=tuple(shape)+(4,))
    return q/np.linalg.norm(q, axis=-1, keepdims=True)


def temporal(z):
    return float(np.sum(1-z[0, ..., 0])+np.sum(1-z[-1, ..., 0])
                 +np.sum(1-np.sum(z[:-1]*z[1:], axis=-1)))


def rung(s):
    return float(np.sum(1-s[..., 0])+np.sum(1-np.sum(s[:, 0]*s[:, 1], axis=-1)))+temporal(s)


def edge(l, s, r):
    words = qmul(qmul(l[:, None], r), qinv(s))
    return float(2*np.sum(1-l[:, 0])+np.sum(1-words[..., 0]))+temporal(l)


def original_cases():
    rows = []
    for M, T in ((1, 1), (2, 1), (3, 2), (2, 4), (3, 8), (2, 12)):
        q = haar((T, M, 3)); geometry = strip_geometry(M)
        actual = slab_action(q, geometry)
        total = float(np.sum(1-q[:, 0, 1:, 0]))
        for x in range(M):
            s = q[:, x, 1:]
            r = q[:, x+1, 1:] if x+1 < M else np.tile(ONE, (T, 2, 1))
            total += rung(s)+edge(q[:, x, 0], s, r)
        assert abs(actual-total) < 2e-12
        s, r, l = haar((T, 2)), haar((T, 2)), haar((T,))
        symmetry = abs(edge(l, s, r)-edge(qinv(l), r, s))
        e = .5*rung(s)+edge(l, s, r)+.5*rung(r)
        bound = .5*np.sum(1-s[..., 0])+.5*np.sum(1-r[..., 0])+2*np.sum(1-l[..., 0])
        assert symmetry < 2e-12 and e >= bound-1e-12
        rows.append(dict(M=M, T=T, original_free_links=3*M*T,
                         complete_original_action_error=abs(actual-total),
                         exact_inversion_symmetry_error=symmetry,
                         global_raw_action_margin=float(e-bound)))
    return rows


def gaussian_data(a):
    block = np.array([[a/2, -.5], [-.5, a/2]])
    H = np.zeros((5, 5)); H[:2, :2] = block; H[2:4, 2:4] = block
    H[:2, 2:4] = -np.eye(2); H[2:4, :2] = -np.eye(2)
    H[:2, 4] = -1; H[4, :2] = -1
    H[2:4, 4] = 1; H[4, 2:4] = 1; H[4, 4] = a
    schur = H[:4, :4]-np.outer(H[:4, 4], H[:4, 4])/a
    Ap, Bp, Am, Bm = a-1-4/a, 1-2/a, a+1, 1.
    wp, wm = math.sqrt(Ap*Ap-4*Bp*Bp), math.sqrt(Am*Am-4)
    rp, rm = 2*Bp/(Ap+wp), 2/(Am+wm)
    perron = math.sqrt(2*math.pi/a)*math.sqrt(4*math.pi/(Ap+wp))*math.sqrt(4*math.pi/(Am+wm))
    return H, schur, (Ap, Bp, Am, Bm), (rp, rm), perron


def gaussian_cases():
    rows = []
    U = linalg.block_diag(np.array([[1, 1], [1, -1]])/math.sqrt(2),
                          np.array([[1, 1], [1, -1]])/math.sqrt(2))
    for T in (1, 2, 4, 8, 16, 32):
        tau = 2-2*np.cos(np.pi*np.arange(1, T+1)/(T+1))
        errors, ratios, roots = [], [], []
        for lam in tau:
            H, schur, coeff, rr, perron = gaussian_data(4+lam)
            Ap, Bp, Am, Bm = coeff
            expected = np.array([[Ap/2, 0, -Bp, 0], [0, Am/2, 0, -Bm],
                                 [-Bp, 0, Ap/2, 0], [0, -Bm, 0, Am/2]])
            errors.append(float(np.max(abs(U.T@schur@U-expected))))
            assert linalg.eigvalsh(H)[0] >= .5-1e-12
            assert max(rr) <= 2-math.sqrt(3)+1e-14 and perron > .5
            ratios.extend(rr); roots.append(perron)
        assert max(errors) < 1e-12
        log_root = 3*sum(math.log(x) for x in roots)
        log_hs_ratio = -1.5*sum(math.log1p(-r*r) for r in ratios)
        assert log_root >= -3*T*math.log(2) and log_hs_ratio < T/4
        rows.append(dict(T=T, Gaussian_excitation_ratio=max(ratios),
                         largest_Schur_diagonalization_error=max(errors),
                         log_Gaussian_Perron_root=log_root,
                         log_HS_to_Perron_ratio=log_hs_ratio,
                         scope='Complete Gaussian limiting spectrum, not finite-beta Wilson eigenvalues'))
    return rows


def normalizer_cases():
    u, v = .2*RNG.normal(size=(2, 2, 3))
    _, schur, _, _, _ = gaussian_data(6.)
    y = np.concatenate((u, v), axis=0)
    target = (2*math.pi/6)**1.5*math.exp(-.5*np.sum(y*(schur@y)))
    nodes, weights = roots_jacobi(512, .5, .5); weights /= weights.sum()
    rows = []
    for beta in (4., 16., 64., 256.):
        s, r = qexp(u/math.sqrt(beta))[None], qexp(v/math.sqrt(beta))[None]
        resultant = 4*ONE+qmul(r[0, 0], qinv(s[0, 0]))+qmul(r[0, 1], qinv(s[0, 1]))
        norm = np.linalg.norm(resultant); k = beta*norm
        logZ = -6*beta+k+math.log(2*ive(1, k)/k)
        quadrature = math.exp(-beta*(6-norm))*float(weights@np.exp(k*(nodes-1)))
        assert abs(math.exp(logZ)-quadrature) < 1e-12
        raw = math.exp(-beta*(rung(s)+rung(r))/2+logZ)
        angles = np.r_[np.linalg.norm(u, axis=1), np.linalg.norm(v, axis=1)]/math.sqrt(beta)
        half_jacobian = float(np.prod(np.sinc(angles/math.pi)))
        rescaled = beta**1.5*(2*math.pi**2)*raw*half_jacobian
        assert abs(rescaled/target-1) < 2/math.sqrt(beta)
        rows.append(dict(beta=beta, actual_longitudinal_normalizer=math.exp(logZ),
                         independent_radial_quadrature_error=abs(math.exp(logZ)-quadrature),
                         rescaled_raw_kernel=rescaled, limiting_Gaussian_kernel=target,
                         pointwise_relative_error=abs(rescaled/target-1),
                         scope='Actual one-time continuous normalizer and pointwise kernel check'))
    return rows


def finite_perron_cases():
    group = np.r_[np.eye(4), -np.eye(4)]
    states = np.array(list(itertools.product(group, repeat=2)))
    n = len(states); R = np.array([rung(s[None]) for s in states])
    scores = np.empty((n, n, len(group)))
    for i, s in enumerate(states):
        resultant = (4*ONE+qmul(states[:, 0], qinv(s[0]))
                     +qmul(states[:, 1], qinv(s[1])))
        scores[i] = qinv(resultant)@group.T
    rows = []
    for beta in (.1, .7, 2.):
        logK = -beta*(R[:, None]+R[None, :])/2-6*beta+logsumexp(beta*scores, axis=-1)-math.log(len(group))
        K = np.exp(logK-logK.max())/n
        assert np.max(abs(K-K.T)) < 1e-14
        eigen, vectors = linalg.eigh(K)
        lam = eigen[-1]; omega = vectors[:, -1]
        if omega.sum() < 0: omega = -omega
        assert np.min(omega) > 0
        pi = omega*omega
        P = K*omega[None, :]/(lam*omega[:, None])
        row_error = float(np.max(abs(P.sum(axis=1)-1)))
        balance_error = float(np.max(abs(pi[:, None]*P-(pi[:, None]*P).T)))
        assert row_error < 1e-10 and balance_error < 1e-14
        ratio = float(max(abs(eigen[:-1]))/lam)
        f = states[:, 0, 0]; f = f-pi@f; f /= math.sqrt(pi@(f*f))
        covariances = {}
        for distance in (1, 2, 4, 8):
            value = float((pi*f)@np.linalg.matrix_power(P, distance)@f)
            assert abs(value) <= ratio**distance+1e-12
            covariances[str(distance)] = value
        rows.append(dict(beta=beta, rung_states=n, longitudinal_nodes=8,
                         transition_row_error=row_error, detailed_balance_error=balance_error,
                         exact_finite_centered_ratio=ratio, stationary_covariances=covariances,
                         scope='Exact finite Q8 transfer algebra only; not SU2 spectral approximation'))
    return rows


def explicit_bound_cases():
    rows = []
    for x in (40., 60., 100., 200.):
        T = int(x//38); R2 = 4*math.pi**2*x
        eps = 12*R2**1.5*math.exp(-x/2)+R2*math.exp(-x)
        delta = math.exp(T/4)*math.expm1(eps)+2*math.exp(19*T-2*x)
        ratio = (2-math.sqrt(3)+delta)/(1-delta)
        assert R2 <= math.exp(x) and delta < 1/25 and ratio < 1/3
        rows.append(dict(log_beta=x, T=T, relative_HS_error_bound=delta,
                         actual_centered_ratio_upper=ratio))
    lower_exp = sum((Fraction(19)**k/math.factorial(k) for k in range(81)), Fraction())
    assert lower_exp > 2**27
    bound = Fraction(96)*(Fraction(22, 7)**3)*280/Fraction(2**27)
    bound += Fraction(160)*(Fraction(22, 7)**2)/Fraction(2**54)
    assert bound < Fraction(1, 100)
    assert 2*bound+Fraction(1, 2**80) < Fraction(1, 25)
    rows.append(dict(exact_rational_exponential_certificate='sum_(k=0)^80 19^k/k! > 2^27',
                     exact_rational_scaled_epsilon_upper=str(bound),
                     proved_uniform_delta_ceiling='1/25', scope='Exact arithmetic for every log(beta)>=40'))
    return rows


def main():
    with threadpool_limits(limits=1):
        cases=dict(original_factorization=original_cases(), full_Gaussian_spectrum=gaussian_cases(),
                   continuous_longitudinal_normalizer=normalizer_cases(),
                   finite_Perron_algebra=finite_perron_cases(), explicit_uniform_error=explicit_bound_cases())
    result=dict(status='PASS', high_level_checks=sum(map(len, cases.values())),
                counts={k:len(v) for k,v in cases.items()}, cases=cases,
                arbitrary_endpoint_conditional_angle_proved=False,
                physical_continuum_mass_gap_proved=False)
    target=Path(__file__).resolve().parents[1]/'tmp/ym-strip-spatial-transfer-diagnostic.json'
    target.write_text(json.dumps(result, indent=2)+'\n')
    print(json.dumps({'status':'PASS','high_level_checks':result['high_level_checks'],'path':str(target)}))


if __name__ == '__main__':
    main()
