#!/usr/bin/env python3
"""Original Wilson loop residual and local repair diagnostics.

Continuous SU2 word checks and a labeled finite Q8 patch are kept distinct.
"""
import json
import math
import numpy as np
from scipy.special import roots_jacobi, ive
from threadpoolctl import threadpool_limits

from probe_yang_mills_connected_cubic import ROOT
from probe_yang_mills_linearized_blocking import qmul, qinv, qexp


def coeff(h1, h2):
    a = h1**4
    bs = (h2**4-h1**8)/(8*(1-a)**2*(1-h2**4))
    bm = (h1**6*h2-h1**8)/((1-a)**2*(1-h1**6*h2))
    br = (h1**6-h1**8)/((1-a)**2*(1-h1**6))
    return a, bs, bm, br


def word(q):
    a, s, c, d, e, f, g = q
    p = qmul(qmul(qmul(a, s), qinv(c)), qinv(d))
    z = qmul(qmul(qmul(e, f), qinv(g)), qinv(s))
    outer = qmul(qmul(qmul(qmul(qmul(a, e), f), qinv(g)), qinv(c)), qinv(d))
    return p[..., 0], z[..., 0], outer[..., 0]


def continuous_word_cases():
    rng = np.random.default_rng(2026112701)
    x, weights = roots_jacobi(96, .5, .5)
    axes = np.concatenate((np.eye(3), -np.eye(3)))
    noise = np.concatenate((np.repeat(x, 6)[:, None],
        (np.sqrt(1-x*x)[:, None, None]*axes[None, :, :]).reshape(-1, 3)), axis=1)
    group = np.concatenate((np.eye(4), -np.eye(4)))
    rows = []
    for beta in (.03, .5, 3., 20.):
        prob = weights*np.exp(beta*(x-1)); prob /= prob.sum()
        prob = np.repeat(prob/6, 6)
        h1, h2 = float(ive(2, beta)/ive(1, beta)), float(ive(3, beta)/ive(1, beta))
        for trial in range(3):
            field = qexp(rng.normal(size=(7, 3)))
            p, q, outer = word(field)
            F, R = float(p*q), float(outer/4)
            moved = np.broadcast_to(field[:, None, :], (7, len(noise), 4)).copy()
            moved[1] = qmul(field[1], noise)
            mp, mq, _ = word(moved)
            shared_average = float(prob@(mp*mq))
            predicted = h2*F+(1-h2)*R
            shared_error = abs(shared_average-predicted)
            haar = np.broadcast_to(field[:, None, :], (7, 8, 4)).copy()
            haar[1] = group
            hp, hq, _ = word(haar)
            haar_error = abs(float(np.mean(hp*hq))-R)
            covariance = h1**6*shared_average-h1**8*F
            formula = (h1**6*h2-h1**8)*(F-R)+(h1**6-h1**8)*R
            self_error = abs(float(prob@(mp*mp))-(h2*p*p+(1-h2)/4))
            assert max(shared_error, haar_error, self_error) < 3e-13
            assert abs(covariance-formula) < 3e-13
            rows.append(dict(beta=beta, trial=trial, scope='Original continuous SU2 two-plaquette words',
                shared_link_convolution_error=shared_error, outer_rectangle_projection_error=haar_error,
                self_adjoint_mode_error=self_error, exact_connected_covariance_error=abs(covariance-formula)))
    return rows


def finite_patch_cases():
    # Exactly enumerate seven Q8 link variables on two ORIGINAL plaquette
    # words. This checks full finite-lambda rows, not the continuous spectrum.
    group = np.concatenate((np.eye(4), -np.eye(4)))
    mult = np.empty((8, 8), dtype=np.uint8)
    inverse = np.empty(8, dtype=np.uint8)
    for i in range(8):
        inverse[i] = np.argmin(np.linalg.norm(group-qinv(group[i]), axis=1))
        for j in range(8):
            mult[i, j] = np.argmin(np.linalg.norm(group-qmul(group[i], group[j]), axis=1))
    states = np.indices((8,)*7, dtype=np.uint8).reshape(7, -1)
    a0, s0, c0, d0, e0, f0, g0 = states
    pidx = mult[mult[mult[a0, s0], inverse[c0]], inverse[d0]]
    qidx = mult[mult[mult[e0, f0], inverse[g0]], inverse[s0]]
    ridx = mult[mult[mult[mult[mult[a0, e0], f0], inverse[g0]], inverse[c0]], inverse[d0]]
    p, q, r = group[pidx, 0], group[qidx, 0], group[ridx, 0]/4
    W = p+q; F = p*q; adj = 4*(p*p+q*q)-2
    rows = []
    for beta in (.3, 1.3):
        C = np.exp(beta*(group@group.T)); C /= C.sum(axis=1)[:, None]
        h1 = math.sinh(beta)/(math.cosh(beta)+3)
        h2 = (math.cosh(beta)-1)/(math.cosh(beta)+3)
        a, bs, bm, br = coeff(h1, h2)
        B = bs*adj+bm*(F-r)+br*r
        for chosen in (np.zeros(7, dtype=int), np.array([0, 1, 2, 3, 1, 0, 2])):
            probs = np.ones(states.shape[1])
            for j in range(7):
                probs *= C[chosen[j], states[j]]
            assert abs(float(probs.sum())-1) < 2e-13
            pu, qu, ru = word(group[chosen])
            Wu = float(pu+qu)
            Bu = bs*(4*(pu*pu+qu*qu)-2)+bm*(pu*qu-ru/4)+br*ru/4
            EW = float(probs@W); EB = float(probs@B)
            varW = float(probs@(W*W))-EW*EW
            linear = -2+(EW-a*Wu)/(1-a)
            quadratic = -Bu+EB+varW/(2*(1-a)**2)
            expected = 2*(1+a)/(8*(1-a))
            assert abs(linear+2) < 3e-12 and abs(quadratic-expected) < 3e-12
            observations = []
            for lam in (.01, .02):
                u = lam/(1-a)
                logrow = -2*lam-u*a*Wu-lam*lam*Bu+math.log(float(probs@np.exp(u*W+lam*lam*B)))
                residual = logrow-(-2*lam+lam*lam*expected)
                Bmax = 2*(3*abs(bs)+6*(5*abs(bm)/4+abs(br)/4))
                L = 2/(1-a)+2*lam*Bmax
                bound = lam**3*((4/3)*L**3+L*Bmax)
                assert abs(residual) <= bound+2e-13
                observations.append(dict(magnetic_lambda=lam, full_nonlinear_residual=residual,
                                         explicit_remainder_ceiling=bound))
            rows.append(dict(temporal_beta=beta, input_links=chosen.tolist(),
                scope='Exact seven-link Q8 quadrature of two plaquette words; not continuous Wilson',
                linear_cancellation_error=abs(linear+2), quadratic_cancellation_error=abs(quadratic-expected),
                nonlinear_rows=observations))
    return rows


def parameter_cases():
    rows = []
    for beta in (.001, .01, 1/32):
        h1, h2 = float(ive(2, beta)/ive(1, beta)), float(ive(3, beta)/ive(1, beta))
        a, bs, bm, br = coeff(h1, h2)
        u = beta/(1-a)
        c = 12*math.tanh(u)+beta*beta*(36*abs(bs)+360*abs(bm)+60*abs(br))
        gamma = math.tanh(beta)/(1-c)
        crude = 12*beta/(1-(beta/4)**4)+456*beta*beta+beta
        assert max(abs(bs), abs(bm), abs(br)) <= 1
        assert c+math.tanh(beta) <= crude < 7/8 and 1-gamma >= 1/8
        rows.append(dict(beta=beta, scope='Actual isotropic SU2 coefficient bounds',
                         full_influence_majorant=c, reference_gap_lower=1-gamma,
                         elementary_crude_sum=crude))
    for beta in (100., 500., 2000.):
        h1, h2 = float(ive(2, beta)/ive(1, beta)), float(ive(3, beta)/ive(1, beta))
        a, bs, bm, br = coeff(h1, h2)
        measured = np.array([bs, bm, br])/beta**2
        target = np.array([-1/1152, -1/468, 1/108])
        error = float(np.max(abs(measured/target-1)))
        assert error < 4/beta
        rows.append(dict(beta=beta, scope='Large-temporal-beta coefficient diagnostic',
            scaled_coefficients=measured.tolist(), asymptotic_targets=target.tolist(),
            maximum_relative_error=error, isotropic_u=beta/(1-a)))
    return rows


def main():
    with threadpool_limits(limits=1):
        cases = dict(continuous_words=continuous_word_cases(), finite_patch=finite_patch_cases(),
                     parameter_bounds=parameter_cases())
    result = dict(status='PASS', counts={k: len(v) for k, v in cases.items()},
        total_high_level_checks=sum(map(len, cases.values())), cases=cases,
        physical_mass_gap_proved=False,
        scope='Actual local-loop identities and analytic strong-coupling reference bounds; labeled finite quadratures only.')
    (ROOT/'tmp/ym-wilson-trial-residual-diagnostic.json').write_text(json.dumps(result, indent=2)+'\n')
    print(json.dumps({k: v for k, v in result.items() if k != 'cases'}))


if __name__ == '__main__':
    main()
