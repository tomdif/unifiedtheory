#!/usr/bin/env python3
"""Original flat-patch low-mode and exact conditional-variance diagnostics."""
import json
import math
from fractions import Fraction
from pathlib import Path

import numpy as np
from scipy.special import ive, roots_jacobi
from threadpoolctl import threadpool_limits

from probe_yang_mills_wilson_patch_modes import geometry, shift, action, spatial_words
from probe_yang_mills_linearized_blocking import qexp


def mode(g):
    phi = lambda x: float(tuple(x) == (1, 1, 1))
    spatial = np.array([phi(shift(x, mu))-phi(x) for x, mu in g['edgekeys'][:g['m']]])
    assert np.count_nonzero(spatial) == 6
    spatial /= np.linalg.norm(spatial)
    L = g['L']
    temporal = np.sqrt(2/(L+1))*np.sin(np.pi*np.arange(1, L+1)/(L+1))
    v = np.outer(temporal, spatial)
    assert abs(np.sum(v*v)-1) < 1e-13
    return spatial, v


def geometry_cases():
    rows = []
    for L in (2, 3, 4, 6, 8):
        g = geometry(L); spatial, v = mode(g)
        lam = 4*math.sin(math.pi/(2*(L+1)))**2
        curl_error = float(np.max(np.abs(g['C']@spatial)))
        eigen_error = float(np.max(np.abs(g['H']@v.ravel()-lam*v.ravel())))
        assert curl_error < 1e-14 and eigen_error < 1e-14
        assert np.all(g['H'].diagonal() == 6)
        xi = np.zeros((L, g['m'], 3)); xi[:, :, 0] = v
        step = .001
        field = np.zeros((L, len(g['edgekeys']), 4)); field[:, :, 0] = 1
        field[:, :g['m']] = qexp(step*xi)
        jet = action(field, g)/step**2
        assert abs(jet-lam/2) < 3e-7
        assert L*L*lam/6 < math.pi**2/6
        rows.append(dict(L=L, free_links=3*L**4, curl_error=curl_error,
                         eigen_error=eigen_error, original_action_jet_error=abs(jet-lam/2),
                         gaussian_quotient=lam/6, scaled_quotient=L*L*lam/6,
                         scope='Exact geometry and limiting Gaussian quotient, not a finite-beta patch gap'))
    return rows


def resultant(field, g, t, e):
    incident = np.flatnonzero(np.any(g['faces'] == e, axis=1))
    assert len(incident) == 4
    W = []
    for q in np.eye(4):
        changed = field.copy(); changed[t, e] = q
        W.append(float(spatial_words(changed, g['faces'])[t, incident, 0].sum()))
    W = np.array(W)
    W += field[t-1, e] if t > 0 else np.array([1., 0, 0, 0])
    W += field[t+1, e] if t+1 < g['L'] else np.array([1., 0, 0, 0])
    return W, incident


def radial_variance(k, n_color, order):
    x, weights = roots_jacobi(order, .5, .5)
    p = weights*np.exp(k*(x-1)); p /= p.sum()
    mean = p@x
    longitudinal = p@((x-mean)**2)
    transverse = p@(1-x*x)/3
    return float(transverse*(1-n_color*n_color)+longitudinal*n_color*n_color)


def conditional_cases():
    rng = np.random.default_rng(1515001)
    rows = []
    for L in (2, 3):
        g = geometry(L); e = g['edge'][((1, 1, 1), 0)]; t = L//2
        xi = rng.normal(size=(L, g['m'], 3)); xi *= 2/np.linalg.norm(xi)
        for beta in (4., 16., 64., 256.):
            field = np.zeros((L, len(g['edgekeys']), 4)); field[:, :, 0] = 1
            field[:, :g['m']] = qexp(xi/math.sqrt(beta))
            W, incident = resultant(field, g, t, e)
            w = np.linalg.norm(W); n = W/w; k = beta*w
            assert 5 <= w <= 6+1e-14
            m = float(ive(2, k)/ive(1, k))
            derivative = 1-3*m/k-m*m
            covariance = m/k+(derivative-m/k)*n[1]**2
            quadrature = radial_variance(k, n[1], 512)
            coarser = radial_variance(k, n[1], 256)
            assert abs(covariance-quadrature) < 1e-12
            assert abs(quadrature-coarser) < 1e-12
            q = rng.normal(size=4); q /= np.linalg.norm(q)
            changed = field.copy(); changed[t, e] = q
            old_local = float(spatial_words(field, g['faces'])[t, incident, 0].sum())
            new_local = float(spatial_words(changed, g['faces'])[t, incident, 0].sum())
            temporal = (field[t-1, e] if t else np.array([1., 0, 0, 0]))
            temporal = temporal+(field[t+1, e] if t+1 < L else np.array([1., 0, 0, 0]))
            error = abs(new_local-old_local+(q-field[t, e])@temporal-(q-field[t, e])@W)
            assert error < 1e-12
            rows.append(dict(L=L, beta=beta, original_staple_norm=float(w),
                             original_conditional_action_error=error,
                             covariance_quadrature_error=abs(covariance-quadrature),
                             quadrature_refinement_error=abs(quadrature-coarser),
                             beta_conditional_variance=beta*covariance,
                             limiting_value=1/6,
                             scope='Pointwise original conditional variance; not the full patch expectation'))
    return rows


def observable_cases():
    rng = np.random.default_rng(1515002); rows = []
    for L, beta in ((2, 4.), (2, 64.), (3, 16.), (4, 256.)):
        g = geometry(L); _, v = mode(g)
        xi = rng.normal(size=(L, g['m'], 3)); xi *= 3/np.linalg.norm(xi)
        field = qexp(xi/math.sqrt(beta))
        exact = math.sqrt(beta)*float(np.sum(v*field[:, :, 1]))
        linear = float(np.sum(v*xi[:, :, 0]))
        bound = np.linalg.norm(xi)**3/(6*beta)
        assert abs(exact-linear) <= bound
        rows.append(dict(L=L, beta=beta, observable_error=abs(exact-linear),
                         proved_global_observable_ceiling=bound))
    return rows


def exponent_cases():
    rows = []
    for alpha in (Fraction(1, 50), Fraction(1, 24), Fraction(1, 20), Fraction(1, 19)):
        powers = {'chart':3*alpha-Fraction(1, 2),
                  'normalized_density':9*alpha-Fraction(1, 2),
                  'conditional_variance':6*alpha-1}
        assert alpha < Fraction(1, 18) and all(x < 0 for x in powers.values())
        rows.append(dict(alpha=str(alpha), beta_powers={k:str(v) for k,v in powers.items()},
                         limiting_scaled_seed_ceiling=math.pi**2/6,
                         current_sufficient_seed_threshold=10**13))
    return rows


def main():
    with threadpool_limits(limits=1):
        cases=dict(original_geometry=geometry_cases(), exact_conditional_variance=conditional_cases(),
                   observable_remainder=observable_cases(), uniform_exponents=exponent_cases())
    result=dict(status='PASS', counts={k:len(v) for k,v in cases.items()},
                high_level_checks=sum(map(len, cases.values())), cases=cases,
                finite_beta_full_patch_gap_numerically_computed=False,
                physical_continuum_mass_gap_proved=False)
    target=Path(__file__).resolve().parents[1]/'tmp/ym-flat-seed-compatibility-diagnostic.json'
    target.write_text(json.dumps(result, indent=2)+'\n')
    print(json.dumps({'status':'PASS','high_level_checks':result['high_level_checks'],'path':str(target)}))


if __name__ == '__main__':
    main()
