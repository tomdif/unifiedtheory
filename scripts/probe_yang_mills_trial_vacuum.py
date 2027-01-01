#!/usr/bin/env python3
"""Positive trial-vacuum certificates on explicitly labeled finite kernels.

No finite matrix here is substituted for the continuum Wilson transfer.
"""
import json
import math
import numpy as np
from threadpoolctl import threadpool_limits

from probe_yang_mills_connected_cubic import ROOT


def analyze(K, phi, rng):
    phi = phi/np.linalg.norm(phi)
    eigenvalues, eigenvectors = np.linalg.eigh(K)
    lam0, lam1 = float(eigenvalues[-1]), float(eigenvalues[-2])
    h = eigenvectors[:, -1]
    if h.sum() < 0:
        h = -h
    assert np.all(h > 0) and eigenvalues[0] > -1e-13
    r = (K@phi)/phi
    nu = phi**2; q = float(nu@r)
    variance = float(nu@((r-q)**2))
    mu = r*nu/q
    R = K*phi[None, :]/(r*phi)[:, None]
    S = K/np.sqrt(r[:, None]*r[None, :])
    sev = np.linalg.eigvalsh(S)
    delta = 1-float(sev[-2])
    a, b = float(r.min()), float(r.max())
    Lambda = b*(1-delta)
    assert np.linalg.norm(R@np.ones(len(phi))-1) < 2e-13
    assert np.linalg.norm(mu[:, None]*R-(mu[:, None]*R).T) < 2e-13
    assert abs(float(mu.sum())-1) < 2e-13
    assert abs(float(sev[-1])-1) < 2e-13
    assert lam1 <= Lambda+2e-12 and q <= lam0+2e-12
    truegap = 1-lam1/lam0
    angle = max(0., 1-float(h@phi)**2)
    result = dict(q=q, row_min=a, row_max=b, reference_gap=delta,
                  true_gap=truegap, spectral_ceiling=Lambda,
                  residual_variance=variance, actual_vacuum_angle_squared=angle,
                  spectral_certificate_positive=bool(q > Lambda+1e-12))
    if q > Lambda+1e-12:
        gapbound = 1-Lambda/q
        assert truegap >= gapbound-2e-12
        assert lam0-q <= variance/(q-Lambda)+2e-12
        assert angle <= variance/(q-Lambda)**2+2e-12
        result['certified_gap_lower'] = gapbound
        result['temple_ground_shift_ceiling'] = variance/(q-Lambda)
    f = rng.normal(size=len(phi))+1j*rng.normal(size=len(phi))
    psi = phi*f
    left = float(np.vdot(psi, (lam0*np.eye(len(phi))-K)@psi).real)
    conductance = K*phi[:, None]*phi[None, :]
    kinetic = .5*float(np.sum(conductance*abs(f[:, None]-f[None, :])**2))
    potential = float(nu@((lam0-r)*abs(f)**2))
    assert abs(left-kinetic-potential) < 2e-12
    result['exact_residual_potential_identity_error'] = abs(left-kinetic-potential)
    # Relative-form certificate on the exact trial-orthogonal subspace.
    basis = np.linalg.qr(phi[:, None], mode='complete')[0][:, 1:]
    H0 = np.diag(r)-K
    Href = basis.T@H0@basis
    ge, gv = np.linalg.eigh(Href)
    g0 = float(ge[0])
    assert g0 >= a*delta-2e-12
    invroot = (gv/np.sqrt(ge))@gv.T
    residual = basis.T@np.diag(r-q)@basis
    theta = max(0., float(np.linalg.eigvalsh(invroot@residual@invroot)[-1]))
    g = (1-theta)*g0
    result.update(reference_H0_gap=g0, one_sided_relative_defect=theta,
                  relative_form_certificate_positive=bool(g > 1e-12))
    if g > 1e-12:
        HQ = basis.T@(q*np.eye(len(phi))-K)@basis
        assert np.linalg.eigvalsh(HQ)[0] >= g-2e-12
        assert lam1 <= q-g+2e-12
        assert truegap >= g/q-2e-12
        s = lam0-q
        # Stable evaluation of (sqrt(g^2+4variance)-g)/2.
        ceiling = 2*variance/(math.sqrt(g*g+4*variance)+g)
        assert s <= ceiling+2e-12
        assert angle <= variance/(g*g+variance)+2e-12
        v = basis.T@((q-r)*phi)
        exact_s = float(v@np.linalg.solve(HQ+s*np.eye(len(v)), v))
        assert abs(s-exact_s) < 2e-12
        result.update(relative_gap_lower=g/q, source_ground_shift_ceiling=ceiling,
                      exact_source_equation_error=abs(s-exact_s))
    ratio = h/phi
    conductance_gap = a/lam0*(float(ratio.min()/ratio.max()))**2*delta
    assert truegap >= conductance_gap-2e-12
    result['extra_pointwise_ratio_conductance_gap'] = conductance_gap
    return result


def generic_cases():
    rng = np.random.default_rng(2026112601)
    rows = []
    for size in (3, 5, 8):
        factor = rng.uniform(.05, 1., size=(size, size))
        K = factor@factor.T
        ev, vectors = np.linalg.eigh(K)
        K /= ev[-1]
        h = abs(vectors[:, -1])
        direction = rng.normal(size=size)
        for amplitude in (0., .1, .35, .8):
            phi = h*np.exp(amplitude*direction)
            result = analyze(K, phi, rng)
            result.update(model='Finite strictly positive PSD test, not Wilson',
                          size=size, trial_log_amplitude=amplitude)
            rows.append(result)
    return rows


def rare_state_cases():
    rng = np.random.default_rng(2026112602)
    rows = []
    for kappa in (.25, .125, .0625, .03125):
        t = kappa*kappa
        K = np.array([[1., t], [t, 1-kappa]])
        phi = np.array([1., t])/math.sqrt(1+t*t)
        row = analyze(K, phi, rng)
        q = (1+(3-kappa)*t*t)/(1+t*t)
        variance = t*t*(1-kappa-t*t)**2/(1+t*t)**2
        delta = t*t/(1+t*t)+1/(2-kappa)
        margin = (kappa+(4-kappa)*t*t)/(1+t*t)
        assert abs(row['q']-q) < 2e-14
        assert abs(row['residual_variance']-variance) < 2e-14
        assert abs(row['reference_gap']-delta) < 2e-14
        assert abs(row['reference_H0_gap']-(1+t*t)) < 2e-14
        assert abs(row['q']-row['spectral_ceiling']-margin) < 2e-14
        assert row['reference_gap'] > .5 and row['true_gap'] < 1.2*kappa
        row.update(model='Rare-state positive kernel, not Wilson', kappa=kappa,
                   reference_margin_formula=margin, rare_trial_mass=t*t/(1+t*t))
        rows.append(row)
    return rows


def main():
    with threadpool_limits(limits=1):
        cases = dict(generic=generic_cases(), rare_state=rare_state_cases())
    report = dict(status='PASS', counts={k: len(v) for k, v in cases.items()},
        total_high_level_checks=sum(map(len, cases.values())), cases=cases,
        scope='Finite positive-kernel diagnostics; no continuous Wilson certificate supplied.')
    (ROOT/'tmp/ym-trial-vacuum-comparison-diagnostic.json').write_text(json.dumps(report, indent=2)+'\n')
    print(json.dumps({k: v for k, v in report.items() if k != 'cases'}))


if __name__ == '__main__':
    main()
