#!/usr/bin/env python3
"""Audit local disintegration and conditional change-of-measure budgets.

The universal inequalities are written analytic arguments in the integration
README. Finite probability tables check identities and failure mechanisms;
they neither sample a Yang--Mills measure nor establish an evolved-law bound.
"""
from fractions import Fraction
import hashlib
import json
import math
from pathlib import Path

import numpy as np
from scipy.special import ive

ROOT = Path(__file__).resolve().parents[1]
PIN = ROOT / 'tmp/ym-20261028-upstream/submissions/openai-20261028/submission'


def logsumexp(x, axis=None):
    m = np.max(x, axis=axis, keepdims=True)
    result = m + np.log(np.sum(np.exp(x-m), axis=axis, keepdims=True))
    return np.squeeze(result, axis=axis)


def table_checks():
    rng = np.random.default_rng(2026111371)
    rows = []
    for case in range(40):
        ny, nq = 3+case % 5, 5+case % 7
        raw = rng.uniform(-4, 4, size=(ny, nq))
        log_mu = raw - logsumexp(raw)
        tilt = rng.uniform(-3, 3, size=(ny, nq))
        log_nu = log_mu + tilt - logsumexp(log_mu+tilt)
        log_my, log_ny = logsumexp(log_mu, 1), logsumexp(log_nu, 1)
        log_mc, log_nc = log_mu-log_my[:, None], log_nu-log_ny[:, None]
        my, ny_mass = np.exp(log_my), np.exp(log_ny)
        mc, nc, nu = np.exp(log_mc), np.exp(log_nc), np.exp(log_nu)
        log_g, log_h = log_ny-log_my, log_nc-log_mc
        assert np.max(np.abs(log_nu-log_mu-log_g[:, None]-log_h)) < 2e-14
        kl_y = np.sum(ny_mass*log_g)
        kl_c = np.sum(nc*log_h, axis=1)
        kl = np.sum(nu*(log_nu-log_mu))
        chain_error = abs(kl-kl_y-np.sum(ny_mass*kl_c))
        assert chain_error < 1e-13
        log_l2_c = .5*logsumexp(2*log_nc-log_mc, 1)
        assert np.max(kl_c-2*log_l2_c) < 1e-13
        good = np.arange(len(ny_mass)) % 2 == 0
        bad = ~good
        k = np.sum(ny_mass*np.where(good, np.exp(log_l2_c), 1.))
        entropy_good = np.sum(ny_mass[good]*kl_c[good])
        assert entropy_good <= 2*math.log(k)+1e-13
        log_l2_y = .5*logsumexp(2*log_ny-log_my)
        bad_actual = np.sum(ny_mass[bad])
        bad_holder = math.exp(log_l2_y)*math.sqrt(np.sum(my[bad]))
        assert bad_actual <= bad_holder+1e-13
        # Entropy and conditional Cauchy--Schwarz tested on nonconstant R.
        energy = rng.uniform(0, 3, size=(len(ny_mass), nq))
        lam = .5
        log_mgf = logsumexp(log_mc+lam*energy, 1)
        energy_cond = np.sum(nc*energy, axis=1)
        assert np.max(lam*energy_cond-kl_c-log_mgf) < 1e-13
        mgf_actual = np.sum(nu[good]*np.exp(lam*energy[good]))
        mgf_holder = np.sum(ny_mass[good]*np.exp(log_l2_c[good] +
                            .5*logsumexp(log_mc[good]+2*lam*energy[good], 1)))
        assert mgf_actual <= mgf_holder+1e-13
        rows.append(dict(case=case,coefficient_states=len(ny_mass),fiber_states=nq,
                         chain_rule_error=float(chain_error),conditional_l2_average=float(k),
                         bad_probability=float(bad_actual),bad_holder_bound=float(bad_holder)))
    return rows


def coarsening_checks():
    # The Wilson conditional depends on Y, not on an additional frozen label Z.
    rng = np.random.default_rng(2026111372)
    rows = []
    for beta in [.1, 1., 5., 20.]:
        energies = rng.uniform(0, 2, size=(4, 11))
        conditional = np.exp(-beta*energies-logsumexp(-beta*energies, 1)[:, None])
        yz = rng.uniform(.1, 2., size=(4, 7)); yz /= yz.sum()
        joint = yz[:, :, None]*conditional[:, None, :]
        recovered = joint.sum(axis=1)/joint.sum(axis=(1, 2))[:, None]
        error = float(np.max(abs(recovered-conditional)))
        assert error < 1e-14
        rows.append(dict(beta=beta,forgotten_background_states=7,conditional_error=error))
    return rows


def budget_checks():
    onset = 2**23
    # Good-fiber MGF at half source: log(512)/(1/2)=18 log(2).
    assert 18*math.log(2)+1 < 14
    # At the largest new source, Bernoulli bounds the fourth power by <5^4.
    s_max = Fraction(1, 1179648)
    assert Fraction(512, 1)/(1-18*s_max) < 625
    rows = []
    for r in [*range(1, 65), 1600, 3600, 10000]:
        nf = 3*(r+1)*r**3
        delta = Fraction(r**3, 96*(2*r-1))
        z = delta/64
        s = delta/(2048*nf)
        assert s == Fraction(1, 589824*(2*r-1)*(r+1))
        assert s <= s_max
        beta = onset*r*r
        log_k = 41*nf+.5*math.log(beta)
        # Worst permitted frozen D2 = beta*delta/128.
        log_bad = .5*log_k-float(z)*beta/4
        energy_log = math.log(2*nf*beta)+log_bad
        mgf_log = .5*log_k-3*float(z)*beta/16
        coarse_energy_log = 127/4+6.5*math.log(r)-143*r**4/3
        coarse_mgf_log = 161/40+.5*math.log(r)-5*r**4
        assert max(energy_log, mgf_log, coarse_energy_log, coarse_mgf_log) < 0
        assert energy_log <= coarse_energy_log+1e-6
        assert mgf_log <= coarse_mgf_log+1e-6
        assert float(z)*beta > 5
        rows.append(dict(side=r,source_coefficient=str(s),beta_onset=beta,
                         frozen_d2_cap=str(delta*beta/128),
                         bad_energy_log=float(energy_log),bad_mgf_log=float(mgf_log)))
    return dict(wilson_mean_ceiling=14,mean_ceiling_formula='2*conditional_KL+14 <= 4*log(K)+14',
                mgf_ceiling_formula='5*K+1',budget_rows=rows)


def obstruction_checks():
    rows = []
    for t in [8., 16., 32., 64., 128.]:
        p = math.exp(-t)
        # Reweight Y alone: unchanged fiber law, but rare Y has probability 1/2.
        d2_frozen = math.log(.25/(1-p)+.25/p)
        # Bounded KL alone can convert an exponential tail to a 1/t tail.
        nu_bad = 1/t
        kl = nu_bad*(math.log(nu_bad)+t)+(1-nu_bad)*(
            math.log1p(-nu_bad)-math.log1p(-p))
        assert 0 < kl < 1
        # Conversely Y can be fixed while the conditional q-law is reweighted.
        # Two-point reference is exactly Gibbs for R in {0,1}, beta=t.
        q1 = p/(1+p); q0 = 1/(1+p)
        conditional_l2 = math.sqrt(.25/q0+.25/q1)
        assert t/2 > 1
        rows.append(dict(scale=t,frozen_reweight_conditional_kl=0.,
                         frozen_reweight_conditional_l2=1.,frozen_reweight_bad_probability=.5,
                         frozen_reweight_d2=d2_frozen,bounded_kl=kl,
                         bounded_kl_bad_probability=nu_bad,
                         conditional_reweight_frozen_d2=0.,
                         conditional_reweight_mean_scaled_energy=t/2,
                         conditional_reweight_l2=conditional_l2))
    return rows


def opposite_center_checks():
    # Exact conditional density for one active link, identity frozen neighbors,
    # and an antipodal prediction on that link. This is an actual noise
    # component, not a selected-history input or a Wilson-measure sample.
    def log_h(t):
        return math.log(2*ive(1, t)/t)+t

    points, weights = np.polynomial.legendre.leggauss(320)
    theta = (points+1)*math.pi/2
    q0 = np.cos(theta)
    haar = weights*np.sin(theta)**2
    rows = []
    for beta in [.25, 1., 4., 16., 64., 256.]:
        a, alpha = 6*beta, beta
        mean_cos = float(ive(2, alpha)/ive(1, alpha))
        log_mu = a*q0-log_h(a)
        log_nu = -alpha*q0-log_h(alpha)
        mean_scaled_energy = 6*beta*(1+mean_cos)
        kl = log_h(a)-log_h(alpha)+(a+alpha)*mean_cos
        log_l2 = .5*(log_h(a)+log_h(a+2*alpha)-2*log_h(alpha))
        integral = float(np.sum(haar*np.exp(log_nu)))
        direct_energy = float(np.sum(haar*np.exp(log_nu)*6*beta*(1-q0)))
        direct_kl = float(np.sum(haar*np.exp(log_nu)*(log_nu-log_mu)))
        direct_log_l2 = .5*float(logsumexp(np.log(haar)+2*log_nu-log_mu))
        assert abs(integral-1) < 2e-12
        assert abs(direct_energy-mean_scaled_energy) < 2e-8
        assert abs(direct_kl-kl) < 2e-8
        assert abs(direct_log_l2-log_l2) < 2e-10
        assert kl <= 2*log_l2+1e-12
        # The mean-energy part of the transfer theorem holds conditionally.
        assert mean_scaled_energy <= 2*kl+18*math.log(2)+1e-10
        rows.append(dict(beta=beta,noise_alpha=alpha,
                         scaled_excess_energy=mean_scaled_energy,
                         mean_excess_energy=mean_scaled_energy/beta,
                         conditional_kl=kl,conditional_log_l2=log_l2,
                         quadrature_mass_error=abs(integral-1)))
    return rows


def component_excess_checks():
    rng = np.random.default_rng(2026111373)
    x, w = np.polynomial.legendre.leggauss(240)
    theta = (x+1)*math.pi/2
    angular_mass = w*np.sin(theta)**2
    tangent_design = np.concatenate((np.eye(3), -np.eye(3)))
    rows = []
    for rho in [0., .01, .1, 1., 10., 100.]:
        a = float(ive(2, rho)/ive(1, rho)) if rho else 0.
        c = a/rho if rho else .25
        d = 1-4*c
        assert d-a <= 1e-13
        for case in range(5):
            frame, _ = np.linalg.qr(rng.normal(size=(4, 4)))
            center = frame[:, 0]
            z = rng.normal(size=4); z /= np.linalg.norm(z)
            matrix = rng.normal(size=(4, 4))
            h = matrix.T@matrix
            q = np.cos(theta)[:, None, None]*center + np.sin(theta)[:, None, None]*(tangent_design@frame[:, 1:].T)[None]
            diff = q-z
            energies = np.einsum('...i,ij,...j->...',diff,h,diff)
            mass = angular_mass*np.exp(rho*(np.cos(theta)-1))
            mass /= mass.sum()
            direct = float(mass@energies.mean(axis=1))
            exact = float(c*np.trace(h)+d*(center@h@center)-2*a*(z@h@center)+z@h@z)
            at_center = float((center-z)@h@(center-z))
            upper = float(a*at_center+(1-a)*(z@h@z)+c*np.trace(h))
            assert abs(direct-exact) < 1e-10
            assert exact <= upper+1e-12
            nf = math.ceil(2*np.linalg.eigvalsh(h)[-1])
            assert exact <= a*at_center+8*nf*c+1e-10
            if rho:
                assert exact <= a*at_center+8*nf/rho+1e-10
            rows.append(dict(rho=rho,case=case,quadrature_error=abs(direct-exact),
                             mean_excess=exact,center_excess=at_center,mean_upper_bound=upper))
    return rows


def main():
    result = dict(status='local_fiber_measure_transfer_checks_passed',
                  finite_disintegrations=table_checks(),local_coarsenings=coarsening_checks(),
                  constants=budget_checks(),finite_probability_obstructions=obstruction_checks(),
                  actual_noise_opposite_center=opposite_center_checks(),
                  exact_component_excess=component_excess_checks(),
                  universal_statements_analytic_not_lean=True,
                  actual_evolved_local_density_costs_bounded=False,
                  actual_predictor_comparison_proved=False,actual_wilson_measure_sampled=False,
                  mass_gap_proved=False)
    paths = ['scripts/probe_yang_mills_fiber_measure_transfer.py',
             'scripts/probe_yang_mills_quantitative_fiber.py',
             'data/yang_mills_quantitative_fiber_diagnostic.json']
    result['source_sha256'] = {p:hashlib.sha256((ROOT/p).read_bytes()).hexdigest() for p in paths}
    upstream = ['YM/RG/History.lean','YM/RG/PathActions.lean','YM/RG/Activities.lean',
                'YM/RG/ActivityBounds.lean','YM/RG/Bounded.lean','YM/RG/Block.lean','YM/RG/Push.lean']
    result['upstream_source_sha256'] = {p:hashlib.sha256((PIN/p).read_bytes()).hexdigest() for p in upstream}
    output = ROOT/'data/yang_mills_fiber_measure_transfer_diagnostic.json'
    output.write_text(json.dumps(result,indent=2)+'\n')
    print(json.dumps(dict(status=result['status'],finite_tables=len(result['finite_disintegrations']),
                         local_coarsenings=len(result['local_coarsenings']),
                         budget_cases=len(result['constants']['budget_rows']),
                         obstruction_cases=len(result['finite_probability_obstructions']),
                         opposite_center_cases=len(result['actual_noise_opposite_center']),
                         component_excess_cases=len(result['exact_component_excess']),
                         mass_gap_proved=False)))


if __name__ == '__main__':
    main()
