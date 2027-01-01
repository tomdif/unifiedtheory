#!/usr/bin/env python3
"""Uniform hard-oscillator vacuum-energy bound and frequency-only fidelity.

These diagnostics do not identify an interacting Wilson vacuum.
The fidelity model uses fixed oscillator labels, not a claimed global
identification of background-dependent physical transverse slices.
"""
import json
import math

import numpy as np
from scipy import integrate, special

from probe_yang_mills_connected_cubic import ROOT
from probe_yang_mills_quantum_zero_modes import charged_vacuum_shift

C0 = 8+32/math.e
C_LOW = 4*math.sqrt(math.pi)
C_HIGH = 13*math.sqrt(math.pi)*C0*math.exp(-2)/(4*(1-math.exp(-6)))
FIDELITY_CONSTANT = 49/73728


def symbols(n, alpha):
    phase = 2*math.pi*np.indices((n,n,n))/n
    shifted = phase+2*np.asarray(alpha)[:,None,None,None]/n
    lam0 = 4*np.sum(np.sin(phase/2)**2,axis=0)
    lam = 4*np.sum(np.sin(shifted/2)**2,axis=0)
    return phase,shifted,lam0,lam


def scaled_bessel(t):
    # This asymptotic is used only in numerical quadrature at large t.
    # The analytical proof uses the elementary global bound instead.
    if t >= 1e6:
        return (1+1/(16*t))/math.sqrt(4*math.pi*t)
    return float(special.ive(0,2*t))


def energy_checks():
    rows = []; rng = np.random.default_rng(2026111624)
    for n in (2,3,4,8,16,32,64):
        choices = [[.05,0.,0.],[.3,-.4,.2],[math.pi/2,0.,0.],[math.pi/2]*3]
        choices.extend(rng.uniform(-math.pi/2,math.pi/2,size=(4,3)).tolist())
        for alpha in choices:
            value,lam0,lam = charged_vacuum_shift(n,alpha,False)
            squared = float(np.dot(alpha,alpha)); lower = -24*squared/n
            ratio = n*value/squared
            assert value >= lower-2e-10
            assert np.min(lam.ravel()[1:]/lam0.ravel()[1:]) >= .25-1e-13
            rows.append(dict(side=n,holonomy=alpha,hard_vacuum_shift=value,
                             proven_lower=lower,size_normalized_quadratic_ratio=ratio))
    return rows


def heat_split_checks():
    rows = []
    for n in (2,3,4,8):
        for alpha in ([.3,0.,0.],[.3,-.4,.2],[math.pi/2]*3):
            value,lam0,lam = charged_vacuum_shift(n,alpha,False)
            l0 = lam0.ravel()[1:]; lp = lam.ravel()[1:]
            def integrand(s):
                t = n*n*s
                if t < 1:
                    delta = np.sum(np.exp(-t*l0)*(-np.expm1(-t*(lp-l0))))
                else:
                    delta = np.sum(np.exp(-t*l0))-np.sum(np.exp(-t*lp))
                return 2*scaled_bessel(t)*float(delta)/s
            lo,e0 = integrate.quad(integrand,0,1,epsabs=3e-11,epsrel=3e-11,limit=200)
            hi,e1 = integrate.quad(integrand,1,np.inf,epsabs=3e-11,epsrel=3e-11,limit=200)
            squared = float(np.dot(alpha,alpha))
            error = abs(value-lo-hi)
            assert error < 2e-10
            assert lo >= -C_LOW*squared/n-2e-11
            assert abs(hi) <= C_HIGH*squared/n+2e-11
            rows.append(dict(side=n,holonomy=alpha,low_time_contribution=lo,
                high_time_contribution=hi,spectral_sum_error=error,
                low_time_lower=-C_LOW*squared/n,high_time_absolute_ceiling=C_HIGH*squared/n,
                quadrature_error_estimate=e0+e1))
    return rows


def heat_hessian_checks():
    rows = []
    for n in (2,3,8):
        for alpha in ([0.,0.,0.],[.3,-.4,.2],[math.pi/2]*3):
            phase,shifted,lam0,lam = symbols(n,alpha)
            lam0 = lam0.ravel()[1:]; lam = lam.ravel()[1:]
            derivative = (4/n*np.sin(shifted)).reshape(3,-1)[:,1:]
            second_diagonal = (8/n**2*np.cos(shifted)).reshape(3,-1)[:,1:]
            for s in (1.,2.,4.):
                t = n*n*s; weight = np.exp(-t*lam)
                Hessian = (derivative*(t*t*weight))@derivative.T
                Hessian -= np.diag(t*(second_diagonal@weight))
                norm = float(np.max(abs(np.linalg.eigvalsh(Hessian))))
                ceiling = C0*(t/n**2)*float(np.sum(np.exp(-t*lam0/8)))
                assert norm <= ceiling+2e-13
                rows.append(dict(side=n,holonomy=alpha,time_over_size_squared=s,
                                 actual_Hessian_norm=norm,analytic_ceiling=ceiling))
    return rows


def fidelity_checks():
    rows = []
    for n in (8,16,32,64):
        for a in (.01,.1,.25):
            phase,shifted,lam0,lam = symbols(n,[a,0.,0.])
            l0 = lam0.ravel()[1:]; l1 = lam.ravel()[1:]
            log_ratio = .5*np.log((l1*(l1+4))/(l0*(l0+4)))
            # Four real oscillator labels for each retained k.
            log_fidelity_squared = -4*float(np.sum(np.logaddexp(log_ratio/2,-log_ratio/2)-math.log(2)))
            ceiling = -FIDELITY_CONSTANT*n*a*a
            assert log_fidelity_squared <= ceiling+2e-12
            p = phase.reshape(3,-1)[:,1:]
            metric = (8/n**2)*float(np.sum(np.sin(p[0])**2*((l0+2)/(l0*(l0+4)))**2))
            assert metric >= 49*n/18432-2e-13
            shift = charged_vacuum_shift(n,[a,0.,0.],False)[0]
            rows.append(dict(side=n,holonomy_axis_shift=a,log_fidelity_squared=log_fidelity_squared,
                proven_log_ceiling=ceiling,frequency_metric=metric,metric_over_size=metric/n,
                hard_vacuum_energy_shift=shift,
                small_shift_metric_ratio=-log_fidelity_squared/(a*a*metric)))
    # Independent one-oscillator normalized Gaussian overlap integrations.
    integrals = []
    for w0,w1 in ((.2,.7),(1.,1.1),(2.,7.)):
        prefactor = (w0*w1)**.25/math.sqrt(math.pi)
        actual,error = integrate.quad(lambda x:prefactor*math.exp(-(w0+w1)*x*x/2),-np.inf,np.inf,
                                      epsabs=2e-13,epsrel=2e-13)
        expected = math.cosh(math.log(w1/w0)/2)**(-.5)
        assert abs(actual-expected)<3e-13
        integrals.append(dict(frequencies=[w0,w1],overlap=actual,closed_form=expected,
                              error=abs(actual-expected),quadrature_error_estimate=error))
    return rows,integrals


def main():
    assert C_LOW+C_HIGH < 24
    rational_ceiling = 36/5+9*637/342
    assert C_LOW+C_HIGH < rational_ceiling < 24
    energy = energy_checks(); split = heat_split_checks(); hessian = heat_hessian_checks()
    fidelity,integrals = fidelity_checks()
    out = dict(status='PASS',constants=dict(low_time=C_LOW,high_time=C_HIGH,
        total=C_LOW+C_HIGH,rational_ceiling=rational_ceiling,rounded_uniform_constant=24,
        fidelity_constant=FIDELITY_CONSTANT),energy_cases=energy,heat_split_cases=split,
        heat_Hessian_cases=hessian,frequency_fidelity_cases=fidelity,scalar_overlap_checks=integrals,
        limitations=['Uniform energy lower bound concerns the exact quadratic oscillator correction along commuting flat backgrounds.',
                     'Fidelity uses a specified fixed-label frequency model, not a global physical gauge-slice identification.',
                     'No interacting Wilson-vacuum comparison or physical mass gap.'])
    path = ROOT/'tmp/ym-uniform-hard-vacuum-diagnostic.json'
    path.write_text(json.dumps(out,indent=2)+'\n')
    print(json.dumps(dict(status='PASS',path=str(path),counts=[len(energy),len(split),len(hessian),len(fidelity),len(integrals)],
                         constants=out['constants'],minimum_energy_ratio=min(r['size_normalized_quadratic_ratio'] for r in energy))))


if __name__ == '__main__':
    main()
