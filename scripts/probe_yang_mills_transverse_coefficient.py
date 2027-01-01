#!/usr/bin/env python3
"""Evaluate the Gaussian liminf coefficient via a positive Bessel integral.

The exact integral reduction is analytic. Adaptive/Gauss quadrature and
high-precision tail checks improve numerical reliability but are not an
interval certificate or a mass-gap proof.
"""
from __future__ import annotations

import hashlib
import json
from pathlib import Path

import mpmath as mp
import numpy as np
from scipy.integrate import quad
from scipy.special import ive

ROOT = Path(__file__).resolve().parents[1]


def scaled_bessel_series(order, t):
    """Six terms for sqrt(4pi t) exp(-2t) I_order(2t), used at t>=400L^2."""
    order = np.asarray(order, dtype=float)
    value = np.ones_like(order)
    term = value.copy()
    for k in range(1, 7):
        term *= -(4*order*order-(2*k-1)**2)/(16*k*t)
        value += term
    return value


def mapped_integrand(u, length):
    # t=L^2 [u/(1-u)]^2, positive recurrence sum, normalized by L.
    if u == 0:
        return 0.
    if u == 1:
        return 3/(8*np.pi**1.5)
    r = u/(1-u)
    t = (length*r)**2
    odd = np.arange(1, 2*length, 2)
    if r >= 20:
        zero = float(scaled_bessel_series(0, t))
        weighted = odd@scaled_bessel_series(odd, t)/(length*length)
        return 3*zero*zero*weighted/(8*np.pi**1.5*u*u)
    return (3*length*r*ive(0, 2*t)**2*np.sum(odd*ive(odd, 2*t))
            /(1-u)**2)


def calibration_checks():
    recurrence, series = [], []
    for length in [3, 7, 31, 127]:
        odd = np.arange(1, 2*length, 2)
        for t in [.001, .1, 1., 10., 100.]:
            difference = t*(ive(0, 2*t)-ive(2*length, 2*t))
            positive = float(odd@ive(odd, 2*t))
            error = abs(difference-positive)/max(1., abs(positive))
            assert error < 3e-14
            recurrence.append(dict(block_length=length, t=t, relative_error=error))
        for r in [20, 100]:
            t = (length*r)**2
            for order in [0, 1, 2*length-1]:
                with mp.workdps(70):
                    x = mp.mpf(2)*t
                    reference = mp.sqrt(2*mp.pi*x)*mp.exp(-x)*mp.besseli(order, x)
                    approximation = scaled_bessel_series(order, t)
                    error = float(abs(mp.mpf(float(approximation))/reference-1))
                assert error < 5e-15
                series.append(dict(block_length=length, scaled_radius=r, order=order,
                                   relative_error_to_70_digits=error))
    return recurrence, series


def main():
    recurrence, series = calibration_checks()
    old = json.loads((ROOT/'data/yang_mills_quadratic_integral_refinement.json').read_text())
    estimates = {r['block_length']:r for r in old['asymptotic_lower_coefficients']}
    nodes, weights = np.polynomial.legendre.leggauss(768)
    records = []
    for length in [3, 7, 15, 31, 63, 127]:
        value, error = quad(lambda u:mapped_integrand(u, length), 0, 1,
                            epsabs=3e-12, epsrel=3e-12, limit=250,
                            points=[.01, .1, .5, .9, .99])
        gauss = float(weights@np.array([mapped_integrand((x+1)/2, length) for x in nodes])/2)
        discrepancy = abs(value-gauss)
        assert discrepancy < 5e-10
        variance = (length*length-1)/12
        coefficient = value*length**5/(4608*np.pi**1.5*variance**2.5)
        previous = estimates[length]
        records.append(dict(block_length=length, A_over_L=value,
                            A_L=value*length, c_L=coefficient,
                            adaptive_internal_error_estimate=error,
                            independent_gauss_rule_value=gauss,
                            quadrature_discrepancy=discrepancy,
                            prior_importance_QMC_A_over_L=previous['A_over_L'],
                            prior_relative_difference=(previous['A_over_L']-value)/value,
                            prior_c_L_replicate_sd=previous['c_L_replicate_sd']))
    paths = ['scripts/probe_yang_mills_transverse_coefficient.py',
             'data/yang_mills_quadratic_integral_refinement.json']
    sha = lambda p:hashlib.sha256(p.read_bytes()).hexdigest()
    report = dict(status='positive_integral_numerical_checks_passed',
                  recurrence_checks=recurrence, asymptotic_tail_checks=series,
                  coefficients=records,
                  analytic_coefficient_limit=3*np.sqrt(3)/(128*np.pi**2.5),
                  source_sha256={p:sha(ROOT/p) for p in paths},
                  primary_formula_sources=[
                      'https://dlmf.nist.gov/10.32.E3',
                      'https://dlmf.nist.gov/10.29.E1',
                      'https://dlmf.nist.gov/10.40.E1'],
                  interval_quadrature_certified=False,
                  full_kernel_upper_bound_proved=False,
                  actual_evolving_law_bound_proved=False, mass_gap_proved=False,
                  limitations=[
                      'Quadrature error estimates and agreement are numerical checks; the tail uses six asymptotic terms checked against high precision, without an interval remainder certificate.',
                      'The earlier 3D importance-QMC replicate spread understated a systematic discrepancy; its means are preserved for comparison, not promoted to certified coefficients.',
                      'This coefficient belongs to an analytic Gaussian liminf lower bound. It does not prove a matching upper bound or transfer to the actual Yang-Mills law.'])
    (ROOT/'data/yang_mills_transverse_coefficient_diagnostic.json').write_text(json.dumps(report, indent=2)+'\n')
    print(json.dumps(dict(status=report['status'], coefficients=len(records),
                          maximum_prior_relative_difference=max(abs(r['prior_relative_difference']) for r in records),
                          mass_gap_proved=False)))


if __name__ == '__main__':
    main()
