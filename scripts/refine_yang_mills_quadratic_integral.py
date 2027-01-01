#!/usr/bin/env python3
"""Refine the comparison-law integral and estimate its analytic lower coefficient.

All reported integrals are numerical estimates, without certified error
bounds. The analytic liminf argument is written separately in the README.
"""
from __future__ import annotations

import hashlib
import json
from pathlib import Path

import numpy as np
from scipy.stats import qmc

from probe_yang_mills_quadratic_integral import estimate, cauchy_draw, cauchy_density

ROOT = Path(__file__).resolve().parents[1]


def transverse_integral(length, seed, power=15):
    samples = []
    for component in range(2):
        u = qmc.Sobol(3, scramble=True, seed=seed+1009*component).random_base2(power)
        samples.append(2*np.pi*(u-.5) if component == 0 else cauchy_draw(u, 1/length))
    p = np.concatenate(samples)
    density = (1+np.prod(cauchy_density(p, 1/length), axis=1))/2
    laplace = 4*np.sum(np.sin(p/2)**2, axis=1)
    value = np.sum(np.sin(length*p)**2, axis=1)/laplace**2
    return dict(integral=float(np.mean(value/density)), samples=len(p),
                density_normalization_check=float(np.mean(1/density)))


def main():
    lower = []
    for length in [3, 7, 15, 31, 63, 127]:
        runs = [transverse_integral(length, 2026111330+100003*r) for r in range(6)]
        values = [r['integral'] for r in runs]
        variance = (length*length-1)/12
        coefficient = length**4/(4608*np.pi**1.5*variance**2.5)
        lower.append(dict(block_length=length, runs=runs,
                          transverse_integral_mean=float(np.mean(values)),
                          transverse_integral_replicate_sd=float(np.std(values, ddof=1)),
                          A_over_L=float(np.mean(values)/length),
                          c_L_estimate=float(coefficient*np.mean(values)),
                          c_L_replicate_sd=float(coefficient*np.std(values, ddof=1))))
    results = []
    cases = [(3, 4), (3, 16), (3, 64), (3, 256), (3, 1024), (7, 64), (15, 64), (31, 64)]
    for length, depth in cases:
        runs = [estimate(length, depth, 9, 2026111327+100003*r) for r in range(4)]
        values = [r['integral'] for r in runs]
        row = dict(block_length=length, rolls=depth, power=9, replicates=4, runs=runs,
                   integral_mean=float(np.mean(values)),
                   replicate_standard_deviation=float(np.std(values, ddof=1)),
                   replicate_minimum=min(values), replicate_maximum=max(values),
                   sqrt_J_times_integral=float(np.sqrt(depth)*np.mean(values)))
        results.append(row)
        print(json.dumps({k:row[k] for k in ['block_length','rolls','integral_mean',
                                           'replicate_standard_deviation','sqrt_J_times_integral']}), flush=True)
    paths = ['scripts/refine_yang_mills_quadratic_integral.py',
             'scripts/probe_yang_mills_quadratic_integral.py',
             'scripts/probe_yang_mills_quadratic_kernel.py',
             'scripts/probe_yang_mills_quadratic_symbol.py']
    sha = lambda p:hashlib.sha256(p.read_bytes()).hexdigest()
    report = dict(status='completed_numerical_refinement_not_a_bound',
                  estimates=results, asymptotic_lower_coefficients=lower,
                  large_L_coefficient_limit=3*np.sqrt(3)/(128*np.pi**2.5),
                  source_sha256={p:sha(ROOT/p) for p in paths},
                  analytic_liminf_lean_verified=False,
                  uniform_integral_upper_bound_proved=False,
                  finite_volume_uniformity_proved=False,
                  actual_evolving_law_bound_proved=False, mass_gap_proved=False,
                  limitations=[
                      'The random-scramble variation measures numerical reproducibility, not a certified error interval.',
                      'The analytic result is a lower bound on a Gaussian comparison integral; it does not prove an upper bound or a moment closure.',
                      'Only the frame contribution is included; raw terms, higher remainders and branches remain open.'])
    (ROOT/'data/yang_mills_quadratic_integral_refinement.json').write_text(json.dumps(report, indent=2)+'\n')


if __name__ == '__main__':
    main()
