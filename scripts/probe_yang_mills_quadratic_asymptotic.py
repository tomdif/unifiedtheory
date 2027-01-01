#!/usr/bin/env python3
"""Check the pointwise scaling used in an analytic Gaussian liminf bound.

The analytic Fatou argument and coefficient evaluation are in the README.
Finite checks do not certify that argument in Lean or supply an upper bound.
"""
from __future__ import annotations

import hashlib
import json
from pathlib import Path

import numpy as np

from probe_yang_mills_quadratic_integral import batch_kernel, FACES

ROOT = Path(__file__).resolve().parents[1]


def h(a):
    return (np.sinc(a/np.pi)-1)/(1j*a)


def main():
    records = []
    for length in [3, 7, 15]:
        for axis in [0, 2]:
            other = [i for i in range(4) if i != axis]
            transverse = np.array([.31, -.47, .63])
            z = np.array([.3, -.6, .4])
            a, b = 1.2, -.8
            variance = (length*length-1)/12
            selected = [(f, other.index(i), other.index(j)) for f, (i, j) in enumerate(FACES)
                        if i != axis and j != axis]
            sine = np.sin(length*transverse)
            expected = np.array([-length/8*h(a)*h(b)*(z[i]*sine[j]-z[j]*sine[i])
                                 *np.exp(-np.dot(z, z)/2) for _, i, j in selected])
            errors = []
            for depth in [16, 64, 256, 1024, 4096, 16384]:
                radius = (depth+3)*length
                p, q = np.zeros(4), np.zeros(4)
                p[axis], q[axis] = a/radius, b/radius
                p[other], q[other] = transverse, -transverse+z/np.sqrt(depth*variance)
                value = batch_kernel(p[None], q[None], length, depth)[0]
                observed = np.array([value[f, axis, axis] for f, _, _ in selected])
                observed *= np.sqrt(depth*variance)/radius**2
                error = float(np.linalg.norm(observed-expected)/np.linalg.norm(expected))
                errors.append(error)
                records.append(dict(block_length=length, input_direction=axis, rolls=depth,
                                    rescaled_coefficient_real=observed.real.tolist(),
                                    rescaled_coefficient_imaginary=observed.imag.tolist(),
                                    limiting_coefficient_real=expected.real.tolist(),
                                    limiting_coefficient_imaginary=expected.imag.tolist(),
                                    relative_error=error))
            assert errors[-1] < .025 and errors[-1] < errors[0]/10
    uniform_lower = np.sqrt(3)/(8*np.pi**5.5)
    large_length = 3*np.sqrt(3)/(128*np.pi**2.5)
    assert 0 < uniform_lower < large_length
    paths = ['scripts/probe_yang_mills_quadratic_asymptotic.py',
             'scripts/probe_yang_mills_quadratic_integral.py',
             'scripts/probe_yang_mills_quadratic_kernel.py']
    sha = lambda p:hashlib.sha256(p.read_bytes()).hexdigest()
    report = dict(status='pointwise_asymptotic_checks_passed', cases=records,
                  universal_positive_liminf_coefficient_lower=uniform_lower,
                  large_L_coefficient_limit=large_length,
                  source_sha256={p:sha(ROOT/p) for p in paths},
                  analytic_liminf_lean_verified=False,
                  uniform_integral_upper_bound_proved=False,
                  actual_evolving_law_bound_proved=False, mass_gap_proved=False,
                  limitations=[
                      'Numerical pointwise convergence checks do not constitute an integration theorem; the nonnegative Fatou lower-bound argument is written analytically.',
                      'A liminf lower bound does not assert a matching upper bound or an asymptotic equality.',
                      'The law is a Gaussian comparison, not the actual evolved nonabelian law.'])
    (ROOT/'data/yang_mills_quadratic_asymptotic_diagnostic.json').write_text(json.dumps(report, indent=2)+'\n')
    print(json.dumps(dict(status=report['status'], cases=len(records), mass_gap_proved=False)))


if __name__ == '__main__':
    main()
