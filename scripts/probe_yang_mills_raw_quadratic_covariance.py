#!/usr/bin/env python3
"""Independently check the real-space normalization of the log obstruction.

Build the quadratic plaquette form and real Gaussian covariance as matrices,
then use its exact Wick trace. This tests the Fourier formula's factor and
zero-mode convention, not a mass-gap claim or the asymptotic proof.
"""
from __future__ import annotations

import hashlib
import itertools
import json
from pathlib import Path

import numpy as np

from probe_yang_mills_raw_quadratic import one_site_variance

ROOT = Path(__file__).resolve().parents[1]


def matrix_check(length):
    points = np.array(list(itertools.product(range(length), repeat=4)))
    count = len(points)
    eye = np.eye(4, dtype=int)
    index = lambda p:np.ravel_multi_index((p % length).T, (length,)*4)
    # L^2 times the spatial mean of the fine plaquette mixed coefficient:
    # A_i(x)B_j(x+i)-A_i(x)B_j(x)
    #   +A_i(x+j)B_j(x+i)+A_i(x+j)B_j(x).
    form = np.zeros((count, count))
    x, xi, xj = index(points), index(points+eye[0]), index(points+eye[1])
    form[x, xi] += length**2/count
    form[x, x] -= length**2/count
    form[xj, xi] += length**2/count
    form[xj, x] += length**2/count
    frequency = 2*np.pi*np.arange(length)/length
    laplace = sum(np.reshape(4*np.sin(frequency/2)**2, (1,)*i+(length,)+(1,)*(3-i))
                  for i in range(4))
    inverse = np.divide(1., laplace, out=np.zeros_like(laplace), where=laplace>0)
    covariance_kernel = np.fft.ifftn(inverse).real
    difference = (points[:, None, :]-points[None, :, :]) % length
    covariance = covariance_kernel[tuple(difference[..., i] for i in range(4))]
    assert np.max(np.abs(covariance.sum(axis=0))) < 1e-13
    # Independent real Gaussian inputs X,Y: E(X^T M Y)^2 = tr(M G M^T G).
    variance = float(np.trace(form@covariance@form.T@covariance))
    fourier = one_site_variance(length)['mixed_component_variance_times_beta_squared']
    error = abs(variance-fourier)
    assert error < 2e-13
    return dict(block_length=length, real_field_sites=count, real_space_wick_trace=variance,
                fourier_sum=fourier, difference=error, beta=1, constant_mode_omitted=True)


def main():
    paths = ['scripts/probe_yang_mills_raw_quadratic_covariance.py',
             'scripts/probe_yang_mills_raw_quadratic.py']
    report = dict(status='real_space_gaussian_normalization_checks_passed',
                  checks=[matrix_check(l) for l in [3, 5]],
                  source_sha256={p:hashlib.sha256((ROOT/p).read_bytes()).hexdigest() for p in paths},
                  actual_evolving_law_bound_proved=False, mass_gap_proved=False)
    (ROOT/'data/yang_mills_raw_quadratic_covariance_diagnostic.json').write_text(json.dumps(report, indent=2)+'\n')
    print(json.dumps(report))


if __name__ == '__main__':
    main()
