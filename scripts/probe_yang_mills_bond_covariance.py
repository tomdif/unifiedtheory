#!/usr/bin/env python3
"""Check the quadratic frame BOND covariance and its Fourier normalization.

Independent real-space Wick traces use the original roll distribution and
first-frame symbol. This is a finite Gaussian diagnostic, not an actual-law
bound, a proof of the uniform analytic estimates, or a mass-gap proof.
"""
from __future__ import annotations

import hashlib
import itertools
import json
from pathlib import Path

import numpy as np

from probe_yang_mills_predictor_branch import roll_marginal
from probe_yang_mills_quadratic_symbol import phi_symbol
from probe_yang_mills_quadratic_kernel import bilinear_kernel

ROOT = Path(__file__).resolve().parents[1]


def laplacian(p):
    return 4*np.sum(np.sin(np.asarray(p)/2)**2, axis=-1)


def real_space_check():
    length, depth = 3, 4
    radius = (depth+3)*length
    sites = np.array(list(itertools.product(range(length), repeat=4)))
    count = len(sites)
    momenta = 2*np.pi*sites/length
    locations, weights = roll_marginal(length, depth)
    indices = np.array(list(itertools.product(range(len(locations)), repeat=4)))
    points, mass = locations[indices], np.prod(weights[indices], axis=1)
    eta = np.empty((len(points), count, 4), dtype=complex)
    for index, p in enumerate(momenta):
        frame = phi_symbol(p, points, radius)
        eta[:, index, :] = mass@frame-frame
    # Ahat(p)=f^-4 sum_z A(z)exp(-ip.z). Transform each linear form
    # to real input coefficients, ordered by fine site and link direction.
    coefficients = np.fft.fftn(
        eta.reshape((len(points),)+(length,)*4+(4,)), axes=(1, 2, 3, 4)
    ).reshape(len(points), count*4)/count
    imaginary_error = float(np.max(np.abs(coefficients.imag)))
    assert imaginary_error < 2e-14
    coefficients = coefficients.real
    forms = []
    for axis in range(4):
        transverse = [i for i in range(4) if i != axis]
        group = np.ravel_multi_index((points[:, transverse] % length).T, (length,)*3)
        grouped_eta = np.zeros((length**3, count*4))
        np.add.at(grouped_eta, group, mass[:, None]*coefficients)
        # Since f=L, each segment runs around its complete periodic line.
        segment = np.zeros_like(grouped_eta)
        site_group = np.ravel_multi_index(sites[:, transverse].T, (length,)*3)
        segment[site_group, 4*np.arange(count)+axis] = 1.
        raw = grouped_eta.T@segment
        # eta_target=eta_source, so b_i=2 E_w eta cross s_i.
        forms.append(2*(raw-raw.T))
    forms = np.array(forms)
    inverse = np.divide(1., laplacian(momenta), out=np.zeros(count),
                        where=laplacian(momenta)>0)
    green_kernel = np.fft.ifftn(inverse.reshape((length,)*4)).real
    difference = (sites[:, None]-sites[None, :]) % length
    green_sites = green_kernel[tuple(difference[..., i] for i in range(4))]
    green = np.kron(green_sites, np.eye(4))
    real_covariance = np.array([[np.sum((green@a@green)*b) for b in forms]
                                for a in forms])
    # Fourier coefficients of X^T M_i Y: positive, UNNORMALIZED transforms.
    kernels = np.fft.ifftn(
        forms.reshape((4,)+(length,)*4+(4,)+(length,)*4+(4,)),
        axes=(1, 2, 3, 4, 6, 7, 8, 9)
    ).reshape(4, count, 4, count, 4)*count**2
    fourier_covariance = np.einsum('ipmqn,jpmqn,p,q->ij',
                                  kernels, kernels.conj(), inverse, inverse,
                                  optimize=True)/count**2
    fourier_imaginary_error = float(np.max(np.abs(fourier_covariance.imag)))
    covariance_error = float(np.max(np.abs(real_covariance-fourier_covariance)))
    assert covariance_error < 2e-12 and fourier_imaginary_error < 2e-13
    # Test all direction pairs against the separate separable-moment code.
    pairs = [(0, 0), (0, 1), (1, 0), (1, 2), (3, 9), (40, 80)]
    pairs += [tuple(map(int, row)) for row in np.random.default_rng(1907).integers(0, count, (10, 2))]
    kernel_errors = []
    for ip, iq in pairs:
        bond, _, _ = bilinear_kernel(momenta[ip], momenta[iq], length, depth)
        error = float(np.max(np.abs(bond-kernels[:, ip, :, iq, :])))
        assert error < 2e-11
        kernel_errors.append(error)
    eigenvalues = np.linalg.eigvalsh(real_covariance)
    assert eigenvalues.min() > -2e-13
    return dict(block_length=length, fine_period=length, coarse_period=1,
                depth=depth, radius=radius, roll_points=len(points),
                real_input_dimension_per_color=count*4,
                real_coefficient_imaginary_error=imaginary_error,
                real_space_covariance=real_covariance.tolist(),
                covariance_eigenvalues=eigenvalues.tolist(),
                fourier_covariance_error=covariance_error,
                fourier_covariance_imaginary_error=fourier_imaginary_error,
                independent_kernel_mode_pairs=len(pairs),
                maximum_independent_kernel_error=max(kernel_errors),
                colors=3, color_blocks_identical_and_uncorrelated=True,
                beta=1, constant_input_modes_omitted=True)


def cancellation_checks():
    records = []
    mode_pairs = [(np.zeros(4), np.zeros(4)),
                  (np.zeros(4), np.array([.2, -.3, 0, .7])),
                  (np.array([.31, -.47, .22, .63]), np.array([0, .43, 0, -.57])),
                  (np.array([1e-5, 0, -2e-5, 0]), np.array([-1e-5, 3e-5, 0, 0])),
                  (np.array([0, .7, -.8, 0]), np.array([0, -.7, .8, 0]))]
    for length, depth in [(3, 4), (3, 8), (5, 4), (7, 16)]:
        radius = (depth+3)*length
        sigma = np.sqrt(depth*(length**2-1)/12)
        coefficient = 4*length*radius*(radius+2*sigma)
        assert sigma <= radius/12
        for p, q in mode_pairs:
            bond, _, _ = bilinear_kernel(p, q, length, depth)
            norm = float(np.linalg.norm(bond))
            ceiling = float(coefficient*(np.sqrt(laplacian(p))+np.sqrt(laplacian(q))))
            assert norm <= ceiling+1e-12
            records.append(dict(block_length=length, depth=depth,
                                first_mode=p.tolist(), second_mode=q.tolist(),
                                kernel_norm=norm, cancellation_ceiling=ceiling))
    return records


def green_checks():
    records = []
    for period in [2, 3, 4, 7, 15, 31]:
        values = 4*np.sin(np.pi*np.arange(period)/period)**2
        eigenvalues = sum(values.reshape((1,)*i+(period,)+(1,)*(3-i)) for i in range(4))
        inverse = np.divide(1., eigenvalues, out=np.zeros_like(eigenvalues), where=eigenvalues>0)
        diagonal = float(inverse.mean())
        assert diagonal <= 1.25
        records.append(dict(fine_period=period, green_diagonal=diagonal, ceiling=1.25))
    return records


def main():
    paths = ['scripts/probe_yang_mills_bond_covariance.py',
             'scripts/probe_yang_mills_quadratic_kernel.py',
             'scripts/probe_yang_mills_quadratic_symbol.py',
             'scripts/probe_yang_mills_predictor_branch.py']
    report = dict(status='bond_gaussian_covariance_normalization_checks_passed',
                  real_space_check=real_space_check(),
                  cancellation_checks=cancellation_checks(), green_checks=green_checks(),
                  source_sha256={p:hashlib.sha256((ROOT/p).read_bytes()).hexdigest() for p in paths},
                  uniform_estimate_is_analytic_not_lean=True,
                  actual_evolving_law_bound_proved=False, mass_gap_proved=False)
    target = ROOT/'data/yang_mills_bond_covariance_diagnostic.json'
    target.write_text(json.dumps(report, indent=2)+'\n')
    print(json.dumps({k:v for k, v in report.items() if k not in ['cancellation_checks', 'source_sha256']}))


if __name__ == '__main__':
    main()
