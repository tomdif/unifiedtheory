#!/usr/bin/env python3
"""Test quadratic-observable contraction in the original linear comparison.

The additive noise has the exact SU2 imaginary-coordinate distribution.
This remains a linear curvature update, not nonlinear group multiplication.
The written obstruction and nonlinear-noise crossover are in the README.
"""
import hashlib
import itertools
import json
import math
from pathlib import Path

import mpmath as mp
import numpy as np
from numpy.polynomial.legendre import leggauss

from probe_yang_mills_energy_noise import coefficients
from probe_yang_mills_energy_propagation import PAIRS, characteristics, curl
from probe_yang_mills_volume_growth import original_symbol

ROOT = Path(__file__).resolve().parents[1]
PIN = ROOT/'tmp/ym-20261028-upstream/submissions/openai-20261028/submission'


def fourth_parameters(alpha):
    with mp.workdps(80):
        x = mp.mpf(alpha)
        a = mp.besseli(2, x)/mp.besseli(1, x)
        b = a/x
        t = (1-4*b)/(x*x)
        d = t-b*b
        derivative = mp.diff(lambda z: mp.besseli(2, z)/(z*mp.besseli(1, z)), x)/x
        assert d < 0 and abs(d-derivative) < mp.mpf('1e-65')
        return dict(a=float(a), b=float(b), fourth_tensor=float(t), cumulant_tensor=float(d))


def radial_quadrature(alpha, nodes=160):
    x, w = leggauss(nodes)
    theta = (x+1)*np.pi/2
    w = w*np.sin(theta)**2*np.exp(alpha*(np.cos(theta)-1))
    w /= w.sum()
    return np.sin(theta), w


def moment_checks():
    rows = []
    for alpha in [.1, 1., 16., 64., 256.]:
        c = fourth_parameters(alpha)
        radius, weight = radial_quadrature(alpha)
        b_quad = float(weight@(radius**2/3))
        t_quad = float(weight@(radius**4/15))
        error = max(abs(b_quad-c['b']), abs(t_quad-c['fourth_tensor']))
        assert error < 2e-14
        rows.append(dict(alpha=alpha, **c, independent_radial_moment_error=error,
                         second_moment_cubature_not_used_for_fourth_moments=True))
    return rows


def noise_cubature(alpha):
    radius, weights = radial_quadrature(alpha, nodes=64)
    axes = np.concatenate([np.eye(3), -np.eye(3)])
    corners = np.array(list(itertools.product([-1., 1.], repeat=3)))/np.sqrt(3)
    directions = np.concatenate([axes, corners])
    angle_weights = np.r_[np.full(6, .4/6), np.full(8, .6/8)]
    # Angular cubature is exact through degree four. Radial integration is numerical.
    return (radius[:, None, None]*directions[None, :, :]).reshape(-1, 3), (weights[:, None]*angle_weights).ravel()


def two_noise_checks():
    rows = []
    for alpha, signal_variance in [(1., .3), (16., .02)]:
        c = fourth_parameters(alpha)
        points, weights = noise_cubature(alpha)
        first, second = .8, -.3
        y = first*points[:, None, :]+second*points[None, :, :]
        probability = weights[:, None]*weights[None, :]
        norm_squared = np.sum(y*y, axis=-1)
        mean2 = float(np.sum(probability*norm_squared))
        mean4 = float(np.sum(probability*norm_squared**2))
        n = c['b']*(first**2+second**2)
        fourth_load = first**4+second**4
        expected4 = 15*n*n+15*c['cumulant_tensor']*fourth_load
        # Gaussian signal is integrated analytically conditional on this noise.
        mean_q = .5*(3*signal_variance+mean2)
        second_q = .25*(15*signal_variance**2+10*signal_variance*mean2+mean4)
        variance_q = second_q-mean_q**2
        exact_variance = 1.5*(signal_variance+n)**2+3.75*c['cumulant_tensor']*fourth_load
        error = max(abs(mean2-3*n), abs(mean4-expected4), abs(variance_q-exact_variance))
        assert error < 2e-13
        rows.append(dict(alpha=alpha, signal_variance=signal_variance,
                         vector_fourth_and_quadratic_variance_error=error,
                         independent_two_noise_radial_and_angular_quadrature=True))
    return rows


def alias_variance(length, depth, k):
    _, u, _ = characteristics((k+2*np.pi*np.arange(length))/length, length)
    return float(np.sum(u**(2*depth+2)))


def full_spectrum(length, depth, modes):
    aliases = np.array(list(itertools.product(range(length), repeat=4)))
    q = (modes[:, None, :]+2*np.pi*aliases[None, :, :])/length
    original = original_symbol(q.reshape(-1, 4), length, depth).reshape(len(modes), len(aliases), 4, 4)
    coarse_curl = curl(modes)
    rows = coarse_curl[:, None, :, :]@original
    eigen = np.sum(abs(np.expm1(1j*q))**2, axis=-1)
    inverse = np.divide(1., eigen, out=np.zeros_like(eigen), where=eigen > 1e-25)
    return np.einsum('...ia,...ja,...->...ij', rows, rows.conj(), inverse).sum(axis=1)/length**4


def axis_checks():
    rows = []
    for length, depth, k in itertools.product([3, 5], [4, 16], [.01, .4, 2.]):
        spectrum = full_spectrum(length, depth, np.array([[k, 0, 0, 0]]))[0]
        g = alias_variance(length, depth, k)
        expected = np.diag([g, g, g, 0., 0., 0.])
        error = float(abs(spectrum-expected).max())
        assert error < 3e-12
        rows.append(dict(block_length=length, rolls=depth, axial_frequency=k,
                         all_aliases_full_original_symbol_error=error,
                         all_aliases=length**4, predicted_mode_variance_at_beta_one=g))
    return rows


def mode_weight_checks():
    rows = []
    for period in [5, 8, 16, 64]:
        k = 2*np.pi/period
        f = np.sqrt(2/period**4)*np.cos(k*np.arange(period))
        w = np.roll(f, 1)-f
        second = float(period**3*np.sum(w*w))
        fourth = float(period**3*np.sum(w**4))
        laplacian = 4*np.sin(k/2)**2
        error = max(abs(second-laplacian), abs(fourth-1.5*laplacian**2/period**4))
        assert error < 2e-14
        rows.append(dict(period=period, squared_weight_sum=second, fourth_weight_sum=fourth,
                         real_mode_weight_identity_error=error))
    return rows


def long_wave_checks():
    rows = []
    for length, depth, beta, kappa in [(3, 4, 16., .5), (3, 16, 128., 2.), (5, 64, 256., 1.)]:
        c = fourth_parameters(beta*kappa)
        for multiple in [1, 4, 16, 64]:
            period = 128*(depth+4)*multiple
            k = 2*np.pi/period
            laplacian = 4*np.sin(k/2)**2
            g = alias_variance(length, depth, k)
            s, n = g/beta, c['b']*laplacian
            fourth_load = 1.5*laplacian**2/period**4
            x = n/s
            y = 2.5*c['cumulant_tensor']*fourth_load/(s*s)
            loss = (2*x+x*x+y)/(1+2*x+x*x+y)
            upper = 16*np.pi**2/(kappa*period**2)
            assert g >= .5 and 0 < loss <= upper
            assert 100*((depth+3)*length+1) <= period*length
            target = 8*np.pi**2*beta*c['b']
            assert abs(loss*period**2/target-1) < .01
            rows.append(dict(block_length=length, rolls=depth, beta=beta, kappa=kappa,
                             period=period, predicted_normalized_mode_variance=g,
                             exact_quadratic_transfer_variance_loss=loss,
                             analytic_loss_upper_bound=upper,
                             period_squared_loss=loss*period**2,
                             asymptotic_period_squared_loss=target,
                             original_patch_buffer_satisfied=True,
                             exact_compact_noise_law_but_linear_addition=True,
                             actual_selected_law_not_sampled=True))
    return rows


def local_energy_checks():
    rows = []
    period, length = 4, 3
    k1 = 2*np.pi*np.fft.fftfreq(period)
    modes = np.array(list(itertools.product(k1, repeat=4)))
    d = curl(modes)
    curl_gram = d@d.conj().transpose(0, 2, 1)
    unsigned = np.zeros((len(modes), 6, 4), complex)
    for face, (i, j) in enumerate(PAIRS):
        unsigned[:, face, i] = 1+np.exp(1j*modes[:, j])
        unsigned[:, face, j] = 1+np.exp(1j*modes[:, i])
    incidence_gram = unsigned@unsigned.conj().transpose(0, 2, 1)
    for depth in [4, 16]:
        prediction = full_spectrum(length, depth, modes)
        assert np.linalg.eigvalsh(prediction).max() <= 1+1e-12
        for beta, kappa in itertools.product([16., 128.], [.5, 2.]):
            c = fourth_parameters(beta*kappa)
            spectrum = prediction/beta+c['b']*curl_gram
            cov = np.fft.ifftn(spectrum.reshape((period,)*4+(6, 6)), axes=(0, 1, 2, 3))
            assert abs(cov.imag).max() < 1e-12
            wick = np.fft.fftn(1.5*cov.real**2, axes=(0, 1, 2, 3)).reshape(-1, 6, 6)
            correction = 3.75*c['cumulant_tensor']*incidence_gram
            energy = wick+correction
            scaled_values = beta**2*np.linalg.eigvalsh(energy)
            upper = 1.5*(1+16/kappa)**2
            assert scaled_values.min() >= -1e-10 and scaled_values.max() <= upper+1e-10
            assert np.linalg.eigvalsh(correction).max() < 1e-12
            rows.append(dict(period=period, block_length=length, rolls=depth, beta=beta, kappa=kappa,
                             beta_squared_local_energy_covariance_norm=float(scaled_values.max()),
                             uniform_joint_energy_ceiling=upper,
                             nonpositive_compact_noise_fourth_cumulant_retained=True,
                             comparison_not_actual_group_update=True,
                             original_patch_buffer_satisfied=False))
    return rows


def nonlinear_crossover():
    rows = []
    for alpha in [16., 64., 256., 1024.]:
        c = coefficients(alpha)
        for period in [16, 64, 256]:
            laplacian = 4*np.sin(np.pi/period)**2
            linear = c['b']*c['a']**6*laplacian
            nonlinear = c['r']
            rows.append(dict(alpha=alpha, period=period,
                             actual_flat_prediction_noise_linear_covariance=linear,
                             actual_flat_prediction_noise_residual_covariance=nonlinear,
                             residual_to_linear_ratio=nonlinear/linear,
                             approximate_large_alpha_crossover_period=float(np.pi*np.sqrt(alpha/3)),
                             this_covariance_uses_actual_nonlinear_group_noise=True,
                             no_mass_gap_inferred_from_positive_covariance_floor=True))
    return rows


def main():
    groups = dict(compact_noise_fourth_moments=moment_checks(), two_noise_quadrature=two_noise_checks(),
                  original_axial_aliases=axis_checks(), real_mode_weights=mode_weight_checks(),
                  buffered_long_wavelength_losses=long_wave_checks(),
                  joint_local_energy_ceiling=local_energy_checks(),
                  actual_nonlinear_noise_crossover=nonlinear_crossover())
    local = ['scripts/probe_yang_mills_quadratic_closure.py', 'scripts/probe_yang_mills_energy_propagation.py',
             'scripts/probe_yang_mills_energy_noise.py', 'scripts/probe_yang_mills_volume_growth.py',
             'scripts/probe_yang_mills_covariant_noise.py']
    upstream = ['YM/RG/Block.lean', 'YM/RG/History.lean', 'YM/RG/Patch.lean']
    sha = lambda p: hashlib.sha256(p.read_bytes()).hexdigest()
    record = dict(status='quadratic_closure_diagnostics_passed', **groups,
                  source_sha256={p: sha(ROOT/p) for p in local},
                  upstream_source_sha256={p: sha(PIN/p) for p in upstream},
                  nonpositive_compact_noise_fourth_cumulant_analytic=True,
                  linear_model_joint_energy_ceiling_with_exact_noise_analytic=True,
                  no_uniform_contraction_for_all_linear_model_quadratic_observables_analytic=True,
                  original_full_linear_predictor_and_aliases_retained=True,
                  actual_nonlinear_noise_crossover_analytic=True,
                  actual_nonlinear_channel_contraction_disproved=False,
                  minimal_transfer_generated_observable_class_characterized=False,
                  actual_full_law_energy_covariance_ceiling_proved=False,
                  new_statements_lean_verified=False, mass_gap_proved=False)
    (ROOT/'data/yang_mills_quadratic_closure_diagnostic.json').write_text(json.dumps(record, indent=2)+'\n')
    print(json.dumps(dict(status=record['status'], cases={k: len(v) for k, v in groups.items()}, mass_gap_proved=False)))


if __name__ == '__main__':
    main()
