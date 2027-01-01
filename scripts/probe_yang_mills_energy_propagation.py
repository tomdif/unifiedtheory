#!/usr/bin/env python3
"""Diagnostics for energy moment propagation and original Gaussian smoothing.

The nonlinear noise identities apply to arbitrary prediction mixtures. The
J^-2 estimate applies to the original linear predictor under a specified
massless Gaussian comparison law, not the actual nonlinear Selected law.
Written proofs and limitations are in external/yang_mills/README.md.
"""
import hashlib
import itertools
import json
import math
from pathlib import Path

import numpy as np

from probe_yang_mills_covariant_noise import differential, face_value, geometry
from probe_yang_mills_energy_noise import coefficients
from probe_yang_mills_linearized_blocking import qexp
from probe_yang_mills_volume_growth import original_symbol

ROOT = Path(__file__).resolve().parents[1]
PIN = ROOT/'tmp/ym-20261028-upstream/submissions/openai-20261028/submission'
PAIRS = list(itertools.combinations(range(4), 2))
A0 = 8/(27*math.pi**2)


def curl(q):
    d = np.expm1(1j*q)
    result = np.zeros(q.shape[:-1]+(6, 4), complex)
    for face, (i, j) in enumerate(PAIRS):
        result[..., face, i] = -d[..., j]
        result[..., face, j] = d[..., i]
    return result


def characteristics(q, length):
    q = (q+np.pi) % (2*np.pi)-np.pi
    u = np.sinc(length*q/(2*np.pi))/np.sinc(q/(2*np.pi))
    segment = length*u*np.exp(.5j*(length-1)*q)
    return q, u, segment


def alias_checks():
    rows = []
    for length, depth in itertools.product([3, 5, 11, 101], [2, 4, 16, 64]):
        errors, margins = [], []
        for k in [0., .001, .3, 1.5, np.pi]:
            _, u, _ = characteristics((k+2*np.pi*np.arange(length))/length, length)
            errors.append(abs(float(np.sum(u*u))-1))
            nearest = float(np.sinc(k/(2*np.pi))/np.sinc(k/(2*np.pi*length)))
            assert abs(u).max() <= abs(nearest)+2e-13
            assert nearest**2 <= 1-A0*k*k+2e-13
            bound = math.exp(-A0*(depth-1)*k*k)
            value = float(np.sum(u**(2*depth)))
            assert value <= bound+2e-12
            margins.append(bound-value)
        assert max(errors) < 3e-13
        rows.append(dict(block_length=length, rolls=depth,
                         alias_parseval_error=max(errors), minimum_bound_margin=min(margins),
                         all_one_dimensional_aliases_retained=True))
    return rows


def frame_checks():
    rows = []
    for length, depth in [(3, 2), (3, 16), (5, 4), (5, 32)]:
        aliases = np.array(list(itertools.product(range(length), repeat=4)))
        for k in [np.zeros(4), np.array([.2, -.3, .4, -.5]), np.array([2., -.8, 1., 2.1])]:
            q, u, segment = characteristics((k+2*np.pi*aliases)/length, length)
            original = original_symbol(q, length, depth)
            lhs = curl(k)@original
            diagonal = np.stack([segment[:, i]*segment[:, j] for i, j in PAIRS], axis=-1)
            rhs = np.prod(u**depth, axis=-1)[:, None, None]*diagonal[:, :, None]*curl(q)
            error = float(abs(lhs-rhs).max())
            assert error < 2e-11
            rows.append(dict(block_length=length, rolls=depth, coarse_frequency=k.tolist(),
                             full_original_frame_curl_identity_error=error,
                             aliases=length**4, frame_cancels_after_curl=True))
    return rows


def heat_checks():
    rows = []
    for period, depth in itertools.product([2, 3, 4, 8, 16], [2, 8, 32, 128]):
        k = 2*np.pi*np.fft.fftfreq(period)
        t = A0*(depth-1)
        # Remove the zero mode without subtracting two nearly equal sums.
        nonzero_1d = float(np.sum(np.exp(-t*k[1:]**2)))
        total = sum(math.comb(4, j)*nonzero_1d**j for j in range(1, 5))/period**4
        bound = 40/(np.pi**4*t*t)
        assert total <= min(1., bound)+1e-13
        rows.append(dict(period=period, rolls=depth, nonzero_heat_average=total,
                         uniform_upper_bound=min(1., bound), zero_mode_omitted=True))
    return rows


def gaussian_spectrum(length, depth, period):
    k1 = 2*np.pi*np.fft.fftfreq(period)
    grid = np.array(list(itertools.product(k1, repeat=4)))
    aliases = np.array(list(itertools.product(range(length), repeat=4)))
    spectrum = np.zeros((len(grid), 6, 6), complex)
    for start in range(0, len(grid), 128):
        k = grid[start:start+128]
        q, u, segment = characteristics((k[:, None, :]+2*np.pi*aliases[None, :, :])/length, length)
        d = curl(q)
        laplacian = np.sum(abs(np.expm1(1j*q))**2, axis=-1)
        inverse = np.divide(1., laplacian, out=np.zeros_like(laplacian), where=laplacian > 1e-25)
        projection = np.einsum('...ia,...ja->...ij', d, d.conj())*inverse[..., None, None]
        diagonal = np.stack([segment[..., i]*segment[..., j] for i, j in PAIRS], axis=-1)
        weight = np.prod(u**(2*depth), axis=-1)/length**4
        block = projection*diagonal[..., :, None]*diagonal.conj()[..., None, :]
        spectrum[start:start+len(k)] = np.sum(weight[..., None, None]*block, axis=1)
    # The exact zero is spoiled only by floating point alias evaluation.
    zero_error = float(abs(spectrum[0]).max())
    assert zero_error < 1e-20
    spectrum[0] = 0
    eig = np.linalg.eigvalsh(spectrum)
    bound = np.exp(-A0*(depth-1)*np.sum(grid*grid, axis=1))
    assert float(eig.min()) > -1e-12 and np.all(eig[:, -1] <= bound+2e-12)
    covariance = np.fft.ifftn(spectrum.reshape((period,)*4+(6, 6)), axes=(0, 1, 2, 3))
    reality_error = float(abs(covariance.imag).max())
    assert reality_error < 2e-13
    covariance = covariance.real
    maximum_diagonal = float(np.diag(covariance[0, 0, 0, 0]).max())
    h = min(1., 3645/(8*(depth-1)**2))
    assert maximum_diagonal <= h+1e-12
    energy_spectrum = np.fft.fftn(1.5*covariance**2, axes=(0, 1, 2, 3)).reshape(-1, 6, 6)
    hermitian_error = float(abs(energy_spectrum-energy_spectrum.conj().transpose(0, 2, 1)).max())
    assert hermitian_error < 1e-12
    energy_eig = np.linalg.eigvalsh(energy_spectrum)
    norm = float(energy_eig[:, -1].max())
    assert float(energy_eig.min()) > -1e-12
    assert norm <= 1.5*maximum_diagonal*float(eig.max())+2e-12
    return dict(block_length=length, rolls=depth, period=period,
                aliases_per_coarse_frequency=length**4, coarse_frequencies=period**4,
                covariance_operator_norm=float(eig.max()), maximum_covariance_diagonal=maximum_diagonal,
                maximum_mean_quadratic_energy_at_beta_one=1.5*maximum_diagonal,
                energy_covariance_operator_norm_at_beta_one=norm,
                analytic_mean_and_covariance_bound_at_beta_one=1.5*h,
                curvature_zero_mode_roundoff=zero_error, covariance_reality_error=reality_error,
                energy_spectrum_hermitian_error=hermitian_error,
                actual_yang_mills_law_not_identified_with_comparison=True,
                original_patch_buffer_satisfied=False, physical_harmonic_sectors_not_resolved=True)


def noise_upper_checks():
    rng = np.random.default_rng(2026111420)
    _, edges, faces, _ = geometry(3)
    incidence = np.zeros((len(faces), len(edges)))
    incidence[np.arange(len(faces))[:, None], faces] = 1
    rows = []
    for scale in [0., .04, .8]:
        centers = qexp(scale*rng.normal(size=(3, len(edges), 3)))
        weights = np.array([.2, .3, .5])
        energies, radial_grams, imaginary_grams, scalars = [], [], [], []
        for center in centers:
            h = face_value(center[faces]); x = h[:, 0]
            j = np.zeros((len(faces), len(edges), 3))
            derivatives = np.stack([differential(center[face]) for face in faces])
            j[np.arange(len(faces))[:, None], faces] = -np.einsum('fi,feij->fej', h[:, 1:], derivatives)
            j = j.reshape(len(faces), -1)
            k = x[:, None]*incidence
            energies.append(1-x); scalars.append(x)
            radial_grams.append(k@k.T); imaginary_grams.append(j@j.T)
        energies, scalars = np.array(energies), np.array(scalars)
        mean = weights@energies; m = float(mean.max())
        centered = energies-mean
        prediction_covariance = centered.T@(weights[:, None]*centered)
        radial_gram = np.einsum('i,ijk->jk', weights, radial_grams)
        imaginary_gram = np.einsum('i,ijk->jk', weights, imaginary_grams)
        assert np.linalg.eigvalsh(radial_gram)[-1] <= 24+1e-12
        assert np.linalg.eigvalsh(imaginary_gram)[-1] <= 48*m+1e-12
        for alpha in [16., 64., 256.]:
            c = coefficients(alpha); a = c['a']
            noise = a**6*(c['radial']*radial_gram+c['b']*imaginary_gram)
            noise += np.diag(c['r']+c['c']*(weights@scalars**2))
            ceiling = 133/alpha**2+48*m/alpha
            norm = float(np.linalg.eigvalsh(noise)[-1])
            assert norm <= ceiling+1e-12
            output = a**8*prediction_covariance+noise
            mean_output = 1-a**4+a**4*mean
            assert mean_output.max() <= m+6/alpha+1e-13
            upper = a**8*prediction_covariance+ceiling*np.eye(len(faces))
            assert np.linalg.eigvalsh(upper-output)[0] >= -1e-12
            rows.append(dict(alpha=alpha, prediction_scale=scale, mixture_weights=weights.tolist(),
                             predicted_mean_energy_ceiling=m, averaged_noise_covariance_norm=norm,
                             analytic_noise_covariance_ceiling=ceiling,
                             maximum_output_mean_energy=float(mean_output.max()),
                             mean_energy_ceiling=m+6/alpha,
                             arbitrary_prediction_mixture_not_selected_law=True))
    return rows


def budget_check():
    kappa, eta_m, eta_k, epsilon_m, epsilon_k = 2., .25, .5, .05, .1
    m = (epsilon_m+6/kappa)/(1-eta_m)
    k = (epsilon_k+133/kappa**2+48*(eta_m*m+epsilon_m)/kappa)/(1-eta_k)
    current_m, current_k = m/2, k/2
    for _ in range(100):
        pred_m = eta_m*current_m+epsilon_m
        current_m, current_k = pred_m+6/kappa, eta_k*current_k+epsilon_k+133/kappa**2+48*pred_m/kappa
        assert current_m <= m+1e-12 and current_k <= k+1e-12
    return [dict(kappa=kappa, eta_mean=eta_m, eta_covariance=eta_k,
                 epsilon_mean=epsilon_m, epsilon_covariance=epsilon_k,
                 invariant_mean_budget=m, invariant_covariance_budget=k,
                 assumed_coupling_ratio_at_most_one=True,
                 actual_prediction_contraction_hypotheses_not_established=True)]


def main():
    groups = dict(alias_parseval_and_decay=alias_checks(), original_frame_curl=frame_checks(),
                  uniform_heat_sum=heat_checks(),
                  massless_gaussian_smoothing=[gaussian_spectrum(l, j, m) for l, j, m in
                      [(3, j, m) for j in [4, 16, 64] for m in [4, 8, 16]]+
                      [(5, j, m) for j in [4, 16] for m in [4, 8]]],
                  actual_noise_upper_transfer=noise_upper_checks(), conditional_budget=budget_check())
    local = ['scripts/probe_yang_mills_energy_propagation.py', 'scripts/probe_yang_mills_energy_noise.py',
             'scripts/probe_yang_mills_covariant_noise.py', 'scripts/probe_yang_mills_volume_growth.py',
             'scripts/probe_yang_mills_linearized_blocking.py']
    upstream = ['YM/RG/Block.lean', 'YM/RG/History.lean']
    sha = lambda p: hashlib.sha256(p.read_bytes()).hexdigest()
    record = dict(status='energy_propagation_diagnostics_passed', **groups,
                  source_sha256={p: sha(ROOT/p) for p in local},
                  upstream_source_sha256={p: sha(PIN/p) for p in upstream},
                  exact_original_noise_upper_transfer_analytic=True,
                  original_linear_predictor_gaussian_j_inverse_squared_bound_analytic=True,
                  all_aliases_and_original_frame_retained=True,
                  conditional_invariant_budget_reduction_analytic=True,
                  actual_full_law_energy_covariance_ceiling_proved=False,
                  nonlinear_prediction_remainder_controlled=False,
                  observable_class_closed_under_transfer=False,
                  original_selected_history_constructed=False,
                  new_statements_lean_verified=False, mass_gap_proved=False)
    (ROOT/'data/yang_mills_energy_propagation_diagnostic.json').write_text(json.dumps(record, indent=2)+'\n')
    print(json.dumps(dict(status=record['status'], cases={k: len(v) for k, v in groups.items()}, mass_gap_proved=False)))


if __name__ == '__main__':
    main()
