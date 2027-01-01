#!/usr/bin/env python3
"""Exact finite Fourier formulas evaluated numerically in a Gaussian comparison model.

The model has independent real link potentials with covariance
(-Delta)^+ / beta in each direction, with zero modes removed. It is NOT the
nonabelian Wilson measure or an evolved YM law. Commuting SU(2) phases turn
its loop circulation into squared chord 2*(1-cos(theta)).

For a nonwrapping L-square, the conserved loop current has norm squared 4L.
Every Laplacian eigenvalue is <=16, so its circulation variance is >=L/(4beta).
Translation averaging AFTER squaring does not change the expectation.
This is a diagnostic for the proposed majorant, not a mass-gap result.
"""
from __future__ import annotations

import hashlib
import json
from pathlib import Path

import numpy as np

ROOT = Path(__file__).resolve().parents[1]


def loop_spectrum(period: int, length: int):
    if not 0 < length < period:
        raise ValueError("Require a nonwrapping square with 0<L<period")
    k = 2 * np.pi * np.arange(period) / period
    segment = np.exp(-1j * np.outer(k, np.arange(length))).sum(axis=1)
    difference = np.abs(1 - np.exp(-1j * length * k)) ** 2
    q = np.abs(segment[:, None]) ** 2 * difference[None, :]
    q += difference[:, None] * np.abs(segment[None, :]) ** 2
    q[0, 0] = 0
    # Independent construction of the oriented current verifies the Fourier formula.
    j0 = np.zeros((period, period))
    j1 = np.zeros_like(j0)
    j0[:length, 0], j0[:length, length] = 1, -1
    j1[length, :length], j1[0, :length] = 1, -1
    divergence = j0 - np.roll(j0, 1, axis=0) + j1 - np.roll(j1, 1, axis=1)
    assert np.array_equal(divergence, np.zeros_like(divergence))
    assert np.sum(j0*j0 + j1*j1) == 4*length
    direct = np.abs(np.fft.fft2(j0))**2 + np.abs(np.fft.fft2(j1))**2
    np.testing.assert_allclose(q, direct, rtol=2e-12, atol=2e-10)
    np.testing.assert_allclose(q.sum()/period**2, 4*length, rtol=2e-13)
    return k, segment, q


def variances(period: int, length: int, depth: int):
    k, segment, q = loop_spectrum(period, length)
    eigen = 4*np.sin(k/2)**2
    transverse = eigen[:, None] + eigen[None, :]
    # J convolutions of the centered uniform L-block in each of four directions.
    smooth = np.clip(np.abs(segment)/length, 0, 1)**(2*depth)
    transverse_smooth = smooth[:, None]*smooth[None, :]
    plane_eigen = eigen[:, None] + eigen[None, :]
    # The translated-loop covariance is diagonalized by the torus Fourier basis.
    # Transverse momentum zero maximizes its eigenvalue for each planar momentum.
    loop_covariance_op = float(np.max(np.divide(q, plane_eigen,
        out=np.zeros_like(q), where=plane_eigen > 0)))
    np.testing.assert_array_less(q, length**4*plane_eigen + 1e-8)
    weight_l2_squared = float(np.mean(smooth)**4)
    assert weight_l2_squared <= length**(-4) + 1e-14
    concentration_proxy = loop_covariance_op*weight_l2_squared
    assert 0 <= concentration_proxy <= 1 + 1e-10
    raw, averaged = 0., 0.
    for i in range(period):
        for j in range(period):
            if q[i, j] == 0:
                continue
            denominator = eigen[i]+eigen[j]+transverse
            inverse = np.divide(1., denominator, out=np.zeros_like(denominator), where=denominator > 0)
            raw += q[i, j]*inverse.sum()
            averaged += q[i, j]*smooth[i]*smooth[j]*(inverse*transverse_smooth).sum()
    raw /= period**4
    averaged /= period**4
    assert raw >= length/4 - 1e-11
    assert -1e-13 <= averaged <= min(raw, 1.) + 1e-13
    return raw, averaged, loop_covariance_op, weight_l2_squared, concentration_proxy


def straight_connector_dispersion(period: int, length: int, depth: int):
    """Exact Gaussian expectation for fixed identity frames, evaluated by FFT.

    These straight open transports are not the actual selected YM connectors.
    D=1-|sum w exp(i eta)|^2; its expectation depends only on phase differences.
    """
    k, segment, _ = loop_spectrum(period, length)
    eigen = 4*np.sin(k/2)**2
    eigen4 = (eigen[:, None, None, None] + eigen[None, :, None, None]
              + eigen[None, None, :, None] + eigen[None, None, None, :])
    spectrum = np.divide(np.abs(segment[:, None, None, None])**2, eigen4,
                         out=np.zeros_like(eigen4), where=eigen4 > 0)
    covariance = np.fft.ifftn(spectrum).real
    smooth = np.clip(np.abs(segment)/length, 0, 1)**(2*depth)
    weight_spectrum = (smooth[:, None, None, None]*smooth[None, :, None, None]
                       *smooth[None, None, :, None]*smooth[None, None, None, :])
    pair_weight = np.fft.ifftn(weight_spectrum).real
    assert pair_weight.min() >= -1e-13
    np.testing.assert_allclose(pair_weight.sum(), 1, atol=1e-12)
    raw = float(covariance.flat[0])
    averaged = float(np.mean(spectrum*weight_spectrum))
    np.testing.assert_allclose(np.sum(pair_weight*covariance), averaged, atol=1e-12)
    difference = raw-covariance
    assert difference.min() >= -1e-12 and difference.max() <= 2*raw+1e-12
    transverse_collision = float(pair_weight[:, 0, 0, 0].sum())
    assert transverse_collision <= length**(-3)+1e-12
    disjoint = np.ones(difference.shape, dtype=bool)
    disjoint[:, 0, 0, 0] = False
    assert difference[disjoint].min() >= length/16-1e-11
    results = []
    for power in [1, 2, 3]:
        beta = float(length**power)
        expected = float(np.sum(pair_weight*(-np.expm1(-difference/beta))))
        # Concavity bounds independently check the exact expectation formula.
        lower = -np.expm1(-2*raw/beta)*(raw-averaged)/(2*raw)
        upper = (raw-averaged)/beta
        assert -1e-12 <= lower <= expected+1e-12 <= upper+2e-12
        geometric_lower = float((1-length**(-3))*(-np.expm1(-length/(16*beta))))
        assert geometric_lower <= expected+1e-12
        results.append(dict(beta_power=power, beta=beta, expected_dispersion=expected,
                            geometric_expected_dispersion_lower=geometric_lower,
                            beta_times_squared_geometric_lower=beta*geometric_lower**2,
                            beta_times_squared_expected_dispersion=beta*expected**2))
    return dict(period=period, block_length=length, averaging_depth=depth,
                beta_times_straight_phase_variance=raw,
                beta_times_averaged_straight_phase_variance=averaged,
                sampling_transverse_collision_probability=transverse_collision,
                results=results)


def main():
    penalty = .01
    results = []
    for period, length, depth in [(32,3,4),(64,3,4),(64,5,4),(64,9,4),(64,15,4),(64,5,8)]:
        raw, averaged, covariance_op, weight_l2, concentration_proxy = variances(period, length, depth)
        beta = float(length*length)
        expected_raw = -2*np.expm1(-raw/(2*beta))
        expected_averaged = -2*np.expm1(-averaged/(2*beta))
        mean_phase_squared = float(np.exp(-raw/beta))
        directional_ratio = 64*penalty*concentration_proxy/mean_phase_squared
        universal_directional_ratio = 64*penalty/mean_phase_squared
        results.append(dict(period=period, block_length=length, averaging_depth=depth,
                            beta=beta, beta_times_raw_phase_variance=raw,
                            beta_times_averaged_phase_variance=averaged,
                            beta_times_loop_covariance_operator_norm=covariance_op,
                            folded_sampling_weight_l2_squared=weight_l2,
                            beta_times_nonlinear_coordinate_concentration_proxy=concentration_proxy,
                            squared_expected_group_mean=mean_phase_squared,
                            fixed_frame_directional_moment_upper=float((1-directional_ratio)**(-.5))
                                if directional_ratio < 1 else None,
                            fixed_frame_directional_moment_universal_proxy_upper=float((1-universal_directional_ratio)**(-.5))
                                if universal_directional_ratio < 1 else None,
                            expected_raw_rectangle_squared_chord=expected_raw,
                            expected_averaged_phase_squared_chord=expected_averaged,
                            averaged_phase_exponential_moment_upper=float((1-8*penalty*averaged)**(-.5)),
                            log_weighted_moment_lower=4*beta*penalty*expected_raw,
                            log_group_average_moment_radial_lower=float(beta*penalty*expected_raw**2),
                            universal_log_moment_lower=-8*beta*penalty*np.expm1(-length/(8*beta))))
    scaling = []
    for length in [8,32,128]:
        for power in [1,2,3]:
            beta = float(length**power)
            bias = -np.expm1(-length/(8*beta))
            scaling.append(dict(block_length=length,beta_power=power,beta=beta,
                                old_log_moment_lower=float(8*beta*penalty*bias),
                                group_average_log_moment_radial_lower=float(4*beta*penalty*bias*bias)))
    report = dict(
        schema_version=1, status="diagnostic_checks_passed",
        script_sha256=hashlib.sha256(Path(__file__).read_bytes()).hexdigest(),
        numpy_version=np.__version__, model="4D periodic Gaussian link potential; zero modes removed",
        covariance="delta_mu_nu * inverse_lattice_laplacian / beta",
        nonabelian_wilson_law=False, actual_evolved_law=False, lean_verified=False,
        mass_gap_proved=False, actual_predicted_loop_moment_refuted=False,
        weighted_majorant_gaussian_obstruction="For C>=2R and normalized frame weights, log M >= 8*beta*penalty*(1-exp(-L/(8*beta))). This diverges when both beta and L diverge, independently of J.",
        derivation="The loop current is conserved, has squared norm 4L and zero constant modes. Nonzero lattice-Laplacian eigenvalues are <=16. Thus Var(theta)>=L/(4beta). Gaussian E cos(theta)=exp(-Var(theta)/2). Translation invariance and normalized weights give E R=2*(1-exp(-Var(theta)/2)). Apply C>=2R and Jensen to M.",
        averaged_proxy_uniform_bound="For the circulation averaged before exponentiation, sigma^2=beta*Var(mean theta)<=1: |loop_current(k)|^2<=L^4*lambda(k), and Parseval gives mean_k |sampling_filter(k)|^2=sum_y weight(y)^2<=L^-4. For 0<penalty<1/8, E exp(4*beta*penalty*chord(exp(i*mean theta))^2)<=(1-8*penalty)^(-1/2). This is a Gaussian proxy, not the nonlinear YM predictor, and is not Lean verified.",
        averaged_proxy_uniform_moment_upper=float((1-8*penalty)**(-.5)),
        group_average_radial_barrier="For the actual cancellation-preserving SU2 cost evaluated under this Gaussian comparison input, real(encode(connector_loop))=cos(theta), even with tag-dependent conjugating frames. Jensen yields Mavg>=exp(4*beta*penalty*(1-exp(-L/(8*beta)))^2). In the regime L/beta->0 this lower exponent is asymptotic to penalty*L^2/(16*beta). This is a necessary-condition diagnostic, not a uniform upper bound, not a Wilson/evolved-law obstruction and not Lean verified.",
        fixed_frame_directional_bound="Let Z=sum_y w_y exp(i theta_y), m=E Z=exp(-v/(2 beta)), v=beta Var(theta_y), with fixed commuting frames. Set H=|Z/|Z|-1|^2 for Z!=0 and H=4 at zero. If K=beta*||Cov(theta)||op*sum_y w_y^2<=1 and 64*penalty*K<m^2, then E exp(4*beta*penalty*H)<=(1-64*penalty*K/m^2)^(-1/2). Thus v/beta<=B and penalty<exp(-B)/64 suffice uniformly, using K<=1. This analytic argument is not Lean verified and does not control actual configuration-dependent connector frames or squared dispersion.",
        fixed_frame_directional_derivation="Each real coordinate of Z has Euclidean gradient norm <=||w||2. Gaussian concentration gives centered coordinate sub-Gaussian proxy K/beta. For a centered sub-Gaussian X with this proxy, an auxiliary normal integral gives E exp(c*beta*X^2)<=(1-2*c*K)^(-1/2). Cauchy-Schwarz controls the two coordinates without independence. Radial projection gives H<=4*|Z-m|^2/m^2, including Z=0. Taking c=16*penalty/m^2 yields the bound. The covariance eigenvalue is |loop_current(k)|^2/(beta*lambda(k))<=L^4/beta, and sum w^2<=L^-4.",
        gaussian_concentration_source="https://elliotpaquette.github.io/high-dimensional-probability/lectures/11-gaussian-concentration.html",
        directional_law_bridge_proved=False,
        refined_dispersion_necessary_condition="Cref=min(Cavg,Cdir)>=(50+4/predictor_cut^2)*B2. Under the normalized joint input/frame-tag law nu, Jensen therefore gives log Mref>=2*beta*penalty*(50+4/predictor_cut^2)*sum_e (E_nu D_e)^2. Radial projection removes one loop-term obstruction but leaves a squared-dispersion moment requirement. This displayed consequence is not a separately audited Lean endpoint.",
        straight_connector_scope="Fixed identity frames and commuting Gaussian straight open transports only; not actual selected connector frames. For C(y)=beta Cov(eta_0,eta_y), exact E D=sum_y (w autocorrelation)(y)*(1-exp(-(C(0)-C(y))/beta)). Finite FFT values check the formulas; the separate analytic lower-bound argument is not Lean verified. No Wilson/evolved-law counterexample follows.",
        straight_connector_geometric_lower="For every period>L, J>=1, beta>0 and L>1 in this fixed-frame Gaussian model, E D>=(1-L^-3)*(1-exp(-L/(16*beta))). Two translated straight currents on different transverse lines have disjoint support; their difference has norm squared 2L and zero constant modes. Since lambda<=16, Var(eta_y-eta_z)>=L/(8*beta). Independent sampling has transverse-line collision probability <=L^-3. The Gaussian cosine formula gives the bound. Consequently a model cost Cref>=K2*sum of four D_e^2 obeys log E exp(2*beta*penalty*Cref)>=8*beta*penalty*K2*(1-L^-3)^2*(1-exp(-L/(16*beta)))^2. When L/beta->0 this is asymptotic to penalty*K2*L^2/(32*beta); along beta,L->infinity, uniform boundedness requires L^2/beta bounded. This model result is analytic, not Lean verified, and does not identify the actual selected frames.",
        straight_connector_diagnostics=[straight_connector_dispersion(32, length, 4)
                                        for length in [3, 5, 9, 15]],
        limitation="This comparison law is not Wilson or an RG history. Averaging the real circulation first is not the nonlinear nonabelian predictor. Numerical periods check Fourier identities; the analytic lower bound holds for every period>L, including periods satisfying the YM patch buffer.",
        penalty=penalty, results=results, scaling_lower_bounds=scaling)
    path=ROOT/'data/yang_mills_gaussian_rectangle_diagnostic.json'
    path.write_text(json.dumps(report,indent=2)+'\n')
    print(json.dumps(report,indent=2))


if __name__ == '__main__':
    main()
