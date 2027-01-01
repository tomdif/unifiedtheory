#!/usr/bin/env python3
"""Finite checks of the actual roll weight's proposed Poincare/Sobolev route.

The patch weight is a product of four identical one-dimensional J-fold
convolutions of the uniform odd L-block. Spectral calculations here concern
that sampling distribution, not the Wilson measure or the selected frames.
The all-scale sampling arguments are described explicitly in the report;
the numerical checks do not themselves prove them, and neither argument
is Lean verified here.
"""
from __future__ import annotations

import hashlib
import json
from pathlib import Path

import numpy as np

ROOT = Path(__file__).resolve().parents[1]


def sampling_case(length: int, depth: int):
    assert length >= 3 and length % 2 == 1 and depth >= 4
    base = np.ones(length)/length
    probability = np.array([1.])
    for _ in range(depth):
        probability = np.convolve(probability, base)
    position = np.arange(probability.size)-(probability.size-1)/2
    np.testing.assert_allclose(probability.sum(), 1, atol=1e-13)
    np.testing.assert_allclose(probability, probability[::-1], atol=1e-15)
    np.testing.assert_allclose(np.dot(probability, position), 0, atol=1e-12)
    variance = float(np.dot(probability, position**2))
    np.testing.assert_allclose(variance, depth*(length**2-1)/12, rtol=1e-13)
    assert probability.min() > 0
    # Dirichlet form sum_{k<max} p_k (f_{k+1}-f_k)^2, normalized in L2(p).
    # An extra endpoint gradient into the zero-mass region only increases it.
    edge = probability[:-1]
    diagonal = np.zeros(probability.size)
    diagonal[:-1] += edge
    diagonal[1:] += edge
    diagonal /= probability
    off = -edge/np.sqrt(probability[:-1]*probability[1:])
    laplacian = np.diag(diagonal)+np.diag(off, 1)+np.diag(off, -1)
    np.testing.assert_allclose(laplacian@np.sqrt(probability), 0, atol=1e-12)
    eigenvalues = np.linalg.eigvalsh(laplacian)
    assert abs(eigenvalues[0]) <= 1e-9 and eigenvalues[1] > 0
    poincare = float(1/eigenvalues[1])
    tensorization_bound = depth*length**2/8
    assert poincare <= tensorization_bound*(1+1e-9)
    peak4 = float(probability.max()**4)
    scaled_peak = depth**2*length**4*peak4
    fourier_upper = np.sqrt(6*np.pi)/(2*np.sqrt(depth*(length**2-1))) + 1/(length*(depth-1))
    assert probability.max() <= fourier_upper
    assert length*np.sqrt(depth)*fourier_upper < 3
    assert scaled_peak <= 81
    return dict(block_length=length, averaging_depth=depth,
                one_dimensional_support_size=probability.size,
                one_dimensional_variance=variance,
                sampling_poincare_constant=poincare,
                proposed_poincare_upper=tensorization_bound,
                poincare_ratio=poincare/(depth*length**2),
                four_dimensional_peak_weight=peak4,
                analytic_one_dimensional_fourier_upper=float(fourier_upper),
                analytic_scaled_one_dimensional_upper=float(length*np.sqrt(depth)*fourier_upper),
                proposed_peak_scaling_ratio=scaled_peak)


def main():
    cases = [sampling_case(length, depth)
             for length in [3, 5, 9, 17] for depth in [4, 8, 16]]
    report = dict(
        schema_version=1,
        status="finite_sampling_checks_passed",
        script_sha256=hashlib.sha256(Path(__file__).read_bytes()).hexdigest(),
        numpy_version=np.__version__,
        sampling_definition="Four-dimensional product of the J-fold convolution of uniform {-(L-1)/2,...,(L-1)/2}; the actual nonperiodic Patch.weight definition",
        mass_gap_proved=False, wilson_or_evolved_law_estimate=False,
        actual_frame_fourth_power_bound_proved=False,
        uniform_peak_bound_lean_verified=False, poincare_lean_verified=False,
        peak_analytic_bound="For all odd L>=3 and J>=4, max_y weight(y)<=81/(J^2 L^4). This is an analytic Fourier argument, not a Lean theorem or an inference from the finite checks.",
        peak_analytic_derivation="For the centered uniform L-block, phi(t)=sin(L*t/2)/(L*sin(t/2)). On |t|<=pi/L, 1-|phi(t)|^2=E(1-cos(t*(X-X'))) >= (L^2-1)*t^2/(3*pi^2), so |phi(t)|^J<=exp(-J*(L^2-1)*t^2/(6*pi^2)). On pi/L<=|t|<=pi, |phi(t)|<=pi/(L*|t|). Fourier inversion, the full Gaussian integral, and integrating the power tail to infinity give p_J(k)<=sqrt(6*pi)/(2*sqrt(J*(L^2-1)))+1/(L*(J-1)). Multiplying by L*sqrt(J), L>=3 and J>=4 bound this by sqrt(27*pi/16)+2/3<3. The actual four-coordinate product weight therefore has maximum <=81/(J^2 L^4).",
        poincare_argument="For the uniform one-dimensional L-block, pairwise variance plus path Cauchy-Schwarz gives Var(f)<=L^2/8 times mean squared forward difference. Tensorize over 4J independent roll coordinates, then push forward their sums. The truncated edge weights are bounded by the full sampling weight, giving Var_weight(F)<=J L^2/8 * sum_i E_weight ||Delta_i F||^2. This analytic argument is not Lean formalized here.",
        conditional_dispersion_route="Let E be total fine Wilson action and Q the sum of unweighted fourth powers of framed fine-link chords at both endpoints of one coarse edge, over all four directions. Combining the analytic Poincare argument, max weight<=C/(J^2 L^4), and the local connector-gradient bounds gives D(connector)^2 <= (9*C/4)*Q + (18*C^2/J^2)*E^2, with C=81 available from the analytic Fourier argument. This combined inference has not been Lean verified. Total action still needs localization for a volume-uniform law estimate. The separate axis-frame diagnostic gives an eligible fallback example with Q growing while E tends to zero; a uniform pointwise Q<=constant*E^2 completion fails. Its actual weighted connector dispersions instead vanish, motivating estimates that retain spatial weights.",
        maximum_checked_peak_scaling_ratio=max(c['proposed_peak_scaling_ratio'] for c in cases),
        maximum_checked_poincare_ratio=max(c['poincare_ratio'] for c in cases),
        cases=cases)
    path = ROOT/'data/yang_mills_sampling_poincare_diagnostic.json'
    path.write_text(json.dumps(report, indent=2)+'\n')
    print(json.dumps(report, indent=2))


if __name__ == '__main__':
    main()
