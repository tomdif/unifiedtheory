#!/usr/bin/env python3
"""Audit exact Wilson residual Hessians at the two central backgrounds.

Pointwise second variations are not Gibbs-state or physical spectral
estimates. All continuum and low-eigenstate conclusions remain open.
"""
import json
import math
from pathlib import Path

import mpmath as mp
import numpy as np
import sympy as sp

from probe_yang_mills_covariant_noise import geometry
from probe_yang_mills_linearized_blocking import qmul
from probe_yang_mills_nonflat_hessian import jet, mul, inv


def symbolic_checks():
    r = sp.symbols('r', positive=True)
    k = (1+2*r)/(1-r*r)
    difference = (1-r)/k-(1-r*r)/(2*(k*r+1))
    expected = (1-r)/(2*k*(k*r+1)*(1+r))
    assert sp.factor(difference-expected) == 0
    z = sp.symbols('z')
    def bessel_series(order):
        return sum((-1)**j*sp.prod(4*order*order-(2*i-1)**2 for i in range(1, j+1))
                   *z**j/(sp.factorial(j)*8**j) for j in range(5))
    mean = sp.series(bessel_series(2)/bessel_series(1), z, 0, 5).removeO()
    assert sp.expand(mean-(1-sp.Rational(3, 2)*z+sp.Rational(3, 8)*z**2
                             +sp.Rational(3, 8)*z**3+sp.Rational(63, 128)*z**4)) == 0
    factor = sp.series((1-mean*mean)/z-2*mean, z, 0, 3).removeO()
    assert sp.expand(factor-(1-sp.Rational(3, 8)*z*z)) == 0
    assert sp.Rational(3, 8)/36 == sp.Rational(1, 96)
    assert sp.Rational(16, 12)*2 == sp.Rational(8, 3)
    return dict(Riccati_contact_difference='(1-r)/(2k(kr+1)(1+r))>0',
                mean_coefficients=['1', '-3/2', '3/8', '3/8', '63/128'],
                beta_squared_margin_limit='1/96',
                necessary_uniform_pointwise_strain_constant='at least 8/3')


def mean_and_factor(k):
    if not k:
        return mp.mpf(0), mp.mpf(0)
    mean = mp.besseli(2, k)/mp.besseli(1, k)
    factor = k*(1-mean*mean)-2*mean
    return mean, factor


def response_checks():
    mp.mp.dps = 60
    samples = []
    for text_k in ['0.01', '0.1', '1', '2', '6', '10', '60', '600', '6000']:
        k = mp.mpf(text_k)
        mean, factor = mean_and_factor(k)
        assert 0 < factor < 1
        if k >= 1:
            barrier = (mp.sqrt(k*k-k+1)-1)/k
            assert mean > barrier
        samples.append(dict(kappa=text_k, factor=mp.nstr(factor, 30),
                            scaled_margin=mp.nstr(k*k*(1-factor), 30)))
    sequence = []
    for n in [2, 4, 8, 16, 64, 256, 1024, 1048576]:
        beta, side = mp.mpf(n), 2*n*n
        _, factor = mean_and_factor(6*beta)
        eta = 4*mp.sin(mp.pi/side)**2
        q = factor*(1-eta/24)
        decomposition = 1-factor+factor*mp.sin(mp.pi/side)**2/6
        assert mp.almosteq(1-q, decomposition)
        assert 0 < q < 1
        sequence.append(dict(beta=n, side=side,
                             residual_ratio=mp.nstr(q, 40),
                             one_minus_ratio=mp.nstr(1-q, 30),
                             beta_squared_margin=mp.nstr(beta*beta*(1-q), 30)))
    assert abs(mp.mpf(sequence[-1]['beta_squared_margin'])-mp.mpf(1)/96) < mp.mpf('1e-8')
    return dict(single_link=samples, explicit_near_unit_sequence=sequence,
                precision_decimal_digits=60)


def curl_matrix_apply(tangent, faces):
    curl = tangent[faces[:, 0]]+tangent[faces[:, 1]]-tangent[faces[:, 2]]-tangent[faces[:, 3]]
    output = np.zeros_like(tangent)
    for slot, sign in enumerate([1, 1, -1, -1]):
        np.add.at(output, faces[:, slot], sign*curl)
    return output, curl


def full_staple_jets(field, tangent, faces):
    # Compute each exterior staple's ambient quaternion coefficients directly.
    # Replacing the selected link by each of the four basis quaternions
    # extracts W_e, while its tangent is held at zero in that evaluation.
    outputs = [np.zeros_like(field) for _ in range(3)]
    for selected in range(4):
        for coordinate in range(4):
            local = field[faces].copy()
            directions = tangent[faces].copy()
            local[:, selected] = np.eye(4)[coordinate]
            directions[:, selected] = 0
            pieces = [jet(local[:, slot], directions[:, slot]) for slot in range(4)]
            product = mul(mul(mul(pieces[0], pieces[1]), inv(pieces[2])), inv(pieces[3]))
            for order in range(3):
                np.add.at(outputs[order][:, coordinate], faces[:, selected], product[order][:, 0])
    return outputs


def tangent_cases(sites, edges, side, rng):
    cases = []
    long_wave = np.zeros((len(edges), 3))
    high_wave = np.zeros_like(long_wave)
    for x in sites:
        long_wave[edges[x, 1], 0] = math.cos(2*math.pi*x[0]/side)
        sign = (-1)**sum(x)
        high_wave[edges[x, 0], 0] = sign/math.sqrt(2)
        high_wave[edges[x, 1], 0] = -sign/math.sqrt(2)
    cases += [('long_transverse', long_wave, 4*math.sin(math.pi/side)**2),
              ('highest_transverse', high_wave, 16.)]
    random = rng.normal(size=long_wave.shape)
    cases.append(('random_three_color', random, None))
    gauge_parameter = {x: rng.normal(size=3) for x in sites}
    gauge = np.zeros_like(long_wave)
    for x in sites:
        for mu in range(4):
            next_site = list(x)
            next_site[mu] = (next_site[mu]+1) % side
            gauge[edges[x, mu]] = gauge_parameter[x]-gauge_parameter[tuple(next_site)]
    cases.append(('pure_gauge_tangent', gauge, 0.))
    return [(name, tangent/np.linalg.norm(tangent), energy) for name, tangent, energy in cases]


def full_Wilson_checks():
    rng = np.random.default_rng(20261115148)
    rows = []
    for side in [4, 6]:
        sites, edges, faces, _ = geometry(side)
        center_sign = np.ones(len(edges))
        for x in sites:
            for mu in range(4):
                center_sign[edges[x, mu]] = (-1)**sum(x[:mu])
        assert np.all(np.prod(center_sign[faces], axis=1) == -1)
        for name, tangent, expected_energy in tangent_cases(sites, edges, side, rng):
            applied, curl = curl_matrix_apply(tangent, faces)
            energy = float(np.sum(tangent*applied))
            square = float(np.sum(applied*applied))
            assert abs(energy-float(np.sum(curl*curl))) < 3e-13
            if expected_energy is not None:
                assert np.linalg.norm(applied-expected_energy*tangent) < 3e-13
            assert energy <= 16+1e-12
            for background in ['positive', 'negative']:
                sign = 1 if background == 'positive' else -1
                field = np.zeros((len(edges), 4))
                field[:, 0] = 1 if sign == 1 else center_sign
                scalar_jets = [jet(field[faces[:, slot]], tangent[faces[:, slot]]) for slot in range(4)]
                potential_jet = mul(mul(mul(scalar_jets[0], scalar_jets[1]), inv(scalar_jets[2])), inv(scalar_jets[3]))
                second_V = float(np.sum(potential_jet[2][:, 0]))
                staples, first, second = full_staple_jets(field, tangent, faces)
                lengths = np.linalg.norm(staples, axis=1)
                length_prime = np.sum(staples*first, axis=1)/lengths
                length_second = (np.sum(first*first+staples*second, axis=1)-length_prime**2)/lengths
                errors = [abs(second_V+sign*energy),
                          float(np.max(abs(staples-6*sign*field))),
                          float(np.max(abs(length_prime))),
                          abs(float(np.sum(length_second))-(-4*energy+square/6))]
                pure_tangent = np.c_[np.zeros(len(edges)), tangent]
                q_prime = qmul(pure_tangent, field)
                score = np.sum(field*staples, axis=1)
                score_prime = np.sum(q_prime*staples+field*first, axis=1)
                force_prime = first-score_prime[:, None]*field-score[:, None]*q_prime
                for beta in [0., .1, 1., 10., 100.]:
                    m, c = map(float, mean_and_factor(mp.mpf(6)*beta))
                    second_R = c*float(np.sum(length_second))/4
                    target_R = c*(-energy+square/24)
                    y = (1-sign*m)/3
                    strain = float(np.sum(q_prime*(y*force_prime/4)))
                    target_strain = -sign*(1-sign*m)*energy/12
                    errors += [abs(second_R-target_R), abs(strain-target_strain)]
                    if sign == 1 and expected_energy and expected_energy > 0:
                        ratio = second_R/second_V
                        errors.append(abs(ratio-c*(1-expected_energy/24)))
                assert max(errors) < 2e-11
                rows.append(dict(side=side, background=background, tangent=name,
                                 curl_energy=energy, curl_square_norm=square,
                                 expected_eigenvalue=expected_energy,
                                 maximum_identity_error=max(errors)))
    return rows


def main():
    result = dict(status='PASS', physical_mass_gap_proved=False,
                  signed_low_eigenstate_residual_bound_proved=False,
                  calculation='exact pointwise second variation, not a Gibbs or spectral approximation',
                  symbolic=symbolic_checks(), response=response_checks(), Wilson=full_Wilson_checks())
    destination = Path(__file__).resolve().parents[1]/'tmp/ym-flat-residual-diagnostic.json'
    destination.write_text(json.dumps(result, indent=2)+'\n')
    print(json.dumps(dict(status=result['status'], diagnostic=str(destination),
                          full_Wilson_jet_cases=len(result['Wilson']),
                          maximum_identity_error=max(r['maximum_identity_error'] for r in result['Wilson']),
                          near_unit_sequence_cases=len(result['response']['explicit_near_unit_sequence']),
                          physical_mass_gap_proved=False), indent=2))


if __name__ == '__main__':
    main()
