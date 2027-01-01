#!/usr/bin/env python3
"""Assemble the actual first-frame contribution's bilinear curvature kernel.

The kernel retains all original route and roll averages. This file checks
its algebra against direct sample contractions; it does not estimate a
uniform spectral integral or identify a Gaussian law with the YM law.
"""
from __future__ import annotations

import hashlib
import itertools
import json
from pathlib import Path

import numpy as np

from probe_yang_mills_predictor_branch import roll_marginal
from probe_yang_mills_quadratic_symbol import phi_symbol, signed_segment, terms
from probe_yang_mills_quadratic_resonance import parameters, curl

ROOT = Path(__file__).resolve().parents[1]
PIN = ROOT/'tmp/ym-20261028-upstream/submissions/openai-20261028/submission'
FACES = list(itertools.combinations(range(4), 2))


class RollCovariance:
    def __init__(self, length, depth):
        self.locations, self.weights = roll_marginal(length, depth)
        self.cache = {}

    def moment(self, frequency, powers):
        value = 1.+0j
        for f, power in zip(frequency, powers):
            key = (float(f), int(power))
            if key not in self.cache:
                self.cache[key] = self.weights@(
                    self.locations.astype(float)**power*np.exp(1j*f*self.locations))
            value *= self.cache[key]
        return value

    def covariance(self, first, second):
        return sum(c*d*(self.moment(f+g, r+s)-self.moment(f, r)*self.moment(g, s))
                   for c, f, r in first for d, g, s in second)


def bilinear_kernel(p, q, length, depth):
    radius = (depth+3)*length
    law = RollCovariance(length, depth)
    pt, qt = [terms(p, i, radius) for i in range(4)], [terms(q, i, radius) for i in range(4)]
    ep, eq = [(1., p, np.zeros(4, dtype=int))], [(1., q, np.zeros(4, dtype=int))]
    covariance = np.array([[law.covariance(pt[m], qt[n]) for n in range(4)] for m in range(4)])
    p_plane = np.array([law.covariance(t, eq) for t in pt])
    q_plane = np.array([law.covariance(t, ep) for t in qt])
    phase_p, phase_q = np.exp(1j*length*p), np.exp(1j*length*q)
    bond = np.empty((4, 4, 4), dtype=complex)
    for axis in range(4):
        bond[axis] = (phase_p[axis]-phase_q[axis])*covariance
        bond[axis, :, axis] -= (1+phase_p[axis])*signed_segment(q[axis], length)*p_plane
        bond[axis, axis, :] += (1+phase_q[axis])*signed_segment(p[axis], length)*q_plane
    derivative = np.exp(1j*length*(p+q))-1
    curvature = np.array([derivative[i]*bond[j]-derivative[j]*bond[i] for i, j in FACES])
    return bond, curvature, len(law.cache)


def direct_bond(p, q, m, n, axis, origin, length, points, mass, eta_p, eta_q):
    p_origin, q_origin = np.exp(1j*origin@p), np.exp(1j*origin@q)
    eta_source = np.zeros((len(points), 3), dtype=complex)
    eta_source[:, 0] = p_origin*eta_p[:, m]
    eta_source[:, 1] = q_origin*eta_q[:, n]
    eta_target = eta_source*np.array([np.exp(1j*length*p[axis]),
                                    np.exp(1j*length*q[axis]), 1])
    segment = np.zeros_like(eta_source)
    if m == axis:
        segment[:, 0] = p_origin*np.exp(1j*(points@p))*signed_segment(p[axis], length)
    if n == axis:
        segment[:, 1] = q_origin*np.exp(1j*(points@q))*signed_segment(q[axis], length)
    b = mass@(np.cross(eta_source+eta_target, segment)-np.cross(eta_source, eta_target))
    return b[2]


def main():
    length, depth = 3, 4
    radius = (depth+3)*length
    locations, weights = roll_marginal(length, depth)
    indexes = np.array(list(itertools.product(range(len(locations)), repeat=4)))
    points, mass = locations[indexes], np.prod(weights[indexes], axis=1)
    modes = [(np.array([.31, -.47, .22, .63]), np.array([0., .43, 0., -.57])),
             (np.zeros(4), np.array([.27, -.51, .19, 0.]))]
    records = []
    for p, q in modes:
        bond, curvature, calls = bilinear_kernel(p, q, length, depth)
        reverse_bond, reverse_curvature, _ = bilinear_kernel(q, p, length, depth)
        conjugate_bond, conjugate_curvature, _ = bilinear_kernel(-p, -q, length, depth)
        antisymmetry = float(max(np.max(np.abs(bond+reverse_bond.transpose(0, 2, 1))),
                                np.max(np.abs(curvature+reverse_curvature.transpose(0, 2, 1)))))
        reality = float(max(np.max(np.abs(conjugate_bond-bond.conj())),
                           np.max(np.abs(conjugate_curvature-curvature.conj()))))
        assert antisymmetry < 3e-12 and reality < 3e-12
        fp, fq = phi_symbol(p, points, radius), phi_symbol(q, points, radius)
        eta_p, eta_q = mass@fp-fp, mass@fq-fq
        bond_error, curl_error = 0., 0.
        for m, n in itertools.product(range(4), repeat=2):
            direct = np.array([direct_bond(p, q, m, n, axis, np.zeros(4), length,
                                          points, mass, eta_p, eta_q) for axis in range(4)])
            bond_error = max(bond_error, float(np.max(np.abs(direct-bond[:, m, n]))))
            for face, (i, j) in enumerate(FACES):
                shifted_j = direct_bond(p, q, m, n, j, length*np.eye(4)[i], length,
                                        points, mass, eta_p, eta_q)
                shifted_i = direct_bond(p, q, m, n, i, length*np.eye(4)[j], length,
                                        points, mass, eta_p, eta_q)
                direct_curl = direct[i]+shifted_j-shifted_i-direct[j]
                curl_error = max(curl_error, float(abs(direct_curl-curvature[face, m, n])))
        assert bond_error < 3e-12 and curl_error < 3e-12
        zero_bond, zero_curvature, _ = bilinear_kernel(p, -p, length, depth)
        assert np.max(np.abs(zero_curvature)) == 0
        records.append(dict(first_mode=p.tolist(), second_mode=q.tolist(),
                            input_direction_pairs=16, output_faces=6,
                            original_roll_samples=len(points),
                            distinct_one_dimensional_moments=calls,
                            bond_kernel_error=bond_error, curl_kernel_error=curl_error,
                            antisymmetry_error=antisymmetry, reality_error=reality,
                            opposite_mode_bond_kernel_norm=float(np.linalg.norm(zero_bond)),
                            opposite_mode_curvature_kernel_norm=float(np.linalg.norm(zero_curvature))))
    # Recover the independently derived real resonant family's coefficient
    # by adding the four complex mode pairs of its two cosine colors.
    resonance = []
    for n in [2, 4]:
        g = parameters(n)
        p, q = np.array([0., *g['p'], 0.]), np.array([0., *g['q'], 0.])
        observed = 0j
        for sp, sq in itertools.product([-1, 1], repeat=2):
            _, coefficient, _ = bilinear_kernel(sp*p, sq*q, g['length'], g['depth'])
            observed += coefficient[FACES.index((1, 2)), 0, 0]/4
        target = curl(np.zeros(2), g)
        error = float(abs(observed-target))
        assert error < 3e-12
        resonance.append(dict(rolls=g['depth'], kernel_root_second_real=float(observed.real),
                              closed_form_root_second=target, error=error))
    paths = ['scripts/probe_yang_mills_quadratic_kernel.py',
             'scripts/probe_yang_mills_quadratic_symbol.py',
             'scripts/probe_yang_mills_quadratic_resonance.py',
             'scripts/probe_yang_mills_predictor_branch.py']
    sha = lambda p:hashlib.sha256(p.read_bytes()).hexdigest()
    report = dict(status='passed', kernel_checks=records, resonance_checks=resonance,
                  source_sha256={p:sha(ROOT/p) for p in paths},
                  upstream_source_sha256={p:sha(PIN/p) for p in ['YM/RG/Patch.lean','YM/Lattice/Path.lean']},
                  uniform_squared_kernel_integral_proved=False,
                  gaussian_law_identified_with_evolved_law=False,
                  mass_gap_proved=False,
                  limitations=[
                      'Only the frame contribution is assembled here; a moment closure must also include the raw predictor correction, their joint correlations, higher orders, and branches.',
                      'Squared-kernel sums with actual covariance weights have not been uniformly bounded.',
                      'A Gaussian fourth-moment identity supplies only a comparison-law criterion, not a bound for the actual evolved Yang-Mills law.',
                      'The expanded monomials require extra numerical care near small nonzero frequencies; sampled checks do not certify the infrared regime.'])
    (ROOT/'data/yang_mills_quadratic_kernel_diagnostic.json').write_text(json.dumps(report, indent=2)+'\n')
    print(json.dumps(dict(status='passed', kernel_cases=len(records),
                          resonance_cases=len(resonance), mass_gap_proved=False)))


if __name__ == '__main__':
    main()
