#!/usr/bin/env python3
"""Check a full-4D Fourier formula for the actual flat-frame response.

The 24 original route orders and the original product roll law are kept.
Finite separable sums compute roll covariances without a four-dimensional
patch array. This is a coefficient diagnostic, not an evolving-law bound.
"""
from __future__ import annotations

import hashlib
import itertools
import json
import math
from pathlib import Path

import numpy as np

from probe_yang_mills_predictor_branch import roll_marginal
from probe_yang_mills_prediction_quadratic import frame_linear

ROOT = Path(__file__).resolve().parents[1]
PIN = ROOT/'tmp/ym-20261028-upstream/submissions/openai-20261028/submission'
ORDERS = list(itertools.permutations(range(4)))


def signed_segment(theta, displacement):
    displacement = np.asarray(displacement)
    denominator = np.expm1(1j*theta)
    if abs(denominator) < 1e-14:
        return displacement.astype(complex)
    return np.expm1(1j*theta*displacement)/denominator


def phi_symbol(q, points, radius):
    """Output[k,i] is the coefficient of input link color a_i at y_k."""
    coords = np.arange(-radius, radius+1)
    box = np.mean(np.exp(1j*coords[:, None]*q), axis=0)
    result = np.zeros((len(points), 4), dtype=complex)
    for axis in range(4):
        others = [i for i in range(4) if i != axis]
        denominator = np.expm1(1j*q[axis])
        if abs(denominator) < 1e-14:
            ratio = -points[:, axis].astype(complex)
        else:
            ratio = (np.mean(np.expm1(1j*q[axis]*coords))
                     -np.expm1(1j*q[axis]*points[:, axis]))/denominator
        for count in range(4):
            weight = 1/(4*math.comb(3, count))
            for before in itertools.combinations(others, count):
                after = [i for i in others if i not in before]
                result[:, axis] += weight*ratio*np.prod(box[list(before)])*np.exp(
                    1j*np.sum(points[:, after]*q[after], axis=1))
    return result


def direct_route_symbol(q, points, radius):
    endpoints = np.array(list(itertools.product(range(-radius, radius+1), repeat=4)))
    result = np.zeros((len(points), 4), dtype=complex)
    for p, start in enumerate(points):
        for order in ORDERS:
            current = np.tile(start, (len(endpoints), 1))
            for axis in order:
                phase = np.exp(1j*(current@q))
                displacement = endpoints[:, axis]-current[:, axis]
                result[p, axis] += np.mean(phase*signed_segment(q[axis], displacement))/24
                current[:, axis] = endpoints[:, axis]
    return result


def terms(q, axis, radius):
    """Separable monomials (coefficient, frequency, coordinate powers)."""
    box = np.mean(np.exp(1j*np.arange(-radius, radius+1)[:, None]*q), axis=0)
    others = [i for i in range(4) if i != axis]
    result = []
    denominator = np.expm1(1j*q[axis])
    for count in range(4):
        weight = 1/(4*math.comb(3, count))
        for before in itertools.combinations(others, count):
            after = [i for i in others if i not in before]
            frequency = np.zeros(4); frequency[after] = q[after]
            coefficient = weight*np.prod(box[list(before)])
            powers = np.zeros(4, dtype=int)
            if abs(denominator) < 1e-14:
                powers[axis] = 1
                result.append((-coefficient, frequency, powers))
            else:
                result.append((coefficient*box[axis]/denominator, frequency.copy(), powers.copy()))
                frequency[axis] = q[axis]
                result.append((-coefficient/denominator, frequency, powers))
    return result


def separable_covariance(p, q, radius, locations, weights):
    cache = {}

    def one_moment(frequency, power):
        key = (float(frequency), int(power))
        if key not in cache:
            cache[key] = weights@(locations.astype(float)**power*np.exp(1j*frequency*locations))
        return cache[key]

    def moment(frequencies, powers):
        return np.prod([one_moment(f, r) for f, r in zip(frequencies, powers)])

    pt, qt = [terms(p, i, radius) for i in range(4)], [terms(q, i, radius) for i in range(4)]
    pm = np.array([sum(c*moment(f, r) for c, f, r in ti) for ti in pt])
    qm = np.array([sum(c*moment(f, r) for c, f, r in ti) for ti in qt])
    covariance = np.zeros((4, 4), dtype=complex)
    for i in range(4):
        for j in range(4):
            covariance[i, j] = sum(c*d*(moment(f+g, r+s)-moment(f, r)*moment(g, s))
                                    for c, f, r in pt[i] for d, g, s in qt[j])
    return pm, qm, covariance, len(cache)


def main():
    route_records = []
    modes = [np.array([.31, -.47, .22, .63]), np.array([0., .43, 0., -.57]),
             np.array([0., 0., 0., 0.]), np.array([1e-9, -.39, .28, 0.])]
    for radius in [1, 2]:
        points = np.array([[0, 0, 0, 0], [radius, -radius, radius, 0], [-radius]*4])
        for q in modes:
            predicted = phi_symbol(q, points, radius)
            direct = direct_route_symbol(q, points, radius)
            error = float(np.max(np.abs(predicted-direct)))
            assert error < 2e-13
            route_records.append(dict(radius=radius, mode=q.tolist(), points=len(points),
                                      original_orders=24, formula_error=error))
    # Recover the independent additive-prefix computation for actual L=3,J=4.
    radius = 21
    q = np.array([.27, -.51, 0., 0.])
    coords = np.arange(-radius, radius+1)
    xy = np.array(list(itertools.product(coords, repeat=2)))
    points = np.c_[xy, np.zeros((len(xy), 2), dtype=int)]
    symbol = phi_symbol(q, points, radius)
    center = phi_symbol(q, np.zeros((1, 4), dtype=int), radius)[0]
    potentials = np.zeros((len(coords), len(coords), 2, 3))
    cosine = np.cos(points@q).reshape(len(coords), len(coords))
    potentials[:, :, 0, 0] = cosine; potentials[:, :, 1, 1] = cosine
    actual = frame_linear(potentials)
    target = np.zeros_like(actual)
    target[..., 0] = (center[0]-symbol[:, 0]).real.reshape(cosine.shape)
    target[..., 1] = (center[1]-symbol[:, 1]).real.reshape(cosine.shape)
    prefix_error = float(np.max(np.abs(actual-target)))
    assert prefix_error < 3e-13
    roll_records = []
    for depth in [4, 8]:
        length, radius = 3, (depth+3)*3
        locations, weights = roll_marginal(length, depth)
        indexes = np.array(list(itertools.product(range(len(locations)), repeat=4)))
        points = locations[indexes]
        mass = np.prod(weights[indexes], axis=1)
        for p, q in [(modes[0], modes[1]), (modes[1], modes[2])]:
            fp, fq = phi_symbol(p, points, radius), phi_symbol(q, points, radius)
            pm, qm = mass@fp, mass@fq
            direct = np.einsum('s,si,sj->ij', mass, fp-pm, fq-qm)
            sp, sq, covariance, calls = separable_covariance(p, q, radius, locations, weights)
            error = float(np.max(np.abs(covariance-direct)))
            mean_error = float(max(np.max(np.abs(sp-pm)), np.max(np.abs(sq-qm))))
            assert error < 2e-11 and mean_error < 2e-12
            # Centered first frame is -centered phi; its covariance has
            # the same sign. Translating a patch multiplies each mode.
            for axis in range(4):
                source = pm-fp
                shifted = np.exp(1j*length*p[axis])*source
                difference = (1-np.exp(1j*length*p[axis]))*source
                assert np.max(np.abs(source-shifted-difference)) < 2e-14
            roll_records.append(dict(block_length=length, rolls=depth, radius=radius,
                                     first_mode=p.tolist(), second_mode=q.tolist(),
                                     original_roll_samples=len(points),
                                     distinct_one_dimensional_moment_sums=calls,
                                     covariance_error=error, mean_error=mean_error))
    paths = ['scripts/probe_yang_mills_quadratic_symbol.py',
             'scripts/probe_yang_mills_prediction_quadratic.py',
             'scripts/probe_yang_mills_predictor_branch.py']
    upstream = ['YM/RG/Patch.lean', 'YM/Lattice/Path.lean']
    sha = lambda p:hashlib.sha256(p.read_bytes()).hexdigest()
    report = dict(status='passed', route_checks=route_records,
                  two_coordinate_prefix_error=prefix_error, roll_covariance_checks=roll_records,
                  source_sha256={p:sha(ROOT/p) for p in paths},
                  upstream_source_sha256={p:sha(PIN/p) for p in upstream},
                  uniform_fourier_kernel_bound_proved=False,
                  evolving_law_moment_proved=False, mass_gap_proved=False,
                  limitations=[
                      'These are exact finite formula diagnostics for first coefficients and their roll covariances, not a spectral or mass-gap proof.',
                      'Zero frequency components use their continuous polynomial limits. The expanded monomial covariance can lose floating precision near, but not exactly at, zero frequency; no numerical uniform infrared bound is claimed.',
                      'No Gaussian approximation or coefficient calculation is identified with the actual evolved Yang-Mills law.'])
    (ROOT/'data/yang_mills_quadratic_symbol_diagnostic.json').write_text(json.dumps(report, indent=2)+'\n')
    print(json.dumps(dict(status='passed', route_cases=len(route_records),
                          roll_covariance_cases=len(roll_records), mass_gap_proved=False)))


if __name__ == '__main__':
    main()
