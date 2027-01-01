#!/usr/bin/env python3
"""Test growth of the actual predictor's quadratic curvature coefficient.

A two-mode field has only direction-zero links. Its original selected
frame has an explicit first coefficient. Original weights produce a
low-frequency quadratic curl growing as sqrt(J). The analytic family
refutes a uniform deterministic critical-norm estimate, not a law-bound
or mass gap. Numerical stationary frames are not certified selections.
"""
from __future__ import annotations

import hashlib
import itertools
import json
import math
from pathlib import Path

import numpy as np

from probe_yang_mills_linearized_blocking import qexp, qinv, qmul
from probe_yang_mills_covariant_noise import face_value
from probe_yang_mills_predictor_branch import roll_marginal
from probe_yang_mills_quadratic_symbol import phi_symbol

ROOT = Path(__file__).resolve().parents[1]
PIN = ROOT/'tmp/ym-20261028-upstream/submissions/openai-20261028/submission'
ONE = np.array([1., 0., 0., 0.])


def parameters(n, length=3):
    depth = n*n
    radius = (depth+3)*length
    period = 2*radius+1
    mode, beat = (depth+4)//2, n
    p = 2*np.pi*np.array([mode, mode])/period
    q = 2*np.pi*np.array([-mode+beat, -mode])/period
    variance = depth*(length*length-1)/12
    return dict(n=n, length=length, depth=depth, radius=radius,
                period=period, mode=mode, beat=beat, p=p, q=q,
                roll_variance=variance)


def characteristic(q, g):
    one_step = np.mean(np.cos(np.arange(-(g['length']//2), g['length']//2+1)[:, None]*q), axis=0)
    return float(np.prod(one_step**g['depth']))


def field(points, g):
    return np.stack([np.cos(points@g['p']), np.cos(points@g['q']),
                     np.zeros(points.shape[:-1])], axis=-1)


def bond_covariance(origin, axis, g, low_only=False):
    p, q, length = g['p'], g['q'], g['length']
    low = characteristic(p+q, g)*(np.cos(origin@(p+q)+length*q[axis])
                                  -np.cos(origin@(p+q)+length*p[axis]))
    high = 0. if low_only else characteristic(p-q, g)*(
        np.cos(origin@(p-q)-length*q[axis])-np.cos(origin@(p-q)+length*p[axis]))
    return -g['roll_variance']*(low+high)/18


def curl(origin, g, low_only=False):
    return (bond_covariance(origin, 0, g, low_only)
            +bond_covariance(origin+np.array([g['length'], 0]), 1, g, low_only)
            -bond_covariance(origin+np.array([0, g['length']]), 0, g, low_only)
            -bond_covariance(origin, 1, g, low_only))


def coefficient_checks():
    records = []
    for n in [2, 4, 8, 16, 32, 64, 128, 256]:
        g = parameters(n)
        length, depth, period = g['length'], g['depth'], g['period']
        # Fine period L*M and coarse period M are actual StepData sizes.
        assert math.gcd(length, period) == 1 and depth >= 4
        assert 0 < g['beat'] < period and 0 < 2*g['mode'] < period
        delta = 2*np.pi*g['beat']/period
        amplitude = (2*g['roll_variance']/9*np.sin(length*g['p'][1])
                     *characteristic(g['p']+g['q'], g)*np.sin(length*delta/2))
        assert amplitude > 0
        # Elementary analytic bounds in README: sin(theta)>=1/2,
        # W(delta)>=1/2, sin(L delta/2)>=1/(2n), variance>=2 J L^2/27.
        assert np.sin(length*g['p'][1]) >= .5
        assert characteristic(g['p']+g['q'], g) >= .5
        assert np.sin(length*delta/2) >= 1/(2*n)
        assert g['roll_variance'] >= 2*depth*length*length/27-1e-12
        assert amplitude >= length*length*n/486-1e-12
        ratio_lower = amplitude/(2*np.sqrt(2)*length*length)
        assert ratio_lower >= n/(972*np.sqrt(2))-1e-12
        row = dict(block_length=length, rolls=depth, patch_radius=g['radius'],
                   coarse_period=period, fine_period=length*period,
                   integer_mode=g['mode'], integer_beat=g['beat'],
                   low_frequency_curl_amplitude=amplitude,
                   amplitude_over_L_squared_sqrt_J=amplitude/(length*length*n),
                   l2_to_fine_l4_squared_ratio_lower=ratio_lower,
                   rigorous_elementary_ratio_lower=n/(972*np.sqrt(2)))
        if n in [2, 4]:
            locations, weights = roll_marginal(length, depth)
            indexes = np.array(list(itertools.product(range(len(locations)), repeat=2)))
            points, mass = locations[indexes], np.prod(weights[indexes], axis=1)
            direct_error = 0.
            for origin in [np.array([0, 0]), np.array([length, 0]), np.array([0, length])]:
                for axis in range(2):
                    a = field(points+origin, g)
                    b = field(points+origin+length*np.eye(2, dtype=int)[axis], g)
                    direct = -g['roll_variance']/9*(mass@np.cross(a, b))[2]
                    direct_error = max(direct_error, abs(direct-bond_covariance(origin, axis, g)))
            assert direct_error < 2e-13
            # Check the 1/3 coefficient against the full 24-order symbol,
            # including the two inactive phase components.
            y = np.array([[1, 2, -1, 0], [-2, 1, 3, 1], [0, 0, 0, 0]])
            symbol_error = 0.
            for v in [g['p'], g['q']]:
                wave = np.array([0., *v, 0.])
                actual = phi_symbol(wave, y, g['radius'])[:, 0]
                expected = -y[:, 0]*np.exp(1j*(y[:, 1:3]@v))/3
                symbol_error = max(symbol_error, float(np.max(np.abs(actual-expected))))
            assert symbol_error < 3e-13
            # Exact finite periodic projection isolates the beat from the
            # other output frequency; no cancellation with it is possible.
            sites = np.array(list(itertools.product(range(period), repeat=2)))
            values = np.array([curl(length*x, g) for x in sites])
            basis = np.exp(-1j*length*delta*sites[:, 0])
            low_coefficient = np.mean(values*basis)
            assert abs(2*abs(low_coefficient)-amplitude) < 3e-13
            rms = float(np.sqrt(np.mean(values**2)))
            assert rms >= amplitude/np.sqrt(2)-2e-13
            row.update(direct_roll_covariance_error=direct_error,
                       original_frame_symbol_error=symbol_error,
                       projected_beat_amplitude=float(2*abs(low_coefficient)),
                       coarse_face_rms=rms,
                       predicted_root_quadratic_curl=float(curl(np.zeros(2), g)))
        records.append(row)
    return records


def row_mean(frame, prefix):
    """Exact original score row for only direction zero nontrivial.

    Fields depend on coordinates 1,2; coordinate 3 is inactive. Among
    the 24 orders each of the six relative 0,1,2 orders occurs four times.
    """
    def t0(a):
        return qmul(np.mean(qmul(a, qinv(prefix)), axis=0, keepdims=True), prefix)

    first = 2*t0(np.mean(frame, axis=(1, 2), keepdims=True))
    second = np.mean(t0(np.mean(frame, axis=2, keepdims=True)), axis=1, keepdims=True)
    third = np.mean(t0(np.mean(frame, axis=1, keepdims=True)), axis=2, keepdims=True)
    fourth = 2*np.mean(t0(frame), axis=(1, 2), keepdims=True)
    return (first+second+third+fourth)/6


def row_checks():
    rng = np.random.default_rng(2026111325)
    n = 3
    a = .1*rng.normal(size=(n, n, 3))
    prefix = qexp(np.arange(n)[:, None, None, None]*a[None])
    frames = qexp(.1*rng.normal(size=(n, n, n, 3)))
    direct = np.zeros_like(frames)
    points = list(itertools.product(range(n), repeat=3))
    for x in points:
        for y in points:
            for order in itertools.permutations(range(3)):
                at = list(x)
                for axis in order:
                    if axis == 0:
                        transport = qexp((y[0]-x[0])*a[at[1], at[2]])
                        break
                    at[axis] = y[axis]
                direct[x] += qmul(frames[y], qinv(transport))/(6*n**3)
    error = float(np.max(np.abs(direct-row_mean(frames, prefix))))
    assert error < 2e-14
    return dict(original_orders=24, reduced_orders=6, inactive_order_multiplicity=4,
                reduced_points=n**3, direct_row_error=error)


def stationary_frame(prefix):
    n = len(prefix)
    frame = np.tile(ONE, (n, n, n, 1))
    center = (n//2,)*3
    for iteration in range(40):
        means = row_mean(frame, prefix)
        updated = means/np.linalg.norm(means, axis=-1, keepdims=True)
        updated = qmul(qinv(updated[center]), updated)
        error = float(np.max(np.linalg.norm(updated-frame, axis=-1)))
        frame = updated
        if error < 3e-15:
            break
    means = row_mean(frame, prefix)
    residual = float(np.max(np.linalg.norm(qmul(frame, qinv(means))[..., 1:], axis=-1)))
    assert residual < 2e-13 and iteration < 39
    score = 1-float(np.mean(np.sum(frame*means, axis=-1)))
    identity = np.broadcast_to(ONE, frame.shape)
    identity_score = 1-float(np.mean(row_mean(identity, prefix)[..., 0]))
    assert score <= identity_score+2e-14
    return frame, dict(iterations=iteration+1, stationarity_residual=residual,
                       score=score, identity_score=identity_score,
                       selected_global_minimizer_certified=False)


def stationary_checks():
    g = parameters(2)
    radius, length = g['radius'], g['length']
    coords = np.arange(-radius, radius+1)
    points = np.array(list(itertools.product(coords, repeat=2)))
    locations, weights = roll_marginal(length, g['depth'])
    indexes = np.array(list(itertools.product(range(len(locations)), repeat=3)))
    samples, mass = locations[indexes], np.prod(weights[indexes], axis=1)
    at = samples+radius
    centers = [np.array(c) for c in [(0, 0), (length, 0), (0, length), (length, length)]]
    bonds = [(0, 1), (1, 3), (2, 3), (0, 2)]
    expected_second = np.array([0., 0., 0., curl(np.zeros(2), g)])
    reports = []
    for t in [2e-5, 1e-5]:
        assert 8*radius*np.sqrt(2)*t < .005
        holonomies, first_errors, frame_reports, costs = [], [], [], []
        for sign in [1, -1]:
            sampled = []
            for center in centers:
                a = field(points+center, g).reshape(len(coords), len(coords), 3)
                prefix = qexp(sign*t*np.arange(len(coords))[:, None, None, None]*a[None])
                frame, report = stationary_frame(prefix)
                sampled.append(frame[at[:, 0], at[:, 1], at[:, 2]])
                # A one-sided first-coefficient check has O(t) error;
                # the prediction below uses symmetric second differences.
                first = coords[:, None, None, None]*a[None]/3
                first_errors.append(float(np.max(np.abs(frame[..., 1:]/(sign*t)-first))))
                frame_reports.append(report)
            predictions = []
            for s, u in bonds:
                mean = mass@qmul(sampled[s], qinv(sampled[u]))
                norm = np.linalg.norm(mean)
                costs.append(1-norm)
                predictions.append(mean/norm)
            holonomies.append(face_value(np.array(predictions)))
        observed = (holonomies[0]+holonomies[1]-2*ONE)/(2*t*t)
        error = float(np.max(np.abs(observed[1:]-expected_second[1:])))
        assert max(costs) < .125 and error < 2e-7
        assert max(first_errors) < 2e-3
        reports.append(dict(amplitude=t, original_patch_points=(2*radius+1)**4,
                            reduced_patch_points=(2*radius+1)**3,
                            original_roll_points=len(locations)**4,
                            reduced_roll_points=len(mass),
                            predicted_second=expected_second.tolist(),
                            observed_second=observed.tolist(),
                            imaginary_second_error=error,
                            maximum_one_sided_frame_first_error=max(first_errors),
                            maximum_bond_cost=max(costs), frames=frame_reports))
    return reports


def main():
    paths = ['scripts/probe_yang_mills_quadratic_resonance.py',
             'scripts/probe_yang_mills_quadratic_symbol.py',
             'scripts/probe_yang_mills_prediction_quadratic.py',
             'scripts/probe_yang_mills_linearized_blocking.py',
             'scripts/probe_yang_mills_covariant_noise.py',
             'scripts/probe_yang_mills_predictor_branch.py',
             'external/yang_mills/PredictionQuadraticJet.lean']
    upstream = ['YM/RG/Patch.lean', 'YM/RG/Block.lean', 'YM/Lattice/Path.lean']
    sha = lambda p:hashlib.sha256(p.read_bytes()).hexdigest()
    report = dict(status='passed', coefficient_growth=coefficient_checks(),
                  original_score_row=row_checks(), stationary_frames=stationary_checks(),
                  source_sha256={p:sha(ROOT/p) for p in paths},
                  upstream_source_sha256={p:sha(PIN/p) for p in upstream},
                  deterministic_uniform_quadratic_bound_refuted_analytically=True,
                  actual_family_taylor_application_lean_verified=False,
                  actual_selected_minimizer_numerically_certified=False,
                  evolving_law_moment_refuted=False, mass_gap_proved=False,
                  limitations=[
                      'The original selected-frame Taylor application and the all-J lower bound are analytic arguments, not Lean endpoints.',
                      'Numerical stationarity of the exact reduced score is not a certificate of the selected global minimizer.',
                      'The family varies J and the compatible torus size. It refutes a uniform deterministic quadratic bound, not a bound with fixed J or a probability-weighted estimate.',
                      'No obstruction to the mass gap itself, or impossibility of another proof route, is established.'])
    (ROOT/'data/yang_mills_quadratic_resonance_diagnostic.json').write_text(json.dumps(report, indent=2)+'\n')
    print(json.dumps(dict(status='passed', growth_cases=len(report['coefficient_growth']),
                          stationary_cases=len(report['stationary_frames']), mass_gap_proved=False)))


if __name__ == '__main__':
    main()
