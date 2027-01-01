#!/usr/bin/env python3
"""Check finite predictor remainders and a reduction of the original score.

For fields independent of coordinates 2,3, with links in those directions
equal to one, the original four-dimensional score on frames independent of
those coordinates reduces exactly to two equally weighted route orders.
The computed frames are stationary for that score. Numerical stationarity
does not certify equality to the original selected global minimizer.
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
from probe_yang_mills_predictor_branch import roll_marginal, tag_law
from probe_yang_mills_capped_moment import coherent_moment

ROOT = Path(__file__).resolve().parents[1]
PIN = ROOT/'tmp/ym-20261028-upstream/submissions/openai-20261028/submission'
ONE = np.array([1., 0., 0., 0.])


def product(values):
    out = ONE.copy()
    for value in values:
        out = qmul(out, value)
    return out


def product_checks():
    rng = np.random.default_rng(2026111320)
    worst = 0.
    for size in [1, 2, 4, 12, 20, 84]:
        for scale in [.0001, .03, 1., 5.]:
            for _ in range(30):
                values = qexp(scale*rng.normal(size=(size, 3)))
                target = product(values)-ONE-np.r_[0., values[:, 1:].sum(axis=0)]
                bound = size/2*np.sum((values-ONE)**2)
                assert np.linalg.norm(target) <= bound+3e-13
                worst = max(worst, float(np.linalg.norm(target)/(bound+1e-300)))
                frame, loop = qexp(scale*rng.normal(size=(2, 3)))
                changed = qmul(qmul(frame, loop), qinv(frame))
                budget = 2*np.linalg.norm(frame-ONE)*np.linalg.norm(loop-ONE)
                assert np.linalg.norm(changed-loop) <= budget+3e-14
    return dict(product_cases=720, conjugation_cases=720, maximum_product_ratio=worst)


def prefixes(links):
    n = links.shape[0]
    horizontal = np.tile(ONE, (n, n, 1))
    vertical = horizontal.copy()
    for x in range(1, n):
        horizontal[x] = qmul(horizontal[x-1], links[x-1, :, 0])
    for y in range(1, n):
        vertical[:, y] = qmul(vertical[:, y-1], links[:, y-1, 1])
    return horizontal, vertical


def row_mean(frame, horizontal, vertical):
    # Exact sums of h_y W_xy^{-1} for the two orders. Reverse orders
    # identify the incoming half of the original full row with this half.
    first = np.mean(qmul(frame, qinv(vertical)), axis=1)
    first = np.mean(qmul(qmul(first[:, None, :], vertical), qinv(horizontal)), axis=0)
    first = qmul(first[None, :, :], horizontal)
    second = np.mean(qmul(frame, qinv(horizontal)), axis=0)
    second = np.mean(qmul(qmul(second[None, :, :], horizontal), qinv(vertical)), axis=1)
    second = qmul(second[:, None, :], vertical)
    return (first+second)/2


def route(horizontal, vertical, start, end, order):
    x, y = start
    c, d = end
    if order == 0:
        return qmul(qmul(qinv(horizontal[x, y]), horizontal[c, y]),
                    qmul(qinv(vertical[c, y]), vertical[c, d]))
    return qmul(qmul(qinv(vertical[x, y]), vertical[x, d]),
                qmul(qinv(horizontal[x, d]), horizontal[c, d]))


def compressed_score_checks():
    rng = np.random.default_rng(2026111321)
    rows = []
    for n in [3, 5]:
        links = qexp(.2*rng.normal(size=(n, n, 2, 3)))
        frame = qexp(.1*rng.normal(size=(n, n, 3)))
        horizontal, vertical = prefixes(links)
        compressed = row_mean(frame, horizontal, vertical)
        direct = np.zeros_like(frame)
        points = list(itertools.product(range(n), repeat=2))
        for x in points:
            for y in points:
                for order in [0, 1]:
                    direct[x] += qmul(frame[y], qinv(route(horizontal, vertical, x, y, order)))/(2*n*n)
        error = float(np.max(np.abs(compressed-direct)))
        assert error < 2e-14
        # All 24 original coordinate orders reduce to these two routes,
        # exactly twelve times each when the other two links are identity.
        orders = list(itertools.permutations(range(4)))
        assert sum(order.index(0) < order.index(1) for order in orders) == 12
        rows.append(dict(points_per_active_axis=n, row_mean_error=error,
                         original_order_count=24, multiplicity_per_reduced_order=12))
    return rows


def stationary_frame(links):
    horizontal, vertical = prefixes(links)
    n = len(links)
    frame = np.tile(ONE, (n, n, 1))
    center = n//2
    for iteration in range(80):
        means = row_mean(frame, horizontal, vertical)
        updated = means/np.linalg.norm(means, axis=-1, keepdims=True)
        updated = qmul(qinv(updated[center, center]), updated)
        error = float(np.max(np.linalg.norm(updated-frame, axis=-1)))
        frame = updated
        if error < 3e-15:
            break
    means = row_mean(frame, horizontal, vertical)
    residual = float(np.max(np.linalg.norm(qmul(frame, qinv(means))[..., 1:], axis=-1)))
    assert residual < 2e-13 and iteration < 79
    assert np.max(np.abs(frame[center, center]-ONE)) < 2e-14
    # A global minimizer is no worse than the identity comparison frame.
    # This check is necessary, but is not a global-minimality certificate.
    score = 1-float(np.mean(np.sum(frame*means, axis=-1)))
    constant = np.tile(ONE, frame.shape[:2]+(1,))
    constant_score = 1-float(np.mean(row_mean(constant, horizontal, vertical)[..., 0]))
    assert score <= constant_score+2e-14
    return frame, dict(iterations=iteration+1, stationarity_residual=residual,
                       score=score, identity_score=constant_score,
                       selected_global_minimizer_certified=False)


def patch_checks():
    rng = np.random.default_rng(2026111322)
    length, depth = 3, 4
    radius = (depth+3)*length
    diameter = 2*radius+length
    n = diameter+1
    local_n = 2*radius+1
    potentials = rng.normal(size=(n, n, 2, 3))
    potentials /= np.maximum(1., np.linalg.norm(potentials, axis=-1, keepdims=True))
    locations, marginal = roll_marginal(length, depth)
    samples = np.array(list(itertools.product(locations, repeat=2)))
    weights = np.outer(marginal, marginal).ravel()
    centers = [(0, 0), (length, 0), (0, length), (length, length)]
    bonds = [(0, 1, 0), (1, 3, 1), (2, 3, 0), (0, 2, 1)]
    records = []
    remainders = []
    for amplitude in [2e-5, 1e-5, 5e-6]:
        frame_cutoff = .005
        # Only two coordinate directions are active. A center-axial via
        # loop has at most 8R active links, each with chord <= amplitude.
        assert 8*radius*amplitude < frame_cutoff
        links = qexp(amplitude*potentials)
        horizontal, vertical = prefixes(links)
        frames, frame_records = [], []
        for x, y in centers:
            frame, report = stationary_frame(links[x:x+local_n, y:y+local_n])
            frames.append(frame); frame_records.append(report)
        connectors = []
        for source, target, axis in bonds:
            origin = samples+np.array(centers[source])+radius
            end = origin+length*np.eye(2, dtype=int)[axis]
            prefix = horizontal if axis == 0 else vertical
            segments = qmul(qinv(prefix[origin[:, 0], origin[:, 1]]), prefix[end[:, 0], end[:, 1]])
            at = samples+radius
            connectors.append(qmul(qmul(frames[source][at[:, 0], at[:, 1]], segments),
                                   qinv(frames[target][at[:, 0], at[:, 1]])))
        connectors = np.array(connectors)
        shared_loop_mean = weights@face_value(np.moveaxis(connectors, 0, 1))
        fine_faces = face_value(np.stack([links[:-1, :-1, 0], links[1:, :-1, 1],
                                         links[:-1, 1:, 0], links[:-1, :-1, 1]], axis=-2))
        linear = np.zeros(3)
        raw_means = np.zeros(4)
        for sample, w in zip(samples, weights):
            x, y = sample+radius
            linear += w*np.sum(fine_faces[x:x+length, y:y+length, 1:], axis=(0, 1))
            boundary = [links[x+a, y, 0] for a in range(length)]
            boundary += [links[x+length, y+b, 1] for b in range(length)]
            boundary += [qinv(links[x+a, y+length, 0]) for a in reversed(range(length))]
            boundary += [qinv(links[x, y+b, 1]) for b in reversed(range(length))]
            rectangle = product(boundary)
            h = frames[0][x, y]
            raw_means += w*qmul(qmul(h, rectangle), qinv(h))
        assert np.linalg.norm(shared_loop_mean-raw_means) < 4e-14
        q_active = float(np.sum((links[:-1, :, 0]-ONE)**2)+np.sum((links[:, :-1, 1]-ONE)**2))
        # Multiplicity in the full four-dimensional box; axes 2,3 are flat.
        q_link = (diameter+1)**2*q_active
        a_const = 10*math.sqrt(8*radius)
        b_const = 2*a_const+math.sqrt(length)
        for cutoff in [.125, 1e-12]:
            predicted, dispersions, fallback = [], [], []
            for edge in range(4):
                values, mass, p, r, best = tag_law(weights, connectors[edge], cutoff)
                index = 0 if best else int(rng.choice(len(values), p=mass))
                predicted.append(values[index]); dispersions.append(1-r*r); fallback.append(not best)
            holonomy = face_value(np.array(predicted))
            defect = float(np.linalg.norm(holonomy-shared_loop_mean))
            factor = max(2.5, 2/cutoff)
            assert defect <= factor*sum(dispersions)+5e-14
            remainder = float(np.linalg.norm(holonomy-ONE-np.r_[0., linear]))
            c_const = 4*factor*b_const**2+4*a_const*math.sqrt(length)+2*length+4
            assert remainder <= c_const*q_link+5e-14
            if cutoff == .125:
                assert not any(fallback)
                remainders.append(remainder)
            else:
                assert all(fallback)
            records.append(dict(amplitude=amplitude, predictor_cutoff=cutoff,
                                frame_cutoff=frame_cutoff,
                                axial_via_chord_upper=8*radius*amplitude,
                                frames=frame_records, fallback_bonds=sum(fallback),
                                shared_loop_identity_error=float(np.linalg.norm(shared_loop_mean-raw_means)),
                                loop_mean_defect=defect, face_dispersion=sum(dispersions),
                                full_quaternion_remainder=remainder,
                                remainder_over_amplitude_squared=remainder/amplitude**2,
                                four_dimensional_link_energy=q_link,
                                finite_geometry_remainder_constant=c_const,
                                sampled_original_bond_tags=True))
    assert .23 < remainders[1]/remainders[0] < .27
    assert .23 < remainders[2]/remainders[1] < .27
    return dict(block_length=length, rolls=depth, patch_radius=radius,
                compatible_fine_period=2*diameter+length,
                compatible_coarse_period=(2*diameter+length)//length,
                points_in_original_four_dimensional_patch=local_n**4,
                points_in_reduced_score=local_n**2,
                original_roll_support_points=len(locations)**4,
                reduced_roll_points=len(weights), cases=records,
                full_selected_minimizer_lean_or_interval_certificate=False)


def moment_range_checks():
    # Reuse the previously checked exact integral, now in the one-coordinate
    # case: even fully joint Gaussian control does not remove a bad radius.
    rows = []
    for cap, coefficient, target in [(1., 2., .2), (1., 2., .3), (3., 4., .1)]:
        for beta in [64, 256, 1024, 4096]:
            result = coherent_moment(1, coefficient/cap, target*cap**2, beta)
            rate = max(0., target*cap**2-cap/(2*coefficient))
            assert abs(result['asymptotic_exponential_rate']-rate) < 2e-15
            rows.append(dict(cap=cap, quadratic_constant=coefficient, target=target,
                             beta=beta, exact_log_mgf=result['log_capped_moment'],
                             asymptotic_rate=rate, admissible_radius=1/(2*cap*coefficient)))
    return rows


def main():
    paths = ['scripts/probe_yang_mills_prediction_remainder.py',
             'scripts/probe_yang_mills_linearized_blocking.py',
             'scripts/probe_yang_mills_covariant_noise.py',
             'scripts/probe_yang_mills_predictor_branch.py',
             'scripts/probe_yang_mills_predictor_response.py',
             'scripts/probe_yang_mills_capped_moment.py',
             'external/yang_mills/FrameTransportControl.lean',
             'external/yang_mills/PredictionLoopRemainder.lean']
    upstream = ['YM/RG/Patch.lean', 'YM/RG/Block.lean', 'YM/Lattice/Path.lean']
    sha = lambda p:hashlib.sha256(p.read_bytes()).hexdigest()
    record = dict(status='passed', products=product_checks(),
                  compressed_score=compressed_score_checks(), patch=patch_checks(),
                  moment_range=moment_range_checks(),
                  source_sha256={p:sha(ROOT/p) for p in paths},
                  upstream_source_sha256={p:sha(PIN/p) for p in upstream},
                  all_branch_finite_geometry_argument_lean_verified=False,
                  actual_selected_patch_minimizer_certified=False,
                  uniform_nonlinear_remainder_moment_proved=False,
                  evolving_joint_energy_moment_proved=False, mass_gap_proved=False,
                  limitations=[
                      'The reduced score and roll law are exact for the stated coordinate-independent fields and frames; numerical stationarity is not a global-minimality certificate.',
                      'The deterministic remainder is controlled by gauge-dependent link energy; conversion through a local tree gauge introduces a large geometric constant and transported curvature coordinates.',
                      'Increasing beta cannot repair a lost exponential-moment radius, as the one-dimensional Gaussian countermodel demonstrates.',
                      'The actual evolved law, spatial nonlinear closure, and physical-time decay remain unproved.'])
    (ROOT/'data/yang_mills_prediction_remainder_diagnostic.json').write_text(json.dumps(record, indent=2)+'\n')
    print(json.dumps(dict(status=record['status'], patch_cases=len(record['patch']['cases']),
                          mass_gap_proved=False)))


if __name__ == '__main__':
    main()
