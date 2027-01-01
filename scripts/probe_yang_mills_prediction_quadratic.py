#!/usr/bin/env python3
"""Check the quadratic predictor response with the original roll weights.

The two-active-coordinate reduction uses the original patch score, all four
patch centers, and exactly the marginal of the original four-dimensional
roll law. Jets check algebra; numerical stationary frames do not certify
the selected global minimizer or a uniform Taylor bound.
"""
from __future__ import annotations

import hashlib
import itertools
import json
from pathlib import Path

import numpy as np

from probe_yang_mills_linearized_blocking import qexp, qinv, qmul
from probe_yang_mills_covariant_noise import face_value
from probe_yang_mills_predictor_branch import roll_marginal
from probe_yang_mills_prediction_remainder import ONE, prefixes, stationary_frame

ROOT = Path(__file__).resolve().parents[1]
PIN = ROOT/'tmp/ym-20261028-upstream/submissions/openai-20261028/submission'


def imaginary(v):
    return np.concatenate([np.zeros(v.shape[:-1]+(1,)), v], axis=-1)


def exp_jet(v, second=None):
    if second is None:
        second = np.zeros_like(v)
    return np.stack([np.broadcast_to(ONE, v.shape[:-1]+(4,)), imaginary(v),
                     np.concatenate([-.5*np.sum(v*v, axis=-1, keepdims=True), second], axis=-1)], axis=-2)


def jet_mul(a, b):
    return np.stack([sum((qmul(a[..., i, :], b[..., k-i, :]) for i in range(k+1)))
                     for k in range(3)], axis=-2)


def jet_product(values):
    result = exp_jet(np.zeros(3))
    for value in values:
        result = jet_mul(result, value)
    return result


def normalized_jet_mean(weights, jets):
    mean = np.einsum('s,...skq->...kq', weights, jets)
    # Here the base is one and the linear coefficient is imaginary.
    assert np.max(np.abs(mean[..., 0, :]-ONE)) < 2e-14 and np.max(np.abs(mean[..., 1, 0])) < 2e-14
    mean[..., 2, 0] = -.5*np.sum(mean[..., 1, 1:]**2, axis=-1)
    return mean


def additive_prefixes(a):
    h, v = np.zeros(a.shape[:2]+(3,)), np.zeros(a.shape[:2]+(3,))
    h[1:] = np.cumsum(a[:-1, :, 0], axis=0)
    v[:, 1:] = np.cumsum(a[:, :-1, 1], axis=1)
    return h, v


def frame_linear(a):
    """xi(x)=phi(center)-phi(x), phi=mean of the original route sums."""
    h, v = additive_prefixes(a)
    first = h.mean(axis=0)[None]-h+v.mean(axis=(0, 1))-v.mean(axis=0)[None]
    second = v.mean(axis=1)[:, None]-v+h.mean(axis=(0, 1))-h.mean(axis=1)[:, None]
    phi = (first+second)/2
    center = len(a)//2
    return phi[center, center]-phi


def boundary(a, x, y, length):
    return np.array([a[x+k, y, 0] for k in range(length)]
                    +[a[x+length, y+k, 1] for k in range(length)]
                    +[-a[x+k, y+length, 0] for k in reversed(range(length))]
                    +[-a[x, y+k, 1] for k in reversed(range(length))])


def path_quadratic(vectors):
    first, second = np.zeros(3), np.zeros(3)
    for v in vectors:
        second += np.cross(first, v)
        first += v
    return first, second


def geometry(length, depth):
    radius = (depth+3)*length
    locations, marginal = roll_marginal(length, depth)
    return dict(length=length, depth=depth, radius=radius, n=2*radius+length+1,
                local_n=2*radius+1,
                samples=np.array(list(itertools.product(locations, repeat=2))),
                weights=np.outer(marginal, marginal).ravel(),
                centers=[(0, 0), (length, 0), (0, length), (length, length)],
                bonds=[(0, 1, 0), (1, 3, 1), (2, 3, 0), (0, 2, 1)])


def coefficients(a, g, second_frames=None):
    length, radius, samples, weights = [g[k] for k in ['length', 'radius', 'samples', 'weights']]
    frames = np.array([frame_linear(a[x:x+g['local_n'], y:y+g['local_n']]) for x, y in g['centers']])
    if second_frames is None:
        second_frames = np.zeros_like(frames)
    h, v = additive_prefixes(a)
    at = samples+radius
    zeta, connectors, segments = [], [], []
    for source, target, axis in g['bonds']:
        origin = at+g['centers'][source]
        end = origin+length*np.eye(2, dtype=int)[axis]
        pref = h if axis == 0 else v
        segment_sum = pref[end[:, 0], end[:, 1]]-pref[origin[:, 0], origin[:, 1]]
        segments.append(segment_sum)
        xs, xt = frames[source][at[:, 0], at[:, 1]], frames[target][at[:, 0], at[:, 1]]
        zeta.append(xs+segment_sum-xt)
        sjets = []
        for p in origin:
            sjets.append(jet_product([exp_jet(a[tuple(p+k*np.eye(2, dtype=int)[axis])][axis])
                                      for k in range(length)]))
        left = exp_jet(xs, second_frames[source][at[:, 0], at[:, 1]])
        right = exp_jet(xt, second_frames[target][at[:, 0], at[:, 1]])
        connectors.append(jet_mul(jet_mul(left, np.array(sjets)), qinv(right)))
    zeta, connectors = np.array(zeta), np.array(connectors)
    oriented = zeta*np.array([1, 1, -1, -1])[:, None, None]
    means = np.einsum('s,esd->ed', weights, oriented)
    centered = oriented-means[:, None]
    covariance = sum(weights@np.cross(centered[i], centered[j])
                     for i in range(4) for j in range(i+1, 4))
    firsts, rect_seconds, tile_seconds = [], [], []
    for x, y in at:
        first, rect_second = path_quadratic(boundary(a, x, y, length))
        tile_second = sum((path_quadratic(boundary(a, x+i, y+j, 1))[1]
                           for i in range(length) for j in range(length)))
        firsts.append(first); rect_seconds.append(rect_second); tile_seconds.append(tile_second)
    firsts, rect_seconds, tile_seconds = map(np.array, [firsts, rect_seconds, tile_seconds])
    assert np.max(np.abs(oriented.sum(axis=0)-firsts)) < 1e-12
    first = weights@firsts
    conjugation = weights@(2*np.cross(frames[0][at[:, 0], at[:, 1]], firsts))
    imaginary_second = weights@rect_seconds+conjugation-covariance
    predicted_second = np.r_[-.5*np.dot(first, first), imaginary_second]
    remainder = predicted_second-np.r_[0., weights@tile_seconds]
    means_jet = np.array([normalized_jet_mean(weights, c) for c in connectors])
    direct = jet_product([means_jet[0], means_jet[1], qinv(means_jet[2]), qinv(means_jet[3])])
    assert np.max(np.abs(direct[1]-np.r_[0., first])) < 1e-12
    error = float(np.max(np.abs(direct[2]-predicted_second)))
    assert error < 2e-11
    # Recenter each frame by its original roll mean. The additional
    # quadratic curvature is exactly a coarse curl of bond covariances.
    sampled_frames = frames[:, at[:, 0], at[:, 1]]
    frame_means = np.einsum('s,vsd->vd', weights, sampled_frames)
    eta = sampled_frames-frame_means[:, None]
    segments = np.array(segments)
    raw_oriented = segments*np.array([1, 1, -1, -1])[:, None, None]
    raw_centered = raw_oriented-np.einsum('s,esd->ed', weights, raw_oriented)[:, None]
    raw_covariance = sum(weights@np.cross(raw_centered[i], raw_centered[j])
                         for i in range(4) for j in range(i+1, 4))
    raw_second = np.r_[-.5*np.dot(first, first), weights@rect_seconds-raw_covariance]
    bond_covariance = np.array([weights@(np.cross(eta[s]+eta[t], segments[e])
                                         -np.cross(eta[s], eta[t]))
                                for e, (s, t, _) in enumerate(g['bonds'])])
    curl = np.array([1, 1, -1, -1])@bond_covariance
    centered_second = predicted_second-np.r_[0., 2*np.cross(frame_means[0], first)]
    curl_error = float(np.max(np.abs(centered_second-raw_second-np.r_[0., curl])))
    assert curl_error < 2e-11
    return dict(frames=frames, first=first, firsts=firsts, second=predicted_second,
                remainder=remainder, jet_error=error, covariance=covariance,
                root_conjugation=conjugation, direct_second=direct[2],
                centered_frame_curl_error=curl_error,
                frame_correction_curl=curl, bond_covariance=bond_covariance)


def periodic_curl_checks():
    """Arbitrary centered frame jets: exact 4D curl and counting-norm bound.

    These arrays test a universal algebraic identity. They are not computed
    selected patch frames, actual fine segments, or samples of an YM law.
    """
    rng = np.random.default_rng(2026111324)
    records = []
    for period, sample_count in [(2, 7), (3, 11), (4, 17)]:
        shape = (period,)*4
        w = rng.uniform(size=sample_count); w /= w.sum()
        eta = rng.normal(size=shape+(sample_count, 3))
        eta -= np.einsum('s,...sd->...d', w, eta)[..., None, :]
        frames = exp_jet(eta, rng.normal(size=eta.shape))
        segment = rng.normal(size=shape+(4, sample_count, 3))
        segment_jets = exp_jet(segment, rng.normal(size=segment.shape))
        raw, framed, b, k = [], [], [], []
        for axis in range(4):
            other = np.roll(eta, -1, axis=axis)
            k.append(eta-other)
            b.append(np.einsum('s,...sd->...d', w,
                np.cross(eta+other, segment[..., axis, :, :])-np.cross(eta, other)))
            connector = jet_mul(jet_mul(frames, segment_jets[..., axis, :, :, :]),
                                qinv(np.roll(frames, -1, axis=axis)))
            raw.append(normalized_jet_mean(w, segment_jets[..., axis, :, :, :]))
            framed.append(normalized_jet_mean(w, connector))
        curls, errors = [], []
        for i, j in itertools.combinations(range(4), 2):
            curl = b[i]+np.roll(b[j], -1, axis=i)-np.roll(b[i], -1, axis=j)-b[j]
            raw_face = jet_product([raw[i], np.roll(raw[j], -1, axis=i),
                                    qinv(np.roll(raw[i], -1, axis=j)), qinv(raw[j])])
            framed_face = jet_product([framed[i], np.roll(framed[j], -1, axis=i),
                                       qinv(np.roll(framed[i], -1, axis=j)), qinv(framed[j])])
            errors.append(float(np.max(np.abs(framed_face[..., 2, :]-raw_face[..., 2, :]-imaginary(curl)))))
            curls.append(curl)
        assert max(errors) < 2e-12
        b_norm = float(np.linalg.norm(b))
        curl_norm = float(np.linalg.norm(curls))
        zero_mode = float(np.max(np.abs(np.sum(curls, axis=(1, 2, 3, 4)))))
        assert zero_mode < 2e-12 and curl_norm <= 4*b_norm+1e-12
        xi_fourth = float(np.sum(np.einsum('s,...s->...', w, np.sum(eta**2, axis=-1)**2)))**.25
        k_fourth = sum(float(np.sum(np.einsum('s,...s->...', w, np.sum(v**2, axis=-1)**2))) for v in k)**.25
        centered_s = segment-np.einsum('s,...esd->...ed', w, segment)[..., :, None, :]
        s_fourth = float(np.sum(np.einsum('s,...es->...e', w, np.sum(centered_s**2, axis=-1)**2)))**.25
        budget = 2*np.sqrt(2)*xi_fourth*(s_fourth+k_fourth/2)
        assert b_norm <= budget+1e-12
        records.append(dict(coarse_period=period, sample_count=sample_count,
                            centered_jet_curl_error=max(errors), zero_mode_error=zero_mode,
                            bond_covariance_l2=b_norm, frame_correction_l2=curl_norm,
                            centered_frame_l4=xi_fourth, frame_difference_l4=k_fourth,
                            centered_segment_l4=s_fourth, holder_budget=budget,
                            actual_patch_frames=False))
    return records


def constant_field_checks():
    # A_0 is one fixed unit color and A_1=A_2=A_3=0. The actual flat
    # first frame is xi_X(y)=y_0 A_0, independent of X. Its roll mean is
    # zero, all paired frame differences vanish, and b is identically zero.
    # Counting-volume balance nevertheless gives Xi/||A||_4=(E y_0^4)^1/4/L.
    rows = []
    length = 3
    variance = (length**2-1)/12
    fourth = (length**2-1)*(3*length**2-7)/240
    for depth in [4, 16, 64, 256, 1024]:
        # Same repeated uniform roll; the shorter diagnostic helper uses
        # a rounding tolerance unsuitable for 1024 floating convolutions.
        weights = np.array([1.])
        for _ in range(depth):
            weights = np.convolve(weights, np.ones(length)/length)
        locations = np.arange(len(weights))-(len(weights)-1)//2
        normalization_error = float(abs(weights.sum()-1))
        assert normalization_error < 1e-12
        weights /= weights.sum()
        moment = float(weights@locations.astype(float)**4)
        exact = depth*fourth+3*depth*(depth-1)*variance**2
        assert abs(moment-exact) <= 1e-9*max(1., exact)
        rows.append(dict(block_length=length, rolls=depth, roll_fourth_moment=moment,
                         floating_roll_normalization_error=normalization_error,
                         centered_frame_to_fine_link_l4_ratio=moment**.25/length,
                         paired_frame_difference=0., bond_covariance=0.,
                         scale_uniform_centered_frame_l4_bound=False))
    return rows


def prediction(links, g):
    frames, reports = [], []
    for x, y in g['centers']:
        frame, report = stationary_frame(links[x:x+g['local_n'], y:y+g['local_n']])
        frames.append(frame); reports.append(report)
    h, v = prefixes(links)
    at = g['samples']+g['radius']
    predictions = []
    costs = []
    for source, target, axis in g['bonds']:
        origin = at+g['centers'][source]
        end = origin+g['length']*np.eye(2, dtype=int)[axis]
        pref = h if axis == 0 else v
        segment = qmul(qinv(pref[origin[:, 0], origin[:, 1]]), pref[end[:, 0], end[:, 1]])
        connector = qmul(qmul(frames[source][at[:, 0], at[:, 1]], segment),
                         qinv(frames[target][at[:, 0], at[:, 1]]))
        mean = g['weights']@connector
        radius = np.linalg.norm(mean)
        predictions.append(mean/radius); costs.append(1-radius)
    return face_value(np.array(predictions)), np.array(frames), dict(
        maximum_stationarity_residual=max(r['stationarity_residual'] for r in reports),
        maximum_bond_cost=max(costs), selected_global_minimizer_certified=False)


def main():
    rng = np.random.default_rng(2026111323)
    algebra = []
    central = []
    for length, depth in [(3, 4), (5, 4), (3, 8)]:
        g = geometry(length, depth)
        a = rng.normal(size=(g['n'], g['n'], 2, 3))
        a /= np.maximum(1., np.linalg.norm(a, axis=-1, keepdims=True))
        base = coefficients(a, g)
        second_frames = rng.normal(size=base['frames'].shape)
        second_frames[:, g['radius'], g['radius']] = 0
        changed = coefficients(a, g, second_frames)
        cancellation = float(np.max(np.abs(changed['direct_second']-base['direct_second'])))
        assert cancellation < 2e-11
        phi = rng.normal(size=(g['n']+1, g['n']+1, 3))
        grad = np.stack([phi[:-1, :-1]-phi[1:, :-1], phi[:-1, :-1]-phi[:-1, 1:]], axis=-2)
        transformed = coefficients(a+grad, g)
        pure = coefficients(grad, g)
        assert np.linalg.norm(pure['remainder']) < 3e-11
        frame_error = 0.
        at = g['samples']+g['radius']
        for i, (x, y) in enumerate(g['centers']):
            local_phi = phi[x:x+g['local_n'], y:y+g['local_n']]
            difference = phi[x+g['radius'], y+g['radius']]-local_phi
            frame_error = max(frame_error, float(np.max(np.abs(
                transformed['frames'][i]-base['frames'][i]-difference))))
        assert frame_error < 2e-12
        correction = np.zeros(3)
        for (x, y), w in zip(at, g['weights']):
            for i in range(length):
                for j in range(length):
                    f, _ = path_quadratic(boundary(a, x+i, y+j, 1))
                    correction += w*2*np.cross(phi[x+i, y+j], f)
        expected = 2*np.cross(phi[g['radius'], g['radius']], base['first'])-correction
        gauge_error = float(np.max(np.abs(transformed['remainder']-base['remainder']-np.r_[0., expected])))
        assert gauge_error < 3e-11
        abelian = a.copy(); abelian[..., 1:] = 0
        commuting = coefficients(abelian, g)
        assert np.max(np.abs(commuting['remainder'][1:])) < 2e-13
        algebra.append(dict(block_length=length, rolls=depth, radius=g['radius'],
                            reduced_roll_samples=len(g['samples']),
                            original_roll_samples=len(np.unique(g['samples'][:, 0]))**4,
                            quadratic_remainder=base['remainder'].tolist(),
                            independent_jet_error=base['jet_error'],
                            arbitrary_second_frame_cancellation_error=cancellation,
                            linear_frame_gauge_error=frame_error,
                            remainder_gauge_error=gauge_error,
                            centered_frame_curl_error=base['centered_frame_curl_error'],
                            frame_correction_curl=base['frame_correction_curl'].tolist(),
                            pure_gradient_remainder_norm=float(np.linalg.norm(pure['remainder']))))
        if length == 3 and depth == 4:
            for t in [2e-5, 1e-5, 5e-6]:
                # Conservative original axial criterion, plus predictor best cost.
                assert 8*g['radius']*t < .005
                plus, fp, rp = prediction(qexp(t*a), g)
                minus, fm, rm = prediction(qexp(-t*a), g)
                first = (plus-minus)/(2*t)
                second = (plus+minus-2*ONE)/(2*t*t)
                frame_first = (fp-fm)[..., 1:]/(2*t)
                first_error = float(np.max(np.abs(first-np.r_[0., base['first']])))
                frame_error = float(np.max(np.abs(frame_first-base['frames'])))
                second_error = float(np.max(np.abs(second-base['second'])))
                im_error = float(np.max(np.abs(second[1:]-base['second'][1:])))
                assert max(rp['maximum_bond_cost'], rm['maximum_bond_cost']) < .125
                assert first_error < 10*t*t+1e-10 and frame_error < 100*t*t+1e-10
                assert second_error < 3e-5 and im_error < 2e-8
                central.append(dict(amplitude=t, linear_error=first_error,
                                    frame_linear_error=frame_error,
                                    full_quadratic_error=second_error,
                                    imaginary_quadratic_error=im_error,
                                    positive_frame_report=rp, negative_frame_report=rm))
    paths = ['scripts/probe_yang_mills_prediction_quadratic.py',
             'scripts/probe_yang_mills_prediction_remainder.py',
             'scripts/probe_yang_mills_predictor_branch.py',
             'scripts/probe_yang_mills_linearized_blocking.py',
             'scripts/probe_yang_mills_covariant_noise.py',
             'external/yang_mills/QuaternionLoopCancellation.lean',
             'external/yang_mills/PredictionLoopRemainder.lean',
             'external/yang_mills/PredictionQuadraticJet.lean']
    upstream = ['YM/RG/Patch.lean', 'YM/RG/Block.lean', 'YM/Lattice/Path.lean']
    sha = lambda p:hashlib.sha256(p.read_bytes()).hexdigest()
    report = dict(status='passed', algebra=algebra, central_differences=central,
                  periodic_centered_curl=periodic_curl_checks(),
                  constant_field_centered_norm_obstruction=constant_field_checks(),
                  source_sha256={p:sha(ROOT/p) for p in paths},
                  upstream_source_sha256={p:sha(PIN/p) for p in upstream},
                  actual_selected_minimizer_numerically_certified=False,
                  uniform_quadratic_response_bound_proved=False,
                  uniform_nonlinear_remainder_moment_proved=False,
                  mass_gap_proved=False,
                  limitations=[
                      'Second-order jets check the identity, not differentiability or a uniform third-order remainder.',
                      'The actual global minimizer is locally smooth analytically on the open minimizing branch; these numerical stationary frames are not an interval or Lean certificate of that selection.',
                      'The two-coordinate score and roll compression retain the original four-dimensional weights, but do not test arbitrary four-dimensional fields.',
                      'Gauge covariance includes the difference between coarse-root and fine-plaquette rotations; the remainder is not gauge invariant.',
                      'No evolving-law moment, separation estimate, continuum limit, or mass gap is proved.'])
    (ROOT/'data/yang_mills_prediction_quadratic_diagnostic.json').write_text(json.dumps(report, indent=2)+'\n')
    print(json.dumps(dict(status=report['status'], algebra_cases=len(algebra),
                          central_cases=len(central), mass_gap_proved=False)))


if __name__ == '__main__':
    main()
