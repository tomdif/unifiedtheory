#!/usr/bin/env python3
"""Check structured nonlinear SU2 noise around arbitrary predicted links.

Written proofs are in external/yang_mills/README.md. The cubature matches
only first and second one-link moments, so is exact for multiaffine-loop
means/covariances, not for exponential moments. Pointwise inequalities
and exact one-link partition ratios check the exponential-moment argument.
No actual predictor selections or evolving Yang-Mills law are computed.
"""
from __future__ import annotations

import hashlib
import itertools
import json
import math
from pathlib import Path

import numpy as np
from scipy.special import ive

from probe_yang_mills_linearized_blocking import qexp, qinv, qmul

ROOT = Path(__file__).resolve().parents[1]
PIN = ROOT/'tmp/ym-20261028-upstream/submissions/openai-20261028/submission'
IDENTITY = np.array([1., 0., 0., 0.])
CONSTANT = 18432*math.exp(9/4)
FULL_CONSTANT = 32768*math.exp(15/8)


def face_value(links):
    a, b, c, d = [links[..., i, :] for i in range(4)]
    return qmul(qmul(qmul(a, b), qinv(c)), qinv(d))


def relative_noise(prediction, noise):
    holonomy = face_value(prediction)
    return qmul(face_value(qmul(noise, prediction)), qinv(holonomy))


def adjoint(q):
    return np.stack([qmul(qmul(q, e), qinv(q))[..., 1:] for e in np.eye(4)[1:]], axis=-1)


def differential(prediction):
    p, q, r, _ = prediction
    h = face_value(prediction)
    return np.stack([np.eye(3), adjoint(p), -adjoint(qmul(qmul(p, q), qinv(r))),
                     -adjoint(h)])


def parameters(alpha):
    a = float(ive(2, alpha)/ive(1, alpha))
    b = a/alpha
    s = b*a**6
    v = 4*b-24*b*b+64*b**3-64*b**4
    return a, b, s, v-4*s


def noncommutative_taylor_checks():
    rng = np.random.default_rng(2026111311)
    worst = 0.
    def product(a, b, c, d):
        return qmul(qmul(qmul(a, b), c), d)
    for _ in range(1000):
        values = qexp(rng.normal(size=(4, 3)))
        bases = rng.uniform(size=(4, 1))*qexp(rng.normal(size=(4, 3)))
        a, b, c, d = values
        p, q, r, s = bases
        x, y, z, w = values-bases
        linear = (product(x, q, r, s)+product(p, y, r, s)
                  +product(p, q, z, s)+product(p, q, r, w))
        remainder = product(a, b, c, d)-product(p, q, r, s)-linear
        exact = (product(x, y, c, d)+product(x, q, z, d)+product(x, q, r, w)
                 +product(p, y, z, d)+product(p, y, r, w)+product(p, q, z, w))
        error = float(np.linalg.norm(remainder-exact))
        worst = max(worst, error)
        assert error < 4e-14
        assert np.linalg.norm(remainder) <= 1.5*np.sum((values-bases)**2)+3e-14
    return dict(cases=1000, identity_error=worst, second_order_constant=1.5)


def second_moment_cubature(alpha):
    a, b, _, _ = parameters(alpha)
    real = math.sqrt(1-3*b)
    imaginary = math.sqrt(3*b)
    points, weights = [], []
    for sign in [-1, 1]:
        for axis in range(3):
            for direction in [-1, 1]:
                value = np.zeros(4)
                value[0], value[axis+1] = sign*real, direction*imaginary
                points.append(value)
                weights.append((1+sign*a/real)/12)
    points, weights = np.array(points), np.array(weights)
    assert weights.min() >= -1e-15 and abs(weights.sum()-1) < 2e-15
    assert np.max(np.abs(np.linalg.norm(points, axis=1)-1)) < 2e-15
    assert np.max(np.abs(weights@points-a*IDENTITY)) < 2e-15
    assert np.max(np.abs(np.einsum('n,ni,nj->ij', weights, points, points)
                         -np.diag([1-3*b, b, b, b]))) < 2e-15
    return points, weights


def exact_local_covariance_checks():
    rng = np.random.default_rng(2026111308)
    indices = np.array(list(itertools.product(range(12), repeat=4)))
    rows = []
    for alpha in [.1, 1., 16., 128.]:
        a, b, s, remainder = parameters(alpha)
        points, weights = second_moment_cubature(alpha)
        noise = points[indices]
        mass = np.prod(weights[indices], axis=1)
        for scale in [.05, .5, 2.]:
            prediction = qexp(scale*rng.normal(size=(4, 3)))
            d = differential(prediction)
            relative = relative_noise(prediction, noise)
            y = relative[..., 1:]
            first = a**3*np.einsum('eij,nej->ni', d, noise[..., 1:])
            residual = y-first
            full_residual = relative-a**4*IDENTITY-np.c_[np.zeros(len(first)), first]
            cov = np.einsum('n,ni,nj->ij', mass, y, y)
            rcov = np.einsum('n,ni,nj->ij', mass, residual, residual)
            mixed = np.einsum('n,ni,nj->ij', mass, residual, first)
            target = (4*s+remainder)*np.eye(3)
            err = float(np.max(np.abs(cov-target)))
            rerr = float(np.max(np.abs(rcov-remainder*np.eye(3))))
            assert err < 2e-13 and rerr < 2e-13
            assert np.max(np.abs(mixed)) < 2e-13
            assert np.max(np.abs(mass@y)) < 2e-13
            full_cov = np.einsum('n,ni,nj->ij', mass, full_residual, full_residual)
            scalar_variance = (1+3*(1-4*b)**4)/4-a**8
            assert np.max(np.abs(full_cov-np.diag([scalar_variance]+[remainder]*3))) < 2e-13
            assert np.max(np.abs(np.einsum('n,ni,nj->ij', mass, full_residual, first))) < 2e-13
            for edge in range(4):
                independent = np.tile(IDENTITY, (12, 4, 1))
                independent[:, edge] = points
                direct = relative_noise(prediction, independent)[..., 1:]
                expected = points[:, 1:]@d[edge].T
                assert np.max(np.abs(direct-expected)) < 3e-14
            rows.append(dict(alpha=alpha, prediction_scale=scale, cubature_points=len(mass),
                             covariance_error=err, remainder_covariance_error=rerr,
                             remainder_variance=remainder,
                             cubature_exact_only_through_two_powers_per_link=True))
    return rows


def geometry(n):
    sites = list(itertools.product(range(n), repeat=4))
    index = {(x, i): 4*j+i for j, x in enumerate(sites) for i in range(4)}
    faces, roots = [], []
    for x in sites:
        for i, j in itertools.combinations(range(4), 2):
            xi, xj = list(x), list(x)
            xi[i], xj[j] = (x[i]+1) % n, (x[j]+1) % n
            faces.append([index[x, i], index[tuple(xi), j], index[tuple(xj), i], index[x, j]])
            roots.append(x)
    return sites, index, np.array(faces), roots


def shared_edge_and_gauge_checks():
    rng = np.random.default_rng(2026111309)
    sites, edge_index, faces, roots = geometry(3)
    predictions = qexp(rng.normal(size=(len(edge_index), 3)))
    matrices = np.stack([differential(predictions[p]) for p in faces])
    incidence = np.zeros((len(faces), len(edge_index)), dtype=int)
    incidence[np.arange(len(faces))[:, None], faces] = 1
    overlap = incidence@incidence.T
    np.fill_diagonal(overlap, 0)
    assert overlap.max() == 1
    assert incidence.sum(axis=0).max() == 6
    pairs = np.argwhere(np.triu(overlap) == 1)
    chosen = pairs[rng.choice(len(pairs), 40, replace=False)]
    rows = []
    for alpha in [1., 16., 128.]:
        a, b, s, _ = parameters(alpha)
        points, weights = second_moment_cubature(alpha)
        worst = 0.
        for p, q in chosen:
            shared = set(faces[p]) & set(faces[q])
            assert len(shared) == 1
            e = next(iter(shared))
            ep, eq = int(np.flatnonzero(faces[p] == e)[0]), int(np.flatnonzero(faces[q] == e)[0])
            conditional = []
            for face, local_edge in [(p, ep), (q, eq)]:
                other_means = np.tile(a*IDENTITY, (12, 4, 1))
                other_means[:, local_edge] = points
                conditional.append(relative_noise(predictions[faces[face]], other_means)[..., 1:])
            direct = np.einsum('n,ni,nj->ij', weights, conditional[0], conditional[1])
            exact = s*matrices[p, ep]@matrices[q, eq].T
            err = float(np.max(np.abs(direct-exact)))
            worst = max(worst, err)
            assert err < 3e-14
        rows.append(dict(alpha=alpha, adjacent_face_pairs=len(chosen), maximum_covariance_error=worst))
    gauges = {x: qexp(rng.normal(size=3)) for x in sites}
    changed = predictions.copy()
    for (x, i), e in edge_index.items():
        y = list(x)
        y[i] = (y[i]+1) % 3
        changed[e] = qmul(qmul(gauges[x], predictions[e]), qinv(gauges[tuple(y)]))
    sources = {e:x for (x, _), e in edge_index.items()}
    gauge_error = 0.
    for p in rng.choice(len(faces), 36, replace=False):
        transformed = differential(changed[faces[p]])
        for j, e in enumerate(faces[p]):
            exact = adjoint(gauges[roots[p]])@matrices[p, j]@adjoint(gauges[sources[e]]).T
            gauge_error = max(gauge_error, float(np.max(np.abs(transformed[j]-exact))))
    assert gauge_error < 3e-14
    return dict(shared_edge_checks=rows, gauge_blocks=144, gauge_error=gauge_error,
                period=3, largest_distinct_face_overlap=1, maximum_edge_load=6)


def residual_pointwise_checks():
    rng = np.random.default_rng(2026111310)
    rows = []
    for alpha in [1., 2., 16., 128., 1024.]:
        a, _, _, _ = parameters(alpha)
        maximum_ratio = 0.
        for scale in [.001, .01, .1, 1., 10.]:
            prediction = qexp(rng.normal(size=(4, 3)))
            noise = qexp(scale*rng.normal(size=(1000, 4, 3)))
            d = differential(prediction)
            relative = relative_noise(prediction, noise)
            y = relative[..., 1:]
            first = a**3*np.einsum('eij,nej->ni', d, noise[..., 1:])
            residual = np.linalg.norm(y-first, axis=1)
            centered = noise-a*IDENTITY
            assert np.all(residual <= 1.5*np.sum(centered*centered, axis=(1, 2))+3e-14)
            q = np.sum(1-noise[..., 0], axis=1)
            qtilde = q+2*(1-a)**2
            assert np.all(residual <= 3*qtilde+3e-14) and residual.max() <= 5+3e-14
            full_residual = np.linalg.norm(relative-a**4*IDENTITY-np.c_[np.zeros(len(first)), first], axis=1)
            full_qtilde = q+(1-a)+1.5*(1-a)**2
            assert np.all(full_residual <= 4*full_qtilde+4e-14)
            assert full_residual.max() <= 6+4e-14
            maximum_ratio = max(maximum_ratio, float(np.max(residual/(3*qtilde))))
            # Validate the scalar capped-exponential majorant in log form.
            for t in [1/240, 1/120, 1/60]:
                x = t*alpha*residual**2
                positive = x > 1e-16
                log_excess = np.empty_like(x)
                small = x < 40
                log_excess[small] = np.log(np.maximum(np.expm1(x[small]), 1e-300))
                log_excess[~small] = x[~small]+np.log1p(-np.exp(-x[~small]))
                upper = math.log(288*t/alpha)+(15*t+.25)*alpha*qtilde
                assert np.all(log_excess[positive] <= upper[positive]+3e-10)
            for t in [1/384, 1/192, 1/96]:
                x = t*alpha*full_residual**2
                positive = x > 1e-16
                log_excess = np.empty_like(x)
                small = x < 40
                log_excess[small] = np.log(np.maximum(np.expm1(x[small]), 1e-300))
                log_excess[~small] = x[~small]+np.log1p(-np.exp(-x[~small]))
                upper = math.log(512*t/alpha)+(24*t+.25)*alpha*full_qtilde
                assert np.all(log_excess[positive] <= upper[positive]+3e-10)
        rows.append(dict(alpha=alpha, pointwise_samples=5000,
                         maximum_residual_over_energy_bound=maximum_ratio,
                         exponential_coefficients=[1/240, 1/120, 1/60],
                         samples_are_algebra_probes_not_noise_measure_samples=True))
    return rows


def partition_ratio_checks():
    def log_z(alpha):
        return math.log(2*float(ive(1, alpha))/alpha)
    rows, full_rows = [], []
    for alpha in [.01, .1, 1., 2., 16., 128., 1024., 100000.]:
        for fraction in [.01, .1, .25, .5, .75, 1.]:
            exact = log_z(fraction*alpha)-log_z(alpha)
            upper = -1.5*math.log(fraction)
            assert exact <= upper+3e-12
        if alpha >= 1:
            a, _, _, _ = parameters(alpha)
            for t in [1/240, 1/120, 1/60]:
                tilt = 15*t+.25
                source_log_moment = 2*tilt*alpha*(1-a)**2+4*(log_z((1-tilt)*alpha)-log_z(alpha))
                source_log_bound = 9/(4*alpha)+6*math.log(2)
                assert source_log_moment <= source_log_bound+3e-12
                direct_excess_bound = 288*t/alpha*math.exp(source_log_moment)
                uniform_excess_bound = CONSTANT*t/alpha
                assert direct_excess_bound <= uniform_excess_bound+1e-10
                rows.append(dict(alpha=alpha, residual_coefficient=t,
                                 exact_source_moment=math.exp(source_log_moment),
                                 residual_mgf_excess_bound=direct_excess_bound,
                                 uniform_excess_bound=uniform_excess_bound))
            for t in [1/384, 1/192, 1/96]:
                tilt = 24*t+.25
                shift = (1-a)+1.5*(1-a)**2
                source_log_moment = tilt*alpha*shift+4*(log_z((1-tilt)*alpha)-log_z(alpha))
                source_log_bound = 15/8+6*math.log(2)
                assert source_log_moment <= source_log_bound+3e-12
                direct_excess_bound = 512*t/alpha*math.exp(source_log_moment)
                uniform_excess_bound = FULL_CONSTANT*t/alpha
                assert direct_excess_bound <= uniform_excess_bound+1e-10
                full_rows.append(dict(alpha=alpha, residual_coefficient=t,
                                      exact_source_moment=math.exp(source_log_moment),
                                      residual_mgf_excess_bound=direct_excess_bound,
                                      uniform_excess_bound=uniform_excess_bound))
    return dict(ratio_cases=48, residual_source_moments=rows, full_residual_source_moments=full_rows)


def coloring_checks():
    rows = []
    for n in [2, 3, 4]:
        _, edges, faces, _ = geometry(n)
        used_colors = [set() for _ in edges]
        assigned = []
        for face in faces:
            forbidden = set().union(*(used_colors[e] for e in face))
            color = next(c for c in range(21) if c not in forbidden)
            assigned.append(color)
            for e in face:
                used_colors[e].add(color)
        assert max(assigned) < 21
        for color in set(assigned):
            members = faces[np.array(assigned) == color].ravel()
            assert len(set(members)) == len(members)
        rows.append(dict(period=n, faces=len(faces), colors_used=max(assigned)+1,
                         universal_color_bound=21, no_shared_edges_within_color=True))
    return rows


def main():
    sha = lambda p: hashlib.sha256(p.read_bytes()).hexdigest()
    sources = ['scripts/probe_yang_mills_linearized_blocking.py',
               'external/yang_mills/BlockingEnergyMoment.lean',
               'external/yang_mills/CappedDispersionMoment.lean',
               'external/yang_mills/SU2QuaternionBridge.lean']
    upstream = ['YM/RG/Block.lean', 'YM/RG/Patch.lean', 'YM/RG/History.lean',
                'YM/Gauge/Casimir.lean']
    record = dict(status='passed', script_sha256=sha(Path(__file__)),
                  reviewed_local_sha256={p:sha(ROOT/p) for p in sources},
                  reviewed_upstream_sha256={p:sha(PIN/p) for p in upstream},
                  noncommutative_taylor=noncommutative_taylor_checks(),
                  local_covariances=exact_local_covariance_checks(),
                  shared_edges_and_gauges=shared_edge_and_gauge_checks(),
                  pointwise_remainders=residual_pointwise_checks(),
                  partition_ratios=partition_ratio_checks(), graph_coloring=coloring_checks(),
                  analytic_covariance='Cov(Im(H_out H_pred^-1)|prediction)=b*A^6*D_Q*D_Q^*+r*I, with r<=36/alpha^2, for period>=3.',
                  analytic_joint_residual_moment='For alpha>=1 and 0<=t<=1/1260, E_noise exp(t*alpha*sum_p |R_p|^2)<=exp(C*t*M/alpha), C=18432*exp(9/4), uniformly in predictions, volume and the M-face subset.',
                  analytic_full_quaternion_decomposition='H_out=A(alpha)^4*H_pred+A(alpha)^3*Dtilde_Q*Im(eta)+E; the identity is exact, E is conditionally centered and orthogonal to the linear term.',
                  analytic_full_joint_residual_moment='For alpha>=1 and 0<=t<=1/2016, E_noise exp(t*alpha*sum_p |E_p|^2)<=exp(C_full*t*M/alpha), C_full=32768*exp(15/8), uniformly in predictions.',
                  residual_moment_constant=CONSTANT,
                  full_residual_moment_constant=FULL_CONSTANT,
                  selected_history_eventual_coupling_drop='Assuming positive slope b0, Selected.steps and Fits.driftSmall/deep imply beta_(m+1)-beta_m >= (b0/2)*log(3) eventually, uniformly over represented depths and periods with m<N.',
                  actual_nonlinear_noise=True, arbitrary_prediction_supported=True,
                  covariance_and_residual_moment_lean_verified=False,
                  original_predictor_joint_moment_proved=False, full_evolved_law_bound_proved=False,
                  mass_gap_proved=False,
                  limitations=['The analytic arguments have not been added to the 991-endpoint Lean replay.',
                               'The cubature is exact for the tested polynomial moments only; it does not integrate exponentials.',
                               'Noise residuals are orthogonal to first-order noise but are not independent of it.',
                               'The covariant derivative depends on the prediction. No covariant predictor-averaging balance or full nonlinear iteration closure is proved.',
                               'The joint residual estimate has an explicit volume-dependent prefactor and a small exponent range; its accumulation across a selected history remains open.'])
    target = ROOT/'data/yang_mills_covariant_noise_diagnostic.json'
    target.write_text(json.dumps(record, indent=2)+'\n')
    print(json.dumps(dict(status='passed', local_covariance_cases=len(record['local_covariances']),
                         pointwise_cases=sum(x['pointwise_samples'] for x in record['pointwise_remainders']),
                         mass_gap_proved=False)))


if __name__ == '__main__':
    main()
