#!/usr/bin/env python3
"""Check the minimizing-frame argument on arbitrary noncommuting line profiles.

The analytic argument applies to global score minimizers. This diagnostic
computes stationary frames with score no larger than the constant frame;
it does not numerically certify global optimality or the selected frame.
"""
from __future__ import annotations

import hashlib
import importlib.util
import itertools
import json
import math
from pathlib import Path

import numpy as np

ROOT = Path(__file__).resolve().parents[1]
DEPENDENCY = ROOT/'scripts/probe_yang_mills_noncommuting_axis.py'
SPEC = importlib.util.spec_from_file_location('noncommuting_axis', DEPENDENCY)
AXIS = importlib.util.module_from_spec(SPEC)
SPEC.loader.exec_module(AXIS)
ONE = AXIS.ONE
MASKS = list(itertools.product([False, True], repeat=3))
ORDERS = list(itertools.permutations(range(4)))


def hit_matrix():
    """Exact average over all 24 original orders, without changed weights."""
    q = np.zeros((8, 8))
    for i, x in enumerate(MASKS):
        for j, y in enumerate(MASKS):
            for order in ORDERS:
                position = order.index(0)
                prior, later = order[:position], order[position+1:]
                q[i, j] += (all(y[k-1] for k in prior) and
                            all(x[k-1] for k in later))/24
    np.testing.assert_allclose(q, q.T, atol=1e-15)
    return q


def direct_kernel_checks(q):
    gs = AXIS.profile('returning', 2)
    prefixes = AXIS.prefixes(gs, -2, 2)
    cases = 0
    for i, mx in enumerate(MASKS):
        for j, my in enumerate(MASKS):
            x = (-1,)+tuple(0 if b else 1 for b in mx)
            y = (2,)+tuple(0 if b else -1 for b in my)
            direct = np.mean([AXIS.route(x, y, order, gs) for order in ORDERS], axis=0)
            transport = AXIS.mul(AXIS.inverse(prefixes[x[0]+2]), prefixes[y[0]+2])
            np.testing.assert_allclose(direct, (1-q[i, j])*ONE+q[i, j]*transport, atol=2e-13)
            cases += 1
    return cases


def one_case(kind, radius, depth=None):
    gs = AXIS.profile(kind, radius)
    d = 2*radius+1
    prefix = AXIS.prefixes(gs, -radius, radius)
    q = hit_matrix()
    # Each mask represents exactly (d-1)^(number of nonzero coordinates)
    # transverse sites. Multiplicities are retained in the score.
    alpha = np.array([(d-1)**sum(not b for b in mask)/d**3 for mask in MASKS])
    np.testing.assert_allclose(alpha.sum(), 1, atol=1e-14)
    np.testing.assert_allclose(alpha@q@alpha, 1/d**3, atol=1e-14)
    if depth is None:
        roll = np.ones(d)/d
    else:
        assert radius == (depth+3)*3
        p = AXIS.AXIS.roll_probability(3, depth)
        roll = np.array([p[n % len(p)] if abs(n) <= depth else 0.
                         for n in range(-radius, radius+1)])
    peak, p0 = float(roll.max()), float(roll[radius])
    assert peak >= 1/d-1e-14
    sampling_mask = np.array([p0**sum(mask)*(1-p0)**(3-sum(mask)) for mask in MASKS])

    def row_mean(frame):
        h = alpha[:, None]*frame.mean(axis=1)
        g = alpha[:, None]*AXIS.mul(frame, AXIS.inverse(prefix)[None, :, :]).mean(axis=1)
        return (h.sum(axis=0)-q@h)[:, None, :]+AXIS.mul((q@g)[:, None, :], prefix[None, :, :])

    def score(frame):
        return float(1-np.sum(alpha[:, None]*np.sum(frame*row_mean(frame), axis=-1))/d)

    frame = np.tile(ONE, (8, d, 1))
    identity_score = score(frame)
    assert -1e-14 <= identity_score <= 2/d**3+1e-14
    for iteration in range(1000):
        mean = row_mean(frame)
        update = mean/np.linalg.norm(mean, axis=-1, keepdims=True)
        center = np.sum(alpha[:, None]*update.mean(axis=1), axis=0)
        center /= np.linalg.norm(center)
        update = AXIS.mul(AXIS.inverse(center), update)
        residual = float(np.linalg.norm(update-frame, axis=-1).max())
        frame = update
        if residual < 2e-14:
            break
    else:
        raise AssertionError('Stationary iteration did not converge')
    mean = row_mean(frame)
    row_residual = float(np.linalg.norm(frame-mean/np.linalg.norm(mean, axis=-1, keepdims=True), axis=-1).max())
    assert row_residual < 1e-12
    final_score = score(frame)
    assert final_score <= identity_score+1e-14
    s = np.sum(alpha[:, None]*frame.mean(axis=1), axis=0)
    s_norm = float(np.linalg.norm(s))
    assert 1-s_norm**2 <= 4*identity_score+1e-13
    assert s_norm >= math.sqrt(1-8/d**3)-1e-13
    anchor = s/s_norm
    distances = np.linalg.norm(frame-anchor, axis=-1)
    # Average b_x over the original uniform y and all orders. Its only
    # longitudinal factor is the average chord of T(x_0,y_0).
    path_sums, max_path = np.zeros(d), 0.
    for start in range(0, d, 64):
        chords = np.linalg.norm(prefix[start:start+64, None, :]-prefix[None, :, :], axis=-1)
        path_sums[start:start+64] = chords.mean(axis=1)
        max_path = max(max_path, float(chords.max()))
    b = (q@alpha)[:, None]*path_sums[None, :]
    assert np.all(distances <= 2*b/s_norm+1e-12)
    weighted = float(np.sum(sampling_mask[:, None]*roll[None, :]*distances))
    weighted_b = float(np.sum(sampling_mask[:, None]*roll[None, :]*b))
    energy = 3*sum(np.linalg.norm(gs[n % len(gs)]-ONE)**2 for n in range(-radius, radius))
    path_upper = math.sqrt(2*radius*energy/3)
    assert max_path <= path_upper+1e-12
    assert weighted_b <= peak**3*path_upper+1e-12
    assert weighted <= 4*peak**3*path_upper+1e-12
    return dict(profile=kind, radius=radius, averaging_depth=depth,
                valid_patch_size=depth is not None,
                represented_patch_points=d**4, reduced_nodes=8*d,
                fixed_point_iterations=iteration+1, stationarity_residual=row_residual,
                constant_frame_score=identity_score, stationary_frame_score=final_score,
                average_frame_norm=s_norm, average_frame_norm_lower=math.sqrt(1-8/d**3),
                weighted_first_moment=weighted, weighted_row_defect=weighted_b,
                weighted_first_moment_upper=4*peak**3*path_upper,
                global_minimum_certified=False, actual_selected_frame_computed=False)


def main():
    checks = direct_kernel_checks(hit_matrix())
    cases = [one_case(kind, radius, depth) for kind in ['returning', 'drifting', 'commutator']
             for radius, depth in [(2, None), (21, 4), (105, 32)]]
    deps = [DEPENDENCY, ROOT/'scripts/probe_yang_mills_axis_frame.py']
    report = dict(schema_version=1, status='axis_minimizing_frame_checks_passed',
                  script_sha256=hashlib.sha256(Path(__file__).read_bytes()).hexdigest(),
                  dependency_sha256={str(p.relative_to(ROOT)): hashlib.sha256(p.read_bytes()).hexdigest()
                                     for p in deps},
                  geometry_lean_verified=False, global_minimum_numerically_certified=False,
                  mass_gap_proved=False, wilson_or_evolved_law_estimate=False,
                  independently_enumerated_order_kernel_cases=checks,
                  analytic_statement='For arbitrary SU2 axis profiles on a patch of radius R>=1 with the axis inside, every global minimizer of the actual unweighted all-pairs/all-orders score admits a constant a such that sum_x weight(x)*distance(h(x),a)<=4*(p*)^3*sqrt(2*R*E_I/3). The center-pinned minimizer is also a free global minimizer, by constant left gauge normalization.',
                  analytic_argument='Write s=average_x encode(h_x), and e=score_U(1). Squared chord triangle gives 1-||s||^2<=2*score_U(h)+2*e<=4*e. Only a fraction d^-3 of uniformly sampled (x,y,order) paths can hit the axis, so e<=2/d^3 and ||s||>=sqrt(1-8/d^3)>1/2. Reversing the path and the order identifies row and column coordinate variations. For every free global minimizer, its off-diagonal row mean is a nonnegative multiple of h_x; adding the self term h_x/N makes the full row mean m_x a strictly positive multiple of h_x. Let b_x=average_(y,order) chord(T_xy). Then ||m_x-s||<=b_x and distance(h_x,s/||s||)<=2*b_x/||s||<=4*b_x. An order with k prior transverse coordinates has weighted hit probability <=d^-k*(p*)^(3-k)<=(p*)^3. The path chord is <=sqrt(2*R*E_I/3), proving the claim.',
                  combined_scope='Combining this analytic minimizer argument with the fallback eligibility argument gives the noncommuting-axis first-moment and loop-energy bounds for all frame and predictor branches, with K=max(4,3*A/2), R>6*A and the same local action E_I. This combined geometric result is not Lean checked.',
                  numerical_scope='The exact order-averaged kernel is reduced by longitudinal coordinate and the eight transverse zero masks, retaining their original multiplicities. The diagnostic checks stationary frames with score<=score(1), not global optimality or the classically selected frame. Independent directed-path sums validate the order-averaged kernel for all 64 mask pairs in a small box.',
                  limitations='Restricted deterministic axis family only. No neighborhood theorem, generic four-dimensional-field control, actual-law exponential moment, uniform covariance contraction, physical-time estimate or continuum mass gap is established.',
                  cases=cases)
    out = ROOT/'data/yang_mills_axis_minimizing_diagnostic.json'
    out.write_text(json.dumps(report, indent=2)+'\n')
    print(json.dumps(dict(status=report['status'], kernel_cases=checks,
                          stationary_frame_cases=len(cases), output=str(out)), indent=2))


if __name__ == '__main__':
    main()
