#!/usr/bin/env python3
"""Audit Haar-preserving rooted two-sided escape and original conditional noise.

Universal probability and moment bounds are written analytic arguments in
the integration README. This script does not sample the Wilson law or
construct a Selected history. Local cubature checks polynomial moments only.
"""
from __future__ import annotations

import hashlib
import itertools
import json
import math
from pathlib import Path

import numpy as np

from probe_yang_mills_covariant_noise import face_value, parameters, second_moment_cubature
from probe_yang_mills_flux_instability import background, wide_direction
from probe_yang_mills_flux_orbit import gauge, lift, random_units, tree_coordinates, tree_frame, tree_mask
from probe_yang_mills_linearized_blocking import qexp, qinv, qmul
from probe_yang_mills_symmetric_escape import gain

ROOT = Path(__file__).resolve().parents[1]
PIN = ROOT/'tmp/ym-20261028-upstream/submissions/openai-20261028/submission'
ONE = np.array([1., 0., 0., 0.])


def direction(n, dimension):
    charged = wide_direction(n)
    a2 = np.stack([np.zeros_like(charged.real), charged.real, charged.imag,
                   np.zeros_like(charged.real)], axis=-1)
    if dimension == 2:
        return a2
    a = np.zeros((n,)*dimension+(dimension, 4))
    a[..., :2, :] = a2[:, :, None, None, :, :]
    return a


def face_links(field, i, j):
    return np.stack([field[..., i, :], np.roll(field[..., j, :], -1, axis=i),
                     np.roll(field[..., i, :], -1, axis=j), field[..., j, :]], axis=-2)


def rotations(a, time):
    return qexp(time*a[..., 1:])


def coordinate_rotations(a, time):
    rotation = rotations(a, time)
    h = tree_frame(rotation)
    left = qmul(h[..., None, :], rotation)
    right = np.stack([qinv(np.roll(h, -1, axis=i)) for i in range(a.shape[-2])], axis=-2)
    return left, right


def rooted_transport(u, a, time, inverse=False):
    h, q = tree_coordinates(u)
    left, right = coordinate_rotations(a, time)
    if inverse:
        left, right = qinv(left), qinv(right)
    changed = qmul(qmul(left, q), right)
    result = gauge(changed, qinv(h))
    mask = tree_mask(len(u), u.shape[-2])
    result[mask] = u[mask]
    return result


def face_gains(q, a):
    time = 1/(4*len(q))
    plus, minus = rotations(a, time), rotations(a, -time)
    return {ij: gain(face_links(q, *ij), face_links(plus, *ij), face_links(minus, *ij))
            for ij in itertools.combinations(range(q.shape[-2]), 2)}


def symmetric_gain(q, a):
    return sum(float(values.sum()) for values in face_gains(q, a).values())


def gain_between(u, plus, minus):
    result = 0.
    for ij in itertools.combinations(range(u.shape[-2]), 2):
        base = face_value(face_links(u, *ij))[..., 0]
        pp = face_value(face_links(plus, *ij))[..., 0]
        mm = face_value(face_links(minus, *ij))[..., 0]
        result += float((.5*((pp-base)+(mm-base))).sum())
    return result


def off_tree_counts(n, dimension):
    off = ~tree_mask(n, dimension)
    result = {}
    for i, j in itertools.combinations(range(dimension), 2):
        result[i, j] = (off[..., i].astype(int)+np.roll(off[..., j], -1, axis=i)
                        +np.roll(off[..., i], -1, axis=j)+off[..., j])
        assert np.all((result[i, j] >= 1) & (result[i, j] <= 4))
    return result


def conditional_center(prediction, tree_values):
    h = tree_frame(tree_values)
    q = gauge(prediction, h)
    q[tree_mask(len(prediction), prediction.shape[-2])] = ONE
    return h, q


def conditional_mean(prediction, tree_values, a, alpha):
    _, center = conditional_center(prediction, tree_values)
    counts = off_tree_counts(len(prediction), prediction.shape[-2])
    mean = parameters(alpha)[0]
    return sum(float(np.sum(mean**counts[ij]*term))
               for ij, term in face_gains(center, a).items())


def transport_checks():
    rng = np.random.default_rng(2026111394)
    rows, matrices = [], []
    for dimension, n in [(2, 4), (2, 8), (4, 4), (4, 6), (4, 8)]:
        a = direction(n, dimension)
        base = lift(background(n)[0], dimension)
        mask = tree_mask(n, dimension)
        for mode in ['random', 'near_flux']:
            u = random_units(rng, base.shape[:-1]) if mode == 'random' else qmul(qexp(.02*rng.normal(size=base.shape[:-1]+(3,))), base)
            _, q = tree_coordinates(u)
            time = 1/(4*n)
            plus, minus = rooted_transport(u, a, time), rooted_transport(u, a, -time)
            recovered = rooted_transport(plus, a, time, inverse=True)
            inverse_error = float(np.max(np.linalg.norm(recovered-u, axis=-1)))
            wrong_inverse_error = float(np.max(np.linalg.norm(rooted_transport(plus, a, -time)-u, axis=-1)))
            direct_gain = gain_between(u, plus, minus)
            expected_gain = symmetric_gain(q, a)
            gain_error = abs(direct_gain-expected_gain)
            left, right = coordinate_rotations(a, time)
            _, actual_q = tree_coordinates(plus)
            coordinate_error = float(np.max(np.linalg.norm(actual_q-qmul(qmul(left, q), right), axis=-1)))
            assert np.array_equal(plus[mask], u[mask]) and np.array_equal(minus[mask], u[mask])
            assert inverse_error < 3e-12 and coordinate_error < 3e-12 and gain_error < 2e-8
            assert wrong_inverse_error > 1e-8
            rows.append(dict(dimension=dimension, period=n, field_type=mode, inverse_error=inverse_error,
                             opposite_parameter_is_not_inverse_error=wrong_inverse_error,
                             coordinate_error=coordinate_error, action_gain_identity_error=gain_error,
                             tree_links_exactly_unchanged=True))
        available = np.flatnonzero(~mask.reshape(-1))
        for edge in rng.choice(available, 4, replace=False):
            ll, rr = left.reshape(-1, 4)[edge], right.reshape(-1, 4)[edge]
            matrix = qmul(qmul(ll, np.eye(4)), rr).T
            error = float(np.max(abs(matrix.T@matrix-np.eye(4))))
            determinant = float(np.linalg.det(matrix))
            assert error < 3e-13 and abs(determinant-1) < 3e-13
            matrices.append(dict(dimension=dimension, period=n, orthogonality_error=error, determinant=determinant))
    return rows, matrices


def gauge_and_color_checks():
    rng = np.random.default_rng(2026111395)
    rows = []
    for dimension, n in [(2, 8), (4, 4), (4, 8)]:
        base = lift(background(n)[0], dimension)
        a = direction(n, dimension)
        for mode in ['random', 'near_flux']:
            u = random_units(rng, base.shape[:-1]) if mode == 'random' else qmul(qexp(.04*rng.normal(size=base.shape[:-1]+(3,))), base)
            gauges = random_units(rng, (n,)*dimension)
            root = gauges[(0,)*dimension]
            _, q = tree_coordinates(u)
            _, qg = tree_coordinates(gauge(u, gauges))
            for delta in [.02, .3]:
                c = random_units(rng, ())
                d = qmul(qexp(delta*np.array([.3, .4, .5])), c)
                ac = qmul(qmul(c, a), qinv(c))
                ad = qmul(qmul(d, a), qinv(d))
                changed_c = qmul(qinv(root), c)
                changed_a = qmul(qmul(changed_c, a), qinv(changed_c))
                equivariance_error = abs(symmetric_gain(qg, ac)-symmetric_gain(q, changed_a))
                difference = abs(symmetric_gain(q, ac)-symmetric_gain(q, ad))
                bound = 12*n*n*float(np.linalg.norm(c-d))
                assert equivariance_error < 3e-9 and difference <= bound+3e-12
                # Joint (prediction, observed tree) conditional means transform
                # by the same single root conjugation, including overwritten tree links.
                alpha = 16.
                left_mean = conditional_mean(gauge(base, gauges), gauge(u, gauges), ac, alpha)
                right_mean = conditional_mean(base, u, changed_a, alpha)
                mean_error = abs(left_mean-right_mean)
                assert mean_error < 3e-9
                rows.append(dict(dimension=dimension, period=n, field_type=mode,
                                 rooted_gain_gauge_error=equivariance_error,
                                 conditional_mean_gauge_error=mean_error,
                                 color_chord=float(np.linalg.norm(c-d)), color_gain_difference=difference,
                                 analytic_color_lipschitz_bound=bound))
    return rows


def conditional_face_checks():
    rng = np.random.default_rng(2026111396)
    n, dimension = 4, 4
    mask = tree_mask(n, dimension)
    counts = off_tree_counts(n, dimension)
    a = direction(n, dimension)
    plus, minus = rotations(a, 1/(4*n)), rotations(a, -1/(4*n))
    p = random_units(rng, (n,)*dimension+(dimension,))
    v = random_units(rng, p.shape[:-1])
    h, center = conditional_center(p, v)
    targets = {}
    for ij, values in counts.items():
        for count in range(1, 5):
            locations = np.argwhere(values == count)
            if count not in targets and len(locations):
                targets[count] = (ij, tuple(locations[0]))
    assert set(targets) == {1, 2, 3, 4}
    rows = []
    for alpha in [1., 8., 64.]:
        points, weights = second_moment_cubature(alpha)
        mean = parameters(alpha)[0]
        for count, (ij, x) in targets.items():
            i, j = ij
            tree_flags = np.array([mask[x+(i,)], np.roll(mask[..., j], -1, axis=i)[x],
                                   np.roll(mask[..., i], -1, axis=j)[x], mask[x+(j,)]])
            indices = np.array(list(itertools.product(range(12), repeat=count)))
            noise = np.broadcast_to(ONE, (len(indices), 4, 4)).copy()
            noise[:, ~tree_flags, :] = points[indices]
            mass = np.prod(weights[indices], axis=1)
            qq = face_links(center, i, j)[x]
            rp, rm = face_links(plus, i, j)[x], face_links(minus, i, j)[x]
            direct = gain(qmul(noise, qq), rp, rm)
            predicted = mean**count*float(gain(qq, rp, rm))
            error = abs(float(mass@direct)-predicted)
            assert error < 3e-15
            rows.append(dict(alpha=alpha, off_tree_noises=count, cubature_points=len(mass),
                             mean_identity_error=error, correct_mean=predicted,
                             incorrect_all_four_noise_mean=mean**4*float(gain(qq, rp, rm)),
                             exponential_integral_claimed_exact=False))
    return rows


def alignment_examples():
    # Deterministic tree values, each in the support of the original positive
    # noise density. They are NOT typical-tree or Wilson probability samples.
    rows = []
    for n in [8, 12, 16]:
        p = lift(background(n)[0], 4)
        a = direction(n, 4)
        mask = tree_mask(n, 4)
        for angle in [0., .1, .5, 1.]:
            v = p.copy()
            v[mask] = qexp(np.array([angle, 0., 0.]))
            for alpha in [4., 16., 64.]:
                mean = conditional_mean(p, v, a, alpha)
                naive = parameters(alpha)[0]**4*symmetric_gain(p, a)
                rows.append(dict(period=n, tree_link_angle=angle, alpha=alpha,
                                 actual_conditional_mean=mean, incorrect_fixed_frame_mean=naive,
                                 original_tree_probability_not_estimated=True))
    return rows


def scalar_budgets():
    assert (22/7)**3 < 32 and 96*24**3 == 1327104
    rows = []
    for n in [8, 64, 2048]:
        for gamma in [11/192, .1, 1.]:
            delta = gamma/(24*n*n)
            logarithm = math.log(1327104)+6*math.log(n)-3*math.log(gamma)
            for power in [1, 4]:
                beta = 2*(logarithm+power*math.log(n))/gamma
                assert abs(logarithm-beta*gamma/2+power*math.log(n)) < 1e-12
                rows.append(dict(period=n, gain_threshold=gamma, color_net_chord_radius=delta,
                                 log_net_cardinality_bound=logarithm, desired_inverse_volume_power=power,
                                 sufficient_beta=beta))
    return rows


def anchor_index(n, dimension):
    index = (1,)+(0,)*(dimension-1)+(1,)
    assert not tree_mask(n, dimension)[index]
    return index


def axis_section(axis):
    # Maps k to axis; the exceptional antipode uses i. This is a Borel
    # section. Averaging its full stabilizer removes dependence on the section.
    k = np.array([0., 0., 0., 1.])
    target = np.r_[0., axis]
    value = ONE-qmul(target, k)
    if np.linalg.norm(value) < 1e-12:
        value = np.array([0., 1., 0., 0.])
    else:
        value /= np.linalg.norm(value)
    assert np.linalg.norm(qmul(qmul(value, k), qinv(value))-target) < 3e-12
    return value


def anchor_phases(value, count=17, offset=0.):
    # This numerical branch checks noncentral anchors only. The analytic
    # definition uses full probability Haar on SU2 at the two central values.
    norm = np.linalg.norm(value[1:])
    assert norm > 1e-12
    section = axis_section(value[1:]/norm)
    angles = offset+2*math.pi*np.arange(count)/count
    circle = np.stack([np.cos(angles), np.zeros(count), np.zeros(count), np.sin(angles)], axis=-1)
    return qmul(section, circle)


def local_pair_gain(links, lp, rp, lm, rm, fixed):
    plus, minus = qmul(qmul(lp, links), rp), qmul(qmul(lm, links), rm)
    plus[..., fixed, :] = links[..., fixed, :]
    minus[..., fixed, :] = links[..., fixed, :]
    base = face_value(links)[..., 0]
    return .5*((face_value(plus)[..., 0]-base)+(face_value(minus)[..., 0]-base))


def anchored_face_average(q, a, count=17, offset=0.):
    n, dimension = len(q), q.shape[-2]
    anchor = anchor_index(n, dimension)
    fixed = np.zeros((n,)*dimension+(dimension,), dtype=bool)
    fixed[anchor] = True
    lp, rp = coordinate_rotations(a, 1/(4*n))
    lm, rm = coordinate_rotations(a, -1/(4*n))
    result = {ij: np.zeros((n,)*dimension) for ij in itertools.combinations(range(dimension), 2)}
    for c in anchor_phases(q[anchor], count, offset):
        conj = lambda field: qmul(qmul(c, field), qinv(c))
        llp, rrp, llm, rrm = [conj(field) for field in [lp, rp, lm, rm]]
        plus, minus = qmul(qmul(llp, q), rrp), qmul(qmul(llm, q), rrm)
        plus[anchor], minus[anchor] = q[anchor], q[anchor]
        for ij in result:
            base = face_value(face_links(q, *ij))[..., 0]
            result[ij] += (.5*((face_value(face_links(plus, *ij))[..., 0]-base)
                               +(face_value(face_links(minus, *ij))[..., 0]-base)))/count
    return result


def anchored_transport_checks():
    rng = np.random.default_rng(2026111397)
    rows, phase_rows = [], []
    for dimension, n in [(2, 8), (4, 4), (4, 8)]:
        a = direction(n, dimension)
        base = lift(background(n)[0], dimension)
        u = qmul(qexp(.08*rng.normal(size=base.shape[:-1]+(3,))), base)
        h, q = tree_coordinates(u)
        anchor = anchor_index(n, dimension)
        mask = tree_mask(n, dimension)
        for c in anchor_phases(q[anchor], 4):
            ac = qmul(qmul(c, a), qinv(c))
            lp, rp = coordinate_rotations(ac, 1/(4*n))
            changed = qmul(qmul(lp, q), rp)
            chord = float(np.linalg.norm(changed[anchor]-q[anchor]))
            changed[anchor] = q[anchor]
            back = qmul(qmul(qinv(lp), changed), qinv(rp))
            back[anchor] = q[anchor]
            inverse_error = float(np.max(np.linalg.norm(back-q, axis=-1)))
            original_changed = gauge(changed, qinv(h))
            original_changed[mask] = u[mask]
            original_changed[anchor] = u[anchor]
            assert inverse_error < 3e-12 and chord <= 1/n+3e-14
            assert np.array_equal(original_changed[mask], u[mask])
            assert np.array_equal(original_changed[anchor], u[anchor])
            rows.append(dict(dimension=dimension, period=n, inverse_error=inverse_error,
                             unanchored_motion_chord=chord, uniform_motion_bound=1/n,
                             original_tree_and_anchor_preserved=True))
        gauges = random_units(rng, (n,)*dimension)
        _, qg = tree_coordinates(gauge(u, gauges))
        sums = []
        for count, offset in [(17, 0.), (32, .123)]:
            sums.append(sum(float(v.sum()) for v in anchored_face_average(q, a, count, offset).values()))
        gauged = sum(float(v.sum()) for v in anchored_face_average(qg, a).values())
        error, equivariance_error = abs(sums[0]-sums[1]), abs(sums[0]-gauged)
        assert error < 3e-11 and equivariance_error < 3e-10
        phase_rows.append(dict(dimension=dimension, period=n, phase_integral_error=error,
                               full_local_gauge_invariance_error=equivariance_error,
                               phase_quadrature_exact_for_face_polynomials=True,
                               phase_quadrature_not_claimed_exact_for_exponentials=True))
    return rows, phase_rows


def anchored_local_checks():
    rng = np.random.default_rng(2026111398)
    n, dimension = 8, 4
    a = direction(n, dimension)
    p = lift(background(n)[0], dimension)
    observed = qmul(qexp(.1*rng.normal(size=p.shape[:-1]+(3,))), p)
    _, observed_q = tree_coordinates(observed)
    _, center = conditional_center(p, observed)
    anchor = anchor_index(n, dimension)
    center[anchor] = observed_q[anchor]
    fixed = tree_mask(n, dimension)
    fixed[anchor] = True
    marked = np.zeros_like(fixed)
    marked[anchor] = True
    c = anchor_phases(center[anchor], 1, .34)[0]
    ac = qmul(qmul(c, a), qinv(c))
    lp, rp = coordinate_rotations(ac, 1/(4*n))
    lm, rm = coordinate_rotations(ac, -1/(4*n))
    cases = {}
    for i, j in itertools.combinations(range(dimension), 2):
        flags = np.stack([fixed[..., i], np.roll(fixed[..., j], -1, axis=i),
                          np.roll(fixed[..., i], -1, axis=j), fixed[..., j]], axis=-1)
        anchor_flags = np.stack([marked[..., i], np.roll(marked[..., j], -1, axis=i),
                                 np.roll(marked[..., i], -1, axis=j), marked[..., j]], axis=-1)
        counts = (~flags).sum(axis=-1)
        for count in range(5):
            locations = np.argwhere(counts == count)
            if count not in cases and len(locations):
                x = tuple(locations[0])
                cases[count] = ((i,j),x,flags[x],anchor_flags[x])
    assert set(cases) == set(range(5))
    rows = []
    for alpha in [1., 16., 64.]:
        points, weights = second_moment_cubature(alpha)
        mean = parameters(alpha)[0]
        for count, (ij, x, flags, anchor_flags) in cases.items():
            qq = face_links(center, *ij)[x]
            factors = [face_links(f, *ij)[x] for f in [lp,rp,lm,rm]]
            indices = np.array(list(itertools.product(range(12), repeat=count)), dtype=int).reshape(-1,count) if count else np.empty((1,0),dtype=int)
            noise = np.broadcast_to(ONE, (len(indices),4,4)).copy()
            noise[:,~flags,:] = points[indices]
            mass = np.prod(weights[indices],axis=1)
            direct = local_pair_gain(qmul(noise,qq),*factors,anchor_flags)
            expected = mean**count*float(local_pair_gain(qq,*factors,anchor_flags))
            error = abs(float(mass@direct)-expected)
            assert error < 3e-15
            coefficient = None
            if count:
                edge = int(np.flatnonzero(~flags)[0])
                variations = np.broadcast_to(qq,(4,4,4)).copy()
                variations[:,edge,:] = np.eye(4)
                coefficient = float(np.linalg.norm(local_pair_gain(variations,*factors,anchor_flags)))
                coefficient_bound = (18 if anchor_flags.any() else 8)/(4*n)**2
                assert coefficient <= coefficient_bound+3e-15
            rows.append(dict(alpha=alpha, remaining_free_noises=count, anchor_in_face=bool(anchor_flags.any()),
                             cubature_points=len(indices), mean_identity_error=error,
                             free_link_coefficient_norm=coefficient,
                             fixed_tree_and_anchor_noises_not_reintegrated=True))
    return rows


def anchor_scalar_budgets():
    rows = []
    for n in [128,256,2048]:
        retained_gain = 11/96-6/n
        proxy = 36+585/(4*n**4)
        assert retained_gain >= 11/192 and proxy <= 37
        for alpha,beta in [(16.,4.),(128.,32.),(math.log(n)*100,math.log(n))]:
            rows.append(dict(period=n, alpha=alpha, beta=beta,
                             full_flux_orbit_gain_lower_bound=retained_gain,
                             conditional_noise_proxy_times_alpha_over_A=proxy,
                             uniform_anchor_residual_surcharge=(alpha+6*beta)/n,
                             probability_bound_has_no_orientation_cover_factor=True))
    return rows


def anchored_alignment_examples():
    n, dimension = 8, 4
    p = lift(background(n)[0], dimension)
    a = direction(n, dimension)
    anchor = anchor_index(n, dimension)
    fixed = tree_mask(n, dimension)
    tree = fixed.copy()
    fixed[anchor] = True
    counts = {}
    for i,j in itertools.combinations(range(dimension),2):
        counts[i,j] = ((~fixed[...,i]).astype(int)+np.roll(~fixed[...,j],-1,axis=i)
                        +np.roll(~fixed[...,i],-1,axis=j)+(~fixed[...,j]))
    rows = []
    for angle in [0., .1, .5]:
        observed = p.copy()
        observed[tree] = qexp(np.array([angle,0.,0.]))
        _, oq = tree_coordinates(observed)
        _, center = conditional_center(p,observed)
        center[anchor] = oq[anchor]
        terms = anchored_face_average(center,a)
        for alpha in [16.,64.]:
            mean = parameters(alpha)[0]
            actual = sum(float(np.sum(mean**counts[ij]*value)) for ij,value in terms.items())
            rows.append(dict(period=n, tree_link_angle=angle, alpha=alpha,
                             anchor_conditioned_phase_averaged_mean=actual,
                             tree_and_anchor_probability_not_estimated=True))
    return rows


def main():
    transports, matrices = transport_checks()
    anchored, phase_average = anchored_transport_checks()
    record = dict(status='rooted_symmetric_escape_checks_passed', transports=transports,
                  conditional_rotations=matrices, gauge_and_color=gauge_and_color_checks(),
                  conditional_face_means=conditional_face_checks(), tree_alignment_examples=alignment_examples(),
                  scalar_probability_budgets=scalar_budgets(),
                  anchored_transports=anchored, anchor_phase_average=phase_average,
                  anchored_local_noise=anchored_local_checks(), anchor_scalar_budgets=anchor_scalar_budgets(),
                  anchored_alignment_examples=anchored_alignment_examples(),
                  original_haar_preserving_rooted_pair_analytic=True,
                  full_local_gauge_invariant_escape_event_analytic=True,
                  bare_wilson_gauge_invariant_event_bound='min(1,1327104*N^6*gamma^-3*exp(-beta*gamma/2))',
                  conditional_off_tree_noise_mgf_analytic='E(exp(lambda*(G-mu))|X,V_tree)<=exp(18*A*lambda^2/alpha)',
                  exact_conditional_mean_analytic='sum_faces A^(number_of_off_tree_edges)*G_face(Qhat)',
                  actual_input_tag_and_tree_probability_reduction_analytic=True,
                  anchor_phase_averaged_event_gauge_invariant_analytic=True,
                  anchor_event_contains_full_flux_orbit_for_N_at_least_128_analytic=True,
                  anchored_bare_wilson_bound_without_color_entropy='exp(-beta*gamma)',
                  anchored_conditional_noise_mgf_analytic='exp(37*A*lambda^2/(2*alpha))',
                  uniform_anchor_residual_surcharge_analytic='(alpha+6*beta)/N',
                  phase_averaged_physical_posterior_curvature_target_analytic=True,
                  selected_history_gauge_invariance_source_reviewed=True,
                  original_tree_mean_typically_positive_proved=False,
                  evolved_rooted_symmetric_residual_cost_bounded=False,
                  selected_predictor_instability_probability_bounded=False,
                  typical_noise_about_full_flux_gauge_orbit_controlled=False,
                  new_statements_lean_verified=False, full_wilson_measure_sampled=False, mass_gap_proved=False)
    local = ['scripts/probe_yang_mills_rooted_escape.py', 'scripts/probe_yang_mills_symmetric_escape.py',
             'data/yang_mills_symmetric_escape_diagnostic.json', 'scripts/probe_yang_mills_flux_orbit.py',
             'data/yang_mills_flux_orbit_diagnostic.json', 'scripts/probe_yang_mills_flux_instability.py',
             'scripts/probe_yang_mills_covariant_noise.py', 'scripts/probe_yang_mills_linearized_blocking.py']
    upstream = ['YM/RG/Block.lean', 'YM/Branch/Covariant.lean', 'YM/Wilson/Law.lean', 'YM/Wilson/Symmetry.lean',
                'YM/Next/MULTISOURCE/GradeHelp.lean', 'YM/Lattice/Scale.lean', 'YM/RG/History.lean']
    sha = lambda p: hashlib.sha256(p.read_bytes()).hexdigest()
    record['source_sha256'] = {p: sha(ROOT/p) for p in local}
    record['upstream_source_sha256'] = {p: sha(PIN/p) for p in upstream}
    (ROOT/'data/yang_mills_rooted_escape_diagnostic.json').write_text(json.dumps(record, indent=2)+'\n')
    groups = ['transports','conditional_rotations','gauge_and_color','conditional_face_means',
              'tree_alignment_examples','scalar_probability_budgets','anchored_transports',
              'anchor_phase_average','anchored_local_noise','anchor_scalar_budgets']
    groups.append('anchored_alignment_examples')
    print(json.dumps(dict(status=record['status'],cases={k:len(record[k]) for k in groups},
                          maximum_gain_identity_error=max(r['action_gain_identity_error'] for r in transports),
                          negative_tree_mean_examples=sum(r['actual_conditional_mean'] < 0 for r in record['tree_alignment_examples']),
                          mass_gap_proved=False)))


if __name__ == '__main__':
    main()
