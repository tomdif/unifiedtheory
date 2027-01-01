#!/usr/bin/env python3
"""Audit exact original-SU2-noise transport costs and mixture reductions.

Sphere quadrature checks likelihood moments, not Wilson Monte Carlo. The
all-volume transport and source-law statements are analytic arguments in
the integration README. In particular component entropy lower bounds are
not asserted for the marginal evolved law.
"""
from __future__ import annotations

from fractions import Fraction
import hashlib
import json
import math
from pathlib import Path

import numpy as np
from scipy.integrate import quad
from scipy.special import ive, logsumexp

from probe_yang_mills_flux_instability import wide_direction
from probe_yang_mills_flux_orbit import template, tree_frame, tree_mask, transport, random_units
from probe_yang_mills_linearized_blocking import qexp, qinv, qmul

ROOT = Path(__file__).resolve().parents[1]
PIN = ROOT/'tmp/ym-20261028-upstream/submissions/openai-20261028/submission'
ONE = np.array([1., 0., 0., 0.])


def log_h(alpha):
    if alpha == 0:
        return 0.
    return alpha+math.log(2*float(ive(1, alpha))/alpha)


def log_h_ratio(alpha, radius):
    r = np.asarray(radius, dtype=float)
    result = np.full_like(r, -log_h(alpha))
    positive = r > 0
    rp = r[positive]
    result[positive] = alpha*(rp-1)+np.log(ive(1, alpha*rp)/ive(1, alpha))-np.log(rp)
    return result


def likelihood_moment(alpha, order, chord_squared):
    radius = np.sqrt(np.maximum(0., 1+order*(order-1)*np.asarray(chord_squared)))
    return log_h_ratio(alpha, radius)


def mean_real(alpha):
    return float(ive(2, alpha)/ive(1, alpha))


def disk_quadrature():
    # The (q0,q1) marginal of probability Haar on S^3 is uniform on the disk.
    nodes, weights = np.polynomial.legendre.leggauss(128)
    radii = np.sqrt((nodes+1)/2)
    angle = 2*math.pi*np.arange(512)/512
    points = np.stack([radii[:, None]*np.cos(angle), radii[:, None]*np.sin(angle)], axis=-1).reshape(-1, 2)
    mass = np.broadcast_to(weights[:, None]/(2*512), (128, 512)).reshape(-1)
    assert abs(mass.sum()-1) < 2e-15
    return points, np.log(mass)


def one_link_checks(points, log_mass):
    rows = []
    for alpha in [.1, 1., 4., 16., 64.]:
        original = alpha*points[:, 0]-log_h(alpha)
        for angle in [0., .1, .7, 1.7, math.pi]:
            center = np.array([math.cos(angle), math.sin(angle)])
            changed = alpha*(points@center)-log_h(alpha)
            chord_squared = 4*math.sin(angle/2)**2
            exact_kl = alpha*mean_real(alpha)*chord_squared/2
            direct_kl = float(np.sum(np.exp(log_mass+changed)*(changed-original)))
            assert abs(direct_kl-exact_kl) < 3e-10
            moments = []
            for order in [.5, 1.5, 2., 4.]:
                direct = float(logsumexp(log_mass+order*changed+(1-order)*original))
                exact = float(likelihood_moment(alpha, order, chord_squared))
                assert abs(direct-exact) < 3e-10
                if order > 1:
                    assert exact <= alpha*order*(order-1)*chord_squared/2+3e-12
                moments.append(dict(order=order, direct_log_moment=direct, exact_log_moment=exact,
                                    quadrature_error=abs(direct-exact)))
            rows.append(dict(alpha=alpha, angle=angle, chord_squared=chord_squared,
                             exact_kl=exact_kl, kl_quadrature_error=abs(direct_kl-exact_kl), moments=moments))
    return rows


def mixture_checks(points, log_mass):
    rows = []
    for alpha in [.5, 2., 8., 32.]:
        for symmetric in [False, True]:
            angles = np.arange(4)*math.pi/2 if symmetric else np.array([0., .7, -1.1])
            weights = np.ones(4)/4 if symmetric else np.array([.2, .3, .5])
            rotation = math.pi/2 if symmetric else .8
            centers = np.stack([np.cos(angles), np.sin(angles)], axis=-1)
            rotated = np.stack([np.cos(angles-rotation), np.sin(angles-rotation)], axis=-1)
            p = alpha*(points@centers.T)-log_h(alpha)
            pr = alpha*(points@rotated.T)-log_h(alpha)
            joint = p+np.log(weights)
            joint_r = pr+np.log(weights)
            f = logsumexp(joint, axis=1)
            fr = logsumexp(joint_r, axis=1)
            posterior = joint-f[:, None]
            posterior_r = joint_r-fr[:, None]
            weighted = np.exp(log_mass+fr)
            marginal_kl = float(weighted@(fr-f))
            posterior_kl = np.sum(np.exp(posterior_r)*(posterior_r-posterior), axis=1)
            posterior_cost = float(weighted@posterior_kl)
            component = alpha*mean_real(alpha)*2*math.sin(rotation/2)**2
            assert abs(marginal_kl+posterior_cost-component) < 3e-10
            assert marginal_kl >= -3e-12 and marginal_kl <= component+3e-10
            if symmetric:
                assert abs(marginal_kl) < 3e-12
            renyi = []
            for order in [1.5, 2.]:
                actual = float(logsumexp(log_mass+order*fr+(1-order)*f))/(order-1)
                ceiling = float(likelihood_moment(alpha, order, 4*math.sin(rotation/2)**2))/(order-1)
                assert actual <= ceiling+3e-10
                renyi.append(dict(order=order, marginal_divergence=actual, component_ceiling=ceiling))
            rows.append(dict(alpha=alpha, exact_finite_center_symmetry=symmetric,
                             component_kl=component, marginal_kl=marginal_kl,
                             posterior_kl_cost=posterior_cost,
                             chain_rule_error=abs(marginal_kl+posterior_cost-component), renyi=renyi,
                             center_law_claimed_to_be_selected_predictor_distribution=False))
    return rows


def joint_source_checks(points, log_mass):
    rng = np.random.default_rng(2026111381)
    rows = []
    for alpha in [1., 4., 16.]:
        for _ in range(3):
            angles = rng.uniform(-math.pi, math.pi, size=(2, 3))
            weights = rng.uniform(.1, 1, size=(2, 3))
            weights /= weights.sum(axis=1)[:, None]
            centers = np.stack([np.cos(angles), np.sin(angles)], axis=-1)
            p0 = alpha*(points@centers[0].T)-log_h(alpha)
            p1 = alpha*(points@centers[1].T)-log_h(alpha)
            f0 = logsumexp(p0+np.log(weights[0]), axis=1)
            f1 = logsumexp(p1+np.log(weights[1]), axis=1)
            chord_squared = np.sum((centers[1]-centers[0])**2, axis=-1)
            source = float(weights[1]@np.log(weights[1]/weights[0]))
            mismatch = alpha*mean_real(alpha)*float(weights[1]@chord_squared)/2
            direct_joint = float(np.sum(np.exp(log_mass[:, None]+p1)*weights[1]
                                        *(np.log(weights[1]/weights[0])+p1-p0)))
            marginal = float(np.exp(log_mass+f1)@(f1-f0))
            assert abs(direct_joint-source-mismatch) < 3e-10
            assert marginal <= source+mismatch+3e-10
            order = 2.
            exact_log_moment = float(logsumexp(np.log(weights[0])+order*np.log(weights[1]/weights[0])
                                               +likelihood_moment(alpha, order, chord_squared)))
            actual_log_moment = float(logsumexp(log_mass+order*f1+(1-order)*f0))
            assert actual_log_moment <= exact_log_moment+3e-10
            rows.append(dict(alpha=alpha, source_kl=source, mean_center_mismatch_cost=mismatch,
                             marginal_kl=marginal, joint_kl_error=abs(direct_joint-source-mismatch),
                             marginal_renyi2=actual_log_moment, joint_renyi2_ceiling=exact_log_moment))
    return rows


def tree_ratio_checks():
    rng = np.random.default_rng(2026111382)
    rows = []
    for dimension, n in [(2, 4), (2, 8), (4, 4), (4, 8)]:
        _, _, multiplier = template(n, dimension)
        mask = tree_mask(n, dimension)
        for alpha in [1., 16.]:
            shape = (n,)*dimension+(dimension,)
            center = random_units(rng, shape)
            value = random_units(rng, shape)
            h = tree_frame(value)
            rotations = qmul(qmul(qinv(h)[..., None, :], multiplier), h[..., None, :])
            rotated_center = qmul(qinv(rotations), center)
            moved = transport(value, multiplier)
            direct = alpha*float(np.sum((moved-value)*center))
            conditional = alpha*float(np.sum(value*(rotated_center-center)))
            assert abs(direct-conditional) < 2e-10
            squared = np.sum((rotated_center-center)**2, axis=-1)
            expected = np.sum((multiplier-ONE)**2, axis=-1)
            chord_error = float(np.max(abs(squared-expected)))
            assert chord_error < 2e-13 and np.array_equal(moved[mask], value[mask])
            rows.append(dict(dimension=dimension, period=n, alpha=alpha,
                             log_likelihood_ratio_identity_error=abs(direct-conditional),
                             conditional_center_chord_error=chord_error, original_tree_links_unchanged=True))
    return rows


def volume_cost_checks():
    rows = []
    for n in [8, 16, 32, 64, 128]:
        _, _, multiplier = template(n)
        squared = np.sum((multiplier-ONE)**2, axis=-1)
        b2 = float(n*n*squared.sum())
        seam = np.sqrt(squared[n-1, :n//32+1, 0])
        assert float(seam.min()) >= 1/8
        assert np.linalg.norm(multiplier[n-1, 0, 0]-np.array([math.cos(.25), 0., math.sin(.25), 0.])) < 3e-13
        assert n**3/2048 <= b2 <= 42*n**3
        a = wide_direction(n)
        physical = qexp(np.stack([a.real, a.imag, np.zeros_like(a.real)], axis=-1)/(4*n))
        physical_b2 = float(n*n*np.sum((physical-ONE)**2))
        assert n*n/(4*math.pi**2) <= physical_b2 <= n*n/16+1e-11
        costs = []
        for alpha in [1., 16., 128.]:
            kl = alpha*mean_real(alpha)*b2/2
            assert alpha*mean_real(alpha)*n**3/4096 <= kl <= 21*alpha*mean_real(alpha)*n**3
            renyi2 = float(n*n*np.sum(likelihood_moment(alpha, 2., squared)))
            assert renyi2 <= alpha*b2+1e-8
            costs.append(dict(alpha=alpha, exact_component_kl=kl, exact_component_renyi2=renyi2))
        rows.append(dict(period=n, tree_map_squared_chord_sum=b2, tree_sum_over_N_cubed=b2/n**3,
                         minimum_selected_seam_chord=float(seam.min()),
                         physical_escape_squared_chord_sum=physical_b2,
                         physical_sum_over_N_squared=physical_b2/n**2, costs=costs,
                         component_lower_bound_claimed_for_marginal_evolved_law=False))
    return rows


def noise_tail_checks():
    rows = []
    for alpha in [1., 4., 16., 128.]:
        log_z = log_h(alpha)-alpha
        for radius in [.1, .4, 1.]:
            lower = 2*math.asin(radius/2)
            integrand = lambda angle: (2/math.pi)*math.sin(angle)**2*math.exp(-alpha*(1-math.cos(angle))-log_z)
            direct = quad(integrand, lower, math.pi, epsabs=2e-13, epsrel=2e-12)[0]
            bound = min(1., 2**1.5*math.exp(-alpha*radius*radius/4))
            assert direct <= bound+2e-12
            rows.append(dict(alpha=alpha, chord_radius=radius, integrated_one_link_tail=direct,
                             exponential_tail_bound=bound))
    return rows


def thin_orbit_volume_checks():
    c = 8*math.exp(-.5)/(3*math.pi**3)
    assert c > 1/64 and Fraction(22, 7)**2 < 12
    rows = []
    for alpha in [.1, 1., 16., 128.]:
        log_z = log_h(alpha)-alpha
        for radius in [.01, .1, .5]:
            angle = 2*math.asin(radius/2)
            volume = quad(lambda t: (2/math.pi)*math.sin(t)**2, 0, angle,
                          epsabs=1e-15, epsrel=2e-12)[0]
            probability = quad(lambda t: (2/math.pi)*math.sin(t)**2
                                *math.exp(-alpha*(1-math.cos(t))-log_z),
                                0, angle, epsabs=1e-15, epsrel=2e-12)[0]
            assert volume <= radius**3
            upper = min(1., volume*math.exp(-log_z))
            assert probability <= upper+2e-13
            rows.append(dict(alpha=alpha, chord_radius=radius, haar_cap_volume=volume,
                             centered_noise_cap_probability=probability, density_volume_bound=upper))
    scalars = []
    for n in [8, 64, 2048]:
        for alpha in [.1, 16., float(n**6), float(2**40*n**8)]:
            independent_links = 3*n**4+1
            log_density_bound = alpha if alpha < 1 else -math.log(c)+1.5*math.log(alpha)
            log_ball_factor = log_density_bound-42*math.log(2)-9*math.log(n)
            log_upper = min(0., 34*math.log(2)+6*math.log(n)+independent_links*log_ball_factor)
            if alpha <= n**6:
                assert log_upper <= -n**4
            scalars.append(dict(period=n, alpha=alpha, off_tree_link_count=independent_links,
                                log_orbit_probability_upper_bound=log_upper,
                                alpha_at_most_period_to_sixth=alpha <= n**6))
    return dict(haar_ball_bound='v(epsilon)<=epsilon^3', z_lower_constant=c,
                exact_rooted_tube_bound='min(1,2^34*N^6*(v(2^-14*N^-3)/z(alpha))^(3*N^4+1))',
                uniform_regime='even N>=8 and 0<alpha<=N^6',
                uniform_regime_probability_bound='exp(-N^4)', cap_checks=rows, scalar_checks=scalars)


def selected_calendar_budgets():
    # Scalar checks of the sufficient bound. A finite list is not a check of
    # Gentle or Selected; their quantified implication is proved in the README.
    rows = []
    for penalty, bar, slope in [(1., 10., .1), (128., 1e6, .2), (1e8, 1e16, 3.)]:
        c0, c1 = 2*penalty*bar, 4*penalty*abs(slope)
        threshold = max(1., ((c0+c1)/4096)**.2)
        denominator = max(3, math.ceil(2*threshold))
        for period in [4, 40, 400]:
            for log_block_ratio in [.1, 1.]:
                log_d = math.log(denominator)
                log_l = log_block_ratio*log_d
                alpha_upper = 2*penalty*(bar+abs(slope)*(log_d+log_l))
                coarse_side = period*denominator
                assert alpha_upper <= c0+c1*log_d+1e-12*alpha_upper
                assert alpha_upper <= coarse_side**6
                rows.append(dict(penalty=penalty, bar=bar, slope=slope, denominator=denominator,
                                 period=period, log_block_over_log_denominator=log_block_ratio,
                                 fine_alpha_upper=alpha_upper, coarse_side=coarse_side,
                                 sufficient_denominator_threshold=threshold))
    return dict(cases=rows, implication='Selected and Gentle imply eventually 0<alpha<=side(m,p)^6, uniformly in p and H>m',
                selected_history_existence_established=False, all_levels_bound_claimed=False)


def rational_and_source_budgets():
    sine_lower = Fraction(383, 1536)
    error = (Fraction(22, 7)+Fraction(1, 2))/32+Fraction(22, 7)**2/(8*32**2)
    assert sine_lower-error > Fraction(1, 8)
    rows = []
    for n in [8, 64, 2048]:
        radius = 1/(2**18*n**4)
        delta = .5
        logarithm = math.log(4)+4*math.log(n)+1.5*math.log(2)-math.log(delta)
        alpha = 4*logarithm/radius**2
        log_tail = math.log(4)+4*math.log(n)+1.5*math.log(2)-alpha*radius**2/4
        assert abs(log_tail-math.log(delta)) < 3e-13
        rows.append(dict(coarse_period=n, orbit_tube_radius=radius,
                         alpha_sufficient_for_centered_output_mass_at_least_half=alpha,
                         alpha_sufficient_for_smooth_source_centers_within_half_radius=4*alpha,
                         log_union_noise_tail=log_tail,
                         original_predictor_branch_cutoffs_evaluated=False))
    return dict(seam_reference_chord_lower_bound=str(sine_lower),
                seam_variation_upper_bound=str(error), seam_chord_lower_bound='1/8',
                tree_map_B2_lower_bound='N^3/2048', tree_map_B2_upper_bound='42*N^3',
                component_KL_lower_bound='alpha*A(alpha)*N^3/4096',
                max_noise_tail='min(1,4*N^4*2^(3/2)*exp(-alpha*s^2/4))', rows=rows)


def main():
    points, log_mass = disk_quadrature()
    record = dict(status='original_noise_transport_checks_passed',
                  one_link_moments=one_link_checks(points, log_mass),
                  mixture_posterior_reductions=mixture_checks(points, log_mass),
                  coupled_source_center_costs=joint_source_checks(points, log_mass),
                  tree_conditional_ratios=tree_ratio_checks(), volume_transport_costs=volume_cost_checks(),
                  one_link_noise_tails=noise_tail_checks(), thin_orbit_noise_volumes=thin_orbit_volume_checks(),
                  selected_calendar_scalar_budgets=selected_calendar_budgets(),
                  scalar_budgets=rational_and_source_budgets(),
                  original_noise_tree_transport_moments_exact_analytic=True,
                  marginal_transport_divergences_bounded_above_analytic=True,
                  posterior_entropy_subtraction_identity_analytic=True,
                  conditional_component_tree_cost_grows_like_alpha_A_times_N_cubed_analytic=True,
                  predictor_band_noise_sandwich_analytic=True,
                  actual_output_thin_flux_orbit_probability_bound_analytic=True,
                  thin_orbit_volume_regime_eventually_follows_from_selected_history_analytic=True,
                  selected_history_constructed=False, all_levels_calendar_regime_verified=False,
                  unrestricted_input_law_and_coupling_wilson_orbit_suppression_refuted_analytic=True,
                  counterexample_applies_to_selected_wilson_evolving_family=False,
                  actual_input_and_tag_transport_costs_bounded=False,
                  actual_evolved_residual_density_cost_bounded=False,
                  new_statements_lean_verified=False, full_wilson_measure_sampled=False, mass_gap_proved=False)
    local = ['scripts/probe_yang_mills_noise_transport.py',
             'scripts/probe_yang_mills_flux_orbit.py', 'data/yang_mills_flux_orbit_diagnostic.json',
             'scripts/probe_yang_mills_flux_instability.py', 'scripts/probe_yang_mills_linearized_blocking.py',
             'scripts/probe_yang_mills_covariant_noise.py', 'external/yang_mills/SU2QuaternionBridge.lean']
    upstream = ['YM/RG/Block.lean', 'YM/RG/Patch.lean', 'YM/RG/Measurable.lean',
                'YM/Branch/Transport.lean', 'YM/Branch/Predict.lean', 'YM/Wilson/Law.lean',
                'YM/Lattice/Scale.lean', 'YM/RG/History.lean']
    sha = lambda p: hashlib.sha256(p.read_bytes()).hexdigest()
    record['source_sha256'] = {p: sha(ROOT/p) for p in local}
    record['upstream_source_sha256'] = {p: sha(PIN/p) for p in upstream}
    (ROOT/'data/yang_mills_noise_transport_diagnostic.json').write_text(json.dumps(record, indent=2)+'\n')
    groups = ['one_link_moments', 'mixture_posterior_reductions', 'coupled_source_center_costs',
              'tree_conditional_ratios', 'volume_transport_costs', 'one_link_noise_tails']
    print(json.dumps(dict(status=record['status'], cases={k: len(record[k]) for k in groups},
                          noise_cap_cases=len(record['thin_orbit_noise_volumes']['cap_checks']),
                          noise_volume_budget_cases=len(record['thin_orbit_noise_volumes']['scalar_checks']),
                          calendar_scalar_cases=len(record['selected_calendar_scalar_budgets']['cases']),
                          scalar_source_cases=len(record['scalar_budgets']['rows']), mass_gap_proved=False)))


if __name__ == '__main__':
    main()
