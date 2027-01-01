#!/usr/bin/env python3
"""Check information limits for local axes in the original noisy flux family.

Universal bounds are analytic proofs in the integration README. Quadrature
checks the original central SU2 convolution; it is not Wilson sampling or a
construction of the selected evolving law. No learned/prior oracle axis is
provided to the local estimator in the stated information bounds.
"""
from __future__ import annotations

import hashlib
import itertools
import json
import math
from pathlib import Path

import numpy as np
from scipy.optimize import brentq
from scipy.special import ive, logsumexp

from probe_yang_mills_flux_prediction import circle
from probe_yang_mills_linearized_blocking import qinv, qmul
from probe_yang_mills_localized_fiber import sphere_rule
from probe_yang_mills_noise_transport import log_h, mean_real

ROOT = Path(__file__).resolve().parents[1]
PIN = ROOT/'tmp/ym-20261028-upstream/submissions/openai-20261028/submission'


def box_constant(radius):
    return radius**2*(radius+1)*(2*radius+1)**3/3


def patch_checks():
    geometry, budgets = [], []
    for radius in [1,2,4,6]:
        sites = np.array(list(itertools.product(range(-radius,radius+1),repeat=4)))
        sources, axes = [], []
        for axis in range(4):
            subset = sites[sites[:,axis] < radius]
            sources.append(subset)
            axes.append(np.full(len(subset),axis,dtype=int))
        sources, axes = np.concatenate(sources), np.concatenate(axes)
        targets = sources+np.eye(4,dtype=int)[axes]
        assert len(sources) == 8*radius*(2*radius+1)**3
        for n in [16,64,256]:
            assert 2*radius+1 < n
            theta = 2*math.pi/n**2
            periodic_units = np.where(axes==1,sources[:,0] % n,
                                      np.where((axes==0)&(sources[:,0] % n==n-1),
                                               -n*(sources[:,1] % n),0))

            def gauge_angle(x):
                return theta*(x[:,0]*x[:,1]/2-n*(x[:,0]//n)*x[:,1])

            transformed = qmul(qmul(circle(gauge_angle(sources)),circle(theta*periodic_units)),
                               qinv(circle(gauge_angle(targets))))
            symmetric_angle = theta/2*np.where(axes==0,-sources[:,1],np.where(axes==1,sources[:,0],0))
            gauge_error = float(np.max(np.linalg.norm(transformed-circle(symmetric_angle),axis=-1)))
            assert gauge_error < 2e-12
            squared_sum = float(np.sum(4*np.sin(symmetric_angle/2)**2))
            scalar_sum = 16*radius*(2*radius+1)**2*float(np.sum(np.sin(theta*np.arange(-radius,radius+1)/4)**2))
            constant = box_constant(radius)
            assert abs(squared_sum-scalar_sum) < 1e-12*max(1.,squared_sum)
            assert squared_sum <= theta**2*constant+1e-14
            assert constant <= 18*radius**6
            geometry.append(dict(radius=radius,period=n,internal_positive_edges=len(sources),
                                 local_based_gauge_error=gauge_error,exact_squared_center_chord_sum=squared_sum,
                                 independently_counted_sum=scalar_sum,quadratic_coefficient=constant))
            for alpha in [4.,16.,64.]:
                kl = alpha*mean_real(alpha)*squared_sum/2
                kl_bound = alpha*mean_real(alpha)*theta**2*constant/2
                epsilon = min(1.,math.sqrt(kl/2))
                coarse = min(1.,3*math.sqrt(2)*math.pi*math.sqrt(alpha)*radius**3/n**2)
                assert kl <= kl_bound+1e-12 and epsilon <= coarse+1e-13
                budgets.append(dict(radius=radius,period=n,alpha=alpha,exact_product_noise_kl=kl,
                                    analytic_quadratic_kl_ceiling=kl_bound,
                                    local_axis_total_variation_ceiling=epsilon,
                                    simpler_total_variation_ceiling=coarse,
                                    squared_axis_alignment_ceiling=min(1.,1/3+epsilon)))
    return geometry,budgets


def central_coefficients(alpha, maximum):
    degrees = np.arange(maximum+1)
    return ive(degrees+1,alpha)/ive(1,alpha)


def character_values(value, maximum):
    previous = np.ones_like(value)
    yield previous
    if maximum == 0:
        return
    current = 2*value
    yield current
    for _ in range(2,maximum+1):
        following = 2*value*current-previous
        yield following
        previous,current = current,following


def four_noise_density(real_part, alpha, maximum):
    coefficients = central_coefficients(alpha,maximum)**4*np.arange(1,maximum+2)
    result = np.zeros_like(real_part)
    for coefficient,character in zip(coefficients,character_values(real_part,maximum)):
        result += coefficient*character
    return result


def log_series_tail_bound(alpha, maximum):
    # c_l=I_(l+1)/I_1 <= (alpha/2)^l/(l+1)!, directly from the positive
    # Bessel power series. For l>=maximum, c_(l+1)/c_l <= alpha/(2(l+2)).
    log_c = maximum*math.log(alpha/2)-math.lgamma(maximum+2)
    ratio = alpha/(2*(maximum+2))
    assert ratio < 1
    x = ratio**4
    polynomial = ((maximum+1)**2*x/(1-x)+2*(maximum+1)*x/(1-x)**2
                  +x*(1+x)/(1-x)**3)
    return 4*log_c+math.log(polynomial)


def character_coefficient_checks():
    nodes,weights = np.polynomial.legendre.leggauss(160)
    angle = math.pi*(nodes+1)/2
    haar = weights*np.sin(angle)**2
    rows = []
    for alpha in [1.,4.,16.,64.]:
        mass = haar*np.exp(alpha*np.cos(angle)-log_h(alpha))
        for degree,character in enumerate(character_values(np.cos(angle),12)):
            direct = float(mass@character)
            expected = (degree+1)*float(ive(degree+1,alpha)/ive(1,alpha))
            error = abs(direct-expected)
            assert error < 3e-12
            rows.append(dict(alpha=alpha,degree=degree,character_expectation_error=error))
    return rows


def axis_integral(alpha, n, order):
    theta = 2*math.pi/n**2
    maximum = math.ceil(2*alpha+32)
    x,w = np.polynomial.legendre.leggauss(order)
    angle = math.pi*(x+1)/2
    radial_mass = w*np.sin(angle)**2
    real,imaginary = np.cos(angle),np.sin(angle)

    def density(cosine):
        cosine = np.atleast_1d(cosine)
        relative_real = real[:,None]*math.cos(theta)+imaginary[:,None]*cosine[None,:]*math.sin(theta)
        return radial_mass@four_noise_density(relative_real,alpha,maximum)

    axis_density = density(x)
    normalization = float(w@axis_density/2)
    first = float((w*x)@axis_density/2)
    second = float((w*x*x)@axis_density/2)
    crossing = brentq(lambda u:float(density(u)[0]-1),-1.,1.,xtol=1e-12)

    def integral(lower,upper,absolute=False):
        u = lower+(upper-lower)*(x+1)/2
        values = density(u)
        if absolute:
            values = abs(values-1)
        return float((upper-lower)/2*(w@values))

    tv = (integral(-1,crossing,True)+integral(crossing,1,True))/4
    cap_radius = .5
    cap = integral(1-cap_radius**2/2,1)/2
    # Independent full-quaternion first moment of the shifted convolution.
    rr = real[:,None]*math.cos(theta)+imaginary[:,None]*x[None,:]*math.sin(theta)
    joint_density = four_noise_density(rr,alpha,maximum)
    joint_mass = radial_mass[:,None]*w[None,:]/2
    mean_real_direct = float(np.sum(joint_mass*joint_density*real[:,None]))
    mean_color_direct = float(np.sum(joint_mass*joint_density*imaginary[:,None]*x[None,:]))
    a = mean_real(alpha)
    moment_error = max(abs(mean_real_direct-a**4*math.cos(theta)),
                       abs(mean_color_direct-a**4*math.sin(theta)))
    bound = min(1.,math.sqrt(alpha*a)*math.sin(theta/2))
    assert abs(normalization-1) < 3e-11 and moment_error < 3e-11
    assert 0 <= tv <= bound+2e-11
    assert abs(second-1/3) <= tv+2e-11 and abs(cap-cap_radius**2/4) <= tv+2e-11
    return dict(normalization=normalization,axis_total_variation=tv,axis_mean_cosine=first,
                axis_mean_squared_cosine=second,directed_half_chord_cap_probability=cap,
                analytic_total_variation_ceiling=bound,quaternion_first_moment_error=moment_error,
                character_cutoff=maximum,log_uniform_character_tail_ceiling=log_series_tail_bound(alpha,maximum))


def anchor_axis_checks():
    rows = []
    for alpha in [4.,16.,64.]:
        for n in [8,16,64,2048]:
            small,large = axis_integral(alpha,n,96),axis_integral(alpha,n,128)
            difference = max(abs(small[k]-large[k]) for k in ['axis_total_variation','axis_mean_cosine',
                             'axis_mean_squared_cosine','directed_half_chord_cap_probability'])
            assert difference < 3e-11
            rows.append(dict(alpha=alpha,period=n,quadrature_extension_error=difference,
                             rigorous_interval_quadrature_certificate=False,**large))
    return rows


def posterior_information_checks():
    # A finite isotropic comparison prior checks the information chain rule.
    # It is neither the continuous-axis theorem's prior nor a selected law.
    points,mass = sphere_rule(40)
    axes = np.r_[np.eye(3),-np.eye(3)]
    rows = []
    for alpha in [1.,8.,32.]:
        for theta in [.02,.2]:
            centers = np.c_[np.full(6,math.cos(theta)),math.sin(theta)*axes]
            log_component = alpha*(points@centers.T)-log_h(alpha)
            log_reference = alpha*points[:,0]-log_h(alpha)
            log_mixture = logsumexp(log_component,axis=1)-math.log(6)
            component_mass = mass[:,None]*np.exp(log_component)/6
            mixture_mass = mass*np.exp(log_mixture)
            mutual = float(np.sum(component_mass*(log_component-log_mixture[:,None])))
            mixture_kl = float(mixture_mass@(log_mixture-log_reference))
            exact = alpha*mean_real(alpha)*(1-math.cos(theta))
            posterior = np.exp(log_component-log_mixture[:,None])/6
            conditional_mean = posterior@axes
            mean_squared = float(mixture_mass@np.sum(conditional_mean**2,axis=1))
            remaining_variance = float(mixture_mass@((posterior@(axes[:,2]**2))-conditional_mean[:,2]**2))
            error = abs(mutual+mixture_kl-exact)
            assert error < 4e-11 and mutual <= exact+4e-11
            assert mean_squared <= 2*mutual+4e-11
            assert remaining_variance >= 1/3-2*exact-4e-11
            rows.append(dict(alpha=alpha,theta=theta,finite_axis_count=6,exact_average_kl_to_flat=exact,
                             mutual_information=mutual,mixture_kl_to_flat=mixture_kl,
                             information_chain_error=error,posterior_mean_squared=mean_squared,
                             posterior_component_variance=remaining_variance,
                             actual_selected_prediction_prior=False))
    return rows


def radius_and_calendar_budgets():
    rows = []
    for n in [64,256,2048,65536]:
        for alpha in [16.,64.,16*math.log(n)]:
            desired = .9
            radius_lower = ((desired-1/3)/(3*math.sqrt(2)*math.pi))**(1/3)*n**(2/3)*alpha**(-1/6)
            for radius in [1,max(1,int(n**(1/3))),max(1,int(math.sqrt(n)))]:
                epsilon = min(1.,math.pi/n**2*math.sqrt(alpha*mean_real(alpha)*box_constant(radius)))
                if radius < radius_lower:
                    assert 1/3+epsilon < desired+1e-13
                rows.append(dict(period=n,alpha=alpha,radius=radius,total_variation_ceiling=epsilon,
                                 necessary_radius_for_mean_squared_alignment_point_nine=radius_lower))
    calendars=[]
    log_d=0.
    for m in range(257):
        block=max(3,math.ceil(math.exp(math.sqrt(log_d))))
        if block % 2 == 0:
            block+=1
        if m in [32,64,128,256]:
            j=m+4
            log_radius=math.log(j+3)+math.log(block)
            alpha_upper=32*(10+.1*(log_d+math.log(block)))
            log_epsilon=math.log(3*math.sqrt(2)*math.pi)+.5*math.log(alpha_upper)+3*log_radius-2*(math.log(4)+log_d)
            calendars.append(dict(level=m,log_denominator=log_d,log_local_radius=log_radius,
                                  fine_alpha_upper=alpha_upper,log_information_tv_ceiling=log_epsilon,
                                  selected_history_constructed=False,example_schedule_only=True))
        log_d+=math.log(block)
    assert all(a['log_information_tv_ceiling']>b['log_information_tv_ceiling'] for a,b in zip(calendars,calendars[1:]))
    return rows,calendars


def main():
    geometry,budgets=patch_checks()
    radii,calendars=radius_and_calendar_budgets()
    record=dict(status='local_axis_information_checks_passed',patch_geometry=geometry,patch_kl_budgets=budgets,
                character_coefficients=character_coefficient_checks(),original_anchor_axis=anchor_axis_checks(),
                comparison_posterior_information=posterior_information_checks(),radius_budgets=radii,
                example_calendar_budgets=calendars,
                original_noise_flux_anchor_axis_near_uniform_analytic=True,
                original_noise_flux_local_axis_information_bound_analytic=True,
                local_axis_tv_bound='min(1,pi*sqrt(alpha*A(alpha)*C_R)/N^2), C_R=R^2*(R+1)*(2R+1)^3/3',
                anchor_axis_tv_bound='min(1,sqrt(alpha*A(alpha))*sin(pi/N^2))',
                necessary_local_radius_order_for_reliable_axis='N^(2/3)*alpha^(-1/6)',
                color_prior_information_bound_is_comparison_family_only=True,
                exact_original_unit_flux_predictor_previously_established=True,
                selected_family_flux_probability_bounded=False,
                actual_evolved_posterior_curvature_bounded=False,
                full_output_information_claimed_small=False,
                anchored_action_gain_typicality_disproved=False,
                new_statements_lean_verified=False,full_wilson_measure_sampled=False,mass_gap_proved=False)
    local=['scripts/probe_yang_mills_local_axis_information.py','scripts/probe_yang_mills_rooted_escape.py',
           'data/yang_mills_rooted_escape_diagnostic.json','scripts/probe_yang_mills_noise_transport.py',
           'data/yang_mills_noise_transport_diagnostic.json','scripts/probe_yang_mills_flux_prediction.py',
           'data/yang_mills_flux_prediction_diagnostic.json','scripts/probe_yang_mills_linearized_blocking.py',
           'scripts/probe_yang_mills_localized_fiber.py']
    upstream=['YM/RG/Block.lean','YM/Branch/Covariant.lean','YM/Lattice/Scale.lean','YM/RG/History.lean']
    sha=lambda p:hashlib.sha256(p.read_bytes()).hexdigest()
    record['source_sha256']={p:sha(ROOT/p) for p in local}
    record['upstream_source_sha256']={p:sha(PIN/p) for p in upstream}
    record['primary_background_sources']=['https://arxiv.org/html/2202.05192v2','https://people.lids.mit.edu/yp/homepage/data/LN_sdpi3.pdf']
    (ROOT/'data/yang_mills_local_axis_information_diagnostic.json').write_text(json.dumps(record,indent=2)+'\n')
    groups=['patch_geometry','patch_kl_budgets','character_coefficients','original_anchor_axis',
            'comparison_posterior_information','radius_budgets','example_calendar_budgets']
    print(json.dumps(dict(status=record['status'],cases={k:len(record[k]) for k in groups},
                          maximum_anchor_quadrature_extension=max(r['quadrature_extension_error'] for r in record['original_anchor_axis']),
                          mass_gap_proved=False)))


if __name__=='__main__':
    main()
