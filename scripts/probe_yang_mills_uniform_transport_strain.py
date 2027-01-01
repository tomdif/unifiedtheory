#!/usr/bin/env python3
"""Check the new coupling-independent local Wilson transport bounds.

The proof is in UniformLocalTransportStrain.txt. Numerical samples and
symbolic identities do not prove the unresolved signed residual bound.
"""
from fractions import Fraction as Q
import json
import math
from pathlib import Path

import numpy as np
from scipy.special import ive
import sympy as sp

from probe_yang_mills_covariant_noise import geometry
from probe_yang_mills_linearized_blocking import qexp, qmul
from probe_yang_mills_local_transport_strain import response, velocity_and_derivatives
from probe_yang_mills_neutral_alignment import staple_parts, staple_derivative


def symbolic_checks():
    x, k = sp.symbols('x k', real=True)
    y = sp.Function('y')(x)
    a = 1-x*x
    second = (-a*sp.diff(y, x, 3)+(7*x-k*a)*sp.diff(y, x, 2)
              +(8+4*k*x)*sp.diff(y, x))
    third = (-a*sp.diff(y, x, 4)+(9*x-k*a)*sp.diff(y, x, 3)
             +(15+6*k*x)*sp.diff(y, x, 2))
    assert sp.expand(sp.diff(second, x)-third-4*k*sp.diff(y, x)) == 0
    psi = sp.exp(-sp.Rational(2, 3)*k*x)
    quotient = (-a*sp.diff(psi, x, 2)+(9*x-k*a)*sp.diff(psi, x)
                +(15+6*k*x)*psi)/psi
    assert sp.expand(quotient-15-sp.Rational(2, 9)*k*k*a) == 0
    u, v, big_a, big_b = sp.symbols('u v A B', positive=True)
    log_g = (sp.log(big_b+u-v)+sp.log(big_b+u)/2+sp.log(big_a-u)/2
             +sp.log(v)/2+sp.log(2-v)/2)
    euler = u*sp.diff(log_g, u)+v*sp.diff(log_g, v)
    expected = ((u-v)/(big_b+u-v)+u/(2*(big_b+u))-u/(2*(big_a-u))
                +sp.Rational(1, 2)-v/(2*(2-v)))
    assert sp.simplify(euler-expected) == 0
    assert Q(5)*Q(2, 3) == Q(10, 3)
    assert Q(10, 3)/4 == Q(5, 6)
    assert 1+18*Q(5, 6) == 16
    assert 2+18*Q(5, 6) == 17
    return dict(convexity_barrier='15+(2/9)k^2(1-x^2)',
                pair_Euler_log_derivative_verified=True,
                logarithmic_parameter_derivative_interval=[-4, 1.5],
                parameter_Jacobian_bound='10/3',
                symmetric_derivative_upper=16, full_derivative_norm_upper=17,
                conditional_gap_deformation_loss=32)


def positive_integral_checks():
    # The sin^2 substitutions remove square-root endpoints. The v=B flux
    # is evaluated separately; treating it as zero would give a false identity.
    nodes, weights = np.polynomial.legendre.leggauss(128)
    angles = (nodes+1)*math.pi/4
    angle_weights = weights*math.pi/4
    sine, cosine = np.sin(angles), np.cos(angles)
    rows = []
    for k in [0., .7, 8., 128.]:
        z = 2*sine*sine
        ordinary_weights = angle_weights*8*sine*sine*cosine*cosine*np.exp(-k*z)
        z_norm = ordinary_weights.sum()
        m = float(ive(2, k)/ive(1, k)) if k else 0.
        ordinary_error = abs(k*(1-m)-(1.5-.5*(ordinary_weights@(z/(2-z)))/z_norm))
        for x in [-.85, -.2, .7]:
            big_a, big_b = 1+x, 1-x
            u, v = big_a*sine[:, None]**2, big_b*sine[None, :]**2
            du = 2*big_a*sine[:, None]*cosine[:, None]
            dv = 2*big_b*sine[None, :]*cosine[None, :]
            g = ((big_b+u-v)*np.sqrt((big_b+u)*(big_a-u))
                 *np.sqrt(v*(2-v)))
            measure = (angle_weights[:, None]*angle_weights[None, :]
                       *du*dv*g*np.exp(-k*(u+v)))
            normalizer = measure.sum()
            pair_mean_distance = (measure*(u+v)).sum()/normalizer
            euler = ((u-v)/(big_b+u-v)+u/(2*(big_b+u))-u/(2*(big_a-u))
                     +.5-v/(2*(2-v)))
            euler_mean = (measure*euler).sum()/normalizer
            edge_u = u[:, 0]
            boundary_density = (edge_u*np.sqrt((big_b+edge_u)*(big_a-edge_u))
                                *math.sqrt(big_b*(2-big_b))*np.exp(-k*(edge_u+big_b)))
            flux = big_b*(angle_weights*du[:, 0]*boundary_density).sum()/normalizer
            divergence_error = abs(2+euler_mean-k*pair_mean_distance-flux)
            exact_y, exact_yk, _ = response(k, x)
            integral_y = normalizer/(z_norm*(1-x*x)**1.5)
            integral_yk = integral_y*(1-pair_mean_distance-m)
            error = max(ordinary_error, divergence_error,
                        abs(integral_y-exact_y), abs(integral_yk-exact_yk))
            assert error < 2e-9, (k, x, error)
            assert flux >= 0 and euler_mean <= 2+1e-10
            assert 0 <= k*pair_mean_distance <= 4+1e-10
            assert 0 <= k*(1-m) <= 1.5+1e-10
            rows.append(dict(kappa=k, x=x, weighted_pair_distance=k*pair_mean_distance,
                             Euler_log_mean=euler_mean, nonnegative_boundary_flux=flux,
                             maximum_identity_error=error))
    return rows


def radial_checks():
    rows = []
    largest_convexity_violation = 0.
    for k in [0., .01, .1, 1., 4., 16., 64., 256., 1024.]:
        m = float(ive(2, k)/ive(1, k)) if k else 0.
        xs = list(np.linspace(-.999, .999, 41))+[-1., 1.]
        if k:
            xs += [sgn*(1-v/k) for v in [.001, .01, .1, 1., 3., 10.]
                   for sgn in [-1, 1] if v/k < 1]
        for x in sorted(set(xs)):
            y, yk, ayx = response(k, x)
            a = max(0., 1-x*x)
            lower, upper = -4*y, 1.5*y
            secant = (1-x)*((1+m)/3-y)
            assert lower-2e-7 <= k*yk <= upper+2e-7
            assert -2e-7 <= -ayx <= secant+2e-7
            tangential, radial = -x*y, ayx-x*y
            assert min(tangential, radial) >= -4/3-2e-7
            assert max(tangential, radial) <= 2/3+2e-7
            jacobian = max(abs(y), math.hypot(math.sqrt(a)*(k*x*yk+ayx),
                                              y+a*k*yk-x*ayx))
            assert jacobian <= 10/3+2e-7
            rows.append(dict(kappa=k, x=x, y=y, scaled_log_derivative=k*yk/y,
                             negative_weighted_x_derivative=-ayx,
                             secant_upper=secant, parameter_Jacobian_norm=jacobian,
                             self_Hessian_over_w=[tangential, radial]))
        regular_x = np.linspace(-.99, .99, 51)
        regular_y = np.array([response(k, x)[0] for x in regular_x])
        slopes = np.diff(regular_y)/np.diff(regular_x)
        violation = float(max(0., -np.diff(slopes).min()))
        largest_convexity_violation = max(largest_convexity_violation, violation)
        assert violation < 2e-7
    return dict(cases=len(rows), largest_kappa=1024,
                maximum_sampled_Jacobian=max(r['parameter_Jacobian_norm'] for r in rows),
                maximum_discrete_convexity_violation=largest_convexity_violation,
                samples=rows)


def Wilson_checks():
    rng = np.random.default_rng(20261115149)
    sites, edges, faces, _ = geometry(4)
    target = edges[(0, 0, 0, 0), 0]
    touching = faces[np.any(faces == target, axis=1)]
    neighbors = [int(e) for e in np.unique(touching) if e != target]
    assert len(neighbors) == 18 and len(touching) == 6
    center = np.ones(len(edges))
    for site in sites:
        for direction in range(4):
            center[edges[site, direction]] = (-1)**sum(site[:direction])
    one = np.zeros((len(edges), 4))
    one[:, 0] = 1
    fields = [('positive_flat', one), ('negative_center', center[:, None]*one),
              ('random', qexp(.8*rng.normal(size=(len(edges), 3))))]
    rows = []
    for label, field in fields:
        for beta in [0., 1., 100.]:
            q = field[target]
            staple = staple_parts(field, touching, target).sum(axis=0)
            _, self_hessian, mixed = velocity_and_derivatives(q, staple, beta)
            assert np.linalg.eigvalsh(self_hessian/4).max() <= 1+2e-7
            assert np.linalg.norm(self_hessian/4, 2) <= 2+2e-7
            max_error = max_block = 0.
            for changed in neighbors:
                derivative = np.column_stack([staple_derivative(field, touching, target, changed, c)
                                               for c in range(3)])
                assert np.max(abs(derivative.T@derivative-np.eye(3))) < 1e-12
                block = mixed@derivative/4
                max_block = max(max_block, float(np.linalg.norm(block, 2)))
                assert max_block <= 5/6+2e-7
                # One tangent for every exterior link, at all nine field/coupling cases.
                direction = rng.normal(size=3)
                direction /= np.linalg.norm(direction)
                step, old = 2e-6, field[changed].copy()
                field[changed] = qmul(qexp(step*direction), old)
                plus_w = staple_parts(field, touching, target).sum(axis=0)
                plus = velocity_and_derivatives(q, plus_w, beta)[0]/4
                field[changed] = qmul(qexp(-step*direction), old)
                minus_w = staple_parts(field, touching, target).sum(axis=0)
                minus = velocity_and_derivatives(q, minus_w, beta)[0]/4
                field[changed] = old
                error = np.linalg.norm((plus-minus)/(2*step)-block@direction)
                max_error = max(max_error, float(error))
            assert max_error < 3e-6, (label, beta, max_error, max_block)
            rows.append(dict(field=label, beta=beta, exterior_derivatives=18,
                             maximum_exterior_block=max_block, maximum_derivative_error=max_error))
    for beta in [0., 1., 100.]:
        q = qexp(rng.normal(size=3))
        v, hessian, mixed = velocity_and_derivatives(q, np.zeros(4), beta)
        assert np.linalg.norm(v) == 0 and np.linalg.norm(hessian) == 0
        assert np.linalg.norm(mixed-(np.eye(4)-np.outer(q, q))/3) < 1e-14
    return rows


def main():
    result = dict(status='PASS', physical_mass_gap_proved=False,
                  signed_low_state_residual_bound_proved=False,
                  proof='analytical in UniformLocalTransportStrain.txt',
                  constants=symbolic_checks(), positive_integrals=positive_integral_checks(),
                  radial=radial_checks(), Wilson=Wilson_checks())
    destination = Path(__file__).resolve().parents[1]/'tmp/ym-uniform-transport-strain-diagnostic.json'
    destination.write_text(json.dumps(result, indent=2)+'\n')
    print(json.dumps(dict(status='PASS', diagnostic=str(destination),
                          radial_cases=result['radial']['cases'],
                          integral_cases=len(result['positive_integrals']),
                          maximum_integral_identity_error=max(r['maximum_identity_error'] for r in result['positive_integrals']),
                          maximum_Wilson_derivative_error=max(r['maximum_derivative_error'] for r in result['Wilson']),
                          largest_sampled_parameter_Jacobian=result['radial']['maximum_sampled_Jacobian'],
                          physical_mass_gap_proved=False), indent=2))


if __name__ == '__main__':
    main()
