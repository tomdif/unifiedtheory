#!/usr/bin/env python3
"""Audit a pointwise weak-coupling obstruction using a genuine invariant F.

The full mixed Hessian is retained, and the true one-link gaps are
bounded ABOVE. This does not refute integrated coercivity or a mass gap.
"""
import json
import math
from fractions import Fraction

import numpy as np
import sympy as s
from scipy.special import ive

from probe_yang_mills_action_lyapunov import action_data
from probe_yang_mills_covariant_noise import adjoint, geometry
from probe_yang_mills_energy_generator import gradients
from probe_yang_mills_gauge_hessian_coercivity import qjet_mul
from probe_yang_mills_linearized_blocking import qexp, qmul


def conditional_trial_bound():
    k = s.symbols('k', positive=True)
    z = s.sqrt(k*k+4)
    lower = k/(2+z)
    residual = 1-3*lower/k-lower*lower-s.diff(lower, k)
    assert s.simplify(residual-(z-2)/(z*(z+2))) == 0
    rows = []
    for value in (.001, .1, 1., 3., 10., 100., 10000.):
        mean = float(ive(2, value)/ive(1, value))
        trial = value/mean-1
        upper = 1+math.sqrt(value*value+4)
        assert trial <= upper+1e-9
        rows.append(dict(kappa=value, coordinate_trial_rayleigh=trial,
                         certified_trial_upper_bound=upper))
    return rows


def loop_jet(values):
    dim = 3*len(values)
    zero1, zero2 = np.zeros((dim, 4)), np.zeros((dim, dim, 4))
    out = (np.array([1., 0., 0., 0.]), zero1, zero2)
    for slot, value in enumerate(values):
        first, second = zero1.copy(), zero2.copy()
        for color in range(3):
            j = 3*slot+color
            first[j] = qmul(np.eye(4)[color+1], value)
            second[j, j] = -value
        out = qjet_mul(out, (value, first, second))
    return tuple(a[..., 0] for a in out)


def lattice_case(n, u):
    theta = math.asin(math.sqrt(u))
    sites, edges, faces, _ = geometry(n)
    index = {x: i for i, x in enumerate(sites)}
    field = np.tile([1., 0., 0., 0.], (len(edges), 1))
    tangent = np.zeros((len(edges), 3))
    for x in sites:
        field[edges[x, 0]] = qexp(np.array([theta, 0., 0.]))
        field[edges[x, 1]] = qexp(np.array([0., theta, 0.]))
        tangent[edges[x, 0]] = [1., 0., 0.]
        tangent[edges[x, 1]] = [0., -1., 0.]
    hol, _, force = gradients(field, faces)
    diagonal = np.zeros(len(edges))
    np.add.at(diagonal, faces.ravel(), np.repeat(hol[:, 0], 4))
    supported = np.sum(tangent*tangent, axis=1) > 0
    expected_s = 6-4*u*u
    expected_force = 4*u**1.5*math.sqrt(1-u)
    assert np.max(np.abs(diagonal[supported]-expected_s)) < 4e-14
    for (x, axis), e in edges.items():
        expected = np.zeros(3)
        if axis < 2:
            expected[axis] = expected_force
        assert np.max(np.abs(force[e]-expected)) < 4e-14
    staple = np.sqrt(diagonal**2+np.sum(force*force, axis=1))
    expected_staple = math.sqrt(36-48*u*u+16*u**3)
    assert np.max(np.abs(staple[supported]-expected_staple)) < 4e-14
    norm2 = float(np.sum(tangent*tangent))
    action_hessian = action_data(field, faces, tangent)['second_variation']/norm2
    assert abs(action_hessian+4*u) < 4e-13
    off_ratio = action_hessian-expected_s

    # The global observable is the difference of sums over disjoint
    # winding loops in directions0 and1. Each supported link lies in
    # exactly one such loop. Its gradient is -sin(N theta)*tangent.
    g = -math.sin(n*theta)*tangent
    divergence = np.zeros((len(sites), 3))
    rotations = adjoint(field)
    for (x, axis), e in edges.items():
        y = list(x)
        y[axis] = (y[axis]+1) % n
        divergence[index[x]] += g[e]
        divergence[index[tuple(y)]] -= rotations[e].T@g[e]
    assert np.max(np.abs(divergence)) < 4e-14

    mixed_ratios = []
    for axis in (0, 1):
        value = field[edges[(0, 0, 0, 0), axis]]
        trace, gradient, hessian = loop_jet(np.tile(value, (n, 1)))
        assert abs(trace-math.cos(n*theta)) < 3e-14
        expected_g = np.zeros((n, 3))
        expected_g[:, axis] = -math.sin(n*theta)
        assert np.max(np.abs(gradient.reshape(n, 3)-expected_g)) < 3e-14
        for j in range(n):
            hessian[3*j:3*j+3, 3*j:3*j+3] = 0
        ratio = float(np.sum(hessian*hessian)/np.sum(gradient*gradient))
        # Use sin directly: 1-trace^2 loses precision on the scaled flat family.
        predicted = (n-1)*(2+math.cos(n*theta)**2)/math.sin(n*theta)**2
        assert abs(ratio-predicted) < 3e-10
        mixed_ratios.append(ratio)
    mixed = sum(mixed_ratios)/2
    rows = []
    for beta in (100., 1000., 2000., 10000.):
        kappa = beta*expected_staple
        upper = 1+math.sqrt(kappa*kappa+4)+mixed+beta*off_ratio
        if u == .01 and beta >= 2000:
            assert upper < 0
        rows.append(dict(beta=beta, kappa=kappa,
                         full_mixed_pointwise_coefficient_upper_bound=upper))
    return dict(side=n, sin_angle_squared=u,
                total_action=float(np.sum(1-hol[:, 0])),
                action_hessian_ratio=action_hessian,
                off_diagonal_action_hessian_ratio=off_ratio,
                exact_mixed_observable_hessian_ratio=mixed,
                maximum_gauge_divergence=float(np.max(np.abs(divergence))),
                couplings=rows)


def scaled_near_flat_family():
    u = s.symbols('u', positive=True)
    r = 1-8*u+8*u*u
    mixed = 3*(2+r*r)/(1-r*r)
    assert s.limit(2*u*(mixed-1/u), u, 0, dir='+') == -s.Rational(7, 8)
    rows = []
    for beta in (2500., 10000., 1000000., 100000000.):
        value = 1/(2*math.sqrt(beta))
        case = lattice_case(4, value)
        diag = 6-4*value*value
        staple = math.sqrt(36-48*value*value+16*value**3)
        # Stable form of staple-diag, avoiding cancellation near the identity.
        excess = 16*value**3*(1-value)/(staple+diag)
        kappa = beta*staple
        common = case['exact_mixed_observable_hessian_ratio']+beta*(excess-4*value)
        upper = common+1+4/(math.sqrt(kappa*kappa+4)+kappa)
        lower = common-.75  # a(kappa)>=kappa-3/4 from the preceding proof.
        assert upper < 0
        assert abs(beta*case['total_action']-128) < 3e-5
        coarse_upper = -(7/8)*math.sqrt(beta)+51/8+value
        assert upper <= coarse_upper
        rows.append(dict(beta=beta, sin_angle_squared=value,
                         beta_times_total_action=beta*case['total_action'],
                         pointwise_coefficient_lower_bound=lower,
                         pointwise_coefficient_upper_bound=upper,
                         normalized_lower=lower/math.sqrt(beta),
                         normalized_upper=upper/math.sqrt(beta),
                         exact_asymptotic_normalized_coefficient='-7/8'))
    return rows


def main():
    trial = conditional_trial_bound()
    lattice = [lattice_case(n, u) for n in (4, 6, 8) for u in (.0025, .01, .04)]
    scaled = scaled_near_flat_family()
    u = Fraction(1, 100)
    r = 1-8*u+8*u*u
    mixed = 3*(2+r*r)/(1-r*r)
    certificate = mixed+3+2000*(4*u**3*(1-u)-4*u)
    assert certificate < -20
    print(json.dumps(dict(
        status='passed', conditional_gap_upper_bound='1+sqrt(kappa^2+4)',
        conditional_trial_checks=trial, full_4d_lattice_checks=lattice,
        scaled_near_flat_lattice_checks=scaled,
        rational_certificate_beta_2000_N4=str(certificate),
        rational_certificate_float=float(certificate),
        full_mixed_pointwise_positivity_refuted=True,
        integrated_coercivity_refuted=False,
        global_gap_window_extended=False,
        physical_mass_gap_refuted=False, lean_verified=False), indent=2))


if __name__ == '__main__':
    main()
