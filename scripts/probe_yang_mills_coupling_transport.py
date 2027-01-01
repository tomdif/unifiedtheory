#!/usr/bin/env python3
"""Check the auxiliary coupling-transport identities and continuation limit.

These finite diagnostics do not certify uniform analytical estimates or
the physical Yang--Mills mass gap. The shift model is explicitly not Wilson.
"""
from fractions import Fraction as Q
from itertools import combinations
import json
import math
from pathlib import Path

import numpy as np
from scipy.integrate import quad
from scipy.special import ive

from probe_yang_mills_covariant_noise import geometry
from probe_yang_mills_energy_generator import gradients, edge_word, word_value
from probe_yang_mills_linearized_blocking import qexp
from probe_yang_mills_low_rayleigh_response import add, scale, mul, gamma, expectation


def constant_checks():
    assert 48 * 3 == 144
    assert Q(1, 3) * 96 * Q(3, 2) == 48
    assert Q(1) + Q(720, 117) + Q(13440, 624) == Q(373, 13)
    assert Q(1, 144) + Q(1, 624) == Q(1, 117)
    assert -Q(32, 384) == -Q(1, 12)
    assert Q(18, 144) == Q(3, 24)
    assert -Q(26, 624) == -Q(1, 24)
    samples = []
    for fraction in [0, .1, .25, .5, .75]:
        beta = fraction / 144
        k = 48/(1-fraction)-46
        lower = 12*math.exp(92*beta)*(1-fraction)**(2/3)
        log_derivative = 92-96/(1-fraction)
        assert abs(log_derivative+2*k) < 1e-12
        assert lower > 0 and k >= 2
        samples.append(dict(beta=beta, deformation_upper=k, auxiliary_gap_lower=lower))
    # The basic transition estimate for the weighted inverse, exact rationals.
    for energy in range(12, 1000):
        assert 2*energy+12 <= 3*energy
        assert 48*energy*(2*energy+12) <= 144*energy**2
    return dict(weighted_inverse_norm_bound=144, Hessian_row_prefactor=48,
                first_Hessian_correction_bound='373/13', sample_bounds=samples)


def cancellation_checks():
    rows = []
    for count in range(2, 8):
        variables = []
        for i in range(count):
            powers = [0]*count
            powers[i] = 1
            variables.append({tuple(powers): Q(1)})
        first, second = {}, {}
        for variable in variables:
            first = add(first, variable)
        for i, j in combinations(range(count), 2):
            second = add(second, mul(variables[i], variables[j]))
        potential = scale(Q(1, 2), first)
        for delta in [Q(1, 2), Q(1, 7)]:
            f = add(first, scale(delta, second))
            fp = scale(-Q(1, 12), gamma(potential, f, variables))
            f2, grad2 = mul(f, f), gamma(f, f, variables)
            norm, energy = expectation(f2), expectation(grad2)
            fixed_norm_prime = expectation(mul(potential, f2))
            fixed_energy_prime = expectation(mul(potential, grad2))
            mean_prime = expectation(mul(potential, f)) + expectation(fp)
            norm_prime = fixed_norm_prime + 2*expectation(mul(f, fp))
            energy_prime = fixed_energy_prime + 2*expectation(gamma(f, fp, variables))
            assert mean_prime == norm_prime == energy_prime == 0
            fixed_slope = fixed_energy_prime/energy-fixed_norm_prime/norm
            assert fixed_slope < 0
            rows.append(dict(selected_faces=count, delta=str(delta),
                             fixed_log_Rayleigh_slope=str(fixed_slope),
                             transported_mean_derivative='0',
                             transported_variance_derivative='0',
                             transported_energy_derivative='0'))
    asymptotic = []
    for k in [2, 4, 8, 16, 32, 64]:
        epsilon = Q(1, k)
        selected = k**8
        fixed_squared = 2*epsilon**6*(selected-1)/((1+epsilon**2)**2*(1+2*epsilon**2)**2)
        assert fixed_squared > Q(k*k, 2)
        asymptotic.append(dict(k=k, side=3*k*k,
                               fixed_slope=-math.sqrt(float(fixed_squared)),
                               transported_slope=0))
    return dict(exact_polynomial_cases=rows, diverging_family=asymptotic)


def Wilson_source_checks():
    rng = np.random.default_rng(20261115144)
    rows = []
    for side in [4, 6]:
        _, edges, faces, _ = geometry(side)
        incident = [[] for _ in range(len(edges))]
        for p, face in enumerate(faces):
            for slot, e in enumerate(face):
                incident[int(e)].append((p, slot))
        assert all(len(v) == 6 for v in incident)
        pairs = [(e, p, i, q, j) for e, entries in enumerate(incident)
                 for (p, i), (q, j) in combinations(entries, 2)]
        assert len(pairs) == 10*len(faces)
        ids = np.array(pairs, dtype=int)
        e, p, i, q, j = ids.T
        for width in [.1, .7, 2.]:
            field = qexp(width*rng.normal(size=(len(edges), 3)))
            holonomy, face_gradients, total_gradient = gradients(field, faces)
            w = holonomy[:, 0]
            incident_real = np.zeros(len(edges))
            np.add.at(incident_real, faces.ravel(), np.repeat(w, 4))
            staple_squared = incident_real**2 + np.sum(total_gradient**2, axis=1)
            singlet = w[p]*w[q] + np.sum(face_gradients[p, i]*face_gradients[q, j], axis=1)
            product = 4*w[p]*w[q]
            triplet = product-singlet
            spin1 = 4*w*w-1
            source = float(np.sum(total_gradient**2)-3*len(faces))
            channel_source = float(-sum(spin1)+sum(1.5*singlet-.5*triplet))
            laplacian_h1 = float(-sum(spin1)/12+sum(singlet)/8-sum(triplet)/24)
            residual_identity = float(sum(staple_squared-6)-2*sum(singlet))
            errors = [abs(source-channel_source), abs(laplacian_h1-source/12), abs(residual_identity)]
            # Independent six-link Wilson words for selected singlet entries.
            for index in rng.choice(len(pairs), 12, replace=False):
                link, first, _, second, _ = pairs[index]
                first_word = edge_word(faces[first], link, 1)
                second_word = edge_word(faces[second], link, -1)
                joined = float(word_value(field, first_word[1:]+second_word[:-1])[0])
                errors.append(abs(joined-singlet[index]))
            assert max(errors) < 3e-8
            rows.append(dict(side=side, width=width, adjacent_pairs=len(pairs),
                             maximum_identity_error=max(errors)))
    return rows


def conditional_ODE_checks():
    def mean(k):
        return float(ive(2, k)/ive(1, k)) if k else 0.

    def y(k, x):
        if not k:
            return 1/3
        m = mean(k)
        if x <= m:
            integral = quad(lambda s: (m-s)*math.sqrt(max(0., 1-s*s))*math.exp(k*(s-x)),
                            -1, x, epsabs=1e-13, epsrel=1e-11)[0]
        else:
            integral = quad(lambda s: (s-m)*math.sqrt(max(0., 1-s*s))*math.exp(k*(s-x)),
                            x, 1, epsabs=1e-13, epsrel=1e-11)[0]
        return integral/(1-x*x)**1.5

    rows = []
    for k in [0., .1, 1., 8., 64.]:
        for x in [-.9, -.2, .4, .9]:
            value = y(k, x)
            step = 2e-6
            derivative = (y(k, x+step)-y(k, x-step))/(2*step)
            residual = -(1-x*x)*derivative+(3*x-k*(1-x*x))*value-(x-mean(k))
            assert value > 0
            assert abs(residual) < 5e-8
            rows.append(dict(kappa=k, x=x, positive_velocity_coefficient=value,
                             ODE_residual=abs(residual)))
    return rows


def continuation_counterexample():
    rows = []
    beta = Q(0)
    for step in range(1, 21):
        old_bound = 1/(1-144*beta)
        increment = (1-144*beta)/288
        new_bound = old_bound/(1-144*increment*old_bound)
        beta += increment
        assert beta == (1-Q(1, 2**step))/144
        assert new_bound == 1/(1-144*beta)
        assert beta < Q(1, 144)
    for dimension in [4, 8, 16, 32]:
        shift = np.diag(np.ones(dimension-1), 1)
        assert np.all(np.linalg.matrix_power(shift, dimension) == 0)
        for ratio in [.5, 1., 1.25]:
            inverse = np.linalg.inv(np.eye(dimension)-ratio*shift)
            exact = sum(ratio**j for j in range(dimension))
            actual = np.linalg.norm(inverse, ord=1)
            assert abs(actual-exact) < 1e-10*exact
            if ratio == 1:
                assert actual == dimension
            rows.append(dict(dimension=dimension, beta=ratio/144,
                             inverse_l1_norm=actual, all_eigenvalues_of_T=0))
    return dict(model='nilpotent shift, not Wilson theory', samples=rows,
                recentered_Neumann_steps_checked=20,
                recentering_limit='1/144, unchanged')


def main():
    result = dict(status='PASS', physical_mass_gap_proved=False,
                  weak_coupling_continuation_proved=False,
                  uniform_transport_proof='analytical in companion note',
                  constants=constant_checks(), cancellation=cancellation_checks(),
                  Wilson_sources=Wilson_source_checks(), conditional_ODE=conditional_ODE_checks(),
                  continuation=continuation_counterexample())
    destination = Path(__file__).resolve().parents[1] / 'tmp/ym-coupling-transport-diagnostic.json'
    destination.write_text(json.dumps(result, indent=2)+'\n')
    print(json.dumps(dict(status=result['status'], diagnostic=str(destination),
                          polynomial_cases=len(result['cancellation']['exact_polynomial_cases']),
                          Wilson_cases=len(result['Wilson_sources']),
                          maximum_Wilson_error=max(v['maximum_identity_error'] for v in result['Wilson_sources']),
                          maximum_ODE_residual=max(v['ODE_residual'] for v in result['conditional_ODE']),
                          physical_mass_gap_proved=False), indent=2))


if __name__ == '__main__':
    main()
