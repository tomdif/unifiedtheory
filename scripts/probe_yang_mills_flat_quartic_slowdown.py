#!/usr/bin/env python3
"""Check the exact quartic flat-sector identities and auxiliary-gap trial.

The full-measure asymptotic estimates are analytical, not simulated here.
The reduced integral quadrature is diagnostic, not a numerical certificate.
"""
import ast
from fractions import Fraction as F
import itertools
import json
import math
from pathlib import Path

import numpy as np
from numpy.polynomial.legendre import leggauss

from probe_yang_mills_covariant_noise import geometry
from probe_yang_mills_energy_generator import gradients
from probe_yang_mills_linearized_blocking import qexp, qinv, qmul
from probe_yang_mills_plaquette_lyapunov import word_jet

ROOT = Path(__file__).resolve().parents[1]
ONE = np.array([1., 0., 0., 0.])


def quartic(b):
    return sum(float(np.cross(b[i], b[j])@np.cross(b[i], b[j]))
               for i, j in itertools.combinations(range(4), 2))


def hard_field(n, rng):
    raw = rng.normal(size=(n, n, n, n, 4, 3))
    w = np.fft.fftn(raw, axes=(0, 1, 2, 3), norm='ortho')
    p = 2*math.pi*np.fft.fftfreq(n)
    d = 1-np.exp(1j*np.stack(np.meshgrid(p, p, p, p, indexing='ij'), axis=-1))
    eta = np.sum(abs(d)**2, axis=-1)
    denominator = np.where(eta == 0, 1., eta)
    divergence = np.sum(d.conj()[..., None]*w, axis=-2)
    w -= d[..., None]*divergence[..., None, :]/denominator[..., None, None]
    w[0, 0, 0, 0] = 0.
    field = np.fft.ifftn(w, axes=(0, 1, 2, 3), norm='ortho')
    assert np.max(abs(field.imag)) < 2e-14
    field = field.real
    norm = np.linalg.norm(field)
    field /= norm; w /= norm
    assert np.linalg.norm(np.sum(field, axis=(0, 1, 2, 3))) < 2e-13
    assert np.linalg.norm(np.sum(d.conj()[..., None]*w, axis=-2)) < 2e-13
    expected = float(np.sum(eta[..., None, None]*abs(w)**2))
    assert expected >= 4*math.sin(math.pi/n)**2-2e-13
    return field.reshape(-1, 3), expected


def exp_derivative(a, w):
    """Differential of exp(A+t w), converted to left-trivialized velocity."""
    radius = np.linalg.norm(a, axis=-1)
    inner = np.sum(a*w, axis=-1)
    sinc = np.ones_like(radius)
    second = np.full_like(radius, -1/3)
    nonzero = radius > 1e-7
    sinc[nonzero] = np.sin(radius[nonzero])/radius[nonzero]
    second[nonzero] = (radius[nonzero]*np.cos(radius[nonzero])-np.sin(radius[nonzero]))/radius[nonzero]**3
    derivative = np.concatenate((-sinc[..., None]*inner[..., None],
                                  sinc[..., None]*w+second[..., None]*inner[..., None]*a), axis=-1)
    return qmul(derivative, qinv(qexp(a)))[..., 1:]


def constant_field_checks():
    rng = np.random.default_rng(2026111544)
    records = []
    for n in (4, 5, 6):
        sites, edges, faces, _ = geometry(n)
        w, expected_hard = hard_field(n, rng)
        identity = np.tile(ONE, (len(edges), 1))
        hard_jet = -float(word_jet(identity, faces, w)[2][:, 0].sum())
        assert abs(hard_jet-expected_hard) < 2e-12
        for amplitude in (.02, .08, .2, .5):
            a = amplitude*rng.normal(size=(4, 3))
            links = qexp(a)
            field = np.tile(links, (len(sites), 1))
            hol, _, force = gradients(field, faces)
            action = float(.5*np.sum((hol-ONE)**2))
            exact = 2*len(sites)*quartic(links[:, 1:])
            error = abs(action-exact)
            assert error < 2e-10
            by_site = force.reshape(len(sites), 4, 3)
            force_error = float(np.max(abs(by_site-by_site[0])))
            assert force_error < 2e-13
            velocity = exp_derivative(np.tile(a, (len(sites), 1)), w)
            hard_derivative = float(np.sum(force*velocity))
            assert abs(hard_derivative) < 2e-12
            records.append(dict(side=n, amplitude=amplitude, action=action,
                                exact_quartic_action=exact, quartic_identity_error=error,
                                force_translation_error=force_error,
                                log_coordinate_hard_derivative=hard_derivative,
                                hard_hessian_jet_error=abs(hard_jet-expected_hard)))
    return records


def winding_gradient(field, edges, n, mu=0):
    indices = []
    for step in range(n):
        site = [0]*4; site[mu] = step
        indices.append(edges[tuple(site), mu])
    factors = field[indices]
    prefix, suffix = [ONE], [ONE]*(n+1)
    for q in factors:
        prefix.append(qmul(prefix[-1], q))
    for j in reversed(range(n)):
        suffix[j] = qmul(factors[j], suffix[j+1])
    derivative = np.zeros((n, 3))
    for j in range(n):
        for color, axis in enumerate(np.eye(4)[1:]):
            derivative[j, color] = qmul(qmul(prefix[j], qmul(axis, factors[j])), suffix[j+1])[0]
    return float(prefix[-1][0]), float(np.sum(derivative*derivative))


def winding_checks():
    rng = np.random.default_rng(2026111545)
    rows = []
    for n in (4, 5):
        _, edges, faces, _ = geometry(n)
        for trial in range(8):
            field = qexp(rng.normal(size=(len(edges), 3)))
            hol, _, _ = gradients(field, faces)
            f, grad = winding_gradient(field, edges, n)
            assert abs(grad-n*(1-f*f)) < 3e-13
            transformed = field.copy()
            for (site, mu), e in edges.items():
                if mu == 0 and site[0] == n-1:
                    transformed[e] *= -1
            thol, _, _ = gradients(transformed, faces)
            tf, tgrad = winding_gradient(transformed, edges, n)
            assert np.max(abs(thol-hol)) < 2e-14
            assert abs(tf+f) < 2e-14 and abs(tgrad-grad) < 2e-13
            rows.append(dict(side=n, trial=trial, winding_trace=f,
                             gradient_identity_error=abs(grad-n*(1-f*f)),
                             center_transform_holonomy_error=float(np.max(abs(thol-hol))),
                             center_odd_error=abs(tf+f)))
    return rows


def cone_checks():
    rng = np.random.default_rng(2026111546)
    worst, euler_error = 0., 0.
    for _ in range(200):
        b = rng.normal(size=(4, 3))
        derivative = np.zeros_like(b)
        for i, j in itertools.combinations(range(4), 2):
            derivative[i] += 2*((b[j]@b[j])*b[i]-(b[i]@b[j])*b[j])
            derivative[j] += 2*((b[i]@b[i])*b[j]-(b[i]@b[j])*b[i])
        error = abs(float(np.sum(b*derivative))-4*quartic(b))
        euler_error = max(euler_error, error)
        assert error < 4e-12
        j = np.argmax(np.linalg.norm(b, axis=1))
        b[[0, j]] = b[[j, 0]]
        radius = np.linalg.norm(b[0]); normal = b[0]/radius
        other = b[1:]
        transverse = other-np.outer(other@normal, normal)
        lower = radius**2*np.sum(transverse*transverse)
        assert quartic(b) >= lower-2e-12
    for radius, beta in itertools.product((.01, .1, 1.), (1., 1e4, 1e8)):
        cap = min(radius/4, 1/(4*math.sqrt(beta)*radius))
        for _ in range(20):
            b = np.zeros((4, 3)); b[0, 2] = radius
            b[1:, 2] = rng.uniform(-radius/4, radius/4, 3)
            for j in range(1, 4):
                angle = rng.uniform(0., 2*math.pi)
                r = cap*math.sqrt(rng.uniform())
                b[j, :2] = r*np.array([math.cos(angle), math.sin(angle)])
            q = quartic(b); bound = 2*radius**2*np.sum(b[1:, :2]**2)
            assert q <= bound+1e-14 and beta*q <= 3/8+1e-13
            assert np.sum(b*b) <= F(11, 8)*radius**2+1e-14
            worst = max(worst, beta*q)
    # The two elementary radial antiderivatives used in the proof.
    assert F(1, 14)-F(1, 2) == -F(3, 7)
    assert F(12-2, 4) == F(5, 2)
    assert F(5, 2)/2 == F(5, 4)
    assert F(1, 4)*(12-2) == F(5, 2)
    dimensions = []
    for n in (4, 5, 6, 8):
        volume = n**4
        h = 9*(volume-1)
        power = F(h, 2)+3
        assert power == F(9*volume-3, 2)
        assert 12*volume-(3*volume-3) == 12+h
        assert 12*volume-(3*volume+3) == 2*power
        dimensions.append(dict(side=n, volume=volume, hard_dimension=h,
                               partition_power=str(power), soft_dimension=12))
    return dict(maximum_scaled_quartic_in_lower_region=worst,
                euler_homogeneous_identity_maximum_error=euler_error,
                full_cone_lower_checks=200, lower_region_checks=180,
                conditional_poincare_beta_exponent='5/2',
                localized_gradient_prefactor_beta_exponent='5/4',
                dimension_counts=dimensions)


def reduced_integral(beta, order):
    """SVD integral, largest squared singular value <=1, angular constant omitted.

    Returns beta^3 I and beta^3 integral(tr(BB*) exp(-beta Q)).
    A fixed exponential tail cutoff and quadrature make this a diagnostic.
    """
    nodes, weights = leggauss(order)
    nodes, weights = (nodes+1)/2, weights/2
    length = 12+.5*math.log(beta)
    t_nodes, t_weights = -12+length*nodes, length*weights
    total, moment = 0., 0.
    for t, wt in zip(t_nodes, t_weights):
        x = math.exp(t)
        limit = min(x*x, 42.)
        a = limit*nodes[:, None]
        c = a*nodes[None, :]
        value = ((1-a/(x*x))*(1-c/(x*x))*(a-c)
                 *np.exp(-a-c-a*c/(x*x)))
        value *= limit*a*weights[:, None]*weights[None, :]
        total += wt*float(value.sum())
        moment += wt*float((value*(x+(a+c)/x)/math.sqrt(beta)).sum())
    return total, moment


def integral_checks():
    rows = []
    for beta in (1e2, 1e4, 1e6, 1e8, 1e10, 1e12):
        value, moment = reduced_integral(beta, 144)
        check_value, check_moment = reduced_integral(beta, 192)
        difference = max(abs(value-check_value), abs(moment-check_moment))
        assert difference < 2e-5
        assert 0 < moment < .6 and 0 < value/math.log(beta) < .3
        rows.append(dict(beta=beta, scaled_integral=value,
                         scaled_integral_over_log=value/math.log(beta),
                         scaled_second_moment=moment, quadrature_refinement_difference=difference,
                         quadrature_is_not_an_interval_certificate=True))
    assert abs(rows[-1]['scaled_integral_over_log']-.25) < .05
    assert abs(rows[-1]['scaled_second_moment']-.5) < .001
    return rows


def main():
    data = dict(status='PASS', constant_field_checks=constant_field_checks(),
                winding_checks=winding_checks(), quartic_cone_checks=cone_checks(),
                reduced_integral_diagnostics=integral_checks(),
                full_wilson_measure_sampled=False, coordinate_jacobians_computed=False,
                actual_wilson_eigenstate_computed=False, global_auxiliary_gap_lower_bound_proved=False,
                conditional_flat_poincare_and_gradient_exclusion_analytical_only=True,
                physical_mass_gap_proved=False, volume_uniformity_proved=False, lean_verified=False)
    ast.parse(Path(__file__).read_text())
    destination = ROOT/'tmp/ym-flat-quartic-slowdown-diagnostic.json'
    destination.write_text(json.dumps(data, indent=2)+'\n')
    print(json.dumps(dict(status='PASS', constant_field_cases=len(data['constant_field_checks']),
                          winding_cases=len(data['winding_checks']), cone_cases=380,
                          reduced_integral_cases=len(data['reduced_integral_diagnostics']),
                          output=str(destination)), indent=2))


if __name__ == '__main__':
    main()
