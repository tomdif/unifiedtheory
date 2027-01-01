#!/usr/bin/env python3
"""Diagnostics for global axis density and the Wilson L2 response estimate.

Full Haar/field uniformity is analytical; no finite axis design is treated
as exact for Gibbs weights, and the full Wilson integral is not sampled.
"""
import itertools
import json
import math

import numpy as np
from numpy.polynomial.legendre import leggauss
from scipy.integrate import quad
from scipy.optimize import brentq

from probe_yang_mills_averaged_star_response import setup
from probe_yang_mills_covariant_noise import face_value, geometry
from probe_yang_mills_energy_generator import gradients
from probe_yang_mills_linearized_blocking import qexp, qmul
from probe_yang_mills_star_overlap import star


def ellipsoid_potential(rho, sigma, point):
    axes2 = np.array([rho*rho, rho*rho, sigma*sigma])
    point2 = np.asarray(point)**2
    def equation(lam):
        den = axes2+lam
        if np.any((den == 0) & (point2 > 0)):
            return math.inf
        return float(np.sum(np.divide(point2, den, out=np.zeros(3), where=den != 0)))-1
    if equation(0.) <= 0:
        lam = 0.
    else:
        upper = float(np.sum(point2)+np.sum(axes2)+1)
        lam = brentq(equation, 0, upper, xtol=1e-14)
    difference = math.sqrt(max(0., rho*rho-sigma*sigma))
    if difference < 1e-12*rho:
        return 1/math.sqrt(rho*rho+lam)
    return math.atan2(difference, math.sqrt(sigma*sigma+lam))/difference


def reciprocal_distance_checks():
    nodes, weights = leggauss(160)
    theta = math.pi*(nodes+1)/2
    theta_weights = weights*math.pi/4*np.sin(theta)
    phi = 2*math.pi*(np.arange(256)+.5)/256
    sphere = np.stack([np.sin(theta)[:, None]*np.cos(phi),
                       np.sin(theta)[:, None]*np.sin(phi),
                       np.broadcast_to(np.cos(theta)[:, None], (len(theta), len(phi)))], axis=-1)
    rows = []
    for rho in [.5, 1.7]:
        for ratio in [0., .25, .8, 1.]:
            sigma = rho*ratio
            points = [np.zeros(3), np.array([1.6*rho, .2*rho, .3*rho])]
            if sigma:
                points += [np.array([.2*rho, 0., .1*sigma]), np.array([.1*rho, .1*rho, 1.4*sigma])]
            else:
                points += [np.array([.2*rho, 0., .2*rho])]
            bound = ellipsoid_potential(rho, sigma, np.zeros(3))
            assert bound <= math.pi/(2*rho)+1e-14
            for point in points:
                distances = np.linalg.norm(sphere*np.array([rho, rho, sigma])-point, axis=2)
                quadrature = float(theta_weights@np.mean(1/distances, axis=1))
                exact = ellipsoid_potential(rho, sigma, point)
                error = abs(quadrature-exact)
                assert error < 2e-8, (rho, sigma, point, quadrature, exact)
                assert exact <= bound+1e-14
                rows.append(dict(rho=rho, sigma=sigma, point=point.tolist(),
                                 sphere_integral=quadrature, confocal_formula=exact,
                                 maximum_potential=bound, error=error))
    return rows


def pair_coefficient_checks(data):
    rng = np.random.default_rng(2026111502)
    out, faces, selected = data['outgoing'], data['faces'], data['selected']
    axes = rng.normal(size=(5, 3))
    axes /= np.linalg.norm(axes, axis=1)[:, None]
    rows = []
    for width in [.05, .7, 1.8]:
        field = qexp(width*rng.normal(size=(len(data['center']), 3)))
        initial = float(np.sum(1-face_value(field[selected])[:, 0]))
        def coefficient(directions):
            pure_q = np.c_[np.zeros(5), directions]
            moved = field.copy()
            moved[out] = qmul(qmul(pure_q[0], moved[out]), pure_q[1:])
            return (initial-float(np.sum(1-face_value(moved[selected])[:, 0])))/2
        def vector_coefficient(directions, i):
            result = []
            for k in range(3):
                plus, minus = directions.copy(), directions.copy()
                plus[i+1], minus[i+1] = np.eye(3)[k], -np.eye(3)[k]
                result.append((coefficient(plus)-coefficient(minus))/2)
            return np.array(result)
        for i, j in itertools.combinations(range(4), 2):
            matrix = np.empty((3, 3))
            for k in range(3):
                plus, minus = axes.copy(), axes.copy()
                plus[j+1], minus[j+1] = np.eye(3)[k], -np.eye(3)[k]
                matrix[:, k] = (vector_coefficient(plus, i)-vector_coefficient(minus, i))/2
            p = np.flatnonzero(np.any(faces == out[i], axis=1) & np.any(faces == out[j], axis=1))
            assert len(p) == 1
            trace = float(face_value(field[faces[p]])[0, 0])
            actual = np.linalg.svd(matrix, compute_uv=False)
            expected = np.array([.5, .5, abs(trace)/2])
            error = float(np.max(abs(actual-expected)))
            assert error < 1e-14
            rows.append(dict(width=width, pair=[i, j], plaquette_trace=trace,
                             extracted_singular_values=actual.tolist(),
                             predicted_singular_values=expected.tolist(), error=error))
    return rows


def all_partial_staples_zero_example():
    # Actual Abelian constant flux on a periodic6^4 lattice, not a pinned law.
    n = 6
    sites, edges, faces, _ = geometry(n)
    field = np.zeros((len(edges), 4))
    angle = 2*math.pi/3
    for (x, mu), e in edges.items():
        phase = angle*(x[0]-x[1]) if mu == 2 else angle*(x[1]-x[0]) if mu == 3 else 0.
        field[e] = qexp(np.array([0., 0., phase]))
    hol, _, force = gradients(field, faces)
    outgoing, _ = star(edges, (1, 0, 0, 0), n)
    count = np.isin(faces, outgoing).sum(axis=1)
    rows = []
    for e in outgoing:
        selected = faces[(count == 1) & np.any(faces == e, axis=1)]
        h, _, g = gradients(field, selected)
        real = float(h[:, 0].sum())
        staple_norm = math.sqrt(real*real+float(g[e]@g[e]))
        assert len(selected) == 3 and staple_norm < 5e-14
        rows.append(dict(external_face_sum=real, external_staple_norm=staple_norm))
    maximum_force = float(np.linalg.norm(force, axis=1).max())
    assert maximum_force < 5e-14
    expected = np.array([1., -.5, -.5, -.5, -.5, 1.])
    assert np.max(abs(hol[:, 0]-np.tile(expected, len(sites)))) < 2e-14
    return dict(side=n, maximum_action_force=maximum_force, partial_staples=rows,
                minimum_pair_rank=3, pair_01_trace=1.,
                configuration_probability_or_low_state_weight_computed=False)


def orbit_fields(data, field, axes, count=256):
    angles = math.pi*np.arange(count)/count
    q = qexp(angles[:, None, None]*axes[None])
    orbit = np.broadcast_to(field, (count, len(field), 4)).copy()
    out = data['outgoing']
    orbit[:, out] = qmul(qmul(q[:, 0, None], orbit[:, out]), q[:, 1:])
    return orbit


def vector_score(orbit, faces, e):
    values = orbit[:, faces]
    answer = []
    for color in range(3):
        delta_link = qmul(np.eye(4)[color+1], orbit[:, e])
        derivative_values = values.copy()
        for slot in range(4):
            mask = faces[:, slot] == e
            derivative_values[:, mask, slot] = delta_link[:, None]
        answer.append(-np.sum(face_value(derivative_values)[:, :, 0], axis=1))
    return np.stack(answer, axis=1)


def conditional_response_checks(data):
    rng = np.random.default_rng(2026111503)
    e, faces = data['e'], data['faces']
    e_faces = faces[np.any(faces == e, axis=1)]
    # A GI degree-three polynomial of plaquette traces, not a first harmonic.
    observable_faces = faces[[1, 2]]
    assert e not in observable_faces
    multiplicity = int(np.sum(np.any(data['selected'] == e, axis=1)))
    assert multiplicity == 1
    rows, finite_difference_rows, averages = [], [], []
    for width in [.1, .7, 1.8]:
        field = qexp(width*rng.normal(size=(len(data['center']), 3)))
        for beta in [.2, 3.]:
            responses, budgets, factors = [], [], []
            for trial in range(8):
                axes = rng.normal(size=(5, 3))
                axes /= np.linalg.norm(axes, axis=1)[:, None]
                orbit = orbit_fields(data, field, axes)
                action = np.sum(1-face_value(orbit[:, data['selected']])[:, :, 0], axis=1)
                b = (action[0]-action[128])/2
                c = action[64]-(action[0]+action[128])/2
                radius = math.hypot(b, c)
                kappa = beta*radius
                weight = np.exp(-beta*(action-action.min()))
                weight /= weight.sum()
                hol = face_value(orbit[:, observable_faces])[:, :, 0]
                f = hol[:, 0]**2*hol[:, 1]+.17*hol[:, 0]*hol[:, 1]**2
                score = vector_score(orbit, e_faces, e)
                centered_f, centered_score = f-weight@f, score-weight@score
                variance = float(weight@(centered_f**2))
                covariance = (weight*centered_f)@centered_score
                score_covariance = (centered_score.T*weight)@centered_score
                score_norm = float(np.linalg.eigvalsh(score_covariance)[-1])
                bound = multiplicity**2*min(1., 1/kappa) if kappa else multiplicity**2
                assert score_norm <= bound+1e-12
                assert float(covariance@covariance) <= variance*score_norm+1e-13
                # Exact projection-variance identity on this actual Gibbs orbit.
                projection_form = float(weight@(f*centered_f))
                assert abs(projection_form-variance) < 1e-13
                response = -beta*covariance
                q = min(beta, 1/radius) if radius else beta
                responses.append(response)
                budgets.append(variance)
                factors.append(q)
                rows.append(dict(width=width, beta=beta, trial=trial, circle_variance=variance,
                                 vector_score_covariance_norm=score_norm, norm_upper_bound=bound,
                                 projection_identity_error=abs(projection_form-variance)))
                if trial == 0:
                    derivatives = []
                    step = 2e-5
                    for color in range(3):
                        means = []
                        for sign in [-1, 1]:
                            moved = orbit.copy()
                            tangent = np.zeros(3)
                            tangent[color] = sign*step
                            moved[:, e] = qmul(qexp(tangent), moved[:, e])
                            energy = np.sum(1-face_value(moved[:, data['selected']])[:, :, 0], axis=1)
                            w = np.exp(-beta*(energy-energy.min()))
                            means.append(float(w@f/w.sum()))
                        derivatives.append((means[1]-means[0])/(2*step))
                    error = float(np.linalg.norm(np.array(derivatives)-response))
                    assert error < 2e-8
                    finite_difference_rows.append(dict(width=width, beta=beta,
                                                      covariance_response=response.tolist(),
                                                      direct_response=derivatives, error=error))
            actual = float(np.mean(responses, axis=0)@np.mean(responses, axis=0))
            bound = multiplicity**2*beta*float(np.mean(factors))*float(np.mean(budgets))
            assert actual <= bound+1e-13
            averages.append(dict(width=width, beta=beta, finite_axis_squared_response=actual,
                                 finite_axis_Cauchy_bound=bound,
                                 finite_axis_average_is_full_Haar_average=False))
    counts = np.zeros(len(data['center']), dtype=int)
    np.add.at(counts, data['selected'].ravel(), 1)
    exterior = [e for e in range(len(counts)) if e not in data['outgoing']]
    total = int(np.sum(counts[exterior]**2))
    assert total == 72
    return dict(actual_circle_cases=rows, direct_exterior_derivatives=finite_difference_rows,
                finite_axis_Cauchy_checks=averages, summed_exterior_multiplicity_squared=total,
                full_interacting_Wilson_integral_numerically_computed=False)


def strengthened_circle_checks():
    hardy, variance_rows = [], []
    a0 = 2*math.pi**2
    for kappa in [.1, 1., 10., 100., 1000.]:
        for x in [.001, .05, .3, math.pi/2, math.pi-.3, math.pi-.01]:
            # Both shifted integrands are <=1, avoiding exp(+/-kappa) overflow.
            first = quad(lambda u: math.exp(kappa*(math.cos(u)-math.cos(x))),
                         x, math.pi, epsabs=1e-13)[0]
            second = quad(lambda v: math.exp(kappa*(math.cos(x)-math.cos(v))),
                          0, x, epsabs=1e-13)[0]
            actual = first*second
            bound = math.pi**2/(2*kappa)
            assert actual <= bound+1e-12
            hardy.append(dict(kappa=kappa, x=x, Hardy_product=actual, proved_upper_bound=bound))
        weight = lambda t: math.exp(kappa*(math.cos(t)-1))
        normal = quad(weight, -math.pi, math.pi, points=[0.], epsabs=1e-13)[0]
        def avg(f):
            return quad(lambda t: f(t)*weight(t), -math.pi, math.pi,
                        points=[0.], epsabs=1e-12)[0]/normal
        for phase in [0., .4]:
            f = lambda t: math.sin(3*t+phase)+.3*math.cos(4*t)
            df = lambda t: 3*math.cos(3*t+phase)-1.2*math.sin(4*t)
            variance = avg(lambda t: f(t)**2)-avg(f)**2
            energy = avg(lambda t: df(t)**2)
            cp = min(1., a0/kappa)
            assert variance <= cp*energy+1e-12
            variance_rows.append(dict(kappa=kappa, phase=phase, variance=variance,
                                      energy=energy, proved_Poincare_constant=cp))
    actual_integral = (quad(lambda u: 1., 0, 1)[0]
                       +quad(lambda u: 1/u, 1, a0)[0]
                       +quad(lambda u: a0/(u*u), a0, math.inf)[0])
    assert abs(actual_integral-(2+math.log(a0))) < 1e-12
    return dict(Hardy_products=hardy, circle_Poincare_checks=variance_rows,
                integrable_response_weight=actual_integral,
                summed_gradient_bound_coefficient=288*math.pi*(2+math.log(a0)))


def main():
    data = setup()
    print(json.dumps(dict(status='passed', ellipsoid_reciprocal_distance=reciprocal_distance_checks(),
                         Wilson_pair_coefficients=pair_coefficient_checks(data),
                         genuine_degenerate_staple_example=all_partial_staples_zero_example(),
                         conditional_response=conditional_response_checks(data),
                         stronger_circle_and_gradient_bound=strengthened_circle_checks(),
                         global_axis_density_bound=math.pi/2,
                         global_L2_response_bound_proved_analytically=True,
                         linear_beta_gradient_bound_proved_analytically=True,
                         bound_uses_supremum_derivatives=False,
                         interacting_star_gap_proved=False,
                         physical_mass_gap_proved=False, lean_verified=False), indent=2))


if __name__ == '__main__':
    main()
