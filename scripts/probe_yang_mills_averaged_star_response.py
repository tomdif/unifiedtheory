#!/usr/bin/env python3
"""Check the matched-family averaged response under the actual Wilson law.

The all-beta bounds and limit are proved in AveragedStarResponse.txt.
The open-set estimate has logarithmic beta cost and restricted observables.
No low-state sequence or physical gap is computed.
"""
import itertools
import json
import math

import numpy as np
from scipy.integrate import quad
from scipy.special import ive

from probe_yang_mills_covariant_noise import face_value, geometry
from probe_yang_mills_energy_generator import gradients
from probe_yang_mills_linearized_blocking import qexp, qmul
from probe_yang_mills_star_overlap import star


def setup():
    sites, edges, faces, _ = geometry(4)
    center = np.zeros((len(edges), 4))
    for (x, mu), e in edges.items():
        center[e, 0] = (-1)**(x[mu]*sum(x[nu] for nu in range(4) if nu != mu))
    outgoing, incoming = star(edges, (1, 0, 0, 0))
    planes = list(itertools.combinations(range(4), 2))
    def p(x, plane):
        return 6*sites.index(x)+planes.index(plane)
    return dict(center=center, edges=edges, faces=faces, outgoing=outgoing,
                incoming=incoming, selected=faces[np.any(np.isin(faces, outgoing), axis=1)],
                e=edges[(0, 1, 0, 0), 0], f=edges[(1, 0, 0, 3), 1],
                p=p((0, 0, 0, 0), (0, 1)), q=p((1, 0, 0, 3), (1, 3)),
                p0=p((0, 0, 0, 0), (0, 2)))


def matched_field(data, t):
    field = data['center'].copy()
    ef = [data['e'], data['f']]
    field[ef] = qmul(field[ef], qexp(np.array([0., 0., -t])))
    return field


def block_cancellation_checks(data):
    rng = np.random.default_rng(2026111464)
    out, faces = data['outgoing'], data['faces']
    rows = []
    for t in [.001, .3, math.pi/2, 2.2]:
        field = matched_field(data, t)
        _, _, force = gradients(field, faces)
        assert np.max(abs(force[out])) == 0
        worst_action = worst_pair = worst_formula = 0.
        for _ in range(12):
            v = qexp(rng.normal(size=(4, 3)))
            reference = data['center'].copy()
            moved = field.copy()
            reference[out] = moved[out] = qmul(data['center'][out], v)
            before = np.sum(1-face_value(reference[data['selected']])[:, 0])
            after = np.sum(1-face_value(moved[data['selected']])[:, 0])
            pair = 1-face_value(moved[faces[[data['p'], data['q']]]])[:, 0]
            expected = float(qmul(v[1], qexp(np.array([0., 0., t])))[0])
            worst_action = max(worst_action, float(abs(after-before)))
            worst_pair = max(worst_pair, float(abs(pair.sum()-2)))
            worst_formula = max(worst_formula, float(np.max(abs(pair-[1-expected, 1+expected]))))
        assert worst_action < 2e-14 and worst_pair < 2e-15 and worst_formula < 2e-15
        rows.append(dict(t=t, arbitrary_block_samples=12, conditional_action_error=worst_action,
                         cancelling_face_error=worst_pair, individual_face_formula_error=worst_formula))
    return rows


def circle_coefficients(data, axes, t):
    field = matched_field(data, t)
    out, faces, e = data['outgoing'], data['faces'], data['e']
    ef = faces[np.any(faces == e, axis=1)]
    actions, observables, scores = [], [], []
    for alpha in [0., math.pi/2, math.pi/4]:
        q = qexp(alpha*axes)
        moved = field.copy()
        moved[out] = qmul(qmul(q[0], moved[out]), q[1:])
        actions.append(float(np.sum(1-face_value(moved[data['selected']])[:, 0])))
        observables.append(float(face_value(moved[faces[data['p0']]])[0]))
        # e lies in the k subgroup, so left and right k derivatives coincide.
        _, _, grad = gradients(moved, ef)
        scores.append(float(grad[e, 2]))
    def coefficients(values):
        a, b = (values[0]+values[1])/2, (values[0]-values[1])/2
        return np.array([a, b, values[2]-a])
    return coefficients(actions), coefficients(observables), coefficients(scores)


def r_prime(kappa):
    kappa = abs(kappa)
    if kappa < 1e-5:
        return .5-3*kappa*kappa/16+5*kappa**4/96
    ratio = float(ive(1, kappa)/ive(0, kappa))
    return 1-ratio/kappa-ratio*ratio


def response_and_rotation_checks(data):
    rng = np.random.default_rng(2026111465)
    # These four proper rotations annihilate every vector average exactly.
    rotations = [np.diag(v) for v in [(1, 1, 1), (1, -1, -1), (-1, 1, -1), (-1, -1, 1)]]
    assert np.max(abs(sum(rotations))) == 0
    assert all(abs(np.linalg.det(r)-1) < 1e-15 for r in rotations)
    rows, quadratures = [], []
    for trial in range(8):
        axes = rng.normal(size=(5, 3))
        axes /= np.linalg.norm(axes, axis=1)[:, None]
        h = -3*axes[1]+axes[2]+axes[3]+axes[4]
        signs = [-1, 1, 1, 1]
        b = .5*float(axes[0]@h)
        b += .5*sum(signs[i]*signs[j]*float(axes[i+1]@axes[j+1])
                    for i, j in itertools.combinations(range(4), 2))
        v1, v2 = (1+float(axes[0]@axes[2]))/2, (1+float(axes[0]@axes[3]))/2
        for t in [.001, .3, 1.2]:
            response = {beta: [] for beta in [.1, 3., 50.]}
            coefficient_error = 0.
            for rotation in rotations:
                rotated = axes@rotation.T
                a_coeff, f_coeff, score = circle_coefficients(data, rotated, t)
                predicted_score = -math.sin(t)*v1+.5*math.cos(t)*float(np.cross(rotated[0], rotated[2])[2])
                coefficient_error = max(coefficient_error, abs(a_coeff[1]-b), abs(a_coeff[2]),
                                        abs(f_coeff[1]-v2), abs(f_coeff[2]), abs(score[1]-predicted_score))
                assert abs(score[1]) <= 1+2e-15
                for beta in response:
                    response[beta].append(-beta*f_coeff[1]*score[1]*r_prime(beta*b))
                if trial == 0 and t == .3 and rotation is rotations[0]:
                    for beta in [.1, 3.]:
                        # Independent integration of the actual conditional
                        # circle law, retaining the score's constant/sine parts.
                        def weight(theta):
                            return math.exp(-beta*b*math.cos(theta)-abs(beta*b))
                        norm = quad(weight, 0, 2*math.pi, epsabs=1e-13)[0]
                        def avg(function):
                            return quad(lambda theta: function(theta)*weight(theta),
                                        0, 2*math.pi, epsabs=1e-13)[0]/norm
                        f = lambda theta: f_coeff[0]+f_coeff[1]*math.cos(theta)+f_coeff[2]*math.sin(theta)
                        ds = lambda theta: score[0]+score[1]*math.cos(theta)+score[2]*math.sin(theta)
                        direct = -beta*(avg(lambda theta: f(theta)*ds(theta))-avg(f)*avg(ds))
                        expected = -beta*v2*predicted_score*r_prime(beta*b)
                        assert abs(direct-expected) < 3e-13
                        quadratures.append(dict(beta=beta, actual_circle_response=direct,
                                                exact_response=expected, error=abs(direct-expected)))
            assert coefficient_error < 2e-14
            for beta, values in response.items():
                exact = beta*math.sin(t)*v1*v2*r_prime(beta*b)
                average = float(np.mean(values))
                assert abs(average-exact) < 2e-14
                rows.append(dict(trial=trial, t=t, beta=beta, rotation_average=average,
                                 exact_rotation_average=exact, error=abs(average-exact),
                                 full_Wilson_coefficient_error=coefficient_error))
    return dict(exact_four_rotation_cases=rows, independent_circle_integrals=quadratures)


def azimuth_and_limit_checks():
    rng = np.random.default_rng(2026111466)
    errors = []
    for _ in range(30):
        axes = rng.normal(size=(4, 3))
        axes /= np.linalg.norm(axes, axis=1)[:, None]
        h = -3*axes[0]+axes[1]+axes[2]+axes[3]
        u = h/np.linalg.norm(h)
        e1 = np.cross(u, [1., 0., 0.])
        if np.linalg.norm(e1) < .1:
            e1 = np.cross(u, [0., 1., 0.])
        e1 /= np.linalg.norm(e1)
        e2 = np.cross(u, e1)
        for q in [-1., -.4, 0., .7, 1.]:
            theta = 2*math.pi*np.arange(16)/16
            n0 = q*u+math.sqrt(1-q*q)*(np.cos(theta)[:, None]*e1+np.sin(theta)[:, None]*e2)
            direct = np.mean((1+n0@axes[1])*(1+n0@axes[2]))/4
            a, b = float(u@axes[1]), float(u@axes[2])
            exact = (1+q*(a+b)+q*q*a*b+(1-q*q)/2*(float(axes[1]@axes[2])-a*b))/4
            assert 0 <= exact+1e-15 <= 1+2e-15
            assert abs(direct-exact) < 3e-16
            errors.append(abs(direct-exact))
    axes = np.array([[0., 0., 1.], [1., 0., 0.], [0., 1., 0.], [-1., 0., 0.]])
    w, h = -axes[0]+axes[1]+axes[2]+axes[3], -3*axes[0]+axes[1]+axes[2]+axes[3]
    a, b = (float(w@w)-4)/4, np.linalg.norm(h)/2
    q0, u = -a/b, h/np.linalg.norm(h)
    c, d = float(u@axes[1]), float(u@axes[2])
    p = (1+q0*(c+d)+q0*q0*c*d+(1-q0*q0)/2*(float(axes[1]@axes[2])-c*d))/4
    assert a == -.5 and abs(a) < b and abs(p-11/40) < 1e-16
    return dict(azimuth_cases=len(errors), maximum_polynomial_error=max(errors),
                positive_limit_witness=dict(A=a, B=float(b), q0=float(q0), P=float(p)),
                full_susceptibility_limit_numerically_computed=False)


def general_density_checks(data):
    rng = np.random.default_rng(2026111467)
    out, selected = data['outgoing'], data['selected']
    counts = np.isin(selected, out).sum(axis=1)
    axes = rng.normal(size=(5, 3))
    axes /= np.linalg.norm(axes, axis=1)[:, None]
    rows = []
    for width in [0., .03, .2, .8, 1.7]:
        field = qmul(qexp(width*rng.normal(size=(len(data['center']), 3))), data['center'])
        traces = face_value(field[selected])[:, 0]
        s0 = float(np.sum(1-traces))
        def b_value(directions):
            pure_q = np.concatenate([np.zeros((5, 1)), directions], axis=1)
            moved = field.copy()
            moved[out] = qmul(qmul(pure_q[0], moved[out]), pure_q[1:])
            s_half = float(np.sum(1-face_value(moved[selected])[:, 0]))
            return (s0-s_half)/2
        def v_value(directions):
            result = []
            for k in range(3):
                plus, minus = directions.copy(), directions.copy()
                plus[0], minus[0] = np.eye(3)[k], -np.eye(3)[k]
                result.append((b_value(plus)-b_value(minus))/2)
            return np.array(result)
        for i, e in enumerate(out):
            a_i = float(np.sum(traces[(counts == 1) & np.any(selected == e, axis=1)]))
            matrix = np.empty((3, 3))
            for k in range(3):
                plus, minus = axes.copy(), axes.copy()
                plus[i+1], minus[i+1] = np.eye(3)[k], -np.eye(3)[k]
                matrix[:, k] = (v_value(plus)-v_value(minus))/2
            singular = np.linalg.svd(matrix, compute_uv=False)
            error = abs(float(singular[-1])-abs(a_i)/2)
            assert error < 5e-14
            assert abs(singular[0]-singular[1]) < 5e-14
            rows.append(dict(width=width, direction=i, external_three_face_sum=a_i,
                             extracted_smallest_singular_value=float(singular[-1]),
                             predicted_smallest_singular_value=abs(a_i)/2, error=error))
    spherical_rows = []
    for radius in [1., 3.]:
        for distance in [0., .1, .9, 1., 1.2, 3., 4.]:
            actual = quad(lambda s: .5/math.sqrt(radius*radius+distance*distance+2*radius*distance*s),
                          -1, 1, epsabs=1e-12)[0]
            exact = 1/max(radius, distance)
            assert abs(actual-exact) < 2e-12
            spherical_rows.append(dict(radius=radius, distance=distance, integral=actual,
                                       exact=exact, error=abs(actual-exact)))
    layer_rows = []
    for a in [.1, 1., 2., 3.]:
        for beta in [.01, 1., 10., 1e4]:
            threshold = 2/a
            exact = beta if beta <= threshold else threshold*(1+math.log(beta/threshold))
            actual = quad(lambda s: min(1., threshold/s), 0, beta,
                          points=[threshold] if threshold < beta else None, epsabs=1e-10)[0]
            assert abs(actual-exact) < 5e-11
            layer_rows.append(dict(a=a, beta=beta, exact_bound=exact, integral=actual))
    covariance_rows = []
    for kappa in [.001, .1, 1., 10., 100.]:
        radial = r_prime(kappa)
        tangential = float(ive(1, kappa)/ive(0, kappa))/kappa
        assert 0 < radial <= tangential+1e-12 <= min(1., 1/kappa)+1e-12
        covariance_rows.append(dict(kappa=kappa, radial_variance=radial, tangential_variance=tangential))
    return dict(Wilson_coefficient_singular_values=rows, spherical_integrals=spherical_rows,
                logarithmic_layer_cake_integrals=layer_rows, circle_covariance=covariance_rows)


def general_observable_circle_checks():
    rows = []
    f = lambda theta: math.sin(3*theta)+.3*math.cos(4*theta)+.2*math.sin(7*theta)
    lipschitz = 3+4*.3+7*.2
    for kappa in [0., .1, 1., 10., 100., 1000.]:
        weight = lambda theta: math.exp(kappa*(math.cos(theta)-1))
        norm = quad(weight, -math.pi, math.pi, points=[0.], epsabs=1e-13)[0]
        def avg(g):
            return quad(lambda theta: g(theta)*weight(theta), -math.pi, math.pi,
                        points=[0.], epsabs=1e-12)[0]/norm
        moment = avg(lambda theta: theta*theta)
        factor = min(1., 1/kappa) if kappa else 1.
        assert moment <= math.pi**2*factor+1e-12
        variance = avg(lambda theta: f(theta)**2)-avg(f)**2
        assert variance <= math.pi**2*lipschitz**2*factor+1e-12
        for phase in [0., .7, math.pi/2]:
            score = lambda theta: math.cos(theta-phase)
            covariance = avg(lambda theta: f(theta)*score(theta))-avg(f)*avg(score)
            assert abs(covariance) <= math.pi*lipschitz*factor+1e-12
        rows.append(dict(kappa=kappa, squared_geodesic_moment=moment,
                         proved_moment_bound=math.pi**2*factor, general_observable_variance=variance))
    return rows


def main():
    data = setup()
    print(json.dumps(dict(status='passed', matched_block_cancellation=block_cancellation_checks(data),
                         actual_averaged_response=response_and_rotation_checks(data),
                         conditional_azimuth=azimuth_and_limit_checks(),
                         general_open_set_bound=general_density_checks(data),
                         general_observable_circle=general_observable_circle_checks(),
                         uniform_response_coefficient_bound=2/3,
                         whole_matched_family_bound_proved=True,
                         open_set_logarithmic_response_bound_proved=True,
                         open_set_beta_uniform_response_bound_proved=False,
                         smooth_observable_Lipschitz_response_bound_proved=True,
                         low_state_weighted_response_bound_proved=False,
                         interacting_global_gap_proved=False,
                         physical_mass_gap_proved=False, lean_verified=False), indent=2))


if __name__ == '__main__':
    main()
