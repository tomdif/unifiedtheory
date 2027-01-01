#!/usr/bin/env python3
"""Check exact Wilson line averaging and the surviving singlet channel.

Quadrature samples conditional tilted-Haar fibers, not the full Wilson
law. Gaussian eigenfunctions below test only the abstract projection
identities. No physical spectrum is computed.
"""
import json
import math

import numpy as np
import sympy as s
from scipy.special import ive

from probe_yang_mills_covariant_noise import face_value, geometry
from probe_yang_mills_linearized_blocking import qexp, qinv, qmul


ONE = np.array([1., 0., 0., 0.])
BASIS = np.array([
    np.diag([1., -1., 0.])/math.sqrt(2),
    np.diag([1., 1., -2.])/math.sqrt(6),
    [[0., 1/math.sqrt(2), 0.], [1/math.sqrt(2), 0., 0.], [0., 0., 0.]],
    [[0., 0., 1/math.sqrt(2)], [0., 0., 0.], [1/math.sqrt(2), 0., 0.]],
    [[0., 0., 0.], [0., 0., 1/math.sqrt(2)], [0., 1/math.sqrt(2), 0.]],
])


def rotations(q):
    r, v = q[..., 0], q[..., 1:]
    result = (r*r-np.sum(v*v, axis=-1))[..., None, None]*np.eye(3)
    result += 2*v[..., :, None]*v[..., None, :]
    cross = np.zeros_like(result)
    cross[..., 0, 1], cross[..., 0, 2] = -v[..., 2], v[..., 1]
    cross[..., 1, 0], cross[..., 1, 2] = v[..., 2], -v[..., 0]
    cross[..., 2, 0], cross[..., 2, 1] = -v[..., 1], v[..., 0]
    return result+2*r[..., None, None]*cross


def spin2(rotation):
    return np.einsum('aij,...ik,bkl,...jl->...ab', BASIS, rotation, BASIS, rotation, optimize=True)


def quadrature(kappa, peak):
    # Chebyshev second-kind quadrature for the normalized S3 class angle.
    count = 192
    theta = np.pi*np.arange(1, count+1)/(count+1)
    radial = 2*np.sin(theta)**2/(count+1)*np.exp(kappa*(np.cos(theta)-1))
    radial /= radial.sum()
    z, wz = np.polynomial.legendre.leggauss(4)
    phi = 2*np.pi*np.arange(8)/8
    axes = np.array([[math.sqrt(1-v*v)*math.cos(p), math.sqrt(1-v*v)*math.sin(p), v]
                     for v in z for p in phi])
    wa = np.repeat(wz/2/8, 8)
    center = np.concatenate([np.broadcast_to(np.cos(theta)[:, None, None], (count, len(axes), 1)),
                             np.sin(theta)[:, None, None]*axes[None, :, :]], axis=2)
    points = qmul(peak, center.reshape(-1, 4))
    weights = (radial[:, None]*wa[None, :]).ravel()
    rot = rotations(points)
    mean_rot = np.einsum('n,nij->ij', weights, rot)
    mean_tensor = np.einsum('n,nij,nkl->ikjl', weights, rot, rot, optimize=True).reshape(9, 9)
    mean_spin2 = BASIS.reshape(5, 9)@mean_tensor@BASIS.reshape(5, 9).T
    return points, weights, rot, mean_rot, mean_tensor, mean_spin2


def coefficients(kappa):
    if kappa == 0:
        return 0., 0., 0.
    return tuple(float(ive(order, kappa)/ive(1, kappa)) for order in [2, 3, 5])


def one_link_checks():
    rng = np.random.default_rng(2026111510)
    k = s.symbols('k', positive=True)
    lower = k/(k+4)
    assert s.simplify(1-3*lower/k-lower**2-s.diff(lower, k)-5*k/(k+4)**2) == 0
    for kappa in np.geomspace(1e-6, 1e5, 200):
        a, c1, c2 = coefficients(kappa)
        assert a >= kappa/(kappa+4)-1e-13
        assert 0 <= c2 <= c1+1e-14 <= kappa/(kappa+4)+1e-13
    rows, state_rows = [], []
    singlet = np.eye(3).ravel()/math.sqrt(3)
    for kappa in [0., .05, .5, 2., 8., 32., 128.]:
        for centered in [True, False]:
            peak = ONE if centered else qexp(rng.normal(size=3))
            points, weights, rot, mean_rot, tensor, mean_spin2 = quadrature(kappa, peak)
            a, c1, c2 = coefficients(kappa)
            e1 = float(np.max(abs(mean_rot-c1*rotations(peak))))
            e2 = float(np.max(abs(mean_spin2-c2*spin2(rotations(peak)))))
            singlet_error = float(np.max(abs(tensor@singlet-singlet)))
            assert max(e1, e2, singlet_error) < 3e-13
            if centered:
                actual = np.linalg.eigvalsh((tensor+tensor.T)/2)
                predicted = np.sort([1.]+[c1]*3+[c2]*5)
                assert np.max(abs(actual-predicted)) < 3e-13
            endpoint_a, endpoint_b = rng.normal(size=(2, 3))
            endpoint_a /= np.linalg.norm(endpoint_a)
            endpoint_b /= np.linalg.norm(endpoint_b)
            observable = np.einsum('i,nij,j->n', endpoint_a, rot, endpoint_b)
            t = rng.normal(size=4)
            t /= np.linalg.norm(t)
            coordinate = points@t
            for epsilon in [.001, .05, .25]:
                value = 1+epsilon*coordinate
                norm2 = float(weights@(value*value))
                mean = float(weights@value)
                variance = max(0., norm2-mean*mean)
                energy = float(weights@(epsilon**2*(1-coordinate**2)))
                assert variance <= energy/3+1e-14
                actual = abs(float(weights@(value*value*observable)))/norm2
                proved = c1+2*math.sqrt(energy/(3*norm2))
                assert actual <= proved+1e-13
                state_rows.append(dict(kappa=kappa, centered=centered, epsilon=epsilon,
                                       weighted_transport=actual, proved_bound=proved,
                                       scalar_Rayleigh=energy/norm2))
            rows.append(dict(kappa=kappa, centered=centered, adjoint_coefficient=c1,
                             spin2_coefficient=c2, elementary_upper=kappa/(kappa+4),
                             adjoint_error=e1, spin2_error=e2,
                             singlet_eigenvalue=1., singlet_error=singlet_error))
    return dict(ODE_identity_verified=True, ratio_checks=200,
                matrix_quadratures=rows, fiber_state_weight_checks=state_rows)


def shifted(x, mu, n):
    y = list(x)
    y[mu] = (y[mu]+1) % n
    return tuple(y)


def staple(field, faces, e):
    touching = faces[np.any(faces == e, axis=1)]
    assert len(touching) == 6
    local = field[touching].copy()
    slots = touching == e
    result = np.zeros(4)
    for j in range(4):
        local[slots] = np.eye(4)[j]
        result[j] = np.sum(face_value(local)[:, 0])
    return result


def endpoint_vector(field, edges, time, n):
    x = (time, 0, 0, 0)
    face = [edges[x, 1], edges[shifted(x, 1, n), 2],
            edges[shifted(x, 2, n), 1], edges[x, 2]]
    return face_value(field[np.array(face)])[1:]


def transport(field, path):
    result = ONE.copy()
    for e in path:
        result = qmul(result, field[e])
    return rotations(result)


def actual_Wilson_line_checks():
    rng = np.random.default_rng(2026111511)
    rows = []
    for n, length, beta in [(4, 1, .2), (4, 3, 1.), (6, 3, 2.), (6, 5, 5.)]:
        sites, edges, faces, _ = geometry(n)
        field = qexp(.6*rng.normal(size=(len(edges), 3)))
        path = [edges[(t, 0, 0, 0), 0] for t in range(length)]
        incidence = np.isin(faces, path).sum(axis=1)
        assert np.max(incidence) == 1
        assert np.count_nonzero(incidence) == 6*length
        staples = np.array([staple(field, faces, e) for e in path])
        assert np.max(np.linalg.norm(staples, axis=1)) <= 6+1e-14
        moved = field.copy()
        moved[path] = qexp(rng.normal(size=(length, 3)))
        rebuilt = np.array([staple(moved, faces, e) for e in path])
        assert np.max(abs(staples-rebuilt)) < 2e-14
        actual_action_change = float(np.sum(face_value(field[faces])[:, 0]
                                             -face_value(moved[faces])[:, 0]))
        predicted_change = -float(np.sum(staples*(moved[path]-field[path])))
        action_error = abs(actual_action_change-predicted_change)
        assert action_error < 1e-11
        a = endpoint_vector(field, edges, 0, n)
        b = endpoint_vector(field, edges, length, n)
        product1, product2, product_tensor = np.eye(3), np.eye(5), np.eye(9)
        peaks, c1_product, c2_product = ONE.copy(), 1., 1.
        for vector in staples:
            norm = np.linalg.norm(vector)
            peak, kappa = vector/norm, beta*norm
            _, _, _, mean1, tensor, mean2 = quadrature(kappa, peak)
            product1 = product1@mean1
            product2 = product2@mean2
            product_tensor = product_tensor@tensor
            peaks = qmul(peaks, peak)
            _, c1, c2 = coefficients(kappa)
            c1_product *= c1
            c2_product *= c2
        scalar_mean = float(a@product1@b)
        predicted_mean = float(c1_product*(a@rotations(peaks)@b))
        amp = float((a@a)*(b@b)/3)
        qa = np.einsum('aij,i,j->a', BASIS, a, a)
        qb = np.einsum('aij,i,j->a', BASIS, b, b)
        second = float(np.outer(a, a).ravel()@product_tensor@np.outer(b, b).ravel())
        spin2_second = amp+float(qa@product2@qb)
        predicted_second = amp+float(c2_product*(qa@spin2(rotations(peaks))@qb))
        rho = 3*beta/(3*beta+2)
        assert abs(scalar_mean-predicted_mean) < 2e-13
        assert max(abs(second-spin2_second), abs(second-predicted_second)) < 2e-13
        assert abs(scalar_mean) <= rho**length+1e-14
        assert abs(second-amp) <= (2/3)*rho**length+1e-14
        before = float(a@transport(field, path)@b)
        gauges = {x:qexp(rng.normal(size=3)) for x in sites}
        transformed = field.copy()
        for (x, mu), e in edges.items():
            transformed[e] = qmul(qmul(gauges[x], field[e]), qinv(gauges[shifted(x, mu, n)]))
        after = float(endpoint_vector(transformed, edges, 0, n)
                      @transport(transformed, path)
                      @endpoint_vector(transformed, edges, length, n))
        gauge_error = abs(before-after)
        assert gauge_error < 2e-13
        rows.append(dict(side=n, path_length=length, beta=beta,
                         touching_faces=6*length, action_factorization_error=action_error,
                         conditional_transport=scalar_mean, exponential_upper=rho**length,
                         conditional_squared_transport=second, surviving_singlet=amp,
                         spin2_reconstruction_error=abs(second-predicted_second),
                         gauge_invariance_error=gauge_error))
    return rows


def Gaussian_projection_identity_checks():
    # General Gibbs identities only; this does not model the actual Wilson state.
    rows = []
    low_vector = np.array([1., 1.])/math.sqrt(2)
    for eigenvalue in [.3, .03, .003, .0003]:
        projector = np.outer(low_vector, low_vector)
        precision = eigenvalue*projector+(np.eye(2)-projector)
        covariance = np.linalg.inv(precision)
        v0, v1 = low_vector
        a = v1-v0*precision[0, 1]/precision[0, 0]
        c = a-v1
        v_y = covariance[1, 1]
        v_x_given_y = 1/precision[0, 0]
        for degree in [1, 2]:
            if degree == 1:
                var_f = a*a*v_y
                var_h = v0*v0*v_x_given_y
                df2, response2, cross = a*a, c*c, a*c
                inside, outside_var = v0*v0, 0.
            else:
                var_f = 2*a**4*v_y**2
                var_h = 2/eigenvalue**2-var_f
                df2 = 4*a**4*v_y
                response2, cross = 4*a*a*c*c*v_y, 4*a**3*c*v_y
                inside = 4*v0*v0/eigenvalue
                outside_var = 4*v1*v1*v0*v0*v_x_given_y
            lam = degree*eigenvalue
            error1 = abs(lam*var_f-(df2-cross))
            error2 = abs(lam*var_h-(inside+outside_var+response2-cross))
            scale = 1+inside+outside_var+df2+response2+abs(cross)
            assert max(error1,error2)/scale < 2e-12
            rows.append(dict(Gaussian_low_mode=eigenvalue, polynomial_degree=degree,
                             projected_identity_relative_error=error1/scale,
                             residual_identity_relative_error=error2/scale))
    return rows


def main():
    print(json.dumps(dict(status='passed', one_link=one_link_checks(),
                         actual_Wilson_conditional_lines=actual_Wilson_line_checks(),
                         general_projection_identity_checks=Gaussian_projection_identity_checks(),
                         exact_law_line_decay_proved=True,
                         low_scalar_Rayleigh_weight_extension_proved=True,
                         neutral_amplitude_decay_proved=False,
                         full_Wilson_measure_sampled=False,
                         Wilson_low_eigenfunction_computed=False,
                         physical_mass_gap_proved=False,
                         physical_gaplessness_proved=False,
                         lean_verified=False), indent=2))


if __name__ == '__main__':
    main()
