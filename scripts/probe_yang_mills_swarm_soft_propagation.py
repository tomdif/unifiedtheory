#!/usr/bin/env python3
"""Restored soft-coordinate geometry and its quartic-scale kinetic cost.

Tests an exact change of local quotient coordinates and a controlled
quadratic reference coefficient, not the full interacting vacuum.
"""
import json
import math

import numpy as np
from scipy import linalg
from threadpoolctl import threadpool_limits

from probe_yang_mills_connected_cubic import ROOT
from probe_yang_mills_swarm_nonflat_measure import model, augmented, b_matrix, real_covariance
from probe_yang_mills_flat_quotient_geometry import constant_symbols, hard_project
from probe_yang_mills_linearized_blocking import qexp, qmul, qinv
from check_yang_mills_transverse_jacobian import cross, quaternion_log


def transition(data, A):
    out = augmented(data, A); C, b = out['C'], out['b']
    T, K, Z, Q = data['T'], data['J'], data['Z'], data['Q']
    gauge = b@T-C@K
    soft = (b-C)@Z+T@(T+K).T@C@Z
    F = T.T@gauge; E = T.T@soft
    corrected = soft-gauge@linalg.solve(F, E, assume_a='sym')
    S = Z.T@corrected; H = Q.T@corrected
    schur = out['M'][-9:, -9:]-out['M'][-9:, :-9]@linalg.solve(out['M'][:-9, :-9], out['M'][:-9, -9:], assume_a='sym')
    error = float(np.max(abs(S-schur)))
    assert error < 3e-12
    B = out['B']; r = C@Z
    q = r.T@r/3+B.T@B
    normal_covectors = (b-C)@(Z-T@linalg.solve(F, E, assume_a='sym'))
    fixed_soft_metric = linalg.inv(normal_covectors.T@normal_covectors)
    moving_soft_metric = S.T@fixed_soft_metric@S
    return dict(soft=S, hard=H, q=q, R=out['R'], log_ratio=float(np.linalg.slogdet(S)[1]),
                Schur_error=error, fixed_soft_metric=fixed_soft_metric,
                moving_soft_metric=moving_soft_metric)


def gauge_fix(data, U):
    """Central logarithmic slice, using actual quaternion gauge transformations."""
    n, N = data['n'], data['N']; U = U.copy()
    for iteration in range(8):
        X = quaternion_log(U.reshape(-1, 4)).reshape(N, 3, 3)
        divergence = data['T'].T@X.ravel()
        if np.linalg.norm(divergence) < 2e-13:
            return X
        C = linalg.block_diag(*[cross(x) for x in X.reshape(-1, 3)])
        gauge = b_matrix(X)@data['T']-C@data['J']
        step = linalg.solve(data['T'].T@gauge, -divergence)
        xi = (data['W']@data['Gi']@step).reshape(n, n, n, 3)
        g = qexp(xi)
        source = g[..., None, :]
        target = np.stack([np.roll(g, -1, axis=mu) for mu in range(3)], axis=-2)
        U = qmul(qmul(source, U.reshape(n, n, n, 3, 4)), qinv(target)).reshape(N, 3, 4)
    raise AssertionError('Local central gauge fixing did not converge')


def coordinate_cases():
    rows = []; rng = np.random.default_rng(2026111704)
    for n in (2, 3):
        data = model(n, [0., 0., 0.]); N = n**3
        for amplitude in (.1, .3):
            A = (data['Q']@rng.normal(size=data['Q'].shape[1])).reshape(N, 3, 3)
            A *= amplitude/np.max(np.linalg.norm(A, axis=-1))
            exact = transition(data, A); dt = 2e-6
            finite_soft = np.zeros((9, 9)); finite_hard = np.zeros_like(exact['hard'])
            for j in range(9):
                tangent = np.eye(9)[j].reshape(3, 3)/math.sqrt(N)
                values = []
                for sign in (1, -1):
                    angles = sign*dt*tangent
                    moved_data = constant_symbols(n, angles)
                    moved = hard_project(moved_data, A)
                    U = qmul(qexp(angles)[None], qexp(moved))
                    X = gauge_fix(data, U)
                    values.append(X.ravel())
                derivative = (values[0]-values[1])/(2*dt)
                finite_soft[:, j] = data['Z'].T@derivative
                finite_hard[:, j] = data['Q'].T@derivative
            soft_error = float(np.max(abs(finite_soft-exact['soft'])))
            hard_error = float(np.max(abs(finite_hard-exact['hard'])))
            out = augmented(data, A)
            determinant = np.linalg.slogdet(out['M'])[1]-np.linalg.slogdet(out['M'][:-9, :-9])[1]
            det_error = abs(float(determinant)-exact['log_ratio'])
            assert soft_error < 4e-9 and hard_error < 4e-9 and det_error < 3e-12
            rows.append(dict(side=n, link_amplitude=amplitude,
                original_quaternion_soft_transition_error=soft_error,
                original_quaternion_hard_transition_error=hard_error,
                quotient_density_ratio_error=det_error, log_coordinate_Jacobian=exact['log_ratio']))
    return rows


def rotation_cases():
    rows = []; rng = np.random.default_rng(2026111705)
    for n in (2, 3):
        data = model(n, [0., 0., 0.]); N = n**3; Q = data['Q']
        covariance = Q.T@real_covariance(data)@Q
        eigen, vectors = linalg.eigh(covariance)
        soft = vectors[:, abs(eigen-eigen[-1]) < 1e-11]
        Psoft = soft@soft.T
        A = (Q@rng.normal(size=Q.shape[1])).reshape(N, 3, 3)
        A /= np.linalg.norm(A); epsilon = 1e-4
        plus, minus = transition(data, epsilon*A), transition(data, -epsilon*A)
        first = (plus['hard']-minus['hard'])/(2*epsilon)
        for j in range(9):
            zeta = np.eye(9)[j].reshape(3, 3)/math.sqrt(N)
            Z = np.tile(zeta, (N, 1, 1))
            C = linalg.block_diag(*[cross(z) for z in Z.reshape(-1, 3)])
            rotation = Q.T@C@Q
            expected = rotation@(Q.T@A.ravel())
            derivative_error = float(np.max(abs(first[:, j]-expected)))
            covariance_error = float(np.max(abs(rotation@covariance-covariance@rotation)))
            radial_error = float(np.max(abs(rotation@Psoft-Psoft@rotation)))
            assert derivative_error < 4e-9 and covariance_error < 3e-12 and radial_error < 3e-12
            rows.append(dict(side=n, direction=j, first_transition_rotation_error=derivative_error,
                vacuum_covariance_commutator_error=covariance_error,
                radial_lowest_band_commutator_error=radial_error))
    return rows


def expected_extra(n, beta=1.):
    p = 2*math.pi*np.indices((n, n, n))/n
    a = (4*np.sin(p/2)**2).reshape(3, -1)[:, 1:]
    lam = a.sum(axis=0); a2 = np.sum(a*a, axis=0)
    sigma = 1/(2*np.sqrt(lam+lam*lam/4)); N = n**3
    first = 4*float(sigma.sum())/(N*beta)
    second = 6*float(np.sum(sigma*(8-lam+a2/lam)/lam))/(N*beta)
    H = sum(1/j for j in range(1, n//2+1))
    total = first+second
    assert first <= 13/(4*beta)+2e-12
    assert second <= 39*H/(4*beta)+2e-12
    assert total <= 13*H/beta+2e-12
    return dict(side=n, beta=beta, Haar_constant_trace_term=first,
                mixed_gauge_constant_trace_term=second, expected_Q_extra=total,
                uniform_upper_bound=13*H/beta,
                isotropic_soft_kinetic_relative_quadratic_correction=total/3,
                log_coefficient_remainder=total*beta-12*math.log(n)/math.pi**2)


def expectation_cases():
    rows = [expected_extra(n, beta) for n in (2, 3, 4, 8, 16, 32, 64) for beta in (1., 100.)]
    dense = []
    for n in (2, 3):
        data = model(n, [0., 0., 0.]); covariance = real_covariance(data)
        ev, U = linalg.eigh(covariance); keep = ev > 1e-11
        factor = U[:, keep]*np.sqrt(ev[keep]); value = 0.
        for field in factor.T:
            X = field.reshape(n**3, 3, 3)
            C = linalg.block_diag(*[cross(x) for x in X.reshape(-1, 3)])
            B = data['J'].T@C@data['Z']
            value += 2*float(field@field)/(3*n**3)+float(np.sum(B*B))
        exact = expected_extra(n)['expected_Q_extra']; error = abs(value-exact)
        assert error < 3e-11
        dense.append(dict(side=n, independent_real_Gaussian_sum=value,
                          Fourier_sum=exact, error=error))
    return rows, dense


def soft_scale_cases():
    rows = []; omega = 2.; dimension = 9
    for beta in (10., 100., 1000.):
        for n in (2, 8, 32):
            kappa = beta*n**3; epsilon = kappa**(-1/3)
            # A normalized radial Gaussian test in z=kappa^(1/3)Y,
            # not a fictitious free zero-mode vacuum.
            overlap = (1+omega*epsilon/2)**(-dimension/2)
            kinetic = dimension*omega*epsilon/4
            quartic = 9*epsilon/omega**2
            remainder = kinetic-(1-overlap)
            upper = epsilon**2*dimension*(dimension+2)*omega**2/32
            assert 0 <= remainder <= upper+2e-13
            expected = expected_extra(n, beta)
            correction = expected['expected_Q_extra']*kinetic/3
            bound = expected['uniform_upper_bound']*kinetic/3
            assert correction <= bound
            rows.append(dict(side=n, beta=beta, soft_scale=epsilon,
                soft_increment_over_width=kappa**(-1/6), normalized_soft_heat_overlap=overlap,
                trial_soft_kinetic_energy=kinetic, trial_soft_quartic_energy=quartic,
                kinetic_step_remainder=remainder, remainder_upper=upper,
                averaged_quadratic_soft_metric_cost=correction, uniform_cost_upper=bound))
    return rows


def affine_propagation_cases():
    rows = []; rng = np.random.default_rng(2026111706)
    for n in (2, 3):
        data = model(n, [0., 0., 0.]); N = n**3
        for amplitude in (.1, .3):
            A = (data['Q']@rng.normal(size=data['Q'].shape[1])).reshape(N, 3, 3)
            A *= amplitude/np.max(np.linalg.norm(A, axis=-1))
            value = transition(data, A); S = value['soft']
            Gl, Gm = value['fixed_soft_metric'], value['moving_soft_metric']
            for beta in (10., 100.):
                kappa = beta*N
                # Normalized c=sqrt(N)Y coordinates; the test has the
                # genuine quartic localization width kappa^(-1/3) in Y.
                B = 2*kappa**(2/3)/N*np.eye(9); Bm = S.T@B@S
                kinetic_l = float(np.trace(linalg.solve(Gl, B)))/(4*beta)
                kinetic_m = float(np.trace(linalg.solve(Gm, Bm)))/(4*beta)
                overlap_l = math.exp(-.5*np.linalg.slogdet(np.eye(9)+linalg.solve(Gl, B)/(2*beta))[1])
                overlap_m = math.exp(-.5*np.linalg.slogdet(np.eye(9)+linalg.solve(Gm, Bm)/(2*beta))[1])
                covariance_error = float(np.max(abs(S@linalg.inv(Bm)@S.T-linalg.inv(B))))
                normalization_error = abs(.25*np.linalg.slogdet(Bm)[1]-.25*np.linalg.slogdet(B)[1]-.5*np.linalg.slogdet(S)[1])
                assert max(abs(kinetic_l-kinetic_m), abs(overlap_l-overlap_m), covariance_error, normalization_error) < 3e-12
                rows.append(dict(side=n, beta=beta, link_amplitude=amplitude,
                    fixed_coordinate_soft_heat_overlap=overlap_l, moving_coordinate_soft_heat_overlap=overlap_m,
                    soft_heat_overlap_error=abs(overlap_l-overlap_m), kinetic_energy_error=abs(kinetic_l-kinetic_m),
                    transformed_normalized_covariance_error=covariance_error,
                    half_density_normalization_error=normalization_error))
    return rows


def main():
    with threadpool_limits(limits=1):
        coordinates = coordinate_cases(); rotations = rotation_cases()
        expectations, dense = expectation_cases(); scales = soft_scale_cases()
        propagation = affine_propagation_cases()
    out = dict(status='PASS', coordinate_transition_checks=coordinates,
        first_transport_rotation_checks=rotations, quadratic_expectation_cases=expectations,
        independent_real_expectation_checks=dense, quartic_soft_scale_cases=scales,
        exact_affine_soft_propagation_checks=propagation,
        conditional_Delta_J_alone_proved_to_cancel=False,
        full_interacting_vacuum_comparison_proved=False, physical_mass_gap_proved=False)
    path = ROOT/'tmp/ym-swarm-soft-propagation-diagnostic.json'
    path.write_text(json.dumps(out, indent=2)+'\n')
    print(json.dumps(dict(status='PASS', path=str(path),
        counts=[len(coordinates), len(rotations), len(expectations), len(dense), len(scales), len(propagation)])))


if __name__ == '__main__':
    main()
