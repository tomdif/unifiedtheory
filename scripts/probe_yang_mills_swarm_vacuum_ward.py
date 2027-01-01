#!/usr/bin/env python3
"""Nonconstant Gaussian endpoint Ward identities; not a Wilson gap proof.

Checks use exact finite Gaussian integrals, Hermite quadrature and the
original quaternion Wilson Hessian. No continuum fit is used as evidence.
"""
import json
import math

import numpy as np
from scipy import linalg
from numpy.polynomial.hermite_e import hermegauss
from threadpoolctl import threadpool_limits

from probe_yang_mills_connected_cubic import ROOT
from check_yang_mills_transverse_jacobian import cross
from probe_yang_mills_swarm_noncommuting_resolvent import hessian_data


def gaussian_overlap(width, q, derivative, band, t, kernel_derivative=None):
    """Exact <h(-t/2), K h(t/2)> and radial analogue, lambda_vac=1."""
    d = len(width); om = np.diag(width); M = int(band.sum())
    left = om - t * derivative / 2
    right = om + t * derivative / 2
    covariance = np.diag(1 / (2 * width))
    stationary = np.block([[covariance, covariance @ np.diag(q)],
                           [covariance @ np.diag(q), covariance]])
    # The original linear-constant spatial action gives the reciprocal
    # kernel jet exp(t M/8) K0 exp(-t M/8), M=x^T Kprime x.
    action = np.zeros_like(om) if kernel_derivative is None else t*kernel_derivative/4
    delta = linalg.block_diag(left - om - action, right - om + action)
    tilted = linalg.inv(linalg.inv(stationary) + delta)
    logpref = (np.linalg.slogdet(left)[1] + np.linalg.slogdet(right)[1]
               - 2 * np.linalg.slogdet(om)[1]) / 4
    logpref -= np.linalg.slogdet(np.eye(2 * d) + stationary @ delta)[1] / 2
    vac = math.exp(logpref)
    mask = np.diag(band.astype(float))
    A, B = 2 * mask @ left @ mask, 2 * mask @ right @ mask
    ca, cb, cab = tilted[:d, :d], tilted[d:, d:], tilted[:d, d:]
    moment = ((np.trace(A @ ca) - M) * (np.trace(B @ cb) - M)
              + 2 * np.trace(A @ cab @ B @ cab.T)) / (2 * M)
    return np.array([vac, vac * moment])


def hermite_and_overlap_checks():
    rng = np.random.default_rng(2026111679); rows = []
    for M in (2, 3, 4, 5):
        B = rng.normal(size=(M, M)); B = (B + B.T) / 2
        B -= np.trace(B) * np.eye(M) / M
        nodes, weights = hermegauss(6); weights /= math.sqrt(2 * math.pi)
        grid = np.indices((6,) * M).reshape(M, -1).T
        x = nodes[grid]; w = weights[grid].prod(axis=1)
        r2 = np.sum(x * x, axis=1)
        quadratic = np.einsum('ni,ij,nj->n', x, B, x)
        source = -(r2 - M - 4) * quadratic / (4 * math.sqrt(2 * M))
        norm = float(w @ (source * source))
        target = (M + 4) * np.sum(B * B) / (8 * M)
        degree2 = np.einsum('n,ni,nj->ij', w * source, x, x)
        assert abs(norm - target) < 2e-12
        assert abs(w @ source) < 2e-12 and np.linalg.norm(degree2) < 2e-12
        # Include a distinct-frequency complement: disconnected endpoint
        # width derivatives must cancel in the excitation/vacuum ratio.
        d = M + 2; fstar, fout = .7, 1.4
        width = np.array([math.sinh(fstar)] * M + [math.sinh(fout)] * 2)
        q = np.array([math.exp(-fstar)] * M + [math.exp(-fout)] * 2)
        outside = np.array([[.2, .31], [.31, -.2]])
        relative = linalg.block_diag(B, outside)
        derivative = np.sqrt(width[:, None] * width[None, :]) * relative
        band = np.arange(d) < M; rho = math.exp(-2 * fstar)
        baseline = np.array([1., rho])
        def second(t):
            return (gaussian_overlap(width, q, derivative, band, t)
                    + gaussian_overlap(width, q, derivative, band, -t)
                    - 2 * baseline) / t**2
        richardson = (4 * second(.001) - second(.002)) / 3
        vacuum_target = -np.sum((1 + q[:, None] * q[None, :]) * relative**2) / 16
        connected_target = -(1 + rho) * np.sum(B * B) / (4 * M)
        connected = richardson[1] / rho - richardson[0]
        assert abs(richardson[0] - vacuum_target) < 3e-8
        assert abs(connected - connected_target) < 3e-8
        rows.append(dict(band_dimension=M, degree_four_norm=norm,
                         degree_four_norm_target=float(target),
                         orthogonality_error=float(np.linalg.norm(degree2)),
                         exact_integral_vacuum_second=float(richardson[0]),
                         analytic_vacuum_second=float(vacuum_target),
                         exact_integral_connected_second=float(connected),
                         analytic_connected_second=float(connected_target)))
    return rows


def original_width_jet_checks():
    n = 3; N = n**3; zero = np.zeros((3, 3))
    base = hessian_data(n, zero); dt = 2e-5; rows = []
    for mu in range(3):
        for color in range(3):
            direction = np.zeros((3, 3)); direction[mu, color] = n / math.sqrt(N)
            plus = hessian_data(n, dt * direction)
            minus = hessian_data(n, -dt * direction)
            derivative = (plus['Omega'] - minus['Omega']) / (2 * dt)
            maximum = 0.
            for j, frame in enumerate(base['U']):
                p = 2 * math.pi * base['points'][j + 1] / n
                lam = 4 * np.sum(np.sin(p / 2)**2)
                omega = math.sqrt(lam + lam**2 / 4)
                raw = (-2j * math.sin(p[mu]) * (1 + lam / 2)
                       / (math.sqrt(N) * omega)
                       * np.kron(np.eye(3), cross(np.eye(3)[color])))
                observed = frame.conj().T @ derivative[j + 1] @ frame
                expected = frame.conj().T @ raw @ frame
                maximum = max(maximum, float(np.linalg.norm(observed - expected)))
            assert maximum < 5e-8
            rows.append(dict(side=n, spatial_direction=mu, color=color,
                             original_quaternion_width_jet_error=maximum))
    return rows


def mixed_original_kernel_checks():
    rng = np.random.default_rng(2026111683); rows = []
    for M in (2, 3, 4, 5):
        fstar, fout = .7, 1.4
        fs = np.array([fstar]*M+[fout]*2)
        width, q = np.sinh(fs), np.exp(-fs)
        B = rng.normal(size=(M, M)); B = (B+B.T)/2
        B -= np.trace(B)*np.eye(M)/M
        relative = linalg.block_diag(B, np.array([[.3, -.17], [-.17, -.3]]))
        derivative = np.sqrt(width[:, None]*width[None, :])*relative
        # Omega'(lambda)=coth(f)/2, so this is the ORIGINAL Kprime.
        kprime = 2*np.tanh(fs)[:, None]*derivative
        band = np.arange(M+2)<M; rho = math.exp(-2*fstar)
        def second_difference(t):
            varying = (gaussian_overlap(width,q,derivative,band,t,kprime)
                       +gaussian_overlap(width,q,derivative,band,-t,kprime))
            fixed = (gaussian_overlap(width,q,np.zeros_like(derivative),band,t,kprime)
                     +gaussian_overlap(width,q,np.zeros_like(derivative),band,-t,kprime))
            return (varying-fixed)/t**2
        second = (4*second_difference(.001)-second_difference(.002))/3
        connected = -.5*(second[1]/rho-second[0])
        pure = (1+rho)*np.sum(B*B)/(8*M)
        target = pure*(2/math.cosh(fstar)**2-1)
        assert abs(connected-target)<5e-8
        rows.append(dict(band_dimension=M, exact_action_and_state_connected_coefficient=float(connected),
                         analytic_action_and_state_connected_coefficient=float(target),
                         pure_endpoint_coefficient=float(pure),
                         mixed_kernel_coefficient=float(target-pure)))
    return rows


def finite_coefficients(n):
    N = n**3; points = np.indices((n, n, n)).reshape(3, -1).T
    p = 2 * math.pi * points[1:] / n
    lam = 4 * np.sum(np.sin(p / 2)**2, axis=1)
    f = 2 * np.arcsinh(np.sqrt(lam) / 2); q = np.exp(-f)
    bsum = (48 / N * np.sum(np.sin(p)**2, axis=1)
            * (1 + lam / 2)**2 / (lam**2 * (1 + lam / 4)**2))
    soft = np.isclose(lam, lam.min(), atol=1e-12, rtol=0)
    M = 6 * int(soft.sum()); delta = float(lam.min())
    rho = math.exp(-4 * math.asinh(math.sqrt(delta) / 2))
    W = (1 + rho) * bsum[soft].sum() / (8 * M)
    exact = ((1 + rho) * (1 + delta / 2)**2 * (1 - delta / 4)
             / (N * delta * (1 + delta / 4)**2))
    vacuum = float(np.sum((1 + q*q) * bsum) / 32)
    width_with_mixed = float(W*(2/(1+delta/2)**2-1))
    assert abs(W - exact) < 2e-15
    assert bsum.sum() <= 156 + 1e-11
    assert vacuum <= 39/4 + 1e-11
    assert -1e-15 <= W <= 9/(32*n) + 1e-14
    return dict(side=n, real_lowest_band_dimension=M,
                Gaussian_endpoint_vacuum_loss_coefficient=vacuum,
                connected_endpoint_gap_coefficient=float(W),
                closed_connected_coefficient=float(exact),
                endpoint_plus_original_mixed_coefficient=width_with_mixed,
                side_times_connected=float(n * W),
                rigorous_connected_ceiling=9/(32*n),
                summed_relative_width_derivative_norm=float(bsum.sum()))


def block_gaussian_checks():
    rng = np.random.default_rng(2026111681); rows = []
    for trial in range(4):
        h, s = 5, 3
        L = rng.normal(size=(h, s)) / 3
        q = rng.normal(size=(s, s)); q = q.T @ q / 20
        F = rng.normal(size=(h, h)); F = F.T @ F / 4
        C = L.T @ L - 3 * q
        analytic = 1.5 * np.trace(q) - .5 * np.trace(linalg.solve(np.eye(h) + F, F) @ L @ L.T)
        def difference(e):
            G = np.block([[np.eye(s) + e*e*C, e*L.T],
                          [e*L, np.eye(h)]])
            schur = np.eye(s) - 3*e*e*q
            covariance = linalg.inv(G)[s:, s:]
            conditional = .5*np.linalg.slogdet(schur)[1] - .5*np.linalg.slogdet(np.eye(h)+F)[1]
            restored = -.5*np.linalg.slogdet(np.eye(h)+covariance @ F)[1]
            # Exact nonconstant hard-test identity, not normalization with F=1.
            expected_cov = np.eye(h) + e*e*L @ linalg.solve(schur, L.T)
            assert np.linalg.norm(covariance - expected_cov) < 2e-14
            return (restored-conditional)/(e*e)
        observed = (4*difference(.001)-difference(.002))/3
        assert abs(observed-analytic) < 2e-8
        rows.append(dict(trial=trial, exact_integral_second_coefficient=float(observed),
                         determinant_plus_transport_coefficient=float(analytic),
                         normalization_only_coefficient=float(1.5*np.trace(q))))
    return rows


def main():
    with threadpool_limits(limits=1):
        hermite = hermite_and_overlap_checks()
        original = original_width_jet_checks()
        mixed = mixed_original_kernel_checks()
        finite = [finite_coefficients(n) for n in (2, 3, 4, 8, 16, 32, 64)]
        block = block_gaussian_checks()
    output = dict(status='PASS', scope='Exact Gaussian endpoint identities and original central Wilson jet; no interacting-vacuum or finite-beta uniform transfer claim.',
                  high_level_checks=len(hermite)+len(original)+len(mixed)+len(finite)+len(block),
                  Hermite_and_nonconstant_Mehler_checks=hermite,
                  original_quaternion_width_checks=original,
                  original_first_kernel_and_state_checks=mixed,
                  finite_endpoint_coefficients=finite,
                  nonconstant_block_Gaussian_checks=block)
    destination = ROOT/'tmp'/'ym-swarm-vacuum-ward-diagnostic.json'
    destination.write_text(json.dumps(output, indent=2)+'\n')
    print(json.dumps(dict(status=output['status'], high_level_checks=output['high_level_checks'],
                          diagnostic=str(destination), largest_case=finite[-1]), indent=2))


if __name__ == '__main__':
    main()
