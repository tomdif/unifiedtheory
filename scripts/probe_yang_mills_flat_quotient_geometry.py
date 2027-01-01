#!/usr/bin/env python3
"""Flat Wilson temporal-Hessian geometry and its transverse Gaussian vacuum.

Uses the original quaternion Wilson actions for independent derivatives.
These are local geometric/quadratic results, not a full transfer comparison
or a proof of the physical continuum mass gap.
"""
import json
import math

import numpy as np
from scipy import integrate, linalg
from threadpoolctl import threadpool_limits

from probe_yang_mills_connected_cubic import ROOT
from check_yang_mills_transverse_jacobian import cross
from probe_yang_mills_linearized_blocking import qexp, qmul, qinv
from probe_yang_mills_holonomy_chamber import background
from probe_yang_mills_dressed_vacuum_resolvent import mode_data


def constant_symbols(n, angles):
    """All nine constant coordinates allowed; omit only field momentum zero."""
    N = n**3
    points = np.indices((n, n, n)).reshape(3, -1).T
    O = np.array([linalg.expm(-2*cross(y)) for y in angles])
    phase = np.exp(2j*math.pi*points/n)
    D = np.concatenate([O[mu][None]-phase[:, mu, None, None]*np.eye(3)
                        for mu in range(3)], axis=1)
    P = np.zeros((N, 9, 9), complex)
    for k in range(1, N):
        gram = D[k].conj().T@D[k]
        P[k] = np.eye(9)-D[k]@linalg.solve(gram, D[k].conj().T, assume_a='pos')
    return dict(n=n, N=N, points=points, O=O, D=D, P=P,
                angles=np.asarray(angles, dtype=float))


def hard_project(data, field):
    n, N = data['n'], data['N']
    modes = np.fft.fftn(field.reshape(n, n, n, 9), axes=(0, 1, 2), norm='ortho').reshape(N, 9)
    projected = np.einsum('nij,nj->ni', data['P'], modes)
    value = np.fft.ifftn(projected.reshape(n, n, n, 9), axes=(0, 1, 2), norm='ortho')
    assert np.max(abs(value.imag)) < 3e-12
    return value.real.reshape(N, 3, 3)


def rooted_geometry(data, frame=False):
    n, N = data['n'], data['N']
    index = np.arange(N).reshape(n, n, n)
    D = np.zeros((9*N, 3*N))
    for x, point in enumerate(data['points']):
        for mu in range(3):
            target = point.copy(); target[mu] = (target[mu]+1) % n
            y = index[tuple(target)]
            rows = slice(9*x+3*mu, 9*x+3*mu+3)
            D[rows, 3*x:3*x+3] += data['O'][mu]
            D[rows, 3*y:3*y+3] -= np.eye(3)
    # Delete the three root gauge coordinates. No spectral cutoff is used.
    anchored = D[:, 3:]
    gram = anchored.T@anchored
    chol = linalg.cho_factor(gram)
    projection = np.eye(9*N)-anchored@linalg.cho_solve(chol, anchored.T)
    Z = np.tile(np.eye(9), (N, 1))
    metric = Z.T@projection@Z
    result = dict(D=D, anchored=anchored, gram=gram, chol=chol,
                  projection=projection, Z=Z, metric=metric,
                  log_orbit_volume=float(np.log(np.diag(chol[0])).sum()))
    if frame:
        Q = linalg.null_space(np.column_stack((anchored, Z)).T)
        assert Q.shape == (9*N, 6*(N-1))
        columns = np.column_stack((anchored, Z, Q))
        sign, logdet = np.linalg.slogdet(columns)
        assert abs(sign) == 1
        result.update(Q=Q, log_full_jacobian=float(logdet))
    return result


def flat_angles(n, alpha):
    angles = np.zeros((3, 3)); angles[:, 2] = np.asarray(alpha)/n
    return angles


def hard_spectrum(n, alpha):
    p = 2*math.pi*np.indices((n, n, n))/n
    shifted = p+2*np.asarray(alpha)[:, None, None, None]/n
    lam = (4*np.sum(np.sin(shifted/2)**2, axis=0)).ravel()
    lam0 = (4*np.sum(np.sin(p/2)**2, axis=0)).ravel()
    hard_log = float(np.log(lam[1:]/lam0[1:]).sum())
    S = float(np.sum(1/lam[1:])); ell = float(lam[0])
    return lam, lam0, hard_log, S, ell


def temporal_action(data, field, gauge, t):
    """Original Wilson temporal plaquettes, with a rooted time-like gauge."""
    n = data['n']
    B = qexp(data['angles'])
    V = qmul(B[None], qexp(t*field)).reshape(n, n, n, 3, 4)
    g = qexp(t*gauge).reshape(n, n, n, 4)
    total = 0.
    for mu in range(3):
        word = qmul(qmul(qmul(g, V[..., mu, :]),
                        qinv(np.roll(g, -1, axis=mu))), qinv(B[mu]))
        # For unit quaternions, 1-Re(q) = |q-1|^2/2. The latter
        # avoids cancellation when taking the Hessian numerically.
        delta = word.copy(); delta[..., 0] -= 1
        total += .5*float(np.sum(delta*delta))
    return total


def temporal_hessian(data, geometry, field):
    x = field.ravel()
    gauge = np.zeros((data['N'], 3))
    gauge[1:] = -linalg.cho_solve(geometry['chol'], geometry['anchored'].T@x).reshape(-1, 3)
    predicted = float(x@geometry['projection']@x)
    def estimate(t):
        return (temporal_action(data, field, gauge, t)+
                temporal_action(data, field, gauge, -t))/t**2
    coarse, fine = estimate(.02), estimate(.01)
    improved = (4*fine-coarse)/3
    error = abs(improved-predicted)
    assert error < 2e-8, (data['n'], error)
    return dict(exact_quotient_norm_squared=predicted, original_action_Hessian=improved,
                Richardson_error=error, coarse_error=abs(coarse-predicted),
                fine_error=abs(fine-predicted))


def metric_and_measure_cases():
    rows = []; rng = np.random.default_rng(2026111630)
    for n in (2, 3, 4):
        center = rooted_geometry(constant_symbols(n, np.zeros((3, 3))), frame=True)
        for alpha in ([0., 0., 0.], [.3, -.4, .2], [math.pi/2]*3, [1e-8, 2e-8, -1e-8]):
            data = constant_symbols(n, flat_angles(n, alpha))
            geom = rooted_geometry(data, frame=True)
            N = data['N']; lam, lam0, hard_log, S, ell = hard_spectrum(n, alpha)
            log_L = math.log1p(ell*S); L = 1+ell*S
            D0 = data['D'][0].real
            expected_metric = N*(np.eye(9)-(S/L)*D0@D0.T)
            metric_error = float(np.max(abs(geom['metric']-expected_metric)))
            eigen_error = float(np.max(abs(linalg.eigvalsh(geom['metric'])-
                                         np.array([N/L]*2+[N]*7))))
            log_orbit_ratio = geom['log_orbit_volume']-center['log_orbit_volume']
            log_soft_ratio = .5*np.linalg.slogdet(geom['metric'])[1]-4.5*math.log(N)
            log_full_ratio = geom['log_full_jacobian']-center['log_full_jacobian']
            orbit_error = abs(log_orbit_ratio-hard_log-log_L)
            soft_error = abs(log_soft_ratio+log_L)
            jacobian_error = abs(log_full_ratio-hard_log)
            factorization_error = abs(log_full_ratio-log_orbit_ratio-log_soft_ratio)
            Q = geom['Q']
            hard_normal_error = max(float(np.max(abs(Q.T@geom['D']))),
                                    float(np.max(abs(Q.T@geom['Z']))),
                                    float(np.max(abs(Q.T@Q-np.eye(Q.shape[1])))))
            cartan_metric = geom['metric'][np.ix_([2, 5, 8], [2, 5, 8])]/n**2
            cartan_error = float(np.max(abs(cartan_metric-n*np.eye(3))))
            assert max(metric_error, eigen_error, cartan_error) < 2e-10
            assert max(orbit_error, soft_error, jacobian_error, factorization_error) < 2e-10
            assert hard_normal_error < 3e-12
            assert hard_log >= -23*np.dot(alpha, alpha)-2e-12
            field = rng.normal(size=(N, 3, 3)); field /= np.linalg.norm(field)
            constant = np.tile(rng.normal(size=(3, 3)), (N, 1, 1))
            constant /= np.linalg.norm(constant)
            rows.append(dict(side=n, holonomy=alpha, anchor_factor=L,
                log_anchored_orbit_ratio=log_orbit_ratio, log_soft_volume_ratio=log_soft_ratio,
                log_full_coordinate_Jacobian_ratio=log_full_ratio, hard_spectral_log_ratio=hard_log,
                metric_error=metric_error, metric_eigenvalue_error=eigen_error,
                orbit_determinant_error=orbit_error, soft_determinant_error=soft_error,
                full_Jacobian_error=jacobian_error, factorization_error=factorization_error,
                hard_normal_space_error=hard_normal_error, Cartan_metric_error=cartan_error,
                temporal_Hessians=[temporal_hessian(data, geom, field),
                                   temporal_hessian(data, geom, constant)]))
    return rows


def connection_cases():
    rows = []; rng = np.random.default_rng(2026111631)
    for n in (2, 3, 4):
        for alpha in ([0., 0., 0.], [.3, -.4, .2], [.9, .6, -.8]):
            direction = rng.normal(size=3); direction /= np.linalg.norm(direction)
            angles = flat_angles(n, alpha)
            T = flat_angles(n, direction)
            data = constant_symbols(n, angles); geom = rooted_geometry(data)
            raw = rng.normal(size=(data['N'], 3, 3)); raw /= np.linalg.norm(raw)
            A = hard_project(data, raw); dt = 2e-6
            plus = hard_project(constant_symbols(n, angles+dt*T), raw)
            minus = hard_project(constant_symbols(n, angles-dt*T), raw)
            A_prime = (plus-minus)/(2*dt)
            def tangent(y, a):
                pure = np.concatenate((np.zeros(a.shape[:-1]+(1,)), a), axis=-1)
                return qmul(qexp(y)[None], pure)
            V_prime = (tangent(angles+dt*T, plus)-tangent(angles-dt*T, minus))/(2*dt)
            B = qexp(angles)[None]
            covariant_S3 = V_prime-np.sum(B*V_prime, axis=-1, keepdims=True)*B
            ambient = qmul(qinv(B), covariant_S3)[..., 1:]
            predicted_ambient = A_prime+np.cross(T[None], A)
            ambient_error = float(np.max(abs(ambient-predicted_ambient)))
            normal = hard_project(data, (geom['projection']@ambient.ravel()).reshape(A.shape))
            predicted_normal = hard_project(data, predicted_ambient)
            normal_error = float(np.max(abs(normal-predicted_normal)))
            rotation = linalg.block_diag(*[cross(t) for t in T])
            old = background(n, alpha)
            vacuum_rotation_error = 0.; rotation_norm = 0.
            for k in range(1, data['N']):
                P = data['P'][k]; W = P@rotation@P
                Gamma = old['covariance'][k]
                vacuum_rotation_error = max(vacuum_rotation_error, float(np.max(abs(W@Gamma-Gamma@W))))
                rotation_norm = max(rotation_norm, float(linalg.norm(W, 2)))
            assert ambient_error < 2e-9 and normal_error < 2e-9
            assert vacuum_rotation_error < 2e-12
            rows.append(dict(side=n, holonomy=alpha, direction=direction.tolist(),
                S3_Levi_Civita_error=ambient_error, quotient_normal_connection_error=normal_error,
                extra_connection_rotation_norm=rotation_norm,
                extra_rotation_covariance_commutator=vacuum_rotation_error))
    return rows


def spatial_action(data, field, epsilon):
    n = data['n']
    U = qmul(qexp(data['angles'])[None], qexp(epsilon*field)).reshape(n, n, n, 3, 4)
    total = 0.
    for mu, nu in ((0, 1), (0, 2), (1, 2)):
        word = qmul(qmul(qmul(U[..., mu, :], np.roll(U[..., nu, :], -1, axis=mu)),
                         qinv(np.roll(U[..., mu, :], -1, axis=nu))), qinv(U[..., nu, :]))
        delta = word.copy(); delta[..., 0] -= 1
        total += .5*float(np.sum(delta*delta))
    return total


def central_spatial_derivative_cases():
    """Mixed third derivatives of the original spatial Wilson action."""
    rows = []; rng = np.random.default_rng(2026111632)
    for n in (2, 3, 4):
        center = constant_symbols(n, np.zeros((3, 3)))
        raw = rng.normal(size=(n**3, 3, 3)); raw /= np.linalg.norm(raw)
        A = hard_project(center, raw)
        # Start with an already transverse vector: P(t)A(0) then has
        # zero tangential derivative at t=0. Projecting unrelated raw
        # noise would add a genuine first-order change in its norm.
        raw = A.copy()
        modes = np.fft.fftn(A.reshape(n, n, n, 9), axes=(0, 1, 2), norm='ortho').reshape(n**3, 9)
        for mu in range(3):
            for color in range(3):
                tangent = np.zeros((3, 3)); tangent[mu, color] = 1/n
                C = cross(np.eye(3)[color]); expected = 0.
                for k, p in enumerate(center['points']):
                    operator = np.kron(np.eye(3), (-4j/n)*math.sin(2*math.pi*p[mu]/n)*C)
                    expected += float(np.vdot(modes[k], operator@modes[k]).real)
                def quadratic(t):
                    data = constant_symbols(n, t*tangent)
                    field = hard_project(data, raw)
                    def second(e):
                        return (spatial_action(data, field, e)+spatial_action(data, field, -e))/e**2
                    return (4*second(.01)-second(.02))/3
                coarse = (quadratic(.005)-quadratic(-.005))/.01
                fine = (quadratic(.0025)-quadratic(-.0025))/.005
                improved = (4*fine-coarse)/3
                error = abs(improved-expected)
                assert error < 3e-8, (n, mu, color, expected, improved)
                rows.append(dict(side=n, spatial_direction=mu, color_direction=color,
                    original_Wilson_mixed_derivative=improved, predicted_hard_Hessian_derivative=expected,
                    Richardson_error=error, coarse_error=abs(coarse-expected), fine_error=abs(fine-expected)))
    return rows


def central_nine_source_cases():
    rows = []
    for n in (2, 3, 4, 8):
        R = np.zeros((9, 9)); max_connection_error = 0.
        points = np.indices((n, n, n)).reshape(3, -1).T
        for point in points[1:]:
            p = 2*math.pi*point/n; lam = float(4*np.sum(np.sin(p/2)**2))
            rho = (lam+2)/(lam*(lam+4)); f = 2*math.asinh(math.sqrt(lam)/2)
            widths = [np.kron(np.eye(2), (-4j/n)*math.sin(p[mu])*rho*cross(np.eye(3)[a]))
                      for mu in range(3) for a in range(3)]
            # Real Fourier trace equals the sum over all conjugate momenta;
            # off-diagonal color sources are retained, not counted by fiat.
            for i in range(9):
                for j in range(9):
                    R[i, j] += float(np.trace(widths[i]@widths[j]).real)/(16*f)
            d = 1-np.exp(1j*p)
            P = np.kron(np.eye(3)-np.outer(d, d.conj())/lam, np.eye(3))
            Gamma = P/(2*math.sqrt(lam+lam*lam/4))
            for mu in range(3):
                for a in range(3):
                    blocks = [np.zeros((3, 3)) for _ in range(3)]
                    blocks[mu] = cross(np.eye(3)[a])/n
                    W = P@linalg.block_diag(*blocks)@P
                    max_connection_error = max(max_connection_error, float(np.max(abs(W@Gamma-Gamma@W))))
        expected = np.kron(mode_data(n, [0., 0., 0.])['R'], np.eye(3))
        error = float(np.max(abs(R-expected)))
        assert error < 3e-12 and max_connection_error < 3e-12
        rows.append(dict(side=n, nine_source_resolvent_eigenvalues=linalg.eigvalsh(R).tolist(),
            color_tensor_identity_error=error, all_nine_rotation_commutator_error=max_connection_error,
            exact_central_resolvent_zero=(n == 2)))
    return rows


def heat_determinant_cases():
    rows = []
    C0 = 8+32/math.e
    C = 4+(13*C0/2)*math.exp(-2)/(1-math.exp(-6))
    assert C < 23
    for n in (2, 3, 8):
        for alpha in ([.3, -.4, .2], [math.pi/2]*3):
            lam, lam0, exact, _, ell = hard_spectrum(n, alpha)
            a, b = n*n*lam0[1:], n*n*lam[1:]
            def integrand(s):
                if s == 0:
                    return float(np.sum(b-a))
                # Subtract exponentials without cancellation near s=0.
                difference = np.exp(-s*np.minimum(a, b))*(-np.expm1(-s*abs(b-a)))*np.sign(b-a)
                return float(difference.sum())/s
            low, err1 = integrate.quad(integrand, 0, 1, epsabs=3e-11, epsrel=3e-11)
            high, err2 = integrate.quad(integrand, 1, np.inf, epsabs=3e-11, epsrel=3e-11)
            error = abs(low+high-exact)
            assert error < 3e-9
            assert low >= -ell*n*n-3e-10
            assert high >= -(C-4)*np.dot(alpha, alpha)-3e-10
            assert exact >= -C*np.dot(alpha, alpha)-3e-10
            rows.append(dict(side=n, holonomy=alpha, determinant_log_ratio=exact,
                small_heat_time_part=low, large_heat_time_part=high,
                heat_integral_error=error, quadrature_error_estimate=err1+err2,
                uniform_lower_bound=-23*float(np.dot(alpha, alpha))))
    return dict(explicit_uniform_constant=C, cases=rows)


def main():
    with threadpool_limits(limits=1):
        measure = metric_and_measure_cases()
        connection = connection_cases()
        mixed = central_spatial_derivative_cases()
        sources = central_nine_source_cases()
        heat = heat_determinant_cases()
    counts = [len(measure), len(connection), len(mixed), len(sources), len(heat['cases'])]
    out = dict(status='PASS', counts=counts, metric_and_measure_cases=measure,
        flat_normal_connection_cases=connection, original_Wilson_mixed_derivative_cases=mixed,
        central_nine_source_cases=sources, determinant_heat_checks=heat,
        temporal_Hessian_quotient_geometry_identified=True,
        flat_normal_Gaussian_vacuum_connection_identified=True,
        full_interacting_Wilson_connection_comparison_proved=False,
        finite_beta_log_transfer_equals_quotient_Laplacian=False,
        physical_continuum_mass_gap_proved=False,
        limitations=['Exact local metric and Haar Jacobian only at commuting flat fields.',
                     'No uniform nonflat remainder, interacting vacuum measure or transfer comparison.',
                     'The nine-source result is a central first-derivative identity, not a full noncommuting family bound.'])
    path = ROOT/'tmp/ym-flat-quotient-geometry-diagnostic.json'
    path.write_text(json.dumps(out, indent=2)+'\n')
    print(json.dumps(dict(status='PASS', path=str(path), counts=counts, total=sum(counts))))


if __name__ == '__main__':
    main()
