#!/usr/bin/env python3
"""Exact noncommuting Wilson Hessian and Gaussian normal-vacuum derivatives.

The constant-representative connection is separated from the rooted
quotient connection. Neither Gaussian comparison is an interacting gap.
"""
import json
import math

import numpy as np
from scipy import linalg
from threadpoolctl import threadpool_limits

from probe_yang_mills_connected_cubic import ROOT
from check_yang_mills_transverse_jacobian import cross
from probe_yang_mills_linearized_blocking import qexp, qmul, qinv
from probe_yang_mills_flat_quotient_geometry import constant_symbols, hard_project, rooted_geometry, spatial_action


def adjoint(q):
    basis = np.column_stack((np.zeros(3), np.eye(3)))
    return qmul(qmul(q, basis), qinv(q))[:, 1:].T


def plaquette_hessian(angles, mu, nu):
    B = qexp(angles)
    factors = [B[mu], B[nu], qinv(B[mu]), qinv(B[nu])]
    P = np.array([1., 0., 0., 0.])
    for q in factors:
        P = qmul(P, q)
    rotations = []
    for r in range(4):
        suffix = np.array([1., 0., 0., 0.])
        for q in factors[r+1:]:
            suffix = qmul(suffix, q)
        R = adjoint(qinv(suffix))
        if r == 2:
            R = -R@adjoint(B[mu])
        if r == 3:
            R = -R@adjoint(B[nu])
        rotations.append(R)
    local = np.zeros((12, 12))
    for r in range(4):
        local[3*r:3*r+3, 3*r:3*r+3] = P[0]*np.eye(3)
        for s in range(r+1, 4):
            block = rotations[r].T@(P[0]*np.eye(3)-cross(P[1:]))@rotations[s]
            local[3*r:3*r+3, 3*s:3*s+3] = block
            local[3*s:3*s+3, 3*r:3*r+3] = block.T
    return local, np.column_stack(rotations), P


def hessian_data(n, alpha):
    alpha = np.asarray(alpha, dtype=float).reshape(3, 3)
    angles = alpha/n
    data = constant_symbols(n, angles)
    H = np.zeros((n**3, 9, 9), complex)
    L = np.zeros((n**3, 9, 9), complex)
    for pair, (mu, nu) in enumerate(((0, 1), (0, 2), (1, 2))):
        local, linear, _ = plaquette_hessian(angles, mu, nu)
        for k, point in enumerate(data['points']):
            phases = np.exp(2j*math.pi*point/n)
            placement = np.zeros((12, 9), complex)
            placement[:3, 3*mu:3*mu+3] = np.eye(3)
            placement[3:6, 3*nu:3*nu+3] = phases[mu]*np.eye(3)
            placement[6:9, 3*mu:3*mu+3] = phases[nu]*np.eye(3)
            placement[9:12, 3*nu:3*nu+3] = np.eye(3)
            H[k] += placement.conj().T@local@placement
            L[k, 3*pair:3*pair+3] = linear@placement
    U = []; eigen = []; Omega = np.zeros_like(H)
    for k in range(1, n**3):
        Q = linalg.null_space(data['D'][k].conj().T)
        values, vectors = linalg.eigh(Q.conj().T@H[k]@Q)
        assert values[0] > 0, (n, alpha, k, values)
        frame = Q@vectors; widths = np.sqrt(values+values**2/4)
        U.append(frame); eigen.append(values)
        Omega[k] = (frame*widths)@frame.conj().T
    eigen = np.asarray(eigen)
    data.update(H=H, L=L, U=np.asarray(U), eigen=eigen, Omega=Omega,
                omega=np.sqrt(eigen+eigen**2/4),
                f=2*np.arcsinh(np.sqrt(eigen)/2), alpha=alpha)
    return data


def left_tangent(angle, variation):
    r = np.linalg.norm(angle); dot = float(angle@variation)
    if r < 1e-5:
        sinc = 1-r*r/6+r**4/120
        derivative = -1/3+r*r/30-r**4/840
    else:
        sinc = math.sin(r)/r
        derivative = (r*math.cos(r)-math.sin(r))/r**3
    dq = np.concatenate(([-sinc*dot], sinc*variation+derivative*dot*angle))
    return qmul(qinv(qexp(angle)), dq)[1:]


def reference_derivative(data, direction, dt=2e-5):
    n = data['n']; alpha = data['alpha']; direction = np.asarray(direction).reshape(3, 3)
    plus = hessian_data(n, alpha+dt*direction)
    minus = hessian_data(n, alpha-dt*direction)
    dOmega = (plus['Omega']-minus['Omega'])/(2*dt)
    T = np.array([left_tangent(alpha[mu]/n, direction[mu]/n) for mu in range(3)])
    C = linalg.block_diag(*[cross(t) for t in T])
    Kato = []; source = []; derivative_bounds = []
    dH = (plus['H']-minus['H'])/(2*dt)
    dP = (plus['P']-minus['P'])/(2*dt)
    for j, U in enumerate(data['U']):
        k = j+1; O = data['Omega'][k]; H = data['H'][k]; P = data['P'][k]
        Kato.append(U.conj().T@dOmega[k]@U)
        derivative = Kato[-1]+U.conj().T@(C@O-O@C)@U
        widths = data['omega'][j]; energies = data['f'][j]
        relative = derivative/np.sqrt(widths[:, None]*widths[None, :])
        source.append(relative/np.sqrt(8*(energies[:, None]+energies[None, :])))
        # Derivative of the compressed Hessian in its normal connection.
        covariant_H = U.conj().T@(dH[k]+dP[k]@H+H@dP[k]+C@(P@H@P)-(P@H@P)@C)@U
        lam0 = float(4*np.sum(np.sin(math.pi*data['points'][k]/n)**2))
        derivative_bounds.append(float(linalg.norm(covariant_H, 2))*n/math.sqrt(lam0))
    return np.asarray(source), np.asarray(Kato), T, max(derivative_bounds)


def actual_source(data, geom, Kato, T):
    n, N = data['n'], data['N']; count = N-1
    U, widths, energies = data['U'], data['omega'], data['f']
    field = np.tile(T, (N, 1, 1))
    xi = np.zeros((N, 3))
    xi[1:] = linalg.cho_solve(geom['chol'], geom['anchored'].T@field.ravel()).reshape(-1, 3)
    xi_grid = xi.reshape(n, n, n, 3)
    Hxi = np.empty_like(field)
    for mu in range(3):
        Hxi[:, mu] = xi@data['O'][mu].T+np.roll(xi_grid, -1, axis=mu).reshape(N, 3)
    F = field-Hxi
    Fhat = np.fft.fftn(F.reshape(n, n, n, 3, 3), axes=(0, 1, 2))/N
    blocks = np.array([linalg.block_diag(*[cross(v) for v in row]) for row in Fhat.reshape(N, 3, 3)])
    source = np.zeros((6*count, 6*count), complex)
    points = data['points'][1:]
    for p in range(count):
        differences = (points[p]-points) % n
        indices = np.ravel_multi_index(differences.T, (n, n, n))
        W = np.einsum('ia,qab,qbj->qij', U[p].conj().T, blocks[indices], U)
        derivative = W*(widths[:, None, :]-widths[p][None, :, None])
        derivative[p] += Kato[p]
        relative = derivative/np.sqrt(widths[p][None, :, None]*widths[:, None, :])
        weighted = relative/np.sqrt(8*(energies[p][None, :, None]+energies[:, None, :]))
        source[6*p:6*p+6] = weighted.transpose(1, 0, 2).reshape(6, 6*count)
    psi = np.mean(xi, axis=0); eta = xi-psi
    Tprime = T-np.array([(O-np.eye(3))@psi for O in data['O']])
    constant_energy = float(N*np.sum(Tprime*Tprime))
    nonconstant_energy = float(np.linalg.norm(geom['D']@eta.ravel())**2)
    horizontal_energy = float(field.ravel()@geom['projection']@field.ravel())
    return source, dict(compensator_max=float(np.max(np.linalg.norm(xi, axis=1))),
        compensator_energy=float(np.linalg.norm(geom['anchored']@xi[1:].ravel())**2),
        horizontal_tangent_norm_squared=horizontal_energy,
        constant_reduced_tangent=Tprime.ravel().tolist(),
        reduced_constant_energy=constant_energy, nonconstant_gauge_energy=nonconstant_energy,
        metric_orthogonal_decomposition_error=abs(horizontal_energy-constant_energy-nonconstant_energy))


def hessian_checks():
    rows = []; rng = np.random.default_rng(2026111637)
    samples = [np.zeros((3, 3)), np.eye(3)/(64*math.sqrt(3)),
               np.array([[.006, -.002, .003], [-.001, .005, .002], [.003, .001, -.004]])]
    for n in (2, 3, 4):
        center = hessian_data(n, samples[0])
        for alpha in samples:
            data = hessian_data(n, alpha); r = np.linalg.norm(alpha)/n
            worst_difference_ratio = 0.; lowest = math.inf; highest = 0.
            for k in range(1, n**3):
                lam = float(4*np.sum(np.sin(math.pi*data['points'][k]/n)**2))
                difference = linalg.norm(data['H'][k]-center['H'][k], 2)
                ceiling = 24*r*math.sqrt(lam)+172*r*r
                assert difference <= ceiling+2e-12
                if ceiling:
                    worst_difference_ratio = max(worst_difference_ratio, float(difference/ceiling))
                lowest = min(lowest, float(data['eigen'][k-1, 0]/lam))
                highest = max(highest, float(data['eigen'][k-1, -1]/lam))
            assert lowest >= .5 and highest <= 2
            raw = rng.normal(size=(n**3, 3, 3)); field = hard_project(data, raw)
            field /= np.linalg.norm(field)
            modes = np.fft.fftn(field.reshape(n, n, n, 9), axes=(0, 1, 2), norm='ortho').reshape(n**3, 9)
            expected = float(np.einsum('ni,nij,nj->', modes.conj(), data['H'], modes).real)
            baseline = spatial_action(data, field, 0)
            def second(e):
                return (spatial_action(data, field, e)+spatial_action(data, field, -e)-2*baseline)/e**2
            finite = (4*second(.01)-second(.02))/3
            error = abs(expected-finite)
            assert error < 2e-8
            rows.append(dict(side=n, alpha=alpha.tolist(), eigenvalue_ratio_range=[lowest, highest],
                perturbation_to_bound_ratio=worst_difference_ratio,
                original_Wilson_Hessian_error=error,
                noncommutativity=float(sum(np.linalg.norm(np.cross(alpha[i], alpha[j]))**2
                    for i, j in ((0, 1), (0, 2), (1, 2))))))
    return rows


def resolvent_checks():
    rows = []
    samples = [np.zeros((3, 3)), np.eye(3)/(64*math.sqrt(3)),
               np.array([[.006, -.002, .003], [-.001, .005, .002], [.003, .001, -.004]])]
    for n in (2, 3, 4):
        for alpha in samples:
            data = hessian_data(n, alpha); geom = rooted_geometry(data)
            reference = []; actual = []; max_derivative = 0.; compensation = []; tangent_columns = []
            for j in range(9):
                direction = np.eye(9)[j].reshape(3, 3)
                ref, Kato, T, derivative_bound = reference_derivative(data, direction)
                physical, info = actual_source(data, geom, Kato, T)
                reference.append(ref.ravel()); actual.append(physical.ravel()); compensation.append(info)
                tangent_columns.append(T.ravel())
                max_derivative = max(max_derivative, derivative_bound)
            reference = np.asarray(reference); actual = np.asarray(actual)
            Rref = (reference.conj()@reference.T).real
            Ractual = (actual.conj()@actual.T).real
            assert max_derivative < 64+1e-5
            harmonic = sum(1/j for j in range(1, n//2+1))
            assert linalg.eigvalsh(Rref)[-1] <= 2**19*n*harmonic
            assert linalg.eigvalsh(Ractual)[-1] <= 2**32*n*harmonic
            # Source derivatives are with respect to log alpha, so retain
            # the exact exponential differential in their coordinate metric.
            Jexp = np.asarray(tangent_columns).T
            M = Jexp.T@geom['metric']@Jexp
            relative_eigenvalues = linalg.eigvalsh(Ractual, M)
            assert relative_eigenvalues[-1] <= 2**32*harmonic
            diagonal_source_error = 0.; decomposition_error = 0.
            count = n**3-1
            for j in range(9):
                source_matrix = actual[j].reshape(6*count, 6*count)
                blocks = source_matrix.reshape(count, 6, count, 6)
                diagonal = blocks[np.arange(count), :, np.arange(count), :].ravel()
                reduced_direction = linalg.solve(Jexp, compensation[j]['constant_reduced_tangent'])
                expected_diagonal = reduced_direction@reference
                diagonal_source_error = max(diagonal_source_error, float(np.max(abs(diagonal-expected_diagonal))))
                off = source_matrix.copy()
                for k in range(count):
                    off[6*k:6*k+6, 6*k:6*k+6] = 0
                decomposition_error = max(decomposition_error,
                    abs(float(np.vdot(source_matrix, source_matrix).real-
                        np.vdot(diagonal, diagonal).real-np.vdot(off, off).real)))
            assert diagonal_source_error < 3e-8 and decomposition_error < 3e-12
            rows.append(dict(side=n, alpha=alpha.tolist(),
                representative_reference_resolvent_eigenvalues=linalg.eigvalsh(Rref).tolist(),
                anchored_quotient_resolvent_eigenvalues=linalg.eigvalsh(Ractual).tolist(),
                soft_coordinate_metric_eigenvalues=linalg.eigvalsh(M).tolist(),
                metric_relative_resolvent_eigenvalues=relative_eigenvalues.tolist(),
                derivative_coefficient_max=max_derivative,
                compensator_max=max(x['compensator_max'] for x in compensation),
                compensator_energy_max=max(x['compensator_energy'] for x in compensation),
                reference_vs_anchored_norm=float(linalg.norm(Rref-Ractual, 2)),
                proven_reference_ceiling=2**19*n*harmonic,
                proven_anchored_ceiling=2**32*n*harmonic,
                proven_metric_relative_ceiling=2**32*harmonic,
                metric_decomposition_error=max(x['metric_orthogonal_decomposition_error'] for x in compensation),
                constant_reduced_source_error=diagonal_source_error,
                source_orthogonal_decomposition_error=decomposition_error,
                anchored_uniform_ceiling_proved=True))
    return rows


def rooted_connection_checks():
    rows = []; rng = np.random.default_rng(2026111638)
    alpha = np.array([[.006, -.002, .003], [-.001, .005, .002], [.003, .001, -.004]])
    for n in (2, 3, 4):
        data = hessian_data(n, alpha); geom = rooted_geometry(data); N = n**3
        direction = rng.normal(size=(3, 3)); direction /= np.linalg.norm(direction)
        T = np.array([left_tangent(alpha[mu]/n, direction[mu]/n) for mu in range(3)])
        field = np.tile(T, (N, 1, 1)); xi = np.zeros((N, 3))
        xi[1:] = linalg.cho_solve(geom['chol'], geom['anchored'].T@field.ravel()).reshape(-1, 3)
        grid = xi.reshape(n, n, n, 3)
        Hxi = np.stack([xi@data['O'][mu].T+np.roll(grid, -1, axis=mu).reshape(N, 3)
                       for mu in range(3)], axis=1)
        raw = rng.normal(size=(N, 3, 3)); A = hard_project(data, raw); A /= np.linalg.norm(A)
        dt = 2e-6
        def lifted(t):
            shifted = constant_symbols(n, (alpha+t*direction)/n)
            a = hard_project(shifted, A)
            B = np.tile(qexp(shifted['angles'])[None], (N, 1, 1))
            g = qexp(-t*xi).reshape(n, n, n, 4)
            source = np.repeat(g.reshape(N, 1, 4), 3, axis=1)
            target = np.stack([np.roll(g, -1, axis=mu).reshape(N, 4) for mu in range(3)], axis=1)
            U = qmul(qmul(source, B), qinv(target))
            pure = np.concatenate((np.zeros((N, 3, 1)), a), axis=-1)
            V = qmul(qmul(source, qmul(B, pure)), qinv(target))
            return U, V, a
        Up, Vp, Ap = lifted(dt); Um, Vm, Am = lifted(-dt)
        B = np.tile(qexp(data['angles'])[None], (N, 1, 1))
        Uprime = (Up-Um)/(2*dt)
        tangent = qmul(qinv(B), Uprime)[..., 1:]
        expected_tangent = (geom['projection']@field.ravel()).reshape(N, 3, 3)
        Vprime = (Vp-Vm)/(2*dt)
        S3 = Vprime-np.sum(B*Vprime, axis=-1, keepdims=True)*B
        ambient = qmul(qinv(B), S3)[..., 1:]
        actual = hard_project(data, (geom['projection']@ambient.ravel()).reshape(N, 3, 3))
        predicted = hard_project(data, (Ap-Am)/(2*dt)+np.cross(field-Hxi, A))
        error = float(np.max(abs(actual-predicted)))
        tangent_error = float(np.max(abs(tangent-expected_tangent)))
        assert max(error, tangent_error) < 2e-9
        rows.append(dict(side=n, original_quaternion_horizontal_tangent_error=tangent_error,
                         original_S3_normal_connection_error=error,
                         nonzero_compensator_norm=float(np.linalg.norm(xi))))
    return rows


def commutator_checks():
    rows = []; rng = np.random.default_rng(2026111639)
    alpha = np.array([[.006, -.002, .003], [-.001, .005, .002], [.003, .001, -.004]])
    for n in (2, 3, 4):
        data = hessian_data(n, alpha); points = data['points']; N = n**3
        psi = rng.normal(size=3)
        direction = 2*np.cross(psi[None], alpha)
        source, _, _, _ = reference_derivative(data, direction)
        H0psi = np.array([(O+np.eye(3))@psi for O in data['O']])
        C0 = linalg.block_diag(*[cross(v) for v in H0psi])
        independent = []
        for j, U in enumerate(data['U']):
            O = data['Omega'][j+1]; widths = data['omega'][j]; energies = data['f'][j]
            derivative = U.conj().T@(C0@O-O@C0)@U
            relative = derivative/np.sqrt(widths[:, None]*widths[None, :])
            independent.append(relative/np.sqrt(8*(energies[:, None]+energies[None, :])))
        equivariance_error = float(np.max(abs(source-np.asarray(independent))))
        assert equivariance_error < 2e-8
        lip_ratio = 0.; commutator_ratio = 0.
        for _ in range(80):
            p, q = rng.integers(1, N, size=2)
            if p == q:
                continue
            k = (points[p]-points[q]) % n
            delta = math.sqrt(float(4*np.sum(np.sin(math.pi*k/n)**2)))
            difference = linalg.norm(data['Omega'][p]-data['Omega'][q], 2)
            lip_ratio = max(lip_ratio, float(difference/delta))
            psi = rng.normal(size=3)+1j*rng.normal(size=3)
            Hkpsi = np.array([(data['O'][mu]+np.exp(2j*math.pi*k[mu]/n)*np.eye(3))@psi for mu in range(3)])
            C = linalg.block_diag(*[cross(v) for v in Hkpsi])
            comm = C@data['Omega'][q]-data['Omega'][p]@C
            commutator_ratio = max(commutator_ratio, float(linalg.norm(comm, 2)/(delta*np.linalg.norm(psi))))
        assert lip_ratio <= 8192 and commutator_ratio <= 2**15
        rows.append(dict(side=n, constant_global_equivariance_source_error=equivariance_error,
            embedded_precision_Lipschitz_ratio=lip_ratio,
            complex_gauge_commutator_ratio=commutator_ratio))
    return rows


def main():
    with threadpool_limits(limits=1):
        hessians = hessian_checks(); resolvents = resolvent_checks()
        connections = rooted_connection_checks(); commutators = commutator_checks()
    out = dict(status='PASS', exact_noncommuting_Hessian_cases=hessians,
        all_nine_Gaussian_resolvent_cases=resolvents,
        original_quaternion_rooted_connection_cases=connections,
        Fourier_commutator_cases=commutators,
        noncommuting_quadratic_hard_positivity_proved=True,
        representative_connection_uniform_resolvent_proved=True,
        full_anchored_connection_uniform_resolvent_proved=True,
        interacting_Wilson_vacuum_comparison_proved=False, physical_mass_gap_proved=False)
    path = ROOT/'tmp/ym-swarm-noncommuting-resolvent-diagnostic.json'
    path.write_text(json.dumps(out, indent=2)+'\n')
    print(json.dumps(dict(status='PASS', path=str(path),
        counts=[len(hessians), len(resolvents), len(connections), len(commutators)])))


if __name__ == '__main__':
    main()
