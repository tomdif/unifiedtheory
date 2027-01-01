#!/usr/bin/env python3
"""Connected spatial-cubic Wilson correction in the periodic hard Gaussian.

All vacuum-disconnected terms have already been canceled analytically.
This is one term of the physical perturbation coefficient, not the complete
interacting transfer correction or a mass-gap estimate.
"""
import itertools
import json
import math

import numpy as np
from scipy import linalg
from threadpoolctl import threadpool_limits

from probe_yang_mills_connected_cubic import ROOT
from probe_yang_mills_linearized_blocking import qexp, qmul, qinv


EPS = np.zeros((3, 3, 3))
for perm in itertools.permutations(range(3)):
    EPS[perm] = np.linalg.det(np.eye(3)[list(perm)])
PAIRS = [(0, 1), (0, 2), (1, 2)]


def row_map(p, mu, nu):
    p = np.asarray(p); shape = p.shape[:-1]
    B = np.zeros(shape+(3, 3), complex)
    B[..., 0, mu] = 1
    B[..., 0, nu] = np.exp(1j*p[..., mu])
    B[..., 1, mu] = -np.exp(1j*p[..., nu])
    B[..., 1, nu] = np.exp(1j*p[..., mu])
    B[..., 2, mu] = -np.exp(1j*p[..., nu])
    B[..., 2, nu] = -1
    return B


def vertex(p, q, r):
    out = np.zeros((len(q), 3, 3, 3), complex)
    for mu, nu in PAIRS:
        out += np.einsum('abc,ai,nbj,nck->nijk', EPS, row_map(p, mu, nu),
                         row_map(q, mu, nu), row_map(r, mu, nu), optimize=True)
    return out


def modes(n):
    points = np.indices((n, n, n)).reshape(3, -1).T
    p = 2*math.pi*points/n; d = 1-np.exp(1j*p)
    lam = np.sum(abs(d)**2, axis=1)
    P = np.zeros((n**3, 3, 3), complex)
    P[1:] = np.eye(3)-d[1:, :, None]*d[1:, None, :].conj()/lam[1:, None, None]
    sigma = np.zeros(n**3); sigma[1:] = 1/(2*np.sqrt(lam[1:]+lam[1:]**2/4))
    f = 2*np.arcsinh(np.sqrt(lam)/2)
    soft = np.isclose(lam, np.min(lam[1:]), rtol=0, atol=1e-12)
    index = np.arange(n**3).reshape(n, n, n)
    return dict(n=n, N=n**3, points=points, p=p, P=P, sigma=sigma,
                lam=lam, f=f, soft=soft, index=index, m=2*int(soft.sum()))


def contracted_vertex(data, ip):
    n = data['n']; p = data['p'][ip]; points = data['points']
    ir = data['index'][tuple(((-points-points[ip]) % n).T)]
    T = vertex(p, data['p'], data['p'][ir])
    T = np.einsum('nijk,ia->najk', T, data['P'][ip], optimize=True)
    T = np.einsum('najk,njb->nabk', T, data['P'], optimize=True)
    T = np.einsum('nabk,nkc->nabc', T, data['P'][ir], optimize=True)
    contraction = np.sum(abs(T)**2, axis=(1, 2, 3))*data['sigma'][ip]*data['sigma']*data['sigma'][ir]
    return ir, contraction


def connected_cubic(n, include_variance=False):
    data = modes(n); fstar = float(np.min(data['f'][1:]))
    total = 0.; soft_touch_variance = 0.
    for ip in np.flatnonzero(data['soft']):
        ir, C = contracted_vertex(data, ip)
        count = 1+data['soft'].astype(int)+data['soft'][ir].astype(int)
        energies = data['f'][ip]+data['f']+data['f'][ir]
        keep = (np.arange(data['N']) != 0) & (ir != 0)
        # Sum over p soft and compensate the number of soft legs. This
        # equals the full ordered-momentum sum on all touching triads.
        soft_touch_variance += float(np.sum(3*C/count))/data['N']
        c1 = 1/np.tanh(energies[keep]/2)
        c2 = 1/np.tanh((energies[keep]-2*fstar)/2)
        total -= float(np.sum((c1+count[keep]*c2)*C[keep]))/(data['m']*data['N'])
    row = dict(side=n, lowest_spatial_multiplicity=data['m'], Gaussian_singlet_gap=2*fstar,
               connected_spatial_cubic_coefficient=total, coefficient_over_side=total/n,
               touched_cubic_variance=soft_touch_variance,
               elementary_negative_ceiling=-2*soft_touch_variance/(3*data['m']),
               absolute_coefficient_upper_bound=51030*n)
    assert total <= row['elementary_negative_ceiling']+2e-12
    assert abs(total) <= 51030*n
    if include_variance:
        variance = 0.
        for ip in range(1, data['N']):
            variance += float(contracted_vertex(data, ip)[1].sum())/data['N']
        row['full_cubic_variance'] = variance
    return row


def spatial_action(field, t):
    U = qexp(t*field); total = 0.
    for mu, nu in PAIRS:
        word = qmul(qmul(qmul(U[..., mu, :], np.roll(U[..., nu, :], -1, axis=mu)),
                         qinv(np.roll(U[..., mu, :], -1, axis=nu))), qinv(U[..., nu, :]))
        delta = word.copy(); delta[..., 0] -= 1
        total += .5*float(np.sum(delta*delta))
    return total


def cubic_real(field):
    total = 0.
    for mu, nu in PAIRS:
        a = field[..., mu, :]
        b = np.roll(field[..., nu, :], -1, axis=mu)
        c = -np.roll(field[..., mu, :], -1, axis=nu)
        d = -field[..., nu, :]
        total += float(np.sum((a+b)*np.cross(b+c, c+d)))
    return total


def cubic_fourier(data, field):
    n = data['n']
    A = np.fft.fftn(field, axes=(0, 1, 2), norm='ortho').reshape(data['N'], 3, 3)
    total = 0j
    for ip, p in enumerate(data['p']):
        ir = data['index'][tuple(((-data['points']-data['points'][ip]) % n).T)]
        T = vertex(p, data['p'], data['p'][ir])
        total += np.einsum('nijk,i,nj,nk->', T, A[ip, :, 0], A[:, :, 1], A[ir, :, 2], optimize=True)
    assert abs(total.imag) < 2e-9
    return float(total.real/math.sqrt(data['N']))


def original_action_checks():
    rng = np.random.default_rng(2026111643); rows = []
    for n in (2, 3, 4):
        data = modes(n)
        for trial in range(2):
            white = rng.normal(size=(n, n, n, 3, 3))
            transformed = np.fft.fftn(white, axes=(0, 1, 2), norm='ortho').reshape(n**3, 3, 3)
            transformed = np.einsum('nij,nja->nia', data['P'], transformed)*np.sqrt(data['sigma'])[:, None, None]
            field = np.fft.ifftn(transformed.reshape(n, n, n, 3, 3), axes=(0, 1, 2), norm='ortho').real
            field /= max(1., np.linalg.norm(field))
            exact = cubic_real(field); fourier = cubic_fourier(data, field)
            def finite(t):
                return (spatial_action(field, t)-spatial_action(field, -t))/(2*t**3)
            coarse, fine = finite(.02), finite(.01)
            richardson = (4*fine-coarse)/3
            error = abs(richardson-exact)
            assert abs(fourier-exact) < 2e-12 and error < 2e-9
            rows.append(dict(side=n, trial=trial, determinant_cubic=exact,
                original_action_cubic=richardson, Fourier_cubic=fourier,
                original_action_error=error, Fourier_error=abs(fourier-exact)))
    return rows


def real_hermite_check(n, expected):
    """Independent real eigenmodes and determinant coefficients, no Fourier vertex."""
    N = n**3; points = np.indices((n, n, n)).reshape(3, -1).T
    index = np.arange(N).reshape(n, n, n)
    D = np.zeros((3*N, N)); C = np.zeros((3*N, 3*N))
    row_maps = []
    for x, point in enumerate(points):
        for mu in range(3):
            target = point.copy(); target[mu] = (target[mu]+1) % n
            D[3*x+mu, x] += 1; D[3*x+mu, index[tuple(target)]] -= 1
        for j, (mu, nu) in enumerate(PAIRS):
            xp = point.copy(); xp[mu] = (xp[mu]+1) % n
            xq = point.copy(); xq[nu] = (xq[nu]+1) % n
            a, b, c, d = 3*x+mu, 3*index[tuple(xp)]+nu, 3*index[tuple(xq)]+mu, 3*x+nu
            C[3*x+j, [a, b, c, d]] += [1, 1, -1, -1]
            B = np.zeros((3, 3*N))
            B[0, [a, b]] += 1
            B[1, b] += 1; B[1, c] -= 1
            B[2, [c, d]] -= 1
            row_maps.append(B)
    Z = np.tile(np.eye(3), (N, 1))
    Q = linalg.null_space(np.column_stack((D[:, 1:], Z)).T)
    lam, U = linalg.eigh(Q.T@C.T@C@Q)
    f = 2*np.arcsinh(np.sqrt(lam)/2); sigma = 1/(2*np.sqrt(lam+lam*lam/4))
    factor = (Q@U)*np.sqrt(sigma)
    soft = np.isclose(lam, lam[0], rtol=0, atol=1e-11); m = int(soft.sum())
    triples = np.array(list(itertools.combinations(range(len(lam)), 3)))
    v = np.zeros(len(triples))
    for B in row_maps:
        rows = B@factor
        cols = np.transpose(rows[:, triples], (1, 0, 2))
        v += np.einsum('ni,ni->n', cols[:, :, 0], np.cross(cols[:, :, 1], cols[:, :, 2]))
    count = soft[triples].sum(axis=1); energy = f[triples].sum(axis=1)
    variance = 6*float(v@v)
    total = -2/m*float(np.sum(v*v*(count/np.tanh(energy/2)+count**2/np.tanh((energy-2*f[0])/2))))
    variance_error = abs(variance-expected['full_cubic_variance'])
    coefficient_error = abs(total-expected['connected_spatial_cubic_coefficient'])
    assert variance_error < 2e-10 and coefficient_error < 2e-10
    return dict(side=n, real_spatial_hard_dimension=len(lam), real_determinant_count=len(triples),
        real_Hermite_variance=variance, real_Hermite_connected_coefficient=total,
        Fourier_variance_error=variance_error, Fourier_coefficient_error=coefficient_error)


def soft_vertex_checks():
    delta = 1/512; rng = np.random.default_rng(2026111644); rows = []
    center = np.array([0., math.pi/2, 0.]); ex = np.array([1., 0., 0.]); ey = np.array([0., 1., 0.])
    for n in (4, 8, 32, 256, 4096, 16384):
        p = np.array([2*math.pi/n, 0., 0.]); q = center[None]+rng.uniform(-delta, delta, (20, 3)); r = -p-q
        def projected_ex(momentum):
            d = 1-np.exp(1j*momentum)
            return ex[None]-d*np.conj(d[:, :1])/np.sum(abs(d)**2, axis=1)[:, None]
        T = vertex(p, q, r)
        values = np.einsum('nijk,i,nj,nk->n', T, ey, projected_ex(q), projected_ex(r))
        minimum = float(abs(values).min())
        if n >= math.ceil(2*math.pi/delta):
            assert minimum >= 2
        rows.append(dict(side=n, sampled_minimum_transverse_vertex=minimum,
                         certified_cube_bound_applicable=n >= math.ceil(2*math.pi/delta)))
    return dict(delta=delta, threshold=math.ceil(2*math.pi/delta),
                coefficient_c=delta**3/(55296*math.pi**4), checks=rows)


def zero_momentum_identity_checks():
    rng = np.random.default_rng(2026111645); rows = []
    for trial in range(12):
        q = rng.uniform(-math.pi, math.pi, 3)
        d = 1-np.exp(1j*q); P = np.eye(3)-np.outer(d, d.conj())/np.vdot(d, d)
        u = rng.normal(size=3)
        v = P@(rng.normal(size=3)+1j*rng.normal(size=3))
        w = P.conj()@(rng.normal(size=3)+1j*rng.normal(size=3))
        actual = np.einsum('ijk,i,j,k', vertex(np.zeros(3), q[None], -q[None])[0], u, v, w)
        expected = -4j*np.dot(np.sin(q), u)*np.dot(v, w)
        error = abs(actual-expected)
        assert error < 3e-12
        rows.append(dict(trial=trial, momentum=q.tolist(), projected_vertex_identity_error=float(error)))
    return rows


def grouped_holonomy_checks():
    rows = []
    for n in (2, 3, 4, 8, 16, 32, 64):
        p = 2*math.pi*np.indices((n, n, n))/n
        lam = (4*np.sum(np.sin(p/2)**2, axis=0)).ravel()[1:]
        cosine = np.cos(p[0]).ravel()[1:]; sine = np.sin(p[0]).ravel()[1:]
        first = 1/np.sqrt(lam*(lam+4))
        second = -(lam+2)/(lam*(lam+4))**1.5
        direct = 16/n**2*float(np.sum(cosine*first))
        mixing = 32/n**2*float(np.sum(sine*sine*second))
        grouped = direct+mixing
        assert grouped >= -48/n-2e-12
        rows.append(dict(side=n, direct_holonomy_Hessian_term=direct,
            negative_holonomy_Hessian_term=mixing, grouped_Hessian=grouped,
            grouped_uniform_lower_bound=-48/n, integral_c0_Riemann_estimate=-mixing/n,
            predicted_connected_cubic_limit_estimate=mixing/(2*math.pi*n)))
    return rows


def main():
    with threadpool_limits(limits=1):
        action = original_action_checks()
        coefficients = [connected_cubic(n, include_variance=n <= 4) for n in (2, 3, 4, 8, 16, 32, 64)]
        hermite = [real_hermite_check(n, coefficients[n-2]) for n in (2, 3)]
        vertex_checks = soft_vertex_checks()
        zero_vertex = zero_momentum_identity_checks()
        holonomy = grouped_holonomy_checks()
    out = dict(status='PASS', original_action_checks=action, connected_coefficients=coefficients,
        independent_real_Hermite_checks=hermite, soft_vertex_checks=vertex_checks,
        zero_soft_momentum_identity_checks=zero_vertex, grouped_holonomy_checks=holonomy,
        disconnected_vacuum_contribution_removed=True,
        complete_physical_transfer_correction_computed=False,
        physical_mass_gap_proved=False,
        scope='Connected spatial-cubic component of the periodic hard Gaussian perturbation, with constants outside this family.')
    path = ROOT/'tmp/ym-swarm-interacting-remainder-diagnostic.json'
    path.write_text(json.dumps(out, indent=2)+'\n')
    print(json.dumps(dict(status='PASS', path=str(path), sides=[r['side'] for r in coefficients],
                         coefficient_over_side=[r['coefficient_over_side'] for r in coefficients])))


if __name__ == '__main__':
    main()
