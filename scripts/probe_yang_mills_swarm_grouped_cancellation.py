#!/usr/bin/env python3
"""Grouped original-Wilson coefficients with boundary constant fields frozen.

The quantity is a conditional hard-kernel cluster form. It is not an
expansion of the full periodic physical spectrum, whose constant modes
have their own quartic dynamics.
"""
import json
import math

import numpy as np
from scipy import linalg
from threadpoolctl import threadpool_limits

from probe_yang_mills_connected_cubic import ROOT, real_fourth_moment, detjet, direct_entry, mixing_matrix, PERMS
from probe_yang_mills_swarm_interacting_remainder import modes, connected_cubic, PAIRS


def word(data, kind, axis):
    N = data['N']; p = data['p']
    W = np.zeros((N, 4, 7), complex)
    if kind in ('u', 'v'):
        mu, nu = axis; offset = 0 if kind == 'u' else 3
        W[:, 0, offset+mu] = 1
        W[:, 1, offset+nu] = np.exp(1j*p[:, mu])
        W[:, 2, offset+mu] = -np.exp(1j*p[:, nu])
        W[:, 3, offset+nu] = -1
    else:
        mu = axis
        W[:, 0, 6] = 1
        W[:, 1, 3+mu] = 1
        W[:, 2, 6] = -np.exp(1j*p[:, mu])
        W[:, 3, mu] = -1
    return W


def covariance_jets(data, left, right):
    """Fourier covariances (value, ds, dt, dst) under the radial soft tilt."""
    sigma = data['sigma']; q = np.exp(-data['f']); P = data['P']
    soft = data['soft']; m = data['m']
    dot = lambda a, b: np.einsum('nki,nij,nlj->nkl', a, P, b.conj(), optimize=True)
    lu, lv = left[..., :3], left[..., 3:6]
    ru, rv = right[..., :3], right[..., 3:6]
    inv = np.zeros(data['N']); inv[1:] = 1/data['lam'][1:]
    base = sigma[:, None, None]*(dot(lu, ru)+dot(lv, rv)+q[:, None, None]*(dot(lu, rv)+dot(lv, ru)))
    base += inv[:, None, None]*left[..., 6][:, :, None]*right[..., 6][:, None, :].conj()
    ax, ay = lu+q[:, None, None]*lv, q[:, None, None]*lu+lv
    bx, by = ru+q[:, None, None]*rv, q[:, None, None]*ru+rv
    weight = sigma*soft
    ds = (2/math.sqrt(m))*weight[:, None, None]*dot(ax, bx)
    dt = (2/math.sqrt(m))*weight[:, None, None]*dot(ay, by)
    dst = (4/m)*(q*weight)[:, None, None]*(dot(ax, by)+dot(ay, bx))
    return np.array([base, ds, dt, dst])


def local_quartic(data, kind):
    rho = math.exp(-2*float(np.min(data['f'][1:])))
    result = 0.
    for axis in (PAIRS if kind == 'u' else range(3)):
        W = word(data, kind, axis)
        G = covariance_jets(data, W, W).mean(axis=1)
        assert np.max(abs(G.imag)) < 3e-12
        assert np.max(abs(G-G.transpose(0, 2, 1).conj())) < 3e-12
        result -= data['N']*float(real_fourth_moment(G.real[:, None])[3, 0])/(6*rho)
    # The two spatial boundaries each carry weight1/2; by symmetry their
    # mixed tilt derivative is the same, so one copy has total weight1.
    return result


def temporal_square(data):
    n, N = data['n'], data['N']
    rho = math.exp(-2*float(np.min(data['f'][1:])))
    total = 0.; linear = 0.; imaginary_error = 0.
    for mu in range(3):
        W = word(data, 'temporal', mu); left = W[:, :3]+W[:, 1:]
        for nu in range(mu, 3):
            W = word(data, 'temporal', nu); right = W[:, :3]+W[:, 1:]
            G = covariance_jets(data, left, right)
            G = np.fft.ifftn(G.reshape(4, n, n, n, 3, 3), axes=(1, 2, 3)).reshape(4, N, 3, 3)
            imaginary_error = max(imaginary_error, float(np.max(abs(G.imag))))
            total += (1 if mu == nu else 2)*float(detjet(G.real)[3].sum())
            single = G.real.copy(); single[1:3] = 0
            linear += (1 if mu == nu else 2)*float(detjet(single)[3].sum())
    assert imaginary_error < 2e-12
    return -N*total/(2*rho), -N*linear/(2*rho), imaginary_error


def quotient_metric(data):
    n, N = data['n'], data['N']; points = data['points']
    d = 1-np.exp(1j*data['p']); h = 1+np.exp(1j*data['p'])
    m = data['m']; base = 5/9+4/(9*N)
    gg_sum = 0.; off_sum = 0.
    for ik in np.flatnonzero(data['soft']):
        ip = data['index'][tuple(((points+points[ik]) % n).T)]
        keep = (np.arange(N) != 0) & (ip != 0)
        row = d[ip[keep]].conj()*h[keep]
        weight = 1/(data['lam'][ip[keep]]*data['lam'][keep])
        Tgg = (row.conj().T*weight)@row/N
        Toff = np.diag(2*abs(h[ik])**2/(N*data['lam'][ik]))
        gg_sum += float(np.trace(data['P'][ik]@Tgg).real)
        off_sum += float(np.trace(data['P'][ik]@Toff).real)
    gg, off = gg_sum/m, off_sum/m
    sigma = float(data['sigma'][np.flatnonzero(data['soft'])[0]])
    return dict(metric=base+gg+off, base=base, gauge_quadratic=gg,
                moving_constant_block=off, coefficient=4*sigma*(base+gg+off),
                moving_constant_extra_coefficient=4*sigma*(2/(3*N)+off))


def coefficient(n):
    data = modes(n)
    spatial_cubic = connected_cubic(n)['connected_spatial_cubic_coefficient']
    spatial_quartic = local_quartic(data, 'u')
    temporal_quartic = local_quartic(data, 'temporal')
    temporal_cubic, temporal_single, error = temporal_square(data)
    jacobian = quotient_metric(data)
    total = spatial_cubic+spatial_quartic+temporal_quartic+temporal_cubic+jacobian['coefficient']
    return dict(side=n, spatial_cubic_combined=spatial_cubic,
        spatial_quartic=spatial_quartic, temporal_quartic=temporal_quartic,
        temporal_cubic_square=temporal_cubic, quotient_Jacobian=jacobian,
        temporal_cubic_single_source=temporal_single,
        temporal_cubic_double_source=temporal_cubic-temporal_single,
        conditional_hard_cluster_form=total, total_over_side=total/n,
        without_moving_constant_extra=total-jacobian['moving_constant_extra_coefficient'],
        covariance_reality_error=error)


def dense_metric_checks():
    from probe_yang_mills_swarm_nonflat_measure import model, augmented
    rows = []
    for n in (2, 3):
        data = model(n, [0., 0., 0.]); N = n**3
        points = data['points']; fields = []
        for mu in range(3):
            waves = [np.cos(2*math.pi*points[:, mu]/n)/math.sqrt(N)] if n == 2 else [
                math.sqrt(2/N)*np.cos(2*math.pi*points[:, mu]/n),
                math.sqrt(2/N)*np.sin(2*math.pi*points[:, mu]/n)]
            for nu in range(3):
                if mu == nu:
                    continue
                for wave in waves:
                    A = np.zeros((N, 3, 3)); A[:, nu, 0] = wave; fields.append(A)
        values = []
        for A in fields:
            out = augmented(data, A)
            C = out['C']; V = data['V']; R = out['R']
            values.append(float(np.sum(A*A))/3-float(np.trace(V.T@(C@C)@V))/3+float(np.sum(R*R))/2)
        expected = quotient_metric(modes(n))['metric']
        error = abs(float(np.mean(values))-expected)
        assert error < 3e-12
        rows.append(dict(side=n, moving_slice_quadratic_metric=float(np.mean(values)),
                         Fourier_metric=expected, error=error))
    return rows


def dense_slab_check(n, reference):
    """Independent real scalar eigenmodes and the existing full-slab code."""
    N = n**3; points = np.indices((n, n, n)).reshape(3, -1).T
    index = np.arange(N).reshape(n, n, n)
    D = np.zeros((3*N, N)); curl = np.zeros((3*N, 3*N)); faces = []
    source = np.repeat(np.arange(N), 3); target = []
    for x, point in enumerate(points):
        for mu in range(3):
            neighbor = point.copy(); neighbor[mu] = (neighbor[mu]+1) % n
            y = index[tuple(neighbor)]; target.append(y)
            D[3*x+mu, x] += 1; D[3*x+mu, y] -= 1
        for j, (mu, nu) in enumerate(PAIRS):
            xm = point.copy(); xm[mu] = (xm[mu]+1) % n
            xn = point.copy(); xn[nu] = (xn[nu]+1) % n
            face = [3*x+mu, 3*index[tuple(xm)]+nu, 3*index[tuple(xn)]+mu, 3*x+nu]
            faces.append(face); curl[3*x+j, face] += [1, 1, -1, -1]
    faces = np.array(faces); target = np.array(target)
    Q = linalg.null_space(np.column_stack((D[:, 1:], np.tile(np.eye(3), (N, 1)))).T)
    lam, U = linalg.eigh(Q.T@curl.T@curl@Q); Q = Q@U
    q = np.exp(-2*np.arcsinh(np.sqrt(lam)/2)); sigma = 1/(2*np.sqrt(lam+lam*lam/4))
    r = len(lam); m = int(np.count_nonzero(abs(lam-lam[0]) < 1e-11))
    W = linalg.null_space(np.ones((1, N)))
    gram = W.T@D.T@D@W; ev, rotation = linalg.eigh(gram)
    gauge = W@(rotation/np.sqrt(ev))@rotation.T
    dimension = 2*r+N-1
    u = np.zeros((3*N, dimension)); v = u.copy(); z = np.zeros((N, dimension))
    u[:, :r] = Q*np.sqrt(sigma)
    v[:, :r] = Q*(q*np.sqrt(sigma)); v[:, r:2*r] = Q*np.sqrt(q)
    z[:, 2*r:] = gauge
    signs = np.array([1, 1, -1, -1])
    words = np.concatenate((u[faces]*signs[None, :, None], v[faces]*signs[None, :, None],
        np.stack((z[source], v, -z[target], -u), axis=1)))
    weights = np.r_[np.full(6*N, .5), np.ones(3*N)]
    S = np.eye(m)/math.sqrt(m)
    data = dict(r=r, m=m, q=q, sigma=sigma, words=words, weights=weights,
        triples=words[:, :3]+words[:, 1:], bases=[S],
        fields=np.zeros((0, dimension)), haar=np.zeros(0))
    direct = direct_entry(S, S, data)
    mix = mixing_matrix(data)
    total = float(direct.sum()+mix['quintic'][0, 0]+mix['cubic'][0, 0])+reference['quotient_Jacobian']['coefficient']
    temporal = dict(data, words=words[6*N:], triples=data['triples'][6*N:], weights=weights[6*N:])
    td = direct_entry(S, S, temporal)
    errors = dict(total_error=abs(total-reference['conditional_hard_cluster_form']),
        temporal_square_error=abs(td[0]-reference['temporal_cubic_square']),
        temporal_quartic_error=abs(td[1]-reference['temporal_quartic']),
        full_quartic_error=abs(direct[1]-reference['spatial_quartic']-reference['temporal_quartic']))
    assert max(errors.values()) < 3e-10
    return dict(side=n, real_modes=r, soft_multiplicity=m, real_full_slab_coefficient=total, **errors)


def leading_integrand_checks():
    rng = np.random.default_rng(2026111701); rows = []
    for trial in range(40):
        p = rng.uniform(-math.pi, math.pi, 3)
        a = 4*np.sin(p/2)**2; lam = float(a.sum()); a2 = float(a@a)
        sine2 = float(np.sum(np.sin(p)**2)); S2 = (lam*lam-a2)/2
        sigma = 1/(2*math.sqrt(lam+lam*lam/4))
        f = 2*math.asinh(math.sqrt(lam)/2); q = math.exp(-f)
        second = -(lam+2)/(lam*(lam+4))**1.5
        spatial_quartic_response = sigma*(-48+14*lam-6*S2/lam)
        temporal_quartic_response = 6-36/lam+4*sigma*(1-q)
        temporal_cubic_variance = 12*sigma*(1-q)*(8-lam+a2/lam)/lam+48*sine2/lam**2
        # Independent original-word covariance differentiation for the
        # two quartic responses and the temporal cubic contraction.
        d = 1-np.exp(1j*p); P = np.eye(3)-np.outer(d, d.conj())/lam
        covariance = np.zeros((7, 7), complex)
        covariance[:3, :3] = covariance[3:6, 3:6] = sigma*P
        covariance[:3, 3:6] = covariance[3:6, :3] = sigma*q*P
        covariance[6, 6] = 1/lam
        dummy = dict(N=1, p=p[None])
        raw_spatial = 0.; raw_temporal = 0.; raw_cubic = 0.
        for pair in PAIRS:
            W = word(dummy, 'u', pair)[0]
            L = np.zeros((4, 3)); mu, nu = pair
            L[0, mu] = 1; L[1, nu] = 1; L[2, mu] = -1; L[3, nu] = -1
            G = np.zeros((4, 1, 4, 4)); G[0, 0] = (W@covariance@W.conj().T).real; G[3, 0] = L@L.T
            raw_spatial += float(real_fourth_moment(G)[3, 0])
        for mu in range(3):
            W = word(dummy, 'temporal', mu)[0]
            L = np.array([0., 1., 0., -1.])
            G = np.zeros((4, 1, 4, 4)); G[0, 0] = (W@covariance@W.conj().T).real; G[3, 0] = np.outer(L, L)
            raw_temporal += float(real_fourth_moment(G)[3, 0])
            B = W[:3]+W[1:]; H = B@covariance@B.conj().T
            K = np.outer([1., 1., -1.], [1., 1., -1.])
            for perm, sign in PERMS:
                for arow in range(3):
                    b, c = [v for v in range(3) if v != arow]
                    raw_cubic += 6*sign*K[arow, perm[arow]]*float((H[b, perm[b]]*H[c, perm[c]].conj()).real)
        vertex_error = max(abs(raw_spatial-spatial_quartic_response),
                           abs(raw_temporal-temporal_quartic_response),
                           abs(raw_cubic-temporal_cubic_variance))
        assert vertex_error < 3e-10
        jacobian = 5/9+4*sine2/(3*lam**2)
        cubic = (16/3)*sine2*second
        total = jacobian-(spatial_quartic_response+temporal_quartic_response)/9-temporal_cubic_variance/18+cubic
        divergence = (4/3)*((6-lam)*sigma+4*sine2*second)
        error = abs(total-divergence)
        assert error < 3e-12
        rows.append(dict(trial=trial, momentum=p.tolist(), full_leading_integrand_times_pi=total,
                         momentum_divergence_times_pi=divergence, identity_error=error,
                         original_word_response_error=vertex_error))
    return rows


def main():
    with threadpool_limits(limits=1):
        metric = dense_metric_checks()
        leading = leading_integrand_checks()
        coefficients = []
        for n in (2, 3, 4, 8, 16, 32):
            row = coefficient(n); coefficients.append(row)
            print(json.dumps(dict(side=n, total=row['conditional_hard_cluster_form'],
                                  total_over_side=row['total_over_side'])), flush=True)
        slab = [dense_slab_check(n, coefficients[n-2]) for n in (2, 3)]
    out = dict(status='PASS', conditional_hard_coefficients=coefficients,
        independent_moving_constant_metric_checks=metric, leading_integrand_checks=leading,
        independent_real_full_slab_checks=slab,
        boundary_constant_field_coordinates_frozen=True,
        complete_moving_constant_Jacobian_retained=True,
        full_periodic_physical_spectral_coefficient_identified=False,
        physical_mass_gap_proved=False)
    path = ROOT/'tmp/ym-swarm-grouped-cancellation-diagnostic.json'
    path.write_text(json.dumps(out, indent=2)+'\n')
    print(json.dumps(dict(status='PASS', path=str(path))))


if __name__ == '__main__':
    main()
