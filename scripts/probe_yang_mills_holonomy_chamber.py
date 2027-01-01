#!/usr/bin/env python3
"""Background-covariant Gaussian chamber checks over flat SU(2) holonomies.

Zero-momentum fluctuation coordinates remain outside this Gaussian law.
Small charged global-gauge eigenvalues are retained using an exact Ward
identity. This is not a bound for the interacting Yang--Mills vacuum.
"""
import json
import math

import numpy as np
from scipy import linalg
from threadpoolctl import threadpool_limits

from probe_yang_mills_connected_cubic import ROOT
from probe_yang_mills_gaussian_chamber import symbols, variance_fourier
from check_yang_mills_transverse_jacobian import cross, quaternion_log
from probe_yang_mills_linearized_blocking import qexp, qmul, qinv

I3 = np.eye(3)
P0 = np.diag([0., 0., 1.])
PROJECTORS = [P0, (I3-P0-1j*cross([0., 0., 1.]))/2,
              (I3-P0+1j*cross([0., 0., 1.]))/2]
CHARGES = [0, 1, -1]


def background(n, alpha):
    alpha = np.asarray(alpha, dtype=float); theta = alpha/n
    assert np.max(abs(alpha)) <= math.pi/2+1e-14
    ref = symbols(n); N = ref['N']; phases = 1-ref['d'].reshape(N, 3)
    O = np.array([sum(np.exp(-2j*s*t)*P for s, P in zip(CHARGES, PROJECTORS)).real for t in theta])
    D = np.zeros((N, 9, 3), complex); H = D.copy()
    Ghalf = np.zeros((N, 3, 3), complex); covariance = np.zeros((N, 9, 9), complex)
    T = np.zeros((N, 3, 9), complex); J = np.zeros((N, 9, 3), complex)
    smallest_ratio = math.inf
    for charge, P in zip(CHARGES, PROJECTORS):
        d = np.exp(-2j*charge*theta)[None, :]-phases
        h = np.exp(-2j*charge*theta)[None, :]+phases
        lam = np.sum(abs(d)**2, axis=1)
        invroot = np.zeros(N); np.divide(1, np.sqrt(lam), out=invroot, where=lam > 0)
        for mu in range(3):
            D[:, 3*mu:3*mu+3] += d[:, mu, None, None]*P
            H[:, 3*mu:3*mu+3] += h[:, mu, None, None]*P
            T[:, :, 3*mu:3*mu+3] += (np.conj(d[:, mu])*invroot)[:, None, None]*P
            J[:, 3*mu:3*mu+3] += (h[:, mu]*invroot)[:, None, None]*P
        Ghalf += invroot[:, None, None]*P
        for k in range(1, N):
            Pi = np.eye(3)-np.outer(d[k], np.conj(d[k]))/lam[k]
            sigma = 1/(2*math.sqrt(lam[k]+lam[k]**2/4))
            covariance[k] += sigma*np.kron(Pi, P)
        ratio = np.min(lam[1:]/ref['lam'].ravel()[1:])
        smallest_ratio = min(smallest_ratio, float(ratio))
    assert smallest_ratio >= .25-2e-13
    factors = []; roots = []
    covariance_bound_error = 0.
    for k in range(N):
        eigen, vectors = linalg.eigh(covariance[k])
        assert eigen[0] > -2e-12
        keep = eigen > 1e-12
        assert np.count_nonzero(keep) == (0 if k == 0 else 6)
        factors.append(vectors[:, keep]*np.sqrt(eigen[keep]))
        roots.append((vectors[:, keep]*np.sqrt(eigen[keep]))@vectors[:, keep].conj().T)
        if k:
            ceiling = 1/math.sqrt(ref['lam'].ravel()[k])
            covariance_bound_error = max(covariance_bound_error, float(eigen[-1]-ceiling))
            assert eigen[-1] <= ceiling+2e-12
    assert np.max(abs(np.einsum('nca,nab->ncb', D.conj().transpose(0, 2, 1), covariance))) < 3e-12
    return dict(n=n, N=N, alpha=alpha, theta=theta, O=O, D=D, H=H,
                T=T, J=J, Ghalf=Ghalf, covariance=covariance, factors=factors,
                roots=np.array(roots), ref=ref, smallest_hard_eigenvalue_ratio=smallest_ratio,
                covariance_bound_error=covariance_bound_error)


def colored_cross(vector):
    return linalg.block_diag(*[cross(v) for v in vector.reshape(3, 3)])


def background_variance(data):
    n, N = data['n'], data['N']; points = data['ref']['momenta'].reshape(-1, 3)
    index = np.arange(N).reshape((n, n, n)); V = np.zeros((N, 3, 3), complex)
    ward_error = 0.; stable_source_error = 0.
    for p, point in enumerate(points):
        for q, point_q in enumerate(points):
            k = index[tuple((point-point_q) % n)]
            if k == 0:
                continue
            for a in data['factors'][k].T:
                C = colored_cross(a)
                left = data['D'][p].conj().T@C@data['H'][q]
                right = data['H'][p].conj().T@C@data['D'][q]
                ward_error = max(ward_error, float(np.max(abs(left+right))))
                if q == 0 and p != 0:
                    # Transversality transfers the derivative onto the
                    # soft gauge argument before its inverse is taken.
                    R = data['J'][p].conj().T@C@data['T'][q].conj().T
                    if np.max(abs(data['alpha'])) > 1e-4:
                        naive = -data['T'][p]@C@data['J'][q]
                        stable_source_error = max(stable_source_error, float(np.max(abs(naive-R))))
                else:
                    R = -data['T'][p]@C@data['J'][q]
                V[p] += R@R.conj().T/N
    assert ward_error < 4e-12 and stable_source_error < 2e-10
    spectrum = np.array([linalg.eigvalsh(v) for v in V])
    assert spectrum.min() > -2e-12
    ref = data['ref']; lam = ref['lam']; S = float(np.sum(lam[lam > 0]**(-1.5))/N)
    value = float(spectrum.max()); bound = 32*S+1.5
    harmonic = sum(1/j for j in range(1, n//2+1))
    assert value <= bound and bound <= 14.5*harmonic+2e-12
    central = bool(np.all(data['alpha'] == 0))
    central_error = None
    if central:
        old = variance_fourier(ref).ravel()
        central_error = float(np.max(abs(spectrum-old[:, None])))
        assert central_error < 3e-12
    data['variance_symbol'] = V
    return dict(side=n, holonomy=data['alpha'].tolist(), variance_parameter=value,
                covariance_convolution_bound=bound, uniform_logarithmic_bound=14.5*harmonic,
                soft_gauge_variance_eigenvalues=spectrum[0].tolist(),
                smallest_hard_eigenvalue_ratio=data['smallest_hard_eigenvalue_ratio'],
                Ward_identity_error=ward_error, stable_vs_direct_source_error=stable_source_error,
                central_background_regression_error=central_error)


def explicit_series_variance(data):
    """Independent real Gaussian coefficient-square sum, including soft gauges."""
    n, N = data['n'], data['N']
    D, H, G, Gh, Q = real_operators(data)
    sites = data['ref']['momenta'].reshape(-1, 3)
    delta = (sites[:, None, :]-sites[None, :, :]) % n
    def real_covariance(symbol, size):
        kernel = np.fft.ifftn(symbol.reshape(n, n, n, size, size), axes=(0, 1, 2))
        assert np.max(abs(kernel.imag)) < 3e-13
        blocks = kernel.real[tuple(delta.transpose(2, 0, 1))]
        return blocks.transpose(0, 2, 1, 3).reshape(size*N, size*N)
    covariance = real_covariance(data['covariance'], 9)
    expected = real_covariance(data['variance_symbol'], 3)
    ev, vec = linalg.eigh(covariance); keep = ev > 1e-11
    assert np.count_nonzero(keep) == 6*(N-1)
    factor = vec[:, keep]*np.sqrt(ev[keep])
    total = np.zeros((3*N, 3*N)); symmetry_error = 0.
    for column in factor.T:
        C = linalg.block_diag(*[cross(x) for x in column.reshape(-1, 3)])
        R = -Gh@D.T@C@H@Gh
        symmetry_error = max(symmetry_error, float(np.max(abs(R-R.T))))
        total += R@R
    error = float(np.max(abs(total-expected)))
    assert symmetry_error < 3e-11 and error < 3e-11
    return dict(side=n, holonomy=data['alpha'].tolist(),
                coefficient_count=factor.shape[1], gauge_dimension=Q.shape[1],
                coefficient_symmetry_error=symmetry_error,
                real_vs_Fourier_variance_error=error)


def real_operators(data):
    n, N = data['n'], data['N']; sites = data['ref']['momenta'].reshape(-1, 3)
    index = np.arange(N).reshape((n, n, n))
    D = np.zeros((9*N, 3*N)); H = D.copy()
    for x, point in enumerate(sites):
        for mu in range(3):
            target = point.copy(); target[mu] = (target[mu]+1) % n
            y = index[tuple(target)]; row = slice(9*x+3*mu, 9*x+3*mu+3)
            D[row, 3*x:3*x+3] += data['O'][mu]
            D[row, 3*y:3*y+3] -= I3
            H[row, 3*x:3*x+3] += data['O'][mu]
            H[row, 3*y:3*y+3] += I3
    G = D.T@D; ev, vec = linalg.eigh(G)
    # Only used away from singular small holonomies; near-zero limits
    # are checked by the Ward-stabilized Fourier calculation instead.
    keep = ev > 1e-10
    assert np.count_nonzero(keep) == 3*N-(3 if np.all(data['alpha'] == 0) else 1)
    Gh = (vec[:, keep]/np.sqrt(ev[keep]))@vec[:, keep].T
    return D, H, G, Gh, vec[:, keep]


def sample_field(data, rng):
    n, N = data['n'], data['N']
    white = rng.normal(size=(n, n, n, 9))
    modes = np.fft.fftn(white, axes=(0, 1, 2), norm='ortho').reshape(N, 9)
    modes = np.einsum('nij,nj->ni', data['roots'], modes)
    field = np.fft.ifftn(modes.reshape(n, n, n, 9), axes=(0, 1, 2), norm='ortho')
    assert np.max(abs(field.imag)) < 3e-13
    return field.real.reshape(3*N, 3)


def exact_FP(X, D, H):
    blocks = []
    for x in X:
        t = np.linalg.norm(x); C = cross(x)
        a = 1/3+t*t/45+2*t**4/945 if t < 1e-4 else (1-t/math.tan(t))/(t*t)
        blocks.append(np.eye(3)+a*(C@C))
    return D.T@(linalg.block_diag(*blocks)@D-linalg.block_diag(*[cross(x) for x in X])@H)


def spatial_action(X, data, t):
    n, N = data['n'], data['N']; angles = np.zeros((3, 3)); angles[:, 2] = data['theta']
    B = qexp(angles)
    U = qmul(np.tile(B, (N, 1)), qexp(t*X)).reshape(n, n, n, 3, 4)
    total = 0.
    for mu, nu in ((0, 1), (0, 2), (1, 2)):
        word = qmul(qmul(qmul(U[..., mu, :], np.roll(U[..., nu, :], -1, axis=mu)),
                         qinv(np.roll(U[..., mu, :], -1, axis=nu))), qinv(U[..., nu, :]))
        total += float(np.sum(1-word[..., 0]))
    return total


def finite_orbit_derivative(X, data, D, F, rng):
    """Differentiate the actual quaternion gauge action in a random direction."""
    n, N = data['n'], data['N']; angles = np.zeros((3, 3))
    angles[:, 2] = data['theta']; B = np.tile(qexp(angles), (N, 1))
    U = qmul(B, qexp(X)); xi = rng.normal(size=(n, n, n, 3))
    xi /= np.linalg.norm(xi)
    step = 2e-6
    def transformed(sign):
        gauges = qexp(sign*step*xi)
        source = np.repeat(gauges.reshape(N, 4), 3, axis=0)
        target = np.stack([np.roll(gauges, -1, axis=mu) for mu in range(3)], axis=-2).reshape(3*N, 4)
        moved = qmul(qmul(source, U), qinv(target))
        return quaternion_log(qmul(qinv(B), moved)).reshape(-1)
    finite = D.T@((transformed(1)-transformed(-1))/(2*step))
    error = float(np.max(abs(finite-F@xi.reshape(-1))))
    assert error < 1e-9
    return error


def finite_field_checks():
    rng = np.random.default_rng(2026111620); rows = []
    for n in (2, 3):
        for alpha in ([0., 0., 0.], [.2, -.3, .4], [math.pi/2]*3):
            data = background(n, alpha); D, H, G, Gh, Q = real_operators(data)
            for trial in range(3):
                X = sample_field(data, rng); X /= 4*np.linalg.norm(X)
                divergence = float(np.linalg.norm(D.T@X.reshape(-1)))
                assert divergence < 3e-13
                C = linalg.block_diag(*[cross(x) for x in X])
                R = -Gh@D.T@C@H@Gh
                minimum_R = float(linalg.eigvalsh(Q.T@R@Q)[0])
                F = exact_FP(X, D, H)
                symmetry = float(np.max(abs(F-F.T))); assert symmetry < 3e-13
                minimum_F = float(linalg.eigvalsh(Q.T@Gh@F@Gh@Q)[0])
                amplitude = float(np.max(np.linalg.norm(X, axis=1)))
                lower = 1+minimum_R-amplitude*amplitude/2
                assert minimum_F >= lower-2e-11
                orbit_error = finite_orbit_derivative(X, data, D, F, rng)
                # Independent actual Wilson plaquettes check the charged
                # Hessian used for the background Gaussian covariance.
                modes = np.fft.fftn(X.reshape(n, n, n, 9), axes=(0, 1, 2), norm='ortho').reshape(data['N'], 3, 3)
                energy = 0.
                for mu, nu in ((0, 1), (0, 2), (1, 2)):
                    curl = np.einsum('nij,nj->ni', data['D'][:, 3*nu:3*nu+3], modes[:, mu])
                    curl -= np.einsum('nij,nj->ni', data['D'][:, 3*mu:3*mu+3], modes[:, nu])
                    energy += float(np.sum(abs(curl)**2))
                # Richardson cancellation of the O(t^2) finite-difference
                # error; subtract the numerically evaluated flat baseline.
                base = spatial_action(X, data, 0.)
                def second(t):
                    return (spatial_action(X, data, t)+spatial_action(X, data, -t)-2*base)/t**2
                coarse = second(.02); fine = second(.01)
                actual = (4*fine-coarse)/3
                action_error = abs(actual-energy)
                assert action_error < 5e-9
                rows.append(dict(side=n, holonomy=alpha, trial=trial,
                    divergence_error=divergence, FP_symmetry_error=symmetry,
                    exact_relative_FP_minimum=minimum_F, deterministic_lower=lower,
                    quaternion_orbit_derivative_error=orbit_error,
                    raw_Wilson_Hessian_error=abs(coarse-energy),
                    original_Wilson_Hessian_error=action_error))
    return rows


def retained_mode_checks():
    """Test the explicit small tube for noncommuting constant fluctuations."""
    rng = np.random.default_rng(2026111621); rows = []
    perpendicular = [0, 1, 3, 4, 6, 7]
    for n in (2, 3):
        for alpha in ([0., 0., 0.], [.2, -.3, .4], [math.pi/2]*3):
            data = background(n, alpha); D, H, G, Gh, Q = real_operators(data)
            constraint = data['D'][0].conj().T.real[:, perpendicular]
            null = linalg.null_space(constraint)
            for trial in range(3):
                y = np.zeros(9); y[perpendicular] = null@rng.normal(size=null.shape[1])
                y = y.reshape(3, 3); y *= (.08/n)/np.max(np.linalg.norm(y, axis=1))
                Y = np.tile(y, (data['N'], 1)); A = sample_field(data, rng)
                A /= 8*np.linalg.norm(A); X = Y+A
                assert np.linalg.norm(D.T@Y.reshape(-1)) < 3e-13
                RY = -Gh@D.T@linalg.block_diag(*[cross(z) for z in Y])@H@Gh
                norm_RY = float(np.max(abs(linalg.eigvalsh(Q.T@RY@Q))))
                bound_RY = math.sqrt(3)*n*np.max(np.linalg.norm(y, axis=1))
                assert norm_RY <= bound_RY+2e-12
                RA = -Gh@D.T@linalg.block_diag(*[cross(z) for z in A])@H@Gh
                min_RA = float(linalg.eigvalsh(Q.T@RA@Q)[0])
                F = exact_FP(X, D, H)
                actual = float(linalg.eigvalsh(Q.T@Gh@F@Gh@Q)[0])
                lower = 1+min_RA-bound_RY-np.max(np.linalg.norm(X, axis=1))**2/2
                assert actual >= lower-2e-11 and lower >= 3/8
                # The zero-momentum charged gauge block is exactly zero.
                R0 = -data['T'][0]@colored_cross(y)@data['J'][0]
                assert np.max(abs(R0)) < 3e-13
                rows.append(dict(side=n, holonomy=alpha, trial=trial,
                    retained_transverse_dimension=null.shape[1],
                    relative_retained_linear_norm=norm_RY, analytic_norm_bound=bound_RY,
                    soft_gauge_linear_block_error=float(np.max(abs(R0))),
                    exact_relative_FP_minimum=actual, deterministic_lower=float(lower)))
    return rows


def flat_chart_crossing_checks():
    """An exactly flat path crosses the fixed-background chart at t=1/2."""
    rows = []
    for n in (2, 3, 8):
        theta = .2/n
        O = linalg.expm(-2*theta*cross([0., 0., 1.]))
        D = np.vstack((O-I3, np.zeros((6, 3))))
        H = np.vstack((O+I3, 2*I3, 2*I3))
        Gh = np.diag([1/(2*math.sin(theta)), 1/(2*math.sin(theta)), 0.])
        for t in (0., .25, .5, .75, 1.):
            X = np.zeros((3, 3)); X[0, 2] = -2*t*theta
            F = exact_FP(X, D, H)
            eigen = linalg.eigvalsh((Gh@F@Gh)[:2, :2])
            r = 2*t*theta
            formula = (r/math.tan(r) if r else 1.)-2*t*theta/math.tan(theta)
            error = float(np.max(abs(eigen-formula))); assert error < 2e-13
            if t == .5:
                assert np.max(abs(eigen)) < 2e-13
            if t > .5:
                assert eigen[-1] < 0
            rows.append(dict(side=n, path_parameter=t, relative_charged_eigenvalue=float(eigen[0]),
                             closed_formula=float(formula), formula_error=error,
                             exact_spatial_action=0))
    return rows


def main():
    rows = []; series = []
    with threadpool_limits(limits=1):
        for n in (2, 3):
            for alpha in ([0., 0., 0.], [.2, -.3, .4], [math.pi/2, 0., 0.],
                          [math.pi/2]*3, [1e-3, 2e-3, -1e-3], [1e-8, 2e-8, -1e-8]):
                data = background(n, alpha)
                row = background_variance(data); rows.append(row)
                print(json.dumps(row), flush=True)
                if alpha in ([0., 0., 0.], [.2, -.3, .4], [math.pi/2]*3):
                    series.append(explicit_series_variance(data))
        checks = finite_field_checks()
        retained = retained_mode_checks(); crossings = flat_chart_crossing_checks()
    out = dict(status='PASS', background_variance_cases=rows, real_series_cases=series, finite_field_cases=checks,
        retained_mode_cases=retained, flat_chart_crossing_cases=crossings,
        limitations=['Zero-momentum fluctuations are outside the Gaussian law; a small deterministic noncommuting tube is checked separately.',
                     'No probability bound for the actual soft sector or interacting vacuum.',
                     'No physical mass-gap or finite-beta physical spectrum claim.'])
    path = ROOT/'tmp/ym-holonomy-chamber-diagnostic.json'
    path.write_text(json.dumps(out, indent=2)+'\n')
    print(json.dumps(dict(status='PASS', path=str(path), counts=[len(rows), len(series), len(checks), len(retained), len(crossings)])))


if __name__ == '__main__':
    main()
