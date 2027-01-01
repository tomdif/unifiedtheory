#!/usr/bin/env python3
"""Gaussian probability certificate for a periodic logarithmic gauge chamber.

All harmonic link modes are fixed to zero. This is not the interacting
Wilson vacuum and does not compute a physical transfer gap.
"""
import json
import math

import numpy as np
from scipy import linalg, sparse
from threadpoolctl import threadpool_limits

from probe_yang_mills_connected_cubic import ROOT
from check_yang_mills_transverse_jacobian import cross, orbit_derivative
from probe_yang_mills_transverse_correction import transverse_model


def symbols(n):
    momenta = np.indices((n, n, n)).transpose(1, 2, 3, 0)
    phase = np.exp(2j*math.pi*momenta/n)
    d = 1-phase; h = 1+phase
    lam = np.sum(abs(d)**2, axis=-1)
    inv = np.zeros_like(lam); np.divide(1, lam, out=inv, where=lam > 1e-20)
    sigma = np.zeros_like(lam)
    np.divide(1, 2*np.sqrt(lam+lam*lam/4), out=sigma, where=lam > 1e-20)
    return dict(n=n, N=n**3, momenta=momenta, d=d, h=h, lam=lam, inv=inv, sigma=sigma)


def covariance_symbol(data, mu, nu):
    return data['sigma']*((mu == nu)-data['d'][..., mu]*np.conj(data['d'][..., nu])*data['inv'])


def variance_fourier(data):
    d, h, inv = data['d'], data['h'], data['inv']
    result = np.zeros_like(inv, dtype=complex); imaginary = 0.
    for mu in range(3):
        for nu in range(3):
            C = np.fft.ifftn(covariance_symbol(data, mu, nu))
            B = np.fft.ifftn(h[..., mu]*np.conj(h[..., nu])*inv)
            imaginary = max(imaginary, float(np.max(abs(C.imag))), float(np.max(abs(B.imag))))
            S = np.fft.fftn(C.real*B.real)
            result += 2*inv*np.conj(d[..., mu])*S*d[..., nu]
    assert imaginary < 2e-13 and np.max(abs(result.imag)) < 2e-12
    assert np.min(result.real) > -2e-12
    result = result.real; result[0, 0, 0] = 0.
    return result


def variance_direct_convolution(data):
    n, N = data['n'], data['N']; k = data['momenta'].reshape(-1, 3)
    dk = data['d'].reshape(-1, 3); invk = data['inv'].reshape(-1)
    sigma = data['sigma'].reshape(-1); out = np.zeros((n, n, n))
    for p in k:
        if np.all(p == 0):
            continue
        q = (p-k) % n
        hq = data['h'][tuple(q.T)]; iq = data['inv'][tuple(q.T)]
        w = np.conj(hq)*data['d'][tuple(p)]
        projected = np.sum(abs(w)**2, axis=1)-invk*abs(np.sum(np.conj(dk)*w, axis=1))**2
        assert np.min(projected) > -2e-12
        out[tuple(p)] = 2*data['inv'][tuple(p)]*np.sum(sigma*iq*projected)/N
    return out


def real_space(data):
    n, N = data['n'], data['N']; sites = data['momenta'].reshape(-1, 3)
    index = np.arange(N).reshape((n, n, n)); D = np.zeros((3*N, N))
    for x, point in enumerate(sites):
        for mu in range(3):
            target = point.copy(); target[mu] = (target[mu]+1) % n
            D[3*x+mu, x] += 1; D[3*x+mu, index[tuple(target)]] -= 1
    H = abs(D); G = D.T@D
    eigen, vectors = linalg.eigh(G); Q = vectors[:, 1:]
    assert abs(eigen[0]) < 2e-13 and eigen[1] > 0
    Ghalf = (Q/np.sqrt(eigen[1:]))@Q.T; Ginv = (Q/eigen[1:])@Q.T
    C = np.zeros((3*N, 3*N)); delta = (sites[:, None, :]-sites[None, :, :]) % n
    for mu in range(3):
        for nu in range(3):
            kernel = np.fft.ifftn(covariance_symbol(data, mu, nu)).real
            C[mu::3, nu::3] = kernel[tuple(delta.transpose(2, 0, 1))]
    assert np.max(abs(C-C.T)) < 2e-13
    assert np.max(abs(C@D)) < 2e-12
    B = H@Ginv@H.T
    V = 2*Ghalf@D.T@(C*B)@D@Ghalf
    ce, cv = linalg.eigh(C); keep = ce > 1e-11
    assert np.count_nonzero(keep) == 2*(N-1)
    factor = cv[:, keep]*np.sqrt(ce[keep])
    return dict(D=D, H=H, G=G, Q=Q, Ghalf=Ghalf, C=C, V=V, factor=factor)


def explicit_series_variance(data, space):
    N = data['N']; Gh, D, H = space['Ghalf'], space['D'], space['H']
    total = np.zeros((3*N, 3*N)); maximum_symmetry = 0.; maximum_null = 0.
    for j in range(space['factor'].shape[1]):
        field = space['factor'][:, j]
        K = -Gh@D.T@(field[:, None]*H)@Gh
        for color in range(3):
            A = np.kron(K, cross(np.eye(3)[color]))
            maximum_symmetry = max(maximum_symmetry, float(np.max(abs(A-A.T))))
            maximum_null = max(maximum_null, float(np.max(abs(A@np.kron(np.ones((N, 1)), np.eye(3))))))
            total += A@A
    error = float(np.max(abs(total-np.kron(space['V'], np.eye(3)))))
    assert maximum_symmetry < 2e-12 and maximum_null < 2e-12 and error < 2e-12
    return dict(coefficient_count=3*space['factor'].shape[1],
                coefficient_symmetry_error=maximum_symmetry,
                constant_gauge_null_error=maximum_null, explicit_variance_error=error)


def finite_matrix_checks():
    rows = []
    for n in (2, 3, 4):
        data = symbols(n); variance = variance_fourier(data); space = real_space(data)
        direct = variance_direct_convolution(data)
        convolution_error = float(np.max(abs(variance-direct)))
        spectrum_error = float(np.max(abs(np.sort(variance.ravel())-linalg.eigvalsh(space['V']))))
        assert convolution_error < 3e-12 and spectrum_error < 3e-12
        row = dict(side=n, Fourier_convolution_error=convolution_error,
                   real_space_variance_spectrum_error=spectrum_error,
                   variance_parameter=float(np.max(variance)))
        if n <= 3:
            row['independent_Gaussian_series'] = explicit_series_variance(data, space)
        rows.append(row)
    return rows


def nonlinear_checks():
    rng = np.random.default_rng(2026111619); rows = []
    for n in (2, 3, 4):
        data = symbols(n); space = real_space(data); N = data['N']
        D, H, Gh = space['D'], space['H'], space['Ghalf']
        D3 = np.kron(D, np.eye(3)); Q3 = np.kron(space['Q'], np.eye(3))
        Gh3 = np.kron(Gh, np.eye(3)); d = dict(D=sparse.csr_matrix(D))
        for beta in (1., 4., 16., 64.):
            for trial in range(4):
                X = space['factor']@rng.normal(size=(space['factor'].shape[1], 3))/math.sqrt(beta)
                maximum = float(np.max(np.linalg.norm(X, axis=1)))
                assert maximum < math.pi/2
                R = np.zeros((3*N, 3*N))
                for color in range(3):
                    K = -Gh@D.T@(X[:, color, None]*H)@Gh
                    R += np.kron(K, cross(np.eye(3)[color]))
                minimum_R = float(linalg.eigvalsh(Q3.T@R@Q3)[0])
                F = D3.T@orbit_derivative(X, d)
                minimum_F = float(linalg.eigvalsh(Q3.T@Gh3@F@Gh3@Q3)[0])
                bound = 1+minimum_R-maximum**2/2
                assert minimum_F >= bound-3e-12
                certificate = minimum_R >= -.5 and maximum <= .5
                if certificate:
                    assert minimum_F >= .375-3e-12
                rows.append(dict(side=n, beta=beta, trial=trial,
                    maximum_link_norm=maximum, minimum_normalized_linear_term=minimum_R,
                    exact_relative_FP_minimum=minimum_F, deterministic_lower=bound,
                    Gaussian_event_certificate=bool(certificate)))
    return rows


def logarithmic_bounds():
    rows = []
    for n in (2, 3, 4, 6, 8, 12, 16, 24, 32, 48, 64):
        data = symbols(n); variance = variance_fourier(data)
        positive = data['lam'] > 0
        S = float(np.sum(data['lam'][positive]**(-1.5))/data['N'])
        c = float((2/3)*np.mean(data['sigma']))
        harmonic = sum(1/j for j in range(1, n//2+1))
        value = float(np.max(variance))
        assert value <= 4*S+3e-12
        assert 4*S <= 13*harmonic/8+3e-12
        assert c <= 13/24+3e-12
        orientation_error = max(abs(float(np.mean(covariance_symbol(data, mu, mu).real))-c) for mu in range(3))
        assert orientation_error < 2e-13
        tails = []
        for beta in (64., 256., 1024.):
            exact_log = float(np.logaddexp(math.log(3*(data['N']-1))-beta/(8*value),
                                          math.log(6*math.sqrt(2)*data['N'])-beta/(16*c)))
            universal_log = float(np.logaddexp(math.log(3*data['N'])-beta/(13*harmonic),
                                              math.log(6*math.sqrt(2)*data['N'])-3*beta/26))
            assert exact_log <= universal_log+1e-12
            # Preserve very small positive bounds as logarithms; never
            # report a floating-point underflow as probability zero.
            tails.append(dict(beta=beta,
                numerical_covariance_log_tail=min(0., exact_log),
                numerical_covariance_tail=math.exp(min(0., exact_log)) if exact_log > -700 else None,
                universal_analytic_log_tail=min(0., universal_log),
                universal_analytic_tail=math.exp(min(0., universal_log)) if universal_log > -700 else None))
        rows.append(dict(side=n, gauge_dimension=3*(data['N']-1), variance_parameter=value,
            exact_convolution_upper=4*S, analytic_logarithmic_upper=13*harmonic/8,
            one_color_edge_variance=c, orientation_variance_error=orientation_error,
            Gaussian_certificate_failure_bounds=tails))
    return rows


def pinned_variances():
    """Actual pinned Gaussian limit from the prior transfer calculation.

    No periodic logarithmic estimate is asserted for these boundaries.
    """
    rows = []
    for n in (2, 3, 4, 5):
        data = transverse_model(n); D = data['geometry']['D'].toarray(); H = abs(D)
        G = D.T@D; eigen, vectors = linalg.eigh(G)
        Ghalf = (vectors/np.sqrt(eigen))@vectors.T
        C = (data['modes']*data['sigma'])@data['modes'].T
        B = H@linalg.solve(G, H.T, assume_a='pos')
        V = 2*Ghalf@D.T@(C*B)@D@Ghalf
        assert np.max(abs(V-V.T)) < 2e-12
        assert linalg.eigvalsh(V)[0] > -2e-12
        raw_variance = float(linalg.eigvalsh(V)[-1])
        # With a single interior vertex F1 is its divergence block,
        # hence identically zero on the transverse slice. This is a
        # structural identity, not a small-number truncation rule.
        single_vertex = G.shape[0] == 1
        if single_vertex:
            assert np.max(abs(V)) < 2e-12
        rows.append(dict(side=n, spatial_edges=len(D), gauge_dimension=3*G.shape[0],
                         variance_parameter=0. if single_vertex else raw_variance,
                         raw_variance_evaluation=raw_variance,
                         exact_single_vertex_zero=single_vertex,
                         maximum_one_color_edge_variance=float(np.max(np.diag(C))),
                         applicability='Fixed-box pinned Gaussian transfer limit; no uniform periodic bound imported.'))
    return rows


def main():
    with threadpool_limits(limits=1):
        result = dict(status='PASS', finite_matrix_cases=finite_matrix_checks(),
                      nonlinear_certificate_cases=nonlinear_checks(),
                      logarithmic_variance_cases=logarithmic_bounds(),
                      pinned_Gaussian_cases=pinned_variances(),
                      external_theorem='Tropp, User-Friendly Tail Bounds, Theorem 4.1',
                      external_source='https://tropp.caltech.edu/papers/Tro11-User-Friendly-preprint.pdf',
                      limitations=['Gaussian reference law with all harmonic link modes fixed to zero.',
                                   'No interacting-vacuum comparison or physical mass gap.',
                                   'Numerical covariance refinements are not interval certified.'])
    path = ROOT/'tmp/ym-gaussian-chamber-diagnostic.json'
    path.write_text(json.dumps(result, indent=2)+'\n')
    print(json.dumps(dict(status='PASS', path=str(path),
        counts={k:len(v) for k, v in result.items() if k.endswith('_cases')})))


if __name__ == '__main__':
    main()
