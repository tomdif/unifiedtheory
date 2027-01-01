#!/usr/bin/env python3
"""Original-word and physical-UV observation diagnostics.

Quaternion cubatures keep original pinned Wilson words and true Perron
weights, but do not certify spectra of continuous Wilson theory. Mehler
and alias tests are explicitly quadratic models, not interacting bounds.
"""
import os
os.environ.setdefault('OPENBLAS_NUM_THREADS', '1')
os.environ.setdefault('OMP_NUM_THREADS', '1')
from itertools import product
from pathlib import Path
import json
import numpy as np
from scipy.special import roots_hermite
from probe_yang_mills_linearized_blocking import qmul, qinv, qexp

ROOT = Path(__file__).resolve().parents[1]


def original_transfer(beta):
    quats = np.concatenate((np.eye(4), -np.eye(4)))
    labels = np.asarray(list(product(range(8), repeat=2)))
    q, r = quats[labels[:, 0]], quats[labels[:, 1]]
    # Two parallel free spatial links in adjacent plaquettes: one shared
    # original face q r^-1 and three identity-pinned faces per free link.
    shared = qmul(q, qinv(r))[:, 0]
    magnetic = shared+3*q[:, 0]+3*r[:, 0]
    temporal = q@q.T+r@r.T
    K = np.exp(beta*(magnetic[:, None]/2+temporal+magnetic[None, :]/2))/64
    values, vectors = np.linalg.eigh(K)
    h = vectors[:, -1]
    if h.sum() < 0: h = -h
    assert np.min(h) > 0
    T = K/values[-1]
    pi = h*h
    P = T*h[None, :]/h[:, None]
    assert np.max(np.abs(P.sum(axis=1)-1)) < 2e-12
    assert np.max(np.abs(pi@P-pi)) < 2e-12
    columns = np.zeros((64, 8))
    for observed in range(8):
        mask = labels[:, 1] == observed
        columns[mask, observed] = h[mask]/np.sqrt(pi[mask].sum())
    assert np.max(np.abs(columns.T@columns-np.eye(8))) < 2e-14
    E = columns@columns.T
    Q = np.eye(64)-E
    k = np.tanh(beta)
    fast_norm = np.linalg.norm(T@Q, 2)
    assert fast_norm <= k+2e-12
    global_floor = np.linalg.eigvalsh(np.eye(64)-T@T-(1-k*k)*Q).min()
    assert global_floor > -2e-12
    # The algebraic proof uses this exact reduction. The finite diagnostic
    # builds a numerical cyclic space and checks only stable residuals.
    # Separate transfer spectral clusters before spanning; a raw high-power
    # Krylov matrix loses small eigenvalue directions to numerical conditioning.
    clusters = []
    for i, value in enumerate(values/values[-1]):
        if not clusters or value-values[clusters[-1][-1]]/values[-1] > 1e-10:
            clusters.append([i])
        else:
            clusters[-1].append(i)
    blocks = []
    for group in clusters:
        eig = vectors[:, group]
        U, s, _ = np.linalg.svd(eig.T@columns, full_matrices=False)
        blocks.append(eig@U[:, s > 1e-10])
    retained = np.concatenate(blocks, axis=1)
    Qcyc = np.eye(64)-retained@retained.T
    residual = np.linalg.norm(Qcyc@T-T@Qcyc, 2)
    assert residual < 2e-8
    assert np.linalg.norm(T@Qcyc, 2) <= k+2e-8
    low = vectors[:, values/values[-1] > k+1e-8]
    assert np.linalg.norm(Qcyc@low, 2) < 2e-8
    loop = shared
    source = Q@(h*loop)
    assert source@source > 1e-8
    actual_cost = float(source@(np.eye(64)-T)@source/(source@source))
    assert actual_cost >= 1-k-2e-12
    return dict(kind='original_pinned_Wilson_quaternion_transfer_with_true_Perron',
                beta=beta, hidden_links=1, kinetic_bound=float(k),
                actual_cubature_fast_norm=float(fast_norm),
                global_form_minimum=float(global_floor),
                loop_innovation_cost=actual_cost,
                cyclic_commutator_residual=float(residual),
                continuous_Wilson_spectrum_certified=False)


def spatial_action(U):
    total = 0.
    for mu in range(3):
        for nu in range(mu+1, 3):
            a = U[..., mu, :]
            b = np.roll(U[..., nu, :], -1, axis=mu)
            c = qinv(np.roll(U[..., mu, :], -1, axis=nu))
            d = qinv(U[..., nu, :])
            total += np.sum(1-qmul(qmul(qmul(a, b), c), d)[..., 0])
    return float(total)


def word_case(L, beta, x, y):
    n = 2*L
    N = n**3
    coords = np.indices((n, n, n))
    mode = np.sqrt(2/N)*np.sin(np.pi*coords[1]/L)
    lam = 4*np.sin(np.pi/(2*L))**2
    delta = np.roll(mode, -1, axis=1)-mode
    assert abs(np.sum(mode*mode)-1) < 2e-14
    assert abs(np.sum(delta*delta)-lam) < 2e-14
    assert abs(np.sum(mode**4)-3/(2*N)) < 2e-14
    assert abs(np.sum(delta**4)-3*lam*lam/(2*N)) < 2e-14
    def field(amplitude):
        U = np.zeros((n, n, n, 3, 4)); U[..., 0] = 1
        log = np.zeros((n, n, n, 3)); log[..., 2] = amplitude*mode/np.sqrt(beta)
        U[..., 0, :] = qexp(log)
        return U
    U, V = field(x), field(y)
    temporal = float(np.sum(1-qmul(U, qinv(V))[..., 0]))
    action = beta*(temporal+(spatial_action(U)+spatial_action(V))/2)
    quadratic = (y-x)**2/2+lam*(x*x+y*y)/4
    bound = ((y-x)**4+lam**2*(x**4+y**4)/2)/(16*beta*N)
    error = quadratic-action
    assert error >= -3e-10 and error <= bound+3e-10
    # Independent explicit scalar cosine evaluation of every nontrivial word.
    cosine = beta*(np.sum(1-np.cos((y-x)*mode/np.sqrt(beta)))
                   +np.sum(1-np.cos(x*delta/np.sqrt(beta)))/2
                   +np.sum(1-np.cos(y*delta/np.sqrt(beta)))/2)
    assert abs(action-cosine) < 3e-10
    return dict(kind='original_SU2_Nyquist_words_and_global_Cartan_remainder',
                L=L, fine_side=n, beta=beta, amplitudes=[x, y],
                original_normalized_mode_lambda=float(lam),
                original_slab_action=float(action), quadratic=float(quadratic),
                actual_remainder=float(error), analytic_remainder_bound=float(bound),
                unintegrated_curve_not_interacting_ground_state=True)


def mehler_case(L):
    lam = 4*np.sin(np.pi/(2*L))**2
    omega = np.sqrt(lam+lam*lam/4)
    f = 2*np.arcsinh(np.sqrt(lam)/2)
    q = np.exp(-f)
    A = 1+lam/2+omega
    top = np.sqrt(2*np.pi/A)
    sigma = 1/(2*omega)
    nodes, weights = roots_hermite(80)
    ys = np.sqrt(2/A)*nodes
    errors = []
    for x in (-.8, .2, 1.1):
        kernel_weight = np.sqrt(2/A)*weights*np.exp(x*ys-(1+lam/2)*x*x/2)
        ground = top*np.exp(-omega*x*x/2)
        ratios = [np.sum(kernel_weight)/ground,
                  np.sum(kernel_weight*ys)/ground,
                  np.sum(kernel_weight*(ys*ys-sigma))/ground]
        expected = [1., q*x, q*q*(x*x-sigma)]
        errors.extend(abs(a-b) for a, b in zip(ratios, expected))
    assert max(errors) < 2e-12
    assert L*f >= np.sqrt(2)
    assert abs(q/(1-q*q)-sigma) < 1e-12
    return dict(kind='original_quadratic_Mehler_vacuum_and_physical_clock',
                L=L, lambda_value=float(lam), width=float(omega),
                heat_energy_in_coarse_units=float(L*f),
                singlet_heat_energy_in_coarse_units=float(2*L*f),
                multiplier=float(q), maximum_integral_error=float(max(errors)),
                width_not_identified_with_excitation_energy=True)


def alias_case(L, M, J):
    n = L*M
    indices = np.arange(n)
    signed = np.where(indices <= n//2, indices, indices-n)
    p = 2*np.pi*signed/n
    lam = 4*np.sin(p/2)**2
    cutoff = 4*np.sin(np.pi/(2*L))**2
    W = np.ones(n)
    nonzero = signed != 0
    W[nonzero] = (np.sin(L*p[nonzero]/2)/(L*np.sin(p[nonzero]/2)))**J
    # Zeros of the exact roll symbol, set by their integer phase rather
    # than by roundoff. The soft zero mode is separately retained.
    W[(indices % M == 0) & nonzero] = 0
    observed = np.zeros((n, n))
    for coarse in range(M):
        classes = {}
        for j in indices[indices % M == coarse]:
            key = min(int(j), n-int(j))
            classes.setdefault(key, []).append(int(j))
        for group in classes.values():
            coeff = W[group]
            if np.dot(coeff, coeff) > 1e-25:
                observed[np.ix_(group, group)] = np.outer(coeff, coeff)/np.dot(coeff, coeff)
    low = (lam < cutoff-1e-13) & nonzero
    assert np.linalg.norm((np.eye(n)-observed)[:, low]) < 2e-13
    assert np.max(np.abs(observed@observed-observed)) < 2e-13
    heat = np.diag(np.exp(-2*np.arcsinh(np.sqrt(lam)/2)))
    assert np.max(np.abs(observed@heat-heat@observed)) < 2e-13
    coarse_heat = np.linalg.matrix_power(heat, L)
    assert np.max(np.abs(observed@coarse_heat-coarse_heat@observed)) < 2e-13
    plus, minus = M//2, n-M//2
    blind = np.zeros(n); blind[plus] = 1/np.sqrt(2); blind[minus] = -1/np.sqrt(2)
    assert abs(lam[plus]-cutoff) < 2e-14 and abs(W[plus]) > 0
    assert np.linalg.norm(observed@blind) < 2e-13
    assert np.max(np.abs(np.sin(np.pi*np.arange(M)))) < 2e-14
    assert np.all(1-W[low] <= J*(L*L-1)*p[low]**2/24+1e-14)
    # Independent all-coordinate alias geometry for scalar 3D dispersion.
    low3 = 0
    for j in product(range(-M//2+1, M//2), repeat=3):
        phase = 2*np.pi*np.asarray(j)/n
        value = 4*np.sum(np.sin(phase/2)**2)
        if value >= cutoff-1e-13: continue
        for a in product(range(L), repeat=3):
            if a == (0, 0, 0): continue
            shifted = phase+2*np.pi*np.asarray(a)/L
            other = 4*np.sum(np.sin(shifted/2)**2)
            assert other > value+1e-13
        low3 += 1
    return dict(kind='strict_quadratic_future_alias_capture_and_Nyquist_tie',
                L=L, coarse_side=M, roll_count=J,
                recovered_nonzero_1D_modes=int(low.sum()),
                recovered_3D_scalar_momenta=low3,
                strict_cutoff_lambda=float(cutoff),
                nonzero_Nyquist_roll_multiplier=float(W[plus]),
                allowed_observation_time_step_in_fine_units=L,
                Nyquist_sine_invisible=True,
                actual_nonlinear_physical_capture_claimed=False)


def scale_case():
    c = 11/(3*np.pi**2)
    exponents = [1-2*b*c for b in (1, 2, 3)]
    assert exponents[0] > 0 and exponents[1] < 0
    rows = []
    for s in (8., 16., 24.):
        beta = c*s+1
        threshold = -np.log(np.tanh(beta))*np.exp(s)
        asymptotic = 2*np.exp(s-2*beta)
        assert abs(threshold/asymptotic-1) < 2e-7
        rows.append(dict(log_inverse_spacing=s, beta=float(beta),
                         exact_single_link_threshold=float(threshold),
                         leading_asymptotic=float(asymptotic)))
    return dict(kind='accepted_SU2_running_slope_and_certified_UV_threshold',
                slope=float(c), b123_logarithmic_exponents=exponents,
                representative_running_samples=rows,
                source_cutoff_order_not_replaced_by_samples=True)


def main():
    cases = [original_transfer(b) for b in (.2, .5, 1., 1.6)]
    cases += [word_case(*args) for args in ((3, 20., 2., -.7), (3, 50., -.9, 1.3),
                                          (5, 30., 3., -.5), (7, 40., -2., 1.))]
    cases += [mehler_case(L) for L in (3, 5, 11)]
    cases += [alias_case(*args) for args in ((3, 8, 1), (5, 6, 2), (9, 4, 3))]
    cases.append(scale_case())
    result = dict(status='PASS', high_level_cases=len(cases), cases=cases,
                  continuum_mass_gap_proved=False,
                  actual_RG_invisible_sector_energy_bound_proved=False)
    path = ROOT/'tmp/ym-physical-uv-observation-diagnostic.json'
    path.write_text(json.dumps(result, indent=2)+'\n')
    print(json.dumps(dict(status='PASS', high_level_cases=len(cases), diagnostic=str(path))))


if __name__ == '__main__':
    main()
