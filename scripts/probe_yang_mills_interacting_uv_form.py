#!/usr/bin/env python3
"""Round25 original-kinetic/IMS diagnostics; not a continuum spectral certificate."""
import os
os.environ.setdefault('OPENBLAS_NUM_THREADS', '1')
os.environ.setdefault('OMP_NUM_THREADS', '1')
os.environ.setdefault('VECLIB_MAXIMUM_THREADS', '1')
from pathlib import Path
import json
import numpy as np
from scipy.special import ive, roots_jacobi, eval_chebyu
from probe_yang_mills_linearized_blocking import qmul, qinv, qexp

ROOT = Path(__file__).resolve().parents[1]
RNG = np.random.default_rng(202611162525)


def ratio(nu, beta):
    return float(ive(nu+1, beta)/ive(nu, beta))


def bessel_integral_case(beta):
    derivatives = []
    max_mean_error = max_variance_error = max_product_error = 0.
    ratios, variances = [], []
    for nu in range(1, 9):
        x, w = roots_jacobi(160, nu-.5, nu-.5)
        w = w*np.exp(beta*(x-1)); w /= np.sum(w)
        mean = float(w @ x); var = float(w @ (x-mean)**2)
        r = ratio(nu, beta)
        # Riccati derivative independent of the positive-integral moment.
        riccati = 1-r*r-(2*nu+1)*r/beta
        assert var > 0 and r > 0
        max_mean_error = max(max_mean_error, abs(mean-r))
        max_variance_error = max(max_variance_error, abs(var-riccati))
        ratios.append(r); variances.append(var)
        c = float(ive(nu+1, beta)/ive(1, beta))
        product = float(np.prod(ratios))
        positive_derivative = c*sum(v/r0 for v, r0 in zip(variances, ratios))
        direct_derivative = c*(ratio(nu+1, beta)-ratio(1, beta)+nu/beta)
        assert positive_derivative > 0
        assert abs(positive_derivative-direct_derivative) < 3e-12
        max_product_error = max(max_product_error, abs(c-product))
        derivatives.append(positive_derivative)
    m = ratio(1, beta); k = 1-m
    assert max_mean_error < 3e-13 and max_variance_error < 3e-13
    assert 0 < k < min(1., 1.5/beta)
    # Exact symbolic first-contact coefficient is 3/(4 beta^2).
    l = 1-1.5/beta
    contact_derivative = 1-l*l-3*l/beta-1.5/beta**2
    assert abs(contact_derivative-.75/beta**2) < 1e-11
    return dict(kind='positive_Bessel_integral_monotonicity', beta=beta,
                representation_orders=8, maximum_mean_error=max_mean_error,
                maximum_variance_error=max_variance_error,
                maximum_product_error=max_product_error,
                positive_derivatives=derivatives, k_beta=k,
                sharp_elementary_upper=min(1., 1.5/beta))


def radial_nodes(n):
    theta = np.arange(1, n+1)*np.pi/(n+1)
    return np.cos(theta), 2*np.sin(theta)**2/(n+1)


def langevin(s):
    out = np.empty_like(s)
    small = abs(s) < 1e-3
    out[small] = s[small]/3-s[small]**3/45+2*s[small]**5/945
    out[~small] = 1/np.tanh(s[~small])-1/s[~small]
    return out


def radial_kernel(beta, x):
    xy = np.outer(x, x)
    ab = np.sqrt(np.maximum(0., 1-x*x))
    ab = np.outer(ab, ab)
    s = beta*ab
    # exp(beta(xy-1)) absorbs the Bessel exp(beta) normalization.
    c = np.exp(beta*(xy-1))*np.sinh(s)/s/(2*ive(1, beta)/beta)
    tilted_dot = xy+ab*langevin(s)
    d = c*(1-tilted_dot)
    derivative = c*(tilted_dot-ratio(1, beta))
    return c, d, derivative


def original_radial_transfer_case(beta, beta_sp, angular_slope):
    x, weights = radial_nodes(84)
    sqrtw = np.sqrt(weights)
    c, d, derivative = radial_kernel(beta, x)
    cm = sqrtw[:, None]*c*sqrtw[None, :]
    dm = sqrtw[:, None]*d*sqrtw[None, :]
    derivative_m = sqrtw[:, None]*derivative*sqrtw[None, :]
    m = ratio(1, beta); k = 1-m
    derivative_min = float(np.linalg.eigvalsh(derivative_m)[0])
    assert derivative_min > -3e-13
    assert np.max(abs(dm-(k*cm-derivative_m))) < 3e-14
    assert np.max(abs(c @ weights-1)) < 5e-13
    # Actual original pinned one-plaquette magnetic weight, no trial h.
    magnetic = np.exp(-beta_sp*(1-x)/2)
    kernel = magnetic[:, None]*cm*magnetic[None, :]
    eigenvalues, eigenvectors = np.linalg.eigh(kernel)
    lambda0 = eigenvalues[-1]
    h = eigenvectors[:, -1]
    if h.sum() < 0: h = -h
    assert h.min() > 0 and eigenvalues[0] > -2e-13
    t = kernel/lambda0
    ae = magnetic[:, None]*dm*magnetic[None, :]/lambda0
    assert np.linalg.eigvalsh(k*t-ae)[0] > -3e-13
    # The stationary one-sided defect is diagonal in Haar coordinates.
    one_sided = (ae @ h)/h
    global_bound = k*np.eye(len(x))+(2-k)*(np.eye(len(x))-t)
    state_weighted_margin = float(np.linalg.eigvalsh(global_bound-np.diag(one_sided))[0])
    assert state_weighted_margin > -2e-12
    pi = h*h
    p = t*h[None, :]/h[:, None]
    pair_defect = h[:, None]*ae*h[None, :]
    assert abs(pi.sum()-1) < 1e-13 and np.max(abs(p.sum(axis=1)-1)) < 2e-13
    max_identity_error = 0.
    for trial in range(8):
        psi = RNG.normal(size=len(x))+1j*RNG.normal(size=len(x))
        psi /= np.linalg.norm(psi)
        f = psi/h
        lhs = float(np.dot(abs(psi)**2, one_sided))
        cross = float(np.vdot(psi, ae @ psi).real)
        diffusion = .5*float(np.sum(pair_defect*abs(f[:, None]-f[None, :])**2))
        error = abs(lhs-cross-diffusion)
        max_identity_error = max(max_identity_error, error)
        assert error < 2e-12
        assert lhs <= k+(2-k)*float(np.vdot(psi, (np.eye(len(x))-t) @ psi).real)+2e-12
    chi0 = np.cos(angular_slope*x); chi1 = np.sin(angular_slope*x)
    delta = 1-np.outer(chi0, chi0)-np.outer(chi1, chi1)
    b = t*delta
    ims_direct = (chi0[:, None]*(np.eye(len(x))-t)*chi0[None, :]+
                  chi1[:, None]*(np.eye(len(x))-t)*chi1[None, :]-(np.eye(len(x))-t))
    assert np.max(abs(b-ims_direct)) < 4e-16
    assert np.min(angular_slope**2*ae-b) > -1e-14
    ims_spectrum = np.linalg.eigvalsh(b)
    ims_norm = float(np.max(abs(ims_spectrum)))
    assert ims_norm <= angular_slope**2*k+2e-13
    # Positive kernels do NOT imply PSD; these examples exhibit this distinction.
    assert np.linalg.eigvalsh(ae)[0] < -1e-7
    assert ims_spectrum[0] < -1e-7
    return dict(kind='original_radial_kernel_actual_Perron_IMS', beta_temporal=beta,
                beta_spatial=beta_sp, angular_slope=angular_slope,
                radial_quadrature_nodes=len(x), derivative_min_eigenvalue=derivative_min,
                state_weighted_form_min_eigenvalue=state_weighted_margin,
                maximum_complex_identity_error=max_identity_error,
                h_ratio=float((h/sqrtw).max()/(h/sqrtw).min()),
                temporal_vacuum_defect=float(h @ ae @ h), k_beta=k,
                IMS_norm=ims_norm, IMS_bound=angular_slope**2*k,
                IMS_min_eigenvalue=float(ims_spectrum[0]),
                defect_min_eigenvalue=float(np.linalg.eigvalsh(ae)[0]),
                scope='finite positive radial original-word cubature; not full Wilson spectrum')


def product(q):
    out = np.array([1., 0., 0., 0.])
    for item in q: out = qmul(out, item)
    return out


def nonlinear_loop_case(ell):
    slope = 1.3
    ratios = []; invariance_error = 0.
    for trial in range(100):
        u = qexp(RNG.normal(size=(ell, 3))*.8)
        v = qmul(u, qexp(RNG.normal(size=(ell, 3))*(.03 if trial % 2 else .7)))
        g = qexp(RNG.normal(size=(ell, 3))*.4)
        gv = qmul(qmul(g, v), qinv(np.roll(g, -1, axis=0)))
        trace_u = float(product(u)[0]); trace_v = float(product(v)[0])
        trace_gv = float(product(gv)[0])
        invariance_error = max(invariance_error, abs(trace_v-trace_gv))
        deficit = 1-np.cos(slope*(trace_u-trace_v))
        a = np.maximum(0., 1-np.sum(u*gv, axis=1))
        upper = slope**2*ell*float(a.sum())
        assert deficit <= upper+2e-13
        ratios.append(deficit/upper)
    assert invariance_error < 4e-14
    return dict(kind='original_nonlinear_gauge_covariant_loop_sensitivity',
                loop_length=ell, random_noncommuting_pairs=100,
                temporal_gauge_trace_error=invariance_error,
                maximum_pointwise_ratio=max(ratios), sensitivity_sum=slope**2*ell**2)


def anisotropic_GI_cost_case(beta):
    # Complete original plaquette loop after four edge convolutions; h=1.
    x, weights = radial_nodes(100)
    chars = np.array([eval_chebyu(l, x) for l in range(81)])
    multipliers = np.array([(ive(l+1, beta)/ive(1, beta))**4 for l in range(81)])
    c = chars.T @ (multipliers[:, None]*chars)
    assert np.max(abs(c @ weights-1)) < 2e-13
    slope = .7
    defect = 1-np.cos(slope*(x[:, None]-x[None, :]))
    actual = float(weights @ (c*defect) @ weights)
    m = ratio(1, beta)
    assert 1/beta <= 1-m**4 <= 6/beta
    lower = (slope**2/4-slope**4/12)*(1-m**4)
    upper = slope**2/4*(1-m**4)
    assert lower < actual < upper
    # Tail far beyond required precision: explicit factorial Bessel bound.
    # I_n <= (beta/2)^n exp(beta^2/4)/n! is valid but crude at beta20;
    # these diagnostics rely on quadrature convergence, not a certified tail.
    chars2 = chars[:61]; c2 = chars2.T @ (multipliers[:61, None]*chars2)
    check = float(weights @ (c2*defect) @ weights)
    assert abs(actual-check) < 2e-14
    return dict(kind='actual_anisotropic_gauge_invariant_plaquette_IMS', beta=beta,
                original_spatial_coupling=0, true_vacuum='1', slope=slope,
                exact_analytic_lower=lower, exact_analytic_upper=upper,
                radial_character_diagnostic=actual, beta_times_cost=beta*actual,
                character_truncation_comparison=abs(actual-check),
                scope='exact analytical bounds; convergent radial character diagnostic')


def schedule_case(power):
    # Tests ONLY Gentle + running, never claims a full accepted Fits instance.
    n = 20000
    mm = np.arange(n+1, dtype=float)
    links = 2*np.floor((mm+2)**power/2)+3
    logs = np.log(links)
    scales = np.cumsum(logs)
    beta = 10+11/(3*np.pi**2)*scales
    gentle = logs/scales
    fixed = links/beta
    coarse = links**3/beta
    assert gentle[-1] < .001
    ids = [999, 4999, 19999]
    return dict(kind='Gentle_running_only_scale_test', power=power,
                full_accepted_calendar_claim=False,
                samples=[dict(m=int(i+1), L=int(links[i]), gentle=float(gentle[i]),
                              fixed_loop_ratio=float(fixed[i]),
                              coarse_loop_ratio=float(coarse[i])) for i in ids],
                fixed_loop_asymptotic_exponent=power-1,
                coarse_loop_asymptotic_exponent=3*power-1)


def run():
    cases = [bessel_integral_case(b) for b in (.1, .8, 3., 12., 50.)]
    cases += [original_radial_transfer_case(*p) for p in
              ((.3, .2, .8), (1., 1.7, 1.3), (4., 2.4, .7), (12., 4., 1.6))]
    cases += [nonlinear_loop_case(n) for n in (4, 8)]
    cases += [anisotropic_GI_cost_case(b) for b in (4., 20.)]
    cases += [schedule_case(p) for p in (.25, .5, 2.)]
    return dict(status='PASS', high_level_checks=len(cases), cases=cases,
                true_vacuum_retained=True, original_GI_IMS_analytical=True,
                source_weighted_not_ordinary_probability=True,
                accepted_scale_extra_comparison_proved=False,
                actual_collective_RG_fast_form_proved=False,
                continuum_mass_gap_proved=False)


if __name__ == '__main__':
    result = run()
    path = ROOT/'tmp/ym-interacting-uv-form-diagnostic.json'
    path.write_text(json.dumps(result, indent=2)+'\n')
    print(json.dumps(dict(status=result['status'], high_level_checks=result['high_level_checks'],
                         diagnostic=str(path))))
