#!/usr/bin/env python3
"""Check uniform joint moments for linear roll blocking plus curvature noise.

The Gaussian model and the model with exact SU2 noise imaginary parts
both use linear addition. Neither is the nonlinear Yang-Mills measure.
The analytic proof, including alias sums, is in the external README.
"""
from __future__ import annotations

import hashlib
import itertools
import json
import math
from pathlib import Path

import numpy as np
import mpmath as mp
from scipy.special import ive, logsumexp

ROOT = Path(__file__).resolve().parents[1]
PIN = ROOT/'tmp/ym-20261028-upstream/submissions/openai-20261028/submission'
FACES = list(itertools.combinations(range(4), 2))


def momenta(n):
    return np.stack(np.meshgrid(*([2*np.pi*np.arange(n)/n]*4), indexing='ij'), axis=-1)


def uniform_filter(q, length):
    centers = np.arange(length)-(length-1)/2
    value = np.mean(np.exp(1j*q[..., None]*centers), axis=-1)
    assert np.max(np.abs(value.imag)) < 2e-14
    return value.real


def segment(q, length):
    return length*uniform_filter(q, length)*np.exp(1j*q*(length-1)/2)


def wedge(q):
    d = np.exp(1j*q)-1
    w = np.zeros(q.shape[:-1]+(6, 4), dtype=complex)
    for p, (i, j) in enumerate(FACES):
        w[..., p, j], w[..., p, i] = d[..., i], -d[..., j]
    return w, np.sum(np.abs(d)**2, axis=-1)


def curl_covariance(q):
    w, eigen = wedge(q)
    return w@np.swapaxes(w.conj(), -1, -2), eigen


def curvature_projection(q):
    cov, eigen = curl_covariance(q)
    return np.divide(cov, eigen[..., None, None], out=np.zeros_like(cov),
                     where=eigen[..., None, None] > 1e-25)


def aliases(k, length, power):
    q = (k[..., None]+2*np.pi*np.arange(length))/length
    return np.sum(np.abs(uniform_filter(q, length))**(2*power), axis=-1)


def alias_checks():
    rows = []
    k = np.linspace(-math.pi, math.pi, 513)
    for length in [3, 5, 7, 15]:
        g1, g2 = aliases(k, length, 1), aliases(k, length, 2)
        formula = 1-(1-length**-2)/6*np.abs(np.exp(1j*k)-1)**2
        assert np.max(np.abs(g1-1)) < 2e-13
        assert np.max(np.abs(g2-formula)) < 2e-13
        for power in [2, 3, 4, 8, 32]:
            g = aliases(k, length, power)
            assert np.min(g) >= 0 and np.max(g-g2) < 2e-13
        rows.append(dict(block_length=length, angles=len(k),
                         g1_error=float(np.max(np.abs(g1-1))),
                         g2_error=float(np.max(np.abs(g2-formula)))))
    return rows


def operator_balance():
    rows = []
    for n in [2, 3, 4, 8]:
        q = momenta(n)
        noise, eigen = curl_covariance(q)
        for length, depth in [(3, 2), (3, 4), (5, 2), (5, 4)]:
            gj, gj1 = aliases(q, length, depth), aliases(q, length, depth+1)
            diagonal = np.empty(q.shape[:-1]+(6,))
            for p, (i, j) in enumerate(FACES):
                components = gj.copy()
                components[..., i], components[..., j] = gj1[..., i], gj1[..., j]
                diagonal[..., p] = np.prod(components, axis=-1)
            assert np.max(diagonal-(1-eigen[..., None]/27)) < 2e-13
            defect = np.broadcast_to(np.eye(6), q.shape[:-1]+(6, 6)).copy().astype(complex)
            for p in range(6):
                defect[..., p, p] -= diagonal[..., p]
            defect -= noise/27
            smallest = float(np.linalg.eigvalsh(defect).min())
            assert smallest >= -3e-13
            assert np.max(np.abs(defect[0, 0, 0, 0])) < 3e-13
            rows.append(dict(coarse_period=n, block_length=length, roll_depth=depth,
                             modes=n**4, minimum_balance_eigenvalue=smallest))
    return rows


def dense_operator_checks():
    rows = []
    coarse, length = 2, 3
    fine = coarse*length
    q = momenta(fine)
    for depth in [2, 4]:
        u = uniform_filter(q, length)
        filt = np.prod(u**depth, axis=-1)
        seg = segment(q, length)
        # Test the (0,1) component by constructing the spatial convolution.
        symbol = filt*seg[..., 0]*seg[..., 1]
        kernel = np.fft.ifftn(symbol).real
        matrix = np.array([np.roll(kernel, tuple(length*x for x in site), axis=(0, 1, 2, 3)).ravel()
                           for site in itertools.product(range(coarse), repeat=4)])
        gram = matrix@matrix.T
        kc = momenta(coarse)
        g = aliases(kc, length, depth)
        gp = aliases(kc, length, depth+1)
        exact = gp[..., 0]*gp[..., 1]*g[..., 2]*g[..., 3]
        err = float(np.max(np.abs(np.sort(np.linalg.eigvalsh(gram))-np.sort(exact.ravel()))))
        assert err < 3e-12
        rows.append(dict(fine_period=fine, coarse_period=coarse, roll_depth=depth,
                         dense_rows=coarse**4, dense_columns=fine**4, spectral_error=err,
                         small_algebra_probe_not_valid_patch_buffer=True))
    return rows


def block_covariance(cov, length, depth, beta_fine, kappa):
    nf = cov.shape[0]
    assert nf % length == 0
    nc = nf//length
    kc = momenta(nc)
    pred = np.zeros((nc,)*4+(6, 6), dtype=complex)
    for a in itertools.product(range(length), repeat=4):
        q = (kc+2*np.pi*np.array(a))/length
        u = uniform_filter(q, length)
        seg = segment(q, length)
        filt = np.prod(u**depth, axis=-1)
        multipliers = np.stack([filt*seg[..., i]*seg[..., j]/length**2 for i, j in FACES], axis=-1)
        block = cov[tuple(slice(v*nc, (v+1)*nc) for v in a)]
        pred += multipliers[..., :, None]*block*multipliers[..., None, :].conj()
    noise, _ = curl_covariance(kc)
    return pred+noise/(beta_fine*kappa), pred


def exact_gaussian_chains():
    rows = []
    for length, depth, kappa, betas in [(3, 4, 1., [100., 99., 98.]),
                                       (3, 8, .1, [200., 199., 198.]),
                                       (5, 4, 27., [100., 98.])]:
        period = 2*length**(len(betas)-1)
        cov = curvature_projection(momenta(period))/betas[0]
        ceiling = max(1., 27/kappa)
        stages = []
        for index in range(len(betas)-1):
            cov, pred = block_covariance(cov, length, depth, betas[index], kappa)
            period //= length
            vals = np.linalg.eigvalsh(cov)
            scaled_max = float(betas[index+1]*np.max(vals))
            assert scaled_max <= ceiling+1e-9 and vals.min() >= -1e-10
            projection = curvature_projection(momenta(period))
            closed_error = float(np.max(np.abs(projection@cov-cov)))
            assert closed_error < 2e-11
            assert np.max(np.abs(cov[0, 0, 0, 0])) < 1e-20
            stages.append(dict(coarse_period=period, beta_out=betas[index+1],
                               beta_times_covariance_norm=scaled_max,
                               predicted_covariance_norm=float(betas[index]*np.max(np.linalg.eigvalsh(pred))),
                               exact_curvature_subspace_error=closed_error))
        rows.append(dict(block_length=length, roll_depth=depth, kappa=kappa,
                         uniform_ceiling=ceiling, stages=stages,
                         finite_algebra_probe_not_valid_patch_buffer=True))
    return rows


def qmul(a, b):
    return np.concatenate([(a[..., :1]*b[..., :1]-np.sum(a[..., 1:]*b[..., 1:], axis=-1, keepdims=True)),
                           a[..., :1]*b[..., 1:]+b[..., :1]*a[..., 1:]+np.cross(a[..., 1:], b[..., 1:])], axis=-1)


def qinv(a):
    return a*np.array([1., -1., -1., -1.])


def qexp(v):
    norm = np.linalg.norm(v, axis=-1, keepdims=True)
    return np.concatenate([np.cos(norm), np.sinc(norm/np.pi)*v], axis=-1)


def first_variation_checks():
    rng = np.random.default_rng(2026111305)
    rows = []
    ends = [(0, 1), (1, 2), (3, 2), (0, 3)]
    signs = np.array([1., 1., -1., -1.])
    for case in range(24):
        samples = 7+case
        weights = rng.dirichlet(np.ones(samples))
        field = rng.normal(size=(4, samples, 3))
        frames = rng.normal(size=(4, samples, 3))
        noise = rng.normal(size=(4, 3))
        expected = np.einsum('e,x,exj->j', signs, weights, field)+signs@noise
        errors = []
        for t in [.002, .001, .0005]:
            predicted = []
            for edge, (source, target) in enumerate(ends):
                y = qmul(qmul(qexp(t*frames[source]), qexp(t*field[edge])), qinv(qexp(t*frames[target])))
                mean = weights@y
                best = mean/np.linalg.norm(mean)
                predicted.append(qmul(qexp(t*noise[edge]), best))
            a, b, c, d = predicted
            loop = qmul(qmul(qmul(a, b), qinv(c)), qinv(d))
            errors.append(float(np.linalg.norm(loop-np.r_[1., t*expected])))
        assert errors[1] <= .27*errors[0] and errors[2] <= .27*errors[1]
        rows.append(dict(samples=samples, steps=[.002, .001, .0005],
                         errors=errors, scaled_quadratic_error=errors[-1]/.0005**2))
    return rows


def balanced_rectangle_checks():
    rng = np.random.default_rng(2026111306)
    rows = []
    for coarse, length, depth, scale in [(2, 3, 1, .1), (2, 3, 4, 1.),
                                       (4, 3, 4, .2), (2, 5, 4, .4)]:
        n = coarse*length
        field = qexp(scale*rng.normal(size=(n,)*4+(4, 3)))
        segments = []
        for i in range(4):
            v = np.zeros((n,)*4+(4,))
            v[..., 0] = 1
            for offset in range(length):
                v = qmul(v, np.roll(field[..., i, :], -offset, axis=i))
            segments.append(v)
        filt = np.prod(uniform_filter(momenta(n), length)**depth, axis=-1)
        weight = np.fft.ifftn(filt).real
        assert weight.min() >= -3e-15
        mass_error = max(abs(float(weight[tuple(slice(r, None, length) for r in residue)].sum())-length**-4)
                         for residue in itertools.product(range(length), repeat=4))
        assert mass_error < 3e-14
        fine_energy, all_rectangles, coarse_average = 0., 0., 0.
        for i, j in FACES:
            plaquette = qmul(qmul(qmul(field[..., i, :], np.roll(field[..., j, :], -1, axis=i)),
                                 qinv(np.roll(field[..., i, :], -1, axis=j))), qinv(field[..., j, :]))
            rectangle = qmul(qmul(qmul(segments[i], np.roll(segments[j], -length, axis=i)),
                                  qinv(np.roll(segments[i], -length, axis=j))), qinv(segments[j]))
            fine_energy += float(np.sum(2*(1-plaquette[..., 0])))
            rectangle_squared = 2*(1-rectangle[..., 0])
            all_rectangles += float(rectangle_squared.sum())
            smoothed = np.fft.ifftn(np.fft.fftn(rectangle_squared)*filt).real
            coarse_average += float(smoothed[(slice(None, None, length),)*4].sum())
        balance_error = abs(coarse_average-all_rectangles/length**4)
        assert balance_error < 2e-10
        assert coarse_average <= fine_energy+2e-10
        rows.append(dict(coarse_period=coarse, block_length=length, roll_depth=depth,
                         field_scale=scale, residue_mass_error=mass_error,
                         fine_squared_chord_energy=fine_energy,
                         summed_actual_rectangle_energy=coarse_average,
                         balance_error=balance_error, retained_energy_ratio=coarse_average/fine_energy,
                         nonlinear_noncommuting_field=True))
    return rows


def moment_budgets():
    rows = []
    for kappa in [.1, 1., 27., 100.]:
        ceiling = max(1., 27/kappa)
        for depth in [128, 256, 512, 1024]:
            ratio = 648*kappa*ceiling/depth**2
            rows.append(dict(kappa=kappa, roll_depth=depth, covariance_ceiling=ceiling,
                             four_kappa_moment_ratio=ratio,
                             three_color_moment_upper=(1-ratio)**-1.5 if ratio < 1 else None,
                             requires_nonwrapping_roll_support=True))
    return rows


def log_sphere_partition(radius):
    """log of normalized S^3 Haar integral of exp(radius*q_0)."""
    if radius == 0:
        return 0.
    return radius+math.log(2*float(ive(1, radius))/radius)


def exact_compact_noise_checks():
    # Integrate both the SU2 angle and the uniform S^2 direction independently
    # of the rotation/Bessel identity used for the analytic MGF.
    nodes, weights = np.polynomial.legendre.leggauss(512)
    theta = (nodes+1)*math.pi/2
    log_haar = np.log(weights)+2*np.log(np.sin(theta))
    direction, direction_weights = np.polynomial.legendre.leggauss(128)
    rows = []
    for alpha in [.01, .1, 1., 4., 16., 64., 256., 1024.]:
        log_density = log_haar-alpha*2*np.sin(theta/2)**2
        for ratio in [0., .01, .1, .5, 1., 2., 4., 8.]:
            h = ratio*math.sqrt(alpha)
            log_direction = logsumexp(np.log(direction_weights/2)[None, :]
                                      +h*np.sin(theta)[:, None]*direction[None, :], axis=1)
            direct = float(logsumexp(log_density+log_direction)-logsumexp(log_density))
            radius = math.hypot(alpha, h)
            exact = log_sphere_partition(radius)-log_sphere_partition(alpha)
            upper = h*h/(2*alpha)
            assert abs(direct-exact) < 2e-10
            assert exact <= upper+2e-12
            rows.append(dict(alpha=alpha, test_norm=h, log_moment=exact,
                             subgaussian_log_bound=upper, quadrature_error=abs(direct-exact)))
    return rows


def centered_sphere_noise_checks():
    nodes, weights = np.polynomial.legendre.leggauss(512)
    theta = (nodes+1)*math.pi/2
    log_haar = np.log(weights)+2*np.log(np.sin(theta))
    direction, direction_weights = np.polynomial.legendre.leggauss(128)
    rows = []
    for alpha in [.01, .1, 1., 4., 16., 64., 256., 1024.]:
        mean = float(ive(2, alpha)/ive(1, alpha))
        variance_proxy = mean/alpha
        pairs = [(u*math.sqrt(alpha), v*math.sqrt(alpha))
                 for u in [-8., -2., -1., 0., 1., 2., 8.] for v in [0., .5, 2., 8.]]
        pairs.append((-alpha, 0.))  # The tilted radial parameter is exactly zero.
        error, slack = 0., math.inf
        for h0, ht in pairs:
            radius = math.hypot(alpha+h0, ht)
            exact = log_sphere_partition(radius)-log_sphere_partition(alpha)-mean*h0
            upper = variance_proxy*(h0*h0+ht*ht)/2
            log_direction = logsumexp(np.log(direction_weights/2)[None, :]
                                      +ht*np.sin(theta)[:, None]*direction[None, :], axis=1)
            density = log_haar-alpha*2*np.sin(theta/2)**2
            direct = float(logsumexp(density+h0*np.cos(theta)+log_direction)
                           -logsumexp(density)-mean*h0)
            error = max(error, abs(direct-exact))
            slack = min(slack, upper-exact)
            assert abs(direct-exact) < 3e-10 and exact <= upper+3e-12
        rows.append(dict(alpha=alpha, tests=len(pairs), mean_multiplier=mean,
                         subgaussian_variance_proxy=variance_proxy,
                         maximum_quadrature_error=error, minimum_log_mgf_slack=slack))
    return rows


def nonlinear_four_noise_checks():
    # SU2 character expansion of the exact four-fold central convolution.
    # Use high precision because the negative exponential tilt alternates.
    rows = []
    with mp.workdps(90):
        for alpha_float in [1., 16., 64.]:
            alpha = mp.mpf(alpha_float)
            normalization = mp.besseli(1, alpha)
            mean = mp.besseli(2, alpha)/normalization
            a = mean**4
            variance = mean/alpha*sum(mean**(2*j) for j in range(4))
            rho = [mp.besseli(n+1, alpha)/normalization for n in range(200)]
            for fraction in [.1, .5, .9]:
                sigma = mp.mpf(fraction)/(2*variance)
                v = 2*sigma
                coefficients = [(-1)**n*2*(n+1)*mp.besseli(n+1, v)/v*rho[n]**4
                                for n in range(200)]
                for angle_float in [0., .2, 1.5, math.pi]:
                    if angle_float == 0:
                        angle = mp.mpf(0)
                        character = [mp.mpf(n+1) for n in range(200)]
                    elif angle_float == math.pi:
                        angle = mp.pi
                        character = [mp.mpf((-1)**n*(n+1)) for n in range(200)]
                    else:
                        angle = mp.mpf(angle_float)
                        character = [mp.sin((n+1)*angle)/mp.sin(angle) for n in range(200)]
                    terms = [coefficients[n]*character[n] for n in range(200)]
                    partial, extended = mp.fsum(terms[:150]), mp.fsum(terms)
                    assert extended > 0
                    truncation = abs((partial-extended)/extended)
                    assert truncation < mp.mpf('1e-50')
                    exact = 2*sigma+mp.log(extended)
                    denominator = 1-2*sigma*variance
                    predicted_energy = 2*(1-mp.cos(angle))
                    upper = -2*mp.log(denominator)+sigma*(a*predicted_energy+(1-a)**2)/denominator
                    assert exact <= upper+mp.mpf('1e-60')
                    rows.append(dict(alpha=alpha_float, fraction_of_moment_ceiling=fraction,
                                     predicted_angle=angle_float, sigma=float(sigma),
                                     exact_log_moment=float(exact), log_moment_upper=float(upper),
                                     character_series_relative_extension=float(truncation)))
    return rows


def joint_noise_martingale_checks():
    """Check the exact multiaffine Doob decomposition, retaining shared edges.

    Noise samples below are arbitrary unit quaternions: this checks algebra,
    not Monte Carlo integration. The one-link law is checked separately.
    """
    rng = np.random.default_rng(2026111307)
    rows = []
    for n in [2, 3]:
        sites = list(itertools.product(range(n), repeat=4))
        edge_index = {(x, i): 4*j+i for j, x in enumerate(sites) for i in range(4)}
        face_edges = []
        for x in sites:
            for i, j in FACES:
                xi, xj = list(x), list(x)
                xi[i], xj[j] = (x[i]+1) % n, (x[j]+1) % n
                face_edges.append([edge_index[x, i], edge_index[tuple(xi), j],
                                   edge_index[tuple(xj), i], edge_index[x, j]])
        face_edges = np.array(face_edges)
        assert all(len(set(p)) == 4 for p in face_edges)
        predictions = qexp(.5*rng.normal(size=(len(edge_index), 3)))
        samples = qexp(rng.normal(size=(len(edge_index), 3)))

        def loops(links, faces):
            a, b, c, d = [links[faces[:, j]] for j in range(4)]
            return qmul(qmul(qmul(a, b), qinv(c)), qinv(d))

        for alpha in [.1, 1., 16.]:
            mean = float(ive(2, alpha)/ive(1, alpha))
            v4 = mean/alpha*sum(mean**(2*j) for j in range(4))
            for selection in ['single', 'sparse', 'all']:
                faces = (face_edges[:1] if selection == 'single' else
                         face_edges[rng.choice(len(face_edges), len(face_edges)//5, replace=False)]
                         if selection == 'sparse' else face_edges)
                h = rng.normal(size=(len(faces), 4))
                used = np.unique(faces)
                order = rng.permutation(used)
                rank = {e: j for j, e in enumerate(order)}
                max_load = max(int(np.count_nonzero(faces == e)) for e in used)
                assert max_load <= 6
                current = mean*predictions
                initial = float(np.sum(h*loops(current, faces)))
                exact_initial = mean**4*float(np.sum(h*loops(predictions, faces)))
                assert abs(initial-exact_initial) < 2e-12
                differences, coefficient_sum, incidence_sum = 0., 0., 0.
                worst_error = 0.
                for e in order:
                    selected = np.flatnonzero(np.any(faces == e, axis=1))
                    local_faces, local_h = faces[selected], h[selected]
                    before = float(np.sum(local_h*loops(current, local_faces)))
                    coefficient = np.empty(4)
                    for j in range(4):
                        current[e] = qmul(np.eye(4)[j], predictions[e])
                        coefficient[j] = float(np.sum(local_h*loops(current, local_faces)))
                    current[e] = qmul(samples[e], predictions[e])
                    after = float(np.sum(local_h*loops(current, local_faces)))
                    increment = float(coefficient@(samples[e]-np.array([mean, 0., 0., 0.])))
                    worst_error = max(worst_error, abs(after-before-increment))
                    assert abs(after-before-increment) < 3e-12
                    remaining = np.array([sum(rank[x] > rank[e] for x in p) for p in local_faces])
                    bound = float(np.sum(mean**remaining*np.linalg.norm(local_h, axis=1)))
                    norm = float(np.linalg.norm(coefficient))
                    assert norm <= bound+3e-12
                    coefficient_sum += norm**2
                    incidence_sum += bound**2
                    differences += increment
                terminal = float(np.sum(h*loops(current, faces)))
                assert abs(terminal-initial-differences) < 2e-11
                proxy = max_load*v4*float(np.sum(h*h))
                incidence_proxy = mean/alpha*incidence_sum
                assert mean/alpha*coefficient_sum <= incidence_proxy+1e-10
                assert incidence_proxy <= proxy+1e-10
                rows.append(dict(period=n, selection=selection, alpha=alpha,
                                 plaquettes=len(faces), edges=len(used), maximum_edge_load=max_load,
                                 largest_increment_error=worst_error,
                                 realized_coefficient_variance_budget=mean/alpha*coefficient_sum,
                                 deterministic_incidence_budget=incidence_proxy,
                                 joint_isotropic_variance_budget=proxy,
                                 arbitrary_unit_noise_samples_not_a_distributional_test=True))
    return rows


def soft_mode_checks():
    # Restrict to the exact-curvature direction (0,1) at momentum (k,0,0,0).
    # Its T T* symbol is g_(J+1)(k). A normwise multiplicative perturbation
    # eventually exceeds one, even with the additive zero mode removed.
    rows = []
    for depth in [2, 4, 16]:
        for epsilon in [1e-2, 1e-3, 1e-4]:
            period = 16
            while True:
                k = 2*math.pi/period
                retention = float(aliases(np.array(k), 3, depth+1))
                amplified = (1+epsilon)**2*retention
                if amplified > 1+epsilon:
                    break
                period *= 2
                assert period <= 2**24
            rows.append(dict(roll_depth=depth, relative_operator_error=epsilon,
                             coarse_period=period, nonzero_momentum=k,
                             unperturbed_gram=retention, perturbed_gram=amplified,
                             exact_curvature_direction=True))
    return rows


def nonlinear_flat_noise_covariance_checks():
    rows = []
    for alpha in np.geomspace(.001, 100000., 81):
        mean = float(ive(2, alpha)/ive(1, alpha))
        b = mean/alpha
        transverse = b*mean**6
        # Stable form of [1-(1-4b)^4]/4.
        diagonal = 4*b-24*b*b+64*b**3-64*b**4
        remainder = diagonal-4*transverse
        assert mean >= 1-1.5/alpha-2e-14
        assert remainder >= -2e-14
        assert remainder*alpha**2 <= 36+1e-6
        recurrence = 1-4*b
        bessel = float(ive(3, alpha)/ive(1, alpha))
        assert abs(recurrence-bessel) < 2e-14
        rows.append(dict(alpha=float(alpha), one_link_mean=mean,
                         derivative_covariance_coefficient=transverse,
                         constant_mode_variance=remainder,
                         alpha_squared_constant_mode_variance=remainder*alpha**2))
    assert abs(rows[-1]['alpha_squared_constant_mode_variance']-12) < .005
    budgets = []
    q = momenta(4)
    curl, _ = curl_covariance(q)
    g, gp = aliases(q, 3, 4), aliases(q, 3, 5)
    gram = np.empty(q.shape[:-1]+(6,))
    for p, (i, j) in enumerate(FACES):
        entries = g.copy()
        entries[..., i], entries[..., j] = gp[..., i], gp[..., j]
        gram[..., p] = np.prod(entries, axis=-1)
    for kappa in [.1, 1., 27.]:
        for drop in [.1, 1., 10.]:
            beta_fine = 100/kappa+2*drop
            beta_coarse = beta_fine-drop
            alpha = kappa*beta_fine
            mean = float(ive(2, alpha)/ive(1, alpha))
            b = mean/alpha
            remainder = 4*b-24*b*b+64*b**3-64*b**4-4*b*mean**6
            ceiling = max(1., 27/kappa, 36/(kappa*kappa*drop))
            cov = b*mean**6*curl
            for p in range(6):
                cov[..., p, p] += ceiling/beta_fine*gram[..., p]+remainder
            scaled_max = beta_coarse*float(np.linalg.eigvalsh(cov).max())
            assert scaled_max <= ceiling+1e-9
            budgets.append(dict(kappa=kappa, coupling_drop=drop, beta_fine=beta_fine,
                                beta_coarse=beta_coarse, covariance_ceiling=ceiling,
                                beta_coarse_times_covariance_norm=scaled_max,
                                additive_model_with_exact_flat_noise_covariance=True))
    return dict(flat_noise_covariances=rows, coupling_drop_budgets=budgets)


def main():
    local = ['external/yang_mills/ConnectorLoopGeometry.lean',
             'external/yang_mills/QuaternionLoopCancellation.lean',
             'external/yang_mills/AveragedPredictionLoop.lean',
             'external/yang_mills/FrameTransportControl.lean',
             'external/yang_mills/SmoothedRectangleAction.lean',
             'external/yang_mills/ConnectorGradient.lean',
             'external/yang_mills/BlockingEnergyMoment.lean',
             'external/yang_mills/SU2QuaternionBridge.lean']
    upstream = ['YM/RG/Patch.lean', 'YM/RG/Block.lean', 'YM/RG/History.lean', 'YM/Lattice/Scale.lean']
    sha = lambda p: hashlib.sha256(p.read_bytes()).hexdigest()
    record = dict(status='passed', script_sha256=sha(Path(__file__)),
                  reviewed_local_sha256={p:sha(ROOT/p) for p in local},
                  reviewed_upstream_sha256={p:sha(PIN/p) for p in upstream},
                  upstream_revision='55ba9fc36293b3f4d52c6b1f813169a0be76ee98',
                  alias_checks=alias_checks(), operator_balance=operator_balance(),
                  dense_operator_checks=dense_operator_checks(), gaussian_chains=exact_gaussian_chains(),
                  first_variation_checks=first_variation_checks(), moment_budgets=moment_budgets(),
                  balanced_nonlinear_rectangles=balanced_rectangle_checks(),
                  exact_compact_noise_mgf=exact_compact_noise_checks(),
                  centered_exact_sphere_noise=centered_sphere_noise_checks(),
                  actual_nonlinear_four_noise_moments=nonlinear_four_noise_checks(),
                  joint_noise_martingale=joint_noise_martingale_checks(),
                  soft_mode_perturbation=soft_mode_checks(),
                  nonlinear_flat_noise_covariance=nonlinear_flat_noise_covariance_checks(),
                  analytic_covariance_invariant='beta_m Cov(F_m)<=K I, K=max(K_UV,27/kappa), for L>=3,J>=2,beta_coarse<=beta_fine and independent link noise variance 1/(beta_fine*kappa)',
                  analytic_predictor_moment='For 3 colors and nonwrapping roll support, E exp(4 beta kappa |F_pred(p)|^2)<=(1-648 kappa K/J^2)^(-3/2) when the denominator is positive.',
                  analytic_joint_actual_noise_moment='For M plaquettes with distinct edges within each face, edge incidence k, a=A(alpha)^4, v4=A(alpha)/alpha*sum_j=0^3 A(alpha)^(2j), and D=1-2*sigma*k*v4>0: E_noise exp(sigma Q_B)<=D^(-2M)*exp(sigma*M*(1-a)^2/D)*exp((sigma*a/D)*Q_B(prediction)).',
                  uniform_in_depth_and_volume_for_linear_gaussian_model=True,
                  uniform_joint_subgaussian_bound_for_linear_compact_noise_model=True,
                  exact_su2_noise_imaginary_part_subgaussian=True,
                  analytic_exact_centered_quaternion_noise_bound=True,
                  analytic_nonlinear_single_plaquette_noise_transfer=True,
                  analytic_nonlinear_joint_plaquette_noise_transfer=True,
                  analytic_flat_noise_covariance_decomposition=True,
                  analytic_additive_covariance_budget_with_coupling_drop=True,
                  nonlinear_joint_plaquette_noise_transfer_lean_verified=False,
                  exact_su2_noise_subgaussian_lean_verified=False,
                  analytic_nonlinear_raw_rectangle_energy_bound=True,
                  nonlinear_raw_rectangle_energy_lean_verified=False,
                  nonlinear_remainder_control_proved=False, actual_evolved_law_bound_proved=False,
                  selected_minimizer_samples_computed=False, linearization_bridge_lean_verified=False,
                  full_gaussian_operator_theorem_lean_verified=False, mass_gap_proved=False,
                  limitations=['The operator and Gaussian covariance arguments are analytic, not new Lean endpoints.',
                               'Small dense matrices and finite chains test periodic algebra and do not meet the original patch buffer.',
                               'The predictor moment estimate uses the previously derived analytic one-dimensional roll-peak bound.',
                               'No nonlinear evolving-law comparison, global fallback control, support-growth decay, or physical mass gap is established.',
                               'The compact-noise extension adds d(Im eta) linearly; it does not substitute for the actual group product update.',
                               'The zero-momentum averaging mode has norm one; this is covariance control, not a strict spectral contraction.'])
    (ROOT/'data/yang_mills_linearized_blocking_diagnostic.json').write_text(json.dumps(record, indent=2)+'\n')
    print(json.dumps(dict(status='passed', operator_modes=sum(r['modes'] for r in record['operator_balance']),
                         gaussian_chains=len(record['gaussian_chains']), mass_gap_proved=False)))


if __name__ == '__main__':
    main()
