#!/usr/bin/env python3
"""Exact sphere integrals and posterior covariance algebra diagnostics.

These finite quadratures do not certify continuous Wilson spectra.
"""
import itertools
import json
import math
from pathlib import Path

import numpy as np
from scipy.special import iv, roots_jacobi
from threadpoolctl import threadpool_limits

from probe_yang_mills_linearized_blocking import qexp, qinv, qmul

ROOT = Path(__file__).resolve().parents[1]


def sphere_information_cases():
    x, haar = roots_jacobi(240, .5, .5)
    haar /= haar.sum()
    angular_second = (1-x*x)/3
    rows = []
    for beta, magnetic, bias in itertools.product((.2, 1., 4.), (0., .7), (0., .5)):
        y = beta*x+bias
        logh = magnetic*beta*x+np.logaddexp(y, -y)-math.log(2)
        prob = haar*np.exp(2*(logh-logh.max()))
        prob /= prob.sum()
        first = beta*(magnetic+np.tanh(y))
        covariance = beta*beta*angular_second/np.cosh(y)**2
        curvature = beta*x*(magnetic+np.tanh(y))
        for name in ('constant', 'affine', 'exponential'):
            if name == 'constant':
                f, df = np.ones_like(x), np.zeros_like(x)
            elif name == 'affine':
                f, df = 1+.4*x, np.full_like(x, .4)
            else:
                f = np.exp(.3*x)
                df = .3*f
            left = np.dot(prob, f*f*covariance)
            fisher = np.dot(prob, f*f*angular_second*first*first)
            cross = np.dot(prob, f*df*angular_second*first)
            right = np.dot(prob, f*f*curvature)-2*fisher-2*cross
            grad = np.dot(prob, angular_second*df*df)
            upper = (magnetic+1)*beta*np.dot(prob, f*f)+.5*grad
            error = abs(left-right)
            assert error < 2e-10, (beta, magnetic, bias, name, error)
            assert left <= upper+2e-12
            rows.append(dict(beta=beta, magnetic=magnetic, bias=bias, test=name,
                             weighted_identity_error=float(error),
                             posterior_form=float(left), upper=float(upper)))
    return rows


def random_quaternions(rng, shape):
    out = rng.normal(size=(*shape, 4))
    return out/np.linalg.norm(out, axis=-1, keepdims=True)


def one_step_information_cases():
    x, haar = roots_jacobi(240, .5, .5)
    haar /= haar.sum()
    angular_second = (1-x*x)/3
    rows = []
    for beta, magnetic, bias, fixed_bias in itertools.product(
            (.2, 1., 4.), (0., .7), (0., .5), (-.3, 1.)):
        y, z = beta*x+bias, beta*x+fixed_bias
        log_rho = 2*magnetic*beta*x+np.logaddexp(y, -y)+np.logaddexp(z, -z)
        p = haar*np.exp(log_rho-log_rho.max()); p /= p.sum()
        first = beta*(2*magnetic+np.tanh(y)+np.tanh(z))
        prior_C = beta*beta*angular_second/np.cosh(y)**2
        fixed_C = beta*beta*angular_second/np.cosh(z)**2
        fisher = float(p@(angular_second*first*first))
        left = float(p@(prior_C+fixed_C))+fisher
        right = float(p@(x*first))
        upper = beta*(2*magnetic+2)
        assert abs(left-right) < 2e-10
        assert left <= upper+2e-12
        rows.append(dict(beta=beta, magnetic=magnetic, bias=bias,
                         fixed_output_mixture_bias=fixed_bias,
                         normalized_conditional_information_identity_error=abs(left-right),
                         conditional_posterior_covariance=float(p@prior_C),
                         uniform_directional_upper=upper))
    return rows


def temporal_covariance_cases():
    rng = np.random.default_rng(2026111608)
    rows = []
    for links, beta, trial in itertools.product((1, 2, 4), (.2, 1., 3.), range(3)):
        q = random_quaternions(rng, (links,))
        V = random_quaternions(rng, (48, links))
        g = random_quaternions(rng, (48, links+1))
        s = qmul(qmul(g[:, :-1], V), qinv(g[:, 1:]))
        prior = rng.uniform(.2, 2., size=48)
        output = rng.normal(size=48)+1j*rng.normal(size=48)

        def posterior(U):
            logp = beta*np.einsum('ei,kei->k', U, s)+np.log(prior)
            p = np.exp(logp-logp.max())
            return p/p.sum()

        p = posterior(q)
        mean = p@output
        scores = []
        numerical = []
        step = 2e-5
        for edge, color in itertools.product(range(links), range(3)):
            a = np.zeros((links, 3)); a[edge, color] = 1.
            tangent = qmul(q, np.concatenate([np.zeros((links, 1)), a], axis=1))
            scores.append(beta*np.einsum('ei,kei->k', tangent, s))
            plus = posterior(qmul(q, qexp(step*a)))@output
            minus = posterior(qmul(q, qexp(-step*a)))@output
            numerical.append((plus-minus)/(2*step))
        scores = np.asarray(scores).T
        centered = scores-p@scores
        C = centered.T@(p[:, None]*centered)
        gradient = centered.T@(p*(output-mean))
        error = float(np.max(np.abs(gradient-numerical)))
        metric_form = float(np.real(np.vdot(gradient, np.linalg.solve(C, gradient))))
        variance = float(p@np.abs(output-mean)**2)
        assert error < 2e-8, error
        assert metric_form <= variance+2e-11
        rows.append(dict(links=links, beta=beta, trial=trial,
                         original_temporal_word_derivative_error=error,
                         covariance_metric_form=metric_form,
                         conditional_variance=variance))
    return rows


def exact_rank_two_cases():
    rows = []
    for M, beta in itertools.product((1, 2, 3), (.4, 1., 2.)):
        nodes = {1:48, 2:16, 3:8}[M]
        x, w = roots_jacobi(nodes, .5, .5)
        w /= w.sum()
        indices = np.array(list(itertools.product(range(nodes), repeat=M)))
        coords = x[indices]
        weights = np.prod(w[indices], axis=1)
        sums = coords.sum(axis=1)
        # Build the complete finite positive transfer independently of its
        # two analytically known invariant functions.
        K = np.cosh(beta*(sums[:, None]+sums[None, :]))
        symmetric = np.sqrt(weights[:, None]*weights[None, :])*K
        eig = np.linalg.eigvalsh(symmetric)
        z_quadrature = float(w@np.exp(2*beta*x))
        Zq, Yq = (z_quadrature**M+1)/2, (z_quadrature**M-1)/2
        spectral_error = max(abs(eig[-1]-Zq), abs(eig[-2]-Yq))/Zq
        assert spectral_error < 2e-12
        assert abs(eig[:-2]).max() < 2e-12*Zq
        h = np.cosh(beta*sums)
        pi = weights*h*h/Zq
        phase = np.tanh(beta*sums)
        Pphase = (K@(weights*h*phase))/(Zq*h)
        ratio = Yq/Zq
        assert np.max(abs(Pphase-ratio*phase)) < 2e-12
        metric_integral = float(pi@(1/np.cosh(beta*sums)**2))
        assert abs(metric_integral-1/Zq) < 2e-13
        assert ratio*ratio*metric_integral <= ratio*(1-ratio*ratio)+2e-12
        angular_second = (1-coords[:, 0]**2)/3
        phase_gradient = float(pi@(beta*beta*angular_second/np.cosh(beta*sums)**4))
        posterior_direction = beta*beta*angular_second/np.cosh(beta*sums)**2
        stepped_posterior = (K@(weights*h*posterior_direction))/(Zq*h)
        stepped_error = float(np.max(abs(stepped_posterior-beta*beta/(4*Zq))))
        assert stepped_error < 2e-12
        weighted_posterior = float(pi@(phase*phase*posterior_direction))
        jensen_bound = float(pi@((phase/ratio)**2*stepped_posterior))
        assert weighted_posterior <= jensen_bound+2e-12
        assert jensen_bound <= 18*beta/ratio+2e-12
        # The centered physical phase vector is an actual eigenvector;
        # compare its L2 smoothing and Haar derivative independently.
        assert ratio*ratio*phase_gradient <= 18*beta*ratio+2e-12
        haar_wave_gradient = float(weights@(beta*beta*angular_second*np.cosh(beta*sums)**2))/Yq
        assert haar_wave_gradient <= beta*(9+18/ratio**2)+2e-12
        # Exact continuum quantities use the analytic S3 normalizer;
        # cubature convergence is recorded separately from the matrix audit.
        z = float(iv(1, 2*beta)/beta)
        Z = (z**M+1)/2
        gap = 1/Z
        avg_C = beta*beta/(4*Z)
        l1_derivative = beta*4/(3*math.pi)/Z
        metric_cauchy_upper = beta/(2*Z)
        assert l1_derivative <= metric_cauchy_upper
        assert avg_C <= beta
        rows.append(dict(variables=M, beta=beta, matrix_size=len(sums),
                         rank_two_spectral_relative_error=float(spectral_error),
                         exact_continuous_transfer_gap=gap,
                         exact_average_posterior_covariance=avg_C,
                         continuum_normalizer_relative_error=abs(Zq-Z)/Z,
                         low_band_metric_integral=metric_integral,
                         actual_phase_gradient_norm_squared=phase_gradient,
                         one_step_posterior_identity_error=stepped_error,
                         low_band_weighted_posterior=weighted_posterior,
                         low_band_posterior_Jensen_bound=jensen_bound,
                         normalized_Haar_excited_wave_gradient=haar_wave_gradient,
                         exact_L1_derivative=l1_derivative,
                         metric_Cauchy_upper=metric_cauchy_upper))
    return rows


def main():
    with threadpool_limits(limits=1):
        sphere = sphere_information_cases()
        one_step = one_step_information_cases()
        temporal = temporal_covariance_cases()
        phase = exact_rank_two_cases()
    out = dict(status='PASS', high_level_checks=len(sphere)+len(one_step)+len(temporal)+len(phase),
               sphere_information=sphere, temporal_covariance=temporal,
               one_step_information=one_step,
               continuous_phase_model=phase,
               phase_model_is_original_Wilson=False,
               finite_quadratures_certify_continuum_Wilson_spectrum=False,
               physical_continuum_mass_gap_proved=False)
    target = ROOT/'tmp/ym-posterior-metric-diagnostic.json'
    target.write_text(json.dumps(out, indent=2)+'\n')
    print(json.dumps(dict(status='PASS', high_level_checks=out['high_level_checks'],
                         maximum_weighted_identity_error=max(r['weighted_identity_error'] for r in sphere),
                         maximum_one_step_identity_error=max(r['normalized_conditional_information_identity_error'] for r in one_step),
                         maximum_temporal_derivative_error=max(r['original_temporal_word_derivative_error'] for r in temporal),
                         maximum_rank_two_spectral_error=max(r['rank_two_spectral_relative_error'] for r in phase))))


if __name__ == '__main__':
    main()
