#!/usr/bin/env python3
"""Check normalized posterior-score identities for the original SU(2) noise.

Analytic proofs in external/yang_mills/README.md apply to the actual RG joint
law. Finite-mixture quadrature and Haar-input comparisons below check those
identities, not the actual evolving Selected measure or the physical heat gap.
"""
import hashlib
import json
import math
from pathlib import Path

import numpy as np
from numpy.polynomial.legendre import leggauss
from scipy.special import ive

from probe_yang_mills_covariant_noise import adjoint, geometry, second_moment_cubature
from probe_yang_mills_linearized_blocking import qexp, qinv, qmul
from probe_yang_mills_nonflat_hessian import jet

ROOT = Path(__file__).resolve().parents[1]
PIN = ROOT/'tmp/ym-20261028-upstream/submissions/openai-20261028/submission'


def log_z(alpha):
    return alpha+math.log(2*float(ive(1, alpha))/alpha)


def mean_real(alpha):
    return float(ive(2, alpha)/ive(1, alpha))


def radial_checks():
    x, w = leggauss(256)
    theta = (x+1)*math.pi/2
    real = np.cos(theta)
    rows = []
    for alpha in [.1, 1., 4., 16., 64., 256.]:
        mass = w*np.sin(theta)**2*np.exp(alpha*(real-1))
        mass /= mass.sum()
        a = mean_real(alpha)
        imag_square = (1-real**2)/3
        second_likelihood = alpha**2*imag_square-alpha*real
        covariance = float(alpha**2*(mass@imag_square))
        mean_t = float(mass@second_likelihood)
        mean_real_t = float(mass@(real*second_likelihood))
        # For two edge-disjoint plaquettes, conditioning on a single edge of p
        # gives E[e_p-e_q | Q_edge] = A^4-A^3*Re(Q_edge).
        response = float(mass@((a**4-a**3*real)*second_likelihood))
        assert abs(mass@real-a) < 3e-14
        assert abs(covariance-alpha*a) < 3e-11
        assert abs(mean_t) < 3e-11
        assert abs(mean_real_t+a) < 3e-11
        assert abs(response-a**4) < 3e-11
        rows.append(dict(alpha=alpha, mean_real=a,
                         score_variance=covariance, exact_score_variance=alpha*a,
                         normalized_second_likelihood_mean=mean_t,
                         real_second_likelihood_mean=mean_real_t,
                         haar_input_physical_second_response=response,
                         exact_physical_second_response=a**4,
                         actual_selected_input=False))
    return rows


def haar_cubature():
    x, wx = leggauss(48)
    z, wz = leggauss(24)
    theta = (x+1)*math.pi/2
    phi = np.arange(48)*2*math.pi/48
    n = np.stack(np.broadcast_arrays(
        np.sqrt(1-z[:, None]**2)*np.cos(phi),
        np.sqrt(1-z[:, None]**2)*np.sin(phi), z[:, None]), axis=-1)
    q = np.concatenate([
        np.broadcast_to(np.cos(theta)[:, None, None, None], (48, 24, 48, 1)),
        np.sin(theta)[:, None, None, None]*n[None, :, :, :]], axis=-1)
    mass = wx[:, None, None]*np.sin(theta)[:, None, None]**2*wz[None, :, None]/(2*48)
    mass = np.broadcast_to(mass, q.shape[:-1]).ravel()
    assert abs(mass.sum()-1) < 2e-14
    return q.reshape(-1, 4), mass


def mixture_checks():
    rng = np.random.default_rng(2026111449)
    predictions = qexp(rng.normal(size=(5, 3)))
    prior = np.array([.08, .12, .2, .25, .35])
    f = np.array([-2., .5, 1., -.3, .8])
    v, mass = haar_cubature()
    relative = qmul(v[:, None, :], qinv(predictions)[None, :, :])
    averages, points = [], []
    for alpha in [.1, 1., 4., 12.]:
        joint = prior[None, :]*np.exp(alpha*relative[:, :, 0]-log_z(alpha))
        rho = joint.sum(axis=1)
        post = joint/rho[:, None]
        score = -alpha*relative[:, :, 1:]
        g = np.einsum('nt,nti->ni', post, score)
        centered = score-g[:, None, :]
        cov = np.einsum('nt,nti,ntj->nij', post, centered, centered)
        output_mass = mass*rho
        posterior_fisher = np.einsum('n,nij->ij', output_mass, cov)
        output_fisher = np.einsum('n,ni,nj->ij', output_mass, g, g)
        expected = alpha*mean_real(alpha)*np.eye(3)
        error = float(abs(posterior_fisher+output_fisher-expected).max())
        assert abs(output_mass.sum()-1) < 2e-12
        assert np.linalg.norm(output_mass@g) < 2e-11
        assert error < 3e-10
        h = np.array([.13, -.27, .19])
        observed_mgf = float(output_mass@np.exp(g@h))
        complete_log_mgf = log_z(alpha*math.sqrt(1+h@h))-log_z(alpha)
        assert math.log(observed_mgf) <= complete_log_mgf+3e-11
        assert complete_log_mgf <= alpha*(h@h)/2+3e-13
        averages.append(dict(alpha=alpha, haar_nodes=len(mass),
                             total_covariance_error=error,
                             integrated_output_mass=float(output_mass.sum()),
                             output_score_log_mgf=math.log(observed_mgf),
                             complete_score_log_mgf=complete_log_mgf,
                             log_mgf_upper=alpha*(h@h)/2,
                             finite_mixture_comparison=True,
                             actual_selected_input=False))
        for case in range(3):
            observed = qexp(rng.normal(size=3))
            direction = rng.normal(size=3)
            js = jet(observed, direction)
            rj = [qmul(j, qinv(predictions)) for j in js]
            kernel = np.exp(alpha*rj[0][:, 0]-log_z(alpha))
            first = alpha*rj[1][:, 0]
            second = alpha*rj[2][:, 0]
            rho0 = prior@kernel
            rho1 = prior@(kernel*first)
            rho2 = prior@(kernel*(first**2+second))
            p = prior*kernel/rho0
            s = -alpha*rj[0][:, 1:]
            avg = p@s
            sigma = s-avg
            cov_s = np.einsum('t,ti,tj->ij', p, sigma, sigma)
            cov_h = float(direction@cov_s@direction)
            hess = rho2/rho0-(rho1/rho0)**2
            fisher_identity = hess+alpha*(p@rj[0][:, 0])*(direction@direction)
            numerator0, numerator1 = prior@(kernel*f), prior@(kernel*first*f)
            derivative = numerator1/rho0-numerator0*rho1/rho0**2
            covariance = float(p@((f-p@f)*(sigma@direction)))
            # Multiply the joint kernel by exp(-B(s)) and differentiate its
            # normalization too. The normalized posterior derivative is fixed.
            b1 = .37
            shifted = p*(first-b1-(rho1/rho0-b1))
            original = p*(first-rho1/rho0)
            norm_error = float(abs(shifted-original).max())
            assert abs(rho1/rho0-avg@direction) < 5e-14
            assert abs(cov_h-fisher_identity) < 2e-12
            assert abs(derivative-covariance) < 3e-14
            assert norm_error < 2e-15
            points.append(dict(alpha=alpha, case=case,
                               hessian_covariance_error=abs(cov_h-fisher_identity),
                               source_derivative_error=abs(derivative-covariance),
                               marginal_subtraction_error=norm_error,
                               finite_mixture_comparison=True,
                               actual_selected_input=False))
    return averages, points


def gauge_frame_checks():
    sites, index, _, _ = geometry(4)
    rng = np.random.default_rng(2026111451)
    field = qexp(rng.normal(size=(len(index), 3)))
    rotations = adjoint(field)
    chosen = [x for x in sites if sum(x) % 2 == 0]
    frame = np.zeros((3*len(index), 3*len(chosen)))
    for k, x in enumerate(chosen):
        for axis in range(4):
            outgoing = index[x, axis]
            y = list(x)
            y[axis] = (y[axis]-1) % 4
            incoming = index[tuple(y), axis]
            frame[3*outgoing:3*outgoing+3, 3*k:3*k+3] = np.eye(3)/math.sqrt(8)
            frame[3*incoming:3*incoming+3, 3*k:3*k+3] = -rotations[incoming]/math.sqrt(8)
    frame_error = float(abs(frame.T@frame-np.eye(3*len(chosen))).max())
    assert frame_error < 2e-15
    rows = []
    # Incident-edge moments are evaluated using exact second-moment cubature.
    # Independence then sums these eight link variances without sampling a law.
    q = qexp(rng.normal(size=(8, 3)))
    for alpha in [.1, 1., 4., 16., 64., 256.]:
        noise, mass = second_moment_cubature(alpha)
        s = -alpha*noise[:, 1:]
        summed = np.zeros((3, 3))
        incoming_error = 0.
        for e in range(8):
            if e < 4:
                components = s
            else:
                v = qmul(noise, q[e])
                components = -np.einsum('nij,ni->nj', adjoint(v), s)
                simplified = alpha*np.einsum('ij,nj->ni', adjoint(qinv(q[e])), noise[:, 1:])
                incoming_error = max(incoming_error, float(abs(components-simplified).max()))
            assert np.linalg.norm(mass@components) < 2e-13
            summed += np.einsum('n,ni,nj->ij', mass, components, components)
        expected = 8*alpha*mean_real(alpha)*np.eye(3)
        moment_error = float(abs(summed-expected).max())
        assert moment_error < 3e-11 and incoming_error < 2e-13
        rows.append(dict(alpha=alpha, side=4, independent_vertices=len(chosen),
                         orthonormal_frame_error=frame_error,
                         incident_score_moment_error=moment_error,
                         incoming_adjoint_identity_error=incoming_error,
                         raw_trace_floor=3*len(chosen)*alpha*mean_real(alpha),
                         gauge_reduced_score_trace_floor_claimed=False,
                         selected_measure_sampled=False))
    return rows


def main():
    radial = radial_checks()
    averages, points = mixture_checks()
    frames = gauge_frame_checks()
    local = ['scripts/probe_yang_mills_conditional_score.py',
             'scripts/probe_yang_mills_covariant_noise.py',
             'scripts/probe_yang_mills_linearized_blocking.py',
             'scripts/probe_yang_mills_nonflat_hessian.py']
    upstream = ['YM/RG/Block.lean', 'YM/RG/History.lean', 'YM/Gauge/MatrixGroup.lean']
    sha = lambda p: hashlib.sha256(p.read_bytes()).hexdigest()
    record = dict(status='conditional_score_identity_checks_passed',
                  radial_noise_and_physical_response_checks=radial,
                  finite_mixture_averaged_fisher_checks=averages,
                  pointwise_posterior_jet_checks=points,
                  raw_gauge_frame_checks=frames,
                  source_sha256={p: sha(ROOT/p) for p in local},
                  upstream_source_sha256={p: sha(PIN/p) for p in upstream},
                  actual_normalized_joint_score_identity_analytic=True,
                  actual_averaged_fisher_bound_analytic=True,
                  actual_output_score_subgaussian_bound_analytic=True,
                  actual_raw_score_trace_extensive_analytic=True,
                  gauge_averaging_preserves_physical_conditional_expectations_analytic=True,
                  physical_first_response_at_identity_zero_analytic=True,
                  physical_second_response_conditional_hessian_covariance_analytic=True,
                  haar_input_comparison_is_selected_step=False,
                  uniform_small_physical_conditional_score_bound_proved=False,
                  conditional_hessian_fluctuations_bounded_for_actual_law=False,
                  full_conditional_poincare_proved=False,
                  common_physical_heat_gap_proved=False,
                  new_statements_lean_verified=False, mass_gap_proved=False)
    (ROOT/'data/yang_mills_conditional_score_diagnostic.json').write_text(json.dumps(record, indent=2)+'\n')
    print(json.dumps(dict(status=record['status'], radial_cases=len(radial),
                          averaged_fisher_cases=len(averages), posterior_jet_cases=len(points),
                          gauge_frame_cases=len(frames), mass_gap_proved=False)))


if __name__ == '__main__':
    main()
