#!/usr/bin/env python3
"""Check normalized SU2 mean response and minimizing-frame Hessian bounds.

These diagnostics support analytic arguments, not a mass-gap proof.
Frame-array tests do not claim to instantiate coordinate-route transports
on an original patch. No fallback probabilities or evolved law are sampled.
"""
from __future__ import annotations

import hashlib
import json
import math
from pathlib import Path

import numpy as np
from scipy.optimize import root

from probe_yang_mills_linearized_blocking import qexp, qinv, qmul
from probe_yang_mills_covariant_noise import adjoint, differential, face_value

ROOT = Path(__file__).resolve().parents[1]
PIN = ROOT/'tmp/ym-20261028-upstream/submissions/openai-20261028/submission'
ONE = np.array([1., 0., 0., 0.])


def cross(v):
    x, y, z = v
    return np.array([[0., -z, y], [z, 0., -x], [-y, x, 0.]])


def normalized_mean(weights, field):
    mean = weights@field
    radius = float(np.linalg.norm(mean))
    assert radius > 1e-12
    return mean/radius, radius


def response(weights, field):
    predicted, radius = normalized_mean(weights, field)
    relative = qmul(field, qinv(predicted))
    matrices = np.array([q[0]*np.eye(3)-cross(q[1:]) for q in relative])/radius
    return matrices, relative, predicted, radius


def normalization_checks():
    rng = np.random.default_rng(2026111312)
    rows = []
    for samples in [5, 17, 53]:
        for scale in [.02, .2, .5]:
            weights = rng.dirichlet(np.ones(samples))
            field = qmul(qexp(rng.normal(size=3)), qexp(scale*rng.normal(size=(samples, 3))))
            matrices, relative, predicted, radius = response(weights, field)
            dispersion = 1-radius**2
            xi = rng.normal(size=(samples, 3))
            actual_derivative = np.einsum('n,nij,nj->i', weights, matrices, xi)
            ordinary = weights@xi
            variance = float(np.sum(weights[:, None]*(xi-ordinary)**2))
            bound = math.sqrt(max(0., dispersion))/radius*math.sqrt(variance)
            assert np.linalg.norm(actual_derivative-ordinary) <= bound+2e-14
            assert np.max(np.abs(np.einsum('n,nij->ij', weights, matrices)-np.eye(3))) < 2e-14
            target = rng.normal(size=3)
            right_generators = -np.einsum('nij,j->ni', adjoint(field), target)
            right_response = np.einsum('n,nij,nj->i', weights, matrices, right_generators)
            assert np.linalg.norm(right_response+adjoint(predicted)@target) < 3e-14
            gram = np.einsum('n,nij,nkj->ik', weights, matrices, matrices)
            exact = (np.eye(3)-np.einsum('n,ni,nj->ij', weights, relative[:, 1:], relative[:, 1:]))/radius**2
            assert np.max(np.abs(gram-exact)) < 2e-14
            eigenvalues = np.linalg.eigvalsh(gram)
            assert eigenvalues.min() >= 1-2e-14
            assert eigenvalues.max() <= 1/(1-dispersion)+2e-14
            finite_errors, remainder_ratios = [], []
            for t in [.004, .002, .001]:
                increments = qexp(t*xi)
                changed = qmul(increments, field)
                target_mean, other_radius = normalized_mean(weights, changed)
                out_relative = qmul(target_mean, qinv(predicted))
                finite_errors.append(float(np.linalg.norm(out_relative[1:]/t-actual_derivative)))
                exact_linear = np.einsum('n,nij,nj->i', weights, matrices, increments[:, 1:])
                remainder = np.linalg.norm(out_relative-ONE-np.r_[0., exact_linear])
                energy = float(weights@(1-increments[:, 0]))
                majorant = (3/(radius*other_radius)+1/radius)*energy
                assert remainder <= majorant+3e-14
                remainder_ratios.append(float(remainder/majorant))
            assert finite_errors[1] < .53*finite_errors[0]
            assert finite_errors[2] < .53*finite_errors[1]
            # Independent finite-difference test of radial subtraction and
            # normalization's second-order bound, with unrestricted vectors.
            for _ in range(30):
                m, n = rng.normal(size=(2, 4))
                r, s = np.linalg.norm(m), np.linalg.norm(n)
                u, v = m/r, n/s
                delta = n-m
                radial_identity = (r-s)**2+r*s*np.sum((u-v)**2)
                assert abs(np.sum(delta**2)-radial_identity) < 5e-14
                tangent = (delta-u*(u@delta))/r
                assert np.linalg.norm(v-u-tangent) <= 1.5*np.sum(delta**2)/(r*s)+2e-14
            rows.append(dict(samples=samples, field_scale=scale, mean_radius=radius,
                             dispersion=dispersion, weighted_derivative_gram_eigenvalues=eigenvalues.tolist(),
                             derivative_remainder_bound=bound,
                             derivative_remainder_norm=float(np.linalg.norm(actual_derivative-ordinary)),
                             finite_difference_errors=finite_errors,
                             finite_update_remainder_ratios=remainder_ratios,
                             minimizing_mean_branch_at_cut_one_quarter=(radius > .75)))
    return rows


def endpoint_gauge_checks():
    rng = np.random.default_rng(2026111314)
    worst, energy_worst = 0., 0.
    vertices = [(0, 1), (1, 2), (3, 2), (0, 3)]
    for _ in range(100):
        predicted = qexp(rng.normal(size=(4, 3)))
        generators = rng.normal(size=(4, 3))
        link_variations = np.array([generators[s]-adjoint(predicted[e])@generators[t]
                                    for e, (s, t) in enumerate(vertices)])
        d = differential(predicted)
        loop = face_value(predicted)
        response = np.einsum('eij,ej->i', d, link_variations)
        expected = generators[0]-adjoint(loop)@generators[0]
        error = float(np.linalg.norm(response-expected))
        worst = max(worst, error)
        real_derivative = abs(float(qmul(np.r_[0., response], loop)[0]))
        energy_worst = max(energy_worst, real_derivative)
        assert error < 3e-14 and real_derivative < 3e-14
    return dict(noncommuting_loops=100, endpoint_gauge_error=worst,
                plaquette_energy_derivative_error=energy_worst)


def stationary_transport(n, delta, rng):
    # Antisymmetric, divergence-free imaginary transports: each color is a
    # sum of triangle circulations. The constant frame is exactly stationary.
    imaginary = np.zeros((n, n, 3))
    for _ in range(3*n):
        i, j, k = rng.choice(n, 3, replace=False)
        flow = rng.normal(size=3)
        for a, b in [(i, j), (j, k), (k, i)]:
            imaginary[a, b] += flow
            imaginary[b, a] -= flow
    imaginary *= .7*delta/np.linalg.norm(imaginary, axis=-1).max()
    real = np.sqrt(1-np.sum(imaginary**2, axis=-1))
    transport = np.concatenate([real[..., None], imaginary], axis=-1)
    assert np.max(np.abs(imaginary.sum(axis=1))) < 3e-16
    assert np.linalg.norm(transport-ONE, axis=-1).max() < delta
    return transport


def cost(frame, transport):
    loops = qmul(qmul(frame[:, None, :], transport), qinv(frame)[None, :, :])
    return float(np.mean(1-loops[..., 0]))


def gradient(frame, transport):
    loops = qmul(qmul(frame[:, None, :], transport), qinv(frame)[None, :, :])
    n = len(frame)
    return (loops[..., 1:].sum(axis=1)-loops[..., 1:].sum(axis=0))/n**2


def hessian(transport):
    n = len(transport)
    out = np.zeros((3*n, 3*n))
    for x in range(n):
        for y in range(n):
            s, v = transport[x, y, 0], transport[x, y, 1:]
            ix, iy = slice(3*x, 3*x+3), slice(3*y, 3*y+3)
            out[ix, ix] += s*np.eye(3)
            out[iy, iy] += s*np.eye(3)
            out[ix, iy] += -s*np.eye(3)-cross(v)
            out[iy, ix] += -s*np.eye(3)+cross(v)
    return out/n**2


def frame_hessian_checks():
    rng = np.random.default_rng(2026111313)
    rows = []
    for n in [4, 7, 12]:
        for delta in [.01, .05, .125]:
            transport = stationary_transport(n, delta, rng)
            mat = hessian(transport)
            constant = np.kron(np.ones((n, n))/n, np.eye(3))
            assert np.max(np.abs(mat@constant)) < 2e-15
            eigenvalues = np.linalg.eigvalsh(n*mat)
            assert np.max(np.abs(eigenvalues[:3])) < 3e-14
            lower = 2-2*delta-delta**2
            assert eigenvalues[3] >= lower-2e-14
            xi = rng.normal(size=(n, 3))
            xi -= xi.mean(axis=0)
            variance = float(np.mean(np.sum(xi**2, axis=1)))
            exact = float(xi.ravel()@mat@xi.ravel())
            direct = 0.
            for x in range(n):
                for y in range(n):
                    direct += (transport[x, y, 0]*np.sum((xi[x]-xi[y])**2)
                               +2*np.dot(transport[x, y, 1:], np.cross(xi[x], xi[y])))/n**2
            assert abs(exact-direct) < 2e-14 and exact >= lower*variance-2e-14
            h = 2e-4
            base = cost(np.tile(ONE, (n, 1)), transport)
            finite = (cost(qexp(h*xi), transport)+cost(qexp(-h*xi), transport)-2*base)/h**2
            assert abs(finite-exact) < 3e-6
            eta = rng.normal(size=(n, n, 3))
            for x in range(n):
                eta[x, x] = 0
            w = qmul(np.concatenate([np.zeros((n, n, 1)), eta], axis=-1), transport)[..., 1:]
            forcing = (w.sum(axis=1)-w.sum(axis=0))/n**2
            response = np.linalg.solve(mat+constant, -forcing.ravel()).reshape(n, 3)
            response -= response.mean(axis=0)
            measured = float(np.mean(np.sum(response**2, axis=1)))
            input_energy = float(np.mean(np.sum(eta**2, axis=-1)))
            bound = 2*input_energy/lower**2
            assert measured <= bound+3e-14
            row_energy = (np.sum(eta**2, axis=-1).mean(axis=0)
                          +np.sum(eta**2, axis=-1).mean(axis=1))/2
            row_errors = []
            for x in range(n):
                row_transport = (qinv(transport[x])+transport[:, x])/2
                lam = float(np.mean(row_transport[:, 0]))
                moving_frames = np.mean(qmul(np.c_[np.zeros(n), response], row_transport), axis=0)
                outgoing = qmul(qinv(transport[x]), np.c_[np.zeros(n), eta[x]])
                incoming = qmul(np.c_[np.zeros(n), eta[:, x]], transport[:, x])
                forcing_row = np.mean((-outgoing+incoming)/2, axis=0)
                error = np.linalg.norm(lam*response[x]-(moving_frames+forcing_row)[1:])
                row_errors.append(float(error))
                assert error < 3e-14
            weighted_checks = []
            for weights in [np.full(n, 1/n), rng.dirichlet(.2*np.ones(n)),
                            np.eye(n)[np.argmax(np.linalg.norm(response, axis=1))]]:
                observed = float(weights@np.sum(response**2, axis=1))
                weighted_input = float(weights@row_energy)
                lam_min = 1-delta**2/2
                exact_budget = 4*delta**2*input_energy/(lam_min**2*lower**2)+2*weighted_input/lam_min**2
                rounded_budget = input_energy/16+3*weighted_input
                assert observed <= exact_budget+3e-14 and exact_budget <= rounded_budget+3e-14
                weighted_checks.append(dict(response_energy=observed, weighted_source_energy=weighted_input,
                                            exact_budget=exact_budget, rounded_budget=rounded_budget))
            pinned = response-response[0]
            errors, grad_errors = [], []
            for t in [.002, .001, .0005]:
                frames = []
                for sign in [1, -1]:
                    changed = qmul(qexp(sign*t*eta), transport)
                    def objective(values):
                        frame = qexp(np.vstack([np.zeros(3), values.reshape(n-1, 3)]))
                        return gradient(frame, changed)[1:].ravel()
                    solved = root(objective, (sign*t*pinned[1:]).ravel(), tol=1e-11)
                    residual = float(np.max(np.abs(objective(solved.x))))
                    assert residual < 2e-13
                    frames.append(qexp(np.vstack([np.zeros(3), solved.x.reshape(n-1, 3)])))
                    grad_errors.append(residual)
                finite_response = (frames[0][:, 1:]-frames[1][:, 1:])/(2*t)
                finite_response -= finite_response.mean(axis=0)
                errors.append(float(np.linalg.norm(finite_response-response)))
            assert errors[1] <= .28*errors[0]+2e-11
            assert errors[2] <= .28*errors[1]+2e-11
            rows.append(dict(frame_sites=n, transport_chord_bound=delta,
                             theoretical_hessian_lower=lower, minimum_quotient_hessian_eigenvalue=float(eigenvalues[3]),
                             hessian_difference_error=abs(finite-exact),
                             frame_response_variance=measured, response_variance_bound=bound,
                             response_difference_errors=errors, largest_stationarity_residual=max(grad_errors),
                             largest_row_response_error=max(row_errors), weighted_response_checks=weighted_checks,
                             synthetic_transport_array_not_a_patch_configuration=True,
                             perturbed_frames_are_stationary_solutions_not_verified_global_selections=True))
    return rows


def main():
    sha = lambda p: hashlib.sha256(p.read_bytes()).hexdigest()
    local = ['scripts/probe_yang_mills_linearized_blocking.py',
             'scripts/probe_yang_mills_covariant_noise.py',
             'external/yang_mills/QuaternionWeightedMean.lean',
             'external/yang_mills/PredictorRadialResponse.lean',
             'external/yang_mills/MinimizingFrameRows.lean',
             'external/yang_mills/CoupledFrameTransport.lean',
             'external/yang_mills/FrameTransportControl.lean']
    upstream = ['YM/RG/Patch.lean', 'YM/RG/Block.lean', 'YM/Branch/Uniform.lean']
    r = dict(status='passed', script_sha256=sha(Path(__file__)),
             reviewed_local_sha256={p:sha(ROOT/p) for p in local},
             reviewed_upstream_sha256={p:sha(PIN/p) for p in upstream},
             normalized_mean=normalization_checks(), frame_hessian=frame_hessian_checks(),
             endpoint_gauge_cancellation=endpoint_gauge_checks(),
             analytic_mean_response='B_Y xi=mean_w xi+error; |error|<=sqrt(D/(1-D))*sqrt(Var_w xi); common left and right endpoint gauges pass exactly.',
             analytic_mean_finite_remainder='With nonzero mean radii r,s, the finite best-predictor relative increment minus B_Y Im(ZY^-1) has norm at most (3/(rs)+1/r)*mean_w price(ZY^-1).',
             analytic_frame_hessian='At a stationary frame with all framed path chords<=delta, Hess(score)[xi,xi]>=(2-2delta-delta^2)*Var(xi).',
             analytic_frame_response='The centered derivative of a minimizing frame obeys Var(xi)<=2*mean_path(|eta|^2)/(2-2delta-delta^2)^2 on the minimizing branch.',
             analytic_weighted_frame_response='For delta<=1/8 and any probability weights w: sum_x w_x |xi_x-mean(xi)|^2 <= E/16+3*E_w, where E is average path-generator square and E_w its incoming/outgoing row average with weights w.',
             frame_selection_local_differentiability_argument=True,
             mean_and_frame_response_lean_verified=False,
             actual_patch_response_computed=False, fallback_response_controlled=False,
             joint_predictor_moment_proved=False, full_nonlinear_iteration_proved=False, mass_gap_proved=False,
             limitations=['These are analytic response bounds with diagnostics, not new Lean endpoints.',
                          'The frame tests use synthetic finite transport arrays; no original selected patch frame or likelihood distribution is sampled.',
                          'The frame response input is a route-transport derivative. Its geometric cost and source-law moment remain to be controlled.',
                          'The normalized-mean derivative can amplify nonconstant input directions. It is not a contraction theorem for the full predictor.',
                          'Cutoff crossings, fallback branches, growing supports and physical imaginary time remain outside these estimates.'])
    (ROOT/'data/yang_mills_predictor_response_diagnostic.json').write_text(json.dumps(r, indent=2)+'\n')
    print(json.dumps(dict(status=r['status'], mean_cases=len(r['normalized_mean']),
                         frame_cases=len(r['frame_hessian']), mass_gap_proved=False)))


if __name__ == '__main__':
    main()
