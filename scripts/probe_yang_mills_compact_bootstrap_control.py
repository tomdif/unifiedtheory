#!/usr/bin/env python3
"""Audit a compact mean-field comparison with a collapsing gap.

This is not a Wilson gauge model. The exponential gap upper bound is
proved analytically in CompactConditionalBootstrapControl.txt.
"""
from fractions import Fraction as Q
import json
import math
from pathlib import Path

import numpy as np
from scipy.special import ive
import sympy as sp

from probe_yang_mills_linearized_blocking import qexp, qmul
from probe_yang_mills_local_transport_strain import velocity_and_derivatives


def constant_checks():
    assert Q(7) > Q(88, 35)**2
    exponential_lower = sum(Q(5, 2)**j/math.factorial(j) for j in range(5))
    assert exponential_lower > 10
    assert (Q(1, 2)**2-Q(1, 4)**2)/2 == Q(3, 32)
    assert 32*Q(3, 32)-Q(5, 2) == Q(1, 2)
    assert 32*Q(1, 2)**2/2 == 4
    assert Q(1, 3)+Q(5, 3) == 2
    assert Q(2, 3)+Q(5, 3) == Q(7, 3)
    x = sp.symbols('x', real=True)
    cap = sp.integrate(2*sp.sqrt(1-x*x)/sp.pi, (x, sp.Rational(1, 2), 1))
    assert sp.simplify(cap-(sp.Rational(1, 3)-sp.sqrt(3)/(4*sp.pi))) == 0
    return dict(Haar_cap_exact=str(cap), Haar_cap_float=float(cap),
                elementary_cap_lower='1/10', exp_five_halves_Taylor_lower=str(exponential_lower),
                middle_probability_upper='exp(4-n/2) at beta=32',
                gap_upper='(32/n) exp(4-n/2) for n>=10',
                first_strain_upper=2, full_first_Jacobian_upper='7/3',
                residual_integrated_cost_lower='n/2+log(n/16)-132',
                twice_accumulated_strain_integral_lower='n/2+log(n/16)-4')


def field_data(q, beta, with_matrix=True):
    n = len(q)
    axis = np.array([1., 0, 0, 0])
    components = (q[:, 0].sum()-q[:, 0])/n
    staples = components[:, None]*axis
    frames = np.array([np.column_stack([qmul(np.r_[0., direction], point)
                                        for direction in np.eye(3)]) for point in q])
    velocity, hessians, mixed = [], [], []
    for point, staple in zip(q, staples):
        v, h, j = velocity_and_derivatives(point, staple, beta)
        velocity.append(v/2)
        hessians.append(h/2)
        mixed.append(j)
    velocity = np.array(velocity)
    matrix = None
    if with_matrix:
        matrix = np.zeros((3*n, 3*n))
        for i in range(n):
            matrix[3*i:3*i+3, 3*i:3*i+3] = frames[i].T@hessians[i]@frames[i]
            for j in range(n):
                if i != j:
                    matrix[3*i:3*i+3, 3*j:3*j+3] = np.outer(
                        frames[i].T@mixed[i]@axis, frames[j][0])/(2*n)
    potential = (q[:, 0].sum()**2-(q[:, 0]@q[:, 0]))/(2*n)
    norms = abs(components)
    means = np.array([float(ive(2, beta*w)/ive(1, beta*w)) if beta*w else 0. for w in norms])
    residual = .5*(norms@means)
    gradient = staples-np.sum(q*staples, axis=1)[:, None]*q
    divergence = sum(np.trace(frames[i].T@hessians[i]@frames[i]) for i in range(n))
    divergence += beta*np.sum(gradient*velocity)
    return velocity, frames, matrix, potential, residual, divergence


def geodesic_move(q, tangent, step):
    lengths = np.linalg.norm(tangent, axis=1)
    sinc = np.sinc(step*lengths/math.pi)
    return np.cos(step*lengths)[:, None]*q+step*sinc[:, None]*tangent


def first_flow_checks():
    rng = np.random.default_rng(20261115154)
    rows = []
    for n in [4, 12, 40]:
        for beta in [0., .7, 8., 32.]:
            q = qexp(.8*rng.normal(size=(n, 3)))
            if beta == 8.:
                q[::2] *= -1
            velocity, frames, matrix, potential, residual, divergence = field_data(q, beta)
            symmetric = (matrix+matrix.T)/2
            upper = float(np.linalg.eigvalsh(symmetric).max())
            norm = float(np.linalg.norm(matrix, 2))
            assert upper <= 2+1e-8 and norm <= 7/3+1e-8
            divergence_error = abs(-divergence-(potential-residual))
            assert divergence_error < 2e-9
            direction = rng.normal(size=(n, 3))
            direction /= np.linalg.norm(direction)
            tangent = np.einsum('nij,nj->ni', frames, direction)
            step = 2e-6
            plus = field_data(geodesic_move(q, tangent, step), beta, False)[0]
            minus = field_data(geodesic_move(q, tangent, -step), beta, False)[0]
            numerical = np.einsum('nij,ni->nj', frames, (plus-minus)/(2*step)).reshape(-1)
            error = float(np.linalg.norm(numerical-matrix@direction.reshape(-1)))
            assert error < 2e-6
            rows.append(dict(factors=n, beta=beta, maximum_strain_eigenvalue=upper,
                             full_Jacobian_norm=norm, divergence_error=divergence_error,
                             directional_derivative_error=error))
    # All staples vanish when every x_i=0; the smooth parameter derivative
    # still contributes to off-diagonal blocks.
    q = np.tile(np.array([0., 1., 0, 0]), (12, 1))
    for beta in [0., 32.]:
        velocity, _, matrix, _, residual, divergence = field_data(q, beta)
        assert np.linalg.norm(velocity) == 0 and residual == 0 and divergence == 0
        assert np.linalg.eigvalsh((matrix+matrix.T)/2).max() <= 2
    return rows


def magnetization_checks():
    rng = np.random.default_rng(20261115155)
    rows = []
    for n in [10, 20, 50]:
        for phase in ['mixed', 'aligned']:
            q = qexp(.6*rng.normal(size=(n, 3)))
            if phase == 'mixed':
                q[::2] *= -1
            m = q[:, 0].mean()
            assert abs(abs(m)-.25) > 1e-4
            active = abs(m) < .25
            axis = np.array([1., 0, 0, 0])
            grad = 4*(axis-q[:, 0, None]*q)/n if active else np.zeros_like(q)
            norm_squared = float(np.sum(grad*grad))
            predicted = 16*np.sum(1-q[:, 0]**2)/n**2 if active else 0.
            assert abs(norm_squared-predicted) < 1e-14
            assert norm_squared <= 16/n+1e-14
            tangent = rng.normal(size=q.shape)
            tangent -= np.sum(q*tangent, axis=1)[:, None]*q
            tangent /= np.linalg.norm(tangent)
            step = 2e-6
            def observable(points):
                return float(np.clip(4*points[:, 0].mean(), -1, 1))
            numerical = (observable(geodesic_move(q, tangent, step))
                         -observable(geodesic_move(q, tangent, -step)))/(2*step)
            error = abs(numerical-float(np.sum(grad*tangent)))
            assert error < 1e-8
            assert abs(observable(-q)+observable(q)) < 1e-15
            rows.append(dict(factors=n, phase=phase, mean=m, gradient_squared=norm_squared,
                             derivative_error=error))
    return rows


def analytic_bound_sequence():
    rows = []
    for n in [10, 20, 50, 100, 300, 500, 1000]:
        log_probability = 4-n/2
        log_gap = math.log(32/n)+log_probability
        assert log_probability < math.log(.5)
        assert log_gap < math.log(2)
        rows.append(dict(factors=n, beta=32, log_middle_probability_upper=log_probability,
                         log_gap_upper=log_gap, gap_upper=math.exp(log_gap),
                         necessary_residual_integrated_cost=n/2+math.log(n/16)-132,
                         twice_necessary_accumulated_strain_integral=n/2+math.log(n/16)-4))
    return rows


def main():
    result = dict(status='PASS', model='compact mean-field S3 comparison, not Wilson',
                  physical_mass_gap_proved=False, Wilson_residual_bound_proved=False,
                  constants=constant_checks(), first_flow=first_flow_checks(),
                  magnetization=magnetization_checks(), analytic_bounds=analytic_bound_sequence(),
                  numerical_Gibbs_spectrum_computed=False)
    destination = Path(__file__).resolve().parents[1]/'tmp/ym-compact-bootstrap-control-diagnostic.json'
    destination.write_text(json.dumps(result, indent=2)+'\n')
    print(json.dumps(dict(status='PASS', diagnostic=str(destination),
                          first_flow_cases=len(result['first_flow']),
                          maximum_derivative_error=max(r['directional_derivative_error'] for r in result['first_flow']),
                          maximum_divergence_error=max(r['divergence_error'] for r in result['first_flow']),
                          physical_mass_gap_proved=False,
                          model=result['model']), indent=2))


if __name__ == '__main__':
    main()
