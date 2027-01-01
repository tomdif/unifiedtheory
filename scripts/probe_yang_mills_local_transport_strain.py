#!/usr/bin/env python3
"""Diagnostics for the all-coupling local transport deformation bound.

Analytical conclusions are in LocalTransportStrain.txt. No low Wilson
eigenstate or physical mass spectrum is numerically constructed here.
"""
from fractions import Fraction as Q
import json
import math
from pathlib import Path

import numpy as np
from scipy.integrate import quad
from scipy.special import ive
import sympy as sp

from probe_yang_mills_covariant_noise import geometry
from probe_yang_mills_linearized_blocking import qexp, qmul
from probe_yang_mills_neutral_alignment import staple_parts, staple_derivative


def response(k, x):
    """Return y, y_k, and (1-x^2)y_x using stable radial integrals."""
    if k == 0:
        return 1/3, -x/12, 0.
    m = float(ive(2, k)/ive(1, k))
    mp = 1-3*m/k-m*m
    if x <= -1:
        return (1+m)/3, mp/3, 0.
    if x >= 1:
        return (1-m)/3, -mp/3, 0.
    a = 1-x*x
    if x < -.99 and k*(1+x) < 40:
        # s=-1+(1+x)t cancels the small (1+x)^(3/2) analytically.
        # An absolute-error integral on [-1,x] loses accuracy near the pole.
        delta = 1+x
        def base(t):
            return math.sqrt(t*(2-delta*t))*math.exp(-k*delta*(1-t))
        y = quad(lambda t: (m+1-delta*t)*base(t), 0, 1,
                 epsabs=1e-14, epsrel=1e-10)[0]/(2-delta)**1.5
        yk = quad(lambda t: (mp-delta*(1-t)*(m+1-delta*t))*base(t), 0, 1,
                  epsabs=1e-14, epsrel=1e-10)[0]/(2-delta)**1.5
    elif x < m and k >= 4:
        # t=k(x-s); the omitted tail is exponentially suppressed by exp(-80).
        # This truncation is for numerical diagnostics only, not the proof.
        upper = min(k*(x+1), 80.)
        def base(t):
            s = x-t/k
            return math.sqrt(max(0., 1-s*s))*math.exp(-t)/k
        y = quad(lambda t: (m-x+t/k)*base(t), 0, upper,
                 epsabs=1e-14, epsrel=1e-10)[0]/a**1.5
        yk = quad(lambda t: (mp-(m-x+t/k)*t/k)*base(t), 0, upper,
                  epsabs=1e-14, epsrel=1e-10)[0]/a**1.5
    elif x < m:
        def base(s):
            return math.sqrt(max(0., 1-s*s))*math.exp(k*(s-x))
        y = quad(lambda s: (m-s)*base(s), -1, x,
                 epsabs=1e-14, epsrel=1e-10)[0]/a**1.5
        yk = quad(lambda s: (mp+(m-s)*(s-x))*base(s), -1, x,
                  epsabs=1e-14, epsrel=1e-10)[0]/a**1.5
    else:
        # s=1-(1-x)t cancels the positive-pole small interval as well.
        # Since x>=m, k(1-x)<=k(1-m)<=3/2, so the exponent is bounded.
        delta = 1-x
        def base(t):
            return math.sqrt(t*(2-delta*t))*math.exp(k*delta*(1-t))
        y = quad(lambda t: (1-m-delta*t)*base(t), 0, 1,
                 epsabs=1e-14, epsrel=1e-10)[0]/(2-delta)**1.5
        yk = quad(lambda t: (-mp+delta*(1-t)*(1-m-delta*t))*base(t), 0, 1,
                  epsabs=1e-14, epsrel=1e-10)[0]/(2-delta)**1.5
    ayx = (3*x-k*a)*y-x+m
    return y, yk, ayx


def velocity_and_derivatives(q, staple, beta):
    """Intrinsic grad a, its q-Hessian, and its W derivative, before /4."""
    projection = np.eye(4)-np.outer(q, q)
    w = np.linalg.norm(staple)
    if w == 0:
        return np.zeros(4), np.zeros((4, 4)), projection/3
    axis = staple/w
    x = float(q@axis)
    y, yk, ayx = response(beta*w, x)
    a = max(0., 1-x*x)
    tangent = projection@staple
    if a < 1e-18:
        # Exact poles: tangent=0, so the y_x rank-one terms vanish.
        return y*tangent, -y*(q@staple)*projection, y*projection
    yx = ayx/a
    hessian = (yx/w)*np.outer(tangent, tangent)-y*(q@staple)*projection
    parameter_gradient = beta*yk*axis+(yx/w)*(q-x*axis)
    mixed = y*projection+np.outer(tangent, parameter_gradient)
    return y*tangent, hessian, mixed


def symbolic_and_constant_checks():
    x, k = sp.symbols('x k', real=True)
    y = sp.Function('y')(x)
    a = 1-x*x
    first = -a*sp.diff(y, x)+(3*x-k*a)*y
    radial = -a*sp.diff(y, x, 2)+(5*x-k*a)*sp.diff(y, x)+(3+2*k*x)*y
    assert sp.expand(sp.diff(first, x)-radial) == 0
    z = sp.diff(y, x)
    second = -a*sp.diff(z, x, 2)+(7*x-k*a)*sp.diff(z, x)+(8+4*k*x)*z
    assert sp.expand(sp.diff(radial, x)-second-2*k*y) == 0
    psi = sp.exp(-sp.Rational(4, 7)*k*x)
    quotient = (-a*sp.diff(psi, x, 2)+(7*x-k*a)*sp.diff(psi, x)+(8+4*k*x)*psi)/psi
    assert sp.expand(quotient-8-sp.Rational(12, 49)*k*k*a) == 0
    assert 1+Q(18, 4)*Q(5, 3) == Q(17, 2)
    assert Q(18, 4)*2 == 9
    assert 9**2*60 == 18**2*15
    assert -Q(9, 32)*20 == -Q(45, 8)
    assert -Q(244, 35)+Q(45, 8) == -Q(377, 280)
    return dict(maximum_principle_potential='8+(12/49)k^2(1-x^2)',
                all_field_strain='17/2+54beta',
                low_form_strain='17/2+18sqrt(15beta)',
                first_residual_coefficient='-45/8',
                first_local_deformation_contribution='-377/280')


def radial_checks():
    rows = []
    for k in [0., .01, .1, 1., 4., 16., 64., 256., 1024.]:
        m = float(ive(2, k)/ive(1, k)) if k else 0.
        xs = list(np.linspace(-.999, .999, 31))+[-1., 1.]
        if k:
            xs += [sgn*(1-v/k) for v in [.001, .01, .1, 1, 3, 10]
                   for sgn in [-1, 1] if v/k < 1]
        for x in xs:
            y, yk, ayx = response(k, x)
            a = max(0., 1-x*x)
            assert (1-m)/3-2e-7 <= y <= (1+m)/3+2e-7
            assert ayx <= 2e-7
            assert -(1+m)*y-2e-7 <= yk <= (1-m)*y+2e-7
            assert abs(ayx) <= 1+(2/3)*k*a+2e-7
            largest_hessian = max(-x*y, ayx-x*y)
            jacobian = max(abs(y), math.hypot(math.sqrt(a)*(k*x*yk+ayx),
                                              y+a*k*yk-x*ayx))
            assert largest_hessian <= 2/3+2e-7
            assert jacobian <= 5/3+2*k*math.sqrt(a)+2e-7
            rows.append(dict(kappa=k, x=x, y=y, weighted_x_derivative=ayx,
                             parameter_derivative=yk, largest_Hessian_over_w=largest_hessian,
                             parameter_Jacobian_norm=jacobian))
    return dict(cases=len(rows), maximum_kappa=1024,
                largest_observed_y=max(r['y'] for r in rows),
                largest_observed_positive_weighted_derivative=max(r['weighted_x_derivative'] for r in rows),
                samples=rows)


def intrinsic_derivative_checks():
    rng = np.random.default_rng(20261115146)
    rows = []
    for beta in [0., .3, 3., 30., 300.]:
        for w in [0., .02, .7, 6.]:
            q = qexp(rng.normal(size=3))
            staple = w*qexp(rng.normal(size=3))
            value, hessian, mixed = velocity_and_derivatives(q, staple, beta)
            projection = np.eye(4)-np.outer(q, q)
            errors = []
            step_w = 1e-6*w if w else 1e-6/(1+beta)
            for coordinate in np.eye(4):
                plus = velocity_and_derivatives(q, staple+step_w*coordinate, beta)[0]
                minus = velocity_and_derivatives(q, staple-step_w*coordinate, beta)[0]
                errors.append(float(np.linalg.norm((plus-minus)/(2*step_w)-mixed@coordinate)))
            for _ in range(3):
                tangent = projection@rng.normal(size=4)
                tangent /= np.linalg.norm(tangent)
                step = 2e-6
                plus_q = math.cos(step)*q+math.sin(step)*tangent
                minus_q = math.cos(step)*q-math.sin(step)*tangent
                plus = velocity_and_derivatives(plus_q, staple, beta)[0]
                minus = velocity_and_derivatives(minus_q, staple, beta)[0]
                finite = projection@(plus-minus)/(2*step)
                errors.append(float(np.linalg.norm(finite-hessian@tangent)))
            force = np.linalg.norm(projection@staple)
            assert np.linalg.eigvalsh(hessian).max() <= 2*w/3+2e-7
            assert np.linalg.norm(mixed, 2) <= 5/3+2*beta*force+2e-7
            mean = float(ive(2, beta*w)/ive(1, beta*w)) if beta*w else 0.
            divergence = np.trace(hessian)+beta*(projection@staple)@value
            errors.append(abs(-divergence-(q@staple-w*mean)))
            assert max(errors) < 3e-6
            rows.append(dict(beta=beta, staple_norm=w, maximum_derivative_error=max(errors)))
    return rows


def Wilson_neighbor_checks():
    rng = np.random.default_rng(20261115147)
    _, edges, faces, _ = geometry(4)
    target = edges[(0, 0, 0, 0), 0]
    touching = faces[np.any(faces == target, axis=1)]
    neighbors = [int(e) for e in np.unique(touching) if e != target]
    assert len(neighbors) == 18 and len(touching) == 6
    rows = []
    for width, beta in [(.1, 1.), (.6, 10.), (1.3, 100.)]:
        field = qexp(width*rng.normal(size=(len(edges), 3)))
        staple = staple_parts(field, touching, target).sum(axis=0)
        q = field[target]
        _, _, mixed = velocity_and_derivatives(q, staple, beta)
        force = np.linalg.norm(staple-(q@staple)*q)
        max_error = max_isometry_error = 0.
        for changed in neighbors:
            derivative_map = np.column_stack([staple_derivative(field, touching, target, changed, c)
                                               for c in range(3)])
            isometry_error = np.max(abs(derivative_map.T@derivative_map-np.eye(3)))
            max_isometry_error = max(max_isometry_error, float(isometry_error))
            analytic = mixed@derivative_map/4
            assert np.linalg.norm(analytic, 2) <= (5/3+2*beta*force)/4+1e-7
            old = field[changed].copy()
            for color in range(3):
                step = 2e-6
                vector = step*np.eye(3)[color]
                field[changed] = qmul(qexp(vector), old)
                plus_staple = staple_parts(field, touching, target).sum(axis=0)
                plus = velocity_and_derivatives(q, plus_staple, beta)[0]/4
                field[changed] = qmul(qexp(-vector), old)
                minus_staple = staple_parts(field, touching, target).sum(axis=0)
                minus = velocity_and_derivatives(q, minus_staple, beta)[0]/4
                field[changed] = old
                max_error = max(max_error, float(np.linalg.norm((plus-minus)/(2*step)-analytic[:, color])))
        assert max_error < 3e-6 and max_isometry_error < 1e-12
        rows.append(dict(beta=beta, width=width, exterior_derivatives=54,
                         maximum_derivative_error=max_error,
                         maximum_staple_isometry_error=max_isometry_error))
    return rows


def residual_channel_checks():
    # Exact Haar recoupling coefficient, reused from the verified channel table.
    # A single adjacent pair gives (1/8)*2*(1/4)*a_p*a_q.
    pair = Q(1, 8)*2*Q(1, 4)
    assert pair == Q(1, 16)
    matrix = -9*pair/2
    assert matrix == -Q(9, 32)
    assert matrix*20 == -Q(45, 8)
    return dict(residual_matrix_first_coefficient='-(9/32) A_adj',
                uniform_branch_first_coefficient='-45/8',
                example_eigenvalue_near=12,
                proves_adverse_residual_for_lambda_at_most_2=False)


def main():
    result = dict(status='PASS', physical_mass_gap_proved=False,
                  signed_low_state_residual_bound_proved=False,
                  all_coupling_local_strain_proof='analytical in companion note',
                  constants=symbolic_and_constant_checks(), radial=radial_checks(),
                  intrinsic=intrinsic_derivative_checks(), Wilson_neighbors=Wilson_neighbor_checks(),
                  residual=residual_channel_checks())
    destination = Path(__file__).resolve().parents[1]/'tmp/ym-local-transport-strain-diagnostic.json'
    destination.write_text(json.dumps(result, indent=2)+'\n')
    print(json.dumps(dict(status=result['status'], diagnostic=str(destination),
                          radial_cases=result['radial']['cases'],
                          intrinsic_cases=len(result['intrinsic']),
                          Wilson_exterior_derivatives=sum(r['exterior_derivatives'] for r in result['Wilson_neighbors']),
                          maximum_intrinsic_error=max(r['maximum_derivative_error'] for r in result['intrinsic']),
                          maximum_Wilson_error=max(r['maximum_derivative_error'] for r in result['Wilson_neighbors']),
                          physical_mass_gap_proved=False), indent=2))


if __name__ == '__main__':
    main()
