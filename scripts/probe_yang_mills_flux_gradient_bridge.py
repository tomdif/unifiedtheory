#!/usr/bin/env python3
"""Exact negative-direction certificate and scalar/gradient scope checks.

The Wilson checks use full nonlinear4D fields. The one-dimensional smooth
diffusion is a separate counterexample to a general weight-conversion
inference; it is not a Yang--Mills model or counterexample.
"""
import itertools
import json
import math
from fractions import Fraction
from pathlib import Path

import numpy as np
import sympy as sym
from scipy.integrate import quad, solve_ivp
from scipy.optimize import brentq
from scipy.special import expit

from probe_yang_mills_covariant_noise import adjoint
from probe_yang_mills_linearized_blocking import qexp, qinv, qmul
from probe_yang_mills_plaquette_lyapunov import word_jet
from probe_yang_mills_stable_flux_holonomy import (
    ComplexInterval, Interval, SCALE, full_field,
)

ROOT = Path(__file__).resolve().parents[1]
EPSILON = Fraction(1, 1024)
LOCAL_RADIUS = Fraction(1, 4096)
COEFFICIENTS = np.array([
    [4, 0], [3, -1], [2, 0], [3, 1],
    [4, 0], [1, -2], [0, 0], [1, 2],
    [4, 0], [-1, -2], [0, 0], [-1, 2],
    [4, 0], [-3, -1], [2, 0], [-3, 1],
    [0, -4], [0, -3], [0, -3], [0, -4],
    [0, -3], [0, -2], [1, -1], [2, -3],
    [0, -3], [-1, 0], [0, 1], [3, 0],
    [0, -3], [0, 2], [-1, -1], [2, 3],
], dtype=int)


def integer_complex(a, b=0):
    return ComplexInterval(Interval.integer(int(a)), Interval.integer(int(b)))


def interval_norm2(z):
    return z.re*z.re+z.im*z.im


def negative_direction_certificate():
    zero, one, two = [Interval.integer(i) for i in (0, 1, 2)]
    root2 = two.sqrt()
    c = (two+root2).sqrt()/two
    s = (two-root2).sqrt()/two
    r = ComplexInterval(root2/two, root2/two)
    powers = [integer_complex(1)]
    for _ in range(4):
        powers.append(powers[-1]*r)
    vector = [[integer_complex(*COEFFICIENTS[16*mu+4*x+y])
               for y in range(4)] for mu in range(2) for x in range(4)]
    def value(mu, x, y):
        return vector[4*mu+x % 4][y % 4]

    total = zero
    for x, y in itertools.product(range(4), repeat=2):
        phase0 = integer_complex(-1 if x == 3 and y % 2 else 1)
        b = [value(0, x, y), phase0*value(1, x+1, y),
             -(r*powers[x]*value(0, x, y+1)), -(r*value(1, x, y))]
        summed = integer_complex(0)
        for term in b:
            summed = summed+term
        q = c*interval_norm2(summed)
        for j, k in itertools.combinations(range(4), 2):
            q = q+two*s*(b[j].conj()*b[k]).im
        total = total+q
    norm2 = int(np.sum(COEFFICIENTS**2))
    assert norm2 == 258
    certificate = total+Interval.integer(13*norm2)/Interval.integer(16)
    assert certificate.hi < 0
    reference = json.loads((ROOT/'tmp/ym-stable-flux-holonomy-diagnostic.json').read_text())
    pivots = reference['exact_hessian_certificate']['pivot_lower_numerators']
    assert reference['status'] == 'passed' and len(pivots) == 64
    assert all(int(p) > 0 for p in pivots)
    local_margin = Fraction(5, 8)-3*(72*EPSILON+96*LOCAL_RADIUS)
    assert local_margin == Fraction(11, 32)
    assert Fraction(11, 64)*Fraction(64, 11) == 1
    # A separate exact symbolic calculation gives the compact certificate
    # printed in the proof note. It does not use floating eigenvectors.
    symbolic_root = sym.sqrt(2)
    phase = (1+sym.I)/symbolic_root
    symbolic_vector = [sym.Integer(int(a))+sym.I*int(b) for a, b in COEFFICIENTS]
    def symbolic_value(mu, x, y):
        return symbolic_vector[16*mu+4*(x % 4)+y % 4]
    norm_sum, cross_sum = sym.Integer(0), sym.Integer(0)
    for x, y in itertools.product(range(4), repeat=2):
        phase0 = -1 if x == 3 and y % 2 else 1
        b = [symbolic_value(0, x, y), phase0*symbolic_value(1, x+1, y),
             -phase**(x+1)*symbolic_value(0, x, y+1),
             -phase*symbolic_value(1, x, y)]
        summed = sym.expand(sum(b))
        norm_sum += sym.expand(sym.conjugate(summed)*summed)
        cross_sum += sum(sym.im(sym.expand(sym.conjugate(b[j])*b[k]))
                         for j, k in itertools.combinations(range(4), 2))
    norm_sum, cross_sum = sym.simplify(norm_sum), sym.simplify(cross_sum)
    assert sym.simplify(norm_sum-(444-279*symbolic_root)) == 0
    assert sym.simplify(cross_sum-(-253-sym.Rational(117, 2)*symbolic_root)) == 0
    sqrt_lower, sqrt_upper = Fraction(707, 500), Fraction(283, 200)
    c_upper, s_lower = Fraction(37, 40), Fraction(191, 500)
    assert sqrt_lower**2 < 2 < sqrt_upper**2
    assert (2+sqrt_upper)/4 < c_upper**2
    assert (2-sqrt_upper)/4 > s_lower**2
    assert 444-279*sqrt_upper > 0
    rational_upper = c_upper*(444-279*sqrt_lower)-s_lower*(506+117*sqrt_lower)
    rational_margin = -Fraction(13, 16)*norm2-rational_upper
    assert rational_upper == Fraction(-105353683, 500000)
    assert rational_margin == Fraction(541183, 500000)
    corridor_margin = local_margin-Fraction(1, 4)
    assert corridor_margin == Fraction(3, 32)
    return dict(norm_squared_2d=norm2,
                fixed_integer_coefficients=COEFFICIENTS.tolist(),
                interval_scale=str(SCALE),
                quadratic_lower_numerator=str(total.lo),
                quadratic_upper_numerator=str(total.hi),
                negative_test_upper_numerator=str(certificate.hi),
                diagnostic_rayleigh_lower=total.lo/(SCALE*norm2),
                diagnostic_rayleigh_upper=total.hi/(SCALE*norm2),
                certified_rayleigh_upper='-13/16',
                symbolic_norm_sum=str(norm_sum), symbolic_cross_sum=str(cross_sum),
                rational_quadratic_upper=str(rational_upper),
                rational_certificate_margin=str(rational_margin),
                local_beta_coefficient=str(local_margin),
                extended_corridor_beta_coefficient=str(corridor_margin),
                reference_global_endpoint_hessian_lower='-1',
                geometric_partition_cost_numerically_bounded=False)


def setup():
    sites, edges, faces, base = full_field(0.)
    v = (COEFFICIENTS[:, 0]+1j*COEFFICIENTS[:, 1]).reshape(2, 4, 4)
    directions = np.zeros((2, len(edges), 3))
    for (x, mu), edge in edges.items():
        if mu < 2:
            z = v[mu, x[0], x[1]]/(4*math.sqrt(258))
            directions[0, edge, :2] = [z.real, z.imag]
            directions[1, edge, :2] = [-z.imag, z.real]
    gram = directions.reshape(2, -1)@directions.reshape(2, -1).T
    assert np.max(abs(gram-np.eye(2))) < 2e-14
    return sites, edges, faces, base, directions


def hessian_value(field, faces, tangent):
    return float(-word_jet(field, faces, tangent)[2][:, 0].sum())


def wilson_checks():
    sites, edges, faces, base, directions = setup()
    rng = np.random.default_rng(2026111596)
    base_values = [hessian_value(base, faces, e) for e in directions]
    assert max(base_values) < -13/16
    rows = []
    deltas = [np.zeros(4)]+[float(EPSILON)*np.array(signs)
                           for signs in itertools.product((-1, 1), repeat=4)]
    deltas += list(rng.uniform(-float(EPSILON), float(EPSILON), size=(3, 4)))
    for delta in deltas:
        phase = np.zeros((len(base), 3))
        for (x, mu), edge in edges.items():
            phase[edge, 2] = delta[mu]
        center = qmul(base, qexp(phase))
        for amplitude in (0., .9*float(LOCAL_RADIUS)):
            tangent = rng.normal(size=(len(base), 3))
            tangent /= np.linalg.norm(tangent, axis=1, keepdims=True)
            tangent *= amplitude*rng.uniform(.1, 1., size=(len(base), 1))
            field = qmul(qexp(tangent), center)
            chord = float(np.linalg.norm(field-center, axis=1).max())
            error_budget = 72*float(np.max(abs(delta)))+96*chord
            curvatures = [hessian_value(field, faces, e) for e in directions]
            assert max(curvatures) <= -13/16+error_budget+2e-13
            certified = 5/8-3*error_budget
            diagnostic = -sum(curvatures)-1-error_budget
            assert diagnostic >= certified-2e-13
            assert certified >= 11/32-2e-13
            h = rng.normal(size=(len(base), 3)); h /= np.linalg.norm(h)
            change = abs(hessian_value(field, faces, h)-hessian_value(base, faces, h))
            assert change <= error_budget+2e-13
            rows.append(dict(delta=delta.tolist(), maximum_link_chord=chord,
                             curvatures=curvatures, certified_beta_coefficient=certified,
                             diagnostic_beta_coefficient=diagnostic, random_hessian_change=change))
    gauges_rows = []
    index = {x: i for i, x in enumerate(sites)}
    sources = np.array([index[x] for (x, mu), edge in edges.items()])
    for _ in range(6):
        gauges = qexp(rng.normal(size=(len(sites), 3)))
        transformed = np.empty_like(base)
        for (x, mu), edge in edges.items():
            y = list(x); y[mu] = (y[mu]+1) % 4
            transformed[edge] = qmul(qmul(gauges[index[x]], base[edge]),
                                    qinv(gauges[index[tuple(y)]]))
        moved_directions = np.einsum('eab,ieb->iea', adjoint(gauges[sources]), directions)
        moved_values = [hessian_value(transformed, faces, e) for e in moved_directions]
        error = float(np.max(abs(np.array(moved_values)-base_values)))
        assert error < 2e-12
        gauges_rows.append(dict(curvature_invariance_error=error))
    return rows, gauges_rows


def corridor_checks():
    sites, edges, faces, base, directions = setup()
    rng = np.random.default_rng(2026111598)
    tau = .5*math.acos(15/16)
    base_values = np.array([hessian_value(base, faces, e) for e in directions])
    angles = list(itertools.product((0., tau/2, tau), repeat=2))
    angles += list(rng.uniform(0., tau, size=(3, 2)))
    rows = []
    for a2, a3 in angles:
        shift = 4-2*math.cos(2*a2)-2*math.cos(2*a3)
        assert -1e-15 <= shift <= .25+1e-15
        phase = np.zeros((len(base), 3))
        for (x, mu), edge in edges.items():
            phase[edge, 2] = (0., 0., a2, a3)[mu]
        center = qmul(base, qexp(phase))
        values = np.array([hessian_value(center, faces, e) for e in directions])
        shift_error = float(np.max(abs(values-base_values-shift)))
        assert shift_error < 2e-12
        for perturbed in (False, True):
            field = center.copy()
            delta = np.zeros(4)
            if perturbed:
                delta = float(EPSILON)*rng.choice((-1, 1), size=4)
                for (x, mu), edge in edges.items():
                    phase[edge, 2] = delta[mu]
                field = qmul(field, qexp(phase))
                tangent = rng.normal(size=(len(base), 3))
                tangent /= np.linalg.norm(tangent)
                field = qmul(qexp(.9*float(LOCAL_RADIUS)*tangent), field)
            curvature = [hessian_value(field, faces, e) for e in directions]
            error = float(72*EPSILON+96*LOCAL_RADIUS) if perturbed else 0.
            assert max(curvature) <= -13/16+shift+error+2e-12
            # The global Hessian lower bound is proved by Fourier/gauge
            # decomposition, not sampled numerically by this diagnostic.
            global_lower = -1+shift-error
            local_margin = -sum(curvature)+global_lower
            assert local_margin >= 3/32-2e-12
            rows.append(dict(spectator_angles=[a2, a3], shift=shift,
                             perturbed=perturbed, exact_shift_identity_error=shift_error,
                             curvatures=curvature, diagnostic_local_margin=local_margin))
    return rows


def partition_checks():
    rng = np.random.default_rng(2026111597)
    rows = []
    for _ in range(12):
        chi = rng.uniform(.01, 1., size=14)
        dchi = rng.normal(size=(14, 7))
        a = chi@chi; da = 2*chi@dchi; b = np.sum(dchi*dchi)
        eta = chi/math.sqrt(a)
        deta = dchi/math.sqrt(a)-chi[:, None]*da/(2*a**1.5)
        cost = float(np.sum(deta*deta))
        formula = b/a-(da@da)/(4*a*a)
        omega = rng.normal(size=9)
        derivative = rng.normal(size=(7, 9))
        partition_derivatives = deta[:, :, None]*omega+eta[:, None, None]*derivative
        ims_error = abs(float(np.sum(partition_derivatives**2)-np.sum(derivative**2)
                              -cost*np.sum(omega**2)))
        assert abs(eta@eta-1) < 2e-15
        assert np.max(abs(eta@deta)) < 2e-15
        assert abs(cost-formula) < 3e-13 and cost <= b/a+3e-13
        assert ims_error < 2e-12
        rows.append(dict(normalization_error=abs(eta@eta-1),
                         derivative_identity_error=abs(cost-formula), ims_error=ims_error))
    return rows


def plateau_potential(x):
    if x <= .5:
        return 0.
    if x >= .75:
        return 1.
    t = 4*(x-.5)
    return float(expit(1/(1-t)-1/t))


def solve_plateau(beta, coefficient, dense=False):
    def rhs(x, y):
        potential = plateau_potential(x)
        return [-coefficient*math.exp(beta*(potential-1))*y[1],
                math.exp(-beta*potential)*y[0]]
    sol = solve_ivp(rhs, (0., 1.), [1., 0.], method='DOP853',
                    rtol=2e-11, atol=2e-13, max_step=.01, dense_output=dense)
    assert sol.success
    return sol


def plateau_checks():
    rows = []
    lower_gradient = 49*math.pi**4/131072
    for beta in (3., 6., 12., 24., 60., 120.):
        def residual(c):
            return float(solve_plateau(beta, c).y[0, -1])
        coefficient = brentq(residual, math.pi**2/4, 8., xtol=2e-12, rtol=4e-13)
        sol = solve_plateau(beta, coefficient, dense=True)
        def integrate(fun, breaks=(0., .5, .75, 1.)):
            return sum(quad(fun, a, b, epsabs=2e-11, epsrel=2e-10, limit=200)[0]
                       for a, b in zip(breaks[:-1], breaks[1:]))
        norm = integrate(lambda x: math.exp(-beta*plateau_potential(x))*sol.sol(x)[0]**2)
        j = integrate(lambda x: math.exp(beta*(plateau_potential(x)-1))*sol.sol(x)[1]**2)
        plateau_scalar = integrate(lambda x: sol.sol(x)[0]**2, (.75, 1.))
        plateau_gradient = integrate(lambda x: sol.sol(x)[1]**2, (.75, 1.))
        scalar_scaled = plateau_scalar/norm
        gradient_mass = plateau_gradient/j
        energy_error = abs(coefficient*j-norm)
        assert abs(sol.y[0, -1]) < 2e-10 and energy_error < 2e-9
        assert np.min(sol.sol(np.linspace(0., 1., 101))[0]) > -2e-10
        assert math.pi**2/4 <= coefficient <= 8.
        assert scalar_scaled <= 32/49+2e-10
        assert gradient_mass >= lower_gradient-2e-10
        rows.append(dict(beta=beta, eigenvalue_times_exp_beta=coefficient,
                         actual_eigenvalue=coefficient*math.exp(-beta),
                         scalar_plateau_mass=scalar_scaled*math.exp(-beta),
                         scalar_plateau_mass_times_exp_beta=scalar_scaled,
                         gradient_plateau_mass=gradient_mass,
                         proved_gradient_lower_bound=lower_gradient,
                         scaled_energy_identity_error=energy_error,
                         endpoint_residual=abs(sol.y[0, -1])))
    return rows


def main():
    certificate = negative_direction_certificate()
    wilson, gauges = wilson_checks()
    corridor = corridor_checks()
    partitions = partition_checks()
    plateau = plateau_checks()
    data = dict(status='PASS', exact_negative_certificate=certificate,
                wilson=wilson, gauges=gauges, corridor=corridor, partitions=partitions,
                separate_smooth_diffusion=plateau,
                full_wilson_low_eigenstate_computed=False,
                stable_flux_gradient_transport_proved=False,
                volume_uniformity_proved=False, physical_mass_gap_proved=False,
                lean_verified=False)
    destination = ROOT/'tmp/ym-flux-gradient-bridge-diagnostic.json'
    destination.write_text(json.dumps(data, indent=2)+'\n')
    print(json.dumps(dict(status='PASS', wilson_cases=len(wilson), gauge_cases=len(gauges),
                          corridor_cases=len(corridor),
                          partition_cases=len(partitions), smooth_diffusion_cases=len(plateau),
                          certified_negative_direction='H(E_i,E_i)<-13/16, i=1,2',
                          certified_local_oneform_coefficient='11/32',
                          separate_diffusion_last_case=plateau[-1], output=str(destination)), indent=2))


if __name__ == '__main__':
    main()
