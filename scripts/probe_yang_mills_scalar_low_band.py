#!/usr/bin/env python3
"""Diagnostics for scalar-band localization, not a physical gap computation.

Exact Haar polynomial identities check the scalar square-reversal sign.
Wilson word jets independently check the single-link trace entering the
force inequality. Matrix tests retain the noncommuting band localization.
The operator/local-limit theorems themselves are analytical arguments.
"""
from fractions import Fraction as F
import json
import math
from pathlib import Path

import numpy as np
import sympy as sp
from scipy.integrate import quad

from probe_yang_mills_energy_generator import gradients
from probe_yang_mills_linearized_blocking import qexp, qmul
from probe_yang_mills_plaquette_lyapunov import word_jet
from probe_yang_mills_reflection_critical import lattice, hessian_blocks

ROOT = Path(__file__).resolve().parents[1]


def exact_haar_checks():
    """Uniform unit S3 moments, so no quadrature or gauge chart is used."""
    x = sp.symbols('x0:4')
    beta, a = sp.symbols('beta a', real=True)
    fields = ((-x[1], x[0], -x[3], x[2]),
              (-x[2], x[3], x[0], -x[1]),
              (-x[3], -x[2], x[1], x[0]))

    def derivative(poly, vector):
        return sp.expand(sum(v*sp.diff(poly, xi) for v, xi in zip(vector, x)))

    def mean(poly):
        result = 0
        for powers, coefficient in sp.Poly(sp.expand(poly), *x).terms():
            if any(p % 2 for p in powers):
                continue
            halves = [p//2 for p in powers]
            moment = sp.prod(sp.rf(sp.Rational(1, 2), k) for k in halves)
            moment /= sp.rf(2, sum(halves))
            result += coefficient*moment
        return sp.expand(result)

    assert mean(sum(v*v for v in x)) == 1
    action = -a*x[0]
    action_derivatives = [derivative(action, v) for v in fields]
    laplacian = sum(derivative(ds, v) for ds, v in zip(action_derivatives, fields))
    assert sp.expand(laplacian-3*a*x[0]) == 0
    polynomials = (1+x[0], x[1]+x[0]*x[2], (1+x[0]+x[1]*x[2])**2)
    rows = []
    for u in polynomials:
        plus_total = 0
        kinetic = 0
        for direction, (v, ds) in enumerate(zip(fields, action_derivatives)):
            du = derivative(u, v)
            plus = mean((du+beta*ds*u/2)**2)
            minus = mean((du-beta*ds*u/2)**2)
            reversed_potential = mean(derivative(ds, v)*u*u)
            assert sp.expand(plus-minus+beta*reversed_potential) == 0
            plus_total += plus
            kinetic += mean(du*du)
            rows.append(dict(polynomial=str(u), direction=direction,
                exact_reversal_identity=True,
                Hessian_integral=str(reversed_potential)))
        force_squared = sum(ds*ds for ds in action_derivatives)
        remainder = plus_total-kinetic-beta**2*mean(force_squared*u*u)/4
        remainder += beta*mean(laplacian*u*u)/2
        assert sp.expand(remainder) == 0
        assert kinetic >= 0
    return dict(exact_reversal_cases=rows, exact_full_link_completion_cases=len(polynomials),
                parameters_symbolic=['beta', 'a'], method='exact normalized S3 monomial moments')


def exact_constants():
    # X_(p+1)<=44 X_p+216p^2 X_(p-1). Positive constant and slope
    # establish the factorial induction for EVERY integer p>=1.
    constant, slope = F(48)-44, F(48)-F(216, 48)
    assert constant == 4 and slope == F(87, 2)
    sequence = [1, 44]
    for p in range(1, 100):
        sequence.append(44*sequence[p]+216*p*p*sequence[p-1])
    assert all(v <= 48**p*math.factorial(p) for p, v in enumerate(sequence))
    assert 1/(1-F(48, 96)) == 2
    for c in (F(1, 1000), F(1, 4), F(1), F(24)):
        radius = c/192
        assert c-96*radius == c/2
        assert c/2-c/4 == c/4  # Paid IMS allowance.
        assert F(4, 16)+F(4, 16) == F(1, 2)
        assert 2*36 == 72
    # The localized eigenstate substitution is FALSE for this band vector.
    # H=[[1,-.9],[-.9,1]] has eigenvalues .1 and1.9; h=diag(1,0).
    norm_squared = F(10001)
    pairing = F(91)
    assert pairing > 2  # 2||h omega||^2, omega=(1,-100).
    assert pairing <= 2*norm_squared  # alpha ||h Pi||^2 ||omega||^2.
    return dict(moment_terms_checked=len(sequence), all_p_induction_constant=str(constant),
        all_p_induction_slope=str(slope), scalar_radius='c/192',
        scalar_moment='E exp(beta r_l^2/96) <= 2',
        band_iteration_coefficient_upper='1/2',
        exact_noncommuting_counterexample=dict(pairing='91', invalid_upper='2',
            band_supremum_upper='20002', eigenvalues=['1/10', '19/10']))


def wilson_checks():
    rng = np.random.default_rng(2026111509)
    rows = []
    for n in (4, 5):
        _, edges, faces, _, _ = lattice(n, 4)
        for kind in ('random', 'near_flat', 'center', 'near_center'):
            if kind in ('center', 'near_center'):
                field = np.zeros((len(edges), 4))
                field[:, 0] = rng.choice((-1., 1.), len(edges))
                if kind == 'near_center':
                    field = qmul(qexp(.01*rng.normal(size=(len(edges), 3))), field)
            else:
                field = qexp((.03 if kind == 'near_flat' else .8)*rng.normal(size=(len(edges), 3)))
            hol, force, blocks = hessian_blocks(field, faces)
            selected = rng.choice(len(edges), size=2, replace=False)
            for target in selected:
                target = int(target)
                incident, positions = np.where(faces == target)
                assert len(incident) == 6
                diagonal = float(np.sum(hol[incident, 0]))
                assert abs(diagonal) <= 6+1e-12
                assembled = {}
                for p, i in zip(incident, positions):
                    for j, other in enumerate(faces[p]):
                        other = int(other)
                        assembled.setdefault(other, np.zeros((3, 3)))
                        assembled[other] += blocks[p, i, j]
                assert len(assembled) == 19
                assert np.max(abs(assembled[target]-diagonal*np.eye(3))) < 2e-13
                assert all(np.linalg.norm(block, 2) <= 1+2e-13
                           for other, block in assembled.items() if other != target)
                trace = 0.
                for color in range(3):
                    direction = np.zeros((len(edges), 3))
                    direction[target, color] = 1
                    trace -= float(np.sum(word_jet(field, faces, direction)[2][:, 0]))
                trace_error = abs(trace-3*diagonal)
                assert trace_error < 3e-12
                entry = dict(side=n, field_family=kind, target_link=target,
                    link_Laplacian=trace, independent_word_trace_error=trace_error)
                if np.linalg.norm(force[target]) > 1e-12:
                    unit = force[target]/np.linalg.norm(force[target])
                    dr = {other: block.T@unit for other, block in assembled.items()}
                    dr_squared = sum(float(v@v) for v in dr.values())
                    assert dr_squared <= 54+1e-10
                    tangent = np.zeros((len(edges), 3))
                    for other in assembled:
                        tangent[other] = rng.normal(size=3)
                    tangent /= np.linalg.norm(tangent)
                    predicted = sum(float(v@tangent[other]) for other, v in dr.items())
                    step = 1e-5
                    plus = gradients(qmul(qexp(step*tangent), field), faces)[2][target]
                    minus = gradients(qmul(qexp(-step*tangent), field), faces)[2][target]
                    observed = (np.linalg.norm(plus)-np.linalg.norm(minus))/(2*step)
                    error = abs(observed-predicted)
                    assert error < 3e-7
                    entry.update(force_norm_derivative_squared=dr_squared,
                        independent_force_derivative_error=error)
                rows.append(entry)
    return rows


def band_operator_checks():
    """Check the all-vector matrix inequality, not just sampled states."""
    rng = np.random.default_rng(2026111510)
    rows = []
    for dimension in (5, 9, 17):
        for count in (1, 3, 7):
            for alpha in (.001, .5, 2.):
                basis, _ = np.linalg.qr(rng.normal(size=(dimension, dimension))
                    +1j*rng.normal(size=(dimension, dimension)))
                rank = dimension//2
                V = basis[:, :rank]
                A_band = np.diag(np.linspace(0, alpha, rank))
                # B stacks the independently chosen cell multipliers.
                # B^*B is diagonal, but its compression need not commute
                # with the band generator.
                h = rng.uniform(size=(count, dimension))
                masks = rng.uniform(size=(count, dimension)) > .3
                diagonal = np.sum(h*h*masks, axis=0)
                M = V.conj().T@(diagonal[:, None]*V)
                S = float(np.linalg.eigvalsh(M)[-1])
                symmetric_pairing = (A_band@M+M@A_band)/2
                max_pairing = float(np.linalg.eigvalsh(symmetric_pairing)[-1])
                assert max_pairing <= alpha*S+1e-12
                # The SAME band controls the multiplier on A omega.
                norm_on_A = float(np.linalg.eigvalsh(A_band@M@A_band)[-1])
                assert norm_on_A <= alpha*alpha*S+1e-12
                rows.append(dict(dimension=dimension, cells=count, alpha=alpha,
                    band_multiplier_norm_squared=S,
                    maximum_real_pairing=max_pairing, proved_upper=alpha*S,
                    commutator_norm=float(np.linalg.norm(A_band@M-M@A_band, 2))))
    return rows


def stable_double_well_checks():
    """A comparison model tests the unsupported stability-to-gap inference."""
    rows = []
    for beta in (1., 4., 16., 64., 256.):
        def weight(theta):
            return math.exp(-beta*math.sin(theta)**2)
        normalizer = 4*quad(weight, 0, math.pi/2, epsabs=1e-13, epsrel=1e-12)[0]
        core_norm = quad(weight, 0, math.pi/3, epsabs=1e-13, epsrel=1e-12)[0]
        transition_norm = quad(lambda t: 4*math.cos(t)**2*weight(t),
            math.pi/3, math.pi/2, epsabs=1e-13, epsrel=1e-12)[0]
        norm_unnormalized = 4*(core_norm+transition_norm)
        # Factor out the exponentially small scale before quadrature.
        scaled_energy = 8*quad(lambda t: math.sin(t)**2
            *math.exp(-beta*(math.sin(t)**2-.75)), math.pi/3, 2*math.pi/3,
            epsabs=1e-13, epsrel=1e-12)[0]
        energy = scaled_energy*math.exp(-.75*beta)
        assert scaled_energy <= 8*math.pi/3+1e-12
        norm_lower = 2*math.exp(-.25)/math.sqrt(beta)
        assert norm_unnormalized >= norm_lower-1e-12
        quotient = energy/norm_unnormalized
        upper = 4*math.pi/3*math.exp(.25)*math.sqrt(beta)*math.exp(-.75*beta)
        assert quotient <= upper*(1+1e-12)
        projected_squared_lower = (norm_unnormalized-energy/2)/normalizer
        rows.append(dict(beta=beta, trial_Rayleigh=quotient, rigorous_Rayleigh_upper=upper,
            normalized_trial_norm_squared=norm_unnormalized/normalizer,
            alpha_2_projected_norm_squared_lower=max(0., projected_squared_lower)))
    assert rows[-1]['alpha_2_projected_norm_squared_lower'] > .999999
    return rows


def main():
    haar = exact_haar_checks()
    constants = exact_constants()
    wilson = wilson_checks()
    matrices = band_operator_checks()
    double_well = stable_double_well_checks()
    data = dict(status='PASS', exact_Haar=haar, exact_constants=constants,
        full_Wilson_cases=wilson, invariant_band_operator_cases=matrices,
        comparison_model_double_well_cases=double_well,
        comparison_model_is_not_a_Yang_Mills_counterexample=True,
        scalar_projector_localization='analytical, for fixed local unstable/force events',
        stable_local_limit='analytical, not computed from Wilson low eigenstates',
        actual_low_Wilson_eigenstates_computed=False,
        arbitrary_local_scalar_overlap_vanishing_proved=False,
        growing_physical_block_control_proved=False,
        physical_mass_gap_proved=False, lean_formalized=False)
    output = ROOT/'tmp/ym-scalar-low-band-diagnostic.json'
    output.parent.mkdir(parents=True, exist_ok=True)
    output.write_text(json.dumps(data, indent=2)+'\n')
    print(json.dumps(dict(status='PASS', exact_Haar_reversal_cases=len(haar['exact_reversal_cases']),
        exact_Haar_full_link_cases=haar['exact_full_link_completion_cases'],
        exact_moment_terms=constants['moment_terms_checked'],
        full_Wilson_cases=len(wilson), invariant_band_operator_cases=len(matrices),
        comparison_model_double_well_cases=len(double_well),
        maximum_word_trace_error=max(r['independent_word_trace_error'] for r in wilson),
        maximum_force_derivative_error=max(r.get('independent_force_derivative_error', 0.) for r in wilson),
        physical_mass_gap_proved=False)), flush=True)


if __name__ == '__main__':
    main()
