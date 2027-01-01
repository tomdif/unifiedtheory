#!/usr/bin/env python3
"""Check angular convolution closure and its necessary dependence input.

Harmonic truncations and quadratures are diagnostics. The continuous
all-sector bounds and scope are in AngularConvolutionClosure.txt.
"""
from fractions import Fraction
import json
import math
from pathlib import Path

import numpy as np
from scipy.integrate import quad
from scipy.special import eval_chebyu, ive
import sympy as sp

from probe_yang_mills_diamond_resummation import haar_rule, log_z
from probe_yang_mills_four_colour_gap import lattice
from probe_yang_mills_linearized_blocking import qexp, qinv, qmul
from probe_yang_mills_two_colour_loops import sphere_design


def symbolic_checks():
    t = sp.symbols('t', positive=True)
    psi = sp.Function('psi')(t)
    h = sp.sin(t)*sp.exp(-psi/3)
    transformed = (-sp.diff(h, t, 2)-(sp.cot(t)+sp.diff(psi, t))*sp.diff(h, t)
                   +(1/sp.sin(t)**2-sp.diff(psi, t, 2))*h)/h
    target = 2-sp.Rational(2, 3)*sp.diff(psi, t, 2)+sp.Rational(2, 9)*sp.diff(psi, t)**2
    assert sp.simplify(sp.expand_trig(transformed-target)) == 0
    alpha = sp.pi/8
    normalization = (sp.integrate(2*t*sp.sin(t), (t, 0, alpha))
                     +sp.integrate((3*alpha-t)*sp.sin(t), (t, alpha, 3*alpha)))
    assert sp.simplify(normalization-4*sp.sin(alpha)**3) == 0
    x = sp.symbols('x', real=True)
    curvature = sp.diff(sp.log(3*alpha-sp.acos(x)), x, 2).subs(x, sp.sqrt(3)/2)
    expected = 96*(5*sp.sqrt(3)*sp.pi-24)/(25*sp.pi**2)
    assert sp.simplify(curvature-expected) == 0
    # pi>3 and sqrt(3)>5/3 imply the strictly positive numerator>1.
    assert sp.Rational(25, 9) < 3
    ell, j = sp.symbols('ell j', integer=True, nonnegative=True)
    character_sum = sp.summation((ell-2*j)**2, (j, 0, ell))
    assert sp.simplify(character_sum-ell*(ell+1)*(ell+2)/3) == 0
    return dict(angular_positive_comparison_verified=True,
                three_class_normalization_verified=True,
                trace_log_curvature_exact=str(expected),
                trace_log_curvature=float(expected),
                character_second_derivative_majorant_verified=True)


def characters_with_jets(theta, maximum):
    theta = np.asarray(theta)
    c, s = np.cos(theta), np.sin(theta)
    values = np.empty((maximum+1, len(theta)))
    first = np.zeros_like(values); second = np.zeros_like(values)
    values[0] = 1
    if maximum:
        values[1] = 2*c; first[1] = -2*s; second[1] = -2*c
    for ell in range(1, maximum):
        values[ell+1] = 2*c*values[ell]-values[ell-1]
        first[ell+1] = -2*s*values[ell]+2*c*first[ell]-first[ell-1]
        second[ell+1] = (-2*c*values[ell]-4*s*first[ell]
                         +2*c*second[ell]-second[ell-1])
    return values, first, second


def central_coefficients(log_density, maximum=128, order=1024):
    x, w = haar_rule(order)
    logarithm = log_density(x)
    probability = w*np.exp(logarithm-max(logarithm))
    probability /= math.fsum(probability)
    dimensions = np.arange(1, maximum+2)
    basis = np.array([eval_chebyu(ell, x) for ell in range(maximum+1)])
    coefficients = basis@probability/dimensions
    assert abs(coefficients[0]-1) < 2e-14
    coefficients[0] = 1.  # The normalization is analytically exact.
    return coefficients


def evaluate_convolution(theta, coefficients):
    jets = characters_with_jets(theta, len(coefficients)-1)
    amplitudes = np.arange(1, len(coefficients)+1)*coefficients
    return tuple(amplitudes@entry for entry in jets)


def angular_curvature(theta, value, first, second):
    return -1/np.sin(theta)**2+second/value-(first/value)**2


def three_factor_checks():
    b = math.cos(math.pi/8)
    theta = np.array([math.pi/6])
    limit = 96*(5*math.sqrt(3)*math.pi-24)/(25*math.pi**2)
    rows = []
    final_coefficients = None
    for concentration in [100., 1000., 10000.]:
        coeff = central_coefficients(lambda x: -concentration*(x-b)**2,
                                     maximum=384, order=2048)
        value, first, second = evaluate_convolution(theta, coeff**3)
        assert value[0] > 0
        log_angle_first = 1/np.tan(theta)+first/value
        log_angle_second = angular_curvature(theta, value, first, second)
        log_trace_second = (log_angle_second-log_angle_first/np.tan(theta))/np.sin(theta)**2
        rows.append(dict(concentration=concentration,
                         smooth_positive_Haar_density=True,
                         input_Haar_log_trace_second_derivative=-2*concentration,
                         product_trace_log_second_derivative=float(log_trace_second[0]),
                         limit_value=limit,
                         harmonic_cutoff=384, quadrature_order=2048,
                         diagnostic_is_not_an_interval_certificate=True))
        final_coefficients = coeff
    assert rows[-1]['product_trace_log_second_derivative'] > 0
    # A second cutoff verifies that the sign is not a tail/truncation artifact.
    v, d, dd = evaluate_convolution(theta, final_coefficients[:257]**3)
    phi1 = 1/np.tan(theta)+d/v
    phi2 = angular_curvature(theta, v, d, dd)
    shorter = float(((phi2-phi1/np.tan(theta))/np.sin(theta)**2)[0])
    assert abs(shorter-rows[-1]['product_trace_log_second_derivative']) < 2e-6
    return dict(cases=rows, final_two_cutoff_difference=abs(shorter-rows[-1]['product_trace_log_second_derivative']))


def angular_closure_checks():
    grid = np.linspace(.025, math.pi-.025, 501)
    profiles = [lambda x: 0*x, lambda x: .8*x, lambda x: -1.1*x,
                lambda x: 2.5*x, lambda x: -.4*x*x]
    coeff = [central_coefficients(profile, maximum=96) for profile in profiles]
    cases = []
    for indices in [[1, 2], [3, 3], [4, 4], [1, 2, 4], [3]*4, [4]*8, [0, 1, 2, 3, 4]]:
        product = np.prod([coeff[index] for index in indices], axis=0)
        value, first, second = evaluate_convolution(grid, product)
        assert np.min(value) > 0
        curvature = angular_curvature(grid, value, first, second)
        assert np.max(curvature) <= 2e-9
        cases.append(dict(factors=indices, maximum_angular_log_curvature=float(max(curvature)),
                          analytical_scalar_gap_lower=2, finite_harmonic_check=True))

    # Independent integration of the convex angle-polytope formula.
    beta, gamma = .8, -1.1
    zb, zg = math.exp(float(log_z(np.array(beta)))), math.exp(float(log_z(np.array(-gamma))))
    polytope_rows = []
    for theta in [.1, .4, 1., 2., 3.]:
        def inner(alpha):
            lower = abs(alpha-theta)
            upper = min(alpha+theta, 2*math.pi-alpha-theta)
            if upper <= lower:
                return 0.
            mass = (math.exp(gamma*math.cos(lower))-math.exp(gamma*math.cos(upper)))/(gamma*zg)
            return math.sin(alpha)*math.exp(beta*math.cos(alpha))*mass/zb/math.pi
        points = sorted(set([0., theta, math.pi-theta, math.pi]))
        direct = math.fsum(quad(inner, a, b, epsabs=2e-13, epsrel=2e-12)[0]
                           for a, b in zip(points[:-1], points[1:]))
        harmonic = math.sin(theta)*float(evaluate_convolution(np.array([theta]), coeff[1]*coeff[2])[0][0])
        error = abs(direct-harmonic)
        assert error < 2e-11
        polytope_rows.append(dict(theta=theta, direct_profile=direct, harmonic_profile=harmonic, error=error))
    return dict(repeated_cases=cases, angle_polytope_integrals=polytope_rows)


def wilson_entry_checks():
    grid = np.linspace(.025, math.pi-.025, 501)
    rows = []
    for beta in [.1, 1., 2.5, 4., 8., 16., 32., 128., 512.]:
        m = float(ive(2, beta)/ive(1, beta))
        m2 = float(ive(2, 2*beta)/ive(1, 2*beta))
        log_ratio = float(log_z(np.array(2*beta))-2*log_z(np.array(beta)))
        square_norm = math.exp(log_ratio)
        energy = (3*beta/2)*m2*square_norm
        constant = math.expm1(log_ratio)+energy/3
        # One extra step avoids rounding ambiguities in numerical ceil values.
        power = max(2, 3+math.ceil(math.log(2*constant)/(-math.log(m))))
        margin = math.exp((power-2)*math.log(m))*constant
        assert margin <= .5+2e-13
        maximum = 512
        ell = np.arange(maximum+1)
        dimensions = ell+1
        eigenvalues = ell*(ell+2)
        r = ive(dimensions, beta)/ive(1, beta)
        assert np.max(r[1:]) <= m+2e-14
        parseval = float(np.sum(dimensions**2*r*r))
        dirichlet = float(np.sum(dimensions**2*eigenvalues*r*r))
        norm_error = abs(parseval-square_norm)/square_norm
        energy_error = abs(dirichlet-energy)/max(1., energy)
        assert norm_error < 3e-11
        assert energy_error < 3e-11
        value, first, second = evaluate_convolution(grid, r**power)
        curvature = angular_curvature(grid, value, first, second)
        assert np.max(curvature) <= -.5+3e-10
        entry_at_one = beta <= 3*math.sqrt(3)/2
        if entry_at_one:
            original_curvature = -1/np.sin(grid)**2-beta*np.cos(grid)
            assert np.max(original_curvature) <= 2e-12
        rows.append(dict(beta=beta, sufficient_power=power, margin=margin,
                         already_in_class_at_power_one=entry_at_one,
                         maximum_output_angular_log_curvature=float(max(curvature)),
                         Parseval_relative_error=norm_error,
                         Dirichlet_relative_error=energy_error,
                         power_is_sufficient_not_minimal=True,
                         numerical_evaluation_of_analytical_formula=True))
    theta = math.acos(-1/math.sqrt(3))
    assert -1/math.sin(theta)**2-3*math.cos(theta) > 0
    return rows


def dependence_checks():
    c_lower = Fraction(8, 3)*Fraction(7, 22)**3
    e_lower = sum((Fraction(1, math.factorial(j)) for j in range(8)), Fraction(0))
    band_upper = Fraction(512, 1)/c_lower/e_lower**47
    joint_gap_upper = 2*Fraction(22, 7)**2*band_upper/(1-band_upper)
    assert 0 < band_upper < 1
    assert joint_gap_upper < Fraction(1, 10**12)
    x, w = haar_rule(2048)
    rows = []
    for coupling in [1., 4., 16., 32., 64.]:
        normalizer = math.fsum(w*np.exp(coupling*(x*x-1)))
        def weighted(value):
            return (2/math.pi)*math.sqrt(1-value*value)*math.exp(coupling*(value*value-1))
        band = quad(weighted, -.5, .5, epsabs=1e-100, epsrel=2e-12)[0]/normalizer
        inner_variance = quad(lambda v: weighted(v)*math.sin(math.pi*v)**2,
                              -.5, .5, epsabs=1e-100, epsrel=2e-12)[0]/normalizer
        variance = 1-band+inner_variance
        energy = quad(lambda v: weighted(v)*(1-v*v)*math.pi**2*math.cos(math.pi*v)**2,
                      -.5, .5, epsabs=1e-100, epsrel=2e-12)[0]/normalizer
        rayleigh = energy/variance
        bounded_perturbation_lower = 3*math.exp(-coupling)
        assert rayleigh >= bounded_perturbation_lower*(1-3e-11)
        analytic_band = (3*math.e*math.pi**3/8)*coupling**1.5*math.exp(-3*coupling/4)
        assert band <= analytic_band*(1+3e-11)
        assert variance >= 1-band-2e-14
        assert energy <= math.pi**2*band*(1+3e-12)
        rows.append(dict(coupling=coupling, actual_band_probability=band,
                         analytical_band_upper=analytic_band,
                         holonomy_test_Rayleigh=rayleigh,
                         joint_gauge_invariant_test_Rayleigh=2*rayleigh,
                         Haar_reference_bounded_perturbation_gap_lower=bounded_perturbation_lower,
                         both_one_factor_marginal_gaps=3,
                         model_is_not_identified_as_a_bare_Wilson_block=True))
    rng = np.random.default_rng(20261115381)
    design = sphere_design()
    marginal_errors, gauge_errors, metric_errors = [], [], []
    for _ in range(12):
        a, b, u, v = qexp(rng.normal(size=(4, 3)))
        transformed_u = qmul(qmul(a, u), qinv(b))
        transformed_v = qmul(qmul(a, v), qinv(b))
        original = qmul(u, qinv(v))[0]
        transformed = qmul(transformed_u, qinv(transformed_v))[0]
        gauge_errors.append(abs(original-transformed))
        # Multiplication of Haar U by fixed W preserves its entire law;
        # these cubatures independently check its first two coordinate moments.
        rotated = qmul(qinv(a), design)
        marginal_errors.append(float(np.max(abs(rotated.T@rotated/24-np.eye(4)/4))))
        marginal_errors.append(float(np.max(abs(np.mean(rotated, axis=0)))))
        inner = u@v
        product_energy = np.linalg.norm(v-inner*u)**2+np.linalg.norm(u-inner*v)**2
        metric_errors.append(abs(product_energy-2*(1-inner*inner)))
    assert max(gauge_errors) < 3e-14
    assert max(marginal_errors) < 3e-14
    assert max(metric_errors) < 3e-14
    return dict(exact_cap_lower_constant=str(c_lower), exact_e_lower=str(e_lower),
                rational_band_upper_at_64=float(band_upper),
                rational_joint_gap_upper_at_64=float(joint_gap_upper),
                rational_joint_gap_below_1e_minus12=True,
                maximum_Haar_marginal_moment_error=max(marginal_errors),
                maximum_endpoint_gauge_invariance_error=max(gauge_errors),
                maximum_product_metric_factor_error=max(metric_errors), cases=rows)


def tree_coordinate_checks():
    sides = (4, 4, 4, 4)
    sites, edges, faces, _ = lattice(sides)
    parent_edge = {}
    for x in sites:
        if any(x):
            axis = next(i for i, value in enumerate(x) if value)
            parent = list(x); parent[axis] -= 1
            parent_edge[x] = (tuple(parent), edges[tuple(parent), axis])
    tree = {e for _, e in parent_edge.values()}
    chords = sorted(set(range(len(edges)))-tree)
    assert len(tree) == len(sites)-1
    rng = np.random.default_rng(20261115382)
    rows = []

    def plaquette_values(field):
        local = field[faces]
        return qmul(qmul(qmul(local[:, 0], local[:, 1]), qinv(local[:, 2])), qinv(local[:, 3]))[:, 0]

    def observable_gradient(field, selected, weights, allowed):
        gradient = np.zeros((len(edges), 3))
        imaginary_basis = np.eye(4)[1:]
        for p, weight in zip(selected, weights):
            for slot, e in enumerate(faces[p]):
                if int(e) not in allowed:
                    continue
                for axis, imaginary in enumerate(imaginary_basis):
                    factors = [field[v].copy() for v in faces[p]]
                    factors[slot] = qmul(imaginary, field[e])
                    factors[2], factors[3] = qinv(factors[2]), qinv(factors[3])
                    derivative = qmul(qmul(qmul(factors[0], factors[1]), factors[2]), factors[3])[0]
                    gradient[e, axis] += weight*derivative
        return gradient

    for trial in range(3):
        field = qexp(rng.normal(size=(len(edges), 3)))
        transport = {(0, 0, 0, 0):np.array([1., 0., 0., 0.])}
        for x in sorted(sites, key=sum):
            if any(x):
                parent, e = parent_edge[x]
                transport[x] = qmul(transport[parent], field[e])
        fixed = np.empty_like(field)
        for (x, axis), e in edges.items():
            target = list(x); target[axis] = (target[axis]+1) % sides[axis]
            fixed[e] = qmul(qmul(transport[x], field[e]), qinv(transport[tuple(target)]))
        tree_error = float(np.max(abs(fixed[sorted(tree)]-np.array([1., 0., 0., 0.]))))
        action_error = float(np.max(abs(plaquette_values(field)-plaquette_values(fixed))))
        assert tree_error < 3e-14 and action_error < 3e-14
        selected = rng.choice(len(faces), size=12, replace=False)
        weights = rng.normal(size=len(selected))
        original_gradient = observable_gradient(field, selected, weights, set(range(len(edges))))
        chord_gradient = observable_gradient(fixed, selected, weights, set(chords))
        frame_errors = []
        for (x, _), e in edges.items():
            if e not in tree:
                pure = np.concatenate(([0.], chord_gradient[e]))
                original_frame = qmul(qmul(qinv(transport[x]), pure), transport[x])[1:]
                frame_errors.append(float(np.max(abs(original_gradient[e]-original_frame))))
        assert max(frame_errors) < 8e-14
        original_energy = float(np.sum(original_gradient**2))
        chord_energy = float(np.sum(chord_gradient**2))
        retained_original_energy = float(np.sum(original_gradient[chords]**2))
        assert abs(chord_energy-retained_original_energy) < 3e-12
        assert original_energy >= chord_energy-3e-12
        rows.append(dict(trial=trial, tree_identity_error=tree_error,
                         every_plaquette_trace_error=action_error,
                         maximum_chord_gradient_isometry_error=max(frame_errors),
                         original_observable_Dirichlet_density=original_energy,
                         chord_observable_Dirichlet_density=chord_energy,
                         chord_energy_identity_error=abs(chord_energy-retained_original_energy)))
    occurrences = np.bincount(faces.ravel(), minlength=len(edges))
    assert np.all(occurrences[chords] == 6)
    chord_counts = np.array([sum(int(e) not in tree for e in face) for face in faces])
    assert np.min(chord_counts) >= 1 and np.max(chord_counts) <= 4
    return dict(sides=sides, original_links=len(edges), tree_links=len(tree),
                chord_variables=len(chords), all_original_plaquettes=len(faces),
                exact_Haar_change_of_variables_proved_analytically=True,
                local_oscillation_coarse_bound='12 beta',
                off_diagonal_Hessian_coarse_bound='18 beta', cases=rows)


def main():
    result = dict(status='PASS', physical_mass_gap_proved=False,
                  full_four_dimensional_dependence_controlled=False,
                  auxiliary_gap_window_extended=False,
                  independent_angular_convolution_closure_proved=True,
                  symbolic=symbolic_checks(), three_factor_failure=three_factor_checks(),
                  angular_closure=angular_closure_checks(), Wilson_entry=wilson_entry_checks(),
                  dependence=dependence_checks(), actual_tree_coordinates=tree_coordinate_checks())
    destination = Path(__file__).resolve().parents[1]/'tmp/ym-angular-closure-diagnostic.json'
    destination.write_text(json.dumps(result, indent=2)+'\n')
    print(json.dumps(dict(status='PASS', diagnostic=str(destination),
                         smooth_three_factor_tests=len(result['three_factor_failure']['cases']),
                         repeated_angular_tests=len(result['angular_closure']['repeated_cases']),
                         Wilson_entry_cases=len(result['Wilson_entry']),
                         independent_convolution_gap_lower=2,
                         actual_Wilson_chord_variables=result['actual_tree_coordinates']['chord_variables'],
                         correlated_Haar_example_joint_gap_upper=result['dependence']['rational_joint_gap_upper_at_64'],
                         physical_mass_gap_proved=False), indent=2))


if __name__ == '__main__':
    main()
