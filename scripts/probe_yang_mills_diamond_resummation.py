#!/usr/bin/env python3
"""Check an actual absolute-polymer obstruction and its strip resummation.

The all-coupling transfer bound is for the selected diamond-strip model,
not for the full Wilson conditional law or the physical Hamiltonian.
"""
import collections
from fractions import Fraction
import itertools
import json
import math
from pathlib import Path

import numpy as np
from scipy.optimize import brentq
from scipy.special import eval_chebyu, ive
import sympy as sp

from probe_yang_mills_four_colour_gap import lattice
from probe_yang_mills_linearized_blocking import qexp, qinv, qmul
from probe_yang_mills_two_colour_loops import bond_jets, matrix_product_jets


def diamond_geometry(sides):
    _, edges, faces, colors = lattice(sides)
    length = sides[0]
    endpoints = np.array([[int(e) for e in face if colors[e] < 2] for face in faces])
    bonds = {tuple(sorted(map(int, pair))): index for index, pair in enumerate(endpoints)}
    assert len(bonds) == len(faces)
    backbone, alternatives = [], []
    selected = set()
    for x in range(length):
        j = edges[(x, 1, 0, 0), 0]
        nxt = edges[((x+1) % length, 1, 0, 0), 0]
        axis = 3 if x % 2 == 0 else 2
        base = [(x+1) % length, 1, 0, 0]
        positive = edges[tuple(base), axis]
        base[axis] = (base[axis]-1) % sides[axis]
        negative = edges[tuple(base), axis]
        assert colors[j] == colors[nxt] == 1
        assert colors[positive] == colors[negative] == 0
        backbone.append(j)
        alternatives.append((positive, negative))
        for k in [positive, negative]:
            for u in [j, nxt]:
                selected.add(bonds[tuple(sorted((u, k)))])
    strip = set(backbone) | {v for pair in alternatives for v in pair}
    assert len(strip) == 3*length and len(selected) == 4*length
    inside = np.array([[int(a in strip), int(b in strip)] for a, b in endpoints]).sum(axis=1)
    assert set(np.flatnonzero(inside == 2)) == selected
    assert int(np.sum(inside == 1)) == 10*length
    degree = collections.Counter(int(e) for pair in endpoints for e in pair)
    assert all(degree[v] == 6 for v in strip)
    marked_link = edges[(0, 1, 0, 1), 0]
    assert colors[marked_link] >= 2
    marked_faces = [p for p in selected if marked_link in faces[p]]
    assert marked_faces == [bonds[tuple(sorted((backbone[0], alternatives[0][0])))]]
    cycles = set()
    differentiated_cycles = 0
    for signs in itertools.product([0, 1], repeat=length):
        cycle = [v for x in range(length) for v in [backbone[x], alternatives[x][signs[x]]]]
        assert len(set(cycle)) == 2*length
        for a, b in zip(cycle, cycle[1:]+cycle[:1]):
            assert tuple(sorted((a, b))) in bonds
        key = frozenset(cycle)
        assert key not in cycles
        cycles.add(key)
        differentiated_cycles += signs[0] == 0
    assert len(cycles) == 2**length
    assert differentiated_cycles == 2**(length-1)

    # Quaternion extraction independently verifies the flat transport frame
    # on the actual plaquettes selected by this geometry.
    indices = sorted(selected)
    field = np.zeros((len(edges), 4)); field[:, 0] = 1
    matrices = bond_jets(field, np.zeros((len(edges), 3)), faces[indices], colors)[0]
    frames = {}
    for (x, mu), e in edges.items():
        if e in strip:
            eta = (x[0]+x[3]+(x[0]+x[1])*(x[2]+x[3])) % 2
            frames[e] = np.diag([1., -1., -1., -1.]) if eta else np.eye(4)
    for row, face_index in enumerate(indices):
        a, b = map(int, endpoints[face_index])
        assert np.max(abs(matrices[row]-frames[a]@frames[b])) == 0
    tangent = np.zeros((len(edges), 3)); tangent[marked_link, 0] = 1
    parts = bond_jets(field, tangent, faces[indices], colors)
    by_id = {face_id: row for row, face_id in enumerate(indices)}
    hessian_errors = []
    for signs in [(0,)*length, (1,)*length, tuple(x % 2 for x in range(length)),
                  tuple((x+1) % 2 for x in range(length))]:
        cycle = [v for x in range(length) for v in [backbone[x], alternatives[x][signs[x]]]]
        value = (np.eye(4), np.zeros((4, 4)), np.zeros((4, 4)))
        for a, b in zip(cycle, cycle[1:]+cycle[:1]):
            row = by_id[bonds[tuple(sorted((a, b)))]]
            local = [p[row] for p in parts]
            if colors[a] == 1:
                local = [p.T for p in local]
            value = matrix_product_jets(value, local)
        assert np.trace(value[0]) == 4 and np.trace(value[1]) == 0
        expected = -4 if signs[0] == 0 else 0
        error = abs(float(np.trace(value[2]))-expected)
        hessian_errors.append(error)
        assert error < 1e-14
    return dict(sides=sides, strip_vertices=3*length, selected_bonds=len(selected),
                cycles_enumerated=len(cycles), cycle_length=2*length,
                cycles_with_marked_retained_link=differentiated_cycles,
                maximum_cycle_character_Hessian_error=max(hessian_errors),
                additional_internal_bonds=0, omitted_boundary_bonds=10*length,
                actual_flat_quaternion_frames_verified=True)


def bessel_certificate():
    def term(nu, j):
        return Fraction(5, 2)**(2*j+nu)/math.factorial(j)/math.factorial(j+nu)
    s1 = sum((term(1, j) for j in range(13)), Fraction(0))
    s2 = sum((term(2, j) for j in range(13)), Fraction(0))
    u1 = s1+term(1, 13)/(1-Fraction(25, 4*14*15))
    margin = 7*s2-5*u1
    assert margin > 0
    lower = s2/u1
    assert lower > Fraction(5, 7)
    assert 2*lower**2 > Fraction(50, 49) > 1
    return dict(beta=5, retained_terms=13, exact_rational_inequality='7 S2 > 5 U1',
                strict_margin_numerator=str(margin.numerator),
                strict_margin_denominator=str(margin.denominator),
                mass_ratio_lower=float(lower), comparison='5/7',
                rigorous_growth_base_lower='50/49')


def mean(beta):
    return float(ive(2, beta)/ive(1, beta)) if beta else 0.


def cycle_growth():
    threshold = brentq(lambda beta: 2*mean(beta)**2-1, 4, 6, xtol=1e-13)
    rows = []
    for beta in [.32, 1., 3., 5., 6., 8.]:
        base = 2*mean(beta)**2
        for length in [8, 32, 128, 512]:
            logarithm = math.log10(4)+length*math.log10(base)
            rows.append(dict(beta=beta, direction0_side=length,
                             cycle_count_exact=f'2^{length}',
                             fundamental_growth_base=base,
                             log10_pinned_cycle_sum_lower=logarithm,
                             formula_evaluation_only=True))
    return dict(threshold_numerical=threshold, threshold_exact='2 [I2(beta)/I1(beta)]^2 = 1',
                threshold_used_as_rigorous_certificate=False, samples=rows)


def haar_rule(order=256):
    angles = np.pi*np.arange(1, order+1)/(order+1)
    return np.cos(angles), 2*np.sin(angles)**2/(order+1)


def log_z(k):
    k = np.asarray(k, dtype=float)
    result = np.zeros_like(k)
    positive = k > 1e-8
    result[positive] = np.log(2*ive(1, k[positive])/k[positive])+k[positive]
    result[~positive] = k[~positive]**2/8-k[~positive]**4/384
    return result


def normalized_transfer(beta, channels=2, maximum_degree=12):
    t, weights = haar_rule()
    argument = beta*np.sqrt(2+2*t)
    shift = channels*float(log_z(np.array(2*beta)))
    scaled = np.exp(channels*log_z(argument)-shift)
    mass = math.fsum(weights*scaled)
    eigenvalues = [math.fsum(weights*scaled*eval_chebyu(ell, t))/((ell+1)*mass)
                   for ell in range(maximum_degree+1)]
    assert abs(eigenvalues[0]-1) < 1e-14
    assert all(-3e-14 <= v <= eigenvalues[1]+3e-14 for v in eigenvalues[1:])
    gap = 1-eigenvalues[1]
    bound = 3/(3+channels*beta)
    assert gap >= bound-3e-14
    local_mean = np.divide(ive(2, argument), ive(1, argument),
                           out=np.zeros_like(argument), where=argument > 0)
    derivative = math.fsum(weights*scaled*channels*np.sqrt(2+2*t)*local_mean)/mass
    order_mean = beta*derivative/2
    assert order_mean <= channels*beta+1e-12
    return dict(beta=beta, channels=channels, log_normalizer=shift+math.log(mass),
                lambda1=eigenvalues[1], checked_eigenvalues=eigenvalues,
                transfer_gap=gap, proved_gap_lower=bound,
                mean_monomial_order=order_mean,
                mean_order_upper=channels*beta,
                full_conditional_law=False)


def gamma(k, ell):
    if ell > k:
        return Fraction(0)
    result = Fraction(1)
    for j in range(ell):
        result *= Fraction(k-j, k+3+j)
    return result


def monomial_checks():
    t, weights = haar_rule(64)
    errors = []
    for k in range(13):
        density = (1+t)**k
        mass = math.fsum(weights*density)
        for ell in range(13):
            value = math.fsum(weights*density*eval_chebyu(ell, t))/((ell+1)*mass)
            exact = gamma(k, ell)
            errors.append(abs(value-float(exact)))
            assert errors[-1] < 3e-14
            if ell:
                assert 0 <= exact <= gamma(k, 1)
    x = sp.symbols('x', real=True)
    for ell in range(7):
        rodrigues = ((-1)**ell*(ell+1)/(2**ell*sp.rf(sp.Rational(3, 2), ell))
                     *sp.diff((1-x*x)**(ell+sp.Rational(1, 2)), x, ell)/sp.sqrt(1-x*x))
        assert sp.simplify(rodrigues-sp.chebyshevu(ell, x)) == 0
    return dict(monomial_pairs=len(errors), maximum_quadrature_error=max(errors),
                Rodrigues_degrees_checked=7, comparison_for_all_degrees_proved_in_note=True)


def normalizer_series(beta, cutoff=128):
    # Vandermonde summation of a_k Z_k gives this positive-term recurrence.
    def ratio(k):
        return beta*beta*(2*k+3)**2/((k+1)*(k+2)*(k+3)**2)
    terms = [1.]
    log_term = 0.
    for k in range(cutoff):
        terms.append(terms[-1]*ratio(k))
        log_term += math.log(ratio(k))
    next_term = terms[-1]*ratio(cutoff)
    next_ratio = ratio(cutoff+1)
    assert next_ratio < 1
    tail = next_term/(1-next_ratio)
    total = math.fsum(terms)
    log_relative_tail = log_term+math.log(ratio(cutoff))-math.log1p(-next_ratio)-math.log(total)
    first = math.fsum(k*t for k, t in enumerate(terms))/total
    eigen = [math.fsum(t*float(gamma(k, ell)) for k, t in enumerate(terms))/total
             for ell in range(1, 7)]
    direct = normalized_transfer(beta, maximum_degree=6)
    log_error = abs(math.log(total)-direct['log_normalizer'])
    eigen_error = max(abs(a-b) for a, b in zip(eigen, direct['checked_eigenvalues'][1:]))
    assert log_error < 2e-12 and eigen_error < 3e-13
    assert abs(first-direct['mean_monomial_order']) < 3e-11
    return dict(beta=beta, terms=cutoff+1,
                omitted_normalizer_tail_relative_upper=tail/total if tail else None,
                omitted_tail_log10_relative_upper=log_relative_tail/math.log(10),
                floating_tail_underflow=tail == 0,
                logarithmic_normalizer_error=log_error, harmonic_mixture_error=eigen_error,
                mean_order=first, Jensen_gap_lower=3/(3+first),
                degree1_gap=1-eigen[0], global_polynomial_lower=3/(3+2*beta))


def positive_series_checks():
    k, b = sp.symbols('k b', positive=True)
    ratio = b*b*(2*k+3)**2/((k+1)*(k+2)*(k+3)**2)
    difference = sp.factor(ratio-ratio.subs(k, k+1))
    numerator, denominator = sp.fraction(difference)
    assert all(v > 0 for v in sp.Poly(numerator/b**2, k).all_coeffs())
    assert denominator.subs(k, 0) > 0
    for integer in range(13):
        convolution = sum((Fraction(1, math.factorial(j)*math.factorial(j+1)
                                    *math.factorial(integer-j)*math.factorial(integer-j+1))
                           for j in range(integer+1)), Fraction(0))
        closed = Fraction(math.factorial(2*integer+2), math.factorial(integer)*math.factorial(integer+2)
                          *math.factorial(integer+1)**2)
        assert convolution == closed
    return dict(ratio_difference=str(difference), positive_coefficients_verified=True,
                Vandermonde_coefficients_checked=13,
                cases=[normalizer_series(beta) for beta in [.32, 1., 5., 6., 16., 32.]])


def conditioned_strip_checks():
    length = 6
    _, edges, faces, colors = lattice((length, 4, 4, 4))
    backbone, alternatives = [], []
    for x in range(length):
        backbone.append(edges[(x, 1, 0, 0), 0])
        axis = 3 if x % 2 == 0 else 2
        base = [(x+1) % length, 1, 0, 0]
        plus = edges[tuple(base), axis]
        base[axis] = 3
        alternatives.append((plus, edges[tuple(base), axis]))
    strip = set(backbone) | {e for pair in alternatives for e in pair}
    endpoints = np.array([[int(e) for e in face if colors[e] < 2] for face in faces])
    active = [i for i, pair in enumerate(endpoints) if any(int(e) in strip for e in pair)]
    assert len(active) == 14*length
    rng = np.random.default_rng(20261115183)
    field = qexp(.8*rng.normal(size=(len(edges), 3)))
    matrices = bond_jets(field, np.zeros((len(edges), 3)), faces[active], colors)[0]
    fields = {e: np.zeros(4) for e in strip}
    matrix_by_pair = {}
    internal_action = 0.
    for matrix, face_id in zip(matrices, active):
        # bond_jets always orders colour0,colour1, independently of face slots.
        a = next(int(e) for e in faces[face_id] if colors[e] == 0)
        b = next(int(e) for e in faces[face_id] if colors[e] == 1)
        if a in strip and b in strip:
            matrix_by_pair[a, b] = matrix
            internal_action += field[a]@matrix@field[b]
        elif a in strip:
            fields[a] += matrix@field[b]
        else:
            fields[b] += matrix.T@field[a]
    reconstructed = internal_action+math.fsum(fields[e]@field[e] for e in strip)
    local = field[faces[active]]
    plaquettes = qmul(qmul(qmul(local[:, 0], local[:, 1]), qinv(local[:, 2])), qinv(local[:, 3]))
    action_error = abs(reconstructed-math.fsum(plaquettes[:, 0]))
    assert action_error < 5e-13
    assert max(np.linalg.norm(fields[e]) for e in backbone) <= 2+1e-14
    assert max(np.linalg.norm(fields[e]) for pair in alternatives for e in pair) <= 4+1e-14
    points = qexp(rng.normal(size=(24, 3)))
    rows = []
    for beta in [.1, .32, 1., 4.]:
        kernels = []
        observed_log_lower, observed_log_upper = math.inf, -math.inf
        for x in range(length):
            a, b = backbone[x], backbone[(x+1) % length]
            logarithm = beta*((points@fields[a])[:, None]+(points@fields[b])[None, :])/2
            for k in alternatives[x]:
                first = points@matrix_by_pair[k, a].T
                second = points@matrix_by_pair[k, b].T
                argument = beta*np.linalg.norm(first[:, None, :]+second[None, :, :]+fields[k], axis=2)
                logarithm += log_z(argument)
            assert np.min(logarithm) >= -2*beta-1e-13
            assert np.max(logarithm) <= 14*beta+1e-13
            observed_log_lower = min(observed_log_lower, float(np.min(logarithm)))
            observed_log_upper = max(observed_log_upper, float(np.max(logarithm)))
            kernels.append(np.exp(logarithm))
        message = np.exp(beta*rng.normal(size=len(points)))
        transitions = []
        epsilons = []
        for matrix in reversed(kernels):
            nu = message/math.fsum(message)
            denominator = matrix@message
            transition = matrix*message[None, :]/denominator[:, None]
            actual_epsilon = float(np.min(matrix)/np.max(matrix))
            ratio = np.min(transition/nu[None, :])
            assert ratio >= actual_epsilon*(1-2e-13)
            assert ratio >= math.exp(-16*beta)*(1-2e-13)
            transitions.append(transition)
            epsilons.append(actual_epsilon)
            message = denominator/max(denominator)
        product = np.eye(len(points))
        for transition in reversed(transitions):
            product = product@transition
        tv = max(.5*np.sum(abs(row-other)) for row in product for other in product)
        upper = math.prod(1-epsilon for epsilon in epsilons)
        assert tv <= upper+2e-13
        rows.append(dict(beta=beta, actual_conditional_exterior='random fixed original links',
                         cells=length, sampled_endpoint_states=len(points),
                         minimum_log_kernel=observed_log_lower,
                         maximum_log_kernel=observed_log_upper,
                         proved_common_minorization=math.exp(-16*beta),
                         finite_state_segment_TV=tv, finite_state_contraction_upper=upper,
                         finite_state_check_is_not_continuous_proof=True))
    return dict(active_actual_plaquettes=len(active), reconstruction_error=action_error,
                fields_include_all_omitted_bonds=True, cases=rows)


def main():
    result = dict(status='PASS', physical_mass_gap_proved=False,
                  full_conditional_all_coupling_gap_proved=False,
                  original_absolute_polymer_uniformity_obstructed=True,
                  obstruction_is_method_specific=True,
                  geometry=[diamond_geometry((length, 4, 4, 4)) for length in [4, 6, 8, 12]],
                  rational_certificate=bessel_certificate(), growth=cycle_growth(),
                  monomials=monomial_checks(), positive_series=positive_series_checks(),
                  conditioned_strip=conditioned_strip_checks(),
                  transfer=[normalized_transfer(beta, channels) for channels in [1, 2, 3]
                            for beta in [0., .32, 1., 5., 6., 16., 32.]])
    destination = Path(__file__).resolve().parents[1]/'tmp/ym-diamond-resummation-diagnostic.json'
    destination.write_text(json.dumps(result, indent=2)+'\n')
    print(json.dumps(dict(status='PASS', diagnostic=str(destination),
                         numerical_cycle_threshold=result['growth']['threshold_numerical'],
                         rational_failure_certificate_beta=5,
                         geometry_cases=len(result['geometry']),
                         exact_cycle_families_checked=sum(x['cycles_enumerated'] for x in result['geometry']),
                         transfer_cases=len(result['transfer']),
                         resummed_strip_gap_lower='3/(3+2beta)',
                         physical_mass_gap_proved=False), indent=2))


if __name__ == '__main__':
    main()
