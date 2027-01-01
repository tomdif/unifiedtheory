#!/usr/bin/env python3
"""Check force-weighted control of the actual conditional star barrier.

No hypothetical low eigenstate is sampled. The universal moment/form
proof and inverse-gap comparison are in WeightedStarBarrierControl.txt.
"""
from fractions import Fraction
import itertools
import json
import math
from pathlib import Path

import mpmath as mp
import numpy as np
from scipy.integrate import quad
from scipy.special import ive
import sympy as sp

from probe_yang_mills_action_lyapunov import action_data
from probe_yang_mills_diamond_resummation import log_z
from probe_yang_mills_energy_generator import edge_word, gradients, word_value
from probe_yang_mills_four_colour_gap import lattice
from probe_yang_mills_linearized_blocking import qexp, qinv, qmul
from probe_yang_mills_staple_gap import plaquette_jet

DELTA = Fraction(1, 256)
R_LOWER = Fraction(127, 32)
TAIL_RATE = R_LOWER**2/8


def symbolic_checks():
    t, a = sp.symbols('t a', positive=True)
    log_g = -sp.log(1-216*t*t)/2+a/sp.sqrt(216)*sp.atanh(sp.sqrt(216)*t)
    assert sp.simplify(sp.diff(log_g, t)-(a+216*t)/(1-216*t*t)) == 0
    u = sp.symbols('u', nonnegative=True)
    y = u*u-1
    loss = sp.sqrt(2)+y/sp.sqrt(2)-sp.sqrt(2)*u
    assert sp.simplify(loss-y*y/(sp.sqrt(2)*(1+u)**2)) == 0
    assert 4-40*DELTA**2 > R_LOWER
    assert TAIL_RATE == Fraction(16129, 8192)
    margin = TAIL_RATE-120*DELTA-Fraction(3, 4)
    assert margin == Fraction(6145, 8192) > Fraction(3, 4)
    coefficient = 3*R_LOWER**2/4
    at_four = 2-42*4+coefficient*16
    assert at_four > 2 and -42+8*coefficient > 0
    # Exact arithmetic certificate for C_4096<2^-2941.
    assert 12**3 < 2**11 and 3**4 < 2**7
    assert 1+4096**2//4 < 2**23 and 1+2*4096 < 2**14
    assert 11+7+23+63 == 104
    assert 3**16 < 2**26 and 105+26-3072 == -2941
    return dict(generating_function_differential_identity=True,
                tangent_loss_identity=True, robust_force_lower=str(R_LOWER),
                tail_rate=str(TAIL_RATE), cost_rate_margin=str(margin),
                local_form_coefficient_at_beta4=str(at_four),
                beta4096_weighted_inverse_gap_bound='strictly below 2^-2941',
                floating_underflow_not_used_as_zero=True)


def log_g(a, t):
    z = math.sqrt(216)*t
    return -.5*math.log1p(-z*z)+a/math.sqrt(216)*math.atanh(z)


def generating_function_checks():
    mp.mp.dps = 70
    rows = []
    for a in [36, 108, 168, 240]:
        coefficients = [Fraction(1), Fraction(a)]
        for p in range(1, 200):
            coefficients.append((a*coefficients[-1]+216*p*coefficients[-2])/(p+1))
        assert all(c > 0 for c in coefficients)
        for t in [Fraction(1, 100), Fraction(1, 24), Fraction(3, 50)]:
            partial = sum(c*t**p for p, c in enumerate(coefficients))
            mt = mp.mpf(t.numerator)/t.denominator
            exact = mp.exp(-mp.log(1-216*mt*mt)/2
                           +a/mp.sqrt(216)*mp.atanh(mp.sqrt(216)*mt))
            calculated = mp.mpf(partial.numerator)/partial.denominator
            ratio = calculated/exact
            assert ratio <= 1+mp.mpf('1e-60')
            if t <= Fraction(1, 24):
                assert 1-ratio < mp.mpf('1e-24')
            rows.append(dict(a=a, t=str(t), partial_series_terms=len(coefficients),
                             partial_over_closed_form=float(ratio),
                             log_bound=float(mp.log(exact))))
        assert log_g(a, 1/24) <= math.log(2)+a/15
    return rows


def star_geometry(sides, base=(0, 0, 0, 0), mu=0):
    sites, edges, faces, _ = lattice(sides)
    axes = [j for j in range(4) if j != mu]
    def at(offsets):
        return tuple((base[j]+offsets.get(j, 0)) % sides[j] for j in range(4))
    free = [edges[at({}), mu]]+[edges[at({j: 1}), mu] for j in axes]
    anchors = [edges[at({j: 2}), mu] for j in axes]
    counts = np.isin(faces, free).sum(axis=1)
    active = np.flatnonzero(counts > 0)
    boundary = set(map(int, faces[active].ravel()))-set(free)
    incidence = [np.flatnonzero(np.any(faces == l, axis=1)) for l in anchors]
    supports = [set(map(int, faces[ii].ravel())) for ii in incidence]
    extended = (boundary|set.union(*supports))-set(free)
    fixed_faces = [[p for p in ii if counts[p] == 0] for ii in incidence]
    assert len(boundary) == 57 and len(extended) == 102
    assert np.sum(counts == 2) == 3 and np.sum(counts == 1) == 18
    assert sum(4-counts[p] for p in active) == 60
    assert all(len(s) == 19 for s in supports)
    assert all(not (supports[i]&supports[j]) for i in range(3) for j in range(i+1, 3))
    assert all(len(ii) == 5 for ii in fixed_faces)
    assert all(set(map(int, faces[ii].ravel())) <= extended for ii in fixed_faces)
    return dict(sides=sides, sites=sites, edges=edges, faces=faces, axes=axes,
                mu=mu, base=base, at=at, free=np.array(free), anchors=np.array(anchors),
                active=active, boundary=boundary, extended=sorted(extended),
                incidence=incidence, supports=supports, fixed_faces=fixed_faces)


def reference_field(g, beta):
    field = np.zeros((len(g['edges']), 4)); field[:, 0] = 1
    axes, at, edges, mu = g['axes'], g['at'], g['edges'], g['mu']
    for j, k in itertools.combinations(axes, 2):
        field[edges[at({j: 1, k: 1}), mu]] = [1., 0., 0., 0.]
    for j, k in itertools.permutations(axes, 2):
        field[edges[at({j: 1, k: -1}), mu]] = [-1., 0., 0., 0.]
    for color, j in enumerate(axes, 1):
        field[edges[at({j: 2}), mu]] = np.eye(4)[color]
    kappa = math.sqrt(2)*beta
    c = float(ive(2, kappa)/ive(1, kappa)/math.sqrt(2))
    target = np.array([0., -c, -c, -c])
    plane1 = np.array([1., 0., 0., 0.])
    plane2 = np.array([0., 1., -1., 0.])/math.sqrt(2)
    radius = math.sqrt(1-float(target@target)/9)
    for index, j in enumerate(axes):
        field[edges[at({j: -1}), mu]] = target/3+radius*(
            math.cos(2*math.pi*index/3)*plane1+math.sin(2*math.pi*index/3)*plane2)
    return field


def random_units(rng, count):
    q = rng.normal(size=(count, 4))
    return q/np.linalg.norm(q, axis=1)[:, None]


def geometry_and_force_checks():
    rng = np.random.default_rng(202611150612)
    geometries = [star_geometry((6, 6, 6, 6)),
                  star_geometry((6, 6, 6, 6), (1, 2, 0, 1), 1),
                  star_geometry((6, 8, 6, 6), (2, 7, 4, 1), 3)]
    rows = []
    for g in geometries:
        faces, free, anchors = g['faces'], g['free'], g['anchors']
        for beta in [4., 64., 4096.]:
            for trial in range(3):
                ref = reference_field(g, beta)
                q = random_units(rng, 4)
                if trial == 0:
                    q[1:] = np.array([-1., 0., 0., 0.])  # Attains force4 exactly.
                ref[free] = q
                # Remaining exterior can be arbitrary: it is outside D_B.
                remaining = sorted(set(range(len(ref)))-set(g['extended'])-set(free))
                ref[remaining] = random_units(rng, len(remaining))
                hol, _, f = gradients(ref, faces)
                expected = np.array([qmul(np.eye(4)[j], qinv(np.array([5., 0., 0., 0.])+q[j]))[1:]
                                     for j in range(1, 4)])
                exact_error = float(np.max(abs(f[anchors]-expected)))
                assert exact_error < 3e-14
                assert np.min(np.linalg.norm(f[anchors], axis=1)) >= 4-2e-14
                fixed_error = 0.
                for color, (anchor, ids) in enumerate(zip(anchors, g['fixed_faces']), 1):
                    for p in ids:
                        h = word_value(ref, edge_word(faces[p], anchor, 1))
                        fixed_error = max(fixed_error, float(np.max(abs(h-np.eye(4)[color]))))
                assert fixed_error < 3e-14
                perturbed = ref.copy()
                velocities = rng.normal(size=(len(g['extended']), 3))
                velocities /= np.linalg.norm(velocities, axis=1)[:, None]
                velocities *= .95*float(DELTA)
                perturbed[g['extended']] = qmul(qexp(velocities), ref[g['extended']])
                phol, _, pf = gradients(perturbed, faces)
                chord = float(np.max(np.linalg.norm(perturbed[g['extended']]-ref[g['extended']], axis=1)))
                assert chord <= float(DELTA)
                robust_lower = 4-40*float(DELTA)**2
                assert np.min(np.linalg.norm(pf[anchors], axis=1)) >= robust_lower-3e-13
                difference = float(np.sum(phol[g['active'], 0]-hol[g['active'], 0]))
                assert abs(difference) <= 60*float(DELTA)+2e-13
                # Gauge copies preserve all three force norms. The known inverse
                # gauge witnesses membership in the same exterior neighborhood.
                gauges = random_units(rng, len(g['sites']))
                lookup = {x: i for i, x in enumerate(g['sites'])}
                targets = np.empty(len(ref), dtype=int)
                for (x, mu), e in g['edges'].items():
                    y = list(x); y[mu] = (y[mu]+1) % g['sides'][mu]
                    targets[e] = lookup[tuple(y)]
                gauged = qmul(qmul(np.repeat(gauges, 4, axis=0), perturbed), qinv(gauges[targets]))
                gf = gradients(gauged, faces)[2]
                gauge_error = float(np.max(abs(np.linalg.norm(gf[anchors], axis=1)
                                               -np.linalg.norm(pf[anchors], axis=1))))
                assert gauge_error < 5e-13
                rows.append(dict(sides=g['sides'], mu=g['mu'], beta=beta, trial=trial,
                                 reference_force_identity_error=exact_error,
                                 fixed_anchor_holonomy_error=fixed_error,
                                 perturbed_minimum_force=float(np.min(np.linalg.norm(pf[anchors], axis=1))),
                                 exterior_chord_radius=chord,
                                 complete_conditional_action_difference=difference,
                                 gauge_force_norm_error=gauge_error))
    # Covering by all oriented translated stars: every link occurs four times.
    g = geometries[0]
    counts = np.zeros(len(g['edges']), dtype=int)
    for x in g['sites']:
        for mu in range(4):
            counts[g['edges'][x, mu]] += 1
            for nu in range(4):
                if nu != mu:
                    y = list(x); y[nu] = (y[nu]+1) % g['sides'][nu]
                    counts[g['edges'][tuple(y), mu]] += 1
    assert np.all(counts == 4)
    return dict(cases=rows, boundary_links=57, extended_boundary_links=102,
                exterior_factor_occurrences=60, pairwise_force_supports_disjoint=True,
                block_covering_multiplicity=4)


def selected_form_checks():
    rng = np.random.default_rng(202611150613)
    g = star_geometry((6, 6, 6, 6))
    alternatives = [g,
                    star_geometry((6, 6, 6, 6), (1, 1, 0, 0), 0),
                    star_geometry((6, 6, 6, 6), (0, 2, 1, 0), 2)]
    faces = g['faces']; count = len(g['edges'])
    rows = []
    for width in [.03, .4, 2.]:
        field = qexp(width*rng.normal(size=(count, 3)))
        hol, _, force = gradients(field, faces)
        diagonal = np.zeros(count)
        np.add.at(diagonal, faces.ravel(), np.repeat(hol[:, 0], 4))
        choice = rng.integers(len(alternatives), size=count)
        selected = np.array([alternatives[i]['anchors'] for i in choice])
        extras = np.sum(diagonal[selected]*(selected != np.arange(count)[:, None]), axis=1)
        tangent = rng.normal(size=(count, 3)); tangent /= np.linalg.norm(tangent)
        norms = np.sum(tangent*tangent, axis=1)
        hessian = action_data(field, faces, tangent)['second_variation']
        budget = float(hessian-1.5*(diagonal+extras)@norms)
        assert budget >= -42-2e-11
        local_derivatives = []
        for anchor, incident in zip(g['anchors'], g['incidence']):
            blocks = {}
            for p in incident:
                _, _, hess = plaquette_jet(field[faces[p]])
                i = list(faces[p]).index(anchor)
                for j, other in enumerate(faces[p]):
                    other = int(other)
                    blocks[other] = blocks.get(other, np.zeros((3, 3)))-hess[3*i:3*i+3, 3*j:3*j+3]
            unit = force[anchor]/np.linalg.norm(force[anchor])
            derivative = {other: block.T@unit for other, block in blocks.items()}
            assert sum(float(v@v) for v in derivative.values()) <= 54+2e-11
            local_derivatives.append(derivative)
        lengths = np.linalg.norm(force[g['anchors']], axis=1)
        combined = np.zeros((count, 3))
        for length, derivative in zip(lengths, local_derivatives):
            for other, value in derivative.items():
                combined[other] += length/np.linalg.norm(lengths)*value
        squared = float(np.sum(combined*combined))
        assert squared <= 54+2e-11
        predicted = float(np.sum(combined*tangent))
        eps = 2e-6
        plus = gradients(qmul(qexp(eps*tangent), field), faces)[2][g['anchors']]
        minus = gradients(qmul(qexp(-eps*tangent), field), faces)[2][g['anchors']]
        measured = (np.linalg.norm(plus)-np.linalg.norm(minus))/(2*eps)
        error = abs(predicted-measured)
        assert error < 3e-7
        rows.append(dict(width=width, selected_three_force_curvature_budget=budget,
                         combined_force_derivative_norm_squared=squared,
                         finite_difference_error=error))
    return rows


def conditional_force_mgf_checks():
    rows = []
    for beta, w in [(.1, 6.), (1., 1.), (4., 6.), (32., 3.), (256., 6.)]:
        k = beta*w
        def integrand(theta, extra):
            si = math.sin(theta)
            return math.exp(k*(math.cos(theta)-1)+extra*beta*w*w*si*si)*si*si
        norm = quad(lambda t: integrand(t, 0.), 0, math.pi, epsabs=1e-14, epsrel=2e-12)[0]
        tilted = quad(lambda t: integrand(t, 1/24), 0, math.pi, epsabs=1e-14, epsrel=2e-12)[0]
        value = tilted/norm
        assert math.log(value) <= log_g(36, 1/24)+2e-10
        rows.append(dict(beta=beta, staple_norm=w, conditional_force_mgf=value,
                         scalar_one_target_log_bound=log_g(36, 1/24)))
    return rows


def inverse_cost_checks():
    rng = np.random.default_rng(202611150614)
    points = random_units(rng, 2000)
    points = np.concatenate((points, np.eye(4), -np.eye(4)))
    ys = points[:, 1:]
    f = (np.sqrt(2+2*ys)-ys/math.sqrt(2)).sum(axis=1)
    assert np.min(f) >= 3*math.sqrt(2)-1/math.sqrt(2)-2e-14
    assert np.max(f) <= 3*math.sqrt(2)+2e-14
    prior = json.loads(Path('tmp/ym-conditional-pair-star-diagnostic.json').read_text())
    rayleigh = {r['beta']:r['conditional_test_Rayleigh'] for r in prior['star']['cases']}
    rows = []
    for beta in [4., 16., 64., 128., 256., 4096.]:
        k = math.sqrt(2)*beta
        c = float(ive(2, k)/ive(1, k)/math.sqrt(2))
        logs = -beta*c*ys.sum(axis=1)+log_z(beta*np.sqrt(2+2*ys)).sum(axis=1)
        maximum = float(3*log_z(np.array([k]))[0])
        bound = beta/math.sqrt(2)+1.5+math.sqrt(3)+3*math.log(12)+4.5*math.log1p(2*beta)
        assert np.max(logs) <= maximum+3e-11
        assert maximum-np.min(logs) <= bound+3e-11
        log_reference_inverse = float(np.logaddexp(0., math.log1p(beta*beta/4)+bound)-math.log(3))
        if beta in rayleigh:
            assert -log_reference_inverse <= math.log(rayleigh[beta])
        log_prob = math.log(2)+16-float(TAIL_RATE)*beta
        direct_cost = log_prob+120*float(DELTA)*beta+log_reference_inverse
        polynomial_log = (math.log1p(beta*beta/4)+3*math.log(12)+1.5
                          +math.sqrt(3)+4.5*math.log1p(2*beta))
        log_final = math.log(2/3)+16+float(np.logaddexp(0., polynomial_log))-.75*beta
        assert direct_cost <= log_final+1e-10
        rows.append(dict(beta=beta, sampled_marginal_oscillation=float(maximum-np.min(logs)),
                         analytic_marginal_oscillation_upper=bound,
                         log_reference_gap_lower=-log_reference_inverse,
                         log_low_state_neighborhood_probability_upper=log_prob,
                         log_direct_weighted_inverse_gap_upper=direct_cost,
                         log_simplified_weighted_inverse_gap_upper=log_final,
                         simplified_weighted_inverse_gap_upper=(math.exp(log_final)
                                                                  if log_final > -700 else None),
                         tiny_values_recorded_logarithmically=(log_final <= -700)))
    return rows


def main():
    result = dict(status='PASS', physical_mass_gap_proved=False,
                  full_four_dimensional_dependence_controlled=False,
                  auxiliary_gap_window_extended=False,
                  specific_star_neighborhood_weighted_inverse_gap_controlled=True,
                  no_low_eigenstate_sampled=True,
                  symbolic=symbolic_checks(), generating_functions=generating_function_checks(),
                  actual_geometry=geometry_and_force_checks(), selected_form=selected_form_checks(),
                  conditional_force=conditional_force_mgf_checks(), inverse_cost=inverse_cost_checks())
    destination = Path('tmp/ym-weighted-star-barrier-diagnostic.json')
    destination.write_text(json.dumps(result, indent=2)+'\n')
    print(json.dumps(dict(status='PASS', diagnostic=str(destination),
                         actual_boundary_cases=len(result['actual_geometry']['cases']),
                         selected_force_form_cases=len(result['selected_form']),
                         inverse_cost_cases=len(result['inverse_cost']),
                         beta4096_certificate='C_beta < 2^-2941',
                         physical_mass_gap_proved=False), indent=2))


if __name__ == '__main__':
    main()
