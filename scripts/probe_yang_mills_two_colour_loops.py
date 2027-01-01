#!/usr/bin/env python3
"""Diagnostics for the actual second marginal and its uniform loop majorant.

The analytical argument and its small coupling radius are in
external/yang_mills/TwoColourLoopExpansion.txt. These checks do not
compute a physical mass gap or certify a universal estimate by sampling.
"""
import collections
import itertools
import json
import math
from pathlib import Path

import numpy as np
from scipy.special import iv
from scipy.integrate import quad
from scipy.special import eval_chebyu

from probe_yang_mills_four_colour_gap import lattice
from probe_yang_mills_linearized_blocking import qexp, qmul
from probe_yang_mills_nonflat_hessian import inv, jet, mul


def graph_data(faces, colors):
    endpoints = np.array([[int(e) for e in face if colors[e] == c]
                          for face in faces for c in [0, 1]]).reshape(-1, 2)
    adjacency = collections.defaultdict(set)
    bond = {}
    for k, (a, b) in enumerate(endpoints):
        assert (int(a), int(b)) not in bond
        bond[int(a), int(b)] = k
        adjacency[int(a)].add(int(b))
        adjacency[int(b)].add(int(a))
    assert all(len(v) == 6 for v in adjacency.values())
    pairs = collections.defaultdict(list)
    for v in sorted(adjacency):
        if colors[v] == 1:
            for a, b in itertools.combinations(sorted(adjacency[v]), 2):
                pairs[a, b].append(v)
    cycles = [(a, x, b, y) for (a, b), vs in pairs.items()
              for x, y in itertools.combinations(vs, 2)]
    cycle_faces = np.array([[bond[a, x], bond[b, x], bond[b, y], bond[a, y]]
                            for a, x, b, y in cycles], dtype=int)
    return endpoints, cycles, cycle_faces


def bond_jets(field, tangent, faces, colors):
    """Extract q_color0.T R q_color1 from actual plaquette jets."""
    rows = np.arange(len(faces))
    slot0 = np.argmax(colors[faces] == 0, axis=1)
    slot1 = np.argmax(colors[faces] == 1, axis=1)
    result = [np.zeros((len(faces), 4, 4)) for _ in range(3)]
    for a, b in itertools.product(range(4), repeat=2):
        local = field[faces].copy()
        direction = tangent[faces].copy()
        local[rows, slot0] = np.eye(4)[a]
        local[rows, slot1] = np.eye(4)[b]
        direction[rows, slot0] = 0
        direction[rows, slot1] = 0
        pieces = [jet(local[:, k], direction[:, k]) for k in range(4)]
        value = mul(mul(mul(pieces[0], pieces[1]), inv(pieces[2])), inv(pieces[3]))
        for order in range(3):
            result[order][:, a, b] = value[order][:, 0]
    return result


def matrix_product_jets(a, b):
    return (a[0]@b[0], a[1]@b[0]+a[0]@b[1],
            a[2]@b[0]+2*a[1]@b[1]+a[0]@b[2])


def cycle_jets(parts, cycle_faces):
    answer = None
    for k in range(4):
        piece = [p[cycle_faces[:, k]] for p in parts]
        if k % 2:
            piece = [np.swapaxes(p, -1, -2) for p in piece]
        answer = piece if answer is None else matrix_product_jets(answer, piece)
    return [np.trace(p, axis1=-2, axis2=-1)/256 for p in answer]


def sphere_design():
    # The 24-cell integrates every polynomial of degree at most four on S3.
    points = []
    for a, b in itertools.combinations(range(4), 2):
        for sa, sb in itertools.product([-1, 1], repeat=2):
            q = np.zeros(4)
            q[a], q[b] = sa/math.sqrt(2), sb/math.sqrt(2)
            points.append(q)
    return np.array(points)


def exact_fourth_moments():
    points = sphere_design()
    covariance = points.T@points/24
    assert np.max(abs(covariance-np.eye(4)/4)) < 2e-16
    fourth = np.einsum('ia,ib,ic,id->abcd', points, points, points, points)/24
    identity = np.eye(4)
    expected = (np.einsum('ab,cd->abcd', identity, identity)
                + np.einsum('ac,bd->abcd', identity, identity)
                + np.einsum('ad,bc->abcd', identity, identity))/24
    assert np.max(abs(fourth-expected)) < 2e-16
    rng = np.random.default_rng(20261115170)
    rows = []
    # Since V^4 has degree at most four in each spin, this cubature
    # integrates its moments exactly, up to floating-point arithmetic.
    for label in ['path', 'cycle', 'cycle']:
        matrices = [np.linalg.qr(rng.normal(size=(4, 4)))[0] for _ in range(4)]
        values = [points@r@points.T for r in matrices]
        potential = (values[0][:, :, None, None]
                     + values[1][None, :, :, None]
                     + values[2][None, None, :, :])
        number_bonds = 3
        cycle_coefficient = 0.
        if label == 'cycle':
            potential = potential+values[3].T[:, None, None, :]
            number_bonds = 4
            cycle_coefficient = np.trace(matrices[0]@matrices[1]@matrices[2]@matrices[3])/256
        second = float(np.mean(potential**2))
        fourth = float(np.mean(potential**4))
        log_fourth = (fourth-3*second*second)/24
        predicted = -number_bonds/384+cycle_coefficient
        assert abs(second-number_bonds/4) < 2e-15
        assert abs(log_fourth-predicted) < 2e-15
        rows.append(dict(graph=label, quadrature_points=24**4,
                         second_log_coefficient=second/2,
                         fourth_log_coefficient=log_fourth,
                         predicted_fourth_coefficient=float(predicted),
                         error=abs(log_fourth-predicted)))
    return rows


def actual_graph_checks():
    rows = []
    for sides in [(4,)*4, (6,)*4, (4, 6, 4, 8)]:
        sites, edges, faces, colors = lattice(sides)
        eta = lambda x: (x[0]+x[3]+(x[0]+x[1])*(x[2]+x[3])) % 2
        for (x, mu), e in edges.items():
            y = list(x)
            y[mu] = (y[mu]+1) % sides[mu]
            assert (eta(x) != eta(y)) == (colors[e] < 2)
        endpoints, cycles, cycle_faces = graph_data(faces, colors)
        bond_count = np.bincount(cycle_faces.ravel(), minlength=len(faces))
        exterior = [int(e) for face in faces[cycle_faces.ravel()] for e in face if colors[e] >= 2]
        occurrence = np.bincount(exterior, minlength=len(edges))
        assert len(set(map(tuple, endpoints))) == len(faces)
        assert np.max(bond_count) <= 25  # General degree-six proof, no fitted constant.
        assert np.max(occurrence) <= 150
        rows.append(dict(sides=sides, conditional_vertices=2*len(sites),
                         bonds=len(faces), four_cycles=len(cycles),
                         observed_maximum_cycles_per_bond=int(max(bond_count)),
                         proved_general_upper_cycles_per_bond=25,
                         explicit_eta_coboundary_verified=True,
                         observed_retained_cycle_occurrences=int(max(occurrence))))
    return rows


def actual_connection_checks():
    sites, edges, faces, colors = lattice((4,)*4)
    endpoints, cycles, cycle_faces = graph_data(faces, colors)
    rng = np.random.default_rng(20261115171)
    field = qexp(.7*rng.normal(size=(len(edges), 3)))
    tangent = rng.normal(size=(len(edges), 3))
    tangent[colors < 2] = 0
    tangent /= np.linalg.norm(tangent)
    parts = bond_jets(field, tangent, faces, colors)
    orthogonal_error = float(np.max(abs(parts[0]@np.swapaxes(parts[0], -1, -2)-np.eye(4))))
    assert orthogonal_error < 3e-15
    local = field[faces]
    plaquette = qmul(qmul(qmul(local[:, 0], local[:, 1]),
                          local[:, 2]*np.array([1, -1, -1, -1])),
                     local[:, 3]*np.array([1, -1, -1, -1]))[:, 0]
    bilinear = np.einsum('bi,bij,bj->b', field[endpoints[:, 0]], parts[0], field[endpoints[:, 1]])
    action_error = float(max(abs(plaquette-bilinear)))
    assert action_error < 2e-15
    values = cycle_jets(parts, cycle_faces)
    analytic_second = float(sum(values[2]))
    step = 2e-4
    shifted = []
    for sign in [-1, 1]:
        displaced = qmul(qexp(sign*step*tangent), field)
        shifted.append(float(sum(cycle_jets(bond_jets(displaced, np.zeros_like(tangent),
                                                    faces, colors), cycle_faces)[0])))
    finite_second = (sum(shifted)-2*float(sum(values[0])))/step**2
    assert abs(finite_second-analytic_second) < 2e-7

    # Explicit four plaquettes around a vertex in the 0,2 plane.
    x = (0, 1, 0, 0)
    xm0, xm2 = (3, 1, 0, 0), (0, 1, 3, 0)
    target = {edges[x, 0], edges[xm0, 0], edges[x, 2], edges[xm2, 2]}
    cycle_index = next(i for i, c in enumerate(cycles) if set(c) == target)
    selected = cycle_faces[[cycle_index]]
    retained = sorted({int(e) for face in faces[selected[0]] for e in face if colors[e] >= 2})
    assert len(retained) == 8
    explicit = []
    for theta in [0., .2, .9, 2.1]:
        boundary = np.zeros_like(field)
        boundary[:, 0] = 1
        boundary[retained[0]] = qexp(np.array([theta, 0., 0.]))
        trace = 256*cycle_jets(bond_jets(boundary, np.zeros_like(tangent), faces, colors), selected)[0][0]
        expected = 4*math.cos(theta)
        assert abs(trace-expected) < 4e-15
        explicit.append(dict(theta=theta, trace_product=float(trace), expected=expected))
    flat = np.zeros_like(field)
    flat[:, 0] = 1
    flat_parts = bond_jets(flat, np.zeros_like(tangent), faces, colors)
    frame = np.tile(np.eye(4), (len(edges), 1, 1))
    for (x, mu), e in edges.items():
        eta = (x[0]+x[3]+(x[0]+x[1])*(x[2]+x[3])) % 2
        if eta:
            frame[e] = np.diag([1., -1., -1., -1.])
    pure = frame[endpoints[:, 0]]@frame[endpoints[:, 1]]
    assert np.max(abs(flat_parts[0]-pure)) == 0
    flat_traces = 256*cycle_jets(flat_parts, cycle_faces)[0]
    assert np.max(abs(flat_traces-4)) == 0
    return dict(actual_plaquettes=len(faces), actual_cycles=len(cycles),
                orthogonality_error=orthogonal_error, bilinear_action_error=action_error,
                fourth_coefficient=float(sum(values[0])),
                fourth_coefficient_Hessian=analytic_second,
                finite_difference_Hessian=finite_second,
                independent_Hessian_error=abs(finite_second-analytic_second),
                identity_exterior_exact_O4_ferromagnet_verified=True,
                explicit_nonconstant_cycle=explicit)


def majorant_checks():
    for b in np.linspace(0., .25, 1001):
        denominator = 1-b*b*math.exp(b)/8
        constants = [math.exp(b)*(1+b/8)/denominator,
                     math.exp(b)/denominator,
                     (1+b)*math.exp(b)/denominator]
        assert max(constants) < 2
    radius = math.exp(-.25)/144
    rows = []
    for fraction in [.1, .25, .5, .75, 1.]:
        beta = fraction*radius
        q = 72*math.exp(.25)*beta
        d = q**4/(1-q)
        assert q <= .5+1e-15 and d <= .125+1e-15
        bound = 96/math.e*d
        remainder = (12/math.e)*fraction**6/(1-fraction*fraction) if fraction < 1 else None
        rows.append(dict(beta=beta, q=q, vertex_KP_sum_upper=d,
                         Hessian_upper=bound, sixth_order_remainder_upper=remainder))
    assert abs(rows[-1]['Hessian_upper']-12/math.e) < 1e-14
    # Exact leaf normalization under spherical Haar: z is orientation independent.
    # Series check uses E(t^(2n))=(2n)!/[4^n n! (n+1)!].
    leaf = []
    for beta in [.01, .2, 1.]:
        series = sum((beta/2)**(2*n)/(math.factorial(n)*math.factorial(n+1)) for n in range(25))
        bessel = 2*iv(1, beta)/beta
        assert abs(series-bessel) < 5e-16
        leaf.append(dict(beta=beta, Haar_normalization=series, bessel_error=abs(series-bessel)))
    return dict(radius=radius, radius_exact='exp(-1/4)/144',
                samples=rows, exact_leaf_normalization=leaf,
                expands_previous_gap_window=False,
                literature_input='Fernandez-Procacci (2.7), (2.14), (2.15)')


def exact_cycle_resummation():
    rows = []
    for beta in [.1, .32, .5, 1., 2.]:
        ratios = [iv(ell+1, beta)/iv(1, beta) for ell in range(1, 13)]
        integral_error = 0.
        z = 2*iv(1, beta)/beta
        for ell in range(1, 5):
            coefficient, _ = quad(lambda t: (2/math.pi)*math.sqrt(1-t*t)
                                  *math.exp(beta*t)*eval_chebyu(ell, t),
                                  -1, 1, epsabs=2e-14, epsrel=2e-13)
            eigenvalue = coefficient/(z*(ell+1))
            integral_error = max(integral_error, abs(eigenvalue-ratios[ell-1]))
        assert integral_error < 3e-13
        exact_partial = sum((ell+1)**2*ratio**4 for ell, ratio in enumerate(ratios, 1))
        def upper_term(ell):
            return (ell+1)**2*((beta/2)**ell/math.factorial(ell+1))**4
        factorial_partial = sum(upper_term(ell) for ell in range(1, 13))
        # Subsequent term ratios decrease, giving an explicit infinite tail bound.
        next_ratio = (beta/2)**4/(14**2*15**2)
        tail = upper_term(13)/(1-next_ratio)
        assert exact_partial <= factorial_partial+1e-15
        for ell, ratio in enumerate(ratios, 1):
            assert ratio <= (beta/2)**ell/math.factorial(ell+1)+1e-15
        rows.append(dict(beta=beta, length=4,
                         exact_identity_holonomy_activity_partial=exact_partial,
                         actual_tail_upper=tail,
                         all_holonomy_activity_upper=factorial_partial+tail,
                         leading_term=beta**4/64,
                         harmonic_eigenvalue_integral_error=integral_error))
    assert rows[3]['all_holonomy_activity_upper'] < .015653
    return rows


def main():
    result = dict(status='PASS', physical_mass_gap_proved=False,
                  arbitrary_coupling_control_proved=False,
                  uniform_second_marginal_C2_remainder_proved=True,
                  exact_fourth_moments=exact_fourth_moments(),
                  lattice_graphs=actual_graph_checks(),
                  connections=actual_connection_checks(), majorant=majorant_checks(),
                  exact_cycle_resummation=exact_cycle_resummation())
    destination = Path(__file__).resolve().parents[1]/'tmp/ym-two-colour-loops-diagnostic.json'
    destination.write_text(json.dumps(result, indent=2)+'\n')
    print(json.dumps(dict(status='PASS', diagnostic=str(destination),
                         radius=result['majorant']['radius'],
                         cubature_cases=len(result['exact_fourth_moments']),
                         graph_cases=len(result['lattice_graphs']),
                         actual_cycle_Hessian_error=result['connections']['independent_Hessian_error'],
                         expands_previous_gap_window=False, physical_mass_gap_proved=False), indent=2))


if __name__ == '__main__':
    main()
