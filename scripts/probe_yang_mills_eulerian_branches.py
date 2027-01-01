#!/usr/bin/env python3
"""Check branch parity, the improved uniform majorant, and theta integrals.

Analytical proof: external/yang_mills/EulerianBranchingControl.txt.
No physical Hamiltonian or mass-gap spectrum is computed.
"""
import collections
import cmath
from fractions import Fraction
import itertools
import json
import math
from pathlib import Path

import numpy as np
from scipy.special import eval_chebyu, iv
import sympy as sp

from probe_yang_mills_four_colour_gap import lattice
from probe_yang_mills_linearized_blocking import qexp
from probe_yang_mills_two_colour_loops import bond_jets, graph_data


def theta_graph(lengths):
    edges, paths = [], []
    next_vertex = 2
    for length in lengths:
        interior = list(range(next_vertex, next_vertex+length-1))
        next_vertex += length-1
        path = [0]+interior+[1]
        paths.append(path)
        edges += [tuple(sorted((a, b))) for a, b in zip(path, path[1:])]
    assert len(set(edges)) == len(edges)
    return edges, paths


def odd_vertices(edges):
    degree = collections.Counter(v for edge in edges for v in edge)
    return {v for v, d in degree.items() if d % 2}


def t_join_size(edges):
    target = odd_vertices(edges)
    for size in range(len(edges)+1):
        if any(odd_vertices(subset) == target for subset in itertools.combinations(edges, size)):
            return size
    raise AssertionError('Connected graph has no T-join')


def euler_tour(edges, multiplicities, root=0):
    adjacency = collections.defaultdict(collections.Counter)
    for (a, b), n in zip(edges, multiplicities):
        adjacency[a][b] += n
        adjacency[b][a] += n
    assert all(sum(row.values()) % 2 == 0 for row in adjacency.values())
    stack, result = [root], []
    while stack:
        a = stack[-1]
        choices = [b for b, n in adjacency[a].items() if n]
        if choices:
            b = min(choices)
            adjacency[a][b] -= 1
            adjacency[b][a] -= 1
            stack.append(b)
        else:
            result.append(stack.pop())
    result.reverse()
    recovered = collections.Counter(tuple(sorted((a, b))) for a, b in zip(result, result[1:]))
    assert recovered == collections.Counter(dict(zip(edges, multiplicities)))
    assert result[0] == result[-1] == root
    return tuple(result)


def parity_checks():
    rows = []
    for lengths in [(2, 2, 2), (2, 2, 4), (1, 3, 5), (3, 3, 3)]:
        edges, _ = theta_graph(lengths)
        tau = t_join_size(edges)
        assert tau == min(lengths)
        smallest = None
        tours = {}
        for extras in itertools.product([0, 1], repeat=len(edges)):
            multiplicities = tuple(1+n for n in extras)
            degree = collections.Counter()
            for (a, b), n in zip(edges, multiplicities):
                degree[a] += n
                degree[b] += n
            if any(d % 2 for d in degree.values()):
                continue
            total = sum(multiplicities)
            smallest = total if smallest is None else min(smallest, total)
            assert total % 2 == 0
            tour = euler_tour(edges, multiplicities)
            assert tour not in tours
            tours[tour] = multiplicities
        assert smallest == len(edges)+tau
        rows.append(dict(lengths=lengths, edges=len(edges), minimum_T_join=tau,
                         first_allowed_order=smallest,
                         binary_decorations_checked=2**len(edges),
                         surviving_decorations=len(tours), Euler_encoding_injective=True))
    return rows


def closed_walk_checks():
    _, _, faces, colors = lattice((4,)*4)
    endpoints, _, _ = graph_data(faces, colors)
    adjacency = collections.defaultdict(set)
    for a, b in endpoints:
        adjacency[int(a)].add(int(b))
        adjacency[int(b)].add(int(a))
    root = int(endpoints[0, 0])
    rows = []
    for length in [4, 6]:
        survivors = set()
        closed = 0
        def visit(path):
            nonlocal closed
            if len(path) == length+1:
                if path[-1] != root:
                    return
                closed += 1
                counts = collections.Counter(tuple(sorted((a, b))) for a, b in zip(path, path[1:]))
                degree = collections.Counter(v for edge in counts for v in edge)
                if min(degree.values()) < 2:
                    return
                key = tuple(sorted(counts.items()))
                survivors.add(key)
                edges, multiplicities = zip(*key)
                euler_tour(edges, multiplicities, root)
                return
            for nxt in adjacency[path[-1]]:
                visit(path+[nxt])
        visit([root])
        assert len(survivors) <= closed <= 6**length
        rows.append(dict(actual_side=4, length=length, closed_walks=closed,
                         distinct_leafless_decorations=len(survivors),
                         universal_upper=6**length))
    return rows


def exact_leading_coefficient(lengths):
    least, result = 10**6, Fraction(0)
    for labels in itertools.product(range(1, 8), repeat=3):
        l, m, n = labels
        if abs(l-m) > n or n > l+m or (l+m+n) % 2:
            continue
        degree = sum(a*b for a, b in zip(lengths, labels))
        coefficient = Fraction((l+1)*(m+1)*(n+1))
        for length, ell in zip(lengths, labels):
            coefficient *= Fraction(1, 2**ell*math.factorial(ell+1))**length
        if degree < least:
            least, result = degree, coefficient
        elif degree == least:
            result += coefficient
    return least, result


def hopf_cubature():
    # Uniform S3: u in[0,1], two independent uniform phases.
    # This grid is exact for polynomials of total degree at most9:
    # phases kill all nonzero frequencies, then u degree is at most4.
    nodes, weights = np.polynomial.legendre.leggauss(4)
    points, mass = [], []
    for u, weight in zip((nodes+1)/2, weights/2):
        for a, b in itertools.product(range(10), repeat=2):
            p, q = 2*math.pi*a/10, 2*math.pi*b/10
            points.append([math.sqrt(u)*math.cos(p), math.sqrt(u)*math.sin(p),
                           math.sqrt(1-u)*math.cos(q), math.sqrt(1-u)*math.sin(q)])
            mass.append(weight/100)
    points, mass = np.array(points), np.array(mass)
    assert abs(sum(mass)-1) < 3e-15
    for j in range(1, 5):
        expected = math.factorial(2*j)/(4**j*math.factorial(j)*math.factorial(j+1))
        # Stable accumulation avoids BLAS-dependent summation error at this
        # tight check of the independently known exact Haar moment.
        assert abs(math.fsum(mass*(points[:, 0]**(2*j)))-expected) < 2e-16
    return points, mass


def fused_sum(beta, lengths, cutoff=12, factorial=False):
    terms = {}
    for length in set(lengths):
        terms[length] = {}
        for ell in range(1, cutoff+1):
            eigen = ((beta/2)**ell/math.factorial(ell+1) if factorial
                     else iv(ell+1, beta)/iv(1, beta))
            terms[length][ell] = (ell+1)*eigen**length
    total = 0.
    for l, m, n in itertools.product(range(1, cutoff+1), repeat=3):
        if abs(l-m) <= n <= l+m and (l+m+n) % 2 == 0:
            total += terms[lengths[0]][l]*terms[lengths[1]][m]*terms[lengths[2]][n]
    return total


def fusion_tail(beta, lengths, cutoff=12):
    totals, tails = [], []
    for length in lengths:
        def term(ell):
            return (ell+1)*((beta/2)**ell/math.factorial(ell+1))**length
        # Ratio from ell=cutoff+1 to ell+1, monotonically decreasing.
        ratio = (beta/2)**length/((cutoff+2)*(cutoff+3)**(length-1))
        assert ratio < 1
        tail = term(cutoff+1)/(1-ratio)
        tails.append(tail)
        totals.append(sum(term(ell) for ell in range(1, cutoff+1))+tail)
    return sum(tails[i]*totals[(i+1) % 3]*totals[(i+2) % 3] for i in range(3))


def kernel(beta, length, points, transport, cutoff=3):
    dot = points@transport@points.T
    answer = np.zeros_like(dot)
    for ell in range(1, cutoff+1):
        eigen = iv(ell+1, beta)/iv(1, beta)
        answer += (ell+1)*eigen**length*eval_chebyu(ell, dot)
    return answer


def theta_checks():
    points, mass = hopf_cubature()
    measure = np.outer(mass, mass)
    rng = np.random.default_rng(20261115175)
    rows = []
    for lengths in [(2, 2, 2), (2, 2, 4), (1, 3, 5), (3, 3, 3)]:
        order, coefficient = exact_leading_coefficient(lengths)
        assert order == sum(lengths)+min(lengths)
        for beta in [.32, 1., 2.]:
            identity_product = np.ones_like(measure)
            twisted_product = np.ones_like(measure)
            for length in lengths:
                rotation, _ = np.linalg.qr(rng.normal(size=(4, 4)))
                identity_product *= kernel(beta, length, points, np.eye(4))
                twisted_product *= kernel(beta, length, points, rotation)
            flat = float(np.sum(measure*identity_product))
            twisted = float(np.sum(measure*twisted_product))
            predicted = fused_sum(beta, lengths, cutoff=3)
            error = abs(flat-predicted)
            assert error < 2e-15
            assert abs(twisted) <= predicted+2e-15
            upper = fused_sum(beta, lengths, factorial=True)+fusion_tail(beta, lengths)
            actual_partial = fused_sum(beta, lengths)
            assert actual_partial <= upper+1e-15
            rows.append(dict(lengths=lengths, beta=beta,
                             first_allowed_order=order, leading_coefficient=str(coefficient),
                             harmonic_cutoff_for_quadrature=3, endpoint_cubature_pairs=len(points)**2,
                             flat_truncated=flat, fusion_truncated=predicted,
                             twisted_truncated=twisted, quadrature_error=error,
                             all_transport_activity_upper=upper,
                             identity_activity_partial=actual_partial,
                             omitted_harmonic_tail_upper=fusion_tail(beta, lengths)))
    assert exact_leading_coefficient((2, 2, 2)) == (8, Fraction(1, 4096))
    assert exact_leading_coefficient((2, 2, 4)) == (10, Fraction(1, 98304))
    return rows


def actual_theta_check():
    _, edges, faces, colors = lattice((6,)*4)
    endpoints, cycles, _ = graph_data(faces, colors)
    adjacency = collections.defaultdict(set)
    bonds = {}
    for index, (a, b) in enumerate(endpoints):
        a, b = int(a), int(b)
        adjacency[a].add(b); adjacency[b].add(a)
        bonds[tuple(sorted((a, b)))] = index
    a, x, b, y = cycles[0]
    queue = collections.deque([[a]])
    third = None
    while queue and third is None:
        path = queue.popleft()
        for nxt in sorted(adjacency[path[-1]]):
            if nxt in path or nxt in [x, y]:
                continue
            if nxt == b:
                third = path+[nxt]
                break
            if len(path) < 6:
                queue.append(path+[nxt])
    assert third is not None and len(third) == 5
    paths = [[a, x, b], [a, y, b], third]
    ids = sorted({bonds[tuple(sorted((u, v)))] for path in paths for u, v in zip(path, path[1:])})
    assert len(ids) == 8
    rng = np.random.default_rng(20261115176)
    field = qexp(.6*rng.normal(size=(len(edges), 3)))
    matrices = bond_jets(field, np.zeros((len(edges), 3)), faces[ids], colors)[0]
    by_id = dict(zip(ids, matrices))
    transports = []
    for path in paths:
        transport = np.eye(4)
        for u, v in zip(path, path[1:]):
            matrix = by_id[bonds[tuple(sorted((u, v)))]]
            transport = transport@(matrix if colors[u] == 0 else matrix.T)
        assert np.max(abs(transport@transport.T-np.eye(4))) < 2e-15
        transports.append(transport)
    points, mass = hopf_cubature()
    value = np.ones((len(points), len(points)))
    for length, transport in zip([2, 2, 4], transports):
        value *= kernel(1., length, points, transport)
    actual = float(mass@value@mass)
    bound = fused_sum(1., (2, 2, 4), cutoff=3)
    assert abs(actual) <= bound+2e-15
    return dict(side=6, paths=paths, lengths=[2, 2, 4], original_plaquettes=ids,
                retained_field='random actual SU2 links', harmonic_cutoff=3,
                twisted_truncated_activity=actual, truncated_flat_upper=bound,
                first_possible_beta_order=10)


def majorant_checks():
    q = sp.symbols('q')
    d = q**4/(1-q**2)
    d1 = 4*q**4/(1-q**2)+2*q**6/(1-q**2)**2
    assert sp.simplify(q*sp.diff(d, q)-d1) == 0
    assert d.subs(q, sp.Rational(3, 5)) == sp.Rational(81, 400)
    assert d1.subs(q, sp.Rational(3, 5)) == sp.Rational(3321, 3200)
    assert Fraction(1455, 1456) > Fraction(999, 1000)
    assert Fraction(1881, 1376) < Fraction(11, 8)
    assert Fraction(6)*Fraction(11, 8)/(14*Fraction(999, 1000)) < Fraction(3, 5)
    assert Fraction(192)*Fraction(3, 8)*Fraction(3321, 3200) < 75
    radius = 1/14
    c = 1-radius**2*math.exp(radius)/8
    rows = []
    for fraction in [.1, .25, .5, .75, 1.]:
        beta = radius*fraction
        rate = 6*math.exp(5/16)*beta/c
        kp = rate**4/(1-rate**2)
        derivative = 4*rate**4/(1-rate**2)+2*rate**6/(1-rate**2)**2
        bound = 192/math.e*derivative
        assert rate < .6 and kp < .25 and bound < 75
        rows.append(dict(beta=beta, q=rate, KP_vertex_majorant=kp,
                         Hessian_bound=bound,
                         sixth_order_remainder_bound=75*fraction**6/(1-fraction**2) if fraction < 1 else None))
    return dict(radius=radius, exact_radius='1/14', denominator_lower=c,
                previous_radius=math.exp(-.25)/144,
                radius_improvement=radius/(math.exp(-.25)/144),
                universal_disk_Hessian_bound=75, samples=rows,
                extends_previous_auxiliary_gap_window=False)


def decorated_derivative_checks():
    rows = []
    for beta in [.01, .06, -.07, .03+.04j]:
        z = 2*iv(1, beta)/beta
        for theta in [.2, math.pi/2, 1.9]:
            x, xp, xpp = math.cos(theta), -math.sin(theta), -math.cos(theta)
            values = [0j, 0j, 0j]
            for n in range(1, 19):
                mu = (math.factorial(n)/(4**(n//2)*math.factorial(n//2)*math.factorial(n//2+1))
                      if n % 2 == 0 else 0.)
                centered = x**n-mu
                assert abs(centered) <= 1+1e-15
                assert abs(((-x)**n-mu)-(-1)**n*centered) < 2e-16
                first = n*x**(n-1)*xp
                second = n*x**(n-1)*xpp
                if n >= 2:
                    second += n*(n-1)*x**(n-2)*xp*xp
                scale = beta**n/math.factorial(n)/z
                values[0] += scale*centered
                values[1] += scale*first
                values[2] += scale*second
                assert abs(first) <= n+1e-14 and abs(second) <= n*n+1e-14
            direct = [cmath.exp(beta*x)/z-1,
                      beta*cmath.exp(beta*x)/z*xp,
                      cmath.exp(beta*x)/z*(beta*xpp+beta*beta*xp*xp)]
            error = max(abs(a-b) for a, b in zip(values, direct))
            assert error < 2e-15
            rows.append(dict(beta_real=float(np.real(beta)), beta_imag=float(np.imag(beta)),
                             theta=theta, retained_orders=18, jet_error=error))
    return rows


def multiplicity(labels):
    decomposition = {0: 1}
    for label in labels:
        nxt = collections.Counter()
        for old, count in decomposition.items():
            for result in range(abs(old-label), old+label+1, 2):
                nxt[result] += count
        decomposition = nxt
    return decomposition.get(0, 0)


def core_tensor_checks():
    # K5 with every edge interpreted as a two-bond path is bipartite
    # before contraction. It is an abstract degree-four branching core;
    # no embedding of this particular core in the Wilson graph is claimed.
    vertices = list(range(5))
    edges = list(itertools.combinations(vertices, 2))
    incidence = {v: [i for i, e in enumerate(edges) if v in e] for v in vertices}
    eye = np.eye(4)
    t4 = (2/3)*(np.einsum('ab,cd->abcd', eye, eye)
                + np.einsum('ac,bd->abcd', eye, eye)
                + np.einsum('ad,bc->abcd', eye, eye))
    assert multiplicity([1, 1, 1]) == 0
    assert multiplicity([1, 1, 2]) == 1
    assert multiplicity([1]*4) == 2
    assert multiplicity([1]*6) == 5
    norm_squared = float(np.sum(t4*t4))
    assert abs(norm_squared-2**4*multiplicity([1]*4)) < 2e-14
    points, weights = hopf_cubature()
    direct = np.empty((4,)*4)
    for a, b, c, d in itertools.product(range(4), repeat=4):
        direct[a, b, c, d] = 16*math.fsum(weights*points[:, a]*points[:, b]*points[:, c]*points[:, d])
    assert np.max(abs(direct-t4)) < 3e-15
    bound = 2**len(edges)*math.sqrt(2)**len(vertices)
    rng = np.random.default_rng(20261115177)
    rows = []
    for background in ['identity', 'orthogonal_twists']:
        tensors = {v: t4.copy() for v in vertices}
        if background == 'orthogonal_twists':
            for edge_index, (a, b) in enumerate(edges):
                rotation, _ = np.linalg.qr(rng.normal(size=(4, 4)))
                axis = incidence[a].index(edge_index)
                modified = np.tensordot(rotation, tensors[a], axes=(1, axis))
                tensors[a] = np.moveaxis(modified, 0, axis)
        args = []
        for v in vertices:
            args.extend([tensors[v], incidence[v]])
            assert abs(np.linalg.norm(tensors[v])**2-32) < 1e-13
        contraction = float(np.einsum(*args, [], optimize=True))
        assert abs(contraction) <= bound+1e-10
        rows.append(dict(core='K5 with edge lengths2', background=background,
                         harmonic_labels='all fundamental', full_harmonic_sum_computed=False,
                         network_contraction=contraction,
                         Frobenius_multiplicity_upper=bound))
    return rows


def barbell_checks():
    points, weights = hopf_cubature()
    rng = np.random.default_rng(20261115178)
    rows = []
    for beta in [.32, 1.]:
        a4 = sum((ell+1)**2*(iv(ell+1, beta)/iv(1, beta))**4 for ell in range(1, 4))
        functions = []
        for _ in range(2):
            rotation, _ = np.linalg.qr(rng.normal(size=(4, 4)))
            dot = np.einsum('ia,ab,ib->i', points, rotation, points)
            diagonal = sum((ell+1)*(iv(ell+1, beta)/iv(1, beta))**4*eval_chebyu(ell, dot)
                           for ell in range(1, 4))
            assert max(abs(diagonal)) <= a4+1e-15
            functions.append(diagonal)
        for length in [1, 2]:
            transfer = kernel(beta, length, points, np.eye(4))
            value = float((weights*functions[0])@transfer@(weights*functions[1]))
            bound = (beta*beta/24)**length*a4*a4
            assert abs(value) <= bound+1e-18
            flat = float((a4*weights)@transfer@(a4*weights))
            assert abs(flat) < 1e-18
            rows.append(dict(beta=beta, cycle_lengths=[4, 4], joining_path=length,
                             harmonic_cutoff=3, twisted_activity=value,
                             even_sector_upper=bound, flat_activity=flat))
    return rows


def main():
    result = dict(status='PASS', physical_mass_gap_proved=False,
                  arbitrary_coupling_cluster_sum_proved=False,
                  parity=parity_checks(), closed_walks=closed_walk_checks(),
                  theta=theta_checks(), actual_theta=actual_theta_check(),
                  majorant=majorant_checks(), decorated_derivatives=decorated_derivative_checks(),
                  general_core_tensors=core_tensor_checks(), barbells=barbell_checks())
    destination = Path(__file__).resolve().parents[1]/'tmp/ym-eulerian-branches-diagnostic.json'
    destination.write_text(json.dumps(result, indent=2)+'\n')
    print(json.dumps(dict(status='PASS', diagnostic=str(destination),
                         radius=result['majorant']['radius'],
                         radius_improvement=result['majorant']['radius_improvement'],
                         theta_cases=len(result['theta']),
                         max_theta_quadrature_error=max(row['quadrature_error'] for row in result['theta']),
                         actual_theta_order=result['actual_theta']['first_possible_beta_order'],
                         physical_mass_gap_proved=False), indent=2))


if __name__ == '__main__':
    main()
