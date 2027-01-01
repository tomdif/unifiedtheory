#!/usr/bin/env python3
"""Exact checks for an obstruction to a uniform pair-influence certificate.

The exterior configurations are literal bare SU2 Wilson configurations.
This does not assert slow mixing of the unconditioned Wilson measure.
"""
from fractions import Fraction
from itertools import product
import json

import sympy as s


D = 4
ORIGIN = (0,) * D
ONE = (s.Integer(1), s.Integer(0), s.Integer(0), s.Integer(0))
ZERO = (s.Integer(0),) * D
BASIS = tuple(tuple(s.Integer(i == j) for i in range(D)) for j in range(D))


def shift(x, axis, step=1):
    out = list(x)
    out[axis] += step
    return tuple(out)


def plaquette_edges(p):
    x, a, b = p
    return ((x, a, 1), (shift(x, a), b, 1),
            (shift(x, b), a, -1), (x, b, -1))


def incident(edge):
    x, axis = edge
    return {(base, *sorted((axis, other)))
            for other in range(D) if other != axis
            for base in (x, shift(x, other, -1))}


def partners(edge):
    return {(x, axis) for p in incident(edge)
            for x, axis, _ in plaquette_edges(p)} - {edge}


def multiply(a, b):
    aw, ax, ay, az = a
    bw, bx, by, bz = b
    return (aw*bw-ax*bx-ay*by-az*bz,
            aw*bx+ax*bw+ay*bz-az*by,
            aw*by-ax*bz+ay*bw+az*bx,
            aw*bz+ax*by-ay*bx+az*bw)


def real_loop(p, field):
    value = ONE
    for x, axis, sign in plaquette_edges(p):
        q = field.get((x, axis), ONE)
        # Conjugation is the inverse on unit quaternions. This polynomial
        # extension also lets us extract the linear coefficients exactly.
        q = (q[0], sign*q[1], sign*q[2], sign*q[3])
        value = multiply(value, q)
    return value[0]


def fifth_roots():
    r = s.sqrt(5)
    c1, c2 = (r-1)/4, -(r+1)/4
    s1, s2 = s.sqrt(10+2*r)/4, s.sqrt(10-2*r)/4
    roots = (ONE, (c1,s1,0,0), (c2,s2,0,0),
             (c2,-s2,0,0), (c1,-s1,0,0))
    assert all(s.simplify(sum(q[i] for q in roots)) == 0 for i in range(D))
    assert all(s.simplify(sum(v*v for v in q)-1) == 0 for q in roots)
    return roots


def exact_exterior_checks():
    roots = fifth_roots()
    first = (ORIGIN, 0)
    neighbors = sorted(partners(first))
    assert len(neighbors) == 18
    coefficients = 0
    for second in neighbors:
        first_set, second_set = incident(first), incident(second)
        overlap = first_set & second_set
        assert len(overlap) == 1
        shared = next(iter(overlap))
        plaquettes = first_set | second_set
        assert len(plaquettes) == 11
        exterior = {}
        witness_loops = []
        for target, target_set in ((first, first_set), (second, second_set)):
            for root, p in zip(roots, sorted(target_set - {shared})):
                choices = [(x, axis) for x, axis, _ in plaquette_edges(p)
                           if axis == target[1] and (x, axis) != target]
                assert len(choices) == 1
                private = choices[0]
                assert private not in exterior and private not in (first, second)
                assert sum(private in {(x, axis) for x, axis, _ in plaquette_edges(q)}
                           for q in plaquettes) == 1
                exterior[private] = root
                if root == ONE:
                    witness_loops.append((target, p))
        assert len(exterior) == 10 and len(witness_loops) == 2
        # The difference after subtracting the shared plaquette is linear
        # in the eight target components; checking its coefficients is exact.
        for target in (first, second):
            for basis in BASIS:
                field = dict(exterior)
                field[first], field[second] = ZERO, ZERO
                field[target] = basis
                residual = sum(real_loop(p, field) for p in plaquettes)
                residual -= real_loop(shared, field)
                assert s.simplify(residual) == 0
                coefficients += 1
        for target, p in witness_loops:
            for basis in BASIS:
                field = dict(exterior)
                field[first], field[second] = ZERO, ZERO
                field[target] = basis
                assert s.simplify(real_loop(p, field)-basis[0]) == 0
    return len(neighbors), coefficients


def correlation_bounds(beta, terms=32):
    """Rational bounds on Z'(beta)/Z(beta), with positive-series tails."""
    term = Fraction(1)
    z, numerator = term, Fraction(0)
    for k in range(1, terms+1):
        term *= beta*beta / (4*k*(k+1))
        z += term
        numerator += 2*k*term/beta
    next_term = term*beta*beta / (4*(terms+1)*(terms+2))
    ratio_z = beta*beta / (4*(terms+2)*(terms+3))
    ratio_n = beta*beta / (4*(terms+1)*(terms+3))
    assert ratio_z < 1 and ratio_n < 1
    tail_z = next_term / (1-ratio_z)
    tail_n = (2*(terms+1)*next_term/beta) / (1-ratio_n)
    return numerator/(z+tail_z), (numerator+tail_n)/z


def cube_average_degree_checks():
    rows = []
    offsets = {axis: partners((ORIGIN, axis)) for axis in range(D)}
    for n in range(1, 6):
        count = 0
        for base in product(range(n), repeat=D):
            for axis in range(D):
                for offset, _ in offsets[axis]:
                    if all(0 <= base[k]+offset[k] < n for k in range(D)):
                        count += 1
        average = Fraction(count, 4*n**4)
        delta = Fraction(18, n)-Fraction(3, n*n)
        assert average+delta == 18
        rows.append({"n":n, "average_internal_degree":str(average),
                     "boundary_deficit":str(delta)})
    return rows


if __name__ == "__main__":
    neighbors, coefficients = exact_exterior_checks()
    moment_rows = []
    for beta in (Fraction(2,9), Fraction(9,40), Fraction(1),
                 Fraction(2), Fraction(4)):
        lower, upper = correlation_bounds(beta)
        moment_rows.append({"beta":str(beta),
                            "correlation_approximation":float((lower+upper)/2),
                            "row_lower_exceeds_one_exactly":18*lower > 1})
    assert 18*correlation_bounds(Fraction(9,40))[0] > 1
    beta = Fraction(9,40)
    elementary_lower = (beta/4)*(1-beta*beta/8)
    assert elementary_lower == Fraction(114471,2048000)
    assert 18*elementary_lower > 1
    print(json.dumps({"actual_neighbor_types":neighbors,
                      "exact_action_coefficients":coefficients,
                      "correlation_certificates":moment_rows,
                      "cube_counts":cube_average_degree_checks(),
                      "uniform_pair_matrix_obstructed_at_beta_9_over_40":True,
                      "unconditioned_wilson_gap_disproved":False,
                      "physical_mass_gap_proved":False,
                      "lean_verified":False}))
