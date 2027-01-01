#!/usr/bin/env python3
"""Check the gauge-cutoff derivative cost in a proposed orbit IMS argument.

Radial S3 calculations and exact tree products audit the identities.
Neither calculation is a physical spectral-gap computation.
"""
from fractions import Fraction as Q
import itertools
import json
import math

import numpy as np
from numpy.polynomial.legendre import leggauss
import sympy as sp


def radial_checks():
    x, length = sp.symbols('x length', positive=True)
    a = sp.pi/length
    f = sp.sin(a*x)/sp.sin(x)
    residual = sp.simplify(sp.diff(f, x, 2)+2*sp.cot(x)*sp.diff(f, x)
                           +(a*a-1)*f)
    assert residual == 0
    nodes, weights = leggauss(192)
    rows = []
    for chord in (1/128, .05, .2, .5, 1., 1.9):
        theta = 2*math.asin(chord/2)
        r = (nodes+1)*theta/2
        w = weights*theta/2*(2/math.pi)
        freq = math.pi/theta
        u = np.sin(freq*r)
        weighted_derivative = freq*np.cos(freq*r)-u/np.tan(r)
        norm = float(w@(u*u))
        energy = float(w@(weighted_derivative*weighted_derivative))
        exact = freq*freq-1
        relative_error = abs(energy/norm-exact)/max(1., exact)
        assert abs(norm-theta/math.pi) < 3e-14
        assert relative_error < 2e-11
        rows.append({'chord': chord, 'geodesic_radius': theta,
                     'cap_dirichlet_constant': exact,
                     'relative_quadrature_error': relative_error})
    return rows


def exact_tree_checks():
    # This eight-point rule matches Haar real-coordinate moments through
    # degree two. Each factor below has degree at most two in its own link.
    reals = (Q(-1), Q(1))+(Q(0),)*6
    rows = []
    for edges, t in itertools.product(range(1, 5), (Q(1, 3), Q(1, 2))):
        z = 1+t*t/4
        norm, energy = Q(0), Q(0)
        for sample in itertools.product(reals, repeat=edges):
            squares = [(1+t*x)**2/z for x in sample]
            gradients = [t*t*(1-x*x)/z for x in sample]
            norm += math.prod(squares)
            energy += sum(gradients[i]*math.prod(
                squares[j] for j in range(edges) if j != i)
                for i in range(edges))
        norm /= 8**edges
        energy /= 8**edges
        expected = edges*3*t*t/(4+t*t)
        assert norm == 1
        assert energy == expected
        rows.append({'tree_edges': edges, 't': str(t),
                     'gauge_normalizer': str(norm),
                     'exact_derivative_cost': str(energy)})
    return rows


def main():
    radial = radial_checks()
    tree = exact_tree_checks()
    print(json.dumps({
        'status': 'passed',
        'radial_ode_verified_symbolically': True,
        'radial_checks': radial,
        'exact_tree_product_cases': len(tree),
        'per_vertex_cost_lower_bound_at_chord_1_over_128':
            radial[0]['cap_dirichlet_constant']/16,
        'tree_comparison_uses_full_support_weights': True,
        'actual_full_chart_bound_is_analytic': True,
        'orbit_coercivity_proved': False,
        'physical_gap_proved': False,
        'lean_verified': False,
    }, indent=2))


if __name__ == '__main__':
    main()
