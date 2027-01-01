#!/usr/bin/env python3
"""Check a common-exterior obstruction to nonnegative Wilson pair matrices.

The analytical argument is in tmp/ym-next-compatible-pair-plan.txt.
This is not a mass-gap calculation or a Lean verification.
"""
from collections import deque
from fractions import Fraction as F
from itertools import product
import json

import numpy as np
import sympy as s
from scipy.special import ive, roots_jacobi

from probe_yang_mills_pair_obstruction import (
    D, ORIGIN, incident, multiply, partners, plaquette_edges, real_loop,
)


def flat_pair_checks():
    x = s.symbols("x0:4")
    y = s.symbols("y0:4")
    first = (ORIGIN, 0)
    count = 0
    for second in sorted(partners(first)):
        shared, = incident(first) & incident(second)
        signs = {(z, a): sign for z, a, sign in plaquette_edges(shared)}
        eps = -signs[first] * signs[second]
        actual = sum(real_loop(p, {first: x, second: y})
                     for p in incident(first) | incident(second))
        expected = 5 * (x[0] + y[0]) + x[0]*y[0]
        expected += eps * sum(x[i]*y[i] for i in range(1, 4))
        assert s.expand(actual - expected) == 0
        count += 1
    return count


def exact_series_bound():
    # Z(4): t0=1, t1=2, t2=4/3; subsequent term ratios <=1/3.
    z_upper = F(1) + F(2) + F(4, 3) / (1-F(1, 3))
    # Z'(4): retain k=1,2,3 only, all later terms positive.
    derivative_lower = F(1) + F(4, 3) + F(2, 3)
    assert z_upper == 5 and derivative_lower == 3
    correlation_lower = derivative_lower / z_upper / 6
    assert correlation_lower == F(1, 10)
    assert 18*correlation_lower == F(9, 5)
    return correlation_lower


def correlation(beta, order):
    t, weights = roots_jacobi(order, 1.5, 1.5)
    r = np.sqrt(26 + 10*t)
    k = beta*r
    log_density = 5*beta*t + k + np.log(2*ive(1, k)/k)
    p = weights*np.exp(log_density-log_density.max())
    return float(p @ (ive(2, k)/ive(1, k)/r) / p.sum())


def marker_and_geometry_checks(length=5):
    """Check gauge-invariant trace witnesses and the common marked field."""
    x = s.symbols("x0:4")
    marker = (s.Rational(3, 5), s.Rational(4, 5), 0, 0)
    inverse = (marker[0], -marker[1], 0, 0)
    difference = multiply(x, marker)[0] - multiply(x, inverse)[0]
    assert s.expand(-difference/(2*marker[1]) - x[1]) == 0
    assert sum(a*a for a in marker) == 1

    def vertex(z):
        return tuple(a % length for a in z)

    def edge(e):
        return vertex(e[0]), e[1]

    def torus_partners(e):
        return {edge(f) for f in partners(e)}

    root = (2,)*D
    marked_edge = (root, 0)
    bad = {marked_edge} | torus_partners(marked_edge)
    assert len(bad) == 19
    all_edges = {(z, a) for z in product(range(length), repeat=D)
                 for a in range(D)}
    good = all_edges-bad
    count = sum(len(torus_partners(e) & good) for e in good)
    assert count >= 18*len(all_edges)-684
    # The all-ones Rayleigh quotient, including the zero bad rows.
    norm_lower = F(count, 10*len(all_edges))
    assert norm_lower > 1

    def path_exists(target, forbidden):
        queue, reached = deque([root]), {root}
        while queue:
            z = queue.popleft()
            if z == target:
                return True
            for a in range(D):
                for sign in (-1, 1):
                    w = list(z)
                    w[a] = (w[a]+sign) % length
                    w = tuple(w)
                    step = (z if sign == 1 else w, a)
                    if step not in forbidden and w not in reached:
                        reached.add(w)
                        queue.append(w)
        return False

    first = (ORIGIN, 0)
    witness_count = 0
    for unwrapped in sorted(partners(first)):
        second = edge(unwrapped)
        shared, = incident(first) & incident(unwrapped)
        assert first in good and second in good
        for target in (first, unwrapped):
            p = sorted(incident(target)-{shared})[0]
            p_edges = {(vertex(z), a) for z, a, _ in plaquette_edges(p)}
            assert marked_edge not in p_edges
            assert p_edges & {first, second} == {edge(target)}
            assert path_exists(vertex(p[0]), {first, second, marked_edge})
            witness_count += 1
    return {"marked_torus_side": length,
            "links": len(all_edges), "excluded_links": len(bad),
            "directed_good_neighbor_pairs": count,
            "matrix_norm_rational_lower": str(norm_lower),
            "representative_loop_paths_checked": witness_count}


def main():
    geometries = flat_pair_checks()
    lower = exact_series_bound()
    rows = []
    for beta in (.25, .5, 1., 2., 4., 16., 64.):
        c = correlation(beta, 256)
        error = abs(c-correlation(beta, 512))
        assert error < 1e-10
        if beta >= 1:
            assert c >= float(lower)
        rows.append({"beta": beta, "correlation": c, "row_sum": 18*c,
                     "quadrature_order_difference": error})
    print(json.dumps({"exact_flat_pair_geometries": geometries,
                      "proved_correlation_lower_beta_ge_1": str(lower),
                      "marker_checks": marker_and_geometry_checks(),
                      "supplementary_quadrature": rows,
                      "physical_mass_gap_proved": False,
                      "lean_verified": False}, indent=2))


if __name__ == "__main__":
    main()
