#!/usr/bin/env python3
"""Exact algebra/geometry checks for the four-link Wilson block argument.

The analytical proof is in tmp/ym-next-plaquette-block-plan.txt.
No continuum mass gap or Lean verification is asserted.
"""
from fractions import Fraction
import json
import math

import sympy as s

from probe_yang_mills_pair_obstruction import (
    BASIS, ONE, ORIGIN, ZERO, correlation_bounds, fifth_roots, incident,
    partners, plaquette_edges, real_loop,
)


def exact_geometry_and_exterior():
    plaquette = (ORIGIN, 0, 1)
    block = [(x, a) for x, a, _ in plaquette_edges(plaquette)]
    touching = set().union(*(incident(e) for e in block))
    assert len(block) == 4 and len(touching) == 21
    exterior = {}
    witness = None
    for target in block:
        for root, p in zip(fifth_roots(), sorted(incident(target)-{plaquette})):
            private, = [(x, a) for x, a, _ in plaquette_edges(p)
                        if a == target[1] and (x, a) != target]
            assert private not in exterior and private not in block
            assert sum(private in {(x, a) for x, a, _ in plaquette_edges(q)}
                       for q in touching) == 1
            exterior[private] = root
            if target == block[0] and root == ONE:
                witness = p
    assert len(exterior) == 20 and witness is not None
    coefficients = 0
    for target in block:
        for basis in BASIS:
            field = dict(exterior)
            field.update({e: ZERO for e in block})
            field[target] = basis
            residual = sum(real_loop(p, field) for p in touching)
            residual -= real_loop(plaquette, field)
            assert s.simplify(residual) == 0
            coefficients += 1
    for basis in BASIS:
        field = dict(exterior)
        field[block[0]] = basis
        assert s.simplify(real_loop(witness, field)-basis[0]) == 0

    first = (ORIGIN, 0)
    assert len(incident(first)) == 6 and len(partners(first)) == 18
    assert all(len(incident(first) & incident(other)) == 1
               for other in partners(first))
    return {"block_links": 4, "touching_plaquettes": 21,
            "private_exterior_edges": 20,
            "exact_cancellation_coefficients": coefficients,
            "plaquettes_per_link": 6, "neighbors_per_link": 18}


def exact_two_dimensional_sector():
    a, lam = s.symbols("a lam", real=True)
    matrix = s.Matrix([[1, -3*a], [-a, 3]])
    gram = s.Matrix([[1, a], [a, 1]]) / 4
    assert gram*matrix == matrix.T*gram
    assert s.expand((matrix-lam*s.eye(2)).det()
                    - (lam**2-4*lam+3*(1-a**2))) == 0
    beta = Fraction(8, 5)
    lower, upper = correlation_bounds(beta)
    assert lower**2 > Fraction(13, 108)
    approximation = float((lower+upper)/2)
    return {"beta_for_exact_obstruction": str(beta),
            "A_beta_approximation": approximation,
            "block_gap_upper_approximation": 2-math.sqrt(1+3*approximation**2),
            "block_threshold": "5/6",
            "strict_threshold_failure_certified_rationally": True}


if __name__ == "__main__":
    print(json.dumps({"geometry": exact_geometry_and_exterior(),
                      "conditional_sector": exact_two_dimensional_sector(),
                      "comparison_positive_for_beta_below": math.log(6/5)/2,
                      "physical_continuum_gap_proved": False,
                      "lean_verified": False}, indent=2))
