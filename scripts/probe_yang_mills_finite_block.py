#!/usr/bin/env python3
"""Check algebra and geometry of the finite-block attempt, not a mass gap."""
from itertools import combinations, product
import json

import sympy as s


def differential_identities():
    theta, kappa, a = s.symbols("theta kappa a", real=True)
    psi = s.sin(theta) * s.exp(a * kappa * s.cos(theta))
    drift = 2 * s.cot(theta) - kappa * s.sin(theta)
    angular = (-s.diff(psi, theta, 2) - drift * s.diff(psi, theta)
               + 2 * psi / s.sin(theta) ** 2) / psi
    expected = (3 + (5 * a + 1) * kappa * s.cos(theta)
                - a * (a + 1) * kappa ** 2 * s.sin(theta) ** 2)
    assert s.trigsimp(s.expand_trig(angular - expected)) == 0
    radial = angular + kappa * s.cos(theta)
    radial_expected = expected + kappa * s.cos(theta)
    assert s.trigsimp(s.expand_trig(radial - radial_expected)) == 0
    for expr, choice, remainder in (
        (expected, -s.Rational(1, 5), s.Rational(4, 25)),
        (radial_expected, -s.Rational(2, 5), s.Rational(6, 25)),
    ):
        assert s.simplify(expr.subs(a, choice)
                          - 3 - remainder * kappa ** 2 * s.sin(theta) ** 2) == 0
    return 2


def neighbors(dimension):
    origin = (0,) * dimension
    selected = (origin, 0)
    partners = set()
    add = lambda x, y: tuple(a + b for a, b in zip(x, y))
    for base in product(range(-1, 2), repeat=dimension):
        for axis_a, axis_b in combinations(range(dimension), 2):
            ea = tuple(int(i == axis_a) for i in range(dimension))
            eb = tuple(int(i == axis_b) for i in range(dimension))
            plaquette = {(base, axis_a), (add(base, ea), axis_b),
                         (add(base, eb), axis_a), (base, axis_b)}
            if selected in plaquette:
                partners.update(plaquette - {selected})
    assert len(partners) == 6 * (dimension - 1)
    return partners


def incidence_deficits():
    rows = []
    for dimension in range(2, 6):
        partners = neighbors(dimension)
        for n in (1, 2, 3, 4, 8, 18, 32, 64):
            deficit = sum(n ** dimension - s.prod(max(n - abs(v), 0)
                                                 for v in base)
                          for base, _ in partners)
            expected = ((dimension - 1)
                        * (6 * n ** (dimension - 1) - n ** (dimension - 2)))
            assert deficit == expected
            rows.append({"dimension": dimension, "n": n,
                         "exact_deficit_numerator": int(deficit),
                         "denominator": n ** dimension})
    return rows


if __name__ == "__main__":
    identities = differential_identities()
    rows = incidence_deficits()
    print(json.dumps({"differential_identities": identities,
                      "exact_geometry_cases": len(rows),
                      "geometry": rows,
                      "interacting_block_gap_certified": False,
                      "lean_verified": False,
                      "physical_mass_gap_proved": False}))
