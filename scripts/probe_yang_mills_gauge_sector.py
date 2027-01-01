#!/usr/bin/env python3
"""Check local geometry and rotation costs used in a gauge-sector bound.

Analytic proof: tmp/ym-next-gauge-sector-plan.txt. These pointwise checks
are not an interacting SU2 spectral computation or a physical mass gap.
"""
from math import ceil, cos, exp, pi, sin
import json

import numpy as np

from probe_yang_mills_pair_obstruction import (
    D, ORIGIN, incident, multiply, plaquette_edges, shift,
)


def inverse(q):
    return (q[0], -q[1], -q[2], -q[3])


def power(q, n):
    out = (1., 0., 0., 0.)
    while n:
        if n & 1:
            out = multiply(out, q)
        q = multiply(q, q)
        n //= 2
    return np.asarray(out)


def action(field, plaquettes, beta):
    result = 0.
    for p in plaquettes:
        value = (1., 0., 0., 0.)
        for x, axis, sign in plaquette_edges(p):
            q = field[x, axis]
            value = multiply(value, q if sign == 1 else inverse(q))
        result += beta*(1-value[0])
    return result


def checks():
    rng = np.random.default_rng(2026111409)
    star = [((ORIGIN, a), True) for a in range(D)]
    star += [((shift(ORIGIN, a, -1), a), False) for a in range(D)]
    star_edges = {e for e, _ in star}
    plaquettes = set().union(*(incident(e) for e in star_edges))
    assert len(star_edges) == 8 and len(plaquettes) == 24
    assert all(len({(x, a) for x, a, _ in plaquette_edges(p)} & star_edges) == 2
               for p in plaquettes)
    all_edges = sorted({(x, a) for p in plaquettes for x, a, _ in plaquette_edges(p)})
    max_root_error = max_invariance_error = max_cost_fraction = 0.
    cases = 0
    for beta in (0., .01, 1., 4., 16., 64.):
        m = max(1, ceil(48*pi*beta))
        assert 48*beta*pi/m <= 1+1e-14
        for theta in (1e-6, .1, 1.2, pi):
            for _ in range(4):
                axis = rng.normal(size=3)
                axis /= np.linalg.norm(axis)
                g = np.r_[cos(theta), sin(theta)*axis]
                root = np.r_[cos(theta/m), sin(theta/m)*axis]
                chord = np.linalg.norm(root-np.array([1., 0., 0., 0.]))
                assert chord <= pi/m+1e-14
                root_error = np.linalg.norm(power(root, m)-g)
                assert root_error < 2e-10
                max_root_error = max(max_root_error, root_error)
                raw = rng.normal(size=(len(all_edges), 4))
                raw /= np.linalg.norm(raw, axis=1)[:, None]
                field = dict(zip(all_edges, raw))
                original = action(field, plaquettes, beta)
                changed = dict(field)
                for k, (e, outgoing) in enumerate(star, start=1):
                    changed[e] = (multiply(root, changed[e]) if outgoing
                                  else multiply(changed[e], inverse(root)))
                    difference = abs(action(changed, plaquettes, beta)-original)
                    cost = 6*k*beta*chord
                    assert difference <= cost+2e-10
                    if cost > 1e-12:
                        max_cost_fraction = max(max_cost_fraction, difference/cost)
                invariance_error = abs(action(changed, plaquettes, beta)-original)
                assert invariance_error < 2e-10
                max_invariance_error = max(max_invariance_error, invariance_error)
                cases += 1
    constant = 16*exp(1)*(1+exp(1/8))
    rates = [{"beta": b, "root_steps": max(1, ceil(48*pi*b)),
              "auxiliary_gauge_dependent_sector_lower_bound":
              1/(constant*max(1, ceil(48*pi*b))**2)}
             for b in (0., 1., 4., 16., 64.)]
    return {"star_links": 8, "incident_plaquettes": 24,
            "pointwise_su2_cases": cases, "root_identity_max_error": max_root_error,
            "full_star_gauge_invariance_max_error": max_invariance_error,
            "max_fraction_of_partial_action_bound": max_cost_fraction,
            "comparison_constant": constant, "auxiliary_sector_rates": rates,
            "physical_sector_gap_proved": False,
            "continuum_mass_gap_proved": False, "lean_verified": False}


if __name__ == "__main__":
    print(json.dumps(checks(), indent=2))
