#!/usr/bin/env python3
"""Checks for the overlapping weighted-block argument; no Yang--Mills gap.

The analytic proof is in tmp/ym-next-weighted-block-plan.txt. The small
Ising matrices test the abstract operator inequalities, not SU2 physics.
"""
from itertools import product
from math import cos, pi, sin, tan
import json

import numpy as np

from probe_yang_mills_pair_obstruction import (
    D, ORIGIN, incident, partners, plaquette_edges,
)


def formula(n):
    theta = pi/(n+1)
    retained = (2/(tan(theta/2)**2*n*(n+1)))**4
    deficit = 3*(1-cos(theta))*(5+cos(theta))
    return retained, deficit


def geometry_checks():
    orientations_checked = 0
    interaction_counts = []
    for n in range(1, 7):
        theta = pi/(n+1)
        weights = {x: float(np.prod([sin((v+1)*theta) for v in x]))
                   for x in product(range(n), repeat=D)}
        first = sum(weights.values())
        second = sum(w*w for w in weights.values())
        retained, deficit = formula(n)
        assert abs(first-(1/tan(theta/2))**4) < 1e-9
        assert abs(second-((n+1)/2)**4) < 1e-9
        assert abs(first*first/(n**4*second)-retained) < 1e-11
        for axis in range(D):
            direct = 0.
            for offset, _ in partners((ORIGIN, axis)):
                overlap = sum(w*weights.get(tuple(x[j]+offset[j] for j in range(D)), 0.)
                              for x, w in weights.items())
                direct += 1-overlap/second
            assert abs(direct-deficit) < 1e-10
            orientations_checked += 1
        if n <= 4:
            block = {(x, a) for x in weights for a in range(D)}
            touching = set().union(*(incident(e) for e in block))
            multiplicities = [len({(x, a) for x, a, _ in plaquette_edges(p)} & block)
                              for p in touching]
            multi = sum(k >= 2 for k in multiplicities)
            single = sum(k == 1 for k in multiplicities)
            assert multi == 6*n**4 and single == 12*n**3
            interaction_counts.append({"side": n, "multi_link_plaquettes": multi,
                                       "single_link_plaquettes": single})
    return {"orientation_cases": orientations_checked,
            "product_reference_geometry": interaction_counts}


def finite_operator_checks(coupling):
    # Inhomogeneous fields deliberately avoid relying on translation symmetry
    # of a chosen state or of the Gibbs measure in the lower comparison.
    sites, block_length = 6, 3
    states = np.array(list(product((-1., 1.), repeat=sites)))
    fields = .12*np.sin(np.arange(sites)+.3)
    logp = coupling*np.sum(states*np.roll(states, -1, axis=1), axis=1)+states@fields
    p = np.exp(logp-logp.max())
    p /= p.sum()
    dimension = len(p)
    projections = []
    for i in range(sites):
        expectation = np.zeros((dimension, dimension))
        bit = 1 << (sites-1-i)
        for x in range(dimension):
            if x & bit:
                continue
            y = x ^ bit
            vector = np.sqrt(p[[x, y]]/(p[x]+p[y]))
            expectation[np.ix_([x, y], [x, y])] = np.outer(vector, vector)
        h = np.eye(dimension)-expectation
        assert np.linalg.norm(h@h-h) < 1e-12
        projections.append(h)
    assert np.linalg.norm(projections[0]@projections[2]
                          - projections[2]@projections[0]) < 1e-12
    H = sum(projections)
    weights = np.sin(pi*np.arange(1, block_length+1)/(block_length+1))
    first, second = sum(weights), weights@weights
    A = np.zeros_like(H)
    gamma = 1.
    for z in range(sites):
        B = sum(projections[(z+j) % sites] for j in range(block_length))
        W = sum(weights[j]*projections[(z+j) % sites] for j in range(block_length))
        ev = np.linalg.eigvalsh(B)
        gamma = min(gamma, min(ev[ev > 1e-9]))
        A += W@W
    deficit = 2*(1-cos(pi/(block_length+1)))  # one-dimensional neighbor graph
    lower_min = min(np.linalg.eigvalsh(A-gamma*first*first/block_length*H))
    upper_min = min(np.linalg.eigvalsh(second*(H@H+deficit*H)-A))
    assert lower_min > -1e-10 and upper_min > -1e-10
    ev = np.linalg.eigvalsh(H)
    actual_gap = min(ev[ev > 1e-9])
    certificate = gamma*first*first/(block_length*second)-deficit
    assert actual_gap+1e-10 >= certificate
    return {"coupling": coupling, "block_gap": gamma,
            "certificate": certificate, "actual_gap": actual_gap,
            "lower_comparison_min_eigenvalue": lower_min,
            "upper_comparison_min_eigenvalue": upper_min}


if __name__ == "__main__":
    rows = []
    for n in (12, 18, 32, 64, 128, 256):
        retained, deficit = formula(n)
        rows.append({"side": n, "retained_factor": retained,
                     "weighted_block_threshold": deficit/retained,
                     "previous_block_threshold": 18/n-3/n**2})
    print(json.dumps({"geometry": geometry_checks(),
                      "abstract_operator_checks": [finite_operator_checks(b) for b in (0., .2, .7)],
                      "thresholds": rows,
                      "asymptotic_n_squared_threshold": 9*pi**10/4096,
                      "physical_mass_gap_proved": False,
                      "lean_verified": False}, indent=2))
