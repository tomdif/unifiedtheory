#!/usr/bin/env python3
"""Audit a proposed Haar-resolvent iteration of Wilson loop equations.

Exact Haar moments and lattice incidence certify the norm calculation.
Quaternion jets check orientations and Casimir normalization independently.
This does not test a physical mass gap, an interacting-measure norm, or an
infinite-volume limit. See tmp/ym-next-loop-resolvent-audit.txt for the proof.
"""
from fractions import Fraction as Q
from itertools import combinations, product
import json
import math

import numpy as np

from probe_yang_mills_covariant_noise import geometry
from probe_yang_mills_energy_generator import gradients, edge_word, word_value
from probe_yang_mills_nonflat_hessian import jet, mul, inv


def exact_haar_moments():
    # Vertices of the regular 24-cell: exact S^3 moments through degree four.
    points = []
    for i in range(4):
        for sign in (-1, 1):
            x = [Q(0)] * 4
            x[i] = Q(sign)
            points.append(tuple(x))
    points += [tuple(Q(s, 2) for s in signs)
               for signs in product((-1, 1), repeat=4)]
    for degree in range(5):
        for powers in product(range(degree + 1), repeat=4):
            if sum(powers) != degree:
                continue
            actual = sum(math.prod(x[i] ** powers[i] for i in range(4))
                         for x in points) / 24
            if any(k % 2 for k in powers):
                expected = Q(0)
            else:
                numerator = math.prod(math.prod(range(1, k, 2)) for k in powers)
                denominator = math.prod(range(4, 4 + degree, 2))
                expected = Q(numerator, denominator)
            assert actual == expected, (powers, actual, expected)
    moment2 = sum(x[0] ** 2 for x in points) / 24
    centered_self_mean = sum(1 - 4*x[0]**2 for x in points) / 24
    centered_self_norm2 = sum((1 - 4*x[0]**2)**2 for x in points) / 24
    shared_gamma_norm2 = sum(
        sum(x[i]*y[i] for i in range(1, 4))**2
        for x in points for y in points) / (24*24)
    assert moment2 == Q(1, 4)
    assert centered_self_mean == 0
    assert centered_self_norm2 == 1
    assert shared_gamma_norm2 == Q(3, 16)
    return moment2, centered_self_norm2, shared_gamma_norm2


def incidence_certificates():
    # An edge occurring in q but neither p nor r kills the cross term by
    # its independent Haar integral. Translation/permutation symmetry covers
    # all p; sample all six planes and two translated anchors explicitly.
    counts = []
    for side in (4, 5, 6):
        _, _, faces, _ = geometry(side)
        sets = [set(map(int, face)) for face in faces]
        incident = {}
        for q, links in enumerate(sets):
            for edge in links:
                incident.setdefault(edge, set()).add(q)
        for p in list(range(6)) + list(range(len(faces)-6, len(faces))):
            neighbors = set.union(*(incident[e] for e in sets[p])) - {p}
            assert len(neighbors) == 20
            assert all(len(sets[q] & sets[p]) == 1 for q in neighbors)
            for q, r in combinations(neighbors, 2):
                assert sets[q] - (sets[p] | sets[r])
                assert sets[r] - (sets[p] | sets[q])
            counts.append(len(neighbors))
    return len(counts), len(counts)*math.comb(20, 2)


def quaternion_checks():
    rng = np.random.default_rng(2026111457)
    _, edges, faces, _ = geometry(4)
    max_error = 0.
    for trial in range(12):
        field = rng.normal(size=(len(edges), 4))
        field /= np.linalg.norm(field, axis=1, keepdims=True)
        hol, grad, total = gradients(field, faces)
        p = trial
        adjacent = [q for q in range(len(faces))
                    if q != p and set(faces[q]) & set(faces[p])]
        drift = float(np.sum(grad[p] * total[faces[p]]))
        decomposed = 4*(1-hol[p, 0]**2)
        for q in adjacent:
            e, = set(faces[p]) & set(faces[q])
            wp = edge_word(faces[p], e, 1)
            wq = edge_word(faces[q], e, -1)
            # Re(PQ) - Re(U P) Re(Q U^-1) is the local Gamma term.
            joined = word_value(field, wp[1:] + wq[:-1])[0]
            decomposed += joined - hol[p, 0]*hol[q, 0]
        max_error = max(max_error, abs(drift-decomposed))
        assert abs(drift-decomposed) < 4e-14
        lap_w, lap_chi = 0., 0.
        for slot in range(4):
            for axis in range(3):
                h = np.zeros((4, 3))
                h[slot, axis] = 1
                js = [jet(u, v) for u, v in zip(field[faces[p]], h)]
                j = mul(mul(mul(js[0], js[1]), inv(js[2])), inv(js[3]))
                w, dw, ddw = (float(v[0]) for v in j)
                lap_w += ddw
                lap_chi += 8*(dw*dw+w*ddw)
        err = max(abs(lap_w+12*hol[p, 0]),
                  abs(lap_chi+32*(4*hol[p, 0]**2-1)))
        max_error = max(max_error, err)
        assert err < 3e-13
    return 12, max_error


def main():
    variance, self_variance, neighbor_variance = exact_haar_moments()
    plaquettes, cross_terms = incidence_certificates()
    cases, error = quaternion_checks()
    drift_variance = self_variance + 20*neighbor_variance
    norm_ratio_squared = drift_variance / (12**2*variance)
    assert drift_variance == Q(19, 4)
    assert norm_ratio_squared == Q(19, 144)
    print(json.dumps({
        'status': 'passed',
        'haar_plaquette_variance': str(variance),
        'centered_drift_variance': str(drift_variance),
        'squared_norm_ratio': str(norm_ratio_squared),
        'beta_at_which_this_norm_cannot_contract': 12/math.sqrt(19),
        'incidence_plaquettes_checked': plaquettes,
        'cross_term_edge_certificates': cross_terms,
        'quaternion_cases': cases,
        'max_quaternion_error': error,
        'physical_gap_proved': False,
        'interacting_measure_contraction_decided': False,
        'lean_verified': False,
    }, indent=2))


if __name__ == '__main__':
    main()
