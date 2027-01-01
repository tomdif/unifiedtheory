#!/usr/bin/env python3
"""Exact interval trial-action certificate for an irreducible critical sector.

The specified N=8 field is a TRIAL, not the critical minimizer. Compact
symmetry minimization and the parity obstruction are the analytical proof.
"""
from collections import Counter
from fractions import Fraction
import itertools
import json
from pathlib import Path

from probe_yang_mills_reflection_critical import lattice
from probe_yang_mills_stable_flux_holonomy import Interval as I, SCALE

ROOT = Path(__file__).resolve().parents[1]
ZERO, ONE, TWO = [I.integer(i) for i in range(3)]


def qmul(a, b):
    return [a[0]*b[0]-a[1]*b[1]-a[2]*b[2]-a[3]*b[3],
            a[0]*b[1]+a[1]*b[0]+a[2]*b[3]-a[3]*b[2],
            a[0]*b[2]-a[1]*b[3]+a[2]*b[0]+a[3]*b[1],
            a[0]*b[3]+a[1]*b[2]-a[2]*b[1]+a[3]*b[0]]


def qinv(a):
    return [a[0], -a[1], -a[2], -a[3]]


def normalize(a):
    squared = ZERO
    for x in a:
        squared = squared+x*x
    norm = squared.sqrt()
    assert norm.lo > 0
    return [x/norm for x in a]


def face_orbits(n):
    remaining = set()
    for x in itertools.product(range(n), repeat=3):
        for mu, nu in itertools.combinations(range(3), 2):
            remaining.add(tuple((2*x[j]+int(j == mu)+int(j == nu)) % (2*n) for j in range(3)))
    sizes = []
    while remaining:
        center = min(remaining)
        orbit = {tuple((s[j]*center[p[j]]) % (2*n) for j in range(3))
                 for p in itertools.permutations(range(3))
                 for s in itertools.product((-1, 1), repeat=3)}
        assert orbit <= remaining
        remaining.difference_update(orbit)
        sizes.append(len(orbit))
    assert sum(sizes) == 3*n**3 and min(sizes) >= 12
    return dict(count=len(sizes), minimum=min(sizes), size_histogram=dict(Counter(sizes)))


def trial_action():
    n = 8
    sites, _, faces, targets, _ = lattice(n)
    r = TWO.sqrt()/TWO
    cosine = [ONE, r, ZERO, -r, -ONE, -r, ZERO, r]
    sine = [ZERO, r, ONE, r, ZERO, -r, -ONE, -r]
    gauges = []
    for x in sites:
        q = [-TWO+cosine[x[0]]+cosine[x[1]]+cosine[x[2]],
             sine[x[0]], sine[x[1]], sine[x[2]]]
        gauges.append(normalize(q))
    field = []
    for e, target in enumerate(targets):
        p = qmul(gauges[e//3], qinv(gauges[int(target)]))
        p[0] = p[0]+ONE
        field.append(normalize(p))
    action = ZERO
    for face in faces:
        a, b, c, d = [field[int(e)] for e in face]
        hol = qmul(qmul(qmul(a, b), qinv(c)), qinv(d))
        action = action+(ONE-hol[0])
    assert action.lo > 0
    assert 4*action.hi < 23*SCALE  # S_trial<23/4<6 exactly.
    assert Fraction(23, 4)/12 == Fraction(23, 48) < Fraction(1, 2)
    return dict(side=n, interval_scale=str(SCALE),
                action_lower_numerator=str(action.lo), action_upper_numerator=str(action.hi),
                certified_action_upper='23/4',
                minimizer_face_action_upper='23/48',
                minimizer_face_real_part_lower='25/48')


def main():
    orbits = {str(n): face_orbits(n) for n in (4, 6, 8, 12, 16)}
    action = trial_action()
    pi_upper = Fraction(22, 7)
    threshold = 2048
    assert 108*pi_upper**4/threshold < 6
    parity = []
    for v in itertools.product((0, 1), repeat=3):
        parity.append(1 if v == (0, 0, 0) else -1)
    assert sum(s < 0 for s in parity) % 2 == 1
    data = dict(status='PASS', exact_trial_certificate=action,
                face_orbits=orbits, fixed_point_signs=parity,
                analytical_even_side_threshold=threshold,
                analytical_trial_bound='108*pi^4/N',
                finite_n8_irreducible_critical_existence='analytical compactness consequence',
                critical_minimizer_explicitly_computed=False,
                morse_index_certified=False, physical_mass_gap_proved=False,
                global_auxiliary_gap_proved=False, lean_formalized=False)
    output = ROOT/'tmp/ym-reflection-existence-certificate.json'
    output.write_text(json.dumps(data, indent=2)+'\n')
    print(json.dumps(data), flush=True)


if __name__ == '__main__':
    main()
