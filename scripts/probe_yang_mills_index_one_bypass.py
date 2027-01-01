#!/usr/bin/env python3
"""Exact interval acceptance of a below-saddle polygonal Wilson path.

The numerical descent only proposes normalized integer vertices. Each
geodesic segment is bounded using the global Hessian norm, and the final
vertices are joined to exactly flat fields with commuting torons.
"""
from fractions import Fraction as F
import json
import math
from pathlib import Path
import numpy as np
from probe_yang_mills_reflection_critical import lattice
from probe_yang_mills_linearized_blocking import qmul as nqmul, qinv as nqinv
from probe_yang_mills_reflection_certificate import qmul, qinv, normalize
from probe_yang_mills_stable_flux_holonomy import Interval as I, SCALE

ROOT = Path(__file__).resolve().parents[1]
ZERO, ONE = I.integer(0), I.integer(1)
POINT_SCALE = 10**14
THRESHOLD = F(42586013, 10000000)


def isum(values):
    result = ZERO
    for value in values:
        result = result+value
    return result


def rational_field(rows):
    return [normalize([I.integer(int(x)) for x in row]) for row in rows]


def action(field, faces):
    result = ZERO
    for face in faces:
        a, b, c, d = [field[int(e)] for e in face]
        hol = qmul(qmul(qmul(a, b), qinv(c)), qinv(d))
        result = result+ONE-hol[0]
    return result


def chord_squared(a, b):
    return isum((x-y)*(x-y) for qa, qb in zip(a, b) for x, y in zip(qa, qb))


def exponential(v):
    squared = isum(x*x for x in v)
    cosine, sinc, power = ZERO, ZERO, ONE
    for k in range(9):
        cosine = cosine+power/I.integer(math.factorial(2*k))
        sinc = sinc+power/I.integer(math.factorial(2*k+1))
        power = -power*squared
    # Here ||v||<=1/500. Both alternating-series tails are <10^-40.
    assert squared.hi*250000 <= SCALE+1000
    remainder = I(-1, 1)
    cosine, sinc = cosine+remainder, sinc+remainder
    return [cosine]+[sinc*x for x in v]


def floating_action(field, faces):
    v = field[faces]
    h = nqmul(nqmul(nqmul(v[:, 0], v[:, 1]), nqinv(v[:, 2])), nqinv(v[:, 3]))
    return float(np.sum(1-h[:, 0]))


def propose(sign, faces):
    saved = np.load(ROOT/f'tmp/ym-index-one-exit-{sign}.npz')
    path = saved['path']
    selected = [0]
    cache = {}

    def energy(i):
        if i not in cache:
            cache[i] = floating_action(path[i], faces)
        return cache[i]

    while selected[-1] < len(path)-1:
        start = selected[-1]

        def admissible(j):
            upper = max(energy(start), energy(j))+5*np.sum((path[j]-path[start])**2)
            return upper < float(THRESHOLD)-1e-8

        assert admissible(start+1)
        step = 1
        while start+2*step < len(path) and admissible(start+2*step):
            step *= 2
        target = min(len(path)-1, start+2*step)
        if admissible(target):
            selected.append(target)
        else:
            selected.append(start+step)
    return dict(sign=sign, source_indices=selected,
        integer_vertices=np.rint(path[selected]*POINT_SCALE).astype(np.int64).tolist(),
        integer_gauges=np.rint(saved['gauges']*POINT_SCALE).astype(np.int64).tolist(),
        integer_axis=np.rint(saved['axis']*POINT_SCALE).astype(np.int64).tolist(),
        integer_angles=np.rint(saved['angles']*POINT_SCALE).astype(np.int64).tolist())


def check_branch(proposal, field_certificate, faces, sites, edges, targets):
    fields = [rational_field(rows) for rows in proposal['integer_vertices']]
    actions = [action(field, faces) for field in fields]
    threshold_integer = THRESHOLD.numerator*SCALE//THRESHOLD.denominator
    assert max(s.hi for s in actions) < threshold_integer
    bounds = []
    for a, b, sa, sb in zip(fields[:-1], fields[1:], actions[:-1], actions[1:]):
        squared = chord_squared(a, b)
        upper = max(sa.hi, sb.hi)+5*squared.hi
        assert upper < threshold_integer
        bounds.append(upper)

    base = rational_field(field_certificate['integer_field'])
    frame = field_certificate['augmented_certificate']
    column = [I.integer(row[0]) for row in frame['integer_frame']]
    norm = isum(x*x for x in column).sqrt()
    vector = [x/norm for x in column]
    increments = [[I.integer(proposal['sign'])*x/I.integer(500)
                   for x in vector[3*e:3*e+3]] for e in range(len(base))]
    exit_field = [qmul(exponential(v), q) for v, q in zip(increments, base)]
    exit_error_squared = chord_squared(fields[0], exit_field)
    assert exit_error_squared.hi*10**20 < SCALE

    # The normalized rational first eigenframe column has H-Rayleigh <-4/5.
    rayleigh_upper = F(frame['integer_eigenvalues'][0], frame['matrix_scale'])
    rayleigh_upper += 2*F(frame['eigenframe_residual_bound'])+F(frame['matrix_rounding_error'])
    assert rayleigh_upper < -F(4, 5)
    radius = F(field_certificate['contraction_certificate']['coordinate_radius'])
    assert -F(4, 5)+96*(radius+F(1, 500)) < -F(3, 5)

    gauges = rational_field(proposal['integer_gauges'])
    axis = normalize([I.integer(x) for x in proposal['integer_axis']])
    circles = [normalize([I.integer(x) for x in row]) for row in proposal['integer_angles']]
    winds = [[circle[0]]+[circle[1]*v for v in axis] for circle in circles]
    identity = [ONE, ZERO, ZERO, ZERO]
    flat = []
    for x in sites:
        for mu in range(3):
            e = edges[x, mu]
            w = winds[mu] if x[mu] == 3 else identity
            flat.append(qmul(qmul(qinv(gauges[e//3]), w), gauges[int(targets[e])]))
    # This field is exactly flat algebraically. No approximate-zero test.
    end_squared = chord_squared(fields[-1], flat)
    flat_join_bound = 20*end_squared.hi
    assert flat_join_bound < threshold_integer

    geometric = field_certificate['geometric_certificate']
    s0lower, s0upper = [F(int(x), SCALE) for x in geometric['action_interval']]
    error = F(1, 10**11)*radius+8*radius**2
    assert s0lower-error-THRESHOLD > F(1, 10**6)
    # Actual p-centered exit is below S(p)-3 delta^2/10. Joining
    # it to the rational exit costs at most 2(2r)^2 by semiconvexity.
    assert 2*F(1, 10**10) < radius
    actual_exit_upper = s0upper+error-F(3, 10)*F(1, 500)**2
    initial_bridge_upper = max(actual_exit_upper, F(actions[0].hi, SCALE))+8*radius**2
    assert initial_bridge_upper < THRESHOLD
    return dict(sign=proposal['sign'], number_of_vertices=len(fields),
        segment_upper_numerators=[str(v) for v in bounds],
        maximum_segment_upper=str(F(max(bounds), SCALE)),
        flat_join_upper=str(F(flat_join_bound, SCALE)),
        exact_exponential_exit_chord_error_squared_upper=str(F(exit_error_squared.hi, SCALE)),
        initial_bridge_upper=str(initial_bridge_upper),
        initial_action_upper=str(F(actions[0].hi, SCALE)),
        final_action_upper=str(F(actions[-1].hi, SCALE)))


def main():
    import argparse
    parser = argparse.ArgumentParser()
    parser.add_argument('--verify-only', action='store_true')
    args = parser.parse_args()
    sites, edges, faces, targets, _ = lattice(4)
    certificate = json.loads((ROOT/'tmp/ym-index-one-exact-certificate.json').read_text())
    output = ROOT/'tmp/ym-index-one-bypass-certificate.json'
    if args.verify_only:
        saved = json.loads(output.read_text())
        proposals = saved['proposals']
    else:
        proposals = [propose(sign, faces) for sign in (-1, 1)]
    reports = []
    for proposal in proposals:
        report = check_branch(proposal, certificate, faces, sites, edges, targets)
        reports.append(report)
        print(json.dumps({k: v for k, v in report.items() if k != 'segment_upper_numerators'}), flush=True)
    data = dict(status='PASS', threshold=str(THRESHOLD), saddle_action_margin='1/1000000',
        interval_scale=str(SCALE), proposals=proposals, reports=reports,
        below_saddle_exit_connection_certified=True,
        actual_low_eigenform_exclusion_proved_by_interval_checker=False,
        exclusion_requires_separate_analytical_argument=True, global_auxiliary_gap_proved=False,
        physical_mass_gap_proved=False, lean_formalized=False)
    if args.verify_only:
        assert data == saved
    else:
        output.write_text(json.dumps(data, indent=2)+'\n')
    print(json.dumps(dict(status='PASS', verify_only=args.verify_only,
        vertices=sum(r['number_of_vertices'] for r in reports),
        below_saddle_exit_connection_certified=True, physical_mass_gap_proved=False)), flush=True)


if __name__ == '__main__':
    main()
