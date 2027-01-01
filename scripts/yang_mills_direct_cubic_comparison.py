#!/usr/bin/env python3
"""Direct nonlinear cubic-Hermite baseline, with full exact residual checks.

Generation is floating and untrusted. Verification uses only standard-library
integer/rational arithmetic and the previously derived continuum tube theorem.
This is an internal fairer baseline, not a benchmark of a published solver.
"""
import argparse
from fractions import Fraction as F
import hashlib
import json
from pathlib import Path
import time
import yang_mills_fourier_2d as a
from yang_mills_integer_convolution import install, cross_checks
from verify_yang_mills_linear_correction import interval_record, validate_support

ROOT = Path(__file__).resolve().parents[1]
CANDIDATE = ROOT/'data/yang_mills_direct_cubic_candidates.json'
AUDIT = ROOT/'data/yang_mills_direct_cubic_audit.json'


def generate():
    import generate_yang_mills_linear_correction as g
    candidates = []
    for n, step_counts in ((1, [8]), (2, [8]), (3, [8, 32])):
        start = time.perf_counter()
        shape, solution = g.base_solution(n)
        solve_seconds = time.perf_counter()-start
        for steps in step_counts:
            start = time.perf_counter()
            times = [F(i, 10*steps) for i in range(steps+1)]
            nodes = [g.encode(solution.sol(float(t)).reshape(shape)) for t in times]
            nodes[0] = g.encode(g.initial(n), exact_initial=True)
            slopes = [g.encode(g.project(g.geometry(g.field(g.decode(node, n), 6*n+3))[1], n))
                      for node in nodes]
            candidates.append({'cutoff': n, 'times': list(map(str, times)), 'nodes': nodes,
                               'slopes': slopes, 'nonlinear_rhs_evaluations': solution.nfev,
                               'solve_seconds_diagnostic': solve_seconds,
                               'reconstruction_seconds_diagnostic': time.perf_counter()-start})
            print('Generated direct cubic:', n, steps, flush=True)
    CANDIDATE.write_text(json.dumps({'coordinates': 'angular_torus_full_2d_su2',
                                    'initial': g.encode(g.initial(1), exact_initial=True),
                                    'candidates': candidates}, indent=2)+'\n')


def verify(candidate, initial, subdivisions):
    start = time.perf_counter()
    n = candidate['cutoff']
    times = list(map(F, candidate['times']))
    nodes = [a.read_node(x) for x in candidate['nodes']]
    slopes = [a.read_node(x) for x in candidate['slopes']]
    if len(times) < 2 or times[0] != 0 or any(t <= s for s, t in zip(times, times[1:])):
        raise ValueError('Invalid time grid')
    if len(nodes) != len(times) or len(slopes) != len(times):
        raise ValueError('Incompatible reconstruction lengths')
    for node in nodes+slopes:
        validate_support(node, n)
    if nodes[0] != initial:
        raise ValueError('Initial data mismatch')
    m = r_low = r_high = F(0)
    segments = []
    for index, (left, right) in enumerate(zip(times, times[1:])):
        duration = right-left
        v = a.hermite(nodes[index], nodes[index+1], slopes[index], slopes[index+1], duration)
        vt = [[a.dt(p, duration) for p in vec] for vec in v]
        assert a.at_time(v, F(0)) == nodes[index]
        assert a.at_time(v, F(1)) == nodes[index+1]
        assert a.at_time(vt, F(0)) == slopes[index]
        assert a.at_time(vt, F(1)) == slopes[index+1]
        curvature, gradient = a.geometry(v)
        residual = a.pair_add(vt, a.pair_scale(gradient, -1))
        ml = a.vbound(curvature)
        rl = a.pair_bound(residual, lambda x, y: max(abs(x), abs(y)) <= n)
        rh = a.pair_bound(residual, lambda x, y: max(abs(x), abs(y)) > n)
        m, r_low, r_high = max(m, ml), max(r_low, rl), max(r_high, rh)
        segments.append({'M': str(ml), 'R_retained': str(rl), 'R_omitted': str(rh)})
        if index % 4 == 0 or index == len(times)-2:
            print('Direct exact:', n, index+1, '/', len(times)-1, flush=True)
    r = r_low+r_high
    radius = a.choose_radius(F(0), times[-1], m, r)
    slack = a.tube_slack(F(0), times[-1], m, r, radius)
    assert slack > 0
    loop = a.loop_enclosure(nodes[-1], subdivisions)
    lo, hi, _, _ = a.refine(*loop['midpoint'], loop['operator_path_error']+4*radius)
    result = {'status': 'PASS', 'cutoff': n, 'time_segments': len(times)-1,
              'M': a.bound_record(m), 'R_retained': a.bound_record(r_low),
              'R_omitted': a.bound_record(r_high), 'R': a.bound_record(r),
              'rho': a.bound_record(radius), 'strict_tube_slack': a.bound_record(slack),
              'continuum_interval': interval_record(lo, hi),
              'midpoint_interval': interval_record(*loop['midpoint']),
              'path_operator_error': a.bound_record(loop['operator_path_error']),
              'path_trace_error': a.bound_record(loop['trace_path_error']),
              'path_subdivisions_per_side': subdivisions, 'segments': segments,
              'verification_seconds_diagnostic': time.perf_counter()-start}
    print('Direct PASS:', n, len(times)-1, result['continuum_interval']['decimal_outward'], flush=True)
    return result


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('mode', choices=['generate', 'verify'])
    parser.add_argument('--path-subdivisions', type=int, default=256)
    args = parser.parse_args()
    if args.mode == 'generate':
        generate()
        return
    checks = cross_checks()
    install()
    raw = json.loads(CANDIDATE.read_text())
    assert raw['coordinates'] == 'angular_torus_full_2d_su2'
    initial = a.read_node(raw['initial'])
    output = {'status': 'IN_PROGRESS', 'candidate_sha256': hashlib.sha256(CANDIDATE.read_bytes()).hexdigest(),
              'integer_convolution_cross_checks': checks, 'certificates': []}
    for candidate in raw['candidates']:
        output['certificates'].append(verify(candidate, initial, args.path_subdivisions))
        AUDIT.write_text(json.dumps(output, indent=2)+'\n')
    output['status'] = 'PASS'
    AUDIT.write_text(json.dumps(output, indent=2)+'\n')


if __name__ == '__main__':
    main()
