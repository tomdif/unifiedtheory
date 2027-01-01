#!/usr/bin/env python3
"""Exact full-2D linear-correction residual and continuum Wilson certificate."""
import argparse
from fractions import Fraction as F
import hashlib
import json
from pathlib import Path
import time

import yang_mills_fourier_2d as a

ROOT = Path(__file__).resolve().parents[1]


def interval_record(lo, hi):
    return {'rational': [str(lo), str(hi)],
            'decimal_outward': [a.decimal_out(lo), a.decimal_out(hi, upper=True)]}


def validate_support(pair, cutoff):
    if not isinstance(cutoff, int) or cutoff < 0:
        raise ValueError('Nonnegative integer cutoff required')
    if any(max(abs(x), abs(y)) > cutoff for v in pair for p in v for x, y, _ in p):
        raise ValueError('Coefficient exceeds declared cutoff')


def verify(candidate, initial, subdivisions):
    start = time.perf_counter()
    n, nc = candidate['base_cutoff'], candidate['correction_cutoff']
    times = list(map(F, candidate['times']))
    nodes = [a.read_node(x) for x in candidate['base_nodes']]
    znodes = [a.read_node(x) for x in candidate['correction_nodes']]
    slopes = [[a.read_node(x) for x in pair] for pair in candidate['correction_slopes']]
    if len(times) < 2 or times[0] != 0 or any(t <= s for s, t in zip(times, times[1:])):
        raise ValueError('Invalid time grid')
    if len(nodes) != len(times) or len(znodes) != len(times) or len(slopes) != len(times)-1:
        raise ValueError('Incompatible reconstruction lengths')
    if any(len(pair) != 2 for pair in slopes):
        raise ValueError('Each segment needs two endpoint slopes')
    for node in nodes:
        validate_support(node, n)
    for node in znodes + [x for pair in slopes for x in pair]:
        validate_support(node, nc)
    initial_error = a.pair_add(initial, a.pair_scale(nodes[0], -1))
    if znodes[0] != initial_error:
        raise ValueError('Correction initial value does not equal initial mismatch')
    delta = a.pair_bound(initial_error)
    m = r_low = r_high = s_low = s_high = F(0)
    residual_support, correction_support = set(), set()
    for index, (left, right) in enumerate(zip(times, times[1:])):
        duration = right-left
        v = a.affine(nodes[index], nodes[index+1])
        z = a.hermite(znodes[index], znodes[index+1], *slopes[index], duration)
        # Exact interpolation checks protect continuity and derivative conventions.
        assert a.at_time(z, F(0)) == znodes[index]
        assert a.at_time(z, F(1)) == znodes[index+1]
        zt = [[a.dt(p, duration) for p in vector] for vector in z]
        assert a.at_time(zt, F(0)) == slopes[index][0]
        assert a.at_time(zt, F(1)) == slopes[index][1]
        curvature, gradient = a.geometry(v)
        vt = [[a.dt(p, duration) for p in vector] for vector in v]
        residual = a.pair_add(vt, a.pair_scale(gradient, -1))
        linear_residual = a.pair_add(zt, a.pair_scale(a.linear(v, z, curvature), -1), residual)
        m = max(m, a.vbound(curvature))
        r_low = max(r_low, a.pair_bound(residual, lambda x, y: max(abs(x), abs(y)) <= n))
        r_high = max(r_high, a.pair_bound(residual, lambda x, y: max(abs(x), abs(y)) > n))
        s_low = max(s_low, a.pair_bound(linear_residual, lambda x, y: max(abs(x), abs(y)) <= nc))
        s_high = max(s_high, a.pair_bound(linear_residual, lambda x, y: max(abs(x), abs(y)) > nc))
        residual_support.update((x, y) for vector in residual for p in vector for x, y, _ in p)
        correction_support.update((x, y) for vector in linear_residual for p in vector for x, y, _ in p)
        if index % 4 == 0 or index == len(times)-2:
            print(f'  Exact residuals: segment {index+1}/{len(times)-1}', flush=True)
    r, s = r_low+r_high, s_low+s_high
    duration = times[-1]
    radius = a.choose_radius(delta, duration, m, r)
    slack = a.tube_slack(delta, duration, m, r, radius)
    assert slack > 0
    zeta = a.pair_bound(znodes[-1])
    base_loop = a.loop_enclosure(nodes[-1], subdivisions)
    corrected_loop = a.loop_enclosure(a.pair_add(nodes[-1], znodes[-1]), subdivisions)
    baseline_lo, baseline_hi, _, _ = a.refine(*base_loop['midpoint'],
                                             base_loop['operator_path_error']+4*radius)
    error, error_terms, constants = a.correction_bound(delta, duration, m, r, radius, zeta, s,
                                                       base_loop['trace'])
    lo, hi = corrected_loop['trace']
    corrected_lo, corrected_hi = max(F(-1), lo-error), min(F(1), hi+error)
    if corrected_lo > corrected_hi:
        raise ValueError('Empty corrected interval')
    report = {
        'status': 'PASS', 'base_cutoff': n, 'correction_cutoff': nc,
        'time_segments': len(times)-1, 'duration': str(duration),
        'initial_error': a.bound_record(delta), 'M': a.bound_record(m),
        'R_retained': a.bound_record(r_low), 'R_omitted': a.bound_record(r_high), 'R': a.bound_record(r),
        'S_retained': a.bound_record(s_low), 'S_omitted': a.bound_record(s_high), 'S': a.bound_record(s),
        'rho': a.bound_record(radius), 'strict_tube_slack': a.bound_record(slack),
        'zeta': a.bound_record(zeta),
        'correction_bound': a.bound_record(error),
        'correction_bound_terms': {k: a.bound_record(v) for k, v in error_terms.items()},
        'correction_constants': {k: a.bound_record(v) for k, v in constants.items()},
        'baseline_continuum_interval': interval_record(baseline_lo, baseline_hi),
        'corrected_continuum_interval': interval_record(corrected_lo, corrected_hi),
        'base_connection_trace': interval_record(*base_loop['trace']),
        'corrected_connection_trace': interval_record(*corrected_loop['trace']),
        'base_midpoint_interval': interval_record(*base_loop['midpoint']),
        'corrected_midpoint_interval': interval_record(*corrected_loop['midpoint']),
        'base_path_operator_error': a.bound_record(base_loop['operator_path_error']),
        'corrected_path_operator_error': a.bound_record(corrected_loop['operator_path_error']),
        'corrected_path_trace_error': a.bound_record(corrected_loop['trace_path_error']),
        'width_reduction_factor_lower': a.decimal_out((baseline_hi-baseline_lo)/(corrected_hi-corrected_lo), 6),
        'residual_support_count': len(residual_support),
        'correction_residual_support_count': len(correction_support),
        'max_residual_frequency': max(max(abs(x), abs(y)) for x, y in residual_support),
        'max_correction_residual_frequency': max(max(abs(x), abs(y)) for x, y in correction_support),
        'path_subdivisions_per_side': subdivisions,
        'verification_seconds_diagnostic': time.perf_counter()-start,
    }
    print('  PASS:',report['corrected_continuum_interval']['decimal_outward'],
          'width gain >=',report['width_reduction_factor_lower'],flush=True)
    return report


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--candidate', type=Path, default=ROOT/'data/yang_mills_linear_correction_candidates.json')
    parser.add_argument('--output', type=Path, default=ROOT/'data/yang_mills_linear_correction_audit.json')
    parser.add_argument('--path-subdivisions', type=int, default=256)
    args = parser.parse_args()
    raw = json.loads(args.candidate.read_text())
    if raw['coordinates'] != 'angular_torus_full_2d_su2':
        raise ValueError('Unsupported geometry')
    initial = a.read_node(raw['initial'])
    # Require actual dependence on both coordinates in this benchmark.
    assert a.pair_bound([[a.derivative(p, 0) for p in v] for v in initial]) > 0
    assert a.pair_bound([[a.derivative(p, 1) for p in v] for v in initial]) > 0
    output = {'status': 'IN_PROGRESS', 'candidate_sha256': hashlib.sha256(args.candidate.read_bytes()).hexdigest(),
              'arithmetic': 'Exact rational Fourier/Hermite residuals and outward dyadic path intervals',
              'analytic_dependencies': ['NONABELIAN_WILSON_CERTIFICATE.md',
                                        'WILSON_OBSERVABLE_REFINEMENT.md equation (4)',
                                        'YANG_MILLS_LINEAR_CORRECTION.md midpoint path bound'],
              'geometry': 'Full two-dimensional SU(2) classical heat flow on the angular torus',
              'certificates': []}
    for candidate in raw['candidates']:
        print('Verifying:',candidate['base_cutoff'],len(candidate['times'])-1,candidate['correction_cutoff'],flush=True)
        output['certificates'].append(verify(candidate, initial, args.path_subdivisions))
        args.output.write_text(json.dumps(output, indent=2)+'\n')
    output['status'] = 'PASS'
    args.output.write_text(json.dumps(output, indent=2)+'\n')


if __name__ == '__main__':
    main()
