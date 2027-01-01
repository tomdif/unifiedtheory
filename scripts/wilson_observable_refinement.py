#!/usr/bin/env python3
"""Refine a certified SU(2) transport error using unit-quaternion geometry.

Does not alter the original certificate. All new bounds are rational, with
outward square roots computed using integer isqrt. See the companion note.
"""
from fractions import Fraction as F
import hashlib
import json
from math import isqrt
from pathlib import Path

from verify_yang_mills_wilson_certificate import decimal_out, qexp, qmul, IV

ROOT = Path(__file__).resolve().parents[1]


def sqrt_upper(x, bits=100):
    x = F(x)
    if x < 0:
        raise ValueError('Negative square-root argument')
    scale = 1 << bits
    y = x*scale**2
    root = isqrt(y.numerator//y.denominator)
    if F(root**2) < y:
        root += 1
    result = F(root, scale)
    assert result >= 0 and result**2 >= x
    return result


def refine(lo, hi, eta):
    """eta bounds operator/chordal distance from an exact SU(2) reference."""
    lo, hi = max(F(-1), F(lo)), min(F(1), F(hi))
    eta = F(eta)
    if lo > hi or eta < 0:
        raise ValueError('Invalid trace interval or distance bound')
    min_abs = F(0) if lo <= 0 <= hi else min(abs(lo), abs(hi))
    max_abs = max(abs(lo), abs(hi))
    sigma = sqrt_upper(1-min_abs**2)
    geometric_error = sigma*eta + max_abs*eta**2/2
    error = min(eta, geometric_error)
    return max(F(-1), lo-error), min(F(1), hi+error), sigma, error


def rational_quaternion(v):
    """Stereographic parametrization of S^3, entirely rational."""
    norm = sum(x*x for x in v)
    return [(1-norm)/(1+norm)] + [2*x/(1+norm) for x in v]


def self_checks():
    count = 0
    for i in range(31):
        x = F(i, 17)
        y = sqrt_upper(x)
        assert y*y >= x and (y-F(1, 1 << 100))**2 < x if x > 0 else y == 0
        count += 1
    points = [rational_quaternion([F(i, 13), F(i*i % 11, 17), F(i % 5, 19)])
              for i in range(-7, 8)]
    for p in points:
        assert sum(x*x for x in p) == 1
        for q in points:
            d2 = sum((x-y)**2 for x, y in zip(p, q))
            eta = sqrt_upper(d2)
            lo, hi, _, _ = refine(p[0], p[0], eta)
            assert lo <= q[0] <= hi
            count += 1
    # At the identity the exact squared-chord identity is attained.
    for q in points:
        d2 = (q[0]-1)**2 + sum(x*x for x in q[1:])
        assert 1-q[0] == d2/2
        count += 1
    return count


def constant_loop(a, b):
    # Unit rectangular loop for A1=a E1 and A2=b E2.
    u = [IV(1), IV(0), IV(0), IV(0)]
    for v in ([IV(a), IV(0), IV(0)], [IV(0), IV(b), IV(0)],
              [IV(-a), IV(0), IV(0)], [IV(0), IV(-b), IV(0)]):
        u = qmul(u, qexp(v))
    return u[0].bounds()


def main():
    manifest_path = ROOT/'data/nonabelian_wilson_certificate_verification.json'
    manifest = json.loads(manifest_path.read_text())
    for path, digest in manifest['sha256'].items():
        if hashlib.sha256((ROOT/path).read_bytes()).hexdigest() != digest:
            raise ValueError(f'Original certificate dependency changed: {path}')
    audit_path = ROOT/'data/yang_mills_wilson_certificate_audit.json'
    audit = json.loads(audit_path.read_text())
    checks = self_checks()
    results = []
    for c in audit['certificates']:
        lo, hi = map(F, c['midpoint_trace_interval'])
        eta = 4*F(c['tube_radius']['rational']) + F(c['path_quadrature_error']['rational'])
        new_lo, new_hi, sigma, error = refine(lo, hi, eta)
        old_lo, old_hi = map(F, c['continuum_trace_interval'])
        assert old_lo <= new_lo <= new_hi <= old_hi
        result = {
            'cutoff': c['cutoff'], 'time_segments': c['time_segments'],
            'transport_distance_bound': str(eta), 'trace_sensitivity_upper': str(sigma),
            'trace_error_bound': str(error),
            'refined_continuum_interval': [str(new_lo), str(new_hi)],
            'refined_decimal_outward': [decimal_out(new_lo), decimal_out(new_hi, upper=True)],
            'width_reduction_factor_lower': decimal_out((old_hi-old_lo)/(new_hi-new_lo), 6),
            'status': 'PASS',
        }
        results.append(result)
        print('N=',c['cutoff'],'steps=',c['time_segments'],result['refined_decimal_outward'],
              'width factor >=',result['width_reduction_factor_lower'])
    # Same curvature 2ab E3, but distinct contractible-loop Wilson traces.
    a1, b1, a2, b2 = F(1, 2), F(1, 2), F(1), F(1, 4)
    assert a1*b1 == a2*b2
    loop1, loop2 = constant_loop(a1, b1), constant_loop(a2, b2)
    assert loop1[1] < loop2[0]
    gap = loop2[0]-loop1[1]
    # Sharp jet: u=2a^2, (dt-Delta)u=-4a^2 k^2+24a^3 k-16a^4.
    a, k = F(1, 3), F(1)
    u = 2*a*a
    growth = -4*a*a*k*k + 24*a**3*k-16*a**4
    assert growth == 5*u*u == F(20, 81)
    report = {
        'status': 'PASS', 'original_certificate_dependencies_unchanged': True,
        'original_verification_sha256': hashlib.sha256(manifest_path.read_bytes()).hexdigest(),
        'rational_checks': checks+3, 'certificates': results,
        'curvature_only_counterexample': {
            'connection_1': ['1/2 E1', '1/2 E2'],
            'connection_2': ['1 E1', '1/4 E2'], 'same_curvature': '1/2 E3',
            'loop_1_interval': [decimal_out(loop1[0]), decimal_out(loop1[1], upper=True)],
            'loop_2_interval': [decimal_out(loop2[0]), decimal_out(loop2[1], upper=True)],
            'trace_gap_lower': decimal_out(gap),
            'interpretation': 'Rules out curvature-difference-only stability even for a contractible loop; known Wu-Yang ambiguity.'},
        'curvature_history_obstruction': {
            'connection_1_initial': ['1/4 E1', '1/2 E2'],
            'connection_2_initial': ['1/2 E1', '1/4 E2'],
            'loop_rectangle': ['2', '1'],
            'initial_curvature_both': '1/4 E3',
            'initial_trace_gap_lower': decimal_out(gap),
            'analytic_reason': 'Homogeneous heat equations a_dot=-4*a*b^2, b_dot=-4*a^2*b are invariant under exchanging a and b; hence full curvature histories 2*a(t)*b(t)*E3 agree.'},
        'sharp_nonlinearity_example': {'amplitude': str(a), 'frequency': str(k),
            'constant_initial_squared_error': str(u), 'initial_squared_error_growth_at_origin': str(growth),
            'attained_coefficient_of_u_squared': '5'},
        'novelty': 'Not established. Trace refinement is an elementary sphere-geometry consequence; counterexample belongs to known Wu-Yang ambiguity.'}
    (ROOT/'data/wilson_observable_refinement_audit.json').write_text(json.dumps(report, indent=2)+'\n')
    print('Curvature-only counterexample trace gap >',decimal_out(gap))
    print('Sharp nonlinear coefficient:',growth/(u*u))


if __name__ == '__main__':
    main()
