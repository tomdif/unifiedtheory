#!/usr/bin/env python3
"""Check artifact linkage and exact comparisons, then write the research manifest."""
from fractions import Fraction as F
from math import comb
import hashlib
import json
from pathlib import Path
from verify_yang_mills_wilson_certificate import decimal_out

ROOT = Path(__file__).resolve().parents[1]


def digest(path):
    return hashlib.sha256((ROOT/path).read_bytes()).hexdigest()


def read(path):
    return json.loads((ROOT/path).read_text())


def interval(record, key='continuum_interval'):
    return tuple(map(F, record[key]['rational']))


def width(record):
    lo, hi = interval(record)
    return hi-lo


def main():
    prior = {}
    for name in ['nonabelian_yang_mills_global_verification', 'nonabelian_wilson_certificate_verification',
                 'wilson_observable_refinement_verification', 'yang_mills_linear_correction_verification']:
        path = 'data/'+name+'.json'
        manifest = read(path)
        for dependency, expected in manifest['sha256'].items():
            assert digest(dependency) == expected, dependency
        prior[path] = {'sha256': digest(path), 'dependencies_checked': len(manifest['sha256'])}
    direct = read('data/yang_mills_direct_cubic_audit.json')
    cubic = read('data/yang_mills_second_correction_audit.json')
    spectral = read('data/yang_mills_spectral_second_audit.json')
    sharpened = read('data/yang_mills_iterated_sharpened_audit.json')
    checks = read('data/yang_mills_iterated_correction_checks.json')
    for audit, candidate in [(direct, 'data/yang_mills_direct_cubic_candidates.json'),
                             (cubic, 'data/yang_mills_second_correction_candidates.json'),
                             (spectral, 'data/yang_mills_spectral_second_candidates.json')]:
        assert audit['status'] == 'PASS'
        assert audit['candidate_sha256'] == digest(candidate)
    assert checks['status'] == 'PASS'
    assert sharpened['status'] == 'PASS'
    assert sharpened['source_audit_sha256'] == digest('data/yang_mills_spectral_second_audit.json')
    assert sharpened['candidate_sha256'] == spectral['candidate_sha256']
    for audit in [cubic, spectral]:
        assert audit['first_candidate_sha256'] == digest('data/yang_mills_linear_correction_candidates.json')
    previous = read('data/yang_mills_recentered_correction_audit.json')
    comparisons = []
    for d in direct['certificates']:
        if d['cutoff'] != 3:
            continue
        old = next(c for c in previous['certificates'] if c['time_segments'] == d['time_segments'])
        assert width(d) < width(old)
        comparisons.append({'time_segments': d['time_segments'],
                            'previous_corrected_width_over_direct_cubic_width_lower':
                            decimal_out(width(old)/width(d), 6),
                            'direct_cubic_is_tighter': True})
    first, second = sharpened['certificates']
    r1, r2 = F(first['R']['rational']), F(second['R']['rational'])
    assert r2 < r1
    target = interval(second)
    before = interval(first, 'transport_reference_interval')
    after = interval(second, 'transport_reference_interval')
    before_error_lower = max(F(0), target[0]-before[1], before[0]-target[1])
    after_error_upper = max(abs(x-y) for x in target for y in after)
    assert before_error_lower > 0 and after_error_upper > 0
    # All independently certified continuum intervals must overlap the finest one.
    for record in direct['certificates']+cubic['certificates']+previous['certificates']:
        lo, hi = interval(record)
        assert max(lo, target[0]) <= min(hi, target[1])
    # Exact finite-difference ingredient and the rational residual floor in the note.
    difference_checks = 0
    for degree in range(1, 11):
        for power in range(degree+1):
            assert sum(F((-1)**(degree+1-j)*comb(degree+1, j))*F(j, degree+1)**power
                       for j in range(degree+2)) == 0
            difference_checks += 1
    duration = F(1, 80)
    floor = (duration/(2*(4+duration)))**4/duration
    assert floor == F(80, 642**4)
    axioms = (ROOT/'data/yang_mills_iterated_correction_axioms.txt').read_text()
    assert axioms.count('depends on axioms: [propext]') == 2
    assert 'sorryAx' not in axioms
    source = (ROOT/'UnifiedTheory/LayerA/YangMillsIteratedCorrection.lean').read_text()
    assert sum(line.startswith('theorem ') for line in source.splitlines()) == 2
    assert all(word not in source for word in ['sorry', 'admit'])
    result = {
        'status': 'PASS',
        'research_status': 'No breakthrough or competitive advantage established. Fairer cubic baseline beats the previous correction; higher-order second correction yields a much tighter continuum certificate.',
        'analytic_results': ['Full recentering identity with nonzero time component.',
                             'Conditional quadratic residual recurrence; continued resolution and solve accuracy are hypotheses.',
                             'Explicit positive residual floor for fixed-degree reconstruction of an embedded commuting heat mode.',
                             'Taylor transport error bound accounting for nonunitary approximate factors.'],
        'same_method_direct_baseline': comparisons,
        'higher_order_second_correction': {
            'cutoff': spectral['cutoff'], 'time_degree': spectral['correction_degree'],
            'time_blocks': spectral['time_segments'],
            'first_full_defect_upper': str(r1), 'second_full_defect_upper': str(r2),
            'first_full_defect_upper_scientific_display': format(float(r1), '.9e'),
            'second_full_defect_upper_scientific_display': format(float(r2), '.9e'),
            'defect_bound_reduction_factor_lower': decimal_out(r1/r2, 6),
            'continuum_interval': second['continuum_interval'],
            'same_path_method_interval_width_reduction_lower': decimal_out(width(first)/width(second), 6),
            'actual_first_corrected_trace_error_lower': str(before_error_lower),
            'actual_second_corrected_trace_error_upper': str(after_error_upper),
            'actual_trace_accuracy_improvement_factor_lower': decimal_out(before_error_lower/after_error_upper, 6),
            'comparison_scope': 'Same exact continuum target and same high-order path certification. Distinct from an efficiency comparison against a direct higher-order solver.'},
        'formal_scope': 'Two new full nonlinear ring-valued jet identities. PDE existence, tube estimates, transport analysis, and Python implementation are not fully formalized.',
        'targeted_build': 'PASS',
        'targeted_build_command': 'lake build UnifiedTheory.LayerA.YangMillsIteratedCorrection',
        'axiom_command': 'lake env lean scripts/CheckYangMillsIteratedCorrection.lean',
        'axioms_of_new_theorems': ['propext'],
        'structural_checks': checks['total'],
        'polynomial_finite_difference_checks': difference_checks,
        'cubic_first_block_unit_amplitude_residual_floor': str(floor),
        'prior_manifests_preserved': prior,
        'limitations': ['One smooth two-dimensional SU(2) initial-value problem.',
                        'Two correction stages do not establish asymptotic quadratic convergence.',
                        'Higher-order second correction uses greater spatial and temporal resolution.',
                        'No matched degree-10 cutoff-7 direct-solver or published-solver performance benchmark.',
                        'Independent mathematical review remains outstanding.'],
    }
    paths = [
        'YANG_MILLS_ITERATED_CORRECTION.md',
        'scripts/yang_mills_integer_convolution.py', 'scripts/yang_mills_direct_cubic_comparison.py',
        'scripts/yang_mills_second_correction.py', 'scripts/yang_mills_taylor_transport.py',
        'scripts/generate_yang_mills_spectral_second_correction.py',
        'scripts/sharpen_yang_mills_iterated_certificate.py',
        'scripts/check_yang_mills_iterated_correction.py', 'scripts/summarize_yang_mills_iterated_correction.py',
        'UnifiedTheory/LayerA/YangMillsIteratedCorrection.lean', 'scripts/CheckYangMillsIteratedCorrection.lean',
        'data/yang_mills_direct_cubic_candidates.json', 'data/yang_mills_direct_cubic_audit.json',
        'data/yang_mills_second_correction_candidates.json', 'data/yang_mills_second_correction_audit.json',
        'data/yang_mills_spectral_second_candidates.json', 'data/yang_mills_spectral_second_audit.json',
        'data/yang_mills_iterated_sharpened_audit.json',
        'data/yang_mills_iterated_correction_checks.json', 'data/yang_mills_iterated_correction_axioms.txt',
    ]
    paths += list(prior)
    for name in prior:
        paths += list(read(name)['sha256'])
    result['sha256'] = {path: digest(path) for path in sorted(set(paths))}
    (ROOT/'data/yang_mills_iterated_correction_verification.json').write_text(json.dumps(result, indent=2)+'\n')
    print(json.dumps({key: value for key, value in result.items() if key not in ['sha256', 'prior_manifests_preserved']}, indent=2))


if __name__ == '__main__':
    main()
