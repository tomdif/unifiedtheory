#!/usr/bin/env python3
"""Independent matrix-ODE diagnostics and malformed-input checks.

Floating comparisons are diagnostics only; they are not inputs to certification.
The production verifier remains standard-library-only and entirely rational/interval.
"""
import copy
from fractions import Fraction as F
import json
from pathlib import Path
import numpy as np
from scipy.integrate import solve_ivp

from generate_yang_mills_certificate_candidate import gradient, initial_coefficients
from verify_yang_mills_wilson_certificate import read_node, certify, p_bound, v_bound, v_add, v_scale

ROOT = Path(__file__).resolve().parents[1]
SIGMA = np.array([[[0, 1], [1, 0]], [[0, -1j], [1j, 0]], [[1, 0], [0, -1]]], complex)
BASIS = -1j*SIGMA


def matrix_loop(a):
    n = (a.shape[1]-1)//2
    def field(i, x):
        vector = (np.exp(1j*np.arange(-n, n+1)*x) @ a[i]).real
        return np.einsum('i,ijk->jk', vector, BASIS)
    u = np.eye(2, dtype=complex)
    paths = [(0, lambda s: s, 1), (1, lambda s: 1, 1),
             (0, lambda s: 1-s, -1), (1, lambda s: 0, -1)]
    for i, coordinate, sign in paths:
        sol = solve_ivp(lambda s, y: (y.reshape(2, 2) @ (sign*field(i, coordinate(s)))).ravel(),
                        (0, 1), u.ravel(), method='DOP853', rtol=2e-13, atol=2e-15)
        assert sol.success
        u = sol.y[:, -1].reshape(2, 2)
    return float(np.trace(u).real/2), float(np.linalg.norm(u.conj().T@u-np.eye(2)))


def main():
    raw = json.loads((ROOT/'data/yang_mills_certificate_candidates.json').read_text())
    audit = json.loads((ROOT/'data/yang_mills_wilson_certificate_audit.json').read_text())
    initial = read_node(raw['initial'])
    tests = 0
    malformed = copy.deepcopy(raw['initial'])
    malformed['1'][0][0][0] = '1/2'
    try:
        read_node(malformed)
    except ValueError:
        tests += 1
    else:
        raise AssertionError('Non-real connection was accepted')
    malformed = copy.deepcopy(raw['candidates'][0])
    malformed['times'][1] = '-1'
    try:
        certify(malformed, initial, 1)
    except ValueError:
        tests += 1
    else:
        raise AssertionError('Unordered grid was accepted')
    # A missing initial coefficient must appear in delta, even if residual is small.
    changed = copy.deepcopy(raw['candidates'][0]['nodes'][0])
    changed['0'][0][0][0] = '19/100'
    node = read_node(changed)
    delta = sum(v_bound(v_add(node[i], v_scale(initial[i], -1))) for i in range(2))
    assert delta == F(1, 100)
    tests += 1
    # Nontrivial interior-in-time polynomial checks, all exact.
    for seed in range(1, 16):
        coeff = [F(((seed*(j+3)) % 11)-5, j+2) for j in range(4)]
        p = {(0, j): (c, F(0)) for j, c in enumerate(coeff)}
        bound = p_bound(p)
        for numerator in range(21):
            t = F(numerator, 20)
            assert abs(sum(c*t**j for j, c in enumerate(coeff))) <= bound
            tests += 1
    # Independently integrate matrix parallel transport, rather than quaternions.
    comparisons = []
    for candidate, certificate in zip(raw['candidates'], audit['certificates']):
        n = candidate['cutoff']
        a = np.zeros((2, 2*n+1, 3), complex)
        for key, pair in candidate['nodes'][-1].items():
            for i in range(2):
                for j in range(3):
                    re, im = pair[i][j]
                    a[i, n+int(key), j] = complex(float(F(re)), float(F(im)))
        trace, unitary_defect = matrix_loop(a)
        midpoint = sum(float(F(x)) for x in certificate['midpoint_trace_interval'])/2
        allowance = float(F(certificate['path_quadrature_error']['rational']))
        assert abs(trace-midpoint) < allowance
        comparisons.append({'cutoff': n, 'time_segments': len(candidate['times'])-1,
                            'matrix_ODE_trace': trace, 'unitary_defect': unitary_defect,
                            'midpoint_trace_difference': abs(trace-midpoint),
                            'certified_path_error_allowance': allowance})
    # Finer projected trajectory is only a diagnostic continuum proxy.
    reference_n = 6
    a = initial_coefficients(reference_n)
    sol = solve_ivp(lambda t, y: gradient(y.reshape(a.shape), reference_n).ravel(),
                    (0, .1), a.ravel(), method='DOP853', rtol=2e-12, atol=2e-14)
    assert sol.success
    reference_trace, unitary_defect = matrix_loop(sol.y[:, -1].reshape(a.shape))
    for certificate in audit['certificates']:
        lo, hi = map(lambda x: float(F(x)), certificate['continuum_trace_interval'])
        assert lo < reference_trace < hi
    output = {'status': 'PASS', 'exact_and_rejection_checks': tests,
              'matrix_ODE_diagnostics': comparisons, 'reference_cutoff': reference_n,
              'reference_trace_diagnostic_only': reference_trace,
              'reference_unitary_defect': unitary_defect,
              'reference_inside_all_certified_intervals': True,
              'limitation': 'Floating diagnostic agreement is not part of the proof.'}
    (ROOT/'data/yang_mills_wilson_certificate_diagnostics.json').write_text(json.dumps(output, indent=2)+'\n')
    print(json.dumps(output, indent=2))


if __name__ == '__main__':
    main()
