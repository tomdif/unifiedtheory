#!/usr/bin/env python3
"""Exact structure checks and independent floating diagnostics for the 2D audit."""
import argparse
import copy
from fractions import Fraction as F
import hashlib
import json
from pathlib import Path
import time

import numpy as np
from scipy.integrate import solve_ivp
import yang_mills_fourier_2d as a
import generate_yang_mills_linear_correction as generator
from verify_yang_mills_linear_correction import verify

ROOT = Path(__file__).resolve().parents[1]
BASIS = -1j*np.array([[[0, 1], [1, 0]], [[0, -1j], [1j, 0]], [[1, 0], [0, -1]]], complex)


def coefficient(pair, order):
    return [[{(x, y, 0): value for (x, y, t), value in p.items() if t == order}
             for p in v] for v in pair]


def rotate(vector, winding):
    # Ad exp(winding*x1*E3): rotation by 2*winding*x1 in the E1,E2 plane.
    cosine = {(2*winding, 0, 0): (F(1, 2), F(0)),
              (-2*winding, 0, 0): (F(1, 2), F(0))}
    sine = {(2*winding, 0, 0): (F(0), F(-1, 2)),
            (-2*winding, 0, 0): (F(0), F(1, 2))}
    return [a.add(a.mul(cosine, vector[0]), a.scale(a.mul(sine, vector[1]), -1)),
            a.add(a.mul(sine, vector[0]), a.mul(cosine, vector[1])), vector[2].copy()]


def gauge_connection(pair, winding):
    out = [rotate(v, winding) for v in pair]
    out[0][2] = a.add(out[0][2], {(0, 0, 0): (F(-winding), F(0))})
    return out


def exact_checks(raw):
    initial = a.read_node(raw['initial'])
    curvature = a.geometry(initial)[0]
    curvature_norm_sq = a.add(*(a.mul(p, p) for p in curvature))
    frequencies = sorted({(x, y) for x, y, _ in curvature_norm_sq if (x, y) != (0, 0)})
    independent = next(((u, v) for u in frequencies for v in frequencies
                        if u[0]*v[1]-u[1]*v[0] != 0), None)
    assert independent is not None
    candidate = raw['candidates'][0]
    z = a.read_node(candidate['correction_nodes'][1])
    # Exact linearization identity, including its relative-gauge term.
    variation = [[a.add(initial[i][j], a.shift_time(z[i][j], 1)) for j in range(3)]
                 for i in range(2)]
    dg = coefficient(a.geometry(variation)[1], 1)
    divergence = a.vadd(*(a.covariant(initial, z[j], j) for j in range(2)))
    gauge_term = [a.covariant(initial, divergence, i) for i in range(2)]
    assert a.linear(initial, z) == a.pair_add(dg, gauge_term)
    checks = 2
    zero = [[{} for _ in range(3)] for _ in range(2)]
    laplacian = [[a.add(*(a.derivative(a.derivative(p, j), j) for j in range(2))) for p in v] for v in z]
    assert a.linear(zero, z) == laplacian
    checks += 1
    # Exact nonlinear residual identity used to certify W=V+z again.
    probe = a.pair_scale(initial, F(1, 20))
    dz = [[a.covariant(initial, probe[j], k) for j in range(2)] for k in range(2)]
    q = a.vadd(dz[0][0], dz[1][1])
    quadratic = [a.vadd(*(a.vadd(a.vscale(a.bracket(probe[j], dz[j][i]), 2),
                                  a.vscale(a.bracket(probe[j], dz[i][j]), -1))
                           for j in range(2))) for i in range(2)]
    cubic = [a.vadd(*(a.bracket(probe[j], a.bracket(probe[j], probe[i]))
                      for j in range(2))) for i in range(2)]
    w = a.pair_add(initial, probe)
    direct = a.pair_scale(a.pair_add(a.geometry(w)[1],
                                    [a.covariant(w, q, i) for i in range(2)]), -1)
    expanded = a.pair_scale(a.pair_add(a.geometry(initial)[1], a.linear(initial, probe),
                                      quadratic, cubic), -1)
    assert direct == expanded
    checks += 1
    bad = copy.deepcopy(raw['initial'])
    bad['1,0'][0][0][0] = '1/2'
    try:
        a.read_node(bad)
    except ValueError:
        checks += 1
    else:
        raise AssertionError('Non-real initial connection accepted')
    malformed = copy.deepcopy(candidate)
    malformed['times'][1] = '-1'
    try:
        verify(malformed, initial, 1)
    except ValueError:
        checks += 1
    else:
        raise AssertionError('Unordered time grid accepted')
    malformed = copy.deepcopy(candidate)
    malformed['correction_nodes'][0]['0,0'][0][0][0] = '1/100'
    try:
        verify(malformed, initial, 1)
    except ValueError:
        checks += 1
    else:
        raise AssertionError('Incorrect correction initial value accepted')
    # Gauge covariance at a full two-dimensional reconstruction endpoint.
    # The winding produces large potential/derivative coefficients while the
    # unprojected curvature and residual transform exactly by conjugation.
    v0 = initial
    v1 = a.read_node(candidate['base_nodes'][1])
    duration = F(candidate['times'][1])-F(candidate['times'][0])
    vt = a.pair_scale(a.pair_add(v1, a.pair_scale(v0, -1)), 1/duration)
    f0, g0 = a.geometry(v0)
    r0 = a.pair_add(vt, a.pair_scale(g0, -1))
    # z=0 initially, so use the nonzero first endpoint and its left derivative.
    zt = a.read_node(candidate['correction_slopes'][0][1])
    f1, g1 = a.geometry(v1)
    r1 = a.pair_add(vt, a.pair_scale(g1, -1))
    s1 = a.pair_add(zt, a.pair_scale(a.linear(v1, z, f1), -1), r1)
    gauge_records = []
    for winding in (4, 16, 64):
        vg = gauge_connection(v1, winding)
        zg = [rotate(v, winding) for v in z]
        fg, gg = a.geometry(vg)
        rg = a.pair_add([rotate(v, winding) for v in vt], a.pair_scale(gg, -1))
        sg = a.pair_add([rotate(v, winding) for v in zt],
                        a.pair_scale(a.linear(vg, zg, fg), -1), rg)
        assert fg == rotate(f1, winding)
        assert rg == [rotate(v, winding) for v in r1]
        assert sg == [rotate(v, winding) for v in s1]
        checks += 3
        gauge_records.append({'winding': winding,
                              'potential_coefficient_bound': a.bound_record(a.pair_bound(vg)),
                              'curvature_coefficient_bound': a.bound_record(a.vbound(fg)),
                              'residual_coefficient_bound': a.bound_record(a.pair_bound(rg)),
                              'correction_residual_coefficient_bound': a.bound_record(a.pair_bound(sg)),
                              'covariance': 'EXACT'})
        print('Exact gauge covariance passed for winding',winding,flush=True)
    for name in ['curvature_coefficient_bound','residual_coefficient_bound','correction_residual_coefficient_bound']:
        assert len({x[name]['rational'] for x in gauge_records}) == 1
        checks += 1
    return checks, gauge_records, independent


def matrix_loop(coefficients):
    n = (coefficients.shape[1]-1)//2
    k = np.arange(-n, n+1)
    def matrix(i, x, y):
        vector = np.einsum('k,l,klc->c', np.exp(1j*k*x), np.exp(1j*k*y), coefficients[i]).real
        return np.einsum('i,ijk->jk', vector, BASIS)
    u = np.eye(2, dtype=complex)
    for edge in range(4):
        axis, sign = edge % 2, (1 if edge < 2 else -1)
        def rhs(s, raw):
            x, y = [(s, 0), (1, s), (1-s, 1), (0, 1-s)][edge]
            return (raw.reshape(2, 2) @ (sign*matrix(axis, x, y))).ravel()
        sol = solve_ivp(rhs, (0, 1), u.ravel(), method='DOP853', rtol=2e-13, atol=2e-15)
        assert sol.success
        u = sol.y[:, -1].reshape(2, 2)
    return float(np.trace(u).real/2), float(np.linalg.norm(u.conj().T@u-np.eye(2)))


def diagnostics(raw, audit):
    recentered_path = ROOT/'data/yang_mills_recentered_correction_audit.json'
    recentered = json.loads(recentered_path.read_text())
    assert recentered['status'] == 'PASS'
    assert recentered['candidate_sha256'] == audit['candidate_sha256']
    comparisons = []
    for candidate, cert in zip(raw['candidates'], audit['certificates']):
        n, nc = candidate['base_cutoff'], candidate['correction_cutoff']
        v = generator.decode(candidate['base_nodes'][-1], n)
        z = generator.decode(candidate['correction_nodes'][-1], nc)
        corrected = z.copy()
        corrected[:, nc-n:nc+n+1, nc-n:nc+n+1, :] += v
        for name, field in [('base', v), ('corrected', corrected)]:
            trace, defect = matrix_loop(field)
            lo, hi = map(lambda x: float(F(x)), cert[name+'_connection_trace']['rational'])
            assert lo < trace < hi
            comparisons.append({'segments': cert['time_segments'], 'field': name,
                                'matrix_trace': trace, 'unitary_defect': defect,
                                'inside_certified_path_interval': True})
    references = []
    for n in (4, 5):
        shape, solution = generator.base_solution(n)
        trace, defect = matrix_loop(solution.y[:, -1].reshape(shape))
        for cert in audit['certificates']:
            lo, hi = map(lambda x: float(F(x)), cert['corrected_continuum_interval']['rational'])
            assert lo < trace < hi
        if recentered is not None:
            for cert in recentered['certificates']:
                lo, hi = map(lambda x: float(F(x)), cert['continuum_interval']['rational'])
                assert lo < trace < hi
        references.append({'cutoff': n, 'trace': trace, 'unitary_defect': defect})
    return comparisons, references


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--structure-only', action='store_true')
    args = parser.parse_args()
    raw_path = ROOT/'data/yang_mills_linear_correction_candidates.json'
    raw = json.loads(raw_path.read_text())
    checks, gauge_records, independent = exact_checks(raw)
    output = {'status': 'PASS', 'exact_structure_checks': checks, 'gauge_tests': gauge_records,
              'candidate_sha256': hashlib.sha256(raw_path.read_bytes()).hexdigest(),
              'noncollinear_modes_of_gauge_invariant_curvature_norm_squared': independent}
    if not args.structure_only:
        audit = json.loads((ROOT/'data/yang_mills_linear_correction_audit.json').read_text())
        assert audit['status'] == 'PASS'
        comparisons, references = diagnostics(raw, audit)
        output.update({'matrix_transport_diagnostics': comparisons, 'reference_trajectories': references,
                       'reference_status': 'Floating diagnostic only, not a premise of certification',
                       'references_inside_recentered_intervals': True})
    destination = ROOT/'data'/('yang_mills_linear_correction_structure.json' if args.structure_only
                               else 'yang_mills_linear_correction_diagnostics.json')
    destination.write_text(json.dumps(output, indent=2)+'\n')
    print(destination)
    print(json.dumps({k:v for k,v in output.items() if k != 'gauge_tests'}, indent=2))


if __name__ == '__main__':
    main()
