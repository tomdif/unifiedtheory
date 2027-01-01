#!/usr/bin/env python3
"""Exact source/collar chessboard tests in finite positive path models."""
from fractions import Fraction as F
from itertools import product
from pathlib import Path
import hashlib
import json
from probe_yang_mills_thermal_bridge_regression import mm, mv, power, solve, inner, add_id

ROOT = Path(__file__).resolve().parents[1]


def tr(a):
    return sum(a[i][i] for i in range(len(a)))


def hs(a, b):
    return sum(x*y for ar, br in zip(a, b) for x, y in zip(ar, br))


def subtract(a, b):
    return [[x-y for x, y in zip(ar, br)] for ar, br in zip(a, b)]


def bridge_defect(k, half, a, z):
    ks = [power(k, j) for j in range(half+2)]
    answer = F(0)
    for y in range(2):
        nu = [ks[half][x][y]**2/z for x in range(2)]
        mu = [ks[half-1][v][y]*ks[half+1][v][y]/z for v in range(2)]
        c = [[k[v][x]*ks[half][x][y]/ks[half+1][v][y] for x in range(2)] for v in range(2)]
        cs = [[k[x][v]*ks[half-1][v][y]/ks[half][x][y] for v in range(2)] for x in range(2)]
        cf = mv(c, [a[x][y]/ks[half][x][y] for x in range(2)])
        g = solve(add_id(mm(c, cs)), cf)
        f = [a[x][y]/ks[half][x][y] for x in range(2)]
        answer += inner(nu, f, f)-2*inner(mu, cf, g)
    return answer


def one_case(delta, chi_second):
    # Perron normalization cancels from every path/bridge formula here.
    k = [[F(1), delta], [delta, delta]]
    assert delta-delta**2 > 0  # positive definite symmetric kernel
    half, circumference = 6, 12
    source = [[F(2), F(-1)], [F(1), F(3)]]
    chi = [F(1), chi_second]
    w = [[chi[x]*chi[y]*F(x == y) for y in range(2)] for x in range(2)]
    b = [[F(1)-w[x][y] for y in range(2)] for x in range(2)]
    kw = [[k[x][y]*w[x][y] for y in range(2)] for x in range(2)]
    marked = [[k[x][y]*source[x][y] for y in range(2)] for x in range(2)]
    a = mm(mm(power(k, 3), marked), power(k, 2))
    aw = mm(mm(mm(kw, power(k, 2)), marked), power(k, 2))
    da = subtract(a, aw)
    z = tr(power(k, circumference))
    error = hs(da, da)/z
    a_boundary = [[chi[x]*a[x][y] for y in range(2)] for x in range(2)]
    boundary_error = hs(subtract(a, a_boundary), subtract(a, a_boundary))/z
    totals = dict(z=F(0), norm=F(0), error=F(0), boundary_error=F(0), bad=F(0), boundary_bad=F(0),
                  source_root_left=F(0), source_root_right=F(0), grouped_root=F(0), boundary_root=F(0))
    for path in product(range(2), repeat=circumference):
        weight = F(1)
        for t in range(circumference):
            weight *= k[path[t]][path[(t+1) % circumference]]
        ff = source[path[3]][path[4]]
        reflected = source[path[9]][path[8]]
        c = b[path[0]][path[1]]*b[path[0]][path[-1]]
        cb = (1-chi[path[0]])**2
        bad = F(path[0] != 0 or path[1] != 0)
        assert F(0) <= c <= bad
        totals['z'] += weight
        totals['norm'] += weight*reflected*ff
        totals['error'] += weight*reflected*ff*c
        totals['boundary_error'] += weight*reflected*ff*cb
        totals['bad'] += weight*bad
        totals['boundary_bad'] += weight*F(path[0] != 0)
        root_left = root_right = root_c = root_cb = F(1)
        for cell in range(4):
            center, orientation = 3*cell, (-1)**cell
            x0 = path[center]
            xm = path[(center-orientation) % circumference]
            xp = path[(center+orientation) % circumference]
            # Root functions planted in cells1 and3 reproduce F and Theta F.
            root_left *= source[x0][xm]
            root_right *= source[x0][xp]
            root_c *= b[x0][xp]*b[x0][xm]
            root_cb *= (1-chi[x0])**2
        totals['source_root_left'] += weight*root_left
        totals['source_root_right'] += weight*root_right
        totals['grouped_root'] += weight*root_c
        totals['boundary_root'] += weight*root_cb
    assert totals['z'] == z
    for name in totals:
        if name != 'z':
            totals[name] /= z
    assert totals['norm'] == hs(a, a)/z
    assert totals['error'] == error > 0
    assert totals['boundary_error'] == boundary_error > 0
    source_budget_fourth = abs(totals['source_root_left']*totals['source_root_right'])
    # K=4 reflection cells, keeping whole source copies and same original Z.
    assert error**4 <= source_budget_fourth*totals['grouped_root']
    assert totals['grouped_root'] <= totals['bad']
    assert error**4 <= source_budget_fourth*totals['bad']
    assert boundary_error**4 <= source_budget_fourth*totals['boundary_root']
    assert totals['boundary_root'] <= totals['boundary_bad']
    assert boundary_error**4 <= source_budget_fourth*totals['boundary_bad']
    # The original bridge operator stays fixed; only its source is cut off.
    defect_difference = bridge_defect(k, half, da, z)
    assert F(0) <= defect_difference <= error
    # A genuine finite future-observer map, with ordinary coarse L2 penalty.
    g0 = power(k, half)
    spin = [[F(1), F(0)], [F(0), F(-1)]]
    g1 = mm(mm(power(k, 3), spin), power(k, 3))
    probes = [g0, g1]
    gram = [[hs(x, y)/z for y in probes] for x in probes]
    moment = (power(k, 12)[0][0]-power(k, 12)[1][1])/z
    penalty = [[F(1), moment], [moment, F(1)]]
    alpha = F(1, 3)
    normal = [[gram[i][j]+alpha*penalty[i][j] for j in range(2)] for i in range(2)]
    cross = [hs(g, da)/z for g in probes]
    regularized_difference = error-sum(x*y for x, y in zip(cross, solve(normal, cross)))
    assert F(0) <= regularized_difference <= error
    return dict(delta=str(delta), spatial_good_value_at_state1=str(chi_second),
                paths=2**circumference, complete_source_norm_squared=str(totals['norm']),
                original_bad_probability=str(totals['bad']), actual_good_prefix_error_squared=str(error),
                actual_boundary_cutoff_error_squared=str(boundary_error),
                source_chessboard_budget_fourth_power=str(source_budget_fourth),
                grouped_chessboard_root_fourth_power=str(totals['grouped_root']),
                bridge_difference_defect=str(defect_difference), regularized_observer_difference=str(regularized_difference),
                status='PASS')


def main():
    cases = [one_case(F(1, d), chi) for d, chi in [(4, F(0)), (8, F(0)), (16, F(0)), (8, F(1, 2))]]
    assert all(F(cases[i+1]['original_bad_probability']) < F(cases[i]['original_bad_probability']) for i in range(2))
    assert all(F(cases[i+1]['actual_good_prefix_error_squared']) < F(cases[i]['actual_good_prefix_error_squared']) for i in range(2))
    prior = json.loads((ROOT/'tmp/ym-swarm-bridge-observer-verification.json').read_text())
    assert len(prior['sha256']) == 23
    for path, digest in prior['sha256'].items():
        assert hashlib.sha256((ROOT/path).read_bytes()).hexdigest() == digest, path
    out = dict(status='PASS', exact_cases=len(cases), original_periodic_paths_enumerated=sum(c['paths'] for c in cases),
               cases=cases, prior23_hashes_unchanged=True, original_normalizer_retained=True,
               finite_models_are_calibrated_YM_sources=False, actual_RG_recovery_proved=False, continuum_mass_gap_proved=False)
    target = ROOT/'tmp/ym-source-weighted-good-history-diagnostic.json'
    target.write_text(json.dumps(out, indent=2)+'\n')
    print(json.dumps({k:v for k,v in out.items() if k != 'cases'}))


if __name__ == '__main__':
    main()
