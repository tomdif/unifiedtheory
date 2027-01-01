#!/usr/bin/env python3
"""Exact finite periodic transfer tests; no continuum Yang--Mills claim."""
from fractions import Fraction as F
from itertools import product
from pathlib import Path
import hashlib
import json


def mm(a, b):
    return [[sum(x * y for x, y in zip(row, col)) for col in zip(*b)] for row in a]


def eye(n):
    return [[F(i == j) for j in range(n)] for i in range(n)]


def power(a, k):
    ans = eye(len(a))
    for _ in range(k):
        ans = mm(ans, a)
    return ans


def mv(a, x):
    return [sum(u * v for u, v in zip(row, x)) for row in a]


def solve(a, b):
    n = len(a)
    a = [list(row) + [v] for row, v in zip(a, b)]
    for j in range(n):
        k = next(k for k in range(j, n) if a[k][j])
        a[j], a[k] = a[k], a[j]
        z = a[j][j]
        a[j] = [v / z for v in a[j]]
        for i in range(n):
            if i != j:
                z = a[i][j]
                a[i] = [v - z * w for v, w in zip(a[i], a[j])]
    return [row[-1] for row in a]


def inner(w, x, y):
    return sum(a * b * c for a, b, c in zip(w, x, y))


def add_id(a, sign=1):
    return [[F(i == j) + sign * v for j, v in enumerate(row)] for i, row in enumerate(a)]


def outer(x, y):
    return [[u * v for v in y] for u in x]


def audit_case(t, b, lam_left, lam_right, half=4, path_check=False):
    n = len(t)
    assert all(v > 0 for row in t for v in row)
    assert all(sum(row) == 1 for row in t)
    assert t == list(map(list, zip(*t)))
    ks = [power(t, k) for k in range(2 * half + 1)]
    z = sum(ks[2 * half][i][i] for i in range(n))
    a = mm(mm(t, b), ks[half - 2])
    f = [[a[x][y] / ks[half][x][y] for y in range(n)] for x in range(n)]
    norm = sum(v * v for row in a for v in row) / z
    actual = F(0)
    regression = F(0)
    direct_regression = F(0)
    selected_exterior = F(0)
    for y in range(n):
        nu = [ks[half][x][y] ** 2 / z for x in range(n)]
        mu = [ks[half - 1][v][y] * ks[half + 1][v][y] / z for v in range(n)]
        c = [[t[v][x] * ks[half][x][y] / ks[half + 1][v][y] for x in range(n)] for v in range(n)]
        cs = [[t[x][v] * ks[half - 1][v][y] / ks[half][x][y] for v in range(n)] for x in range(n)]
        assert all(mu[v] * c[v][x] == nu[x] * cs[x][v] for v, x in product(range(n), repeat=2))
        d, r = mm(c, cs), mm(cs, c)
        assert all(sum(row) == 1 for row in d + r)
        assert all(mu[u] * d[u][v] == mu[v] * d[v][u] for u, v in product(range(n), repeat=2))
        assert all(nu[u] * r[u][v] == nu[v] * r[v][u] for u, v in product(range(n), repeat=2))
        fy = [f[x][y] for x in range(n)]
        cf = mv(c, fy)
        g = solve(add_id(d), cf)
        reg = inner(nu, fy, fy) - 2 * inner(mu, cf, g)
        resolvent = mv(add_id(r, -1), solve(add_id(r), fy))
        assert reg == inner(nu, fy, resolvent)
        regression += reg
        for u, v in product(range(n), repeat=2):
            ext = ks[2][u][v] * ks[half - 1][u][y] * ks[half - 1][v][y] / z
            weights = [t[u][x] * t[x][v] / ks[2][u][v] for x in range(n)]
            mean = sum(w * q for w, q in zip(weights, fy))
            var = sum(w * (q - mean) ** 2 for w, q in zip(weights, fy))
            actual += ext * var
            direct_regression += ext * sum(w * (q - g[u] - g[v]) ** 2 for w, q in zip(weights, fy))
            if n == 3 and y == u == v == 2:
                selected_exterior = ext * var
    assert actual > 0
    assert actual <= regression == direct_regression <= norm
    # Translation of the entire safe one-bond source is a scalar here.
    shifted = mm(mm(ks[2], b), ks[half - 3])
    ratio = lam_left / lam_right
    assert shifted == [[ratio * v for v in row] for row in a]
    spectral_filter = abs(lam_right ** 2 - lam_left ** 2) / (lam_right ** 2 + lam_left ** 2)
    modular_bound = spectral_filter * norm
    assert actual > modular_bound
    if n == 3:
        assert selected_exterior == F(8, 243) * norm
        assert F(8, 243) > spectral_filter > 0
    if path_check:
        os_norm = F(0)
        os_shift = F(0)
        path_z = F(0)
        source = [[b[x][y] / t[x][y] for y in range(n)] for x in range(n)]
        for path in product(range(n), repeat=2 * half):
            weight = F(1)
            for k in range(2 * half):
                weight *= t[path[k]][path[(k + 1) % (2 * half)]]
            reflected = source[path[-1]][path[-2]]
            os_norm += weight * reflected * source[path[1]][path[2]]
            os_shift += weight * reflected * source[path[2]][path[3]]
            path_z += weight
        assert path_z == z
        assert os_norm / z == norm
        assert os_shift / z == ratio * norm
    return {"normalizer": str(z), "complete_OS_norm_squared": str(norm),
            "actual_boundary_innovation": str(actual), "optimal_symmetric_neighbor_bound": str(regression),
            "modular_tanh_candidate": str(modular_bound), "modular_tanh_factor": str(spectral_filter),
            "positive_frequency": bool(lam_left < lam_right),
            "selected_exterior_lower_ratio": str(selected_exterior / norm) if n == 3 else None,
            "original_periodic_paths_checked": n ** (2 * half) if path_check else 0}


def single_slice_thermal_check():
    """Exact KMS pair and a rational lower bound on the logarithmic f-sum."""
    q, half = F(1, 2), 4
    t = [[F(3, 4), F(1, 4)], [F(1, 4), F(3, 4)]]
    f = [F(1), F(-1)]
    k2, klong = power(t, 2), power(t, 2 * half - 2)
    z = 1 + q ** (2 * half)
    innovation = F(0)
    for u, v in product(range(2), repeat=2):
        weights = [t[u][x] * t[x][v] / k2[u][v] for x in range(2)]
        mean = sum(w * val for w, val in zip(weights, f))
        var = sum(w * (val - mean) ** 2 for w, val in zip(weights, f))
        innovation += k2[u][v] * klong[v][u] * var / z
    c0, c1 = F(1), (q + q ** (2 * half - 1)) / z
    paired = (1 - q) * (1 - q ** (2 * half - 1)) / z
    assert c0 - c1 == paired
    # -log(q)>=1-q gives this exact rational lower bound on
    # Tr rho [f,[H,f]]=2(-log q)(1-q^(2L))/Z for a=1.
    rational_f_sum_lower = 2 * (1 - q) * (1 - q ** (2 * half)) / z
    assert innovation <= 2 * paired <= rational_f_sum_lower
    return {"actual_single_slice_innovation": str(innovation),
            "one_neighbor_prediction_error": str(2 * paired),
            "rational_lower_bound_on_logarithmic_thermal_f_sum": str(rational_f_sum_lower),
            "KMS_negative_to_positive_weight_ratio": str(q ** (2 * half)),
            "scope": "Single real multiplication source; not an arbitrary complete two-boundary source",
            "original_periodic_paths_checked": 0}


def main():
    q = F(1, 2)
    t2 = [[F(3, 4), F(1, 4)], [F(1, 4), F(3, 4)]]
    b2 = [[F(1, 4), F(-1, 4)], [F(-1, 4), F(1, 4)]]
    cases = {"two_state_exact_zero_frequency": audit_case(t2, b2, q, q, path_check=True)}
    u, v = [F(1), F(-1), F(0)], [F(1), F(1), F(-2)]
    for den in [100, 1000, 10000]:
        delta = F(1, den)
        t = [[q * F(i == j) + (1 - q) / 3 - delta * u[i] * u[j] / 2 for j in range(3)] for i in range(3)]
        assert mv(t, u) == [(q - delta) * x for x in u]
        assert mv(t, v) == [q * x for x in v]
        cases[f"three_state_positive_frequency_delta_1_over_{den}"] = audit_case(t, outer(u, v), q - delta, q, path_check=(den == 100))
    cases['single_slice_KMS_and_thermal_f_sum'] = single_slice_thermal_check()
    old = Path('tmp/ym-swarm-paid-boundary-verification.json')
    prior = json.loads(old.read_text())
    mismatches = [p for p, h in prior['sha256'].items() if hashlib.sha256(Path(p).read_bytes()).hexdigest() != h]
    assert not mismatches
    result = {"status": "PASS", "scope": "Exact positive reversible finite transfer models and original periodic path sums; not Yang--Mills or its calibrated continuum sources", "cases": cases,
              "prior_frozen_hashes_unchanged": len(prior['sha256']), "continuum_mass_gap_proved": False}
    out = Path('tmp/ym-thermal-bridge-regression-diagnostic.json')
    out.write_text(json.dumps(result, indent=2) + '\n')
    print(json.dumps({"status": "PASS", "exact_cases": len(cases), "periodic_paths_enumerated": sum(c['original_periodic_paths_checked'] for c in cases.values()), "prior_hashes_unchanged": len(prior['sha256'])}))


if __name__ == '__main__':
    main()
