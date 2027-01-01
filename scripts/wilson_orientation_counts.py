#!/usr/bin/env python3
"""Finite geometry, fair-bit smoothing and Gaussian checks for WILSON_ORIENTATION_COUNTS.md."""
import argparse
from collections import Counter
from itertools import product
import json
from math import comb
from pathlib import Path

import numpy as np

if not __debug__:
    raise RuntimeError("Run without -O to enable the certificate checks.")


def quotient(n, tilted):
    """One i,j plane. The labels +1 and -1 distinguish ik and jk faces."""
    if tilted:
        # Height mod n and transverse difference mod 2n, with equal parity.
        def key(x, y):
            return (x+y) % n, (x-y) % (2*n)
        reps = [((h+d)//2, (h-d)//2) for h in range(n) for d in range(h % 2, 2*n, 2)]
        periods = ((n//2, n//2), (n, -n))
    else:
        def key(x, y):
            return x % n, y % n
        reps = list(product(range(n), repeat=2))
        periods = ((n, 0), (0, n))
    ids = {key(*v): i for i, v in enumerate(reps)}
    assert len(ids) == n*n

    def mark(x, y):
        return {(1, key(x, y)): 1, (1, key(x, y+1)): 1,
                (-1, key(x, y)): -1, (-1, key(x+1, y)): -1}

    rows = []
    for x, y in reps:
        f = mark(x, y)
        for a, b in periods:
            assert f == mark(x+a, y+b)
            assert (x+a+y+b) % 2 == (x+y) % 2
        # Reflection at height one reverses one axis of each spatial face.
        reflected = {}
        for (kind, v), value in f.items():
            i, j = reps[ids[v]]
            base = key(1-j, -i) if kind == 1 else key(-j, 1-i)
            reflected[-kind, base] = value
        assert reflected == {a: -v for a, v in mark(-y, -x).items()}
        rows.append([(kind, ids[v]) for kind, v in f])
    even = [i for i, (x, y) in enumerate(reps) if (x+y) % 2 == 0]
    return rows, even


def count_geometry():
    # Terms never change the spectator k or time l. Exhausting a 4-by-4
    # plane therefore checks every possible restriction to those layers.
    totals = Counter()
    for tilted, n in product((False, True), (4, 8, 12)):
        rows, even = quotient(n, tilted)
        basis = range(n*n)
        totals["reflected_marks"] += len(rows)
        for selected, factor in ((even, 1), (basis, 2)):
            coeff = Counter()
            for p in selected:
                for label in rows[p]:
                    coeff[label] += label[0]
            assert coeff == {(kind, p): factor*kind for kind in (-1, 1) for p in basis}
            totals["symbolic_plane_sums"] += 1
        # Two translates per orientation. A hit in both gives coefficient 2.
        shifts = [[1 << rows[p][j][1] for p in basis] for j in (1, 3)]
        full = (1 << (n*n))-1
        assert all(sum(perm) == full for perm in shifts)
        even_mask = sum(1 << p for p in even)
        if n == 4:
            masks = range(full+1)
        else:
            masks = [0, 1, full, full-1, even_mask, full ^ even_mask]
            masks += [sum(1 << i for i in basis if (i*i+5*i+1) % d < d//2)
                      for d in range(3, 19)]
        for mask in masks:
            chosen = [p for p in basis if mask >> p & 1]
            one = two = 0
            for perm in shifts:
                shifted = sum(perm[p] for p in chosen)
                one += bin(mask ^ shifted).count("1")
                two += bin(mask & shifted).count("1")
            assert one+2*two == 4*len(chosen)
            assert one+two >= 2*len(chosen)
            if mask == even_mask:
                assert one == 2*n*n and two == 0
            if mask == full:
                assert one == 0 and two == 2*n*n
            totals["plane_subsets"] += 1

        # Sample 4D subsets that mix different plane restrictions.
        for d in (2, 5, 11):
            coeff = Counter()
            m = 0
            for k, time, p in product(range(n), range(n), basis):
                if (3*k+4*time+p*p+p) % d < d//2:
                    m += 1
                    for kind, label in rows[p]:
                        coeff[kind, label, k, time] += kind
            assert set(coeff.values()) <= {-2, -1, 1, 2}
            assert sum(map(abs, coeff.values())) == 4*m and len(coeff) >= 2*m
            totals["four_dimensional_subsets"] += 1
    return dict(totals)


def shift_cost(law, step):
    # Unnormalized counts, full l1 distance (no factor 1/2).
    support = set(law) | {x+step for x in law}
    return sum(abs(law[x]-law[x-step]) for x in support)


def fair_bits():
    checks = Counter()
    sizes = [*range(1, 41), 63, 64, 127, 128, 255, 256, 511, 512]
    for n in sizes:
        peak = comb(n, n//2)
        assert (n+1)*peak*peak <= 4**n
        law = Counter({i: comb(n, i) for i in range(n+1)})
        even = Counter({2*i: entries for i, entries in law.items()})
        mixed = Counter({2*i+j: entries for i, entries in law.items() for j in (0, 1)})
        assert shift_cost(law, 1) == shift_cost(even, 2) == 2*peak
        assert shift_cost(even, 1) == 2*(1 << n)
        # Mixed has twice the denominator of even, so its unit shift costs
        # peak/2^n. One odd bit suffices to remove the parity obstruction.
        assert shift_cost(mixed, 1) == 2*peak and sum(mixed.values()) == 2 << n
        checks["peak_identities"] += 1

    # Independent signed fair contributions plus a deterministic offset.
    for a, b in product((0, 1, 2, 7, 18, 31), (0, 1, 3, 8, 17, 40)):
        if a+b == 0:
            continue
        for pattern in (1, 3, 7):
            law = Counter({-9: 1})
            for t, coefficient in enumerate([1]*a+[2]*b):
                step = coefficient*(-1 if (t*t+2) % pattern == 0 else 1)
                law = law+Counter({k+step: v for k, v in law.items()})
            assert sum(law.values()) == 1 << (a+b)
            for shift in range(-6, 7):
                cost = shift_cost(law, shift)
                if a:
                    assert cost <= abs(shift)*2*comb(a, a//2)*(1 << b)
                    if b:
                        assert cost <= abs(shift)*comb(b, b//2)*(1 << a)
                elif shift % 2:
                    assert cost == 2 << b
                if b and shift % 2 == 0:
                    assert cost <= abs(shift)*comb(b, b//2)*(1 << a)
                checks["signed_shift_checks"] += 1
    return dict(checks)


def gaussian_thresholds():
    """Compare two independent quadratures for the regression covariance."""
    from math import erf, exp, pi, sqrt

    # Q = vv^T leaves the last two faces outside its support. Every P
    # diagonal is positive and P has two additional orthogonal directions.
    v = np.array([1., 1., -1., -1., 0., 0.])/2
    w = np.array([1., -1., 1., -1., 0., 0.])/2
    u = np.array([1., 1., 1., 1., 1., -2.])/3
    Q = np.outer(v, v)
    P = Q+np.outer(w, w)+np.outer(u, u)
    assert np.allclose(P @ P, P) and np.allclose(Q @ P, Q)
    p = np.diag(P)
    assert np.all(p > v*v)
    nodes, weights = np.polynomial.legendre.leggauss(80)

    def rule(r):
        return (nodes+1)*r/2, weights*r/2

    def cdf(r):
        return erf(r/sqrt(2))-sqrt(2/pi)*r*exp(-r*r/2)

    def conditional(radius, mean_length, sigma):
        # Noncentral chi law in dimension three, from the radial integral.
        r, a = radius/sigma, mean_length/sigma
        if a == 0:
            return cdf(r)
        return ((erf((r-a)/sqrt(2))+erf((r+a)/sqrt(2)))/2
                +(exp(-.5*(r+a)**2)-exp(-.5*(r-a)**2))/(sqrt(2*pi)*a))

    def joint(r, s, corr):
        # Integrate both radial variables directly after integrating the
        # angle between two correlated standard Gaussian three-vectors.
        if abs(corr) >= 1-1e-13:
            return cdf(min(r, s))
        x, wx = rule(r)
        y, wy = rule(s)
        variance = 1-corr*corr
        t = corr*np.outer(x, y)/variance
        angle = np.sinh(t)/t if corr else np.ones_like(t)
        radial = np.exp(-(x[:, None]**2+y[None, :]**2)/(2*variance))
        mass = np.outer(wx*x*x, wy*y*y)*angle*radial
        return (2/pi)*variance**(-1.5)*mass.sum()

    # Q projects three independent colors onto one common spatial direction.
    # The length of the driving three-vector has a Maxwell distribution.
    radial, prob = rule(12.)
    prob *= sqrt(2/pi)*radial**2*np.exp(-.5*radial**2)
    assert abs(prob.sum()-1) < 1e-12
    checks = Counter()
    for threshold in (.12, .4, 1., 1.75):
        radius = sqrt(2*threshold)
        r = radius/np.sqrt(p)
        means = np.array([cdf(x) for x in r])
        reg = np.array([[conditional(radius, abs(a)*x, sqrt(d-a*a)) for x in radial]
                        for a, d in zip(v, p)])
        assert np.max(abs(reg @ prob-means)) < 1e-11
        reg -= means[:, None]
        projected = (reg*prob) @ reg.T
        assert np.max(abs(projected[4:])) < 1e-12
        assert np.min(np.diag(projected)[:4]) > 1e-7
        covariances = []
        for matrix in (P, Q):
            cov = np.zeros_like(P)
            for i, j in product(range(len(p)), repeat=2):
                corr = matrix[i, j]/sqrt(p[i]*p[j])
                cov[i, j] = joint(r[i], r[j], corr)-means[i]*means[j]
                assert abs(cov[i, j]) <= .25*corr*corr+1e-11
                checks["radial_pairs"] += 1
            covariances.append(cov)
        full, independent_residuals = covariances
        assert np.max(abs(projected-independent_residuals)) < 1e-11
        assert np.linalg.eigvalsh(full-projected)[0] >= -1e-11
        checks["regression_entries"] += int(projected.size)
        checks["covariance_order_checks"] += 1
        checks["unsupported_rows"] += 2
    return dict(checks)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--write", action="store_true")
    args = parser.parse_args()
    data = dict(scope="Finite integer identities and toy Gaussian quadratures only.",
                counts=count_geometry(), smoothing=fair_bits(), gaussian=gaussian_thresholds())
    result = json.dumps(data, indent=2, sort_keys=True, allow_nan=False)+"\n"
    if args.write:
        (Path(__file__).resolve().parents[1]/"data"/"wilson_orientation_counts.json").write_text(result)
    print(result, end="")
