#!/usr/bin/env python3
"""Enumerate finite transfers and public list tables for WILSON_CUT_DICTIONARY.md."""

import argparse
from itertools import product
import json
from math import comb, fsum, prod, sqrt
from pathlib import Path

if not __debug__:
    raise RuntimeError("Use ordinary Python without -O for these checks.")

TOL = 1e-10


def close(x, y):
    assert abs(x - y) < TOL, (x, y)


def dot(x, y):
    return fsum(a * b for a, b in zip(x, y))


def gram_norm(matrix):
    """Fourth power of the Schatten four norm."""
    return fsum(dot(x, y)**2 for x in matrix for y in matrix)


def operator_norm(matrix):
    """Collatz bounds on a symmetric strictly positive test matrix."""
    n = len(matrix)
    v = [1.] * n
    for _ in range(500):
        z = [dot(row, v) for row in matrix]
        ratios = [x/y for x, y in zip(z, v)]
        if max(ratios) - min(ratios) < 1.e-13:
            return (max(ratios) + min(ratios))/2
        v = [x/max(z) for x in z]
    raise AssertionError("Perron iteration did not close")


def probabilities(a):
    """Enumerate coins directly and check the integral polynomial."""
    m = len(a)
    p = [0.] * (m + 1)
    for flags in product((0, 1), repeat=m):
        weight = prod(t if flag else 1-t for t, flag in zip(a, flags))
        if sum(flags) == 0:
            p[m] += weight
        else:
            for i, flag in enumerate(flags):
                p[i] += flag * weight/sum(flags)
    close(p[m], prod(1-t for t in a))
    for i in range(m):
        poly = [1.]
        for k, t in enumerate(a):
            if k != i:
                poly = [(1-t)*x + t*y for x, y in zip(poly+[0.], [0.]+poly)]
        close(p[i], a[i]*fsum(x/(j+1) for j, x in enumerate(poly)))
    close(sum(p), 1.)
    return p


def check(u, v, lam, w, T, m):
    # K = uu' + lam vv', with strictly positive entries and Perron norm one.
    close(dot(u, u), 1.)
    close(dot(v, v), 1.)
    close(dot(u, v), 0.)
    n = len(u)
    sites = range(n)
    pairs = list(product(sites, repeat=2))
    lists = list(product(sites, repeat=m))
    assert T >= 8*w and T % 2 == 0 and w % 2 == 0

    def k(t, x, y):
        return u[x]*u[y] + lam**t*v[x]*v[y]

    def z(t):
        return 1 + lam**t

    assert all(k(1, x, y) > 0 for x, y in pairs)
    pi = [k(w, x, x)/z(w) for x in sites]
    weights = [prod(pi[x] for x in l) for l in lists]
    close(sum(weights), 1.)
    gap = T//2 - 2*w
    E = [[k(2*w, x, y)*k(gap, y, a)*k(2*w, a, b)*k(gap, b, x)/z(T)
          for a, b in pairs] for x, y in pairs]
    mu = list(map(sum, E))
    close(sum(mu), 1.)
    q = [[k(T//2, x, y)**2/z(T) for y in sites] for x in sites]
    qm = list(map(sum, q))
    qtv = fsum(abs(q[x][y]-qm[x]*qm[y]) for x, y in pairs)/2
    exact = z(2*T)/z(T)**2
    close(gram_norm([[sqrt(p) for p in row] for row in q]), exact)

    def G(x, y):
        return min(1., k(w, x, y)/sqrt(k(w, x, x)*k(w, y, y)))

    inverse = []
    failure = []
    # Each row of C is the probability of one (list,index) for each endpoint pair.
    C = [[] for _ in range(len(lists)*(m+1))]
    for t, (x, y) in enumerate(pairs):
        close(mu[t], k(2*w, x, y)*k(T-2*w, x, y)/z(T))
        a = [G(x, h)*G(y, h) for h in sites]
        s = dot(pi, a)
        inverse.append(1/s)
        failure.append((1-s)**m)
        decoded = [0.] * n
        failed = 0.
        for l, (sample, prob) in enumerate(zip(lists, weights)):
            row = probabilities([a[h] for h in sample])
            for i, p in enumerate(row):
                C[l*(m+1)+i].append(p*prob)
                if i < m:
                    decoded[sample[i]] += p*prob
            failed += prob*row[m]
        close(failed, failure[t])
        for h in sites:
            bridge = k(w, x, h)*k(w, y, h)/k(2*w, x, y)
            close(pi[h]*a[h], s*bridge)
            close(decoded[h], (1-failed)*bridge)

    B = dot(mu, inverse)
    B0 = z(w)/z(T)*fsum(sqrt(k(w,x,x)*k(w,y,y))*k(T-2*w,x,y)
                        for x, y in pairs)
    close(B, B0)
    assert B <= z(w)**2/z(T) + TOL
    f = dot(mu, failure)
    assert f <= (1-1/m)**(m-1)/m * (B-1) + TOL

    labels = [(l, i) for l in range(len(lists)) for i in range(m+1)]
    good = [t for t, (_, i) in enumerate(labels) if i < m]
    def decode(t):
        l, i = labels[t]
        return lists[l][i]

    EC = [[dot(row, col) for row in E] for col in C]
    P = [[dot(row, col) for col in EC] for row in C]
    p = list(map(sum, P))
    for i, row in enumerate(C):
        close(p[i], dot(mu, row))
    close(sum(p), 1.)
    close(sum(p[i] for i in good), 1-f)
    tv = fsum(abs(a-p[i]*p[j]) for i, row in enumerate(P) for j, a in enumerate(row))/2
    N = [[sqrt(P[i][j]) for j in good] for i in good]
    purity = gram_norm(N)
    op = operator_norm(N)
    H2 = 0.
    overlap = 0.
    affinity = 0.
    matched = [[0.] * n for _ in sites]
    for i, (l, r) in enumerate(labels):
        for j, (h, t) in enumerate(labels):
            ideal = 0.
            if r < m and t < m:
                x, y = decode(i), decode(j)
                matched[x][y] += P[i][j]
                overlap += min(P[i][j], p[i]*p[j])
                affinity += sqrt(P[i][j]*p[i]*p[j])
                ideal = weights[l]*weights[h]/m**2*q[x][y]/(pi[x]*pi[y])
            H2 += (sqrt(P[i][j])-sqrt(ideal))**2
    assert all(matched[x][y] <= q[x][y]+TOL for x, y in pairs)
    d = 1-sum(map(sum, matched))
    assert d <= 2*f + TOL
    bound = sqrt(max(0., 2*(B-1)/m))
    assert H2 <= bound**2 + TOL and abs(tv-qtv) <= sqrt(2)*bound + TOL
    assert -TOL <= exact**.25-purity**.25 <= bound+TOL
    assert -TOL <= z(T)**(-.5)-op <= bound+TOL
    assert purity <= affinity+TOL and affinity <= (1-f)*op+TOL
    assert affinity**2/2-TOL <= overlap <= affinity+TOL
    assert overlap >= 1-tv-d-TOL and z(T)*overlap**2 <= (1-f)**2+TOL

    # Group positive labels by their public lists. Compare the cycle with
    # the generally different average fourth moment of one fixed-list table.
    blocks = {(l, h): [[N[l*m+i][h*m+j]/sqrt(weights[l]*weights[h])
                         for j in range(m)] for i in range(m)]
              for l in range(len(lists)) for h in range(len(lists))}
    fixed = fsum(weights[l]*weights[h]*gram_norm(mat) for (l, h), mat in blocks.items())
    if len(lists) <= 9:
        cycle = 0.
        for l, a, h, b in product(range(len(lists)), repeat=4):
            # Sum over both column indices by the two row pairings.
            value = fsum(dot(blocks[l,h][i], blocks[a,h][j]) *
                         dot(blocks[l,b][i], blocks[a,b][j])
                         for i in range(m) for j in range(m))
            cycle += weights[l]*weights[a]*weights[h]*weights[b]*value
        close(purity, cycle)

    # Four independent table batches make the mean score a cycle of
    # entrywise expected square roots of binomial frequencies.
    means = []
    for draws in (1, 4, 16):
        def empirical(i, j):
            mass = weights[labels[i][0]]*weights[labels[j][0]]
            t = P[i][j]/mass
            assert -TOL <= t <= 1+TOL
            t = min(1., max(0., t))
            return sqrt(mass)*fsum(sqrt(a/draws)*comb(draws, a)*t**a*(1-t)**(draws-a)
                                    for a in range(1, draws+1))
        estimate = gram_norm([[empirical(i, j) for j in good] for i in good])
        assert -TOL <= purity-estimate <= 4*m/sqrt(draws)+TOL
        means.append(round(estimate, 9))

    # Nonzero eigenvalues of the list Gram matrix from its 2D feature covariance.
    phi = [(u[i]/sqrt(k(w,i,i)), lam**(w//2)*v[i]/sqrt(k(w,i,i))) for i in sites]
    for x, y in pairs:
        close(dot(phi[x], phi[y]), G(x, y))
    r = T/w
    a_r = a_inf = mse = 0.
    for sample, prob in zip(lists, weights):
        a = sum(phi[i][0]**2 for i in sample)/m
        c = sum(phi[i][0]*phi[i][1] for i in sample)/m
        mse += prob*2*((a-1/z(w))**2+c*c)
        top = min(1., .5+sqrt((a-.5)**2+c*c))
        a_inf += prob*top
        a_r += prob*(top**r+(1-top)**r)**(1/r)
    close(mse, (1-z(2*w)/z(w)**2)/m)
    assert -TOL <= a_r-z(T)**(1/r)/z(w) <= 1/sqrt(m)+TOL
    assert -TOL <= a_inf-1/z(w) <= 1/sqrt(m)+TOL
    assert max(0., a_r-1/sqrt(m)) <= a_inf*z(T)**(1/r)+TOL
    assert (a_inf-1/sqrt(m))*z(T)**(1/r) <= a_r+TOL
    return dict(sites=n, w=w, T=T, M=m, eigenvalue=lam, lists=len(lists),
                mean_score_at_1_4_16_draws=means,
                **{key: round(value, 9) for key, value in
                   dict(exact_purity=exact, success_cycle=purity, fixed_table_mean=fixed,
                        success_overlap=overlap, mean_inverse=B, one_side_failure=f,
                        squared_root_distance=H2).items()})


def record():
    a = [0.6, 0.8]
    b = [-0.8, 0.6]
    c = [1/3, 2/3, 2/3]
    d = [0., 1/sqrt(2), -1/sqrt(2)]
    cases = [check(a, b, lam, w, t, m)
             for lam, w, t in [(0., 2, 16), (.33, 4, 34), (.91, 2, 20)]
             for m in (1, 2, 3, 4)]
    cases += [check(c, d, .75, 2, 16, m) for m in (1, 2, 3)]
    assert any(abs(q["fixed_table_mean"]-q["success_cycle"]) > 1e-3 for q in cases)
    return dict(scope="Finite positive transfer examples only. No Wilson integral or mesh limit.",
                tolerance=TOL, transfers_and_list_sizes=len(cases),
                direct_four_list_enumerations=sum(q["lists"] <= 9 for q in cases),
                examples=[cases[j] for j in (0, 7, 10, 11, 13, 14)])


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--write", action="store_true")
    args = parser.parse_args()
    result = json.dumps(record(), sort_keys=True, indent=2, allow_nan=False) + "\n"
    if args.write:
        (Path(__file__).resolve().parents[1]/"data"/"wilson_cut_dictionary.json").write_text(result)
    print(result, end="")
