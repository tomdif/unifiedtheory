"""Exhaustive twist checks for WILSON_MATCHING_TWISTS.md.

Uses bit masks for sets of unoriented pairs. All arithmetic is integral
or rational. This verifies graphs and constants, not the Wilson input.
"""

import argparse
import itertools as it
import json
from collections import defaultdict
from fractions import Fraction as Q
from math import factorial
from pathlib import Path

if not __debug__:
    raise RuntimeError("Assertions required")

axes = tuple(range(4))
bits = tuple(range(8))
edges = list(it.combinations(axes, 2))
full = tuple(range(64))


def edge(i, j):
    return 1 << edges.index(tuple(sorted((i, j))))


def rev(mask):
    return [(i, j) for i, j in edges if mask & edge(i, j)]


def complementary(i, j):
    return edge(*sorted(set(axes) - {i, j}))


def wt(x):
    return bin(x).count("1")


def make(t, m, a):
    z = 0
    for i, j in enumerate(k for k in axes if k != t):
        if (m >> i) & 1:
            z |= complementary(t, j)
        if (a >> i) & 1:
            z |= edge(t, j)
    return z


split = [{make(t, m, a): (m, a) for m in bits for a in bits} for t in axes]


def transform(F, p):
    return sum(edge(p[i], p[j]) for i, j in rev(F))


def pf(F):
    return sum(bool(F & edge(0, i)) and bool(F & complementary(0, i)) for i in (1, 2, 3)) % 2


def graph(t, i):
    return [j for j in axes if j not in (t, i)]


def sector(t, m, e):
    return [(-1) ** wt(a & e) if n == m else 0 for n, a in (split[t][F] for F in full)]


def subtract(u, v):
    return [a - b for a, b in zip(u, v)]


def check_fourier():
    for t in axes:
        assert len(split[t]) == 64
        assert [sum(row) for row in zip(*(sector(t, m, m) for m in bits))] == [
            (-1) ** pf(F) for F in full
        ]
        for F in full:
            m, a = split[t][F]
            assert pf(F) == wt(m & a) % 2
            for p in it.permutations(axes):
                assert pf(transform(F, p)) == pf(F)
        for m, a in it.product(bits, repeat=2):
            for F in full:
                n, c = split[t][F]
                val = sum((-1) ** (wt(a & e) + wt(c & e)) for e in bits) if n == m else 0
                assert val == 8 * int(F == make(t, m, a))
    return {"permutation_checks": len(full) * 24, "Fourier_inversions": 4 * 64 * 64}


def check_single():
    n = 0
    for m in bits[1:]:
        for i in range(3):
            u = 1 << i
            if not m & u:
                continue
            # A toggled sum is 2 times all Fourier terms having bit i.
            assert sum(1 for e in bits if e & u and e == m) == 1
            for F in full:
                a, b = split[0][F]
                coeff = 2 * sum((-1) ** wt(b & e) for e in bits if e & u) if a == m else 0
                assert coeff == 8 * (int(F == make(0, m, 0)) - int(F == make(0, m, u)))
            # In clock i+1 the static background is a single twist
            # and the changed temporal bit is its complement.
            old = make(0, m, 0)
            new = make(0, m, u)
            j = i + 1
            h, p = split[j][old]
            k, q = split[j][new]
            assert h == k and wt(h) == 1 and p ^ q == h
            assert make(j, h, 0) == complementary(0, j)
            # In the lower-bound pair, erasing the star at j deletes
            # exactly the one toggled bit.
            for b in bits:
                if b & u:
                    continue
                a = make(0, u, b)
                g = make(0, u, b + u)
                assert sum(edge(v, w) for v, w in rev(g) if j not in (v, w)) == a
            n += 1
    return n


def check_toggle():
    count = 0
    for F in full:
        for i, j in edges:
            if not F & complementary(i, j):
                continue
            G = F ^ edge(i, j)
            m, a = split[i][F]
            n, b = split[i][G]
            assert n == m and wt(a ^ b) == 1
            after = [make(i, m, u) for u in (0, a ^ b)]
            k, c = split[j][after[0]]
            l, d = split[j][after[1]]
            assert l == k and wt(c ^ d) == 1
            assert make(j, k, 0) == complementary(i, j)
            assert make(j, k, c ^ d) == complementary(i, j) | edge(i, j)
            count += 1
    return count


def union_formula():
    # Every nonempty opposite pair has representative temporal edge.
    for t in axes:
        for m, a in it.product(bits, repeat=2):
            F = make(t, m, a)
            length = 0
            for i in range(3):
                bit = 1 << i
                if not m & bit:
                    continue
                p = make(t, 0, bit)
                q = make(t, bit, 0)
                if not F & p:
                    assert F & q
                    F ^= p
                    length += 1
                assert F & p and F & q
                F ^= q
                length += 1
            assert F == make(t, 0, m | a) and length <= 6
    for m, e, r in it.product(bits, repeat=3):
        factor = sum((-1) ** (wt(a & e) + wt((a | m) & r)) for a in bits)
        target = 0
        if not m & e and (r & ~m) == e:
            target = 8 * (-1) ** wt(m & r)
        assert factor == target
    return 8**3


def sharpness():
    # An example on the cone of Fourier-positive graph weights
    # invariant under spatial permutations. Not a Wilson model.
    perms = [(0,) + p for p in it.permutations((1, 2, 3))]

    def index(F):
        return min(transform(F, p) for p in perms)

    reps = sorted(set(index(F) for F in full))
    vals = [4, 2, 2, 0, 1, 1, 1, 0, 0, 0, 1, 1, 0, 0, 1, 1, 1, 0, 1, 0]
    assert len(reps) == len(vals)
    w = {F: vals[reps.index(index(F))] + 1 for F in full}
    for F in full:
        assert w[F] > 0 and all(w[F] == w[transform(F, p)] for p in perms)

    def coeff(t, m, e):
        return sum(v * w[F] for F, v in enumerate(sector(t, m, e)))

    for t in axes:
        for m, e in it.product(bits, repeat=2):
            assert coeff(t, m, e) >= 0
    assert all(w[complementary(0, i)] - w[complementary(0, i) | edge(0, i)] == 1 for i in (1, 2, 3))
    amounts = [coeff(0, m, m) for m in bits[1:]]
    assert amounts == [4] * 7
    return {
        "F_order": "bit positions 01,02,03,12,13,23",
        "entries": [w[F] for F in full],
        "spatial_difference": 1,
        "extra_match": str(Q(sum(amounts), 8)),
    }


def phase():
    assert Q(97, 100) / (1 + Q(7, 2) * Q(4, 1000)) ** 2 > Q(94, 100)
    # delta=64*exp(-gl); eta=80*delta; gl>=50.
    ex25 = sum(Q(25**j, factorial(j)) for j in range(60))
    assert ex25 > 6 * 10**10
    assert 80 * 64 / ex25**2 < Q(1, 10)
    assert 3 / (1 - Q(1, 10)) * 2 <= 7
    assert 5 + 4 * Q(1, 10) <= 6
    assert 3 * 7 + 3 * 8 + 9 + Q(1, 80) < 64
    assert 3 * 7 + 3 * 10 + 12 + Q(1, 80) < 64
    assert 128 * 327680 <= 6500**2 and 125 * 6500 / ex25 < Q(1, 100)
    for l in range(32, 1000):
        start = (l + 1) // 2
        mid = (3 * l + 3) // 4
        assert 2 * mid >= start + l
        assert 2 * l <= 5 * (l - start) and l + 1 <= 5 * (l - mid)
    return str(Q(97, 100) / (1 + Q(7, 2) * Q(4, 1000)) ** 2)


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("--check", action="store_true")
    arg = parser.parse_args()
    result = {
        **check_fourier(),
        "single": check_single(),
        "toggles": check_toggle(),
        "alternating_sum": union_formula(),
        "saturating": sharpness(),
        "purity": phase(),
    }
    p = Path(__file__).resolve().parents[1] / "data" / "wilson_matching_twists.json"
    body = json.dumps(result, indent=2, sort_keys=True) + "\n"
    if arg.check:
        assert p.read_text() == body
    else:
        p.write_text(body)
    print("pass", {k: v for k, v in result.items() if k != "saturating"})


if __name__ == "__main__":
    main()
