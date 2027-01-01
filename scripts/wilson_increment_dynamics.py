#!/usr/bin/env python3
"""Finite arithmetic checks for WILSON_INCREMENT_DYNAMICS.md."""

import argparse
from itertools import product
import json
from pathlib import Path
from random import Random

if not __debug__:
    raise RuntimeError('Run without -O to enable the certificate checks.')

OUTPUT = Path(__file__).resolve().parents[1] / 'data' / 'wilson_increment_dynamics.json'


def multiply(a, b):
    w, x, y, z = a
    t, i, j, k = b
    return (w*t - x*i - y*j - z*k, w*i + x*t + y*k - z*j,
            w*j - x*k + y*t + z*i, w*k + x*j - y*i + z*t)


def inverse_unit(a):
    w, x, y, z = a
    return w, -x, -y, -z


def plaquette(z):
    a, b, c, d = z
    return multiply(multiply(a, b), multiply(inverse_unit(c), inverse_unit(d)))[0]


def quaternion_checks():
    rng = Random(48613)
    tests = nonconstant = 0
    for m in (16, 128, 2**24):
        # Common denominator m^2+1, angular radius 2 atan(1/m) <= 2/m.
        den = m*m + 1
        units = [tuple(int(i == j) for i in range(4)) for j in range(4)]
        cap = [(m*m - 1,) + tuple(2*m*sign*int(i == j) for i in range(3))
               for j, sign in product(range(3), (-1, 1))]
        for _ in range(48):
            centers = [rng.choice(units) for _ in range(4)]
            pair = [[multiply(a, rng.choice(cap)) for a in centers] for _ in range(2)]
            assert all(sum(t*t for t in x) == den*den for z in pair for x in z)
            traces = [plaquette([pair[(mask >> j) & 1][j] for j in range(4)])
                      for mask in range(16)]
            scores = [traces[mask] + traces[mask ^ 15] for mask in range(16)]
            assert (max(scores) - min(scores))*m*m <= 72*4*den**4
            nonconstant += int(len(set(scores)) > 1)
            for mask in range(16):
                assert min(scores[t ^ mask] for t in range(16)) == min(scores)
                assert scores[mask] == scores[mask ^ 15]
                # With opposite face signs a full residual exchange needs an odd sign change.
                first = [pair[(mask >> j) & 1][j] for j in range(4)]
                second = [pair[1 - ((mask >> j) & 1)][j] for j in range(4)]
                second[1] = tuple(-x for x in second[1])
                old = (plaquette(first), plaquette(second))
                # Keep the second path's original minus on edge 1. Toggle edge 2 on both.
                first, second = second, first
                for path in (first, second):
                    for index in (1, 2):
                        path[index] = tuple(-x for x in path[index])
                assert (plaquette(first), plaquette(second)) == old[::-1]
                tests += 1
    assert nonconstant > 0 and (40**2 * 64)**2 * 72 < 2**40
    return {'residual_swaps': tests, 'nonconstant_families': nonconstant,
            'open_path_base_below': '1/64'}


# Sparse elementary face stars on three periodic spatial directions and an
# unwrapped time direction. Coordinates of a positive edge are (base, axis).
SIDE = 9


def shift(x, i, step=1):
    y = list(x)
    y[i] += step
    if i != 3:
        y[i] %= SIDE
    return tuple(y)


def star(edge):
    x, i = edge
    return frozenset((y, min(i, j), max(i, j)) for j in range(4) if j != i
                     for y in (x, shift(x, j, -1)))


def edges(face):
    x, i, j = face
    return {(x, i), (x, j), (shift(x, j), i), (shift(x, i), j)}


def cubes(face):
    x, i, j = face
    return {(y, tuple(sorted((i, j, k)))) for k in range(4) if k not in (i, j)
            for y in (x, shift(x, k, -1))}


def periods(signs):
    result = 0
    for i in range(3):
        parity = sum(1 for x, j in signs if j == i and not any(x[a] for a in range(3) if a != i))
        result |= (parity % 2) << i
    return result


def vertex_gauge(x):
    return frozenset((y, j) for j in range(3) for y in (x, shift(x, j, -1)))


def cochain_checks():
    # Distinct generators, including adjacent links, overlapping stars,
    # a spatial period crossing, and a disjoint star outside the middle.
    bank = [((0, 0, 0, 0), 0), ((0, 0, 0, 0), 1), ((0, 1, 0, 0), 0),
            ((0, 0, 0, 0), 3), ((3, 3, 3, 1), 0), ((5, 5, 5, 4), 2)]
    all_faces = set().union(*(star(e) for e in bank))
    # An agreeing face can connect an extra open component with the cut.
    bridges = {((3, 3, 3, -1), 0, 3), ((3, 3, 3, 0), 0, 1)}
    all_faces |= bridges
    adj = {p: {q for q in all_faces if q != p and
              (edges(p) & edges(q) or cubes(p) & cubes(q))} for p in all_faces}
    incident = {p for p in all_faces if any(x[3] == 0 and i != 3 for x, i in edges(p))}
    central = {p for p in all_faces if p[0][3] == 0 and p[2] != 3}

    def reachable(allowed, start):
        reached = allowed & start
        while True:
            grown = reached | (allowed & set().union(*(adj[f] for f in reached)))
            if grown == reached:
                return frozenset(grown)
            reached = grown

    words, defects, inverse, middle = {}, {}, {}, {}
    for mask in range(1 << len(bank)):
        words[mask] = frozenset(e for j, e in enumerate(bank) if mask >> j & 1)
        middle[mask] = frozenset((x, j) for x, j in words[mask] if x[3] == 0 and j != 3)
        d = frozenset()
        for e in words[mask]:
            d ^= star(e)
        assert d not in inverse
        defects[mask] = d
        inverse[d] = mask
    # For these stars every affected component union has a unique primitive
    # in the chosen finite bank. Its boundary is checked by lookup above.
    corr = {m: inverse[reachable(d, central)] for m, d in defects.items()}
    shifts = {m: periods(middle[m] ^ middle[corr[m]]) for m in words}
    flat = {}
    for winding in range(8):
        flat[winding] = frozenset((x + (0,), i)
            for x in product(range(SIDE), repeat=3)
            for i in range(3) if winding >> i & 1 and x[i] == SIDE - 1)
        assert periods(flat[winding]) == winding
    gauge = vertex_gauge((0, 0, 0, 0))
    assert periods(gauge) == 0
    flat_gauged = {k: v ^ gauge for k, v in flat.items()}
    assert all(periods(v) == k for k, v in flat_gauged.items())
    switch = {}
    for m, d in defects.items():
        for extra, allowed in enumerate((d, d | bridges, all_faces)):
            assert allowed >= d
            chosen = reachable(allowed, incident)
            active_edges = set().union(*(edges(f) for f in chosen))
            assert all(not (edges(f) & active_edges) for f in allowed - chosen)
            h = inverse[d & chosen]
            assert defects[h] & central == d & central
            switch[m, extra] = h
    cases = changed = nontrivial = 0
    for a, b, extra in product(words, words, range(3)):
        h = switch[a ^ b, extra]
        winding = (a + 3*b + extra) % 8
        x = middle[a] ^ flat[winding]
        y = middle[b] ^ flat_gauged[winding]
        assert (winding ^ shifts[a]) == (winding ^ shifts[b])
        assert shifts[a ^ h] == shifts[a] and shifts[b ^ h] == shifts[b]
        residual = x ^ y ^ middle[h]
        assert residual == gauge
        assert x ^ middle[h] ^ residual == y and y ^ middle[h] ^ residual == x
        assert switch[(a ^ h) ^ (b ^ h), extra] == h
        cases += 1
        changed += int(h != 0)
        nontrivial += int(periods(x) != winding or periods(y) != winding)
    return {'pairs_and_patterns': cases, 'nonzero_primitives': changed,
            'raw_period_changed_by_correction': nontrivial, 'period_classes': len(flat)}


def clock_checks():
    # Linear extremal rays d_i=1_{i<=a} for the decreasing decrements.
    cases = 0
    for s in (48, 64, 96):
        for length in (1, 3, 5):
            for r, u in product((12, 15, 18, 20), (11, 13, 15)):
                if s - r - u < r:
                    continue
                for a in range(1, s):
                    def j(x, y):
                        assert x > 0 and y > 0 and x + y < s
                        return max(0, min(y, a - x + 1)) - max(0, a - s + y + 1)
                    tau = length * j(r - 2*length, 1)
                    assert j(r - 2*length, u + length) <= j(r, u) + 2*tau
                    assert j(s - r - u - 2*length, length) <= tau
                    assert j(r + u - length, length) + j(s - r - u - length, length) <= 2*tau
                    cases += 1
    return {'decrement_extreme_rays': cases}


def encoding_checks():
    cases = faces = 0
    for side, layers in product((4, 6, 8), (2, 4, 6)):
        sites = list(product(range(side), range(side), range(side), range(layers + 1)))
        full = {(x, i) for x in sites for i in range(4) if i < 3 or x[3] < layers}
        known = {e for e in full if e[1] == 3}
        wrap = set()
        for x in sites:
            if x[3] != 0:
                continue
            for i in range(3):
                if any(x[:i]):
                    continue
                (known if x[i] < side - 1 else wrap).add((x, i))
        assert len(known) == len(sites) - 1
        assert len(wrap) == side*side + side + 1
        known |= wrap
        used = set()

        def predict(x, i, j):
            def forward(a):
                target = list(x)
                target[a] = (x[a] + 1) % side if a < 3 else x[a] + 1
                return tuple(target)
            keys = {(x, j), (x, i), (forward(j), i)}
            new_edge = (forward(i), j)
            face = (x, min(i, j), max(i, j))
            assert keys <= known and new_edge not in known and face not in used
            known.add(new_edge)
            used.add(face)

        for y, z in product(range(side - 1), range(side)):
            predict((0, y, z, 0), 1, 2)
        for x, y, z, j in product(range(side - 1), range(side), range(side), (1, 2)):
            predict((x, y, z, 0), 0, j)
        for t, x, y, z, j in product(range(layers), range(side), range(side), range(side), range(3)):
            predict((x, y, z, t), 3, j)
        assert known == full
        cases += 1
        faces += len(used)
    return {'slabs': cases, 'predicted_edges_with_distinct_faces': faces}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--write', action='store_true', help='also update the stored JSON record')
    args = parser.parse_args()
    result = {'scope': 'Exact finite examples only. No Wilson gap or continuum calculation.',
              'quaternions': quaternion_checks(), 'cochains': cochain_checks(),
              'clocks': clock_checks(), 'encoding': encoding_checks()}
    output = json.dumps(result, sort_keys=True, indent=2) + '\n'
    if args.write:
        OUTPUT.write_text(output, encoding='utf-8')
    print(output, end='')


if __name__ == '__main__':
    main()
