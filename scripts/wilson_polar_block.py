#!/usr/bin/env python3
"""Exact finite geometry and winding checks for WILSON_POLAR_BLOCK.md."""
import argparse
from collections import Counter
from fractions import Fraction as Q
from itertools import permutations, product
import json
from pathlib import Path

if not __debug__:
    raise RuntimeError("Run without -O to check every assertion")

from wilson_sym9_attenuation import FAMILIES, oriented_edges, step

RECORD = Path(__file__).resolve().parents[1] / "data/wilson_polar_block.json"
O = (0, 0, 0)


def mod(x, n):
    return tuple(t % n for t in x)


def uses(n, start, axis):
    hits = Counter()
    for path, w in FAMILIES[axis]:
        for x, d, y in oriented_edges(start, path):
            hits[mod(x, n), d] += w
        assert y == step(start, axis, 2)
    return hits


def local():
    count = 0
    for n, (i, j, k) in product((6, 8, 10), permutations(range(3))):
        central = (O, i)
        private = (mod(step(O, j, -1), n), i)
        hits = uses(n, O, i)
        assert hits[central] == Q(1, 4) and hits[private] == Q(1, 8)
        for x, d in ((step(O, i, 2), j), (step(O, j, 2), i), (O, j)):
            assert private not in uses(n, x, d)
        # Assign phases 1,-1,i,-i to four equal groups of longitudinal runs.
        masses = Counter()
        for path, w in FAMILIES[i]:
            start = next(x for x, d, y in oriented_edges(O, path) if d == i)
            group = (int(start[j] != 0), int(start[k] != 0))
            masses[group] += w
        assert len(masses) == 4 and set(masses.values()) == {Q(1, 4)}
        h_weights = Counter()
        for path, w in FAMILIES[i]:
            h_weights[(len(path)-2)//2] += w
        assert h_weights == {0: Q(1, 4), 1: Q(1, 2), 2: Q(1, 4)}
        assert sum((2*h+(h == 2))*w for h, w in h_weights.items()) == Q(9, 4)
        assert sum((2*h+(h == 2))**2*w for h, w in h_weights.items()) == Q(33, 4)
        assert Q(9, 4)**2 < Q(5, 2)**2 * (1-Q(33, 512))
        assert sum((2+2*h)*w for h, w in h_weights.items()) == 4
        count += 1
    # Central phase 1 gives three imaginary coordinates. An axial phase
    # i supplies the real coordinate. The displayed Jacobian is diagonal
    # after permuting the four columns.
    det = Q(1, 4)**3 * Q(1, 8)
    assert det == Q(1, 512)
    return dict(private_cases=count, singular_minor=str(det), weight_groups=4, chord_factor=14)


def symbols():
    # Laurent polynomials as exact exponent -> coefficient dictionaries.
    def mul(a, b):
        result = Counter()
        for x, v in a.items():
            for y, w in b.items():
                result[tuple(i+j for i, j in zip(x, y))] += v*w
        return result

    def clean(a):
        return {k: v for k, v in a.items() if v}

    c = [{O: Q(1, 2), step(O, i, 1): Q(1, 4), step(O, i, -1): Q(1, 4)}
         for i in range(3)]
    for i in range(3):
        terms = [Counter() for _ in range(3)]
        for path, weight in FAMILIES[i]:
            for (x, d, y), (_, sign) in zip(oriented_edges(O, path), path):
                terms[d][x] += weight*sign
        j, k = [a for a in range(3) if a != i]
        assert clean(terms[i]) == mul({O: 1, step(O, i, 1): 1}, mul(c[j], c[k]))
        for d, other in ((j, k), (k, j)):
            first = {O: 1, step(O, i, 2): -1}
            second = {O: Q(1, 8), step(O, d, -1): -Q(1, 8)}
            last = dict(c[other])
            last[O] += 1
            assert clean(terms[d]) == mul(first, mul(second, last))
    # The remaining two rows with phase pi use the stated eigenvalues,
    # and the all-pi matrix has eigenvalues 1,-1/8,-1/8.
    for i in range(32):
        r = Q(i, 32)
        assert r/2 + (1+r)/4 == (1+3*r)/4 > 0
        assert r/2 - (1+r)/4 == (r-1)/4 < 0
    assert Q(1, 4) + 2*Q(3, 8) == 1 and Q(1, 4) - Q(3, 8) == -Q(1, 8)
    return dict(exact_laurent_entries=9, all_pi_determinant="1/64")


def degree(start, i, length, n, detour):
    # Displace the path by one lattice step on a different axis.
    j = (i+1) % 3
    path = [(i, 1)] * length
    if detour:
        path = [(j, 1)] + path + [(j, -1)]
    d = Counter()
    for ((x, direction, y), (_, sign)) in zip(oriented_edges(start, path), path):
        d[mod(x, n), direction] += sign
    assert y == step(start, i, length)
    divergence = Counter()
    for (x, axis), weight in d.items():
        divergence[x] += weight
        divergence[mod(step(x, axis, 1), n)] -= weight
    assert {x: k for x, k in divergence.items() if k} == {
        mod(start, n): 1, mod(y, n): -1}
    assert sum(k*k for k in d.values()) >= length
    return d


def winding():
    count = 0
    for m, length, detour, (i, j) in product(
            (10, 11), (2, 4, 8), (False, True), permutations(range(3), 2)):
        n = m*length

        def flow(x, d):
            return degree(x, d, length, n, detour)

        def loop(y):
            values = Counter()
            for k in range(m):
                values.update(flow(step(y, i, k*length), i))
            return values

        bottom = loop(O)
        top = loop(step(O, j, 5*length))
        assert sum(k for (x, d), k in bottom.items() if d == i) == n
        assert not {e for e, k in bottom.items() if k and top[e]}
        strip = Counter()
        for s, r in product(range(m), range(5)):
            x = step(step(O, i, s*length), j, r*length)
            plaquette = flow(x, i)
            plaquette.update(flow(step(x, i, length), j))
            plaquette.subtract(flow(step(x, j, length), i))
            plaquette.subtract(flow(x, j))
            l1 = sum(abs(k) for k in plaquette.values())
            assert sum(k*k for k in plaquette.values()) >= l1
            assert l1 * 5 >= 2 * length
            strip.update(plaquette)
        strip.subtract(bottom)
        strip.update(top)
        assert not any(strip.values())
        count += 1
    return dict(translated_strip_cases=count, strip_width=5)


def main():
    return {"local": local(), "degree": winding(), "symbols": symbols()}


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--write", action="store_true")
    args = parser.parse_args()
    text = json.dumps(main(), sort_keys=True, indent=2, allow_nan=False) + "\n"
    if args.write:
        RECORD.write_text(text)
    print(text, end="")
