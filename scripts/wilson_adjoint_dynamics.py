#!/usr/bin/env python3
"""Finite checks for the sparse spatial parity and stationary posterior proof."""

import argparse
import json
from collections import Counter
from fractions import Fraction
from itertools import combinations, product
from pathlib import Path

OUTPUT = Path(__file__).resolve().parents[1] / "data/wilson_adjoint_dynamics.json"
AXES = range(3)


def shift(x, i, s, n):
    y = list(x)
    y[i] = (y[i] + s) % n
    return tuple(y)


def boundary(face, n):
    x, i, j = face
    return {(x, i), (x, j), (shift(x, i, 1, n), j), (shift(x, j, 1, n), i)}


def xor_parts(parts):
    result = set()
    for part in parts:
        result ^= part
    return result


def coboundary(edges, faces, n):
    return {face for face in faces if len(edges & boundary(face, n)) % 2}


def run_grid(n, r):
    vertices = list(product(range(n), repeat=3))
    edges = [(x, i) for x in vertices for i in AXES]
    faces = [(x, i, j) for x in vertices for i, j in combinations(AXES, 2)]
    use = Counter()
    grids = []
    checked = set()
    coarse_edges = set()
    for offset in range(r):
        anchors = {(i * r + offset) % n for i in range(n // r)}
        prior = [next(d for d in range(n) if (v - d) % n in anchors) for v in range(n)]
        spans = {v: next(d for d in range(1, n + 1) if (v + d) % n in anchors)
                 for v in anchors}
        assert min(spans.values()) >= r and max(spans.values()) <= 2 * r
        for x in product(sorted(anchors), repeat=3):
            for i, j in combinations(AXES, 2):
                square = {(shift(shift(x, i, a, n), j, b, n), i, j)
                          for a in range(spans[x[i]]) for b in range(spans[x[j]])}
                checked.add(frozenset(square))
                coarse_edges |= xor_parts(boundary(p, n) for p in square)

        paths = {}
        for x in vertices:
            y = x
            path = set()
            for i in AXES:
                count = prior[y[i]]
                y = shift(y, i, -count, n)
                path.update((shift(y, i, a, n), i) for a in range(count))
            paths[x] = path

        lifts = {}
        for e in edges:
            x, j = e
            pieces = {e}
            strips = set()
            for i in AXES:
                moved = set()
                for y, direction in pieces:
                    count = prior[y[i]]
                    z = shift(y, i, -count, n)
                    if i == direction:
                        if (y[i] + 1) % n in anchors:
                            moved.update((shift(z, i, a, n), i) for a in range(count + 1))
                    else:
                        moved.add((z, direction))
                        for a in range(count):
                            face = (shift(z, i, a, n), min(i, direction), max(i, direction))
                            strips.symmetric_difference_update([face])
                            use[face] += 1
                pieces = moved
            assert xor_parts(boundary(p, n) for p in strips) == (
                {e} ^ pieces ^ paths[x] ^ paths[shift(x, j, 1, n)])
            lifts[e] = strips
        grids.append(lifts)
    assert max(use.values()) <= 12 * r * r

    usable = sorted(set(edges) - coarse_edges)
    assert usable
    initial = set(usable[::13])
    d0 = coboundary(initial, faces, n)
    assert d0 and all(len(d0 & sq) % 2 == 0 for sq in checked)

    def fill(d):
        choices = []
        for grid in grids:
            eta = {e for e, strip in grid.items() if len(d & strip) % 2}
            assert coboundary(eta, faces, n) == d
            choices.append(eta)
        eta = min(choices, key=len)
        assert len(eta) <= 12 * r * len(d)
        return eta

    # Generate an exact four-dimensional cochain from time-dependent spatial
    # primitives with zero temporal links. Include a nontrivial flat change.
    winding = {(x, i) for x, i in edges if i == 0 and x[0] == n - 1}
    assert not coboundary(winding, faces, n)
    source = [initial, set(usable[2::17]), set(usable[1::19]), winding ^ set(usable[3::23])]
    spatial = [coboundary(row, faces, n) for row in source]
    temporal = [a ^ b for a, b in zip(source, source[1:])]
    assert all(len(row & sq) % 2 == 0 for row in spatial for sq in checked)
    lower, upper = fill(spatial[0]), fill(spatial[-1])
    inside = [lower]
    for strip in temporal:
        inside.append(inside[-1] ^ strip)
    above = inside[-1] ^ upper
    full = [set(), set()] + inside + [above, above]
    actual_spatial = [coboundary(row, faces, n) for row in full]
    actual_temporal = [a ^ b for a, b in zip(full, full[1:])]
    assert actual_spatial == [set(), set()] + spatial + [set(), set()]
    assert actual_temporal == [set(), lower] + temporal + [upper, set()]
    # A nonzero flat field on the upper side cannot be discarded at the crossing.
    assert above and not coboundary(above, faces, n)
    return {
        "side": n, "R": r, "square_tests": len(checked),
        "edge_homotopies": r * len(edges),
        "max_summed_strip_uses": max(use.values()),
        "summed_strip_budget": 12 * r * r,
        "spatial_supports": list(map(len, spatial)),
        "crossing_face_counts": [len(lower), len(upper)],
        "upper_flat_support": len(above),
    }


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--write", action="store_true")
    args = parser.parse_args()
    open_base_sq = Fraction(40**4 * 72, 2**40)
    injection_gain = 2 * ((1 - Fraction(8, 2**10)) / 2
                          - Fraction(1, 4) - Fraction(12, 1000))
    assert open_base_sq < Fraction(1, 64**2)
    assert injection_gain > Fraction(1, 3)
    assert Fraction(3, 16) < Fraction(1, 4) - Fraction(1, 32)
    record = {
        "purpose": "Finite spatial chain identities, crossing costs and constants. No gap estimate.",
        "squared_open_base": str(open_base_sq),
        "injection_gain": str(injection_gain),
        "connected_set_entropy_coefficient": "3/16",
        "grids": [run_grid(5, 2), run_grid(7, 3), run_grid(8, 3)],
    }
    output = json.dumps(record, indent=2, sort_keys=True) + "\n"
    if args.write:
        OUTPUT.write_text(output, encoding="utf-8")
    print(output, end="")


if __name__ == "__main__":
    main()
