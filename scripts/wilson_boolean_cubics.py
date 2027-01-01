#!/usr/bin/env python3
"""Finite checks of threshold geometry and the Boolean rank argument."""
from collections import Counter
from itertools import combinations, product
import json
from math import comb
from pathlib import Path
import sys

if not __debug__:
    raise RuntimeError("Run without -O to keep the checks enabled.")


def step(x, i):
    return tuple(a+(i == j) for j, a in enumerate(x))


def faces(d, L):
    directions = list(combinations(range(d), 2))
    for x in product(range(L+1), repeat=d):
        for label, (i, j) in enumerate(directions, 1):
            if x[i] < L and x[j] < L:
                boundary = {(x, i): 1, (step(x, i), j): 1,
                            (step(x, j), i): -1, (x, j): -1}
                yield label, boundary


def rank(rows, p=1009):
    pivots = {}
    for raw in rows:
        row = {j: a % p for j, a in raw.items() if a % p}
        while row:
            pivot = min(row)
            if pivot not in pivots:
                inv = pow(row[pivot], -1, p)
                pivots[pivot] = {j: (a*inv) % p for j, a in row.items()}
                break
            scale = row[pivot]
            for j, a in pivots[pivot].items():
                row[j] = (row.get(j, 0)-a*scale) % p
                if not row[j]:
                    del row[j]
    return len(pivots)


def geometry():
    # Removing the normalization of each (1,s,s^2) row does not change real rank.
    result = []
    for length in (1, 2, 3):
        rows = [{(edge, c): sign*s**c for edge, sign in f.items() for c in range(3)}
                for s, f in faces(4, length)]
        assert rank(rows) == len(rows) == 6*length**2*(length+1)**2
        result.append(len(rows))
    cube = [f for _, f in faces(3, 1)]
    assert len(cube) == 6 and rank(cube) == 5
    assert all(rank(subset) == 5 for subset in combinations(cube, 5))
    # The unique signed incidence relation has equal coefficient magnitudes.
    relations = []
    for signs in product((-1, 1), repeat=6):
        counts = Counter()
        for sign, boundary in zip(signs, cube):
            for e, a in boundary.items():
                counts[e] += sign*a
        if not any(counts.values()):
            relations.append(signs)
    assert len(relations) == 2
    return dict(core_rank_mod_1009=result, cube_rank=5, cube_signed_relations=relations)


def shifts():
    checked = 0
    for d in range(1, 9):
        length = 16*(4*d+1)
        for widths in ([length]*4, [length+1]*4, [length, length+1]*2):
            n = sum(widths)
            starts = [sum(widths[:i]) for i in range(4)]
            hits = Counter()
            for j in range(4*d+1):
                bad = {(x+8*j+a) % n for x in starts for a in range(-2, 3)}
                hits.update(bad)
            assert max(hits.values()) == 1
            checked += n
    return checked


def binary_check():
    # With two equal slots in a difference tensor, low characteristic matters.
    n = 8
    sums = 0
    for indices in product(range(n), repeat=4):
        def off(i, j):
            return indices[i] != indices[j]
        parity = (off(0, 1)*off(2, 3) + off(0, 2)*off(1, 3)
                  + off(0, 3)*off(1, 2)) % 2
        assert parity == (len(set(indices)) == 4)
        sums += 1
    for x in product((0, 1), repeat=n):
        fourth = sum(x[i]*x[j]*x[k]*x[l] for i, j, k, l in combinations(range(n), 4))
        assert fourth % 2 == (sum(x) % 8)//4
    # Principal masks may repeat, and coordinates used in different slots can coincide.
    masks = [{0, 1, 3}, {1, 2}, {0, 2, 3}, {1, 2}]
    covered = 0
    for d in range(2, 7):
        for indices in product(range(4), repeat=d):
            terms = sum((-1)**(k+1) for k in range(1, len(masks)+1)
                        for family in combinations(masks, k)
                        if set(indices) <= set.intersection(*family))
            assert terms == any(set(indices) <= s for s in masks)
            covered += 1
    return dict(fourth_tensor_entries=sums, quartic_bit_assignments=2**n,
                quartic_monomials=comb(n, 4), principal_mask_tuples=covered)


if __name__ == "__main__":
    if sys.argv[1:] not in ([], ["--write"]):
        raise SystemExit("usage: wilson_boolean_cubics.py [--write]")
    output = json.dumps(dict(geometry=geometry(), shifted_coordinates=shifts(),
                             binary=binary_check()), sort_keys=True, indent=2) + "\n"
    if sys.argv[1:]:
        (Path(__file__).resolve().parents[1]/"data"/"wilson_boolean_cubics.json").write_text(output)
    sys.stdout.write(output)
