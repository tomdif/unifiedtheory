"""Exact finite checks for the small-box center flux and cubical energy arguments.

    python3 -B scripts/wilson_cubical_curvature.py --write
    python3 -B scripts/wilson_cubical_curvature.py

No floating-point arithmetic. The script verifies the polynomial linearization
and discrete combinatorics, not the estimates for the nonlinear integrals.
"""
from collections import Counter
from itertools import combinations, permutations, product
from math import prod
from pathlib import Path
import argparse
import json

OUT = Path(__file__).resolve().parents[1] / "data/wilson_cubical_curvature.json"
AXES = tuple(range(4))
VERTICES = tuple(product(range(2), repeat=4))
EDGES = tuple((v, i) for v in VERTICES for i in AXES if not v[i])
EDGE_ID = {e: k for k, e in enumerate(EDGES)}


def cube():
    # 24 times the mean orientated edge chain. Equal coordinate changes
    # do nothing, so every shortest path has the same multiplicity.
    counts = {}
    for v, w in product(VERTICES, repeat=2):
        chain = Counter()
        for order in permutations(AXES):
            p = list(v)
            for i in order:
                if p[i] == w[i]:
                    continue
                p[i] = 0
                chain[EDGE_ID[tuple(p), i]] += w[i] - v[i]
                p[i] = w[i]
            assert tuple(p) == w
        counts[v, w] = {e: a for e, a in chain.items() if a}
    for v, w in counts:
        assert counts[v, w] == {e: -a for e, a in counts[w, v].items()}

    checked = 0
    # Both sides have degree at most two in each variable. Evaluate at
    # 0, 1/2 and 1, multiplying by 24 * 16 * 8 to clear denominators.
    for x in product(range(3), repeat=4):
        def l(v, i=-1):
            return prod((x[k] if v[k] else 2-x[k]) for k in AXES if k != i)

        for i in AXES:
            got = [0] * len(EDGES)
            for (v, w), row in counts.items():
                weight = l(v) * (2*w[i]-1) * l(w, i)
                for e, a in row.items():
                    got[e] += a * weight
            for e, (v, k) in enumerate(EDGES):
                want = 24*16*l(v, i) if i == k else 0
                assert got[e] == want, (x, i, e, got[e], want)
                checked += 1
    assert checked == 81*4*32
    return {"ordered_vertex_pairs": len(counts), "polynomial_evaluations": checked,
            "edge_form_coefficients": checked//81}


def dot(a, b):
    return bin(a & b).count("1") & 1


def apply(rows, x):
    return sum(dot(r, x) << i for i, r in enumerate(rows))


def alternating_matrix(bits):
    # m is the spatial radical, a the three temporal signs.
    m, a = bits & 7, bits >> 3
    x, y, z = (m >> k & 1 for k in range(3))
    return (z*2 + y*4 + (a & 1)*8,
            z + x*4 + (a & 2)*4,
            y + x*2 + (a & 4)*2, a)


def anticommutator(i, j):
    # Q8 elements have encoding 0,1,2,3 for 1,i,j,k and sign bit 4.
    i &= 3
    j &= 3
    return int(bool(i and j and i != j))


def q8_rows(q):
    return tuple(sum(anticommutator(i, j) << k for k, j in enumerate(q)) for i in q)


def orbits():
    # Global conjugation through SO(3) on a nonparallel signed pair.
    rotations = []
    for pp in permutations((1, 2, 3)):
        inversions = sum(i > j for i, j in combinations(pp, 2))
        for flips in range(8):
            if (inversions + bin(flips).count("1")) & 1:
                continue
            images = [0] + [v + 4*(flips >> j & 1) for j, v in enumerate(pp)]
            rotations.append(images + [i ^ 4 for i in images])
    assert len(rotations) == 24
    sets = {}
    for q in product(range(8), repeat=4):
        rows = q8_rows(q)
        if not any(rows):
            continue
        orbit = {tuple(rotation[i] for i in q) for rotation in rotations}
        assert len(orbit) == 24
        sets.setdefault(rows, set()).add(min(orbit))
        colors = {sum(anticommutator(i, j) << k for k, j in enumerate(q))
                  for i in (1, 2, 3)}
        assert colors == {apply(rows, x) for x in range(16)} - {0}
    assert len(sets) == 35 and all(len(x) == 4 for x in sets.values())
    return sets


def twists():
    sets = orbits()
    ranks = Counter()
    parity_tests = 0
    for bits in range(64):
        m, a = bits & 7, bits >> 3
        rows = alternating_matrix(bits)
        image = {apply(rows, j) for j in range(16)}
        rank = len(image).bit_length()-1
        ranks[rank] += 1
        assert (rank == 2) == (rows in sets)
        assert (rank == 4) == bool(dot(m, a))
        pf = ((rows[0] >> 1 & 1)*(rows[2] >> 3 & 1)
              - (rows[0] >> 2 & 1)*(rows[1] >> 3 & 1)
              + (rows[0] >> 3 & 1)*(rows[1] >> 2 & 1))
        assert pf % 2 == dot(m, a)
        if not m:
            continue
        M = tuple(r & 7 for r in rows[:3])
        assert {j for j in range(8) if not apply(M, j)} == {0, m}
        rho_space = {apply(M, j) for j in range(8)}
        assert rho_space == {r for r in range(8) if not dot(m, r)}
        if rank == 2:
            v = next(j for j in range(8) if apply(M, j) == a)
            assert image == {r + 8*dot(r, v) for r in rho_space}
        if a:
            continue
        reps = [i for i in range(8) if i < (i ^ m)]
        for e in range(8):
            assert apply(M, e) == apply(M, e ^ m)
            for r in rho_space:
                coefficient = sum(2*(-1)**(dot(apply(M, v), e)+dot(v, r)) for v in reps)
                assert coefficient == 8*int(apply(M, e) == r)
                parity_tests += 1
    assert ranks == {0: 1, 2: 35, 4: 28}
    return {"ranks": {str(k): ranks[k] for k in sorted(ranks)},
            "noncommuting_Q8_tuples": 24 * sum(map(len, sets.values())),
            "conjugation_orbits": sum(map(len, sets.values())), "parity_tests": parity_tests}


def main():
    if not __debug__:
        raise RuntimeError("Assertions required")
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("--write", action="store_true")
    args = ap.parse_args()
    result = json.dumps({"cube": cube(), "twists": twists()}, sort_keys=True, indent=2) + "\n"
    if args.write:
        OUT.write_text(result)
    else:
        assert OUT.read_text() == result
    print(result, end="")


if __name__ == "__main__":
    main()
