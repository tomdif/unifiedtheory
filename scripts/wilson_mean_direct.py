#!/usr/bin/env python3
"""Finite geometry and power checks for WILSON_MEAN_DIRECT.md."""
import json
import sys
from collections import Counter, defaultdict
from fractions import Fraction
from itertools import combinations, product
from pathlib import Path

if not __debug__:
    raise RuntimeError("Run without -O to keep all checks enabled.")

AXES = range(4)
PLANES = tuple(combinations(AXES, 2))


def step(x, i, n):
    return tuple((a + (i == j)) % n for j, a in enumerate(x))


def edges(x, i, j, n):
    # Traverse the plaquette in that order. Signs are +,+,-,-.
    return ((x, i), (step(x, i, n), j), (step(x, j, n), i), (x, j))


def rank_mod_prime(rows):
    """Exact lower bound on the scalar curl rank by sparse elimination mod 1009."""
    pivots = {}
    for row in rows:
        while row:
            key = min(row)
            coeff = row[key]
            if key not in pivots:
                inv = pow(coeff, -1, 1009)
                pivots[key] = {i: inv*v % 1009 for i, v in row.items()}
                break
            for i, a in pivots[key].items():
                v = (row.get(i, 0) - coeff*a) % 1009
                if v:
                    row[i] = v
                else:
                    row.pop(i, None)
    return len(pivots)


def box_data(l):
    points = list(product(range(l+1), repeat=4))
    interior = {(x, i) for x in points for i in AXES
                if x[i] < l and all(0 < x[j] < l for j in AXES if j != i)}
    forest = {(x, 3) for x, i in interior if i == 3 and x[3] < l-1}
    assert len(interior) == 4*l*(l-1)**3 and len(forest) == (l-1)**4
    free = interior - forest
    d = (3*l+1)*(l-1)**3
    assert len(free) == d == 3*l**4-8*l**3+6*l*l-1
    faces = [(x, i, j) for x in points for i, j in PLANES if x[i] < l and x[j] < l]
    rows = ({e: s for e, s in zip(edges(x, i, j, l+1), (1, 1, -1, -1)) if e in free}
            for x, i, j in faces)
    assert rank_mod_prime(rows) == d
    return interior, faces, d


def counts(l, n):
    boxes = (n//l)**4
    fixed = 3*n**4 + 1 - boxes*(3*l+1)*(l-1)**3
    steps = 8*boxes*(l-2)**2*(l-1)
    assert fixed - steps == 3*(n**4 - boxes*l**4) + 1 + boxes*(34*l*l-64*l+33)
    return fixed, steps


def check_packing(l, n, local):
    local_edges, local_faces, d = local
    m = n//l
    interior, strict, walls = {}, set(), set()
    multiplicity = Counter()
    retained = set()
    for base in product(range(m), repeat=4):
        def site(r):
            return tuple((l*a + x) % n for a, x in zip(base, r))

        strict.update(site(r) for r in product(range(1, l), repeat=4))
        for r, i in local_edges:
            e = site(r), i
            assert e not in interior
            interior[e] = base
        multiplicity.update((site(r), i, j) for r, i, j in local_faces)

        for normal in AXES:
            clock, *transverse = [j for j in AXES if j != normal]
            for r in product(*(range(1, l) if i != normal else (0,) for i in AXES)):
                x = site(r)
                assert x not in walls
                walls.add(x)
                for j in transverse:
                    if r[clock] < l-1 and r[j] < l-1:
                        f = (x, clock, j)
                        assert f not in retained and clock < j
                        retained.add(f)
    assert len(walls) == 4*m**4*(l-1)**3
    assert len(strict) == m**4*(l-1)**4
    graph = defaultdict(set)
    hist = Counter()
    for x in product(range(n), repeat=4):
        for i in AXES:
            y = step(x, i, n)
            assert ((x, i) in interior) == (x in strict or y in strict)
            if (x, i) not in interior:
                graph[x].add(y)
                graph[y].add(x)
        for i, j in PLANES:
            f = (x, i, j)
            border = edges(x, i, j, n)
            owners = {interior[e] for e in border if e in interior}
            copies = multiplicity[f]
            if owners:
                assert len(owners) == copies == 1
                assert f not in retained
                hist["variable"] += 1
            else:
                assert copies <= 4
                assert copies + 4*int(f in retained) <= 8
                hist[f"fixed_in_{copies}_boxes"] += 1
            if f in retained:
                assert all(v in walls for v, _ in border)
    assert sum(hist.values()) == 6*n**4

    reached, pending = {(0,)*4}, [(0,)*4]
    while pending:
        for y in graph[pending.pop()]:
            if y not in reached:
                pending.append(y)
                reached.add(y)
    assert len(reached) == len(graph) == n**4 - len(strict)
    fixed, steps = counts(l, n)
    assert fixed == 4*n**4 - len(interior) - len(graph) + 1
    assert len(retained) == steps
    return dict(side=n, box_steps=l, box_count=m**4, dirichlet_rank=d,
                free_interface_links=fixed, open_chain_steps=steps, face_counts=dict(hist))


def check_scales():
    remainder = 11-Fraction(29, 2)
    assert remainder == Fraction(-7, 2) and remainder + Fraction(5, 2) == -1
    assert 13-29 <= -1
    trials = 0
    for l in (3, 7, 64, 10_000):
        for b in (2*l**29, 2*(l+1)**29-1):
            for n in (b, b+l-1, 2*b+1, b*b):
                fixed, steps = counts(l, n)
                assert 0 <= (fixed-steps)*l*l <= 50*n**4
                assert 0 <= fixed*l <= 10*n**4
                trials += 1
    return trials


if __name__ == "__main__":
    if sys.argv[1:] not in ([], ["--write"]):
        raise SystemExit("usage: wilson_mean_direct.py [--write]")
    packings = []
    for length in (3, 4):
        local = box_data(length)
        for n in (2*length, 2*length+1):
            packings.append(check_packing(length, n, local))
    result = dict(packings=packings, enumerated_faces=sum(6*p["side"]**4 for p in packings),
                  large_integer_scale_checks=check_scales())
    record = json.dumps(result, sort_keys=True, indent=2) + "\n"
    if sys.argv[1:]:
        (Path(__file__).resolve().parents[1]/"data"/"wilson_mean_direct.json").write_text(record)
    sys.stdout.write(record)
