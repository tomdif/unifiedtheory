"""Rational local certificate for the dimension-weighted forest bound.
Reuses the exact Wick integrator from wilson_vertex_moments, no swarm imports.
"""

from argparse import ArgumentParser
from pathlib import Path
import json
import sys

sys.dont_write_bytecode = True
if not __debug__:
    raise RuntimeError("Assertions required")
import wilson_vertex_moments as p
import itertools as it
from collections import Counter
from functools import lru_cache
from fractions import Fraction as Q

ROUTE = (0, -360, -206, -42, 128, 378, 600)
REDUCED = (0, -361, -207, -44, 128, 377, 599)


def tree_count(mask, edges):
    if not mask:
        return 0
    a = [1 << i for i in range(8)]
    for i, j in edges:
        z = a[i] | a[j]
        for k in range(8):
            if z & (1 << k):
                a[k] = z
    return len({a[i] for i in range(8) if (mask >> i) & 1})


def cases(blocks, cap):
    n = len(blocks)
    inside = sum(cap[i][i] for i in range(n)) // 2
    owner = [next(i for i, b in enumerate(blocks) if u in b) for u in range(8)]
    flat = [
        {
            tuple(sorted((owner[x], owner[x + 1])))
            for x in range(0, 8, 2)
            if i not in (owner[x], owner[x + 1])
        }
        for i in range(n)
    ]
    internal = [tuple(sum(p.adjacent(i, j) for j in b) for i in b) for b in blocks if len(b) > 1]
    trees = sum(1 << i for i, d in enumerate(internal) if sum(d) == 2 * (len(d) - 1))
    f = 8 - n
    patterns = []
    for i in range(n):
        choices = ([], [])
        for x in it.product(*(range(cap[i][j] + 1) for j in range(i))):
            row = tuple(j for j, c in enumerate(x) for _ in range(c))
            choices[len(row) % 2].append(row)
        patterns.append(choices)
    later = [[] for _ in blocks]
    edges = []
    high = [None] * len(internal)

    def expand(i, nb, n4, n6):
        if i < 0:
            integral = p.moment(n, tuple(sorted(edges)))
            c = tree_count(trees, edges)
            yield f, inside, len(edges), integral, nb, n4, n6, c, tuple(zip(internal, high))
            return
        for row in patterns[i][len(later[i]) % 2]:
            d = len(row) + len(later[i])
            bend = 0
            if i >= len(internal):
                if d == 2:
                    bend = int(tuple(sorted((*row, *later[i]))) not in flat[i])
            else:
                high[i] = d
            idx = len(edges)
            for j in row:
                later[j].append(i)
                edges.append((j, i))
            yield from expand(
                i - 1,
                nb + bend,
                n4 + int(i >= len(internal) and d == 4),
                n6 + int(i >= len(internal) and d == 6),
            )
            del edges[idx:]
            for j in row:
                later[j].pop()

    yield from expand(n - 1, 0, 0, 0)


@lru_cache(None)
def rhs(f, J, m, I, b, g, k, c):
    return (
        Q(2) ** (12 * (3 * J + m) - 4 * b - 24 * g - 36 * k)
        * I**24
        / 3 ** (48 * f)
        * Q(324, 73) ** (4 * g)
        * Q(746496, 581761) ** (3 * k)
        * Q(3, 4) ** (24 * c)
    )


@lru_cache(None)
def lower(n):
    # Odd Taylor lower bound at 48 n/1000, split in 32 parts.
    x = Q(3 * n, 2000)
    y = Q(1)
    for k in range(59, 0, -1):
        y = 1 + x * y / k
    assert y > 0
    return (y**32 * (1 << 320)) // 1


@lru_cache(None)
def minimum(internal, external, prices):
    if not internal:
        return 0 if external == 0 else None
    z = internal[0]
    options = []
    for e in range(0, min(6 - z, external) + 1):
        y = minimum(internal[1:], external - e, prices)
        if y is not None:
            options.append(prices[z + e] + y)
    return min(options) if options else None


def run():
    # Every nonempty subset of the eight directions satisfies the edge bound.
    edge_max = []
    for n in range(1, 9):
        m = max(
            sum(p.adjacent(i, j) for i, j in it.combinations(x, 2))
            for x in it.combinations(range(8), n)
        )
        assert 7 * m <= 24 * (n - 1)
        edge_max.append(m)
    assert all(a <= b for a, b in zip(REDUCED, ROUTE))
    prices = [ROUTE, REDUCED]
    for vec in prices:
        # (1+1/1000)^520 need not be used; 2*251/1000 < 3/4 log 2.
        assert max(vec[i + 1] - vec[i] for i in range(1, 6)) <= 251
        assert 2 * Q(251, 1000) < Q(3, 4) * 2 * (Q(1, 3) + Q(1, 81))
    counts = Counter()
    histogram = Counter()
    best = {}
    classes = 0
    for blocks, size in p.representatives():
        classes += 1
        cap = p.capacity(blocks)
        n = 0
        for *args, blocks_and_totals in cases(blocks, cap):
            n += 1
            counts[args[0]] += 1
            histogram[args[-1]] += 1
            r = rhs(*args)
            if not blocks_and_totals:
                assert r <= 1
            else:
                best[blocks_and_totals] = max(r, best.get(blocks_and_totals, Q(0)))
        assert n == p.parity_count(cap)
    assert classes == 56 and counts[0] == 2**17 and sum(counts.values()) == 246370
    records = []
    for vec in prices:
        worst = Counter()
        for blocks_and_totals, r in best.items():
            b = sum(minimum(d, t, vec) for d, t in blocks_and_totals)
            f = sum(len(d) - 1 for d, t in blocks_and_totals)
            a = r.numerator << 320
            z = r.denominator * lower(b)
            assert 0 < a < z
            worst[f] = max(worst[f], (10**12 * a + z - 1) // z)
        assert max(worst.values()) < 10**12
        records.append(dict(prices_milli=vec[1:], upper_48th_ratio_e12=dict(worst)))
    return dict(
        forest_counts=dict(counts),
        tree_components=dict(histogram),
        classes=classes,
        distinct_block_profiles=len(best),
        maximal_edges_by_size=edge_max,
        price_checks=records,
    )


if __name__ == "__main__":
    parser = ArgumentParser()
    parser.add_argument("--write", action="store_true")
    result = json.dumps(run(), sort_keys=True, indent=2) + "\n"
    if parser.parse_args().write:
        (p.ROOT / "data" / "wilson_weighted_forest.json").write_text(result)
    print(result, end="")
