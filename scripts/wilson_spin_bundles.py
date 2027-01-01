"""Rational high-spin prices by fusing all parallel edges on a tree cut.
See WILSON_SPIN_BUNDLES.md. Requires the two local verifiers in scripts/.
"""

import itertools as it
import json
import sys
from argparse import ArgumentParser
from collections import Counter
from fractions import Fraction as Q
from functools import lru_cache
from math import prod

sys.dont_write_bytecode = True
if not __debug__:
    raise RuntimeError("Assertions required")

import wilson_weighted_forest as forest
from wilson_weighted_forest import p

PRICES = ((0, 0, -212, -72, 105, 301, 521),)


def graph_rows(cap):
    """Multigraphs with even degrees. The final edge of each row is parity constrained."""
    n = len(cap)
    edges = []
    degree = [0] * n

    def build(i):
        if not i:
            assert degree[0] % 2 == 0
            yield tuple(edges), tuple(degree)
            return
        for counts in it.product(*(range(cap[i][j] + 1) for j in range(1, i))):
            parity = (sum(counts) + degree[i]) % 2
            for zero in range(parity, cap[i][0] + 1, 2):
                a = (zero, *counts)
                length = len(edges)
                for j, count in enumerate(a):
                    degree[j] += count
                    edges.extend([(j, i)] * count)
                degree[i] += len(edges) - length
                yield from build(i - 1)
                degree[i] -= len(edges) - length
                del edges[length:]
                for j, count in enumerate(a):
                    degree[j] -= count

    yield from build(n - 1)


@lru_cache(100000)
def split_ratio(n, edges, i):
    """Upper bound the last contraction from all 2+2 splits of a four-valent block."""
    other = [a + b - i for a, b in edges if a == i or b == i]
    assert len(other) == 4
    pool = list(edges)
    for t in other:
        pool.remove(tuple(sorted((i, t))))
    floor = None
    # Hold the first edge at i and move two of the last three to an extra node n.
    for pair in it.combinations(range(1, 4), 2):
        new = [tuple(sorted((n if k in pair else i, t))) for k, t in enumerate(other)]
        val = p.moment(n + 1, tuple(sorted(pool + new)))
        floor = val if floor is None else min(floor, val)
    ratio = 1 - floor / p.moment(n, edges)
    assert 0 <= ratio <= Q(3, 4)
    return ratio


def graphs(blocks, cap):
    n = len(cap)
    r = sum(len(b) > 1 for b in blocks)
    assert all(len(b) > 1 for b in blocks[:r])
    internal = tuple(tuple(sorted(sum(p.adjacent(i, j) for j in b) for i in b)) for b in blocks[:r])
    inside = sum(map(sum, internal)) // 2
    owner = {v: i for i, b in enumerate(blocks) for v in b}
    opposite = {tuple(sorted((owner[i], owner[i + 1]))) for i in range(0, 8, 2)}
    trees = sum(1 << i for i, d in enumerate(internal) if sum(d) == 2 * (len(d) - 1))
    for edges, deg in graph_rows(cap):
        bend = 0
        for i in range(r, n):
            if deg[i] == 2:
                ends = tuple(sorted(a + b - i for a, b in edges if i == a or i == b))
                assert len(ends) == 2
                bend += ends not in opposite
        m = p.moment(n, tuple(sorted(edges)))
        c = forest.tree_count(trees, edges)
        if c and bin(trees).count("1") > c:
            c = max(
                [
                    c,
                    *(
                        forest.tree_count(trees, [e for e in edges if v not in e])
                        for v in range(n)
                        if not (trees >> v) & 1
                    ),
                ]
            )
        ratio = forest.rhs(8 - n, inside, len(edges), m, bend, deg[r:].count(4), deg[r:].count(6), c)
        # An extra factor at a final two-node block with degree 4 in the quotient.
        # Only use one such improvement, even with several components.
        if c:
            factor = Q(3, 4)
            for i, d in enumerate(internal):
                if len(d) == 2 and deg[i] == 4:
                    factor = min(factor, split_ratio(n, tuple(sorted(edges)), i))
            ratio *= (factor * Q(4, 3)) ** 24
        room = tuple(
            min(
                5,
                sum(
                    min(len(blocks[j]), k)
                    for j, k in Counter(a + b - i for a, b in edges if i in (a, b)).items()
                ),
            )
            for i in range(r)
        )
        yield tuple(zip(internal, deg, room)), ratio


@lru_cache(None)
def growth(n, missing):
    maximum = n * (n - 1) // 2 - missing
    counts = {}
    for profile in it.product(*(range(1, min(i, 6) + 1) for i in range(1, n))):
        j = sum(profile)
        if j > maximum or sum(k < i for i, k in enumerate(profile, 1)) < missing:
            continue
        # The fundamental cuts may require a different order from this growth order.
        count = max(sum((k >= 3) + (k >= 4) for k in profile), int(2 * (j - n + 1) > n - 1))
        counts[j] = min(counts.get(j, 2 * n), count)
    assert set(counts) == set(range(n - 1, maximum + 1))
    return counts


@lru_cache(None)
def sequences(n):
    grouped = {}
    for v in it.combinations_with_replacement(range(3 if n == 2 else 2, 7), n):
        grouped.setdefault(sum(v), []).append(v)
    return grouped


@lru_cache(None)
def moves(d, t, room):
    n = len(d)
    J = sum(d) // 2
    ans = []
    for j, raw in growth(n, n * (n - 1) // 2 - J).items():
        for v in sequences(n).get(2 * j + t, ()):
            if any(a < b - (J - j) or a > b + room for a, b in zip(v, d)):
                continue
            count = raw
            if n - 1 < J and j == J and n <= 7 and sum(x % 2 for x in d) != sum(x % 2 for x in v):
                count = max(count, 1)
            ratio = Q(3, 4) ** (24 * count) / (1 << (36 * (J - j)))
            ans.append((v, ratio))
    return tuple(ans)


def constraints():
    best = {}
    counts = Counter()
    classes = 0
    for blocks, size in p.representatives():
        classes += 1
        cap = p.capacity(blocks)
        count = 0
        for data, r in graphs(blocks, cap):
            count += 1
            counts[8 - len(blocks)] += 1
            if not r:
                continue
            if not data:
                assert r <= 1
            elif data not in best or r > best[data]:
                best[data] = r
        assert count == p.parity_count(cap)
    assert classes == 56 and sum(counts.values()) == 246370 and counts[0] == 131072
    out = {}
    for data, r in best.items():
        for block_moves in it.product(*(moves(d, t, room) for d, t, room in data)):
            v = tuple(sorted(y for x, _ in block_moves for y in x))
            cost = r * prod(z for _, z in block_moves)
            if v not in out or cost > out[v]:
                out[v] = cost
    assert len(best) == 3937 and len(out) == 664
    return out, dict(classes=classes, graphs=dict(counts), profiles=len(best), degree_lists=len(out))


def check(vec, bounds):
    worst = Counter()
    for v, ratio in bounds.items():
        budget = sum(vec[i] for i in v)
        left = ratio.numerator << 320
        right = ratio.denominator * forest.lower(budget)
        assert 0 < left < right, (vec, v, left / right)
        worst[len(v)] = max(worst[len(v)], (10**12 * left + right - 1) // right)
    assert max(worst.values()) < 10**12
    return dict(prices_d2_to_d6=vec[2:], upper_48th_ratio_e12=dict(worst))


def run():
    slacks = []
    for n in range(2, 9):
        largest = max(
            sum(p.adjacent(i, j) for i, j in it.combinations(v, 2))
            for v in it.combinations(range(8), n)
        )
        gap = 24 * (n - 1) - 7 * largest
        assert gap >= 0 and (n == 8 or gap >= 17)
        slacks.append(gap)
    bounds, meta = constraints()
    return dict(**meta, threshold_slacks=slacks, checks=[check(vec, bounds) for vec in PRICES])


if __name__ == "__main__":
    parser = ArgumentParser()
    parser.add_argument("--write", action="store_true")
    data = json.dumps(run(), sort_keys=True, indent=2) + "\n"
    if parser.parse_args().write:
        (p.ROOT / "data" / "wilson_spin_bundles.json").write_text(data)
    print(data, end="")
