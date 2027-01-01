#!/usr/bin/env python3
"""Exact integer check of the vertex inequalities in WILSON_VERTEX_MOMENTS.md.

Uses only Python's standard library. Operates on the edge multiplicities
after high-spin components have been contracted. No reference lookup tables.
"""
from argparse import ArgumentParser
from collections import Counter
from fractions import Fraction as Q
from functools import lru_cache
from itertools import permutations, product
from math import factorial, prod
from pathlib import Path
import json

if not __debug__:
    raise RuntimeError("Run without -O")

ROOT = Path(__file__).resolve().parents[1]
D = (None, -10, -2, 1, 16, 38, 61)
GROUP = [tuple(2*pi[i//2] + (i % 2 ^ flip[i//2]) for i in range(8))
         for pi in permutations(range(4)) for flip in product(range(2), repeat=4)]


def adjacent(i, j):
    return i//2 != j//2


def partitions(seq):
    """Generate every partition with blocks sorted by their least element."""
    if not seq:
        yield ()
        return
    for p in partitions(seq[1:]):
        yield (seq[:1],) + p
        for i, b in enumerate(p):
            yield (seq[:1]+b,) + p[:i] + p[i+1:]


def representatives():
    assert len(set(GROUP)) == 384
    seen = set()
    total, usable = 0, 0
    for p in partitions(tuple(range(8))):
        total += 1
        # An opposite pair is the only disconnected induced block.
        if any(len(g) == 2 and not adjacent(*g) for g in p):
            continue
        usable += 1
        if p in seen:
            continue
        orbit = {tuple(sorted(tuple(sorted(m[i] for i in b)) for b in p)) for m in GROUP}
        assert p in orbit and not seen.intersection(orbit)
        seen.update(orbit)
        yield tuple(sorted(p, key=lambda b: (-len(b), b))), len(orbit)
    assert total == 4140 and usable == len(seen) == 3411


@lru_cache(None)
def pairings(half):
    """All Wick pairings. A self-pair contributes two, others add a new edge."""
    if not half:
        return {(): 1}
    i = half[0]
    out = Counter()
    for p in range(1, len(half)):
        j = half[p]
        for mask, num in pairings(half[1:p]+half[p+1:]).items():
            if i == j:
                out[mask] += 2*num
            else:
                out[tuple(sorted(((i, j),)+mask))] += num
    return dict(out)


@lru_cache(200000)
def moment(n, edges):
    """Integral of products of 2 times inner products of uniform S^3 vectors."""
    if not edges:
        return Q(1)
    d = [0]*n
    for a, b in edges:
        d[a] += 1
        d[b] += 1
    i = min(range(n), key=d.__getitem__)
    assert d[i] % 2 == 0
    if n == 2:
        m = d[i]//2
        return Q(factorial(2*m), factorial(m)*factorial(m+1))
    half, rest = [], []
    for a, b in edges:
        if a == i:
            half.append(b-1)
        elif b == i:
            half.append(a)
        else:
            rest.append((a-int(a > i), b-int(b > i)))
    if not half:
        return moment(n-1, tuple(rest))
    ans = Q(0)
    for add, m in pairings(tuple(sorted(half))).items():
        ans += m*moment(n-1, tuple(sorted((*rest, *add))))
    return ans/factorial(d[i]//2+1)


def block_minimum(block):
    """Lower bounds for the sum of hundredths at each possible cross degree."""
    result = [0]
    for i in block:
        d = sum(adjacent(i, j) for j in block)
        assert d >= 1
        costs = D[d:]
        result = [min(x+costs[k-j] for j, x in enumerate(result) if 0 <= k-j < len(costs))
                  for k in range(len(result)+len(costs)-1)]
    return result


def capacity(blocks):
    return [[sum(adjacent(a, b) for a in x for b in y) for y in blocks] for x in blocks]


def parity_count(cap):
    # Independent count by expanding the parity projector over signs.
    n = len(cap)
    ans = 0
    for signs in product([-1, 1], repeat=n):
        ans += prod((cap[i][j]+1 if signs[i] == signs[j] else 1-cap[i][j] % 2)
                    for i in range(n) for j in range(i))
    assert ans % (1 << n) == 0
    return ans >> n


def cases(blocks, cap):
    n = len(blocks)
    inside = sum(cap[i][i] for i in range(n))//2
    owner = [next(i for i, b in enumerate(blocks) if u in b) for u in range(8)]
    # A flat pair at a singleton requires some opposite pair in the two
    # destination blocks, possibly the same block.
    flat = [{tuple(sorted((owner[x], owner[x+1]))) for x in range(0, 8, 2)
             if i not in (owner[x], owner[x+1])} for i in range(n)]
    dp = [block_minimum(b) if len(b) > 1 else None for b in blocks]
    f = 8-n
    r = sum(t is not None for t in dp)
    patterns = []
    for i in range(n):
        choices = ([], [])
        for x in product(*(range(cap[i][j]+1) for j in range(i))):
            row = tuple(j for j, c in enumerate(x) for _ in range(c))
            choices[len(row) % 2].append(row)
        patterns.append(choices)
    later = [[] for _ in blocks]
    edges = []

    def expand(i, b, nb, n4, n6):
        if i < 0:
            integral = moment(n, tuple(sorted(edges)))
            yield f, inside, len(edges), integral, nb, n4, n6, b-f-r
            return
        for row in patterns[i][len(later[i]) % 2]:
            d = len(row) + len(later[i])
            cost = b
            bend = 0
            if dp[i] is None:
                if d == 2:
                    bend = int(tuple(sorted((*row, *later[i]))) not in flat[i])
            else:
                cost += dp[i][d]
            idx = len(edges)
            for j in row:
                later[j].append(i)
                edges.append((j, i))
            yield from expand(i-1, cost, nb+bend, n4+int(dp[i] is None and d == 4),
                              n6+int(dp[i] is None and d == 6))
            del edges[idx:]
            for j in row:
                later[j].pop()
    yield from expand(n-1, 0, 0, 0, 0)


@lru_cache(None)
def exp_lower(b):
    # Taylor through odd order bounds exp from below on the entire real line.
    x = Q(3*b, 100)
    term = Q(1)
    for k in range(79, 0, -1):
        term = 1+x*term/k
    assert term > 0
    return (term**16 * (1 << 192))//1


@lru_cache(None)
def check(f, inside, m, integral, nb, n4, n6, b):
    ratio = Q(2)**(12*(3*inside+m)-4*nb-24*n4-36*n6)*integral**24/3**(48*f)
    ratio *= Q(324, 73)**(4*n4)*Q(746496, 581761)**(3*n6)
    left = ratio.numerator << 192
    right = exp_lower(b)*ratio.denominator
    assert 0 < left <= right, (f, inside, m, integral, nb, n4, n6, b)
    return left == right, (10**12*left + right-1)//right


def run():
    assert 4*max(D[i+1]-D[i] for i in range(1, 6)) < 100
    k4 = tuple((i, j) for i in range(4) for j in range(i+1, 4) for _ in range(2))
    assert moment(4, k4) == Q(121, 36)
    rows = []
    worst = Counter()
    counts = Counter()
    for blocks, size in representatives():
        cap = capacity(blocks)
        n = eq = 0
        f = 8-len(blocks)
        for key in cases(blocks, cap):
            n += 1
            equal, upper = check(*key)
            eq += equal
            worst[f] = max(worst[f], upper)
        assert n == parity_count(cap) and (f == 0 or eq == 0)
        counts[f] += n
        rows.append(dict(blocks=blocks, orbit=size, even_patterns=n, equal=eq))
    assert len(rows) == 56 and counts[0] == 2**17
    assert all(worst[f] < 10**12 for f in range(1, 8))
    return dict(classes=len(rows), forest_counts=dict(counts),
                max_48th_power_ratio_upper_e12=dict(worst),
                distinct_checks=check.cache_info().currsize, details=rows)


if __name__ == "__main__":
    p = ArgumentParser()
    p.add_argument("--write", action="store_true")
    args = p.parse_args()
    text = json.dumps(run(), indent=2, sort_keys=True) + "\n"
    if args.write:
        (ROOT / "data" / "wilson_vertex_moments.json").write_text(text)
    print(text, end="")
