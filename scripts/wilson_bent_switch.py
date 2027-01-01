"""Finite checks for WILSON_SYM27_DEFECT_SHEETS and WILSON_SYM27_BENT_SWITCH.

Only checks the finite geometry and counting, including all masks on small
grids, exact weighted sums and integer local interactions on periodic pairs.
No Wilson integral is evaluated.
"""

from __future__ import annotations

import argparse
from collections import deque
from fractions import Fraction
from itertools import product
import json
from math import prod
from pathlib import Path
from random import Random

import numpy as np


def graph_trials(shape, height):
    points = list(product(*(range(n) for n in shape)))

    def neighbors(p):
        for i, n in enumerate(shape):
            for s in (-1, 1):
                q = list(p)
                q[i] = (q[i] + s) % n
                yield points.index(tuple(q))

    nbr = [set(neighbors(p)) for p in points]
    n = len(points)

    def bit(x, r):
        return 1 << ((r - 1) * n + x)

    surfaces = [
        sum(bit(x, v[x]) for x in range(n))
        for v in product(range(1, height + 1), repeat=n)
        if all(abs(v[i] - v[j]) <= 1 for i in range(n) for j in nbr[i])
    ]

    def reach(mask):
        queue = deque((x, 0) for x in range(n))
        reached = set(queue)
        while queue:
            x, r = queue.popleft()
            if r == height:
                return None
            out = []
            if mask & bit(x, r + 1):
                out.append((x, r + 1))
            if r > 0:
                out.extend((z, r - 1) for z in nbr[x] | {x})
            for v in out:
                if v not in reached:
                    reached.add(v)
                    queue.append(v)
        return [1 + max(r for j, r in reached if x == j) for x in range(n)]

    ok = 0
    for mask in range(1 << (n * height)):
        graph = reach(mask)
        exists = any(not (g & mask) for g in surfaces)
        assert (graph is not None) == exists
        if exists:
            ok += 1
            g = sum(bit(x, graph[x]) for x in range(n))
            assert g in surfaces and not g & mask
    return dict(
        shape=shape, height=height, masks=1 << (n * height), graphs=len(surfaces), solvable=ok
    )


def parity_trials():
    rng = Random(5267)
    trials = 0
    for size in range(1, 10):
        for _ in range(5):
            odds = [Fraction(rng.randrange(1, 100), rng.randrange(1, 100)) for _ in range(size)]
            even, odd = Fraction(0), Fraction(0)
            for bits in product((0, 1), repeat=size):
                val = prod((x for x, b in zip(odds, bits) if b), start=Fraction(1))
                if sum(bits) % 2:
                    odd += val
                else:
                    even += val
            a = min(min(odds), 1 / max(odds))
            assert even + odd == prod(1 + r for r in odds)
            assert even - odd == prod(1 - r for r in odds)
            assert abs(even - odd) <= (1 - a) ** size * (even + odd)
            trials += 1
    return trials


def local_energies(fields, joined):
    """Per-site integer polynomial with positive and negative time offsets."""
    shape = fields.shape

    # An unjoined pair wraps separately. A joined pair wraps after both sheets.
    def offset(dt, dx, dy, dz):
        if joined:
            full = fields.reshape((shape[0] * shape[1],) + shape[2:])
            return np.roll(full, (dt, dx, dy, dz), axis=(0, 1, 2, 3)).reshape(shape)
        return np.roll(fields, (dt, dx, dy, dz), axis=(1, 2, 3, 4))

    return (
        fields * offset(1, 0, 0, 0)
        + offset(-2, 0, 1, 0) * offset(1, 1, 0, 0) * offset(0, 0, 0, 1)
        + 3 * offset(-1, 0, 1, 1) * offset(-2, 1, 1, 0)
        + 5 * fields * offset(0, 1, 0, 0)
    ).sum(axis=0)


def toggle_trials():
    rng = np.random.default_rng(318)
    n = 5
    k = 6
    t = 24 * k
    C = np.indices((n, n, n))
    heights = [
        12
        + 24 * j
        + np.minimum(abs(C[j % 3] - 1), n - abs(C[j % 3] - 1))
        - np.minimum(C[(j + 1) % 3], n - C[(j + 1) % 3])
        for j in range(k)
    ]
    time = np.arange(t)[:, None, None, None]
    surfaces = [time >= g for g in heights]
    for g in heights:
        for a in range(3):
            assert np.max(abs(g - np.roll(g, 1, a))) <= 1
    fields = rng.integers(-5, 6, size=(2, t, n, n, n), dtype=np.int64)
    tested = 0
    for start in (0, 1):
        base = local_energies(fields, start)
        diffs = []
        for j, flip in enumerate(surfaces):
            one = np.where(flip, fields[::-1], fields)
            delta = local_energies(one, 1 - start) - base
            assert np.all(delta[abs(time - heights[j]) > 5] == 0)
            assert np.any(delta)
            diffs.append(delta)
        for bits in product((0, 1), repeat=k):
            flips = np.zeros(fields.shape[1:], dtype=bool)
            expectation = base.copy()
            for j, b in enumerate(bits):
                if b:
                    flips ^= surfaces[j]
                    expectation += diffs[j]
            pair = np.where(flips, fields[::-1], fields)
            got = local_energies(pair, (start + sum(bits)) % 2)
            assert np.array_equal(got, expectation)
            assert np.array_equal(fields, np.where(flips, pair[::-1], pair))
            tested += got.size
    return dict(
        space=n, time=t, graphs=k, sheet_assignments=2 ** (k + 1), integer_local_equalities=tested
    )


def main():
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument("--output", type=Path)
    args = cli.parse_args()
    result = dict(
        graph_checks=[graph_trials((2, 2, 2), 2), graph_trials((2, 2), 4), graph_trials((3, 2), 2)],
        rational_parity=parity_trials(),
        toggles=toggle_trials(),
    )
    s = json.dumps(result, indent=2, sort_keys=True)
    if args.output:
        args.output.write_text(s + "\n")
    print(s)


if __name__ == "__main__":
    main()
