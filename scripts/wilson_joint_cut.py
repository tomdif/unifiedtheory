#!/usr/bin/env python3
"""Exact geometry and additive curl checks for WILSON_JOINT_CUT.md."""

import argparse
from collections import Counter
from functools import lru_cache
from itertools import combinations, product
import json
from pathlib import Path

if not __debug__:
    raise RuntimeError("Run without -O to enable the checks.")


@lru_cache(None)
def vertices(period, interval, trim=0):
    if interval is None:
        return frozenset(range(period))
    left, right = interval
    return frozenset(i % period for i in range(left + trim, right + 1 - trim))


def expand(interval, extra):
    return interval[0] - extra, interval[1] + extra


def geometry():
    """Known full walls and disjointness from preceding records, including wraps."""
    periods = (1103, 671, 389, 277)
    counts = Counter()
    masks = Counter()

    def check(domain, target, prescribed, history):
        d = domain.count(None)
        margin = 4**d  # L=1 is sufficient to test the combinatorics.
        for axis, (outer, inner) in enumerate(zip(domain, target)):
            if outer is None:
                assert inner is None
            elif axis in prescribed:
                assert outer == inner
                for endpoint in outer:
                    wall = list(domain)
                    wall[axis] = (endpoint, endpoint)
                    assert any(all(vertices(n, face) <= vertices(n, record)
                                   for n, face, record in zip(periods, wall, old))
                               for old in history)
                    counts["known_walls"] += 1
            else:
                assert outer[0] + margin <= inner[0] <= inner[1] <= outer[1] - margin
        for old in history:
            assert any(vertices(n, previous).isdisjoint(vertices(n, box, 1))
                       for n, previous, box in zip(periods, old, domain))
            counts["exterior_history_pairs"] += 1
        if not d:
            assert all(1 <= high - low <= 800 for low, high in domain)
            masks[sum(1 << i for i in prescribed)] += 1
            return

        i = domain.index(None)
        n = periods[i]
        num = 2 * (n // (8 * margin))
        grid = [n * j // num for j in range(num + 1)]
        strips = list(zip(grid, grid[1:]))
        assert [v for a, b in strips for v in range(a, b)] == list(range(n))
        prior = list(history)
        for parity in (0, 1):
            for interval in strips[parity::2]:
                assert 4 * margin <= interval[1] - interval[0] <= 8 * margin
                region, record = list(domain), list(target)
                region[i] = interval if parity else expand(interval, margin)
                record[i] = interval
                for j, inner in enumerate(target):
                    if inner is not None and j not in prescribed:
                        if parity:
                            region[j] = expand(inner, margin // 2)
                        else:
                            record[j] = expand(inner, margin // 2)
                check(region, record, prescribed | ({i} if parity else set()), prior)
                # Descendant enlargements are not observations of the sibling.
                prior.append(record)

    check([None] * 3 + [(-65, 65)], [None] * 3 + [(-1, 1)], set(), [])
    assert set(masks) == set(range(8))
    return dict(periods=periods, leaves_by_wall_mask=[masks[i] for i in range(8)],
                **counts)


def step(x, i, sign=1):
    y = list(x)
    y[i] += sign
    return tuple(y)


def reflection():
    """Integer harmonic 2-forms with zero tangential components on selected walls."""
    axes = range(4)
    side = 4
    checked = Counter()
    for wall_count in range(4):
        # A_0 is independent of x_0. Each sine factor has positive Laplacian 2.
        spatial = range(1, wall_count)
        height = [1, 2]
        for _ in range(side - 1):
            height.append((2 + 2 * len(spatial)) * height[-1] - height[-2])

        def edge(x, i):
            value = height[x[3]] if i == 0 else 0
            for j in spatial:
                value *= (0, 1, 0, -1, 0)[x[j]]
            return value

        @lru_cache(None)
        def face(x, i, j):
            y, sign = list(x), 1
            for axis in range(wall_count):
                normal = int(axis in (i, j))
                if y[axis] < 0:
                    y[axis] = -y[axis] - normal
                    if not normal:
                        sign *= -1
                if y[axis] + normal > side:
                    y[axis] = 2 * side - y[axis] - normal
                    if not normal:
                        sign *= -1
            y = tuple(y)
            f = edge(y, i) + edge(step(y, i), j) - edge(step(y, j), i) - edge(y, j)
            if any(y[a] in (0, side) and a not in (i, j) for a in range(wall_count)):
                assert f == 0
            return sign * f

        def diff(x, i, j, k):
            return face(step(x, i), j, k) - face(x, j, k)

        for x in product(*(range(-1, side + 1) if a < wall_count else range(1, side - 1)
                           for a in axes)):
            for i, j, k in combinations(axes, 3):
                assert diff(x, i, j, k) - diff(x, j, i, k) + diff(x, k, i, j) == 0
                checked["closed"] += 1
            for i in axes:
                assert sum(face(x, j, i) - face(step(x, j, -1), j, i)
                           for j in axes if j != i) == 0
                checked["coclosed"] += 1
            for i, j in combinations(axes, 2):
                assert sum(face(step(x, k), i, j) + face(step(x, k, -1), i, j)
                           for k in axes) == 8 * face(x, i, j)
                checked["harmonic"] += 1
        face.cache_clear()
    return dict(checked)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--write", action="store_true")
    args = parser.parse_args()
    result = dict(scope="Finite geometric tests only. No Wilson integral or entropy evaluation.",
                  geometry=geometry(), reflection=reflection())
    record = json.dumps(result, sort_keys=True, indent=2, allow_nan=False) + "\n"
    if args.write:
        (Path(__file__).resolve().parents[1] / "data" / "wilson_joint_cut.json").write_text(record)
    print(record, end="")
