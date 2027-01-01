#!/usr/bin/env python3
"""Exact geometry checks for the rooted forest and all bypasses of a deleted cube."""

from collections import Counter
from fractions import Fraction as F
from itertools import product

from probe_yang_mills_sparse_observed_cubes import Edge, Face, moved


def straight_path(start, end):
    """Return the oriented edges of one straight leg."""
    changed = [axis for axis in range(3) if start[axis] != end[axis]]
    if not changed:
        return []
    assert len(changed) == 1
    axis = changed[0]
    step = 1 if end[axis] > start[axis] else -1
    result = []
    point = start
    while point != end:
        other = moved(point, axis, step)
        result.append((Edge(point if step == 1 else other, axis), step))
        point = other
    return result


def bypass(edge, side):
    x, y, z = edge.base
    end = moved(edge.base, edge.axis)
    if edge.axis == 0:
        assert x == side - 1
        vertices = [edge.base, (0, y, z), (0, 0, z), (side, 0, z), end]
        filling = [Face((i, j, z), 0, 1) for i in range(side) for j in range(y)]
    else:
        vertices = [edge.base, (0, y, z), (0, end[1], end[2]), end]
        filling = [Face((i, y, z), 0, edge.axis) for i in range(x)]
    path = []
    for start, finish in zip(vertices, vertices[1:]):
        path.extend(straight_path(start, finish))
    return path, filling


def check(side):
    inside = set(product(range(1, side), repeat=3))
    erased = {
        Edge(start, axis)
        for start in product(range(side + 1), repeat=3)
        for axis in range(3)
        if start[axis] < side and (start in inside or moved(start, axis) in inside)
    }
    forest = {Edge(moved(point, 0, -1), 0) for point in inside}
    assert forest <= erased and len(forest) == len(inside)
    for point in inside:
        while point in inside:
            point = moved(point, 0, -1)
            assert Edge(point, 0) in forest
        assert point[0] == 0

    weighted_incidence = Counter()
    for edge in erased - forest:
        path, filling = bypass(edge, side)
        assert all(link in forest or link not in erased for link, _ in path)
        boundary = Counter({edge: 1})
        for link, sign in path:
            boundary[link] -= sign
        surface = Counter()
        for face in filling:
            for link, sign in face.word():
                surface[link] += sign
            weighted_incidence[face] += len(filling)
        # The oriented elementary rectangles fill the loop up to reversal.
        assert any(
            all(boundary[key] == direction * surface[key] for key in boundary.keys() | surface.keys())
            for direction in (1, -1)
        )
    congestion = max(weighted_incidence.values())
    assert congestion <= side**2 + side**3
    return len(erased - forest), congestion


def check_boundary_compression():
    """Use a reversible four-state transfer whose slow mode involves the erased bit."""
    signs = (-1, 1)
    states = list(product(signs, repeat=2))
    slow_rate, fast_rate = F(1, 2), F(1, 10)
    slow = {(z, s): (24 * z + 7 * s) / F(25) for z, s in states}
    fast = {(z, s): (-7 * z + 24 * s) / F(25) for z, s in states}

    def kernel(ticks, x, y):
        sign_product = x[0] * x[1] * y[0] * y[1]
        return 1 + slow_rate**ticks * slow[x] * slow[y] + fast_rate**ticks * (fast[x] * fast[y] + sign_product)

    assert all(kernel(1, x, y) > 0 for x, y in product(states, repeat=2))
    root_good = {-1: F(19, 20), 1: F(9, 10)}
    weight = {(z, s): root_good[z]**2 + F(s, 50) for z, s in states}

    def compress(values):
        return {z: sum(weight[z, s] * values[z, s] for s in signs) / (2 * root_good[z]) for z in signs}

    c0 = compress({x: F(1) for x in states})
    c1 = compress(slow)
    inner = lambda f, g: sum(f[z] * g[z] for z in signs) / 2
    lower = F(3, 5)
    diagonal_0 = inner(c0, c0) - lower
    diagonal_1 = inner(c1, c1) - lower
    assert min(diagonal_0, diagonal_1) > 0
    assert diagonal_0 * diagonal_1 >= inner(c0, c1)**2

    for half_period in (3, 6):
        total_trace = 1 + slow_rate**(2 * half_period) + 2 * fast_rate**(2 * half_period)
        marginal = {
            (z, w): sum(kernel(half_period, (z, s), (w, t))**2 for s, t in product(signs, repeat=2))
            / (4 * total_trace)
            for z, w in product(signs, repeat=2)
        }
        assert sum(marginal.values()) == 4
        for steps in (1, 2):
            # Difference T^steps A T^(-steps)-A for the two off-diagonal entries 1 and 2.
            left = slow_rate**steps - 1
            right = 2 * (1 / slow_rate**steps - 1)
            norm = sum(
                (left * slow[x] + right * slow[y])**2 for x, y in product(states, repeat=2)
            ) / (16 * total_trace)
            retained_norm = F(0)
            for z, w in product(signs, repeat=2):
                compressed = left * c1[z] * c0[w] + right * c0[z] * c1[w]
                retained_value_squared = compressed**2 / (total_trace * marginal[z, w])
                retained_norm += marginal[z, w] * retained_value_squared / 4
            assert 0 < lower**2 * norm <= retained_norm <= norm


if __name__ == "__main__":
    count = 0
    for side in range(3, 12):
        paths, congestion = check(side)
        count += paths
        print(f"side {side:2}: {paths:4} bypasses, maximum area-weighted face count {congestion}")
    print(f"PASS: {count} rooted cube bypasses, their boundary words and congestion bounds")
    check_boundary_compression()
    print("PASS: 4 matched-period heat contrasts in a four-state transfer with an erased coordinate")
