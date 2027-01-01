"""Exact finite-group and lattice checks for the two-time cumulant calculation."""

from collections import Counter
from fractions import Fraction
from itertools import combinations, product
from math import factorial


# Signed basis of the quaternions, ordered 1, i, j, k.
GROUP = (1, -1, 2, -2, 3, -3, 4, -4)
TABLE = (
    (1, 2, 3, 4),
    (2, -1, 4, -3),
    (3, -4, -1, 2),
    (4, 3, -2, -1),
)


def multiply(a, b):
    sign = 1 if a * b > 0 else -1
    return sign * TABLE[abs(a) - 1][abs(b) - 1]


def inverse(a):
    return a if abs(a) == 1 else -a


def half_trace(a):
    return a if abs(a) == 1 else 0


def shares(carriers, target):
    endpoints = (1, *carriers, target)
    return tuple(multiply(inverse(a), b) for a, b in zip(endpoints, endpoints[1:]))


def conditional_moments(r, target):
    samples = [shares(carriers, target) for carriers in product(GROUP, repeat=r - 1)]
    for sample in samples:
        restored = 1
        for value in sample:
            restored = multiply(restored, value)
        assert restored == target
    for omitted in range(r):
        counts = Counter(seq[:omitted] + seq[omitted + 1:] for seq in samples)
        assert len(counts) == len(GROUP) ** (r - 1) and set(counts.values()) == {1}
    moments = {}
    for size in range(r + 1):
        for indices in combinations(range(r), size):
            total = 0
            for sample in samples:
                observation = 1
                for i in indices:
                    observation *= half_trace(sample[i])
                total += observation
            moments[indices] = Fraction(total, len(samples))
    assert moments[tuple(range(r))] == Fraction(half_trace(target), 4 ** (r - 1))
    return moments


def partitions(indices):
    if not indices:
        yield ()
        return
    first, *rest = indices
    for blocks in partitions(rest):
        yield ((first,), *blocks)
        for i, block in enumerate(blocks):
            yield (*blocks[:i], (first, *block), *blocks[i + 1:])


def check_cumulants(r):
    conditional = {w: conditional_moments(r, w) for w in GROUP}
    # Unequal oscillating means exercise the disconnected subtraction.
    law = {(1, 1): 5, (1, -1): 1, (-1, 1): 2, (-1, -1): 2}
    mass = sum(law.values())

    def average(f):
        return sum(Fraction(weight, mass) * f(a, b) for (a, b), weight in law.items())

    covariance = average(lambda a, b: a * b) - average(lambda a, b: a) * average(lambda a, b: b)
    indices = tuple(range(2 * r))
    moments = {}
    for size in range(1, 2 * r + 1):
        for block in combinations(indices, size):
            left = tuple(i for i in block if i < r)
            right = tuple(i - r for i in block if i >= r)
            moments[block] = average(lambda a, b: conditional[a][left] * conditional[b][right])
    for block in moments:
        if not (block[0] < r <= block[-1]):
            continue
        cumulant = Fraction(0)
        for partition in partitions(block):
            coefficient = (-1) ** (len(partition) - 1) * factorial(len(partition) - 1)
            for part in partition:
                coefficient *= moments[part]
                if not coefficient:
                    break
            cumulant += coefficient
        expected = covariance / 16 ** (r - 1) if block == indices else 0
        assert cumulant == expected, (block, cumulant, expected)
    print(f"r={r}: exact proper marginals and mixed cumulants, full coefficient 16^{1-r}")


def check_path(rows, xmax):
    rows_yz = []
    for z in range(rows):
        order = range(rows) if z % 2 == 0 else reversed(range(rows))
        rows_yz.extend((4 * y, 4 * z) for y in order)
    vertices = [(2, *rows_yz[0])]
    private = set()

    def extend(point):
        previous = vertices[-1]
        delta = tuple(b - a for a, b in zip(previous, point))
        axis, = (i for i, value in enumerate(delta) if value)
        current = list(previous)
        step = 1 if delta[axis] > 0 else -1
        for _ in range(abs(delta[axis])):
            current[axis] += step
            vertices.append(tuple(current))

    for i, (y, z) in enumerate(rows_yz):
        if i:
            extend((vertices[-1][0], y, z))
        extend((xmax if i % 2 == 0 else 2, y, z))
        private.update((x, y, z) for x in range(3, xmax - 1))
    _, y, z = vertices[-1]
    assert y == 0
    extend((0, y, z))
    extend((0, 0, 0))
    extend(vertices[0])
    assert vertices[0] == vertices[-1] and len(set(vertices)) == len(vertices) - 1
    edges = {tuple(sorted((a, b))) for a, b in zip(vertices, vertices[1:])}
    for x, y, z in private:
        assert ((x, y, z), (x + 1, y, z)) in edges
        assert (x, y + 1, z) not in private and (x, y, z + 1) not in private
    assert len(private) == rows ** 2 * (xmax - 4)
    print(f"{rows}x{rows} rows: {len(private)} private links on one simple closed path")


if __name__ == "__main__":
    for r in (2, 3, 4):
        check_cumulants(r)
    for rows, xmax in ((2, 9), (4, 17), (8, 33)):
        check_path(rows, xmax)
