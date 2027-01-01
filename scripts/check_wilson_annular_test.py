#!/usr/bin/env python3
"""Exact finite constants and combinatorial checks for WILSON_ANNULAR_TEST.md."""
import json
from fractions import Fraction as Q
from math import comb, isqrt

S = Q(68, 1000)
P = Q(219, 1000)
MEMORY = 8
ROUNDS = 20
UNIT = 10**15
DIRECTIONS = (1, -1, 2, -2, 3, -3)


def exponential(x):
    """Rational lower and upper bound on exp(x) for 0 <= x <= 1."""
    assert 0 <= x <= 1
    term = total = Q(1)
    for i in range(1, 25):
        term *= x / i
        total += term
    return total, total + term * x / 25 / (1 - x / 26)


def inverse_sqrt(x):
    lo = isqrt(UNIT**2 * x.denominator // x.numerator)
    assert lo * lo * x <= UNIT**2 < (lo + 1) ** 2 * x
    return Q(lo, UNIT), Q(lo + 1, UNIT)


def binary_upper():
    r = 4 * S
    total = Q(0)
    for j in range(3):
        w = 1 + r * (j + 1)
        sign = (-1)**j * comb(3, j + 1)
        side = int(sign < 0)
        value = sum(comb(j, k) * exponential((j - 2 * k)**2 * r / (2 * w))[side]
                    for k in range(j + 1))
        total += sign * inverse_sqrt(w)[side] * value / 2**j
    assert total > 0
    upper = 1 - total / exponential(r / 2)[1]
    assert upper < Q(218819, 1000000) < P
    return upper


def canonical(word):
    seen = {}
    labels = []
    for a in word:
        if a not in seen:
            k = 1 + len(seen) // 2
            seen[a] = k
            seen[-a] = -k
        labels.append(seen[a])
    return tuple(labels)


def walk(word):
    pt = [0] * 3
    positions = [tuple(pt)]
    for a in word:
        pt[abs(a) - 1] += 1 if a > 0 else -1
        positions.append(tuple(pt))
    return positions


def near(x, y):
    return sum(abs(u - v) for u, v in zip(x, y)) == 1


def extend(word):
    vertices = set(walk(word))
    for a in DIRECTIONS:
        new = word + (a,)
        if walk(new)[-1] not in vertices:
            yield new


def check_geometry(word):
    points = walk(word)
    i_by_position = {v: i for i, v in enumerate(points)}
    shortcuts = {(i, j) for i in range(len(points)) for j in range(i + 2, len(points))
                 if near(points[i], points[j])}
    forced = set()
    collisions = 0
    turns = 0
    for i in range(len(word) - 1):
        if abs(word[i]) == abs(word[i + 1]):
            continue
        w = tuple(u + v - a for u, v, a in zip(points[i], points[i + 2], points[i + 1]))
        if i >= 2:
            prior = tuple(u + v - a for u, v, a
                          in zip(points[i - 2], points[i], points[i - 1]))
            assert (w == prior) == (word[i + 1] == -word[i - 2])
            if w == prior:
                continue
        turns += 1
        if w in i_by_position:
            collisions += 1
            j = i_by_position[w]
            assert any(tuple(sorted((j, u))) in shortcuts for u in (i, i + 2))
        else:
            for u in (i, i + 2):
                edge = (points[u], w)
                assert edge not in forced
                forced.add(edge)
    assert collisions <= 2 * len(shortcuts)
    return turns, collisions, len(shortcuts)


def finite_transfer():
    states = [()]
    shape_counts = []
    checks = 0
    for depth in range(1, MEMORY + 1):
        states = sorted({canonical(y) for x in states for y in extend(x)})
        shape_counts.append(len(states))
        for word in states:
            check_geometry(word)
            checks += 1
    index = {w: i for i, w in enumerate(states)}
    t = 1 - P**2 / 2
    u = (1 - P) / t**2
    assert 0 < t < 1 and 0 < u < 1
    adjacency = []
    weights = {}
    for word in states:
        row = []
        for y in extend(word):
            vertices = walk(y)
            count = sum(near(v, vertices[-1]) for v in vertices[:-2])
            corner = int(abs(y[-2]) != abs(y[-1]) and y[-1] != -y[-4])
            turns, _, _ = check_geometry(y)
            assert turns == check_geometry(word)[0] + corner
            checks += 1
            if (count, corner) not in weights:
                val = P * u**count * t**corner
                weights[count, corner] = -(-val.numerator * UNIT // val.denominator)
            row.append((index[canonical(y[1:])], weights[count, corner]))
        adjacency.append(row)
    vector = [UNIT] * len(states)
    for _ in range(ROUNDS):
        numerators = [sum(scale * vector[j] for j, scale in row) for row in adjacency]
        ratios = [Q(v, UNIT * w) for w, v in zip(vector, numerators)]
        assert all(w > 0 for w in vector)
        vector = [(x + UNIT - 1) // UNIT for x in numerators]
    ratio = max(ratios)
    assert ratio < Q(997, 1000)
    return {
        "canonical_shapes_by_length": shape_counts,
        "directed_extensions": sum(map(len, adjacency)),
        "geometry_checks": checks,
        "memory": MEMORY,
        "positive_vector_iterations": ROUNDS,
        "upward_rounding_denominator": UNIT,
        "row_ratio_upper_fraction": str(ratio),
        "row_ratio_upper_decimal": float(ratio),
        "certified_factor": "997/1000"
    }


def regression_check():
    maximum_moment = 2**7 * (4 * 6 * 8 * 10 + 1)
    signal = S**4 * 1000**4 / 2
    ratio = signal / (signal + maximum_moment)
    assert ratio > Q(97, 100)
    for i in range(2, 15):
        delta = Q(1, 10**i)
        minus = 2 * (1 - delta)**2 - 1
        plus = 1 + (1 - 2 * delta)**2 - 1
        assert minus >= Q(1, 2)
        assert plus - minus == 2 * delta**2
        assert (plus**4 - minus**4) / 2 >= delta**2 / 2
    return {
        "eighth_moment_upper": maximum_moment,
        "bit_variance_lower_fraction": str(ratio),
        "bit_variance_lower_decimal": float(ratio)
    }


def main():
    bound = binary_upper()
    print(json.dumps({
        "strength": str(S),
        "erasure_probability": str(P),
        "gaussian_contraction_upper_decimal": float(bound),
        "gaussian_contraction_upper_exact": str(bound),
        "shortest_path": finite_transfer(),
        "shared_bit": regression_check(),
        "scope": "Exact checks of Gaussian comparison and finite path weights. No Wilson mixing assumption is checked."
    }, indent=2))


if __name__ == "__main__":
    main()
