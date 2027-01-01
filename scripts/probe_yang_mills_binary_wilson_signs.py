#!/usr/bin/env python3
"""Exact checks for the conditional twelve-edge Wilson cube."""

from collections import Counter
from fractions import Fraction as Q
from itertools import combinations, product

from probe_yang_mills_bianchi_cubic import ORDER, spatial_path
from probe_yang_mills_sparse_observed_cubes import qdot, qmul, qstar


def geometry():
    edges = {(tuple(x) + (0,), j) for x in product(range(2), repeat=3)
             for j in range(3) if x[j] == 0}
    assert len(edges) == 12
    faces = Counter()
    for x, j in edges:
        for k in range(4):
            if k == j:
                continue
            for side in (0, -1):
                base = list(x)
                base[k] += side
                faces[tuple(base), min(j, k), max(j, k)] += 1
    assert Counter(faces.values()) == {1: 48, 4: 6}
    copies = set()
    for (x, j, k), intersections in faces.items():
        if k != 3:
            continue
        assert intersections == 1
        shifted = (*x[:3], 1 if x[3] == 0 else -1)
        copies.add((shifted, j))
    assert len(copies) == 24


def cayley(v):
    norm_sq = qdot(v, v)
    return ((4 - norm_sq) / (4 + norm_sq), *(4 * x / (4 + norm_sq) for x in v))


def cross(u, v):
    return (u[1] * v[2] - u[2] * v[1], u[2] * v[0] - u[0] * v[2],
            u[0] * v[1] - u[1] * v[0])


def triple_sum(arguments):
    paths = [cayley(v) for v in arguments]
    assert all(qdot(q, q) == 1 for q in paths)
    faces = [qmul(q, qstar(paths[(i + 1) % 6]))[1:] for i, q in enumerate(paths)]
    return sum(qdot(x, cross(y, z)) for x, y, z in combinations(faces, 3))


def check_sign_families():
    zero = (Q(0),) * 3
    # After clearing denominators the identities have degree at most 36.
    for j in range(1, 49):
        r = Q(j, 103)
        x = (r, Q(0), Q(0))
        y = (Q(0), r, Q(0))
        positive = triple_sum((zero, (r, Q(0), -r**2 / 2), x, zero, y, (Q(0), -r, Q(0))))
        numerator = -512 * r**6 * (3*r**6 + 18*r**4 + 48*r**2 - 32)
        denominator = (r**2 + 4)**4 * (r**2 - 2*r + 4)**2 * (r**2 + 2*r + 4)**2
        assert positive == numerator / denominator and positive > 0
        negative = triple_sum((zero, x, y, zero, zero, zero))
        assert negative == -256*r**4 / (r**2 + 4)**4 < 0


def solve(matrix, rhs):
    rows = [[Q(x) for x in row] + [Q(value)] for row, value in zip(matrix, rhs)]
    for column in range(len(rows)):
        pivot = next(i for i in range(column, len(rows)) if rows[i][column])
        rows[column], rows[pivot] = rows[pivot], rows[column]
        rows[column] = [value / rows[column][column] for value in rows[column]]
        for i, row in enumerate(rows):
            if i != column:
                rows[i] = [value - row[column] * coeff for value, coeff in zip(row, rows[column])]
    return [row[-1] for row in rows]


def critical_covariance():
    paths = [spatial_path(order) for order in ORDER]
    edges = sorted({e for path in paths for e, _ in path})
    incidence = [[sum(sign for e, sign in path if e == edge) for edge in edges] for path in paths]
    curl = [[x - y for x, y in zip(row, incidence[(i+1) % 6])] for i, row in enumerate(incidence)]
    precision = [[4 * (i == j) + sum(row[i] * row[j] for row in curl)
                  for j in range(12)] for i in range(12)]
    a, b = [[sum(w * row[j] for w, row in zip(weights, incidence)) for j in range(12)]
            for weights in ((1, 1, -1, -1, 0, 0), (1, 0, 0, 1, -1, -1))]
    va, vb = solve(precision, a), solve(precision, b)
    assert qdot(a, va) == Q(17, 10) and qdot(b, vb) == Q(11, 10)
    assert qdot(b, va) == qdot(a, vb) == 0
    assert (qdot(b, vb), qdot(a, va), qdot(a, va) + qdot(b, vb)) == (Q(11,10), Q(17,10), Q(14,5))


if __name__ == "__main__":
    geometry()
    check_sign_families()
    critical_covariance()
    print("54 incident plaquettes, 24 independent temporal copies, two rational sign identities,"
          " and the critical Gaussian covariance passed.")
