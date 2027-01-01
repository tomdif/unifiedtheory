#!/usr/bin/env python3
"""Exact finite checks for NonAbelianBianchiCubicCumulantOnPhysicalWilsonBands.txt."""

from collections import Counter
from fractions import Fraction
from itertools import combinations

from probe_yang_mills_sparse_observed_cubes import (
    Edge, Face, Q_BASIS, Q_ONE, moved, qmul, qproduct, qstar, require,
)

ORDER = ((0, 1, 2), (1, 0, 2), (1, 2, 0), (2, 1, 0), (2, 0, 1), (0, 2, 1))
ORIGIN = (0, 0, 0)
ZERO3 = (0, 0, 0)


def spatial_path(axes):
    vertex = ORIGIN
    word = []
    for axis in axes:
        word.append((Edge(vertex, axis), 1))
        vertex = moved(vertex, axis)
    return tuple(word)


def inverse(word):
    return tuple((edge, -sign) for edge, sign in reversed(word))


def reduced(word):
    result = []
    for edge, sign in word:
        if result and result[-1] == (edge, -sign):
            result.pop()
        else:
            result.append((edge, sign))
    return tuple(result)


def rank(matrix):
    rows = [list(map(Fraction, row)) for row in matrix]
    pivot = 0
    for col in range(len(rows[0])):
        i = next((i for i in range(pivot, len(rows)) if rows[i][col]), None)
        if i is None:
            continue
        rows[pivot], rows[i] = rows[i], rows[pivot]
        for j in range(pivot + 1, len(rows)):
            ratio = rows[j][col] / rows[pivot][col]
            rows[j] = [x - ratio*y for x, y in zip(rows[j], rows[pivot])]
        pivot += 1
    return pivot


def face_words():
    paths = [spatial_path(order) for order in ORDER]
    words = [reduced(path + inverse(paths[(i+1) % 6])) for i, path in enumerate(paths)]
    # axis of prefix (or None), positive face axes, boundary orientation
    expected = ((None,0,1,1), (1,0,2,1), (None,1,2,1),
                (2,0,1,-1), (None,0,2,-1), (0,1,2,-1))
    for word, (axis, a, b, sign) in zip(words, expected):
        prefix = () if axis is None else spatial_path((axis,))
        base = ORIGIN if axis is None else moved(ORIGIN, axis)
        face = Face(base, a, b).word()
        if sign < 0:
            face = inverse(face)
        require(word == reduced(prefix + face + inverse(prefix)), "based face mismatch")
    require(reduced(sum(words, ())) == (), "ordered product is not the identity")
    edges = sorted({edge for word in words for edge, _ in word})
    incidence = []
    for word in words:
        counts = Counter()
        for edge, sign in word:
            counts[edge] += sign
        incidence.append([counts[e] for e in edges])
    require(len(edges) == 12 and rank(incidence) == 5, "cube incidence rank")
    require(all(sorted(v for v in column if v) == [-1, 1]
                for column in zip(*incidence)), "edge orientations")
    return words, paths


def cross(a, b):
    return tuple(a[(i+1)%3]*b[(i+2)%3] - a[(i+2)%3]*b[(i+1)%3] for i in range(3))


def dot(a, b):
    return sum(x*y for x, y in zip(a, b))


def sum3(vectors):
    return tuple(map(sum, zip(*vectors)))


def check_quadratic():
    # Polarization at 0, all 15 unit directions and their pair sums proves
    # the homogeneous second-order identity in the five independent charts.
    directions = [(i,) for i in range(15)] + list(combinations(range(15), 2))
    for active in directions:
        y = [ZERO3] + [tuple(int(3*i+j in active) for j in range(3)) for i in range(5)]
        shifted = y[1:] + y[:1]
        b = [tuple(x-z for x, z in zip(a, t)) for a, t in zip(y, shifted)]
        curl_area = sum3([cross(a,t) for a,t in combinations(b, 2)])
        # Im[(1+eps Y_i+...)(1-eps Y_next+...)] at second order.
        next_coefficient = sum3([cross(t,a) for a,t in zip(y, shifted)])
        require(all(x == -z for x,z in zip(curl_area, next_coefficient)), "quadratic sign")
    return len(directions)


def check_covariance():
    # Both expressions are degree <=2 in k, so three rational values suffice.
    for k in (Fraction(0), Fraction(1,7), Fraction(1,2)):
        v = Fraction(1,2)
        sigma = [[v if i == j else -k if abs(i-j) == 3 else -(v-k)/4
                  for j in range(6)] for i in range(6)]
        require(all(sum(row) == 0 for row in sigma), "Maxwell null direction")
        expected = 18*(v+k)**2 + Fraction(9,2)*(v-k)**2
        # Contract the two independent color Wick pairings for each cross.
        pairs = list(combinations(range(6), 2))
        actual = 6*sum(sigma[i][l]*sigma[j][m]-sigma[i][m]*sigma[j][l]
                       for i,j in pairs for l,m in pairs)
        require(actual == expected, "covariance polynomial")


def check_wrong_sign(words, paths):
    target = (*Q_BASIS[1:], tuple(-x for x in Q_ONE), Q_ONE, Q_ONE)
    require(qproduct(target) == Q_ONE, "incompatible proposed faces")
    links = {edge: Q_ONE for path in paths for edge, _ in path}
    root_path = Q_ONE
    for p, path in zip(target, paths):
        links[path[1][0]] = root_path
        root_path = qmul(qstar(p), root_path)
    faces = tuple(qproduct(links[e] if s == 1 else qstar(links[e]) for e,s in word)
                  for word in words)
    require(faces == target, "private middle-link realization")
    colors = [q[1:] for q in faces]
    triples = sum(dot(a,cross(b,c)) for a,b,c in combinations(colors, 3))
    require(triples == 1, "strict opposite-sign witness")
    require(triples == dot(sum3(colors),sum3([cross(a,b) for a,b in combinations(colors,2)])),
            "triple/area normalization")


def check_coarea_jacobian():
    """Product of the three singular values squared for (X,V) -> X×S+V×T."""
    samples = [(0, 0, 0), (1, 0, 0), (0, 1, 0), (1, 2, -3), (-2, 3, 4), (2, 0, 0)]
    basis = [(1, 0, 0), (0, 1, 0), (0, 0, 1)]
    for s in samples:
        for t in samples:
            columns = [cross(e, direction) for direction in (s, t) for e in basis]
            minors = (dot(x, cross(y, z)) for x, y, z in combinations(columns, 3))
            normal = cross(s, t)
            expected = (dot(s, s) + dot(t, t)) * dot(normal, normal)
            require(sum(value**2 for value in minors) == expected, "coarea Jacobian")


def main():
    words, paths = face_words()
    directions = check_quadratic()
    check_covariance()
    check_wrong_sign(words, paths)
    check_coarea_jacobian()
    print(f"PASS: six oriented faces, free product, rank five, {directions} quadratic "
          "polarization tests, covariance polynomial, positive-sign cube and 36 coarea Jacobians.")


if __name__ == "__main__":
    main()
