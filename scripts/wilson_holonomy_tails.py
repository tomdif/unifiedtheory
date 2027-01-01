#!/usr/bin/env python3
"""Finite checks of the geometry and constants in WILSON_HOLONOMY_TAILS.md."""

import argparse
from fractions import Fraction as Q
from itertools import combinations
import json
from math import prod
from pathlib import Path

if not __debug__:
    raise RuntimeError("Run without -O to enable the certificate checks.")


def constants():
    # The positive integral of x^4(1-x)^4/(1+x^2) over [0,1]
    # is 22/7 - pi. Check the polynomial division and integration.
    poly = [0, 0, 0, 0, 1, -4, 6, -4, 1]
    coeff = [0]*7
    for i in reversed(range(7)):
        coeff[i] = poly[i+2]
        poly[i] -= coeff[i]
        poly[i+2] = 0
    assert poly == [-4]+[0]*8
    assert sum(Q(a, i+1) for i, a in enumerate(coeff)) == Q(22, 7)
    assert 100 / Q(22, 7)**2 > 10
    ratio = (10+20*Q(25, 16))/(10+20)
    assert ratio == Q(11, 8)
    tilt, loss = Q(31, 32), Q(33, 32)
    assert 1+1/(loss-1) == 33
    lower = loss*ratio
    assert (3*tilt/2-lower) == Q(9, 256)
    assert 1-4*(tilt/4) == Q(1, 32)
    assert 4*Q(3, 2)-3*Q(3, 2) == Q(3, 2)
    # Square-root sparse TV, Hölder for chi-square, Cauchy for correlation.
    exponent = prod([Q(1, 2)]*3)
    assert exponent == Q(1, 8) and exponent/29 == Q(1, 232)
    return dict(cost_ratio=str(ratio), upper_tilt=str(tilt), lower_exponent=str(lower),
                tail_slack=str(3*tilt/2-lower), correlation_power=str(exponent),
                single_square_power=str(exponent/29))


def geometry(n):
    axes = set(range(4))
    origin = (n-1,)*4  # Every positive displacement from this point crosses a seam.

    def step(x, i, dx):
        return tuple((v+dx*(i == j)) % n for j, v in enumerate(x))

    def sides(cell):
        x, directions = cell
        for i in directions:
            sub = tuple(j for j in directions if i != j)
            yield x, sub
            yield step(x, i, 1), sub

    def parents(cell):
        x, directions = cell
        for i in sorted(axes-set(directions)):
            sup = tuple(sorted(directions+(i,)))
            yield x, sup
            yield step(x, i, -1), sup

    def neighborhoods(face):
        vertices = set(v for edge in sides(face) for v, _ in sides(edge))
        assert len(vertices) == 4
        cubes = set(parents(face))
        assert len(cubes) == 4
        cube_faces = set()
        for cube in cubes:
            six = set(sides(cube))
            assert face in six and len(six) == 6
            assert not ((six-{face}) & cube_faces)
            cube_faces.update(six-{face})
        private = set()
        for edge in sides(face):
            incident = set(parents(edge))
            assert len(incident) == 6 and face in incident
            assert not ((incident-{face}) & private)
            for other in incident-{face}:
                assert set(sides(other)) & set(sides(face)) == {edge}
            private.update(incident-{face})
        assert len(private) == len(cube_faces) == 20 and len(private & cube_faces) == 16
        cells = {cell for cube in cubes for cell in parents(cube)}
        assert len(cells) == 4
        for cell in cells:
            assert face in {f for cube in sides(cell) for f in sides(cube)}
        return vertices, private | cube_faces | {face}

    directions = list(combinations(range(4), 2))
    checked = 0
    for a in directions:
        vertices, nearby = neighborhoods((origin, a))
        if n >= 9:
            for axis in axes:
                for b in directions:
                    other, region = neighborhoods((step(origin, axis, 4), b))
                    distance = min(max(min((v-w) % n, (w-v) % n) for v, w in zip(x, y))
                                   for x in vertices for y in other)
                    assert distance >= 3 and not (nearby & region)
                    checked += 1
    return dict(seam_squares=len(directions), separated_pairs=checked,
                other_cube_faces=20, private_faces=20, common_faces=16, four_cells=4)


def cube_words():
    """Free-group check of moving a boundary around the other five cube faces."""
    inv = lambda word: [-v for v in reversed(word)]

    def reduce_word(word):
        stack = []
        for v in word:
            if stack and stack[-1] == -v:
                stack.pop()
            else:
                stack.append(v)
        return stack

    # Letters 1..4 bound the base, 5..8 its translate, 9..12 join them.
    prefix, word = [], []
    for i in range(4):
        translated = [9+i, 5+i, -(9+(i+1) % 4)]
        side = [i+1]+inv(translated)
        word += prefix+side+inv(prefix)
        prefix += translated
    assert reduce_word(prefix) == [9, 5, 6, 7, 8, -9]
    assert reduce_word(word+prefix) == [1, 2, 3, 4]
    return dict(transported_side_faces=4, opposite_faces=1)


UNIT = (Q(1), Q(0), Q(0), Q(0))


def quaternion(i):
    x, y, z = Q(1+i % 3, 34), Q((3*i) % 7-3, 38), Q(1+i % 5, 46)
    d = x*x+y*y+z*z
    return tuple(v/(1+d) for v in (1-d, 2*x, 2*y, 2*z))


def inverse(q):
    return q[0], -q[1], -q[2], -q[3]


def multiply(*args):
    a, b, c, d = UNIT
    for e, f, g, h in args:
        a, b, c, d = (a*e-b*f-c*g-d*h, a*f+b*e+c*h-d*g,
                      a*g-b*h+c*e+d*f, a*h+b*g-c*f+d*e)
    return a, b, c, d


def prefix_shift():
    """The four conjugated displacements multiply exactly in the given order."""
    for j in range(8):
        root = quaternion(21+j)
        assert multiply(root, inverse(root)) == UNIT and multiply(*([root]*4))[0] > 0
        links = [quaternion(4*j+i) for i in range(4)]
        changed, prefix = [], UNIT
        for u in links:
            v = multiply(inverse(prefix), root, prefix, u)
            assert multiply(v, inverse(u))[0] == root[0]
            changed.append(v)
            prefix = multiply(prefix, u)
        target = multiply(*([root]*4), *links)
        assert multiply(*changed) == target
        assert multiply(root, prefix) != multiply(prefix, root)
    return 8


def joined_squares():
    # Tree transports from a square's entry vertex. The directed chord
    # can be any boundary edge. The second face is entered along a bridge
    # which uses a nonempty path inside the first square's tree.
    def realize(tree, target, chord, initial):
        t = [None]*4
        t[0] = initial
        for i in range(chord):
            t[i+1] = multiply(t[i], tree[i])
        for i in reversed(range(chord+1, 4)):
            t[i] = multiply(t[(i+1) % 4], inverse(tree[i]))
        end = (chord+1) % 4
        tree[chord] = multiply(inverse(t[chord]), target, t[end])
        for i in range(4):
            image = multiply(t[i], tree[i], inverse(t[(i+1) % 4]))
            assert image == (target if i == chord else UNIT)
        assert multiply(initial, *tree, inverse(initial)) == target
        return t

    checked = 0
    for first in range(4):
        for second in range(4):
            for branch in range(1, 4):
                t = realize([quaternion(i+first) for i in range(4)], quaternion(12), first, UNIT)
                initial = multiply(t[branch], quaternion(34), quaternion(35), quaternion(36))
                realize([quaternion(i+7) for i in range(4)], quaternion(13), second, initial)
                checked += 1
    return checked


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--write", action="store_true")
    args = parser.parse_args()
    record = dict(scope="Finite geometry, group products and constants only.",
                  constants=constants(), cube_words=cube_words(),
                  periodic={n: geometry(n) for n in (5, 9)},
                  equal_angle_checks=prefix_shift(), joined_chord_checks=joined_squares())
    result = json.dumps(record, sort_keys=True, allow_nan=False, indent=2)+"\n"
    if args.write:
        (Path(__file__).resolve().parents[1]/"data"/"wilson_holonomy_tails.json").write_text(result)
    print(result, end="")
