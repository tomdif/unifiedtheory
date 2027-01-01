#!/usr/bin/env python3
"""Finite rational checks for reconstruction from large Wilson rectangles."""

import argparse
import json
from fractions import Fraction as Q
from itertools import product
from pathlib import Path

OUTPUT = Path(__file__).resolve().parents[1] / "data" / "wilson_rectangle_algebra.json"


def dot(a, b):
    return sum(x*y for x, y in zip(a, b))


def multiply(x, y):
    a, b, c, d = x
    p, q, r, s = y
    return (a*p-b*q-c*r-d*s, a*q+b*p+c*s-d*r,
            a*r+c*p+d*q-b*s, a*s+d*p+b*r-c*q)


def word(*args):
    value = (Q(1), Q(0), Q(0), Q(0))
    for a in args:
        value = multiply(value, a)
    return value


def inv(x):
    return x[0], -x[1], -x[2], -x[3]


def sample(t):
    k = t*t + t**4 + t**6
    q = tuple(Q(x, 1+k) for x in (1-k, 2*t, 2*t*t, 2*t**3))
    assert dot(q, q) == 1
    return q


def design():
    # The 24 unit Hurwitz quaternions have the spherical moments through degree four.
    points = [tuple(Q(sign*(i == j)) for i in range(4))
              for sign in (-1, 1) for j in range(4)]
    points += [tuple(Q(a, 2) for a in x) for x in product((-1, 1), repeat=4)]
    for i in range(4):
        assert sum(q[i]**2 for q in points) == 6
        assert sum(q[i]**4 for q in points) == 3
        for j in range(i):
            assert sum(q[i]**2*q[j]**2 for q in points) == 1
    return points


def formulas(a, b, u, v, w, z):
    h00 = word(a[0], inv(b[0]))
    h10 = word(a[1], inv(u), inv(b[0]))
    h01 = word(a[0], v, inv(b[1]))
    h11 = word(a[1], w, inv(z), inv(b[1]))
    target = word(u, w, inv(z), inv(v))
    assert word(h00, inv(h10), h11, inv(h01)) == word(a[0], target, inv(a[0]))
    return target[0], (h00[0], h01[0], h10[0], h11[0])


def averaged(rows1, rows2):
    raw = corrected = Q(0)
    for x, y in rows1:
        for z, w in rows2:
            value = 64*x*y*z*w
            raw += value
            corrected += value + 6 - 24*((x*y)**2+(z*w)**2+(x*z)**2+(y*w)**2)
    n = len(rows1)*len(rows2)
    return raw/n, corrected/n


def check_moments():
    points = design()
    trials = 0
    fixtures = [points[1:5], points[8:12], [sample(i) for i in (1, -2, 3, 0)]]
    for u, v, w, z in fixtures:
        a = sample(3), sample(1)
        b = sample(2), sample(-1)
        target, readings = formulas(a, b, u, v, w, z)
        p, q = word(u, w), word(v, z)
        for m, n, r in ((b[0], b[1], z), (a[0], a[1], w)):
            d0 = dot(word(m, q), word(n, r))
            d1 = dot(word(m, p), word(n, r))
            if m == b[0]:
                rows1 = [(dot(t, b[0]), dot(word(t, v), b[1])) for t in points]
                rows2 = [(dot(t, word(b[0], u)), dot(word(t, w), word(b[1], z))) for t in points]
            else:
                rows1 = [(dot(a[0], t), dot(a[1], word(t, u))) for t in points]
                rows2 = [(dot(word(a[0], v), t), dot(word(a[1], w), word(t, z))) for t in points]
            raw, corrected = averaged(rows1, rows2)
            assert raw == 4*d0*d1
            assert corrected-target == 1-target-2*(d0-d1)**2
            assert abs(corrected-target) <= 3*(1-target)
            final = sum(4*dot(word(m, p), word(t, r))*dot(word(m, q), word(t, r))
                        for t in points)/len(points)
            assert final == target
            trials += len(points)**2
    return {"spherical_design_size": len(points), "partial_average_samples": trials}


def transpose(a):
    return list(zip(*a))


def matmul(a, b):
    return [[dot(row, col) for col in transpose(b)] for row in a]


def inverse(a):
    r = [list(row) + [Q(i == j) for j in range(4)] for i, row in enumerate(a)]
    for i in range(4):
        j = next(j for j in range(i, 4) if r[j][i])
        r[i], r[j] = r[j], r[i]
        r[i] = [x/r[i][i] for x in r[i]]
        for j in range(4):
            if j != i:
                r[j] = [x-r[j][i]*y for x, y in zip(r[j], r[i])]
    return [row[4:] for row in r]


def check_chain(n, lower):
    upper = (n-1)//2
    m, width = lower+3, upper-lower-6
    k = (m-2+width)//width
    starts = [0]
    left = m-1
    for i in range(k):
        extra = min(left, width)
        starts += [starts[-1]+m, starts[-1]-extra]
        left -= extra
    starts.append(starts[-1]+m)
    assert starts[-1] == 1 and len(starts) == 2*k+2
    # A nontrivial lift twist on successive periods.
    def lifted(j):
        laps, column = divmod(j, n)
        q = sample(column+1)
        for _ in range(abs(laps)):
            q = multiply(sample(-2 if laps < 0 else 2), q)
        return q
    blocks = [[lifted(x+i) for i in range(4)] for x in starts]
    value = [[Q(i == j) for j in range(4)] for i in range(4)]
    for j in range(1, len(starts)):
        assert all(lower <= abs(starts[j]-starts[j-1]+v) <= upper for v in range(-3, 4))
        gram = matmul(blocks[j-1], transpose(blocks[j]))
        value = matmul(value, gram if j % 2 else transpose(inverse(gram)))
    assert value == matmul(blocks[0], transpose(blocks[-1]))
    assert value[0][0] == dot(lifted(0), lifted(1))
    return {"period": n, "minimum_side": lower, "gram_blocks": len(starts)-1}


def rectangle_edges(t, s, i, j):
    return ({(x, y, 0) for x in range(-t, i) for y in (-s, j)}
            | {(x, y, 1) for x in (-t, i) for y in range(-s, j)})


def check_private():
    count = 0
    for s in range(3, 14):
        for short in range(2, s):
            private = {(y % 2, y, 1) for y in range(-s, -short)}
            assert not any((x+1, y, 1) in private for x, y, _ in private)
            for x in (0, 1):
                assert sum(i == x for i, _, _ in private) >= (s-short)//2
            for t, i, j in product((2, 4, 11, 14), (0, 1), (0, 1)):
                assert not private.intersection(rectangle_edges(t, short, i, j))
                count += 1
    return count


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--write", action="store_true")
    args = parser.parse_args()
    record = {
        "scope": "Finite quaternion identities, private-link geometry and Gram completion.",
        "trace_products": check_moments(),
        "private_edge_checks": check_private(),
        "gram_completion": [check_chain(n, lower) for n, lower in ((51, 8), (61, 18), (46, 15))],
    }
    output = json.dumps(record, indent=2, sort_keys=True) + "\n"
    if args.write:
        OUTPUT.write_text(output, encoding="utf-8")
    print(output, end="")


if __name__ == "__main__":
    main()
