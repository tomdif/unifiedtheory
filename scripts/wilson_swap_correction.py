"""Finite checks for the frame, centered Ward and corrected swap notes.

All checks use integers or fractions. The Fourier example tests the
change of variables independently of the Wilson estimates.
"""

import argparse
import itertools as it
import json
from collections import defaultdict
from fractions import Fraction as Q
from pathlib import Path

if not __debug__:
    raise RuntimeError("Run with assertions enabled")


def mult(q, r):
    a, b, c, d = q
    x, y, z, w = r
    return (
        a * x - b * y - c * z - d * w,
        a * y + b * x + c * w - d * z,
        a * z - b * w + c * x + d * y,
        a * w + b * z - c * y + d * x,
    )


def star(q):
    return (q[0], -q[1], -q[2], -q[3])


ID = (1, 0, 0, 0)
ZERO = (0, 0, 0, 0)
AXES = [(0, 1, 0, 0), (0, 0, 1, 0), (0, 0, 0, 1)]


def plus(p, q):
    return tuple(x + y for x, y in zip(p, q))


def neg(q):
    return tuple(-a for a in q)


def comm(x, y):
    return plus(mult(x, y), neg(mult(y, x)))


def rot(p, q):
    return mult(mult(p, q), star(p))


def quaternion():
    quats = [ID, *AXES, (Q(1, 2),) * 4, (Q(1, 5), Q(-4, 5), Q(2, 5), Q(2, 5))]
    count = 0
    for q in quats:
        im = sum(i * i for i in q[1:])
        chord = (1 - q[0]) ** 2 + im
        assert q[0] == 1 - Q(im, 2) - Q(chord**2, 8)
        # Contract the color generator at an arbitrary returned frame.
        returned = [rot(star(q), a) for a in AXES]
        total = ZERO
        for a, v in zip(AXES, returned):
            total = plus(total, comm(a, rot(q, v)))
        assert total == ZERO
        for w in quats:
            for u in AXES:
                # Pullback of the common color and derivative of conjugation.
                v = rot(star(q), u)
                expected = comm(u, rot(q, w))
                obs = plus(mult(mult(mult(q, v), w), star(q)), mult(mult(q, w), star(mult(q, v))))
                assert obs == expected
                count += 1
    return count


def strips():
    # A signed 4D grid with labels in the quaternion group. In tree gauge
    # each increasing or decreasing direction after the one being tested
    # has identity transport when the later coordinates are zero.
    def vector(a, i, d=1):
        return a[:i] + (a[i] + d,) + a[i + 1 :]

    def link(a, i):
        if not any(a[i + 1 :]):
            return ID
        idx = (7 * i + sum((j + 1) * ((x + 3) ** 2 + 3 * j) for j, x in enumerate(a))) % 8
        q = [ID, *AXES][idx % 4]
        return neg(q) if idx >= 4 else q

    def face(a, i, j):
        return mult(
            mult(link(a, i), link(vector(a, i), j)), star(mult(link(a, j), link(vector(a, j), i)))
        )

    n = 0
    for a in it.product(range(-3, 4), repeat=4):
        for i in range(4):
            p = a[: i + 1] + (0,) * (3 - i)
            z = ID
            for j in range(i + 1, 4):
                for _ in range(abs(a[j])):
                    if a[j] > 0:
                        z = mult(star(face(p, i, j)), z)
                        p = vector(p, j)
                    else:
                        p = vector(p, j, -1)
                        z = mult(face(p, i, j), z)
                    assert z == link(p, i)
                    n += 1
            assert z == link(a, i)
    return n


def budget():
    r = Q(13, 25)
    alpha = Q(11, 20)
    costs = {
        "frame_differentiation": 3 * r - 2,
        "frame_weak": (alpha + 3) * r - 2,
        "frame_pairing": (alpha + 2) * r - 2,
        "ward_taylor": Q(9, 2) * r - 3,
        "ward_derivative": Q(7, 2) * r - 2,
        "ward_single": 3 * r - 2,
        "ward_five": 5 * (Q(3, 2) * r - 1) + 2 * r,
        "cubic_gain": 1 - 2 * r,
        "terminal_product": 2 - 4 * r,
        "second_correction": r / 2 - 1,
    }
    assert max(costs.values()) < 0
    for n in range(6, 203, 4):
        p = 2 * n
        assert Q((n - 2) * p, n * (p - 1)) + Q(1, 4 * n) <= 1
    # The sigma in the algebra below is a formal small-error exponent,
    # not a determination of the Taylor polynomial costs in the proof.
    degrees = {}
    for n in range(4, 9):
        for j in range(2, n // 2 + 1):
            l = n - j
            if l <= 4:
                nh = (int(j >= 3) + int(l >= 3)) * r
                gap = n + 4 - nh - 8
                assert (j == l == 2 and gap == 0) or gap >= Q(12, 25)
                # principal residual 8+2sigma, other terms negligible
                for a in (j, l):
                    assert Q(4) - (r if a >= 3 else 0) > 4 - a + Q(1, 25)
                degrees[f"{j},{l}"] = str(gap)
            else:
                assert n + 4 - j >= 9
                degrees[f"{j},{l}"] = "one-sided"
    return {
        "fixed_exponents_vs_target": {k: str(x) for k, x in costs.items()},
        "hessian_extra_powers": degrees,
    }


# Real symmetric cosine polynomials in four angular variables x1,x2,y1,y2.
# A velocity component is i times its stored real Laurent coefficients.
zero = (0, 0, 0, 0)


def linear(*args):
    c = defaultdict(int)
    for factor, poly in args:
        for k, x in poly.items():
            c[k] += factor * x
    return {k: x for k, x in c.items() if x}


def inner(p, q):
    return sum(x * q.get(tuple(-j for j in i), 0) for i, x in p.items())


def conv(p, q):
    c = defaultdict(int)
    for (a, b, c1, d), x in p.items():
        for (e, f, g, h), y in q.items():
            c[a + e, b + f, c1 + g, d + h] += x * y
    return {i: x for i, x in c.items() if x}


def fourier(terms):
    # The exact partition is unchanged after swapping y1,y2.
    def w(swapped):
        p = defaultdict(int)
        for a in range(2):
            for u, v, c in terms:
                for i, j in it.product((-1, 1), repeat=2):
                    k = [0] * 4
                    k[a] = i * u
                    k[2 + (a ^ swapped)] = j * v
                    p[tuple(k)] += Q(c, 4)
        return dict(p)

    orig = w(0)
    alt = w(1)
    d = linear((1, orig), (-1, alt))
    vec = [{k: x / k[a] for k, x in d.items() if k[a]} for a in range(2)]

    def deriv(a, p):
        return {k: k[a] * x for k, x in p.items() if k[a]}

    def apply(p):
        return linear(*[(-1, conv(va, deriv(a, p))) for a, va in enumerate(vec)])

    div = linear(*[(1, deriv(a, v)) for a, v in enumerate(vec)])
    assert div == d
    # Coefficients under base Haar up to overall t^2.
    s = inner(d, orig)
    response = apply(d).get(zero, 0)
    assert s > 0 and response == 2 * s == inner(div, div)
    assert inner(d, alt) == -s
    assert inner(orig, orig) == inner(alt, alt)
    # Log density ratio after flowing the original variables at velocity -A.
    # l2=Ad/2-Aw ; l3=-A^2 d/3 + A^2 w/2 ; l4=A^3 d/8 - A^3 w/6.
    # Integrate A by parts once at order four.
    ad, aw = apply(d), apply(orig)
    aad, aaw = apply(ad), apply(aw)
    l2 = linear((Q(1, 2), ad), (-1, aw))
    l3 = linear((Q(-1, 3), aad), (Q(1, 2), aaw))
    l4mean = inner(d, linear((Q(1, 8), aad), (Q(-1, 6), aaw)))
    assert l2.get(zero, 0) == 0
    assert l3.get(zero, 0) + inner(l2, orig) == 0
    cost = -(l4mean + inner(l3, orig) + inner(l2, conv(orig, orig)) / 2)
    assert cost == inner(l2, l2) / 2 and cost > 0
    return {
        "terms": terms,
        "uncorrected_at_two": str(s),
        "response_at_two": str(response),
        "corrected_at_four": str(cost),
    }


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("--check", action="store_true")
    args = parser.parse_args()
    models = [
        [[1, 1, 1]],
        [[1, 2, 1], [2, 1, -3]],
        [[2, 2, 1], [1, 2, 4], [2, 1, -2]],
        [[1, 1, -1], [1, 2, 3], [1, 3, 2], [3, 3, -2]],
    ]
    out = {
        "quaternion": quaternion(),
        "strip_steps": strips(),
        "power_checks": budget(),
        "fourier": [fourier(v) for v in models],
    }
    record = json.dumps(out, indent=2, sort_keys=True) + "\n"
    path = Path(__file__).resolve().parents[1] / "data" / "wilson_swap_correction.json"
    if args.check:
        assert path.read_text() == record
        print("Verified", path.name)
    else:
        print(record, end="")


if __name__ == "__main__":
    main()
