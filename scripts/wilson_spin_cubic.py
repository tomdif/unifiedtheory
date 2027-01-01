#!/usr/bin/env python3
"""Reproduce the simultaneous cubic cancellations by a second calculation.

Uses SymPy for the parent polynomial on two independent unit quaternions
and exact contractions of three two-dimensional pairings for the cube.
See WILSON_SPIN_RESOLVENT.md section 5.
"""
from collections import Counter
from itertools import combinations, product
from math import prod

import sympy as sp


def counts(L):
    def shift(x, d):
        return tuple((s + (d == j)) % L for j, s in enumerate(x))

    zero = (0, 0, 0)
    origin = (zero, 0)
    faces = []
    for x in product(range(L), repeat=3):
        for d, j in combinations(range(3), 2):
            faces.append(frozenset(((x, d), (x, j), (shift(x, d), j), (shift(x, j), d))))
    through = [f for f in faces if origin in f]
    assert len(through) == 4
    pairs = Counter()
    for a, b in product(through, repeat=2):
        counts = Counter()
        for c in faces:
            if c in (a, b):
                counts["return"] += 1
                continue
            s = c & (a | b)
            if not s:
                continue
            if origin in s and a != b:
                assert len(s) == 1
                counts["central"] += 1
            elif len(s) == 1:
                counts["outside"] += 1
            else:
                assert len(s) == 2 and len(c & a) == len(c & b) == 1
                counts["corner"] += 1
        if a == b:
            assert counts == {"outside": 12, "return": 1}
            pairs["same"] += 1
        elif {e[1] for e in a} == {e[1] for e in b}:
            assert counts == {"return": 2, "central": 2, "outside": 18}
            pairs["flat"] += 1
        else:
            assert counts == {"return": 2, "central": 2, "outside": 14, "corner": 2}
            pairs["bent"] += 1
    assert pairs == {"same": 4, "flat": 4, "bent": 8}
    return pairs


def haar(exponents):
    if any(i % 2 for i in exponents):
        return sp.Integer(0)
    degree = sum(exponents)
    return sp.Rational(prod(prod(range(1, i, 2)) for i in exponents), prod(range(4, 4 + degree, 2)))


def parents():
    a = sp.symbols("a:4")
    u = sp.symbols("u:4")

    def inner(x, y):
        return sum(i * j for i, j in zip(x, y))

    def grad(f, x):
        return tuple(sp.diff(f, i) for i in x)

    def gamma(f, g, x):
        l, r = grad(f, x), grad(g, x)
        return inner(l, r) - inner(x, l) * inner(x, r)

    def neg_lap(f, x):
        # -Delta on the unit three-sphere in ambient coordinates.
        return 3 * inner(x, grad(f, x)) + sum(
            (i * j - int(i == j)) * sp.diff(f, i, j) for i, j in product(x, repeat=2)
        )

    def integrate(f):
        return sum(coeff * haar(m[:4]) * haar(m[4:]) for m, coeff in sp.Poly(f, *a, *u).terms())

    # Work on the quotient by |a|^2=|u|^2=1.
    ideal = sp.groebner([inner(a, a) - 1, inner(u, u) - 1], *a, *u, domain=sp.QQ)

    def check(f):
        assert ideal.reduce(sp.expand(f))[1] == 0

    v = inner(a, u)
    g = gamma(v, u[0], u)
    old = a[0] / 24 + (a[0] / 4 - v * u[0]) / 26
    check(3 * neg_lap(old, a) + neg_lap(old, u) + 9 * old - g)
    comb = 3 * gamma(v, old, a) + gamma(v, old, u)
    basis = [u[0], a[0] * v - u[0] / 4, 2 * u[0] * v**2 - u[0] / 3 - sp.Rational(2, 3) * a[0] * v]
    coefficients = []
    sizes = []
    for f, i, j, dims in zip(basis, [0, 2, 2], [1, 1, 3], [16, 432, 864]):
        check(neg_lap(f, a) - i * (i + 2) * f)
        check(neg_lap(f, u) - j * (j + 2) * f)
        norm = integrate(f * f)
        c = integrate(comb * f) / norm
        coefficients.append(c)
        sizes.append(abs(c) * sp.sqrt(dims * norm))
    assert coefficients == [0, -sp.Rational(5, 39), sp.Rational(5, 52)]
    check(comb - inner(basis, coefficients))
    assert sizes == [0, sp.Rational(15, 26), sp.Rational(15, 26)]
    return coefficients


def corner():
    # Three singlets on the 6-cycle at the shared vertex. Use the
    # integer swap operators (I +/- swap) = twice the projections.
    binary = list(product(range(2), repeat=6))
    state = {b: prod(b[i] - b[i + 1] for i in [0, 2, 4]) for b in binary}
    assert sum(v * v for v in state.values()) == 8
    total = 0
    probs = {}
    for channel in product((0, 2), repeat=3):
        out = state
        for i, l in zip((1, 3, 5), channel):
            j = (i + 1) % 6

            def swap(b):
                v = list(b)
                v[i], v[j] = v[j], v[i]
                return tuple(v)

            out = {b: out[b] + (l - 1) * out[swap(b)] for b in binary}
        prob = sp.Rational(sum(q * out[b] for b, q in state.items()), 64)
        probs[channel] = prob
        # Every other end of each shared leg contributes its Schur marginal.
        projected = 8 * sp.sqrt(prob * prod(sp.Rational(l + 1, 4) for l in channel))
        C = 18 + sum(l * (l + 2) for l in channel)
        W = 18 + sum(sp.Rational(2 * l * (l + 2), l + 1) for l in channel)
        t = [3 - l * (l + 2) // 2 for l in channel]
        den = 18 + channel[0] * (channel[0] + 2)
        total += projected * abs(t[0] * (t[1] + t[2])) * W / (den * C)
    assert sum(probs.values()) == 1
    assert {k: v * 16 for k, v in probs.items()} == {k: (1, 0, 3, 6)[sum(k) // 2] for k in probs}
    expected = (
        sp.Rational(1, 4)
        + sp.Rational(19, 39) * 3 * sp.sqrt(3) / 4 * sp.Rational(43, 51)
        + 9 * sp.sqrt(2) / 52 * sp.Rational(17, 21)
    )
    assert sp.expand(total - expected) == 0
    return total


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Use Python with assertions enabled")
    for L in (6, 7, 8):
        print(L, counts(L))
    print("return coefficients", parents())
    print("one corner", corner())
