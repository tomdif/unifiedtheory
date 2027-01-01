#!/usr/bin/env python3
"""Exact conditional-moment and geometry checks for WILSON_STAPLE_GAP.md."""
import argparse
from collections import Counter
from fractions import Fraction as R
from functools import lru_cache
from itertools import chain, combinations, product
import json
from math import comb, isqrt, factorial
from pathlib import Path
from flint import fmpq_poly as Poly, fmpq as Q

RECORD = Path(__file__).resolve().parents[1] / "data" / "wilson_staple_geometry.json"
ROOT = ((0, 0, 0, 0), 0)
B = R(7, 10)


def shift(x, a, r=1):
    y = list(x)
    y[a] += r
    return tuple(y)


@lru_cache(None)
def arms(f):
    # Each tuple describes one bypassing path. Its parallel edge is first.
    x, a = f
    return [
        ((shift(x, b, s), a), (shift(x, b, min(s, 0)), b), (shift(shift(x, a), b, min(s, 0)), b))
        for b in range(4)
        if b != a
        for s in (-1, 1)
    ]


@lru_cache(None)
def closed(f):
    return frozenset(chain.from_iterable(arms(f))) | {f}


FORBIDDEN = closed(ROOT)


def check(f, paths, selected):
    assert len(paths) == len(selected) and len(set(chain.from_iterable(paths))) == 3 * len(paths)
    for edge, path in zip(selected, paths):
        assert edge in path and edge not in FORBIDDEN
        # Verify the four sides of each square by vertex incidence.
        faces = Counter(x for v, d in (f,) + path for x in (v, shift(v, d)))
        assert len(faces) == 4 and all(w == 2 for w in faces.values())
        assert all(-5 <= n <= 6 for x in faces for n in x)
    assert all(e not in closed(g) for e, g in combinations(selected, 2))


@lru_cache(None)
def select(f):
    assert f not in FORBIDDEN
    paths = arms(f)

    def options(j, used):
        if j == 6:
            yield tuple(used)
            return
        for e in paths[j]:
            if e not in FORBIDDEN and all(e not in closed(g) for g in used):
                yield from options(j + 1, used + [e])

    out = next(options(0, []))
    check(f, paths, out)
    return out


def geometry():
    first = []
    for q in arms(ROOT):
        for f in q:
            paths = [z for z in arms(f) if ROOT not in z]
            assert len(paths) == 5
            out = [z[0] for z in paths]
            check(f, paths, out)
            first.extend(out)
    cnt = Counter(first)
    levels = []
    for d in range(4):
        levels.append([sum(cnt.values()), len(cnt), max(cnt.values())])
        if d < 3:
            temp = Counter()
            for f, w in cnt.items():
                for e in select(f):
                    temp[e] += w
            cnt = temp
    assert levels == [[90, 78, 2], [540, 256, 6], [3240, 662, 18], [19440, 1356, 90]]
    return levels


def bernstein_min(p, nblocks):
    # Coefficients after subdivision and change of the monomial basis to Bernstein.
    n = p.degree()
    low = []
    for k in range(nblocks):
        q = p(Poly([Q(k, nblocks), Q(1, nblocks)]))
        for i in range(n + 1):
            low.append(sum(q[j] * Q(comb(i, j), comb(n, j)) for j in range(i + 1)))
    return min(low)


def mean_check():
    t = Poly([0, 1])
    x = Q(441, 25) * t
    # u(r) = I_2(r)/I_1(r) <= r / (4+x/(6+x/(8+x/(10+x/12))))
    a, b = Poly([12]), Poly([1])
    for k in (10, 8, 6, 4):
        a, b = k * a + x * b, a
    P = (Q(103, 1000) + Q(44, 100) * t) * a**2 - x * b**2
    m = bernstein_min(P, 16)
    assert m > 0
    assert Q(441, 25) * b(1) ** 2 < Q(452, 1000) * a(1) ** 2
    assert Q(441, 25) < 24
    # m'(r)=1-3m(r)/r-m(r)^2, using the lower convergent r/(4+x/6).
    lo = 4 + x / 6
    assert 3 * lo + x - Q(3, 4) * lo**2 == x * (24 - x) / 48
    return str(m)


def sqrt_up(x, grid=10**8):
    k = isqrt(x.numerator * grid**2 // x.denominator) + 1
    assert R(k, grid) ** 2 > x
    return R(k, grid)


def cosh_upper(x):
    return sum(x ** (2 * j) / factorial(2 * j) for j in range(11)) + x**22 / factorial(22) / (
        1 - x * x / (23 * 24)
    )


def run():
    margin = mean_check()
    levels = geometry()
    M = R(452, 1000)
    V = lambda k: R(k - 1, k**3) * ((k - 1) * M + R(1, 2))
    assert V(5) < R(74, 1000) and V(6) < R(64, 1000)
    p = [R(freq, cnt // n) for (cnt, _, freq), n in zip(levels, (5, 6, 6, 6))]
    assert p == [R(1, 9), R(1, 15), R(1, 30), R(1, 36)]

    # Triple of coefficients of E, sqrt(ES), S.
    def avg(n, p, v):
        return [a + R(n - 1, n) * b for a, b in zip([R(1, n), 2 * sqrt_up(V(n) * p), p], v)]

    v = [M, 0, 0]
    for x in p[:0:-1]:
        v = [R(44, 100) * x for x in avg(6, x, v)]
        v[0] += R(103, 1000)
    fin = avg(5, p[0], v)
    rounded = [R(43, 100), R(1, 4), R(3, 20)]
    assert all(x < y for x, y in zip(fin, rounded))
    a, b, d = rounded
    assert R(17228688, 10**8) < R(173, 1000)
    assert 2 * (1 - 3 * R(173, 1000)) / (1 - R(173, 1000)) > R(863, 1000)
    result = (
        6 * R(863, 1000)
        - 5
        - 6 * R(60, 1000) * a
        - (R(36, 100) * b) ** 2 / (4 * (1 - R(36, 100) * d))
    )
    gap = R(21, 1000)
    assert result > gap
    rate = R(2835, 10000)
    assert cosh_upper(rate) < 1 + gap / (3 * R(173, 1000))
    return dict(
        levels=levels,
        relative_costs=list(map(str, p)),
        bernstein_min=margin,
        conditional_variance=list(map(str, [V(5), V(6)])),
        mean_coefficients=list(map(str, fin)),
        rounded=list(map(str, rounded)),
        gap_after_square=str(result),
        gap=str(gap),
        decay_strict_lower=str(rate),
    )


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run without -O")
    p = argparse.ArgumentParser()
    p.add_argument("--write", action="store_true")
    args = p.parse_args()
    out = json.dumps(run(), indent=2) + "\n"
    if args.write:
        RECORD.write_text(out)
    else:
        assert out == RECORD.read_text()
    print(out, end="")
