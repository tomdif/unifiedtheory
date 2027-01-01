"""Rigorous cap upper bounds and weighted counts for WILSON_FLAT_PATHS.md.

All quadrature inequalities are one-sided stochastic or monotone comparisons.
The transcendental enclosures use python-flint.  No random samples.
"""

from collections import defaultdict
from fractions import Fraction as F
from math import factorial, isqrt
from itertools import product
from functools import lru_cache
import argparse
import json
from flint import arb as A, acb, ctx
from wilson_scalar_flow import directed

if not __debug__:
    raise RuntimeError("Enable assertions.")

ANGLE_CELLS = 512
PRODUCT_CELLS = 3072
K_SCALE = 1000
W_SCALE = 2**64
U_SCALE = 2**42
TERMS = 60


def ceil_arb(x):
    return int(x.upper().ceil().unique_fmpz())


def gaussian_primitive(t, s):
    # Integral from zero of sin^2(theta) exp(-s theta^2 /2).
    a = t * (s / 2).sqrt()
    z = acb(a, -(2 / s).sqrt())
    return (A.pi() / (2 * s)).sqrt() * (a.erf() - (-2 / s).exp() * z.erf().real) / 2


@lru_cache(maxsize=None)
def auxiliary(s_num, s_den):
    """Upper CDF at right endpoints, move each cell to its left endpoint."""
    s = A(s_num) / s_den
    z = gaussian_primitive(A.pi(), s)
    assert z > 0
    cells = []
    old = 0
    for i in range(ANGLE_CELLS):
        left = A.pi() * i / (2 * ANGLE_CELLS)
        right = A.pi() * (i + 1) / (2 * ANGLE_CELLS)
        now = ceil_arb(W_SCALE * gaussian_primitive(right, s) / z)
        u = min(U_SCALE, ceil_arb(U_SCALE * left.cos()))
        assert 0 <= u <= U_SCALE and old <= now <= W_SCALE
        cells.append((u, now - old))
        old = now
    cells.append((0, W_SCALE - old))
    assert sum(x for _, x in cells) == W_SCALE
    assert all(a[0] >= b[0] for a, b in zip(cells, cells[1:]))
    return cells


def staple(d, a, s):
    out = defaultdict(int)
    cell = auxiliary(s.numerator, s.denominator)
    for x, mass in d.items():
        c = x * x + a * a
        for u, w in cell:
            r = c + (2 * x * a * u + U_SCALE - 1) // U_SCALE
            n = isqrt(r - 1) + 1
            assert n * n >= r and n <= x + a
            out[n] += mass * w
    assert sum(out.values()) == W_SCALE * sum(d.values())
    return dict(out)


def k_dist(B, G):
    b = K_SCALE * B
    g = K_SCALE * G
    assert b.denominator == g.denominator == 1
    b = int(b)
    g = int(g)
    d = {3 * b: 1}
    for a, s in ((g, F(7, 2) * G), (b, F(8, 3) * B), (b, F(8, 3) * B)):
        d = staple(d, a, s)
    assert max(d) <= 14 * K_SCALE
    return d


def coefficients(d):
    tab = [A(0) for _ in range(TERMS)]
    total = sum(d.values())
    for j, m in d.items():
        k = A(j) / K_SCALE
        f = 2 * k / A.pi() / k.bessel_i(1) * m / total
        q = k * k
        for i in range(TERMS):
            tab[i] += f
            f *= q
    tab = [a / factorial(2 * i) for i, a in enumerate(tab)]
    # k/I1(k) <= 2 and (2/pi) int_0^(pi/2) sin^2 = 1/2.
    # Ratio beyond the first omitted term is < 1/2.
    assert 2 * 14**2 < (2 * TERMS + 1) * (2 * TERMS + 2)
    tail = 2 * A(14) ** (2 * TERMS) / factorial(2 * TERMS)
    assert tail < A("1e-50")
    return tab, tail


def truncated_cap(x, tab):
    """Mass of |cos(theta)| >= x in the positive truncated mixture."""
    if x == 1:
        return A(0)
    C = x.acos()
    r = x * (1 - x * x).sqrt()
    q = x * x
    result = A(0)
    for i, a in enumerate(tab):
        t = (C - r) / (2 * i + 2)
        result += t * a
        C -= t
        r *= q
    return result


def product_cap(cut, tab, tail):
    n = PRODUCT_CELLS
    old = truncated_cap(cut, tab)
    value = A(0)
    for i in range(1, n + 1):
        x = cut + (1 - cut) * i / n if i < n else A(1)
        now = truncated_cap(x, tab)
        assert old >= now
        value += (old - now) * truncated_cap(cut / x, tab)
        old = now
    assert old == 0
    return value + 2 * tail


def count_certificate():
    q = F(381, 500)
    w = F(81, 100)
    rate = F(999, 1000)
    costs = []
    for turn in (0, 1):
        for choices in range(1, 6 - turn):
            blocked = 5 - choices
            pairs = blocked * (blocked - 1) // 2 - max(0, blocked - 3)
            exponent = 16 - 2 * pairs
            # The upper bound allows one straight extension even when it is blocked.
            row = (1 + (choices - 1) * w) / (w if turn else 1)
            price = row**3 * q**exponent
            assert price < rate**3
            costs.append(
                dict(turn=bool(turn), children=choices, max_pairs=pairs, cubed_price=str(price))
            )
    return dict(q=str(q), rate=str(rate), turn_weight=str(w), rows=costs)


def move(point, axis, step=1):
    return tuple(v + step * (i == axis) for i, v in enumerate(point))


@lru_cache(maxsize=None)
def incident(point):
    faces = []
    for i in range(3):
        for j in range(i + 1, 3):
            for a, b in product((-1, 0), repeat=2):
                p = move(move(point, i, a), j, b)
                corners = (p, move(p, i), move(p, j), move(move(p, i), j))
                faces.append((p, i, j, corners))
    return faces


@lru_cache(maxsize=None)
def nbrs(point):
    return tuple(move(point, i, s) for i in range(3) for s in (-1, 1))


def canonical(path):
    # First used coordinate is positive x, next new coordinate is positive y, etc.
    for i in range(3):
        if not any(v[i] for v in path):
            return all(not v[j] for j in range(i + 1, 3) for v in path)
        if next(v[i] for v in path if v[i]) < 0:
            return False
    return True


def paths(depth):
    totals = [0] * (depth + 1)
    raw = [0] * (depth + 1)
    details = dict(total_contacts=0, maximum_at_step=0)

    def walk(path, contacts):
        u = path[-1]
        points = set(path)
        dirs = sum(any(v[i] for v in points) for i in range(3))
        n = len(points)
        k = n - 1
        totals[k] += 1
        raw[k] += 2**dirs * factorial(3) // factorial(3 - dirs)
        options = [v for v in nbrs(u) if v not in points and len(points.intersection(nbrs(v))) == 1]
        if n > 1:
            B = 5 - len(options)
            diag = sum(
                len(points.intersection(c)) == 2
                and not any(a in points for a in set(c).intersection(nbrs(u)))
                for p, i, j, c in incident(u)
            )
            assert diag <= B * (B - 1) // 2 - max(0, B - 3)
            contacts += diag
            details["maximum_at_step"] = max(details["maximum_at_step"], diag)
            if n > 2 and any(u[i] + path[-3][i] != 2 * path[-2][i] for i in range(3)):
                assert B >= 1
        if k < depth:
            for v in options:
                if canonical(path + [v]):
                    walk(path + [v], contacts)
            return
        faces = set().union(*(incident(v) for v in path))
        # Prefix contacts can later acquire a third vertex only via a chord.
        assert len(faces) == 8 * n + 4 - contacts
        details["total_contacts"] += contacts
        oriented = [sum(a in (i, j) for p, i, j, c in faces) for a in range(3)]
        assert max(oriented) * 3 >= 2 * len(faces)

    walk([(0, 0, 0)], 0)
    return dict(depth=depth, canonical=totals, all_paths=raw, **details)


def geometry():
    # Link = (tail, axis). Time has index 0. Upper transverse pivot at height 0 in axis 1.
    def square(p, i, j):
        return frozenset([(p, i), (p, j), (move(p, i), j), (move(p, j), i)])

    def touching(e):
        p, i = e
        return {square(move(p, j, s), i, j) for j in range(4) if j != i for s in (-1, 0)}

    tested = 0
    for time in (0, 1):
        for j in (2, 3):
            p = (time, 0, 0, 0)
            pivot = (p, j)
            face = square(move(p, 1, -1), 1, j)
            mirror = square(move(move(p, 1, -1), 0, 1 - 2 * time), 1, j)
            seam = square(move(p, 0, -time), 0, j)
            outside = square(move(p, 0, -1 if time == 0 else 0), 0, j)
            up = square(p, 1, j)
            groups = [seam - {pivot, (move(p, 0, 1 - 2 * time), j)}, outside - {pivot}, up - {pivot}]
            assert len(set.union(set(), *groups)) == 8
            assert len(touching(pivot)) == 6
            for block, sole in zip(groups, [seam, outside, up]):
                for a in block:
                    for b in (block | {pivot}) - {a}:
                        assert touching(a) & touching(b) == {sole}
                for f in touching(pivot) - {sole}:
                    assert f.isdisjoint(block)
            free = {pivot}.union(*groups)
            assert free.isdisjoint(mirror)
            assert free & face == {pivot}
            for t, i, z, y, w in product((0, 1), (2, 3), range(-3, 0), range(-2, 3), range(-2, 3)):
                other = square((t, z, y, w), 1, i)
                if other != face:
                    assert free.isdisjoint(other)
                    tested += 1
    return tested


def main():
    arg = argparse.ArgumentParser()
    arg.add_argument("--bits", type=int, default=192)
    opt = arg.parse_args()
    assert opt.bits >= 160
    ctx.prec = opt.bits
    cases = []
    for b, g, d in [(230, 94, 32), (230, 230, 29)]:
        B, G = F(b, 100), F(g, 100)
        dist = k_dist(B, G)
        coefficients_, tail = coefficients(dist)
        value = product_cap(A(100 - d) / 100, coefficients_, tail)
        assert value < A(381) / 500, value
        cases.append(
            dict(
                b=str(B),
                g=str(G),
                delta=str(F(d, 100)),
                k_atoms=len(dist),
                upper=directed(value.upper(), 12, True),
            )
        )
    return dict(
        scope="Two-sheet Wilson seam, 12-face site event",
        angle_cells=ANGLE_CELLS,
        product_cells=PRODUCT_CELLS,
        k_scale=K_SCALE,
        terms=TERMS,
        mixture=cases,
        paths=count_certificate(),
        incidence=paths(9),
        earlier_faces=geometry(),
    )


if __name__ == "__main__":
    print(json.dumps(main(), sort_keys=True, indent=2))
