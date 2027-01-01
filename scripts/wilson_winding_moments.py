"""Exact integer and Arb checks for WILSON_WINDING_MOMENTS.md."""

from argparse import ArgumentParser
from collections import Counter
from functools import lru_cache
from itertools import combinations, product
from math import comb
from pathlib import Path
import json

import wilson_two_slice_square as z
from wilson_two_slice_square import Poly, arb, ctx, test_sign


class Traces(z.Fields):
    def __init__(self, P=6, R=4, L=6, N=21):
        super().__init__(R, L, N, 1)
        self.W = P * N + 3
        self.H = P * L + 1
        self.P = P

    def trace(self):
        result = Poly([])
        for r in range(3):
            rows = list(range(max(0, r - 1), min(r, 1) + 1))
            block = {(i, a): self.mat(1, 1, i, r - i, a, r - a) for i in rows for a in rows}
            Q = {
                (i, a): sum((block[u, i][1] * block[u, a][0] for u in rows), Poly([]))
                for i in rows
                for a in rows
            }
            if self.P == 6:
                # trace(A^3) = aa^3+dd^3+3bc(a+d)
                result += sum(Q[i, i] ** 3 for i in rows)
                if len(rows) == 2:
                    result += 3 * (Q[0, 0] + Q[1, 1]) * Q[0, 1] * Q[1, 0]
            elif self.P == 4:
                result += sum(Q[i, a] * Q[a, i] for i in rows for a in rows)
        return result

    def polynomial(self):
        self.den = self.mat(0, 0, 0, 0, 0, 0)[0] ** self.P
        self.num = self.trace()

    def test(self, a, b, c, d, decimal=10**8):
        w = self.W
        l = [0] * (3 * w * w)
        r = self.R
        for i, j, t, p in [
            (0, 0, 0, a),
            (2, 0, 0, b * r * r),
            (0, 2, 0, b * r * r),
            (2, 2, 0, c * r**4),
            (1, 1, 1, d * r * r // 2),
            (1, 1, -1, d * r * r // 2),
        ]:
            l[self.stride(i, j, t + 1)] = p
        T = self.den * Poly(l) * (4 ** (self.P // 2)) - decimal * self.num * Poly([0] * (w * w) + [1])
        return {**test_sign(T, w, self.H), **self.error}


DATA = Path(__file__).resolve().parents[1] / "data/wilson_winding_moments.json"


def matrix_checks():
    result = {}
    for r, L, N, p, u in [
        (5, 8, 23, 2, (8950000, 530000, 0, 790000)),
        (4, 6, 21, 2, (7900000, 530000, 0, 1000000)),
        (4, 6, 21, 4, (400000, 162000, 0, 315000)),
    ]:
        S = Traces(p, r, L, N)
        a, t = S.mat(1, 1, 0, 1, 0, 1)
        c, v = S.mat(1, 1, 0, 1, 1, 0)
        S.num = ((a - c) * (t - v)) ** (p // 2)
        S.den = S.mat(0, 0, 0, 0, 0, 0)[0] ** p
        result[f"product_R{r}_P{p}"] = S.test(*u)
    for p, u in [(4, (500000, 88000, 65500, 490000)), (6, (30000, 0, 25300, 31000))]:
        S = Traces(p)
        S.polynomial()
        result[f"trace_P{p}"] = S.test(*u)
    eps = arb(4) / 10**6
    for p, loss in [(2, 2), (4, 4)]:
        assert (1 + eps) ** p - 1 < arb(loss) / 10**5
    assert 4 * ((1 + eps) ** 6 - 1) < arb(1) / 10**4
    return result


def geom(L):
    def shift(x, i, s):
        y = list(x)
        y[i] += s
        if i < 3:
            y[i] %= L
        return tuple(y)

    def edge(x, i, s=1):
        return (x if s > 0 else shift(x, i, s), i)

    def staples(e):
        x, i = e
        y = shift(x, i, 1)
        return {
            (j, d): (edge(x, j, d), edge(shift(x, j, d), i), edge(y, j, d))
            for j in range(4)
            if i != j
            for d in (-1, 1)
            if 0 <= shift(x, j, d)[3] <= 1
        }

    @lru_cache(None)
    def near(e):
        return {e} | {t for v in staples(e).values() for t in v}

    def separated(*groups):
        return all(x not in near(y) for a, b in combinations(groups, 2) for x in a for y in b)

    count = Counter()
    for t in [0, 1]:
        e = ((0, 0, 0, t), 0)
        for a, b, d in staples(e).values():
            for f in (a, d):
                face = {e, a, b, d}
                others = face - {e, f}
                assert sorted(j for _, j in others) == sorted([e[1], f[1]])
                spatial = f[1] != 3
                n = 0
                for u, v in product(staples(e).values(), staples(f).values()):
                    if f in u or e in v:
                        continue
                    assert not others.intersection(u + v)
                    avail = [
                        x
                        for x in u + v
                        if x[1] != 3 and (u + v).count(x) == 1 and separated([x], others)
                    ]
                    assert len(avail) > 0
                    if not any(separated([x], [y]) for x, y in combinations(avail, 2)):
                        n += 1
                    count["detours"] += 1
                assert n == (3 if spatial else 4)
        lower, upper = [
            {key: path for key, path in staples(((0, 0, 0, time), 0)).items() if key[0] != 3}
            for time in (t, 1 - t)
        ]
        temporal = [((0, 0, 0, 0), 3)]
        for i, p in lower.items():
            for j, q in upper.items():
                if i == j:
                    assert separated(p[:2], q[2:])
                else:
                    assert separated(p[1:], q[1:], temporal)
                count["angles"] += 1
        for n in [3, 4]:
            keys = list(lower)[:n]
            mult = Counter()
            for a, b in product(combinations(keys, 2), repeat=2):
                j = len(set(a) & set(b))
                groups = [lower[a[0]][:2], lower[a[1]][1:]]
                # Upper perpendicular endpoints use the opposite end on any shared offset.
                for order in (b, b[::-1]):
                    if all(order[i] != a[i] for i in range(2)):
                        break
                assert all(order[i] != a[i] for i in range(2))
                groups += [
                    upper[order[0]][: 1 if order[0] in a else 2],
                    upper[order[1]][2 if order[1] in a else 1 :],
                ]
                assert separated(*groups)
                assert sorted(map(len, groups)) == [1] * j + [2] * (4 - j)
                count["mixed"] += 1
                mult[j] += 1
            assert [mult[i] for i in range(3)] == ([0, 6, 3] if n == 3 else [6, 24, 6])
    return dict(count)


def D(n):
    return arb(n) / 100000


def moments():
    b = z.B
    # A scalar bound including all six neighbors of a temporal link.
    for i in range(8192):
        x0 = (6 * b) ** 2 * i / 8192
        x1 = (6 * b) ** 2 * (i + 1) / 8192
        assert z.char(1, x1.sqrt()) ** 2 < D(35000) + D(1750) * (x0 - D(1032100))
    r, R, M, N = map(D, [24600, 22000, 35000, 12300])
    for i in range(8):
        v = 8 + 12 * (r + R)
        w = 9 + 12 * R + 20 * r
        h = 13 * (R * N).sqrt() + 3 * (R * M).sqrt()
        l = 16 * (r * N).sqrt() + 4 * (r * M).sqrt()
        R = D(7902) + D(530) * v + D(1000) * h
        r = D(8952) + D(530) * w + D(790) * l
        assert R < r
        P = D(404) + D(162) * v + D(315) * h
        k = b * b * (5 + 12 * R + 8 * r)
        M = D(35000) + D(1750) * (k - D(1032100))
        N = D(1190) * k
    H = D(35000) + D(1750) * (b * b * (6 + 30 * r) - D(1032100))
    assert r < D(19477) and R < D(16903) and M < D(32572) and N < D(10631)
    assert H < D(38600) and P < D(3180)
    out = {a: z.up(v) for a, v in zip(["r", "R", "M", "N", "H", "P"], [r, R, M, N, H, P])}
    r, R, M, N, H, P = map(D, [19477, 16903, 32572, 10631, 38600, 3180])
    for n in [3, 4]:
        t = n * (n - 1)
        s = n + t * R
        mult = [[0, 6, 3], [6, 24, 6]][n - 3]
        st = (
            n * n
            + 2 * n * t * R
            + 4 * sum((N**i * P ** (4 - i)).sqrt().sqrt() * c for i, c in enumerate(mult))
        )
        angle = t * (P * H).sqrt() + n * (R * M).sqrt()
        out[f"field_{n}"] = [z.up(x) for x in (s, st, angle)]
        if n == 3:
            f = (595000 + 6800 * s + 80500 * st + 345000 * angle) / 10**8
            out["square"] = z.up(f)
        else:
            g = (510000 + 176000 * s + 65500 * st + 490000 * angle) / 10**8
            h = (40000 + 25300 * st + 31000 * angle) / 10**8
            out["trace_4_5_6"] = [z.up(x) for x in (g, (g * h).sqrt(), h)]
    return out


def vacuum_pairs(L):
    seams = {}

    def edge(x, i):
        return tuple(z % L for z in x), i

    def add(x, i):
        return tuple(z + (j == i) for j, z in enumerate(x))

    for x in product(range(L), repeat=3):
        for i, j in combinations(range(3), 2):
            p = frozenset((edge(x, i), edge(x, j), edge(add(x, i), j), edge(add(x, j), i)))
            for d in (i, j):
                seams.setdefault((d, x[d]), []).append(p)
    pairs = {frozenset((p, q)) for s in seams.values() for p, q in combinations(s, 2) if not p & q}
    assert len(pairs) == len({p | q for p, q in pairs})
    return len(pairs)


def winding(L):
    # Lift a prescribed positive winding, rooting the loop at a site.
    zero = (0, 0, 0)
    target = (L, 0, 0)
    size = L + 4

    def grow(x, n, seen):
        for i, j in product(range(3), [-1, 1]):
            y = (*x[:i], x[i] + j, *x[i + 1 :])
            if abs(y[0] - L) + abs(y[1]) + abs(y[2]) > size - n - 1:
                continue
            if y == target:
                yield n + 1
                continue
            k = tuple(t % L for t in y)
            if k not in seen:
                yield from grow(y, n + 1, seen | {k})

    a = Counter(grow(zero, 0, {zero}))

    # Alternative orientation: root at an arbitrary specified positive step
    # and include winding of either sign on any axis.
    def visits(x, n, seen):
        for i, j in product(range(3), [-1, 1]):
            y = (*x[:i], x[i] + j, *x[i + 1 :])
            if sum(map(abs, y)) + size - n - 1 < L:
                continue
            if n + 1 + sum(min(t % L, L - t % L) for t in y) > size:
                continue
            k = tuple(t % L for t in y)
            if k == zero:
                if sum(map(abs, y)) == L:
                    yield n + 1
                continue
            if k not in seen:
                yield from visits(y, n + 1, seen | {k})

    b = Counter(visits((1, 0, 0), 1, {zero, (1, 0, 0)}))
    assert a.keys() == b.keys() == {L, L + 2, L + 4}
    out = {}
    for n in sorted(a):
        assert a[n] == b[n]
        q = 3 * L**3 * a[n]
        assert not q % n
        out[n] = q // n
    return out


def sectors(L, mom):
    v = vacuum_pairs(L)
    counts = winding(L)
    u = z.char(1)
    t = 1 + 12 * L**3 * u**6 + 16 * v * u**12
    F = arb(mom["square"]) / 10**10
    U = arb(mom["trace_4_5_6"][L - 4]) / 10**10
    hit = 3 * L**3 * u**4 * F / t
    hours = [counts[n] * u**n * U / t for n in sorted(counts)]
    return dict(
        pairs=v,
        counts=counts,
        t_lower_e10=int((t * 10**10).lower().floor().unique_fmpz()),
        square_e10=z.up(hit),
        winding_e10=[z.up(w) for w in hours],
        all_listed_e10=z.up(hit + sum(hours)),
    )


def run(prec):
    ctx.prec = prec
    z.B = arb(102) / 100
    z.Fields.coeffs.cache_clear()
    tests = matrix_checks()
    mom = moments()
    return dict(tests=tests, uppers_e10=mom, boxes={L: sectors(L, mom) for L in (5, 6)})


def main():
    ap = ArgumentParser()
    ap.add_argument("--write", action="store_true")
    args = ap.parse_args()
    sides = [geom(i) for i in range(4, 10)]
    assert all(x == sides[0] for x in sides)
    r = run(160)
    assert r == run(256)
    r["checked_local_counts"] = sides[0]
    data = json.dumps(r, indent=2, sort_keys=True) + "\n"
    if args.write:
        DATA.write_text(data)
    assert DATA.read_text() == data
    print(data, end="")


if __name__ == "__main__":
    main()
