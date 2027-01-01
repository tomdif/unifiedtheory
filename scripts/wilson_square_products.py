"""Verify local tilt estimates and the full square-product bound at b=1.020."""

from argparse import ArgumentParser
from collections import Counter
from functools import lru_cache
from itertools import combinations, product
from math import factorial
from pathlib import Path
import json

import wilson_two_slice_square as z
from wilson_two_slice_square import Poly, arb, ctx, test_sign

from flint import fmpq

RECORD = Path(__file__).resolve().parents[1] / "data/wilson_square_products.json"


class Shift(z.Fields):
    def __init__(self, P):
        super().__init__(fmpq(41, 10), 7, 23, 1)
        self.W = P * self.N + 3
        self.H = P * self.L + 1
        self.P = P
        a, t = self.mat(1, 1, 0, 1, 0, 1)
        c, u = self.mat(1, 1, 0, 1, 1, 0)
        self.num = ((a - c) * (t - u)) ** (P // 2)
        self.den = self.mat(0, 0, 0, 0, 0, 0)[0] ** P

    def test(self, a, b, d):
        w = self.W
        l = [0] * (3 * w * w)
        for i, j, t, p in [
            (0, 0, 0, 200 * a),
            (2, 0, 0, 2 * b * 41 * 41),
            (0, 2, 0, 2 * b * 41 * 41),
            (1, 1, 1, d * 41 * 41),
            (1, 1, -1, d * 41 * 41),
        ]:
            l[self.stride(i, j, t + 1)] = p
        T = self.den * Poly(l) * (4 ** (self.P // 2)) - 200 * 10**6 * self.num * Poly(
            [0] * (w * w) + [1]
        )
        return {**test_sign(T, w, self.H), **self.error}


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

    def touch(gs):
        fs = {}
        for g in gs:
            for e in g:
                if e[1] == 3:
                    continue
                for (i, d), v in staples(e).items():
                    if i == 3:
                        continue
                    f = frozenset((u[:3], t) for u, t in (e,) + v)
                    fs.setdefault(f, set()).add(e[0][3])
        return sum(len(o) == 2 for o in fs.values())

    def separate(gs):
        return all(x not in near(y) for a, b in combinations(gs, 2) for x in a for y in b)

    c = Counter()
    for i in [0, 3]:
        e = ((0, 0, 0, 0), i)
        for a, b in combinations(staples(e).values(), 2):
            gs = (a[:2], b[1:])
            assert separate(gs)
            c["rr", i == 3, any(j == 3 for w in gs for _, j in w), touch(gs)] += 1
    for t in [0, 1]:
        e = ((0, 0, 0, t), 0)
        for a, b, d in staples(e).values():
            for f in (a, d):
                face = {e, a, b, d}
                others = face - {e, f}
                for u, v in product(staples(e).values(), staples(f).values()):
                    if f in u or e in v:
                        continue
                    avail = [
                        x
                        for x in u + v
                        if x[1] != 3 and (u + v).count(x) == 1 and separate([others, [x]])
                    ]
                    lst = [
                        touch([others, [x], [y]])
                        for x, y in combinations(avail, 2)
                        if separate([[x], [y]])
                    ]
                    k = 2
                    if not lst:
                        lst = [touch([others, [x]]) for x in avail]
                        k = 1
                    c["alt", f[1] == 3, k, min(lst)] += 1
    sw = [
        {
            key: path
            for key, path in staples(((0, 0, 0, time), 0)).items()
            if key[0] != 3 and key != (1, 1)
        }
        for time in [0, 1]
    ]
    tem = [((0, 0, 0, 0), 3)]
    for (i, p), (j, q) in product(sw[0].items(), sw[1].items()):
        gs = (p[:2], q[2:]) if i == j else (p[1:], q[1:], tem)
        assert separate(gs)
        c["z", i == j, touch(gs)] += 1
    for a, b in product(combinations(sw[0], 2), repeat=2):
        j = len(set(a) & set(b))
        for pairs in range(4 - j, 5 - j):
            opts = []
            for ex in product(range(4), repeat=4):
                gs = []
                for j, d in enumerate(a + b):
                    side = ex[j] // 2
                    central = ex[j] % 2
                    v = sw[j // 2][d]
                    if side == 0:
                        gs.append(v[: 1 + central])
                    else:
                        gs.append(v[2 - central :])
                if sum(map(len, gs)) != pairs + 4 or not separate(gs):
                    continue
                opts.append(touch(gs))
            assert opts
            c["st", len(set(a) & set(b)), pairs, min(opts)] += 1

    # Require overlap bounds, even on the full local geometry.
    for (kind, flag, *aux), value in c.items():
        num = aux[-1]
        if kind == "alt":
            assert num <= 1 + int(flag)
        elif kind == "rr":
            assert num <= int(aux[0])
        elif kind == "z":
            assert num <= 1
        else:
            assert kind == "st" and num <= 2 + flag
    return {str(k): v for k, v in sorted(c.items())}


def a(s):
    return arb(str(s))


def local(t):
    b = z.B
    e = (356 + 1084 * t) / 100000
    d = (792 + 648 * t) / 100000
    # c X is replaced by c X in the exponent. e bounds |c X|.
    err = e**2 / (2 * (1 - e))

    def loss(k):
        return (k * err / 2).sinh()

    x = 4 * e / b
    assert 4 + x < a("4.1")
    r = R = M = N = P = H = arb(1)
    for _ in range(12):
        v = 4 + 6 * (r + R)
        va = 4 + 12 * R
        vb = 5 + 20 * r
        h = 13 * (R * N).sqrt() + 3 * (R * M).sqrt() + 16 * d
        l = 16 * (r * N).sqrt() + 4 * (r * M).sqrt() + 40 * d
        vs = (v.sqrt() + x) ** 2
        hs = h + 2 * x * v.sqrt() + x * x
        wt = (va.sqrt() + x) ** 2 + vb
        lt = l + x * vb.sqrt()
        # No common tilt for a temporal pair. Exclude the tilt on
        # the common face of a spatial pair until the last step.
        common = e / (1 - e**2).sqrt() + loss(8)
        R = (((79520 + 5350 * 2 * vs + 9900 * hs) / 10**6).sqrt() + common) ** 2
        P = (((4040 + 1650 * 2 * vs + 3170 * hs) / 10**6).sqrt().sqrt() + common) ** 4
        J = (((89520 + 5300 * wt + 7900 * lt) / 10**6).sqrt() + loss(4)) ** 2
        r = max(R, J) + d
        u = (b * (5 + 12 * R + 8 * r).sqrt() + 5 * e) ** 2
        M = (((350000 + 17500 * (u - a("10.321"))) / 10**6).sqrt() + loss(5)) ** 2
        N = ((u * 119 / 10000).sqrt().sqrt() + loss(5)) ** 4
        H = (350000 + 17500 * (b * b * (6 + 30 * r) - a("10.321"))) / 10**6
        assert R < r and N < M
    s = 3 + 6 * R
    st = 9 + 36 * R + 24 * ((N * P**3).sqrt().sqrt() + 3 * d) + 12 * ((N * P).sqrt() + 4 * d)
    angle = 6 * (P * H).sqrt() + 3 * (R * M).sqrt() + 9 * d
    W = (595000 + 6800 * s + 80500 * st + 345000 * angle) / 10**8
    u = z.char(1)
    w = u**4
    A = 2 * u
    c = 1 + 3 * z.char(2, 4 * b)
    m0 = w * (2 * A * c.sqrt() + A * A * w * c) / (1 + A * A * w)
    m1 = w * c
    assert m1 > m0
    l2 = 3 * (1 + d) ** 2 * ((1 - t) * m0 + t * m1) / (1 - d) ** 3
    G = (W.sqrt().sqrt() + a("1.114") * l2) ** 4
    return [r, R, M, N, H, P, st, angle, W, l2, G]


def constants():
    b = z.B
    u = z.char(1)
    w = u**4
    A = 2 * u
    d0 = (4 * w * A + 4 * w * w * A * A + w * A * A) / (1 + w * A * A)
    d1 = 4 * w
    assert d0 < a(".00790") and d1 < a(".01435")
    for d, q in [(d0, 792), (d1, 1440)]:
        assert d / (1 - d * d).sqrt() < arb(q) / 100000
    assert 2 * w * A / (1 - 2 * w * A) < a(".00356")
    # Divide the conditional slope by the smaller possible constant term.
    assert 4 * w * (1 + w * A * A) / (1 - 2 * w * A) < a(".0144")
    # Exponential replacements increase a field of at most five spatial staples.
    top = 5 * (b + a(".0144"))
    for i in range(8192):
        x0 = top**2 * i / 8192
        x1 = top**2 * (i + 1) / 8192
        v = z.char(1, x1.sqrt())
        assert v**2 < a(".35") + a(".0175") * (x0 - a("10.321"))
        if i < 256:
            assert x1 / 4**4 < a(".0119")
        else:
            assert v**4 < a(".0119") * x0

    # Trace of the diagonal SU(2) blocks controls the coefficient norm.
    def frame(j):
        return sum((2 * i + 1) * z.char(2 * i, 4 * b) for i in range(j + 1)) / (j + 1)

    f = sum(z.alpha(j) * frame(j) ** 2 for j in range(1, 13))
    j = 13
    tail = 4 * (j + 1) ** 3 * (j / b + 1) * (b / 2) ** j / factorial(j + 1)
    assert (arb(j + 2) / (j + 1)) ** 3 * ((j / b + 1 + 1 / b) / (j / b + 1)) * (b / 2) / (
        j + 2
    ) < arb(1) / 2
    assert f + tail < a("1.114") ** 2
    return z.up((f + tail).sqrt())


def down(x):
    return int((x * 10**10).lower().floor().unique_fmpz())


def global_bounds(G, L):
    A = 2 * z.char(1)
    w = z.char(1) ** 4
    c = 1 + w * A * A
    m = 3 * L**3
    exponent = m * w * G / c**2
    defect = exponent.expm1()
    p = w * A * A / c
    bad = 6 * m * p**2 + m * 625 * p**5
    denom = ((1 - bad).sqrt() - (bad * defect).sqrt()) ** 2
    # Jensen for the product over all plaquettes on both layers.
    vacuum = (m * (2 * (A * A * w - (2 * A * w) ** 2 / (2 * (1 - 2 * A * w))) - c.log())).exp()
    # Add the bare trace of the disjoint winding feature list.
    e = arb(237609822 if L == 5 else 108470102) / 10**10
    wind = e * sum(
        j * z.char(1) ** (L + 2 * i)
        for i, j in enumerate([75, 3000, 85500] if L == 5 else [108, 6480, 246240])
    )
    total = (defect + wind / vacuum) / denom
    return dict(
        exponent=z.up(exponent),
        excess=z.up(defect),
        bad=z.up(bad),
        denom_low=down(denom),
        vacuum_low=down(vacuum),
        lambda_ratio_low=down(denom * vacuum),
        wind_upper=z.up(wind),
        square=z.up(defect / denom),
        sum=z.up(total),
        residual_raw_low=down(
            (a(".1014889") if L == 6 else a(".05176")) * denom * vacuum - defect * vacuum - wind
        ),
    )


def run(prec):
    ctx.prec = prec
    z.B = arb(102) / 100
    z.Fields.coeffs.cache_clear()
    frame = constants()
    n = 256
    rows = [local(arb(i) / n) for i in range(1, n + 1)]
    # Each quantity is a monotone upper envelope of the values at smaller t.
    G = sum(x[-1] for x in rows) / n
    return dict(
        frame=frame,
        grid=n,
        average=z.up(G),
        endpoint=[z.up(x) for x in rows[-1]],
        tests=[Shift(2).test(79500, 5350, 9900), Shift(4).test(4000, 1650, 3170)],
        boxes={L: global_bounds(G, L) for L in (5, 6)},
    )


def main():
    ap = ArgumentParser()
    ap.add_argument("--write", action="store_true")
    args = ap.parse_args()
    assert geom(5) == geom(6)
    r = run(160)
    assert r == run(256)
    r["geometry"] = geom(6)
    data = json.dumps(r, indent=2, sort_keys=True) + "\n"
    if args.write:
        RECORD.write_text(data)
    assert RECORD.read_text() == data
    print(data, end="")


if __name__ == "__main__":
    main()
