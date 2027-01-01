"""Sum a single six-link rectangle or a winding loop with every compatible square family."""

import argparse
from functools import lru_cache
from collections import Counter
from pathlib import Path
import json
from itertools import combinations, product
from math import comb, factorial
import wilson_two_slice_square as z
from wilson_square_products import local, a, down
from wilson_rectangle_paths import ROWS, amp
from flint import arb, ctx

DATA = Path(__file__).resolve().parents[1] / "data" / "wilson_dressed_rectangles.json"


def geom(L, n):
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
    sw = [
        {
            key: path
            for key, path in staples(((0, 0, 0, time), 0)).items()
            if key[0] != 3 and (n == 4 or key != (1, 1))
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

    for key in c:
        if key[0] == "z":
            assert key[2] <= 1
        else:
            assert key[-1] <= 2 + key[1]
    return {str(k): v for k, v in sorted(c.items())}


def rotation_test():
    # Compute numerators t = c^{1/2} times each row in one coordinate.
    from flint import fmpz_poly as Poly

    t = Poly([0, 1])
    U = [[1, t], [-t, 1]]
    ell = [-t, 1, 1, 0]
    q = [
        sum(ell[2 * i + j] * U[x][i] * U[y][j] for i, j in product(range(2), repeat=2))
        for x, y in product(range(2), repeat=2)
    ]
    assert q == [t, 1, 1, -2 * t - t**3]


def magnetic(n):
    r, R, M, N, H, P, *_ = local(arb(1))
    d = a(".0144")
    s = n + n * (n - 1) * R
    t = n * n + 2 * n * n * (n - 1) * R
    for j in range(3):
        t += (
            4
            * comb(n, 2)
            * comb(2, j)
            * comb(n - 2, 2 - j)
            * ((P ** (4 - j) * N**j).sqrt().sqrt() + (2 + j) * d)
        )
    h = n * (n - 1) * (P * H).sqrt() + n * (R * M).sqrt() + n * n * d
    return s, t, h


def rectangle(s, t, v):
    low = arb(0)
    for (j, k), (a, b, c, h) in ROWS.items():
        value = (a + b * 2 * s + c * t + h * v) / 10**9
        root = (value ** (arb(1) / 6) + arb((j + 1) * (k + 1)) ** (arb(1) / 6) * 4 / 10**6) ** 3
        low += (2 if j != k else 1) * amp(j) * amp(k) * root
    partial = arb(0)
    high = arb(0)
    for j in range(1, 13):
        y = amp(j) * arb(j + 1).sqrt()
        if j >= 3:
            high += y * (2 * partial + y) * z.char(j, 4 * z.B) ** 3
        partial += y
    j = 13
    more = 8 * (j + 1) ** 2 * (z.B / 2) ** (j - 1) / factorial(j)
    high += more * (2 * partial + more)
    return low + high


def run(bits):
    ctx.prec = bits
    z.B = arb(102) / 100
    z.Fields.coeffs.cache_clear()
    u = z.char(1)
    t = 2 * u**3
    c = 1 + t**2
    box = json.loads((DATA.parent / "wilson_square_products.json").read_text())["boxes"]["6"]
    stats = json.loads((DATA.parent / "wilson_square_operator.json").read_text())
    D = arb(box["vacuum_low"]) / 10**10
    g = arb(box["denom_low"]) / 10**10
    delta = arb(box["excess"]) / 10**10
    df = arb(stats["wtd"]) / 10**10
    op = arb(stats["singleton"]["op"]) / 10**10

    def lin(d):
        return (
            u
            * u
            / c
            * (
                t * (324 * d * delta).sqrt()
                + (2 * d * df).sqrt()
                + (2 * t + t**3) * (d * df / 2).sqrt()
            )
        )

    v3 = magnetic(3)
    v4 = magnetic(4)
    C = rectangle(*v3)
    linear = lin(4)
    rect = (linear + (1296 * u**6 * (1 + delta)).sqrt() * C / c) ** 2 / g
    x, y, v = v4
    s6 = (400 + 253 * y + 310 * v) / 10**6
    wind = (1 + delta) * s6 * (108 * u**6 + 6480 * u**8 + 246240 * u**10) / g
    pure = (op + df) / (2 * g)
    total = pure + rect + wind
    remain = (a(".1014889") - total) * g * D
    return dict(
        v3=list(map(z.up, v3)),
        v4=list(map(z.up, v4)),
        C=z.up(C),
        linear=z.up(linear),
        bent_linear=z.up(lin(8)),
        rect=z.up(rect),
        s6=z.up(s6),
        wind=z.up(wind),
        pure=z.up(pure),
        total=z.up(total),
        remain_low=down(remain),
    )


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--write", action="store_true")
    args = ap.parse_args()
    out = run(160)
    assert out == run(256)
    assert out["total"] < 891070000 and out["remain_low"] > 207000000
    rotation_test()
    out["geometry"] = [geom(6, n) for n in [3, 4]]
    data = json.dumps(out, indent=2, sort_keys=True) + "\n"
    if args.write:
        DATA.write_text(data)
    assert DATA.read_text() == data
    print(data, end="")


if __name__ == "__main__":
    main()
