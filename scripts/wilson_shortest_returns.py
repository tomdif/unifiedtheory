"""Shortest-return unrooting and an overlapping-square bound on a rung times a polygon."""

import argparse
import json
from collections import Counter
from fractions import Fraction
from functools import lru_cache
from math import prod, factorial
from pathlib import Path
import subprocess
from tempfile import TemporaryDirectory

from flint import arb
import wilson_branch_products as pr
from wilson_branch_products import KEYS, rem, collect, pol, div, RHO, SCALE, upper, record
from wilson_branch_trace import dil
from wilson_occupied_tail import companion

if not __debug__:
    raise RuntimeError("Use assertions")
SOURCE = Path(__file__).resolve().with_suffix(".cpp")
OUT = SOURCE.parents[1] / "data/wilson_shortest_returns.json"
UNIT = 10**20


def generate(d, limit):
    exe = Path(d) / "fixed"
    subprocess.run(
        [
            "c++",
            "-O3",
            "-std=c++17",
            "-Wall",
            "-Wextra",
            "-Werror",
            "-fsanitize=undefined",
            "-fno-sanitize-recover=all",
            str(SOURCE),
            "-o",
            str(exe),
        ],
        check=True,
    )
    for n in range(8, limit + 1, 2):
        with open(Path(d) / f"a{n}", "w") as f:
            subprocess.run([str(exe), str(n)], stdout=f, check=True)


def counts(d, n):
    path = Path(d) / f"a{n}"
    with open(path) as f:
        accepted, rooted, rep = map(int, next(f).split())
    assert 0 < accepted < 2**40
    simple, r = divmod(companion(n)[n] - 216 * rooted, 2 * n)
    assert not r and simple > 0
    return [accepted, rooted, rep, simple]


def stream(path, n):
    with open(path) as f:
        yield from read(f, n)


def read(f, n):
    it = iter(f)
    accepted, _, _ = map(int, next(it).split())
    assert 0 < accepted < 2**40
    for line in it:
        key, cnt, *pairs = map(int, line.split())
        m = tuple(key >> (4 * i) & 15 for i in range(4))
        k = tuple(key >> (16 + 4 * i) & 15 for i in range(4))
        q, r2, r3, z = key >> 32 & 63, key >> 38 & 31, key >> 43 & 31, key >> 48 & 3
        a0 = key >> 50
        cut = tuple(a0 >> (3 * i) & 7 for i in range(4))
        assert key >> 62 == 0
        single = n - sum(i * x for i, x in enumerate(k, 2))
        assert cnt > 0 and single >= 0 and 2 <= sum(i * x for i, x in enumerate(m, 2)) <= n
        assert n >= z * 6 and 2 * q + 3 * r2 + 4 * r3 <= 4 * (single + sum(k))
        vals = Counter()
        assert len(pairs) % 2 == 0
        for code, num in zip(pairs[::2], pairs[1::2]):
            t = []
            while code:
                t.append(code % 32 - 1)
                code //= 32
            assert num > 0 and 1 <= len(t) <= n // 4 and min(t) >= 0 and sum(t) == single
            assert list(reversed(t)) == sorted(t)
            vals[tuple(reversed(t))] += num
        assert vals[single,] > 0
        yield (z, q, r2, r3, k, m), cut, cnt, vals


def evaluate(n, path, bits):
    pars, cs = rem.setup(bits)
    unit = 10**50
    c = cs + [dil.c(5, dil.b)]

    # Precompute all the powers used to price the two available choices.
    def family(V):
        W, f, g, h, t, _, *R = V
        # R4 from the high representation bound, used with b/(2*6).
        assert W > arb(".112") and dil.b < 12 * arb(".112") * 4 / 5
        R.append(R[-1] * 4 / 5)
        reprs = [arb(2) ** i / factorial(i + 1) for i in range(2, 6)]
        edge = [v * (i + 1) / 2**i for i, v in enumerate(R, 2)]

        def up(x):
            return int((x * unit).upper().ceil().unique_fmpz())

        C = [1 + 3 * t**d for d in range(n + 1)]

        @lru_cache(None)
        def circ(a):
            return up(prod(C[i] for i in a))

        @lru_cache(None)
        def fixed(k, a, b, e):
            if not k:
                return arb(1)
            y = c[k] * 4 / (1 + 3 * t) / W if k == 1 else c[k] / W**k / R[k - 2]
            return arb(1).min(y * (1 / f) ** a * (f / g) ** b * (g / h) ** e)

        @lru_cache(None)
        def base(r, a, b):
            return W**n * f**r * g**a * h**b

        @lru_cache(None)
        def vt(ks, ms):
            return prod(x**i for x, i in zip(edge + reprs, ks + ms) if i)

        def price(q, r, s, ks, ms, cut, vals):
            y = up(base(q, r, s) * fixed(*cut) * vt(ks, ms))
            v = sum(m * circ(a) for a, m in vals.items())
            return div(y * v * UNIT, unit**2)

        return price

    rates = {k: family(P) for k, P in pars.items()}
    bins = {k: Counter() for k in rates}
    standalone = Counter()
    size = Counter()
    for (z, q, r, s, ks, ms), cut, num, vals in stream(path, n):
        j = 4 * (n - sum(i * x for i, x in enumerate(ks, 1))) - 2 * q - 3 * r - 4 * s
        v = n - sum(i * x for i, x in enumerate(ms, 1))
        assert 0 <= j <= 4 * v and 4 <= v < n
        if cut[0]:
            assert (n - sum(i * x for i, x in enumerate(ks, 2)), *ks)[cut[0] - 1] > 0
        else:
            assert not any(cut)
        assert all(x <= k for x, k in zip(cut[1:], (q, r, s))) and sum(cut[1:]) <= 4
        size[z] += num
        best = None
        for k, kp in rates.items():
            y = kp(q, r, s, ks, ms, cut, vals)
            bins[k][v, j, int(z > 0), 1] += y
            if best is None or y < best:
                best = y
        standalone[z] += best
    amounts = [standalone[0], sum(v for k, v in standalone.items() if k)]
    return bins, amounts, size


def compare(d, walks):
    orig = record("branch_trace")
    data, _ = rem.br.sum_data(open(Path(d) / "n18"))
    expect = Counter()
    for (n, z, q, r, s, i, j, l, k, m, o, p, E), (cnt, vals) in data.items():
        key = (n, z, q, r, s, (i, j, l, 0), (k, m, o, 0))
        expect[key, ()] += cnt
        for a, y in vals.items():
            expect[key, a] += y
    got = Counter()
    stats = {}
    for n in range(8, 19, 2):
        stats[n] = counts(d, n)
        assert stats[n][2] == orig["census"]["root"][str(n)]
        assert stats[n][3] == sum(x for u, x in walks.items() if u[0] == n)
        for key, cut, t, vals in stream(Path(d) / f"a{n}", n):
            got[(n, *key), ()] += t
            for a, y in vals.items():
                got[(n, *key), a] += y
    assert got == expect
    return stats, len(got)


def hinge(bits, rows):
    hinges = {k: x for k, x in rows.items() if k[0] == 8 and k[5] == 1}
    old = collect(bits, hinges)
    pars, cs = rem.setup(bits)
    u, v = cs[1:3]
    d = 4 * v / (3 * (1 - 3 * v / (4 * u**2)))
    assert 0 < 3 * v < 4 * u**2 and 0 < d < arb(".110854")
    cheap = {k: Counter() for k in KEYS}
    for k, (w, f, g, *_) in pars.items():
        for q, n in [(0, 1296), (2, 2592)]:
            key = 6, 20 - 2 * q, 0, 1
            assert key in old[k]
            cheap[k][key] = dil.up(n * d * w**6 * f**q * g**2, rem.UNIT)
            assert cheap[k][key] < old[k][key]
        assert set(cheap[k]) == set(old[k])
    return old, cheap


def charged(hist, b, rows):
    direct = pr.all_costs(hist, b)
    old, cheap = hinge(160, rows)
    assert (old, cheap) == hinge(256, rows)
    clones = {k: v.copy() for k, v in b.items()}
    for k in KEYS:
        clones[k].subtract(old[k])
        clones[k].update(cheap[k])
        assert min(clones[k].values()) >= 0
    t = pr.pairs(pr.insertions(hist, clones))
    direct["original_pair_e12"] = direct["rows_e12"][0]
    direct["rows_e12"][0] = [upper(RHO * Fraction(t[1, z], SCALE)) for z in range(3)]
    direct["hinge_e15"] = {k: [sum(old[k].values()), sum(cheap[k].values())] for k in KEYS}
    for i, ids in enumerate(((0, 2), (1, 2), (0, 1, 2))):
        direct["dressed_e12"][i] = (
            sum(row[z] for row in direct["rows_e12"] for z in ids) + direct["long_e12"][i]
        )
    return direct


def run(d, limit=20):
    d = Path(d)
    ww = (d / "dpret18.out").read_text()
    assert pol.walks.replay(ww) == record("chord_walks")
    hist, _ = pol.walks.parse(ww)
    stats, checks = compare(d, hist)
    rows, meta = rem.census(open(d / "e16"), 16)
    assert meta == record("edge_removals")["census"]
    branches = collect(160, rows)
    assert branches == collect(256, rows)
    by = record("edge_removals")["by_length_e15"]
    main = [sum(by[str((n, z))] for n in range(10, 17, 2)) * (UNIT // rem.UNIT) for z in range(2)]
    singles = {}
    totals = {}
    for n in range(18, limit + 1, 2):
        stats[n] = counts(d, n)
        path = d / f"a{n}"
        extras, costs, sizes = evaluate(n, path, 160)
        assert (extras, costs, sizes) == evaluate(n, path, 256)
        for k, tab in extras.items():
            for key, v in tab.items():
                assert key[1] <= 72
                branches[k][key] += div(v, UNIT // rem.UNIT)
        singles[n] = costs
        main = [a + b for a, b in zip(main, costs)]
        totals[n] = [sizes[z] for z in range(4)]
    main = [upper(RHO * Fraction(x, UNIT)) for x in main]
    groups = charged(hist, branches, rows)
    return dict(
        steps=stats,
        comparisons=checks,
        counts=totals,
        solo_e20=singles,
        solo_e12=main,
        products=groups,
    )


def budget(proof):
    assert proof["solo_e12"][0] < 20708000000 and proof["solo_e12"][1] < 959000000
    a, b, c = proof["products"]["dressed_e12"]
    assert a < 10765000000 and b < 912000000 and c < 11620000000
    f = Fraction
    x, y = f(".003045") / 3, f(".005565")
    assert y == sum(map(f, (".00231", ".000959", ".001384", ".000912")))
    D = sum(map(f, (".00146", ".003352", ".007614", ".020708", ".007968", ".010765")))
    assert D == f(".051867")
    p, q, r, t, m = map(f, (".000579", ".005800", ".002005", ".010376", ".12718"))
    v = p * f(".191773") + q * f(".034859") + (m - q) * f(".007890")
    v += r * f(".04667") + (m - r) * f(".00596") + t * f(".012044") + (m - t) * f(".002065")
    v += 3 * x * x + 2 * x * y + y * y + m * D
    assert 2 * (x + y) + f(".000454") + f(".016") / f("1.67219") < m
    left = (f(".01030") - v) / m * f("1.67219") - f(".000876")
    assert left > f(".01465") > f(".00876") * f("1.67219")
    return left.numerator * 10**12 // left.denominator


def replay(d):
    proof = run(d)
    proof["raw_floor_e12"] = budget(proof)
    return json.dumps(proof, sort_keys=True, indent=2) + "\n"


if __name__ == "__main__":
    parser = argparse.ArgumentParser()
    parser.add_argument("--write", action="store_true")
    a = parser.parse_args()
    with TemporaryDirectory() as d:
        generate(d, 20)
        folder = Path(d)
        (folder / "e16").write_text(rem.run_cpp(16))
        (folder / "n18").write_text(rem.br.run_cpp(18))
        (folder / "dpret18.out").write_text(pol.walks.execute())
        doc = replay(d)
        if a.write:
            OUT.write_text(doc)
        assert doc == OUT.read_text()
        print(doc, end="")
