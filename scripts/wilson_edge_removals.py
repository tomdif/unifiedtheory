"""Tilted connected traces after holding selected links fixed on both layers."""

from collections import Counter, defaultdict
from fractions import Fraction
from functools import lru_cache
from math import prod
from pathlib import Path
from tempfile import TemporaryDirectory
from flint import arb
import argparse, subprocess, json
import wilson_branch_trace as br
from wilson_eigenvalue_budget import record
import wilson_link_dilation as dil

if not __debug__:
    raise RuntimeError("Use Python without -O")

DATA = Path(__file__).resolve().parents[1] / "data/wilson_edge_removals.json"
LIMIT = 16
UNIT = 10**15


def run_cpp(n):
    with TemporaryDirectory() as tmp:
        exe = Path(tmp) / "select"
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
                "-DWILSON_EDGE_REMOVALS",
                str(br.SRC),
                "-o",
                str(exe),
            ],
            check=True,
        )
        return subprocess.check_output([str(exe), str(n)], text=True)


def census(lines, max_n):
    rows = defaultdict(Counter)
    orig = Counter()
    for line in lines:
        a = list(map(int, line.split()))
        assert len(a) == 29 and a[-1] > 0
        orig[tuple(a[:14])] += a[-1]
        key = tuple(a[:13] + a[14:-1])
        g = a[13]
        c = []
        while g:
            c.append(g % 32 - 1)
            g //= 32
        rows[key][tuple(reversed(c))] += a[-1]
    # Reconstruct the coarser census before any estimates.
    group = [" ".join(map(str, (*k, v))) for k, v in sorted(orig.items())]
    flat, check = br.sum_data(group)
    old = record("branch_trace")
    cc = old["census"]
    assert all(v == cc["root"][str(j)] for j, v in check["root"].items())
    assert list(range(8, max_n + 1, 2)) == sorted(check["root"])
    counts = Counter()
    for key, (num, _) in flat.items():
        n, z, q, r, s, i, j, l, k, m, o, p, E = key
        if n == 8 or p:
            continue
        counts[n, z] += num
    cmp = Counter()
    import ast

    for k, v in old["breakdown_e12"].items():
        n, z, _ = ast.literal_eval(k)
        if n <= max_n:
            cmp[n, z] += v[0]
    assert cmp == counts
    meta = dict(
        roots={str(n): v for n, v in check["root"].items()},
        terms=sum(len(v) for v in rows.values()),
        bins=len(rows),
        coarse=len(flat),
        oldterms=len(orig),
        counts={str(k): v for k, v in sorted(counts.items())},
    )
    return rows, meta


def parse(key, vals):
    n, z, q, r, s, i, j, l, k, m, o, p, E = key[:13]
    for a in (13, 20):
        q0, r0, s0, t1, t2, t3, t4 = key[a : a + 7]
        assert all(x >= 0 for x in key)
        assert t1 <= n - 2 * i - 3 * j - 4 * l and t2 <= i and t3 <= j and t4 <= l
        assert 2 * q0 + 3 * r0 + 4 * s0 <= 4 * (n - i - 2 * j - 3 * l - t1 - t2 - t3 - t4)
    nv = vals[n - 2 * i - 3 * j - 4 * l,]
    assert nv > 0 and nv % E == 0 and sum(vals.values()) >= nv
    assert all(sum(c) == n - 2 * i - 3 * j - 4 * l for c in vals)
    num = 216 * 2**i * 6**j * 24**l * (nv // E)
    den = 2 * (2 * k + 3 * m + 4 * o) * E
    # A policy may break a symmetry, so keep the rational multiplicities.
    fac = Fraction(num, den)
    pair = None
    tag = "other"
    if i and k == i + 1 and not j + l + m + o:
        assert E in (2**i, 2 ** (i + 1))
        if E == 2**i:
            pair = [(a, b, qty) for (a, b), qty in ((c, w) for c, w in vals.items() if len(c) == 2)]
            assert (
                min(min(a, b) for a, b, w in pair) >= 1
                and sum(w for a, b, w in pair) == nv
                and len(vals) == 1 + len(pair)
            )
            tag = "theta"
        else:
            assert len(vals) == 1 and s <= 2
            tag = "bridge"
    if k == 1 and not m + o + i + j + l and s:
        tag = "leaf"
    if k == 2 and not m + o + i + j + l and E == 4 and n in (12, 14):
        assert s == (3 if n == 12 else 2)
        tag = "chain"
    if n == 10 and k == 2 and not m + o + i + j + l:
        tag = "book"
    if n == 8 and i == 4:
        tag = "adjoint"
    if p:
        tag = "sixpair"
    return tag, pair, fac, nv // E


def setup(bits):
    dil.setup(bits)
    vals = record("branch_trace")["parameters_e12"]
    params = {int(n): tuple(arb(y) / 10**12 for y in x) for n, x in vals.items()}
    c = [arb(1)] + [dil.c(j, dil.b) for j in range(1, 5)]
    return params, c


def pricing(P, cs, mixed=False):
    W, f, g, h, t, D, r2, r3, r4 = P
    R = 4 / (1 + 3 * t)
    powtab = [
        [x**i for i in range(40)] for x in [W, f, g, h, r2, r3, r4, cs[1] * R, cs[2], cs[3], cs[4]]
    ]
    T = [t**i for i in range(19)]
    C = [1 + 3 * y for y in T]

    @lru_cache(None)
    def circ(a):
        return prod(C[i] for i in a)

    @lru_cache(200000)
    def fixed(n, i, j, l, q, r, s, t1=0, t2=0, t3=0, t4=0):
        terms = [n - t1 - 2 * t2 - 3 * t3 - 4 * t4, q, r, s, i - t2, j - t3, l - t4, t1, t2, t3, t4]
        return prod(x[k] for k, x in zip(terms, powtab) if k)

    def price(key, vals, tag, pair, fac, scale):
        n, z, q, r, s, i, j, l, k, m, o, p, E = key[:13]
        V = arb(fac.numerator) / fac.denominator
        full = (
            arb(2) ** (k + o)
            / 3 ** (k + m)
            / 15**o
            * (arb(3) / 4) ** i
            * (arb(1) / 2) ** j
            * (arb(5) / 16) ** l
        )
        full *= sum(v * circ(c) for c, v in vals.items()) / scale
        if tag == "theta":
            extra = sum(v * (1 + 2 * T[a] + 2 * T[b] + 7 * T[a + b]) for a, b, v in pair) / (
                scale * E
            )
            full = full.min(extra)
        if tag == "adjoint":
            full = full.min(arb(9))
        old = fixed(n, i, j, l, q, r, s)
        selected = old
        for start in (13, 20):
            selected = selected.min(fixed(n, i, j, l, *key[start : start + 7]))
        y = selected * full
        if tag == "leaf":
            rate = arb(16) / 3 * D**2 if n == 8 else arb(4) / 3 * D * C[n - 4]
            y = y.min(old * rate)
        if tag == "bridge":
            if s == 2:
                rate = arb(16) / 3 * D**2
            elif s == 1:
                rate = arb(4) / 3 * D * C[n - 2 * i - 4]
            else:
                rate = arb(16) / 3
            y = y.min(old * rate)
        if tag == "chain" and not mixed:
            rate = arb(16) / 9 * (C[4] * D**2 if n == 12 else C[4] * D + 3 * D**2 * C[6])
            y = y.min(old * rate)
        return dil.up(y * V, UNIT)

    return price


def evaluate(bits, rows, max_n):
    params, c = setup(bits)
    prices = [pricing(x, c) for x in params.values()]
    result = Counter()
    vect = Counter()
    for key, vals in rows.items():
        n, z = key[:2]
        if n == 8 or key[11]:
            continue
        info = parse(key, vals)
        a = info[0]
        result[n, z, a] += min(fn(key, vals, *info) for fn in prices)
        vect[n, z, a] += info[2]
    by = Counter()
    for (n, z, a), v in result.items():
        by[n, int(z != 0)] += v
    old = record("branch_trace")["total_e12"]
    for n in range(max_n + 2, 19, 2):
        for z in (0, 1):
            by[n, z] += old[str((n, z))] * (UNIT // 10**12)
    rho = arb("1.080704") / arb(".967086")
    cap = [dil.up(rho * sum(x for (_, b), x in by.items() if z == b) / UNIT, 10**12) for z in (0, 1)]
    assert all(q.denominator == 1 for q in vect.values())
    return dict(
        table_e15={str(k): [int(vect[k]), v] for k, v in sorted(result.items())},
        by_length_e15={str(k): v for k, v in sorted(by.items())},
        dressed_e12=cap,
    )


def check(lines, n):
    rows, meta = census(lines, n)
    print(meta, flush=True)
    x = evaluate(160, rows, n)
    print(x["by_length_e15"], x["dressed_e12"], flush=True)
    assert x == evaluate(256, rows, n)
    x["census"] = meta
    return x


if __name__ == "__main__":
    parser = argparse.ArgumentParser()
    parser.add_argument("--write", action="store_true")
    args = parser.parse_args()
    x = check(run_cpp(LIMIT).splitlines(), LIMIT)
    if args.write:
        DATA.write_text(json.dumps(x, sort_keys=True, indent=2) + "\n")
    assert x == json.loads(DATA.read_text())
