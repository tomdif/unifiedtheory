"""All branching and multiply occupied connected spatial supports through degree 18."""

import argparse, json, subprocess
from pathlib import Path
from collections import Counter, defaultdict
from tempfile import TemporaryDirectory
from math import prod, factorial
from fractions import Fraction
from flint import arb
from functools import lru_cache
import wilson_link_dilation as dil
from wilson_eigenvalue_budget import record

SRC = Path(__file__).resolve().with_suffix(".cpp")
OUT = SRC.parents[1] / "data/wilson_branch_trace.json"
if not __debug__:
    raise RuntimeError("Assertions required")


def run_cpp(n):
    with TemporaryDirectory() as tmp:
        exe = Path(tmp) / "census"
        subprocess.run(
            [
                "c++",
                "-std=c++17",
                "-O3",
                "-Wall",
                "-Wextra",
                "-Werror",
                "-ftrapv",
                "-fsanitize=undefined",
                "-fno-sanitize-recover=all",
                str(SRC),
                "-o",
                str(exe),
            ],
            check=True,
        )
        return subprocess.check_output([str(exe), str(n)], text=True)


def sum_data(lines):
    # For each class, sum routings by sizes. All classes have the same E within a bin.
    hist = defaultdict(Counter)
    for line in lines:
        *key, code, y = map(int, line.split())
        n, z, q, r, s, i, j, l, k, m, o, p, E = key
        assert 8 <= n <= 18 and n % 2 == 0 and 2 <= 2 * k + 3 * m + 4 * o <= n and E > 0 and y > 0
        assert 0 <= z <= 3 and n >= 6 * z and 2 * q + 3 * r + 4 * s <= 4 * (n - i - 2 * j - 3 * l)
        c = []
        while code:
            c.append(code % 32 - 1)
            code //= 32
        assert 1 <= len(c) <= n // 4 and all(x >= 0 for x in c)
        assert sum(c) == n - 2 * i - 3 * j - 4 * l
        hist[tuple(key)][tuple(reversed(c))] += y
    data = {}
    root = Counter()
    pairs = Counter()
    families = Counter()
    for key, vals in hist.items():
        n, z, q, r, s, i, j, l, k, m, o, p, E = key
        d = Fraction(216 * 2**i * 6**j * 24**l, 2 * (2 * k + 3 * m + 4 * o) * E)
        v = sum(y for c, y in vals.items() if len(c) == 1)
        count = v * d / E
        assert count.denominator == 1 and count > 0
        assert v % E == 0
        root[n] += v // E
        if p:
            assert n == 12 and not i + j + l + m + o and k in [1, 2]
            pairs[k] += vals[6, 6] * d
        if n == 8:
            families[k, i] += count
        for y in vals.values():
            assert (y * d).denominator == 1
        data[key] = (int(count), {c: int(y * d) for c, y in vals.items()})
    assert families == {(1, 0): 6480, (2, 1): 3888, (4, 4): 648}
    assert pairs == {1: 592920, 2: 70632}
    return data, dict(
        root=dict(root),
        families={str(x): int(v) for x, v in families.items()},
        pairs={str(k): int(v) for k, v in pairs.items()},
        bins=len(data),
        terms=sum(len(v) for n, v in data.values()),
    )


def upper(x):
    return dil.up(x, 10**12)


def parameters(n, row):
    b, u = dil.b, dil.u
    l = 1 + arb(n) / 1000
    q, _ = dil.costs(l, n)
    W0, f, g, h = [arb(v) / 10**6 for v in row["majorant_e6"]]
    a, b2 = zip(*row["simple_e9"])
    factors = [f ** (arb(i) / 2) for i in range(5)]
    W = arb(max(upper(W0), max(upper(arb(x) / 10**9 / v) for x, v in zip(a, factors)))) / 10**12
    t = arb(max(upper(arb(y) / 10**9 / v / W) for y, v in zip(b2, factors))) / 10**12
    assert 0 < t < 1 and W >= W0
    for x, y, v in zip(a, b2, factors):
        assert arb(x) / 10**9 < W * v and arb(y) / 10**9 < t * W * v
    # Charge an arbitrary radial harmonic with a single electric traversal.
    D2 = dil.adjoint(l)
    x, r = dil.high(l)
    axis = (
        arb(
            max(
                upper(u * (q[4] + 8 * q[0] + i * (q[1] - 2 * q[0])).exp() / v / W)
                for i, v in enumerate(factors)
            )
        )
        / 10**12
    )

    def rel(j):
        return axis * (D2 if j == 2 else x * r**j)

    mu = [arb(1)] + [rel(j) * u ** (j - 1) / W ** (j - 1) for j in range(2, 5)]

    # Traceless square. At j=1 use the fundamental envelope at price 1.
    def amp(j):
        return (j + 1) * (arb(j * (j + 2)) / 12).sqrt() * (dil.c(j - 1, b) - dil.c(j + 1, b))

    a1 = amp(1)
    assert a1 < 1 and x > 0 and 0 < r < 1
    assert axis < 5 and rel(14) < 1
    tail = 2 * 15**2 * (b / 2) ** 13 / factorial(14)
    assert (arb(16) / 15) ** 2 * (b / 2) / 15 < arb(".5")
    s = a1 + sum(amp(j) * rel(j) ** 2 for j in range(2, 14)) + tail
    leaf = s * s * (-8 * q[0]).exp() / h / (1 + 4 * u**6)
    assert 0 < leaf < 1
    raw = [dil.c(j, b) / u**j * mu[j - 1] for j in range(2, 5)]
    return [W, f, g, h, t, leaf, *raw]


def cost(A):
    W, f, g, h, t, D, R2, R3, R4 = A
    C = [1 + 3 * t**x for x in range(19)]

    @lru_cache(None)
    def circ(c):
        return prod(C[x] for x in c)

    powers = [[x**i for i in range(37)] for x in (W, f, g, h, R2, R3, R4)]

    def price(key, count, vals):
        n, z, q, r, s, i, j, l, k, m, o, p, E = key
        # Whole-space cost from the pairing bound, also valid for a subspace.
        base = prod(a0[x] for a0, x in zip(powers, (n, q, r, s, i, j, l)))
        mult = (
            arb(2) ** (k + o)
            / 3 ** (k + m)
            / 15**o
            * (arb(3) / 4) ** i
            * (arb(4) / 8) ** j
            * (arb(5) / 16) ** l
        )
        # m=4 contributes 2/15. The labelled pairing totals already count all strands.
        full = mult * sum(v * circ(c) for c, v in vals.items())
        special = None
        name = "general"
        if k == 1 and not m + o + i + j + l and s:
            assert s == 1 and E == 2 and vals[4, n - 4] == count
            name = "two"
            special = arb(4) / 3 * C[n - 4] * D
        elif k == 2 and not m + o + i + j + l and E == 4 and n in (12, 14):
            name = "chain"
            assert s == (3 if n == 12 else 2)
            if n == 12:
                assert vals[4, 4, 4] == count
                special = arb(16) / 9 * C[4] * D**2
            else:
                assert vals[4, 4, 6] == count
                # One or both outer squares. The two-square replacement
                # times a hexagon is also charged if that term is needed.
                special = arb(16) / 9 * (C[4] * D + 3 * C[6] * D**2)
        elif k == 2 and i == 1 and not m + o + j + l:
            assert E in (2, 4)
            if E == 4:
                name = "bridge"
                if s == 2:
                    assert n == 10
                    special = arb(16) / 3 * D**2
                elif s == 1:
                    special = arb(4) / 3 * C[n - 6] * D
                else:
                    assert s == 0
                    special = arb(16) / 3
            else:
                name = "theta"
                assert s <= 1
                # Two disjoint routes between the endpoints of the doubled bond.
                # If s=1 the short route has three edges. Otherwise take the
                # worst split using the longer direction and an upper bound.
                a = 3 if s else 5
                assert n - 2 >= 2 * a
                special = 1 + 2 * t**a + 2 * t ** (n - 2 - a) + 7 * t ** (n - 2)
        elif i + j + l == 0:
            name = "fundamental"
        plain = upper(base * full)
        if special is not None:
            return name, min(plain, upper(base * count * special)), plain
        return name, plain, plain

    return price


def run(bits, data):
    dil.setup(bits)
    pars = {int(n): parameters(int(n), row) for n, row in record("link_dilation")["rows"].items()}
    rules = [cost(p) for p in pars.values()]
    gross = Counter()
    amount = Counter()
    total = Counter()
    counts = Counter()
    counts8 = Counter()
    record_cost = {}
    for key, (nc, vals) in data.items():
        n, z = key[:2]
        all66 = key[11]
        if n == 8 or all66:
            counts8[n, z] += nc
            continue
        results = [f(key, nc, vals) for f in rules]
        tag = (n, z, results[0][0])
        assert all(r[0] == tag[-1] for r in results)
        counts[tag] += nc
        amount[tag] += min(x[1] for x in results)
        gross[n, z] += min(x[2] for x in results)
    for tag in sorted(counts):
        total[tag[0], int(tag[1] > 0)] += amount[tag]
        record_cost[str(tag)] = [counts[tag], amount[tag]]
    rho = arb("1.080704") / arb(".967086")
    fees = [sum(v for (n, z), v in total.items() if z == k) for k in [0, 1]]
    return dict(
        parameters_e12={n: list(map(upper, a)) for n, a in pars.items()},
        omitted_counts={str(x): v for x, v in sorted(counts8.items())},
        breakdown_e12=record_cost,
        gross_e12={str(x): v for x, v in sorted(gross.items())},
        total_e12={str(x): v for x, v in sorted(total.items())},
        fees_e12=fees,
        dressed_e12=[upper(rho * v / 10**12) for v in fees],
    )


def replay(lines):
    data, m = sum_data(lines)
    print(m, flush=True)
    out = run(160, data)
    assert out == run(256, data)
    out.update(census=m)
    print(out["total_e12"], out["dressed_e12"], flush=True)
    return json.dumps(out, sort_keys=True, indent=2) + "\n"


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("--write", action="store_true")
    args = parser.parse_args()
    dump = replay(run_cpp(18).splitlines())
    if args.write:
        OUT.write_text(dump)
    assert dump == OUT.read_text()


if __name__ == "__main__":
    main()
