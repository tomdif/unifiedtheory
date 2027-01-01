"""Vertex-disjoint products of branching components with other components."""

from collections import Counter, defaultdict
from fractions import Fraction
from functools import lru_cache
from itertools import combinations_with_replacement, product
from pathlib import Path
import json, argparse
from flint import arb
import wilson_edge_removals as rem
import wilson_polygon_insertions as pol
from wilson_polygon_insertions import upper, div, RHO, SCALE, SMOOTH, KEYS
from wilson_eigenvalue_budget import record

if not __debug__:
    raise RuntimeError("Use python without -O")

OUT = Path(__file__).resolve().parents[1] / "data/wilson_branch_products.json"


def collect(bits, rows):
    pars, cs = rem.setup(bits)
    result = {k: Counter() for k in KEYS}
    rules = {k: rem.pricing(pars[k], cs, True) for k in KEYS}
    for key, vals in rows.items():
        n, z, q, r, h, i, j, l, a, b, c, p, E = key[:13]
        s = n - a - 2 * b - 3 * c
        J = 4 * (n - i - 2 * j - 3 * l) - 2 * q - 3 * r - 4 * h
        assert 4 <= s <= n and 0 <= J <= 4 * s
        info = rem.parse(key, vals)
        k0 = (s, J, int(z > 0), 1)
        for k, fn in rules.items():
            y = fn(key, vals, *info)
            result[k][k0] += y
    return result


def insertions(walks, branches):
    d = {}
    for k in KEYS + [SMOOTH]:
        d[k] = {key: y * (SCALE // rem.UNIT) for key, y in branches[abs(k)].items()}
        for (s, j, z), x in pol.short_bins(walks, k).items():
            d[k][s, j, z, 0] = x
    return d


def secant(k):
    # The branching factor includes the 1e-12 upward rounding of f.
    f0 = record("branch_trace")["parameters_e12"][str(abs(k))][1]
    f = max(f0, 10**6 * pol.factor(k))
    U = 10**12
    assert f > U
    slope = [0] + [div(SCALE * (f**j - U**j), j * U**j) for j in range(1, 73)]

    @lru_cache(None)
    def fn(s, J, j):
        return div((216 - s) * 12 * SCALE + J * j * slope[min(J, j)], 2592)

    return fn


def pairs(bins):
    sums = Counter()
    items = sorted(bins[20])
    a = {v: [bins[k][v] for k in KEYS] for v in items}
    coeff = [secant(k) for k in KEYS]
    for u, v in combinations_with_replacement(items, 2):
        m, j, r, c = u
        n, J, z, b = v
        if not b + c:
            continue
        w = min(x * y * func(n, J, j) for x, y, func in zip(a[u], a[v], coeff))
        sums[b + c, r + z] += div(w, (1 + int(u == v)) * SCALE**2)
    return sums


def collections(k, d):
    # Largest vertex count first. Equal size insertions are counted in all orders.
    ins = secant(k)
    groups = defaultdict(list)
    for (n, j, z, c), x in d.items():
        groups[n].append((j, z, c, x))

    @lru_cache(None)
    def costs(s, n):
        val = Counter()
        for j, z, c, x in groups[n]:
            val[z, c] += x * ins(s, 4 * s, j)
        return tuple((z, c, div(v, SCALE)) for (z, c), v in val.items())

    tot = Counter({(0, 0, 0, 0): SCALE})
    for n in sorted(groups, reverse=True):
        layer = tot.copy()
        for i in range(1, 216 // n + 1):
            new = Counter()
            for (s, t, r, b), x in layer.items():
                if s + n > 216:
                    continue
                for z, c, w in costs(s, n):
                    new[s + n, t + 1, min(2, r + z), max(b, c)] += div(x * w, i * SCALE)
            if not new:
                break
            tot.update(new)
            layer = new
    return tot


def all_costs(hist, branches):
    d = insertions(hist, branches)
    pr = pairs(d)
    high = Counter()
    low = Counter()
    tiers = [25, 30, 35, 40, 45, SMOOTH]
    vals = {k: collections(k, d[k]) for k in tiers}
    for state, x in vals[SMOOTH].items():
        s, t, z, b = state
        if not b:
            continue
        low[z] += x
        if t >= 3:
            high[z] += min(vals[k][state] for k in tiers)
    tail = record("chord_walks")["tail_e12"]
    p = Fraction(tail["6"], 10**12) / RHO
    q = Fraction(tail["12"], 10**12) / RHO
    a = Fraction(low[0], SCALE)
    b = Fraction(low[1] + low[2], SCALE)
    assert 0 < q < p < 1
    many = (a + b) * p * p / (2 - p)
    lng = [RHO * (a * q + b * p + many), RHO * ((a + b) * p + many), RHO * ((a + b) * p + many)]
    grid = []
    for m in [1, 2]:
        grid.append([pr[m, z] for z in range(3)])
    grid.append([high[z] for z in range(3)])
    table = [[upper(RHO * Fraction(x, SCALE)) for x in row] for row in grid]
    cap = []
    for i, ids in enumerate(((0, 2), (1, 2), (0, 1, 2))):
        x = sum(v[z] for v in grid for z in ids)
        cap.append(upper(RHO * Fraction(x, SCALE) + lng[i]))
    return dict(
        rows_e12=table,
        short_smooth_e12=[upper(Fraction(low[z], SCALE)) for z in range(3)],
        long_e12=list(map(upper, lng)),
        dressed_e12=cap,
        bin_count=len(d[20]),
    )


def merge(short, full):
    # No additional link selection at n=18. A short input with
    # the same coarse records is also accepted for that last row.
    yield from short
    for line in full:
        a = list(map(int, line.split()))
        if a[0] == 18:
            yield " ".join(map(str, a[:14] + 2 * (a[2:5] + [0] * 4) + a[-1:]))


def budget():
    q = Fraction
    x, y = q(".003045") / 3, q(".005392")
    p, j, k, t, m = map(q, (".000549", ".006569", ".002349", ".011239", ".12831"))
    cost = p * q(".191773") + j * q(".034859") + (m - j) * q(".007890")
    cost += k * q(".04667") + (m - k) * q(".005960") + t * q(".012044") + (m - t) * q(".002065")
    cost += m * sum(map(q, (".00146", ".003352", ".007614", ".020470", ".007968", ".013400")))
    cost += 3 * x * x + 2 * x * y + y * y
    left = (q(".01030") - cost) * q("1.67219") / m - q(".000876")
    assert left > q(".00905") > q(".00541") * q("1.67219")
    assert 2 * (x + y) + q(".000454") + q(".010") / q("1.67219") < m
    return left.numerator * 10**12 // left.denominator


def run(short, full, walks):
    hist, _ = pol.walks.parse(walks)
    assert pol.walks.replay(walks) == record("chord_walks")
    rows, meta = rem.census(merge(short, full), 18)
    x = collect(160, rows)
    assert x == collect(256, rows)
    ans = all_costs(hist, x)
    ans["origins"] = meta
    ans["components_e15"] = {
        str(k): [sum(v for u, v in b.items() if u[2] == z) for z in range(2)] for k, b in x.items()
    }
    ans["raw_lower_e12"] = budget()
    a, b, c = ans["dressed_e12"]
    assert a < 13400000000 and b < 908000000 and c < 14257000000
    return ans


if __name__ == "__main__":
    p = argparse.ArgumentParser()
    p.add_argument("--write", action="store_true")
    opt = p.parse_args()
    out = run(rem.run_cpp(16).splitlines(), rem.br.run_cpp(18).splitlines(), pol.walks.execute())
    if opt.write:
        OUT.write_text(json.dumps(out, sort_keys=True, indent=2) + "\n")
    assert out == json.loads(OUT.read_text())
    print(out)
