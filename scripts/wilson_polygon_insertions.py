"""Vertex-disjoint polygon collections with explicit contact costs on the six-torus."""

from collections import Counter
from fractions import Fraction
from functools import lru_cache
from itertools import combinations_with_replacement
from math import prod
from pathlib import Path
import argparse
import json
import wilson_chord_walks as walks
import wilson_six_pairs as pairs
import wilson_loop_orbits as orbits
from wilson_eigenvalue_budget import record

if not __debug__:
    raise RuntimeError("Use assertions.")

OUT = Path(__file__).resolve().parents[1] / "data/wilson_polygon_insertions.json"
SCALE = 10**60
RHO = Fraction(1080704, 967086)
ROWS = record("link_dilation")["rows"]
KEYS = sorted(map(int, ROWS))
SMOOTH = -30
LENS = range(6, 20, 2)


def div(n, d):
    assert n >= 0 and d > 0
    return (n + d - 1) // d


def upper(x, unit=10**12):
    return div(x.numerator * unit, x.denominator)


def factor(k):
    if k == SMOOTH:
        return 1122000
    a = ROWS[str(k)]["simple_e9"]
    return max(div(10**6 * y * y, x * x) for u, v in zip(a, a[1:]) for x, y in zip(u, v))


@lru_cache(None)
def price(k, d, h):
    row = ROWS[str(abs(k))]
    n = sum(d)
    c = sum(i * v for i, v in enumerate(d))
    g = row["majorant_e6"][2]
    # For a single isolated cycle the sum c of the contact degrees is even.
    # Joint signatures below may have either parity on one factor.
    if k == SMOOTH:
        assert c % 2 == 0
        v = (129457**n + 3 * 121614**n) * 1122 ** (c // 2)
        den = 10 ** (6 * n + 3 * (c // 2))
    else:
        a = row["simple_e9"]
        v = sum(r * prod(x[j] ** i for x, i in zip(a, d)) for j, r in enumerate([1, 3]))
        den = 10 ** (9 * n)
    return div(v * g**h * SCALE, den * 10 ** (6 * h))


def short_bins(hist, k):
    tab = Counter()
    for (n, r, h, *deg), m in hist.items():
        j = 4 * n - 3 * h - sum(i * x for i, x in enumerate(deg))
        assert j >= 0
        tab[n, j, int(r > 0)] += m * price(k, tuple(deg), h)
    return tab


def eight():
    # Zero displacement or six parallel steps interrupted by a transverse pair.
    words = {orbits.canonical(w) for w in orbits.simple(8)}
    words |= {orbits.canonical((2,) + (1,) * j + (-2,) + (1,) * (6 - j)) for j in range(1, 6)}
    out = []
    seen = set()
    for w in sorted(words):
        L = orbits.columns(w)
        assert not L & seen
        seen.update(L)
        wind = any(sum((i == a) - (i == -a) for i in w) for a in (1, 2, 3))
        for g in L:
            v = pairs.vertices(g)
            assert len(v) == 8
            out.append((g, v, int(wind)))
    assert len(out) == 51192 and sum(t for g, v, t in out) == 6480
    return out


def six_eight():
    L = eight()
    sigs = Counter()
    counts = Counter()
    for i, M in enumerate(pairs.families()):
        a = M[0]
        av = pairs.vertices(a)
        occupied = set().union(*(orbits.NEAR[e] for e in a))
        for b, v, wind in L:
            if v & av:
                continue
            flag = wind + (i == 3)
            near = int(bool(occupied & b))
            counts[flag, near] += len(M)
            sigs[flag, near, pairs.signature((a, b), a | b)] += len(M)
    data = Counter()
    for (o, z, (ds, h, h4)), count in sigs.items():
        assert h4 == 0
        x, y = ds
        data[o, z] += count * min(div(price(k, x, h) * price(k, y, 0), SCALE) for k in KEYS)
    return counts, data


def coefficient(k):
    f = factor(k)
    assert f >= 10**6

    @lru_cache(None)
    def slope(j):
        return div((f**j - 10 ** (6 * j)) * SCALE, j * 10 ** (6 * j)) if j else 0

    def coeff(s, J, j):
        return div((216 - s) * 12 * SCALE + J * j * slope(min(J, j)), 2592)

    return coeff


def build(k, tab):
    coeff = coefficient(k)

    @lru_cache(None)
    def ins(s, n):
        p = [0, 0]
        for (m, j, r), x in tab.items():
            if m == n:
                p[r] += x * coeff(s, 4 * s, j)
        return tuple(div(y, SCALE) for y in p)

    # process lengths from largest to smallest
    tot = Counter({(0, 0, 0): SCALE})
    for n in reversed(LENS):
        layer = tot.copy()
        for i in range(1, 216 // n + 1):
            new = Counter()
            for (s, t, r), value in layer.items():
                if s + n > 216:
                    continue
                for w, p in enumerate(ins(s, n)):
                    new[s + n, t + 1, min(2, r + w)] += div(value * p, i * SCALE)
            if not new:
                break
            tot.update(new)
            layer = new
    return tot


def multi(hist):
    entries = {k: short_bins(hist, k) for k in KEYS + [SMOOTH]}
    ops = {k: build(k, v) for k, v in entries.items() if k in [30, 35, 40, 45, SMOOTH]}
    coeff = {k: coefficient(k) for k in KEYS}
    totals = Counter()
    items = sorted(entries[KEYS[0]])
    for a, b in combinations_with_replacement(items, 2):
        m, j, r = a
        n, J, t = b
        if (m, n) in ((6, 6), (6, 8)):
            continue
        v = min(entries[k][a] * entries[k][b] * coeff[k](n, J, j) for k in KEYS)
        totals[m, n, t + r] += div(v, (1 + int(a == b)) * SCALE**2)
    high = Counter()
    for s, t, r in ops[SMOOTH]:
        if t >= 3:
            high[t, r] += min(ops[k][s, t, r] for k in ops)
    smooth = Counter()
    for (s, t, r), q in ops[SMOOTH].items():
        if t > 0:
            smooth[r] += q
    return totals, high, smooth


def tail(smooth):
    tail = record("chord_walks")["tail_e12"]
    x = Fraction(tail["6"], 10**12) / RHO
    y = Fraction(tail["12"], 10**12) / RHO
    assert 0 < y < x < 1
    a = Fraction(smooth[0], SCALE)
    b = Fraction(smooth[1] + smooth[2], SCALE)
    many = (1 + a + b) * x * x / (2 - x)
    return RHO * (a * y + b * x + many), RHO * ((a + b) * x + many)


def norm(v):
    return upper(RHO * v / SCALE)


def replay(geo):
    hist, res = walks.parse(geo)
    assert 1122 * 5 <= 6 * 1000
    for length in (6, 12):
        for n in range(20, 217, 2):
            a, b = 1000 * res[length, 0, n], 1122 * res[length, 2, n]
            for j in (0, 1):
                for k in range(5):
                    assert 1122 ** (j + k) * ((1 - j) * a + (4 - k) * b) <= 1000 ** (j + k) * (
                        a + 4 * b
                    )
    assert walks.replay(geo) == record("chord_walks")
    P, Q, A = multi(hist)
    counts, E = six_eight()
    t = tail(A)
    data = {}
    for i in range(3):
        a = sum(v for k, v in E.items() if k[-2] == i)
        b = sum(v for k, v in P.items() if k[-1] == i)
        c = sum(v for k, v in Q.items() if k[-1] == i)
        data[i] = list(map(norm, [a, b, c]))
    neutral = sum(data[0] + data[2]) + upper(t[0])
    odd = sum(data[1] + data[2]) + upper(t[1])
    whole = sum(data[0] + data[1] + data[2]) + upper(t[1])
    assert neutral < 7968000000 and odd < 1384000000 and whole < 9220000000

    def table(v, normalize=True):
        return {str(k): norm(x) if normalize else x for k, x in v.items()}

    q = Fraction
    p, j, k, l, m = map(q, (".004811", ".000477", ".014935", ".028394", ".14998"))
    x, y = q(".003045") / 3, q(".00231") + q(".001384")
    cost = p * q(".191773") + j * q(".039705") + (m - j) * q(".009019")
    cost += k * q(".04667") + (m - k) * q(".005960") + l * q(".012044") + (m - l) * q(".002065")
    cost += m * (q(".00146") + q(".003352") + q(".007614") + q(".007968"))
    cost += 3 * x * x + 2 * x * y + y * y
    left = (q(".01030") - cost) * q("1.67219") / m - q(".000876")
    assert left > q(".03070") and 2 * (x + y) + q(".000454") + q(".05") / q("1.67219") < m
    return dict(
        six_eight_counts=table(counts, False),
        six_eight_e12=table(E),
        other_pairs_e12=table(P),
        higher_e12=table(Q),
        smooth_e12=table(A),
        short_e12={str(k): v for k, v in data.items()},
        tail_e12=list(map(upper, t)),
        factor_e6={str(k): factor(k) for k in KEYS},
        limits_e12=[neutral, odd, whole],
    )


if __name__ == "__main__":
    p = argparse.ArgumentParser()
    p.add_argument("--write", action="store_true")
    opt = p.parse_args()
    result = replay(walks.execute())
    if opt.write:
        OUT.write_text(json.dumps(result, indent=2, sort_keys=True) + "\n")
    assert result == json.loads(OUT.read_text())
    print("Integer upper bounds in trillionths", result["limits_e12"])
