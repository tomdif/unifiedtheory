"""Spatial six-link pairs on the six-cube. The normalization is relative to lambda."""

from itertools import product
from math import prod
from collections import Counter
from functools import lru_cache
import json
from pathlib import Path
from flint import arb
import wilson_loop_orbits as a
import wilson_marked_faces as m
from wilson_eigenvalue_budget import record

if not __debug__:
    raise RuntimeError("Use assertions.")
OUT = Path(__file__).resolve().parents[1] / "data/wilson_six_pairs.json"
NAMES = "PBSW"
F = [tuple(p for p in a.FACES if e in p) for e in range(648)]


def vertices(g):
    return m.union(m.VERT[e] for e in g)


def signature(loops, active):
    faces = Counter(p for e in active for p in F[e])
    ds = {e: sum(faces[p] == 2 for p in F[e]) for e in active}

    def deg(L):
        d = Counter(ds[e] for e in L if e in active)
        return tuple(d[i] for i in range(5))

    return (
        tuple(sorted(deg(L) for L in loops)),
        sum(t == 3 for t in faces.values()),
        sum(t == 4 for t in faces.values()),
    )


def families():
    words = sorted({a.canonical(w) for w in a.simple(6)}) + [(1,) * 6]
    assert len(words) == 4
    groups = [sorted(a.columns(w), key=lambda g: sorted(g)) for w in words]
    assert list(map(len, groups)) == [1296, 2592, 864, 108]
    assert len(set().union(*groups)) == 4860
    assert all(len(g) == len(vertices(g)) == 6 for group in groups for g in group)
    mult = Counter(e for group in groups for g in group for e in g)
    assert set(mult.values()) == {45}
    return groups


def circuits(L):
    incident = {}
    for e in sorted(L):
        for x in m.VERT[e]:
            incident.setdefault(x, []).append(e)

    def match(u):
        if len(u) == 2:
            return [[tuple(u)]]
        assert len(u) == 4
        return [[(u[0], u[i]), tuple(u[j] for j in range(1, 4) if j != i)] for i in (1, 2, 3)]

    for choices in product(*(match(u) for u in incident.values())):
        graph = {e: set() for e in L}
        for pairs in choices:
            for e, f in pairs:
                graph[e].add(f)
                graph[f].add(e)
        assert all(len(s) == 2 for s in graph.values())
        words = []
        rem = set(L)
        while rem:
            group = set()
            layer = {min(rem)}
            while layer:
                group.update(layer)
                layer = set().union(*(graph[j] for j in layer)) - group
            rem -= group
            words.append(frozenset(group))
        assert all(len(g) >= 4 for g in words)
        yield tuple(words)


def axis(L):
    a0 = {e % 3 for e in L}
    return next(iter(a0)) if len(a0) == 1 else None


def census(groups):
    hist = Counter()
    counts = Counter()
    near = Counter()
    for i, X in enumerate(groups):
        r = X[0]
        V = vertices(r)
        C = m.union(a.NEAR[e] for e in r)
        for j, Y in enumerate(groups[i:], i):
            g = NAMES[i] + NAMES[j]
            factor = len(X) // (1 + (i == j))
            for s in Y:
                if r & s:
                    continue
                h = len(V & vertices(s))
                flux = (i != 3) + (j != 3) if i == 3 or j == 3 else 0
                if i == j == 3 and axis(r) != axis(s):
                    flux = 2
                counts[(g, h)] += factor
                contact = int(bool(s & C))
                near[(g, h, contact, flux)] += factor
                A = r | s
                terms = (
                    Counter(signature(loop, A) for loop in circuits(A))
                    if h
                    else Counter({signature([r, s], A): 1})
                )
                assert sum(terms.values()) == 3**h
                sig = tuple(sorted(terms.items()))
                hist[g, h, contact, flux, sig] += factor
    return hist, counts, near


def setup(bits):
    global ROWS
    m.setup(bits)
    ROWS = {}
    for key, r in record("link_dilation")["rows"].items():
        x = tuple(tuple(arb(v) / 10**9 for v in row) for row in r["simple_e9"])
        ROWS[int(key)] = (x, *[arb(v) / 10**6 for v in r["majorant_e6"][2:]])
    cost1.cache_clear()


@lru_cache(None)
def cost1(deg, key):
    d = ROWS[key][0]
    return prod(d[i][0] ** n for i, n in enumerate(deg)) + 3 * prod(
        d[i][1] ** n for i, n in enumerate(deg)
    )


def cost(sig, key):
    ds, j, k = sig
    return ROWS[key][1] ** j * ROWS[key][2] ** k * prod(cost1(d, key) for d in ds)


def estimate(hist):
    by = Counter()
    stat = Counter()
    for (name, h, j, flux, sigs), n in hist.items():
        b = m.rho * (arb(2) / 3) ** h
        x = min(a.up(b * sum(c * cost(sig, key) for sig, c in sigs), 10**20) for key in ROWS)
        by[name, h] += x * n
        stat[flux, h, j] += x * n
    return by, stat


def mark_data(groups):
    shapes = []
    for C in groups[:3]:
        X = C[0]
        rates = Counter()
        for f in a.FACES:
            if f & X:
                continue
            Y = X - m.union(a.NEAR[i] for i in f)
            sig = signature([X], Y)
            assert not sig[2]
            rates[6 - len(Y), sig] += 1
        shapes.append(rates)
    return shapes


def marks(groups, terms):
    tab = record("loop_orbits")["marked_e9"]
    result = []
    for k in ROWS:
        phi = []
        for C, row in zip(groups, terms):
            phi.append(len(C) * sum(n * m.u**j * cost(sig, k) for (j, sig), n in row.items()))
        fee = max(tab[str(k) + "_" + str(i)][4] for i in (2, 3))
        result.append([a.up(m.rho * sum(phi) ** 2 * fee / (2 * 648 * 10**9), 10**10), k])
    return result


def bits(g):
    b = 0
    for e in g:
        b |= a.INC[e]
    return b


@lru_cache(None)
def profile(g):
    s = t = u = v = 0
    for e in g:
        y = a.INC[e]
        v |= y & u
        u |= y & t
        t |= y & s
        s |= y
    return len(g), bin(t ^ u).count("1"), bin(u ^ v).count("1"), bin(v).count("1")


def diff(A, B):
    return tuple(x - y for x, y in zip(A, B))


def magnetic_geometry(groups):
    # For two separated polygons R,S in the row, L can touch both.
    G = groups[:3]
    polys = [L for g in G for L in g]
    types = [i for i, g in enumerate(G) for L in g]
    P = [profile(g[0]) for g in G]
    assert all(profile(L) == P[t] for L, t in zip(polys, types))
    Q = [bits(L) for L in polys]
    one = {}
    two = {}
    conflicts = {}
    joint = {}
    zero = (0,) * 4
    for i, g in enumerate(G):
        R = g[0]
        touched = [l for l, v in enumerate(Q) if v & bits(R)]
        delta = {}
        for l in touched:
            delta[l] = diff(diff(profile(R ^ polys[l]), P[i]), P[types[l]])
        one[i] = Counter((types[l], delta.get(l, zero)) for l in range(len(polys)))
        conflicts[i] = Counter(types[l] for l in touched)
        joint[i] = Counter(
            (types[l], delta[l], types[y], delta[y]) for l in touched for y in touched if Q[l] & Q[y]
        )
        for j, S in enumerate(polys):
            t = types[j]
            if t < i or Q[j] & bits(R):
                continue
            local = Counter()
            for l in touched:
                if Q[l] & Q[j] and delta[l] != zero:
                    b = diff(diff(profile.__wrapped__(S ^ polys[l]), P[t]), P[types[l]])
                    if b != zero:
                        local[types[l], delta[l], b] += 1
            two.setdefault((i, t), Counter())[tuple(sorted(local.items()))] += 1
    return P, one, two, conflicts, joint


def mag(groups, geometry, k=45, mult=(100, 100, 108)):
    pr = [arb(y) / 10**8 for y in record("loop_orbits")["schur"]["prices_e8"][str(k)]]
    P, one, two, conflicts, joint = geometry

    @lru_cache(None)
    def score(z):
        return prod(b**p for b, p in zip(pr, z))

    weight = [
        r * score(p) ** 2 / m.cc ** (4 * p[0] - p[1] - 2 * p[2] - 3 * p[3]) for p, r in zip(P, mult)
    ]

    @lru_cache(None)
    def single(i):
        return sum(n * weight[l] * score(b) for (l, b), n in one[i].items())

    base = sum(len(g) * w for g, w in zip(groups, weight))
    for h in one.values():
        assert all(b == (0, 0, 0, 0) or score(b) > 1 for _, b in h)
    forbidden = [sum(n * weight[l] for l, n in conflicts[i].items()) for i in range(3)]
    full = sum(len(G) * w * y for G, w, y in zip(groups, weight, forbidden))

    def central(i):
        linear = sum(n * weight[l] * (score(b) - 1) * forbidden[l] for (l, b), n in one[i].items())
        quad = sum(
            n * weight[l] * weight[y] * (score(b) - 1) * (score(d) - 1)
            for (l, b, y, d), n in joint[i].items()
        )
        return 2 * linear + quad

    @lru_cache(None)
    def cross(l, b, d):
        return weight[l] * (score(b) - 1) * (score(d) - 1)

    result = {}
    assert base > max(forbidden) > 0
    for (i, j), hist in sorted(two.items()):
        ref = single(i) + single(j) - base
        u = max(a.up(ref + sum(n * cross(*z) for z, n in pattern), 10**8) for pattern in hist)
        V = arb(u) / 10**8
        # x=w+delta_R+delta_S+delta_RS. Keep all terms against w and the
        # two terms of the form delta_R times delta_R on forbidden pairs.
        assert V > base
        y = (
            8
            * m.u**12
            / arb(".97796") ** 2
            / (mult[i] * mult[j])
            * (V**2 - full - central(i) - central(j) - 2 * min(forbidden) * (V - ref))
        )
        result[NAMES[i] + NAMES[j]] = [sum(hist.values()), u, a.up(y, 10**10)]
    return result


def cubic():
    v = record("marked_faces")["cubic"]
    p, q, r, t, h = [arb(s) for s in (".011025", ".000507", ".02348", ".04410", ".16888")]
    D = [arb(x) / 10**10 for x in record("eigenvalue_budget")["caps"]]
    G = [arb(y) / 10**10 for y in v["gains_e10"]]

    def price(i):
        return p * i * 2 ** (i - 1)

    # This uses the already verified monotonicity for all the square slopes.
    assert 0 < q < r < t < h
    assert q * G[0] < price(1) and price(1) < r * (G[0] - arb("1e-10"))
    assert r * G[1] < price(2) and price(2) < t * (G[1] - arb("1e-10"))
    assert t * G[2] < price(3)
    last = arb(".24")
    assert price(5) < last * (G[4] - arb("1e-10")) and last * G[5] < price(6)
    moves = [(G[i] * D[i], price(i + 1) * D[i]) for i in range(5)]
    for i, b, c in ((0, ".022504", q), (2, ".03215", r), (4, ".00935", t)):
        moves.insert(i, (arb(b), c * arb(b)))
    X = Y = arb(0)
    H = arb(".31858")
    assert H**4 > arb(".01030") and H ** 3 < h * H
    pts = []
    for x, y in moves + [(None, None)]:
        if x is None:
            assert X < H
            Y += last * (H - X)
            X = H
        else:
            X += x
            Y += y
        assert X**3 < Y and H**3 < Y + h * (H - X), (X, Y, X**3 - Y, H**3 - Y - h * (H - X))
        pts.append([a.up(X, 10**10), -a.up(-Y, 10**10)])
    flux = arb(".004532") / 3 + arb(".000144")
    assert 2 * flux + arb(".000454") + arb(".04") / arb("1.67219") < h
    free = p * arb(".191773") + q * arb(".043084") + (h - q) * arb(".009815")
    free += (
        r * arb(".04667") + (h - r) * arb(".005960") + t * arb(".012044") + (h - t) * arb(".002065")
    )
    free += h * (arb(".00146") + arb(".003352")) + 3 * flux**2
    raw = (arb(".01030") - free) * arb("1.67219") / h - arb(".000876")
    assert raw > arb(".02820"), raw
    return dict(vertices_e10=pts, raw_lower_e10=-a.up(-raw, 10**10))


def calc(bits, groups, data, magnetic, terms):
    setup(bits)
    H, C, Q = data
    assert sum(C.values()) == 11313594
    assert sum(n for (k, _), n in C.items() if "S" in k) == 3665952
    assert max(x for _, x in C) == 2
    by, stat = estimate(H)
    rows = mag(groups, magnetic)
    assert max(v[-1] for v in rows.values()) < 93500000
    pair = sum(n for (key, v, near, flux), n in Q.items() if "W" not in key and not near)
    assert pair == 9450648
    assert pair == sum(
        len(groups[NAMES.index(k[0])]) * x[0] // (1 + (k[0] == k[1])) for k, x in rows.items()
    )
    mark = marks(groups, terms)
    assert min(mark)[0] < 20650000
    assert sum(by.values()) == sum(stat.values())
    assert stat[0, 0, 0] < 12044 * 10**14
    # Separated parallel windings are neutral and need a direct price.
    assert by["WW", 0] + sum(
        n for (f, h, l), n in stat.items() if not f and (h or l)
    ) < 3352 * 10**14
    assert sum(n for (f, h, l), n in stat.items() if f) < 144 * 10**14

    def tab(d):
        return dict(sorted((str(k), v) for k, v in d.items()))

    return dict(
        counts=tab(C),
        contacts=tab(Q),
        trace_e20=tab(by),
        totals_e20=tab(stat),
        schur_e10=rows,
        mark_e10=mark,
        cubic=cubic(),
    )


def main():
    import argparse

    p = argparse.ArgumentParser()
    p.add_argument("--write", action="store_true")
    opt = p.parse_args()
    groups = families()
    inputs = groups, census(groups), magnetic_geometry(groups), mark_data(groups)
    d = calc(160, *inputs)
    assert d == calc(256, *inputs)
    if opt.write:
        OUT.write_text(json.dumps(d, sort_keys=True, indent=2) + "\n")
    assert d == json.loads(OUT.read_text())
    print("160/256 agree", d["totals_e20"], d["cubic"])


if __name__ == "__main__":
    main()
