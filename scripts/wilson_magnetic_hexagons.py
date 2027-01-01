"""Cubic lift with six-link magnetic rows and a separate dressed trace.
Geometry is integral. The constants and vertices use python-flint at two precisions.
"""

from pathlib import Path
from math import factorial
from collections import Counter
from itertools import product, combinations
from functools import lru_cache
import json, argparse
from flint import arb, ctx
import wilson_two_slice_square as z
from wilson_square_products import a, down
import wilson_magnetic_rows as single
from wilson_eigenvalue_budget import linear, extraction, record

DATA = Path(__file__).resolve().parents[1] / "data" / "wilson_magnetic_hexagons.json"
if not __debug__:
    raise RuntimeError("Assertions required")

L = 6


def shift(x, i, s):
    y = list(x)
    y[i] = (y[i] + s) % 6
    return tuple(y)


def face(x, i, j):
    return frozenset([(x, i), (x, j), (shift(x, i, 1), j), (shift(x, j, 1), i)])


F = [face(x, *v) for x in product(range(6), repeat=3) for v in combinations(range(3), 2)]
E = sorted(set().union(*F))
G = {e: set(p for p in F if e in p) for e in E}


def bent(p, q):
    return int(len({e[1] for e in p | q}) == 3)


pairs = sorted((bent(p, q), p, q) for e in E for p, q in combinations(G[e], 2))


def opts(ys, exclude):
    used = frozenset(ys)
    cset = tuple([tuple(e for e in p - exclude if not any(e in q for q in ys if q != p)) for p in ys])
    collect = set()

    def rec(i, blocked, ks):
        if i == len(ys):
            collect.add(ks)
            return
        free = [e for e in cset[i] if e not in blocked]
        for k in range(0, len(free) + 1):
            for em in combinations(free, k):
                forb = blocked.union(*(p for e in em for p in G[e] - used))
                rec(i + 1, forb, ks + (k,))

    rec(0, exclude, tuple())
    return sorted(
        [
            ks
            for ks in collect
            if not any(kk != ks and all(y >= x for x, y in zip(ks, kk)) for kk in collect)
        ]
    )


def geom():
    out = {}
    for a, p, q in [pairs[0], pairs[-1]]:
        vals = Counter()
        for b, r, s in pairs:
            if {p, q} == {r, s}:
                key = "diag"
            elif {p, q} & {r, s}:
                (shared,) = {p, q} & {r, s}
                x, y = {p, q} ^ {r, s}
                key = tuple(sorted(set(tuple(sorted(o)) for o in opts((x, y), shared))))
                key = ("shared", key)
            else:
                if not any(G[e] & G[f] for e in p | q for f in r | s):
                    o = [(3, 3), (3, 1), (2, 2)]
                    ot = [o[0]] if a == 0 else o[1:]
                    ou = [o[0]] if b == 0 else o[1:]
                    key = tuple(sorted(set(tuple(sorted(t + u)) for t in ot for u in ou)))
                else:
                    key = tuple(
                        sorted(set(tuple(sorted(o)) for o in opts((p, q, r, s), frozenset())))
                    )
                key = ("other", key)
            vals[b, key] += 1
        out[a] = vals
    return out


def st(e):
    x, i = e
    return {
        face(shift(x, j, -int(d == -1)), i, j): (
            (x if d == 1 else shift(x, j, -1), j),
            (shift(x, j, d), i),
            (shift(x if d == 1 else shift(x, j, -1), i, 1), j),
        )
        for d in [-1, 1]
        for j in range(3)
        if i != j
    }


@lru_cache(None)
def compatible(e, f):
    return not G[e] & G[f]


def weight(stps):
    opts = []
    for i, u in enumerate(stps):
        opts.append(
            [
                q
                for q in [u[:2], u[1:], u[:1], u[1:2], u[2:]]
                if not any(set(q) & set(r) for k, r in enumerate(stps) if k != i)
            ]
        )
    for count in [4, 3, 2, 1, 0]:
        for gs in product(*opts):
            if sum(len(g) == 2 for g in gs) != count:
                continue
            if all(compatible(e, f) for P, Q in combinations(gs, 2) for e, f in product(P, Q)):
                return count
    return -1


def contact():
    assert len(F) == 648 and len(E) == 648 and len(pairs) == 3888
    assert Counter(b for b, p, q in pairs) == {0: 1296, 1: 2592}
    for e in E:
        assert all({e, *path} == p for p, path in st(e).items())
    mixed = []
    p = F[0]
    for i, j in combinations(p, 2):
        r = [v for k, v in st(i).items() if k != p]
        s = [v for k, v in st(j).items() if k != p]
        c = Counter(weight(x + y) for x in combinations(r, 2) for y in combinations(s, 2))
        assert -1 not in c
        mixed.append(c)
    extra = []
    for b, p, q in [pairs[0], pairs[-1]]:
        o = set(tuple(sorted(k)) for k in opts((p, q), frozenset()))
        assert o == ({(3, 3)} if not b else {(1, 3), (2, 2)})
        cnt = Counter()
        for f in F:
            if (p ^ q) & f:
                continue
            k = sum(not any((p ^ q) & s for s in G[e] - {p, q, f}) for e in f - p - q)
            cnt[k] += 1
        extra.append(cnt)
    assert extra == [{4: 556, 3: 42, 2: 24, 1: 6}, {4: 570, 3: 28, 2: 28, 1: 4}]
    return mixed, extra


def constants(mixed):
    b = z.B
    u = z.char(1)
    w = u**4
    t = 2 * u * w
    B = b + 4 * t
    R, P, N, err = single.local(2 * t)
    g = a(".0119") * B**2
    U = z.char(1, 3 * B)
    assert U < a(".577") and g * (3 + 6 * R) < a(".0486")
    mixed_bound = []
    for counts in mixed:
        h = 9 + 36 * R + 4 * sum(n * (P**k * N ** (4 - k)).sqrt().sqrt() for k, n in counts.items())
        mixed_bound.append(z.up(g * g * h))
    assert max(mixed_bound) <= 24300000
    assert (1 + u) ** 2 < a("1.55")
    # Single-face insertion (U-uI) v(U) times zero or one extra factor.
    f = [0, 0, 0, 0]
    ep = 0
    for q in [arb(0), t]:

        def d(i):
            return (i + 1) * z.char(i) if i >= 0 else arb(0)

        def C(i):
            return (d(i) + q * (d(i - 1) + d(i + 1))) / (i + 1)

        leak = abs(C(1) - u * C(0))

        def norm(j):
            x = (j * C(j - 1) + (j + 2) * C(j + 1) - 2 * u * (j + 1) * C(j)) / 2
            y = (arb(j * (j + 2)) / 12).sqrt() * (C(j - 1) - C(j + 1))
            return (j + 1) * max(abs(x), abs(y))

        # Terms j>=13 come from Wilson labels >=11 after two shifts.
        # Each of the scalar and traceless channels is majorized by
        # 100 times the dimension-weighted original mass for each input label.
        tail = 200 * 12**2 * (b / 2) ** 11 / factorial(12)
        assert tail < a(".00000008")
        lim = leak + sum(norm(i) for i in range(1, 13)) + tail
        ep = max(ep, z.up(leak + err(9) * lim))
        for k in [1, 2, 3]:
            p = sum(norm(i) * (z.char(i, 3 * B) / U) ** k for i in range(1, 13)) + tail
            f[k] = max(f[k], z.up(p))
    # k=0 uses the direct uniform bound for an untouched path.
    sup = (1 + u) * b.exp() * b / (2 * b.bessel_i(1)) * (1 + 2 * t)
    assert sup < a("3.10")
    f[0] = 31000000000
    diag_m = z.char(2, 4 * B) + err(4)
    diag = ((1 + 3 * diag_m**2).sqrt() + 2 * u * (1 + 3 * diag_m - 3 * u**2).sqrt()) ** 2
    phi = (1 + 4 * u**6).sqrt() / (1 - 2 * t)
    diag *= phi**40
    return dict(mixed=mixed_bound, f=f, ep=ep, diag=z.up(diag))


def matrix(tab, values):
    # Apply the averaged fourth moment (or two fourth moments on one deleted face).
    @lru_cache(None)
    def product_bound(ks):
        n = sum(ks)
        t = sum(k >= 2 for k in ks)
        best = 10**12
        for j in range(min(t, 4) + 1):
            i = min(4 - j, n - 2 * j)
            b = (a(".0486") ** i * a(".00243") ** j).sqrt().sqrt() * a(".577") ** (n - i - 2 * j)
            best = min(best, z.up(b))
        return arb(best) / 10**10

    @lru_cache(None)
    def product_cost(ks):
        s = arb(0)
        for mask in product([0, 1], repeat=len(ks)):
            c = product_bound(tuple(k for k, x in zip(ks, mask) if x))
            for k, x in zip(ks, mask):
                c *= arb(values["f"][k] if x else values["ep"]) / 10**10
            s += c
        return z.up(s)

    def entry(key):
        g = values["diag"]
        if key == "diag":
            return g
        m = min(product_cost(ks) for ks in key[1])
        return min(g, (4 * (155 if key[0] == "shared" else 100) * m + 99) // 100)

    return [
        [sum(n * entry(key) for (b, key), n in tab[a0].items() if b == b0) for b0 in (0, 1)]
        for a0 in (0, 1)
    ]


def extra_cost(extra):
    u = z.char(1)
    w = u**4
    b = z.B
    C = 1 + 3 * z.char(2, 4 * b)
    D = a(".0144")
    eps = 3 * (1 + D) ** 2 * w * C / (1 - D) ** 3
    W = a(".00415") + a(".000034") * 18 + a(".000805") * 81 + a(".00345") * 9 + a(".0018")
    W = (W.sqrt().sqrt() + a("1.114") * eps) ** 4
    mass = (2 - 2 * u) * b.exp() * b / (2 * b.bessel_i(1))
    rows = [W.sqrt().sqrt() ** k * mass.sqrt() ** (4 - k) for k in range(1, 5)]
    prices = [
        w / (1 + 4 * u**6) ** 2 * sum(cnt[k] * rows[k - 1] for k in range(1, 5)) for cnt in extra
    ]
    return prices, dict(
        derivative_rows=list(map(z.up, rows)), derivative_price=list(map(z.up, prices))
    )


def spectral_data(m, extra, sig, eps):
    u = z.char(1)
    c = 1 + 4 * u**6
    prices, out = extra_cost(extra)
    fac = [1 + 1 / x + y for x, y in zip(sig, eps)]
    G = [[arb(v) / 10**10 * u**6 / a(".97796") ** 2 * p for v, p in zip(row, fac)] for row in m]
    dstar = (G[0][0] + G[1][1] + ((G[1][1] - G[0][0]) ** 2 + 4 * G[0][1] * G[1][0]).sqrt()) / 2
    weights = [
        1296 * u**6 * a("1.080704") / (a(".967086") * c**2) * n * L**2 * p
        for n, L, p in zip([1, 2], [a(".090177"), a(".195089")], fac)
    ]
    tau = sum(q * x for q, x in zip(prices, weights))
    out.update(
        entries=[[z.up(v) for v in row] for row in G],
        dstar=z.up(dstar),
        trace=z.up(sum(weights)),
        positive_degree_trace=z.up(tau),
    )
    return out


def vertices(G, extra):
    scale = 10**10
    H = a(".31858")
    t = a(".02514")
    if extra:
        p, q, m = map(a, (".00709", ".01421", ".16422"))
    else:
        p, q, m = map(a, (".00616", ".01362", ".16085"))
    f = lambda j: p * j * (1 << (j - 1))
    assert all(f(j) * G[j + 1] < f(j + 1) * G[j] for j in range(1, 648))
    slope = a(".19")
    assert f(5) < slope * G[5] and slope * G[6] < f(6)
    assert f(2) < q * G[2] and f(3) > q * G[3]
    cap = [arb(x) / scale for x in record("eigenvalue_budget")["caps"]]
    moves = [(G[j] * b, f(j) * b) for j, b in enumerate(cap, 1)]
    moves.insert(2, (t, q * t))
    X = Y = arb(0)
    pts = []
    assert H**3 < m * H
    for x, y in moves + [(None, None)]:
        if x is not None:
            X += x
            Y += y
        else:
            Y += slope * (H - X)
            X = H
        assert X**3 < Y and H**3 < Y + m * (H - X)
        pts.append([z.up(X), down(Y)])
    assert H**4 > a(".01030")
    cost = p * a(".191773") + q * a(".037778") + (m - q) * a(".01829")
    cost += m * (a(".00146") + (a(".012988") * 8 / 7 if extra else 0))
    cost += a(".004532") ** 2 / 3
    assert 2 * a(".004532") / 3 + a(".000454") + a(".061") / a("1.67219") < m
    allowance = (a(".01030") - cost) * a("1.67219") / m - a(".000876")
    assert allowance > (a(".0293") if extra else a(".0580"))
    return dict(moves=pts, cost=z.up(cost), allowance_low=down(allowance))


def run(bits, tab, mixed, extra):
    import wilson_two_ears as ears

    ctx.prec = bits
    z.B = a("1.02")
    z.Fields.coeffs.cache_clear()
    v = constants(mixed)
    M = matrix(tab, v)
    assert M[0][1] == 2 * M[1][0]
    sig = [a("1.18"), a("2.56")]
    eps = [a(".011"), a(".013")]
    for x, y in zip(sig, eps):
        extraction(x, y)
    data = spectral_data(M, extra, sig, eps)
    assert data["dstar"] < 251400000 and data["trace"] < 377780000
    assert data["positive_degree_trace"] < 182900000
    assert record("two_ears")["residual"] < 129880000
    assert record("eigenvalue_budget")["all_spin"] + record("eigenvalue_budget")["figure"] < 14600000
    data.update(
        coefficients=v,
        sums=M,
        geometry=[{str(x): n for x, n in row.items()} for row in tab.values()],
        contacts=[dict(x) for x in extra],
        basic=vertices(linear(sig), False),
        octagons=vertices(ears.linear(sig + [arb(7)]), True),
    )
    return data


def main():
    p = argparse.ArgumentParser()
    p.add_argument("--write", action="store_true")
    args = p.parse_args()
    mixed, extra = contact()
    tab = geom()
    assert all(sum(t.values()) == 3888 for t in tab.values())
    r = run(160, tab, mixed, extra)
    assert r == run(256, tab, mixed, extra)
    s = json.dumps(r, indent=2, sort_keys=True) + "\n"
    if args.write:
        DATA.write_text(s)
    else:
        assert DATA.read_text() == s
    print(r["dstar"], r["positive_degree_trace"], r["basic"], r["octagons"])


if __name__ == "__main__":
    main()
