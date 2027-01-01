"""Cubic symmetry and face contacts for the 6- and 8-link comparison."""

from collections import Counter
from functools import lru_cache
from itertools import combinations, permutations, product
from pathlib import Path
import json

if not __debug__:
    raise RuntimeError("Use python without -O")

SITES = list(product(range(6), repeat=3))
RECORD = Path(__file__).resolve().parents[1] / "data/wilson_loop_orbits.json"


def step(x, a):
    return tuple((v + int(abs(a) == i + 1) * (1 if a > 0 else -1)) % 6 for i, v in enumerate(x))


def edge(x, a):
    if a < 0:
        x, a = step(x, a), -a
    return 108 * x[0] + 18 * x[1] + 3 * x[2] + a - 1


def face(x, i, j):
    return frozenset((edge(x, i), edge(x, j), edge(step(x, i), j), edge(step(x, j), i)))


FACES = [face(x, i, j) for x in SITES for i, j in combinations((1, 2, 3), 2)]
INC = [sum(1 << j for j, p in enumerate(FACES) if i in p) for i in range(648)]
assert len(set(FACES)) == 648 and all(bin(m).count("1") == 4 for m in INC)
NEAR = [frozenset().union(*(p for p in FACES if e in p)) for e in range(648)]
assert all(len(v) == 13 for v in NEAR)


def canonical(w):
    # The first occurrence of each axis fixes its sign and new name.
    def order(s):
        z = {}
        v = []
        for a in s:
            if abs(a) not in z:
                z[abs(a)] = (1 if a > 0 else -1) * (len(z) + 1)
            v.append((1 if a > 0 else -1) * z[abs(a)])
        return tuple(v)

    return min(order(s[i:] + s[:i]) for s in (w, w[::-1]) for i in range(len(w)))


def simple(n):
    # A lift with zero displacement. For n=6,8 this is exactly neutrality.
    o = (0, 0, 0)

    def visit(w, S, x, l):
        if len(w) == n:
            if l == o:
                assert x == o
                yield w
            return
        for a in (-3, -2, -1, 1, 2, 3):
            y = step(x, a)
            if y in S and not (y == o and len(w) + 1 == n):
                continue
            p = tuple(v + int(abs(a) == i + 1) * (1 if a > 0 else -1) for i, v in enumerate(l))
            if sum(map(abs, p)) + len(w) + 1 > n:
                continue
            yield from visit(w + (a,), S | {y}, y, p)

    x = (1, 0, 0)
    yield from visit((1,), {o, x}, x, x)


def edges(w, x=(0, 0, 0)):
    s = set()
    for a in w:
        s.add(edge(x, a))
        x = step(x, a)
    assert len(s) == len(w)
    return frozenset(s)


def contact(e):
    c = Counter(len(e & p) for p in FACES if e & p)
    d = Counter(sum(i in p and len(e & p) == 2 for p in FACES) for i in e)
    assert sum(i * d[i] for i in range(5)) == 2 * c[2]
    assert sum(j * n for j, n in c.items()) == 4 * len(e)
    near = frozenset.union(*(NEAR[i] for i in e))
    extra = Counter(len(p - near) for p in FACES if not p & e)
    assert sum(extra.values()) + sum(c.values()) == 648
    return dict(
        faces=[c[i] for i in range(1, 5)],
        degrees=[d[i] for i in range(5)],
        extra=[extra[i] for i in range(5)],
    )


def census():
    rows = []
    for n in (6, 8):
        C = Counter(canonical(w) for w in simple(n))
        assert sum(C.values()) * 648 == (4752 if n == 6 else 44712) * n
        for w, k in sorted(C.items()):
            e = edges(w)
            data = contact(e)
            if n == 6 and data["faces"][2]:
                continue
            assert 648 * k % n == 0
            rows.append(dict(word=list(w), count=648 * k // n, **data))
    assert len(rows) == 12 and rows[0]["count"] == 864
    assert sum(r["count"] for r in rows) == 45576
    return rows


def columns(w):
    origin = set()
    for s in product((-1, 1), repeat=3):
        for p in permutations((1, 2, 3)):
            word = tuple((1 if a > 0 else -1) * s[abs(a) - 1] * p[abs(a) - 1] for a in w)
            origin.add(edges(word))

    def translate(i, x):
        y = ((i // 108 + x[0]) % 6, (i // 18 % 6 + x[1]) % 6, (i // 3 % 6 + x[2]) % 6)
        return edge(y, 1 + i % 3)

    shift = [[translate(i, x) for i in range(648)] for x in SITES]
    return {frozenset(t[i] for i in e) for t in shift for e in origin}


def geom():
    data = census()
    rows = [edges(d["word"]) for d in data]
    contacts = []
    C = set()
    for d in data:
        V = columns(d["word"])
        assert not C & V and len(V) == d["count"]
        C.update(V)
        col = []
        for A in rows:
            hist = Counter()
            for B in V:
                a = b = c = d4 = 0
                for e in A ^ B:
                    i = INC[e]
                    d4 |= c & i
                    c |= b & i
                    b |= a & i
                    a |= i
                info = (len(A ^ B), bin(b ^ c).count("1"), bin(c ^ d4).count("1"), bin(d4).count("1"))
                hist[info] += 1
            col.append(hist)
        contacts.append(col)
    for j, cj in enumerate(contacts):
        for i, ci in enumerate(contacts):
            assert cj[i].keys() == ci[j].keys()
            assert all(data[i]["count"] * x == data[j]["count"] * ci[j][k] for k, x in cj[i].items())
    return data, contacts


from flint import arb, ctx
from wilson_link_dilation import up, c, vmax
import wilson_link_dilation as dil
from math import factorial
import argparse


def setup(bits):
    global b, u, t, w, L, z, s0, r0, cc, beta
    dil.setup(bits)
    b, u = dil.b, dil.u
    t = 2 * u**5
    cc = 1 + 4 * u**6
    w = u**4
    L = dil.L
    z = arb("1.080704") / arb(".967086")
    beta = arb(".0141")
    s0 = b + beta
    r0 = b - 2 * beta
    assert 2 * t < c(1, beta)


def sp_pressure(S):
    # Single-layer pressure with arbitrary fixed face rotations.
    assert b < S < arb("1.6")
    top = S if S < arb("1.16") else arb("1.16")
    err = vmax(1 - r0, S - top) * (1 + 3 * c(2, 4 * S)) / 4
    R = arb(1)
    for _ in range(10):
        x = arb(".0865") + arb(".144") * (top - b) + arb(".0194") * (S / b) ** 2 * (3 + 6 * R)
        R = (x.sqrt() + err) ** 2
    m = arb(".0119") * S**2 * (3 + 6 * R)
    d = [(j + 1) * c(j, S) for j in range(17)]
    den = arb(1)
    assert arb(18) ** 2 / 17**2 * S / 2 / 17 < arb(1) / 2
    num = c(1, S) + 4 * 17**2 * (S / 2) ** 15 / factorial(16)
    for j in range(1, 16):
        g = m * (c(j, 3 * S) / c(1, 3 * S)) ** 4
        den += (j + 1) * g * d[j]
        num += (j + 1) * g * (d[j - 1] + d[j + 1]) / 2
    p = num / den
    for j in range(1, 16):
        assert (d[j - 1] + d[j + 1]) / 2 > p * d[j]
    assert 0 < p < 1
    return p


def magnet_costs(row):
    n = row[0]
    l = 1 + arb(n) / 1000
    # Apply the face formulas at the largest possible active coupling.
    dil.b = s0
    try:
        pairs = [dil.face(l, m, n) for m in range(1, 5)]
    finally:
        dil.b = b
    q = []
    x = s0
    total = arb(0)
    for B, C in pairs:
        assert B > x
        delta = (B - x) / 32
        for i in range(1, 33):
            total += delta * sp_pressure(vmax(b + 2 * beta, x + i * delta))
        x = B
        q.append(total + C)
    env = dil.angular(*row)
    wt = [
        (4 * q[0] + i * (q[1] - 2 * q[0]) / 2).exp() * dil.smooth0(env, i * (b - beta)).sqrt()
        for i in range(5)
    ]
    # W per edge, f per double contact. Endpoints with varying d use a single envelope.
    W = wt[0]
    f = max(up((wt[i] / W) ** (arb(2) / i), 10**8) for i in range(1, 5))
    A = arb(f) / 10**8
    assert all(wt[i] ** 2 < W**2 * A**i for i in range(1, 5))
    return [up(W, 10**8), f, up((q[2] - 3 * q[0]).exp(), 10**8), up((q[3] - 4 * q[0]).exp(), 10**8)]


def schur(data, contacts):
    rows = {r[0]: magnet_costs(r) for r in dil.ENVELOPES}
    prices = [[arb(x) / 10**8 for x in v] for v in rows.values()]

    @lru_cache(None)
    def cross(k):
        def product_price(v):
            p = arb(4)
            for x, i in zip(v, k):
                p *= x**i
            return up(p)

        return min([4 * 10**9] + [product_price(x) for x in prices])

    cost = []
    for i, row in enumerate(data):
        a = []
        for j, d in enumerate(data):
            n = len(row["word"]) + len(d["word"])
            loss = sum(p + q for p, q in zip(row["faces"], d["faces"]))
            pref = u ** len(d["word"]) / arb(".97796") ** 2 / cc ** (arb(loss) / 2)
            assert sum(contacts[j][i].values()) == d["count"]
            y = sum(N * cross(k) for k, N in contacts[j][i].items())
            a.append(up(pref * arb(y) / 10**9, 10**10))
        cost.append(a)
    vec = [1] * len(cost)
    for _ in range(15):
        y = [sum(a * x for a, x in zip(row, vec)) for row in cost]
        vec = [1 + (t * 10**8 // max(y)) for t in y]
    cap = max((sum(a * x for a, x in zip(row, vec)) + v - 1) // v for v, row in zip(vec, cost))
    return dict(prices_e8=rows, matrix_e10=cost, vector=vec, cap_e10=cap)


def raw_face(S, T):
    # No deletion in the pressure interpolation. Estimate E(X-a)^2
    # at the end, by deleting its own unmodified Wilson face.
    a = 2 * u
    A, _, _, R, r = dil.moments(S, T)
    x = 3 * dil.vmax(S, b + dil.e) + T
    d = [(j + 1) * c(j, b) for j in range(19)]
    num = d[2] - 2 * a * d[1] + (1 + a * a)
    den = arb(1)
    for j in range(1, 16):
        g = ((arb(".0119") * A).sqrt().sqrt() * c(j, x) / c(1, x) + 3 * L) ** 4
        uj = d[j + 2] + (2 + a * a) * d[j] - 2 * a * (d[j - 1] + d[j + 1])
        if j >= 2:
            uj += d[j - 2]
        den -= (j + 1) * g * d[j]
        num += (j + 1) * g * abs(uj)
    rem = 2 * 17 * 10 * (b / 2) ** 14 / factorial(14)
    assert 1 + 2 + a**2 + 4 * a + 1 < 10 and (arb(18) / 17) * b / 30 < arb(1) / 2
    assert den > rem
    return (num + rem) / (den - rem)


def weighted_face(S, T):
    e = dil.e
    _, _, _, R, r = dil.moments(S, T)
    D = ((S * S * (4 + 12 * R) + T * T + 8 * S * T * r).sqrt() + 4 * e) ** 2
    M = (dil.V(D).sqrt() + 4 * L) ** 2
    N = ((arb(".0119") * D).sqrt().sqrt() + 4 * L) ** 4
    H = dil.V(T * T * (6 + 30 * r))
    P = R * (c(1, 4 * dil.vmax(S, b + e) + T) + 4 * L) ** 2
    s = 3 + 6 * R
    st = 9 + 36 * R + 24 * ((N * P**3).sqrt().sqrt() + 3 * e) + 12 * ((N * P).sqrt() + 4 * e)
    angle = 6 * (P * H).sqrt() + 3 * (R * M).sqrt() + 9 * e
    W = (595000 + 6800 * s + 80500 * st + 345000 * angle) / 10**8
    C = 1 + 3 * c(2, 4 * b)
    eps = 3 * (1 + e) ** 2 * w * C / (1 - e) ** 3
    mass = (2 - 2 * u) * b.exp() * b / (2 * b.bessel_i(1))
    J = (W.sqrt().sqrt() + arb("1.114") * eps) ** 4
    return [J.sqrt().sqrt() ** i * mass.sqrt() ** (4 - i) for i in range(5)]


def factors(n, m):
    l = 1 + arb(n) / 1000
    Y = dil.face(l, 2, n)[0]
    S = dil.face(l, m, n)[0]
    r = raw_face(S, Y)
    a = weighted_face(S, Y)
    return [min(up(w / cc * r), up(w / cc**2 * x)) for x in a]


def traces(data):
    rows = json.loads(dil.RECORD.read_text())["rows"]
    rates = {(int(n), m): factors(int(n), m) for n in rows for m in (2, 3)}
    info = []
    for row in data:
        assert row["faces"][3] == 0
        m = 3 if row["faces"][2] else 2
        raw = []
        der = []
        for name, p in rows.items():
            n = int(name)
            a = p["simple_e9"]
            x = []
            for j in range(2):
                y = arb(1)
                for i, d in enumerate(row["degrees"]):
                    y *= (arb(a[i][j]) / 10**9) ** d
                x.append(y)
            price = (
                z
                * row["count"]
                * (x[0] + 3 * x[1])
                * (arb(p["majorant_e6"][2]) / 10**6) ** row["faces"][2]
            )
            fee = sum(c * k for c, k in zip(row["extra"], rates[n, m]))
            raw.append((up(price, 10**12), n))
            der.append((up(price * fee / 10**9, 10**12), n))
        info.append([*min(raw), *min(der)])
    return info, rates


def cubic():
    from wilson_eigenvalue_budget import linear, record

    a = arb
    G = linear([a("1.18"), a("2.56")])
    D = [arb(y) / 10**10 for y in record("eigenvalue_budget")["caps"]]
    H = a(".31858")
    p, q, r, m = (a(v) for v in (".01235", ".03802", ".00247", ".1712"))

    def price(j):
        return p * j * 2 ** (j - 1)

    assert all(price(i) * G[i + 1] < price(i + 1) * G[i] for i in range(1, 648))
    assert 0 < r * G[1] < p
    assert price(2) < q * G[2] and q * G[3] < price(3)
    assert 0 < q < m and r < m
    slope = a(".36")
    assert price(5) < slope * G[5] and slope * G[6] < price(6)
    moves = [(D[i - 1] * G[i], D[i - 1] * price(i)) for i in range(1, 6)]
    moves.insert(2, (a(".02514"), q * a(".02514")))
    moves.insert(0, (a(".03215"), r * a(".03215")))
    X = Y = arb(0)
    pts = []
    assert H**3 < m * H and H**4 > a(".01030")
    for x, y in moves + [(None, None)]:
        if x is None:
            Y += slope * (H - X)
            X = H
        else:
            X += x
            Y += y
        assert X**3 < Y and H**3 < Y + m * (H - X)
        pts.append([up(X, 10**10), -up(-Y, 10**10)])
    assert 2 * a(".004532") / 3 + a(".000454") + a(".061") / a("1.67219") < m
    cost = p * a(".191773") + q * a(".037778") + (m - q) * a(".01829")
    cost += r * a(".04667") + (m - r) * a(".010757") + m * a(".00146") + a(".004532") ** 2 / 3
    left = (a(".01030") - cost) * a("1.67219") / m - a(".000876")
    assert left > a(".017411")
    return dict(vertices_e10=pts, cost_e12=up(cost, 10**12), remaining_low_e10=-up(-left, 10**10))


def run(bits, data, contacts):
    setup(bits)
    G = schur(data, contacts)
    assert G["cap_e10"] < 321500000
    info, rates = traces(data)
    rows = [
        dict(t, trace_e12=v[0], trace_n=v[1], extra_e12=v[2], extra_n=v[3])
        for t, v in zip(data, info)
    ]
    tr = sum(v[0] for v in info)
    ex = sum(v[2] for v in info)
    assert tr < 46670000000 and ex < 10757000000
    return dict(
        schur=G,
        trace_e12=tr,
        nonempty_e12=ex,
        polygon=cubic(),
        orbits=rows,
        marked_e9={str(n) + "_" + str(m): v for (n, m), v in rates.items()},
    )


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--write", action="store_true")
    args = ap.parse_args()
    data, C = geom()
    result = run(160, data, C)
    assert result == run(256, data, C)
    output = json.dumps(result, sort_keys=True, indent=2) + "\n"
    if args.write:
        RECORD.write_text(output)
    assert RECORD.read_text() == output
    print("Matched 160 and 256 bits.")
    print(result["schur"]["cap_e10"], result["trace_e12"], result["nonempty_e12"])
    print(result["polygon"])


if __name__ == "__main__":
    main()
