"""Magnetic square inequalities and gauge cut certificates for WILSON_SHARED_TRANSFER.md."""

import argparse
from collections import Counter
from fractions import Fraction as F
from itertools import combinations, combinations_with_replacement, product
import json
from pathlib import Path
import sys
from flint import fmpq as Rat, fmpq_mat as Mat

if not __debug__:
    raise RuntimeError("Assertions are required")
sys.dont_write_bytecode = True
from wilson_staple_gap import Bounds, GRID, EDGES, SOURCE, ROOT
from wilson_unequal_links import arrays
import wilson_marked_pairs as mp
import wilson_820_replay as replay

B = 835
C = 204344
MU = 736
ALPHA = 520
GAMMA = 647
G = 10**6
UNIT = 10**11
SQUARES = ROOT / "data/wilson_shared_squares.json"
PACKETS = ROOT / "data/wilson_shared_packets.json"


def square_form(x, C, T, R):
    a, b, c, r, s, t, d, e, v, w, z, j, Sa, Da, Qa = x
    old = arrays([a, b, c, r, s, t, d, e, v, w, j, Sa, Da, Qa, 0], C, T, R, 0, 0, 0)
    # Gram with one joint projection subtracted. The other five
    # entries in that row involve vectors missing i or j.
    extra = [
        [j - z, 2 * c, 2 * a, 2 * a, b, 4 * b],
        [2 * c, 2 * c + 2 * t, 2 * (a + v), 4 * a, 2 * b, 4 * (b + w)],
        [2 * a, 2 * (a + v), 2 * a + 2 * r, 4 * r, 2 * d, 4 * (a + d)],
        [2 * a, 4 * a, 4 * r, 2 * a + 2 * r, 2 * a, 4 * (a + d)],
        [b, 2 * b, 2 * d, 2 * a, b, 4 * s],
        [4 * b, 4 * (b + w), 4 * (a + d), 4 * (a + d), 4 * s, 4 * b + 8 * s + 4 * e],
    ]
    return old[:6] + [extra, [[z]], [[j - c]]] + old[6:9]


DIMS = [1, 4, 3, 2, 2, 4, 6, 1, 1, 1, 3, 3]
BASIS = [[Rat(int(i == k)) for k in range(15)] for i in range(15)]


def square_check(params, rows, mu=MU, alpha=ALPHA):
    if len(rows) != len(DIMS) or len(params) != 17:
        return False
    if not all(type(v) is int and 0 <= v < GRID for v in params):
        return False
    c, t, r, *tail = [Rat(i, GRID) for i in params]
    assert 1 - 3 * c >= Rat(36, 100)
    weights = []
    for n, vs in zip(DIMS, rows):
        assert all(len(v) == n and all(type(m) is int for m in v) for v in vs)
        weights.append(
            [
                (i, j, (1 if i == j else 2) * sum(v[i] * v[j] for v in vs))
                for i in range(n)
                for j in range(i + 1)
            ]
            if vs
            else []
        )

    def val(x):
        blocks = square_form(x, c, t, r)
        return sum(w * a[i][j] for a, terms in zip(blocks, weights) for i, j, w in terms)

    z = [val(x) for x in BASIS]
    z[11] += UNIT**2 * (Rat(mu, 1000) - 4)
    z[2] += UNIT**2 * (7 - Rat(mu, 1000))
    z[5] -= UNIT**2 * 3
    z[10] += UNIT**2 * Rat(3 * alpha, 1000)
    # The ordinary pair bound gives j-c >= 9j/100.
    h = max(Rat(0), z[2])
    z[2] -= h
    z[11] += Rat(91, 100) * h
    rem = z[11] + sum(abs(v) for v in z[1:11])
    if rem >= 0:
        return False
    d, q, rs = tail[:4], tail[4:8], tail[8:]
    M = Mat(4, 4)
    for i in range(4):
        M[i, i] = -rem - z[0] - z[13] * d[i] - z[14] * q[i]
    for (i, j), v in zip(EDGES, rs):
        M[i, j] = M[j, i] = -z[12] * v / 3
    return all(Mat([[M[i, j] for j in range(n)] for i in range(n)]).det() > 0 for n in range(1, 5))


def boxes(bits, B=B, C=C):
    K = Bounds(SOURCE, bits, B, 64, 3)
    c = K.c
    import gram

    end = c.ceiling(4 * c.B * c.D)
    knots = [*range(0, 512, 32), *range(512, end, 64), end]
    cells = list(zip(knots, knots[1:]))
    top = max(gram.pair(B, x, y) for x, y in combinations_with_replacement(cells, 2))
    assert c.ceiling(top * G) <= C
    spans = [(v, min(v + 130, K.root)) for v in range(0, K.root, 130)]
    for box in combinations_with_replacement(spans, 4):
        v = list(K.local(box)[1:])
        v[0] = min(v[0], C * (GRID // G))
        # The smallest squared pair-to-two projection is at most its row mean.
        for i in range(4):
            d = v[3 + i]
            v[7 + i] = min(v[7 + i], d + (v[0] ** 2 * (GRID - d) + GRID**2 - 1) // GRID**2)
        yield v


def verify_squares(bits, SQUARES=SQUARES, B=B, C=C, MU=MU, ALPHA=ALPHA):
    record = json.loads(SQUARES.read_text())
    assert record["parameters"] == [B, C, MU, ALPHA]
    cells = record["cells"]
    for par, rows in cells:
        assert square_check(par, rows, MU, ALPHA)
    n = 0
    for v in boxes(bits, B, C):
        assert any(all(i <= j for i, j in zip(v, p)) for p, w in cells)
        n += 1
    return dict(boxes=n, duals=len(cells), mu=MU, alpha=ALPHA, cosine=C)


# Reflection in any coordinate fixes the bit pattern. A swap of the two
# transverse axes is used as a separate cut, not as a symmetry of a flux.
ORBIT = sorted(set(mp.SMALL.values()) - {mp.ORIGIN})
INDEX = {e: k for k, e in enumerate(ORBIT)}
CW = (INDEX[mp.CORNER], INDEX[mp.orbit(mp.CORNER, True)])
OP = (INDEX[mp.orbit(mp.OPPOSITE, True)], INDEX[mp.OPPOSITE])
STR = INDEX[((1, 0, 0), 0)]
TRANS = [INDEX[mp.orbit(e, True)] for e in ORBIT]
assert len(ORBIT) == 80 and all(TRANS[j] == i for i, j in enumerate(TRANS))
COST = 10**9
PACK = 10**10
TARGET = (None, F(80, 100), F(77, 100), None)
SHIFT = [F(61, 100), F(47, 100), F(42, 100), F(39, 100)]
ANG = F(C, G)
A = F(ALPHA, 1000)
M = F(MU, 1000)
GAP = F(GAMMA, 1000)
assert 0 < ANG < 1 and 0 < A < 1
TOP = 10**8


def shape(item, C=C):
    points, vector = item
    lat = mp.lat
    U = {tuple(x) for x in points}
    assert len(U) == len(points) and U <= set(lat.coords)
    assert mp.ZERO in U and mp.vector(0) not in U
    assert sum(lat.step(x, d) in U for x in U for d in range(0, 6, 2)) == len(U) - 1
    reach = {mp.ZERO}
    for _ in range(len(U)):
        reach |= {lat.step(x, d) for x in reach for d in range(6)} & U
    assert reach == U
    E = lat.boundary(U)
    assert len(E) == len(vector) and all(type(x) is int and x > 0 for x in vector)
    c = [C * int(x in lat.faces[mp.ORIGIN]) for x in E]
    w = Counter()
    # M0 y > 0. Round the ratios (1-c_i^2)y_i/(M0 y)_i up.
    for i, x in enumerate(E):
        d = G * G - c[i] ** 2
        pivot = d * vector[i] - sum(
            (G * C * int(z in lat.faces[x]) + c[i] * c[j]) * v
            for j, (z, v) in enumerate(zip(E, vector))
            if j != i
        )
        assert pivot > 0
        k = INDEX[mp.SMALL[x]]
        w[k] += (COST * d * vector[i] + pivot - 1) // pivot
    return [(k, (v + mp.SIZES[ORBIT[k]] - 1) // mp.SIZES[ORBIT[k]]) for k, v in sorted(w.items())]


def credit(cols, coeff, budget):
    used = Counter()
    tot = 0
    for col, units in coeff:
        assert type(col) is int and 0 <= col < 2 * len(cols)
        assert type(units) is int and units > 0
        tot += units
        for k, v in cols[col // 2]:
            used[TRANS[k] if col % 2 else k] += v * units
    assert all(used[k] <= COST * PACK * v for k, v in enumerate(budget))
    return F(tot, PACK)


def heat(A=A):
    a = [F(1)] * len(ORBIT)
    for i in CW + OP:
        a[i] = A
    return a


def vertices(sites, r, *, A=A, M=M, ANG=ANG, SHIFT=SHIFT, TARGET=TARGET):
    low = [F(sites["low"][mp.ORBITS.index(mp.LARGE[e])][r], TOP) for e in ORBIT]
    a, b = low[CW[0]], low[OP[0]]
    x, y = [F(v, TOP) for v in sites["neutral_upper"]] if r == 0 else (F(1), F(1))
    assert 0 < a < x <= 1 and 0 < b < y <= 1
    assert min(low) > SHIFT[r]
    T = TARGET[r]
    nodes = sorted({a, x} if T is None else {a, x, T})
    assert min(nodes) == a and max(nodes) == x

    def row(u, v, o, p, delta):
        # At a fixed root each transverse direction occurs on two faces.
        h, k = (min(u, o), min(v, p)) if T is None else (min(u, T), min(v, T))
        slack = max(delta, 2 * (u + v) + low[STR] - 4)
        for s in (F(0), SHIFT[r]):
            budget = [q - s for q in low]
            price = -slack + s
            for i, (c, q, l) in enumerate(((u, o, h), (v, p, k))):
                assert l >= s
                price += 2 * ((1 - M) * (l - s) + ANG * (2 * abs(c - l) + abs(q - l)))
                budget[CW[i]] = A * (l - s) + (c - l) + ANG * abs(c - l)
                budget[OP[i]] = A * (l - s) + (q - l) + ANG * abs(q - l)
            assert min(budget) > 0
            yield s, price, budget

    for same in [True, False]:
        if not same and T is None:
            continue
        # Axis 0 is the root. The two other axes have the same bit or different bits.
        idx = [i for i in mp.FLUX if mp.ODD[i] == r and (((i >> 1) & 1) == ((i >> 2) & 1)) == same]
        assert idx
        z = max(sites["directed"][f] for f in idx)
        delta = max(F(0), 1 - (F(z, TOP) + F(sites["tail_1e18"], 10**18)) / F(sites["y"][r], TOP))
        limit = (4 + delta - low[STR]) / 2
        if same:
            for c in sorted(set(nodes + [limit / 2])):
                if a <= c <= x:
                    for o in (b, y):
                        yield from row(c, c, o, o, delta)
        else:
            pairs = set(product(nodes, repeat=2))
            pairs.update((u, limit - u) for u in nodes if a <= limit - u <= x)
            for u, v in sorted({tuple(sorted(t)) for t in pairs}):
                for o, p in product((b, y), repeat=2):
                    yield from row(u, v, o, p, delta)


def operators(sites, *, PACKETS=PACKETS, C=C, A=A, M=M, GAP=GAP, SHIFT=SHIFT, TARGET=TARGET):
    assert 0 < C < G and 0 < A < 1 and 0 < M < 1 and 0 < GAP < 1
    assert len(SHIFT)==len(TARGET)==4 and min(SHIFT)>0
    packets = json.loads(PACKETS.read_text())
    cols = [shape(item, C) for item in packets["shapes"]]
    base = credit(cols, packets["heat"], heat(A))
    assert 4 * M - 3 + base >= GAP
    rows = []
    old = replay.G
    try:
        replay.G = GAP
        assert len(packets["rows"]) == 4
        counts = 0
        for r, batch in enumerate(packets["rows"]):
            values = list(vertices(sites,r,A=A,M=M,ANG=F(C,G),SHIFT=SHIFT,TARGET=TARGET))
            assert len(values) == len(batch)
            counts += len(batch)
            costs = {F(0): [], SHIFT[r]: []}
            for (s, x, d), coeff in zip(values, batch):
                costs[s].append(x - credit(cols, coeff, d))
            j, j1 = (max(costs[t]) for t in (0, SHIFT[r]))
            a, b, count = replay.tangents(j, SHIFT[r], j1)
            op = F(sites["y"][r], TOP) * (1 + j / GAP)
            rows.append(
                dict(
                    odd=r,
                    y=sites["y"][r],
                    j=str(j),
                    j1=str(j1),
                    s=str(SHIFT[r]),
                    c0=str(a),
                    c1=str(b),
                    tangents=count,
                    operator_upper=-((-op * TOP) // 1),
                )
            )
    finally:
        replay.G = old
    return dict(
        templates=len(cols), vertices=counts // 2, heat=str(base), spatial_gap=str(GAP), rows=rows
    )
