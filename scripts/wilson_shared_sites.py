"""Exact positive sums for the shared-site calculation, see WILSON_SHARED_SITES.md."""

import argparse
from collections import Counter
from fractions import Fraction as F
from functools import lru_cache
from itertools import product
import json
from pathlib import Path
import subprocess
import sys
import tempfile

if not __debug__:
    raise RuntimeError("Assertions are required.")
sys.dont_write_bytecode = True
from flint import fmpq as R, fmpz_poly
import wilson_marked_pairs as mp
import wilson_visit_bound as visit
import wilson_angular_transfer as ang
from wilson_visit_bound import A, D, FLUX, MAX_N, MULT, ODD, REP, ROOT, arb, ctx, character
from wilson_shared_cuts import B

UNITS = 10**18
G = 10**9
TOP = 10**8
RHO = R(17, 25)
U = R(202938132, G)
LOW = R(202938131, G)
Q = R(11359, 10000)
C = R(278199, 10**6)
FAC = [1 + 3 * C**k for k in range(4)]
CO = {0: R(4), 1: max(FAC[1], 4 * RHO**2), -2: max(FAC[2], 4 * RHO**3), 2: FAC[2], 3: FAC[3]}
WORDS = mp.ORBITS + [mp.ORIGIN]
N = 125
ORDER = 20
ARCS = ((4, 70), (6, 96), (7, 93), (9, 118), (12, 140))
OUT = ROOT / "data/wilson_shared_sites.json"


def cf(x):
    return F(int(x.p), int(x.q))


def ceil(x):
    return int(x.ceil())


def div(x, y):
    return -(-x // y)


def check_inputs(bits):
    ctx.prec = bits
    b = A(B) / 1000
    u = character(1, b)
    assert arb(cf(LOW)) < u < arb(cf(U))
    assert character(2, 4 * b) < arb(cf(C))
    ang.repeated_edge_check(b)
    sys.path.insert(0, str(mp.local.PHYSICAL / "fourlink"))
    from wilson_entropy_extension import characters

    q, p, rec = characters(b, "1.1359", 137)
    assert q.overlaps(arb(cf(Q))) and p < A(136161) / 10**6
    assert Q > 11 * R(1, 10) and 5 * U * RHO < 1
    assert RHO**2 * FAC[1] < FAC[2]
    assert max(RHO**2 * FAC[2], RHO**3 * FAC[1], 4 * RHO**4) < 1
    assert 4 - 8 * U**2 / (Q - 4 * U**2) - 9000 * U**6 - 12 * 246000 * U**12 > 0
    return rec


def generate(work):
    exe = work / "visits"
    subprocess.run(
        [
            "c++",
            "-std=c++17",
            "-Wall",
            "-Wextra",
            "-O3",
            "-fsanitize=signed-integer-overflow",
            "-fno-sanitize-recover=all",
            str(ROOT / "scripts/wilson_visit_bound.cpp"),
            "-o",
            str(exe),
        ],
        check=True,
    )

    def run(name, n, *flags):
        with (work / name).open("wb") as f:
            subprocess.run([str(exe), str(n), *flags], check=True, stdout=f)

    run("base", MAX_N)
    run("pairtab", MAX_N, "--pairs")
    for k, n in ARCS:
        run(f"a{k}.68", n, "--window", str(k), "68")


def windows(work, loops, audit, table):
    assert (work / "base").read_bytes() == (ROOT / "data/wilson_visit_counts.txt").read_bytes()
    plain, folded = visit.raw_counts(loops)
    caps = visit.cyclic_caps(visit.load_counts(audit), folded)
    s = [[row[mp.idx(x, 0)] for x in mp.SHIFTS] for row in table]
    for k, length in ARCS:
        lines = (work / f"a{k}.68").read_text().splitlines()
        assert len(lines) == length - 2 and 2 <= k <= length
        for n, line in enumerate(lines, 3):
            j, raw, *v = map(int, line.split())
            assert j == n and len(v) == 8 and 0 <= min(v) <= max(v) <= raw <= D
            assert all(v[f] == 0 for f in FLUX if (n - ODD[f]) % 2)
            if n <= 12:
                for f in FLUX:
                    assert sum(audit[n, f, r] * visit.RO**r for r in range(n + 1)) / (
                        2 * 5**n
                    ) <= F(v[f], D)
            else:
                s[n] = list(map(min, s[n], v))
    for n in range(13, MAX_N + 1):
        for a in range(4):
            caps[n][a] = min(caps[n][a], F(sum(s[n][f] for f in FLUX if ODD[f] == a), D))
    return (loops, caps, plain), s


def marked(mark, raw, tab, single):
    @lru_cache(None)
    def polys(i):
        q = [0] + [row[i] for row in raw[1:]]
        p = [0] + [17 * row[i] for row in tab[1:]]
        p[1] = 25 * tab[1][i]
        return fmpz_poly(q), fmpz_poly(p)

    def two(e):
        Y, h = e
        start = mp.vector(0)
        hits = len({Y, mp.lat.step(Y, 2 * h)} & {mp.ZERO, start})
        assert hits in (0, 1)
        q = [fmpz_poly() for f in FLUX]
        p = [fmpz_poly() for f in FLUX]
        for d in (h, h + 3):
            end = mp.add(Y, mp.vector(h)) if d == h else Y
            a = [polys(mp.relative(start, 0, mp.add(end, g), d)) for g in mp.SHIFTS]
            b = [polys(mp.relative(mp.add(end, g), d, start, 0)) for g in mp.SHIFTS]
            for f in FLUX:
                q[f] += sum(a[g][0] * b[g ^ f][0] for g in FLUX)
                p[f] += sum(a[g][1] * b[g ^ f][1] for g in FLUX)
        factor = RHO**hits / (17 * D) ** 2
        for n in range(4, 13):
            for f in FLUX:
                a = [mark.check[e, f, n, m] for m in range(n + 1)]
                norm = 12 * mp.SIZES[e]
                assert int(q[f][n]) * norm == sum(a)
                t = sum(RHO**m * v for m, v in enumerate(a)) / norm
                v = p[f][n] * factor * 5**n
                assert t <= v and (n > 7 or t == v)
        return [([int(v[n]) for v in q], [v[n] * factor for v in p]) for n in range(MAX_N + 1)]

    out = {e: two(e) for e in mp.ORBITS}
    out[mp.ORIGIN] = [
        ([row[mp.idx(x, 0)] for x in mp.SHIFTS], [R(v, D) for v in w]) for row, w in zip(raw, single)
    ]
    return out


def discount(n, m, k, plan=None):
    fac = FAC if plan is None else plan.FAC
    co = CO if plan is None else plan.CO
    square = Q if plan is None else plan.Q
    q1 = Q if plan is None else plan.Q1
    d = n - m
    assert 4 <= d <= N
    singles = n - 2 * m
    if k is None:
        assert n >= 13
        k = 3 if singles >= 9 else 2 if singles >= 5 else 1 if singles >= 1 else 0
    # An arrival already shared with a later word may destroy a private
    # edge. The graph has no triangles, and a single shared site costs none.
    factors = []
    for h in range(d + 1):
        count = max(0, singles - h)
        if k in (2, -2):
            count = max(count, (3 if k == 2 else 2) - (0 if h <= 1 else h - 1 if h <= 3 else 1000))
        keep = max(0, (2 if k == -2 else k) - max(0, h - 1))
        keep = max(keep, 3 if count >= 9 else 2 if count >= 5 else 1 if count else 0)
        f = q1 if n == 4 and h <= 1 else fac[keep]
        if not h and plan is not None:
            f = square if n == 4 else co[k]
        factors.append(f * POW[h])
    for h in range(d - 1, -1, -1):
        factors[h] = max(factors[h], factors[h + 1])
    top = square if n == 4 else co[k]
    assert 0 < factors[0] <= top
    # f(h)/top <= 1 - beta*h on [0,min(D,d)]. Use the exact upper
    # complement through translation averaging, then enforce monotonicity.
    beta = G
    ret = [G]
    for v in range(1, N + 1):
        if v <= d:
            beta = min(beta, int(((top - factors[v]) * G / (v * top)).floor()))
        ret.append(G - (beta * d * v) // N)
    for v in range(N - 1, -1, -1):
        ret[v] = max(ret[v], ret[v + 1])
    assert max(ret) == G and min(ret) >= 0
    return top, ret


POW = [RHO**n for n in range(MAX_N + 2)]


def envelope(n, plan=None):
    co = CO if plan is None else plan.CO
    x = co[3]
    q = []
    for k, j in [(0, 0), (1, 4), (-2, 2), (2, 8)]:
        t = POW[(n - j + 1) // 2]
        q.append((co[k] - x) * t / (1 - t))
    p = max(q)
    assert 0 <= p < x
    return x - p, p


def buckets(n, plan=None):
    lo = max(0, n - N)
    a, b = envelope(n, plan)
    scale = [R(0)] * (n - 2)
    v = [0] * (N + 1)
    table = {}
    for m in range(lo, n - 3):
        f, w = discount(n, m, None, plan)
        assert POW[m] * f <= a * POW[m] + b
        scale[m] = POW[m] * f
        v = list(map(max, v, w))
        table[m] = v
    for m in range(n - 4, lo - 1, -1):
        scale[m] = max(scale[m], scale[m + 1])

    def parts(count, weighted):
        assert count >= 0 and weighted >= 0
        rem = ceil((a * weighted + b * count) * UNITS)
        if not rem:
            return
        # Move mass toward larger m using every raw tail bound. The last
        # few integer units, if any, are assigned to the least informative bin.
        l, r = lo, n - 3
        while r - l > 1:
            mid = (l + r) // 2
            if ceil(scale[mid] * count * UNITS) >= rem:
                l = mid
            else:
                r = mid
        for m in range(l, n - 3):
            if rem <= 1000:
                yield 4, rem, table[n - 4]
                break
            tail = min(rem, ceil(scale[m + 1] * count * UNITS))
            if rem > tail:
                yield n - m, rem - tail, table[m]
            rem = tail
            if rem == 0:
                break

    return parts


def summed(inputs, mark, products, plan=None):
    u, lo = (U, LOW) if plan is None else (plan.U, plan.LOW)
    loops, caps, plain = inputs
    states = range(N + 1)
    L = [[[0] * 4 for v in states] for d in states]
    J = [[0] * 4 for d in states]
    P = {e: [[0] * 8 for d in states] for e in WORDS}
    short = {}
    small = Counter()
    fixed = Counter()

    def put(d, f, w, r, n):
        J[d][r] += n * f
        for v, t in enumerate(w):
            L[d][v][r] += f * t

    for (n, m, k, r), v in loops.items():
        top, w = discount(n, m, k, plan)
        t = u**n * POW[m] * top
        short[n, m, k] = t
        put(n - m, ceil(UNITS * t * v / (2 * n * MULT[r])), w, r, n)
        if r == 0:
            small[n - m] += lo**n * POW[m] * top * v / (2 * n)
    for (n, i, m, k, e), v in mark.count.items():
        if e in P:
            val = short[n, m, k] * v / (12 * mp.SIZES[e])
            P[e][n - m][i] += ceil(UNITS * val)
            if i == 0 and e in (mp.CORNER, mp.OPPOSITE):
                fixed[e, n - m] += val * (lo / u) ** n
    for n in range(13, MAX_N + 1):
        parts = buckets(n, plan)
        t = u**n
        h = t * 5**n
        for r in range(n % 2, 4, 2):
            p = caps[n][r]
            for d, x, w in parts(
                t * plain[n][r] / (2 * n), 750 * h * R(p.numerator, p.denominator) / (2 * n * MULT[r])
            ):
                put(d, x, w, r, n)
        for e in WORDS:
            raw, weighted = products[e][n]
            for f in FLUX:
                if not raw[f]:
                    assert not weighted[f]
                    continue
                for d, x, _ in parts(t * raw[f], h * weighted[f]):
                    P[e][d][f] += x
    return L, J, P, small, fixed


def remainder(L, plan=None):
    # Z[k,D,r] dominates k unmarked words after a support union of size
    # at least D. Insert each next word before those already exposed.
    Z = [[UNITS, 0, 0, 0] for v in range(N + 1)]
    term = [z[:] for z in Z]
    pairs = [tuple((ODD[f], ODD[f ^ r]) for f in FLUX) for r in REP]
    for k in range(1, ORDER + 1):
        row = []
        for v in range(N + 1):
            acc = [0] * 4
            for d in range(4, N + 1):
                z = term[max(d, v)]
                l = L[d][v]
                for i in range(4):
                    acc[i] += sum(l[a] * z[b] for a, b in pairs[i])
            row.append([div(y, k * G * UNITS) for y in acc])
        assert all(all(x >= y for x, y in zip(b, c)) for b, c in zip(row, row[1:]))
        term = row
        Z = [[a + b for a, b in zip(x, y)] for x, y in zip(Z, term)]
    log = R(sum(sum(a * w for a, w in zip(q[0], MULT)) for q in L), G * UNITS)
    t = 5 * (U if plan is None else plan.U) * RHO
    tail = 1500 * t ** (MAX_N + 1) / ((1 - t) * POW[N] * (MAX_N + 1))
    bound = 10 if plan is None else int((arb(cf(log + tail))).exp().upper().floor().unique_fmpz()) + 1
    assert arb(cf(log + tail)).exp() < bound
    h = ORDER + 1
    assert log < h + 1
    ex = log**h / visit.factorial(h) / (1 - log / (h + 1))
    extra = ceil(UNITS * ex)
    # Collections including any word longer than 180 have total mass
    # <= tail exp(log+tail) before any marks or sector restrictions.
    return [[x + extra for x in v] for v in Z], ceil(bound * tail * UNITS), ceil(ex * UNITS)


def lower_pair(small, fixed, e, u=U):
    # One designated contact word (both marked links), then disjoint
    # neutral short words in an arbitrary order. Only the first can touch i.
    sizes = range(4, 13)
    low = [R(1)] * (N + 1)
    for k in range(8, 0, -1):
        low = [
            1 + sum(small[d] * max(0, N - v * d) * low[min(N, v + d)] for d in sizes) / (k * N)
            for v in range(N + 1)
        ]
    return sum(fixed[e, d] * low[d] for d in sizes) - 4 * u**6


def bounds(inputs, mark, products, plan=None):
    u, lo = (U, LOW) if plan is None else (plan.U, plan.LOW)
    L, J, P, small, fixed = summed(inputs, mark, products, plan)
    Z, tail, extra = remainder(L, plan)

    def conv(q):
        return [
            sum(z * Z[d][ODD[f ^ g]] for d, row in enumerate(q) for g, z in enumerate(row))
            for f in FLUX
        ]

    center = 4 * lo**6
    whole = conv([[x[r] for r in ODD] for x in J])
    root = P[mp.ORIGIN]
    direct = conv(root)
    S = [sum(z[g] for z in root) for g in FLUX]
    y = []
    for r in range(4):
        v = max(direct[f] for f in FLUX if ODD[f] == r)
        q = R(v, UNITS**2)
        if r in (0, 3):
            q = min(q, R(whole[REP[r]], 375 * UNITS**2))
        y.append(ceil(TOP * (q + R(tail, UNITS) - (4 * center if r == 0 else 0))))
    low = []
    for e in mp.ORBITS:
        same = conv(P[e])
        ds = mp.rotate(S, e[1])
        pair = mp.conv(S, ds)
        other = mp.conv(pair, [Z[4][r] for r in ODD])
        a = []
        for r in range(4):
            t = max(same[f] * UNITS + other[f] for f in FLUX if ODD[f] == r)
            upper = R(t, UNITS**3) + R(tail, UNITS)
            if r == 0 and e in (mp.CORNER, mp.OPPOSITE):
                upper -= center
            assert 0 < upper < R(y[r], TOP)
            a.append(TOP - ceil(upper * TOP**2 / y[r]))
        low.append(a)
    hi = []
    for e in (mp.CORNER, mp.OPPOSITE):
        w = lower_pair(small, fixed, e, u)
        assert 0 < w < R(y[0], TOP)
        hi.append(TOP - int((w * TOP**2 / y[0]).floor()))
    return dict(
        y=y,
        low=low,
        neutral_upper=hi,
        Z=[[v, [div(x * TOP, UNITS) for x in Z[v]]] for v in (0, 4, 8, 12, 24, 48, 96, 125)],
        tail_1e18=tail,
        series_1e18=extra,
        degree=[div(whole[f] * TOP, 375 * UNITS**2) for f in REP],
        directed=[div(v * TOP, UNITS**2) for v in direct],
    )


def prepare(work, shapes=None):
    mark = mp.Mark()

    def observe(path, axes, f, m, k):
        mark(path, axes, f, m, k)
        if shapes is not None:
            shapes.observe(path, axes, f, m, k)

    loops, audit = visit.short_words(observe)
    with (work / "pairtab").open() as lines:
        raw, tab = mp.tables(lines)
        assert not lines.read()
    inputs, single = windows(work, loops, audit, tab)
    return inputs, mark, marked(mark, raw, tab, single)


def run(work, bits):
    rec = check_inputs(bits)
    return dict(endpoint=B, moments=rec, sites=bounds(*prepare(work)))


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--bits", type=int, choices=(192, 320), default=192)
    parser.add_argument("--write", action="store_true")
    args = parser.parse_args()
    with tempfile.TemporaryDirectory() as folder:
        generate(Path(folder))
        data = run(Path(folder), args.bits)
    record = json.dumps(data, sort_keys=True, indent=2) + "\n"
    if args.write:
        OUT.write_text(record)
    print(record, end="")
