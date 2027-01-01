"""Interval check of WILSON_PARALLEL_CONTACTS.md. Requires a C++20 compiler.

The default run recomputes all masks and characters, and compares the
aggregated enclosures with the JSON record. No floating-point inputs.
"""

import argparse
from collections import Counter
from concurrent.futures import ThreadPoolExecutor
from fractions import Fraction as F
from functools import lru_cache
from itertools import combinations, product
import json
from math import comb, factorial
from pathlib import Path
import subprocess
from tempfile import TemporaryDirectory

from flint import arb
import wilson_link_dilation as dil
import wilson_routed_squares as sq
from wilson_routed_squares import RHO, ceil

if not __debug__:
    raise RuntimeError("Run without -O")

SRC = Path(__file__).resolve().with_suffix(".cpp")
OUT = SRC.parents[1] / "data/wilson_parallel_contacts.json"
N = 68
W, F2, A, BETA, E0, Q, R, S, X, T, DELTA, D = map(
    F,
    (
        ".141030",
        "1.078589",
        "1.109028",
        "1.043866",
        "1.268",
        ".867",
        ".97256",
        ".90170",
        ".156650",
        ".958696",
        ".429",
        "1.038552",
    ),
)
DEN = 2**180


def to_arb(q):
    return arb(q.numerator) / q.denominator


def price(bits):
    dil.setup(bits)
    ell = arb(51) / 50
    b, u = dil.b, dil.u
    a, _ = dil.costs(ell, 20)
    v = a[4] + 8 * a[0]
    delta = a[1] - 2 * a[0]
    g = (2 * (a[2] - 3 * a[0])).exp()
    h = (2 * (a[3] - 4 * a[0])).exp()
    assert dil.ENVELOPES[0][0] == 20
    env = dil.angular(*dil.ENVELOPES[0])
    J, K = dil.temporal(20, env)
    rad = dil.adjoint(ell)
    x, r = dil.high(ell)
    w, t, f, e = map(to_arb, (W, T, F2, E0))
    assert g < to_arb(F2 * A**2) and h < to_arb(F2**2 * A**4 * BETA)
    rows = []
    for i in range(5):
        cost = (v + i * delta).exp()
        val = cost / (f ** (arb(i) / 2))
        p = u * cost * dil.smooth0(env, (1 + i) * b)
        j = u * cost * dil.smooth_square(J, i * b)
        k = u * cost * dil.smooth_square(K, i * b)
        assert (
            p < w * f ** (arb(i) / 2) and j < w * f ** (arb(i) / 2) and k < t * w * f ** (arb(i) / 2)
        )
        l2 = 6 * dil.c(2, b) / 4 * rad * val / (w * t) ** 2
        l3 = 24 * dil.c(3, b) / 8 * x * val * (r / (w * t)) ** 3
        assert l2 < e and l3 < e**2
        rows.append([dil.up(z) for z in (p, j, k, l2, l3)])
    grow = b * r / (4 * w * t)
    assert grow < e and r > 0
    return dict(rows_e9=rows, g_h_growth_e9=[dil.up(z) for z in (g, h, grow)])


def vertex():
    assert 1 < F2 <= A * R and 1 < F2 <= D**2
    assert W * A <= X and W <= X * S and 0 < S < 1 and 0 < R < 1 and 0 < Q < 1 and BETA > 1 and E0 > 1
    assert 1 - 2 * DELTA > 0 and 2 * (1 - DELTA) >= Q**2
    assert 3 - 5 * DELTA >= Q**3 and 4 * (1 - 2 * DELTA) >= Q**4
    types = {}
    for d in range(2, 7):
        for v in combinations(range(6), d):
            types[tuple(sorted(Counter(i // 2 for i in v).values()))] = v
    table = []
    for v in sorted(types.values(), key=lambda a: (len(a), a)):
        d = len(v)
        cs = [(i, j) for i, j in combinations(v, 2) if i // 2 != j // 2]
        c = len(cs)
        p = 0
        for h in range(c + 1):
            for fs in combinations(cs, h):
                b = Counter(x for pair in fs for x in pair)
                assert all(12 % (1 + (b[i] >= 2) + (b[j] >= 2)) == 0 for i, j in fs)
                value = sum(12 // (1 + (b[i] >= 2) + (b[j] >= 2)) for i, j in fs)
                p = max(p, value if d > 2 else 3 * h)
        estimates = []
        for m in range(max(2, (d + 1) // 2), N + 1):
            lost = S**m if c == 0 else R ** ((2 * m - d) // 2)
            h = (F(2**m, factorial(m + 1)) * (W / X) ** m * A**c / lost) ** 12
            h *= BETA**p * E0 ** (6 * (2 * m - d))
            cap = Q ** (12 * (m - 1)) if d < 2 * m else 1
            assert h <= cap, (m, d, c, p, float(h / cap))
            estimates.append(ceil(10**12 * h / cap))
        table.append([d, c, 2**c, p, max(estimates)])
    assert len(table) == 8
    return sorted(table)


def pop(i):
    return bin(i).count("1")


def perm(x, p):
    return sum(((x >> j) & 1) << u for j, u in enumerate(p))


def group(t):
    # Stabilizer of an unordered pair of rays with base point fixed.
    if t == 0:
        for a, b in product(range(2), repeat=2):
            yield tuple(j ^ (4 * a) ^ (b if j % 4 >= 2 else 0) for j in range(8)), (a, 1 - a, 2)
    else:
        for a, b, c, d in product(range(2), repeat=4):
            yield tuple(j ^ (4 * a) ^ (2 * b) ^ (d if j % 4 >= 2 else c) for j in range(8)), (
                0,
                1 + b,
                2 - b,
            )


@lru_cache(None)
def orbits(t):
    tab = {}
    for k in product(range(256), range(8)):
        mask, h = k
        reps = {(perm(mask, p), perm(h, q)) for p, q in group(t)}
        assert k in reps and len({(pop(i), pop(j), t == 0 and i & 17 == 17) for i, j in reps}) == 1
        for a in reps:
            tab.setdefault(a, min(reps))
            assert tab[a] == min(reps)
    assert len(tab) == 2048 and len(set(tab.values())) == (672 if t == 0 else 252)
    return tab


def keys(t):
    return sorted(set(orbits(t).values()))


def build(root, jobs):
    cmd = "c++ -std=c++20 -O3 -Wall -Wextra -Werror -fsanitize=undefined -fno-sanitize-recover=all".split()
    exe = str(root / "calculate")
    subprocess.run(cmd + [str(SRC), "-o", exe], check=True)

    def step(k):
        t, m, h = k
        with (root / f"{t}_{m}_{h}").open("w") as fout:
            subprocess.run([exe, str(m), str(h), str(t)], stdout=fout, check=True)

    tasks = [(t, m, h) for t in range(3) for m, h in keys(t)]
    with ThreadPoolExecutor(max_workers=jobs) as pool:
        for i, _ in enumerate(pool.map(step, tasks), 1):
            if i % 100 == 0 or i == len(tasks):
                print(i, "/", len(tasks), flush=True)


# Reduced series in y=z^2. Pairs are signed integers scaled by DEN.
def mul(a, b):
    x, y = a
    u, v = b
    s = (x * u, x * v, y * u, y * v)
    return min(s) // DEN, -((-max(s)) // DEN)


def inner(a, b, n, derivative):
    l = h = 0
    for i in range(2, n + 1):
        x, y = mul(a[i], b[n - i])
        k = i if derivative else 1
        l += k * x
        h += k * y
    if derivative:
        return l // n, -((-h) // n)
    return l, h


def marked(cm, ap):
    g = [(DEN, DEN), (0, 0)]
    for i in range(2, len(cm)):
        g.append(inner(cm, g, i, True))
    return [inner(ap, g, n, False) for n in range(len(cm))]


def sub(a, b):
    return a[0] - b[1], a[1] - b[0]


def read(root, t, m, h):
    lines = (root / f"{t}_{m}_{h}").read_text().splitlines()
    assert len(lines) == N // 2 - 1
    out = [[(0, 0), (0, 0)] for _ in range(4)]
    for n, line in enumerate(lines, 2):
        i, *v = map(int, line.split())
        assert i == 2 * n and len(v) == 8
        for row, x, y in zip(out, v[::2], v[1::2]):
            assert x <= y
            row.append((x, y))
    return out


def direct(t):
    # Independent nonreversing walks with first step from zero along +x.
    # Links numbered by positive direction and starting site in base 6.
    def hop(v, j, sign):
        return tuple((k + sign * (i == j)) % 6 for i, k in enumerate(v))

    def link(v, j):
        return 1 << (j * 216 + v[0] + 6 * v[1] + 36 * v[2])

    origin = (0, 0, 0)
    plusx = (1, 0, 0)
    last = (0, 1, 0) if t == 0 else (5, 0, 0)
    blocks = [
        link(hop(v, j, i), a)
        for v, a in ((origin, 0), (origin, 1) if t == 0 else (last, 0))
        for j in range(3)
        if j != a
        for i in (1, -1)
    ]
    extra = 0
    if t == 2:
        extra = sum(link(v, j) for j in [1, 2] for v in (origin, hop(origin, j, -1)))
    assert len(set(blocks)) == 8 and all(b & extra == 0 for b in blocks)
    masks = [extra | sum(b for i, b in enumerate(blocks) if (m >> i) & 1) for m in range(256)]
    walks = {4: [], 6: [], 8: []}

    def cycle(v, prev, edges, n, h):
        if v == origin and prev != plusx:
            walks[n].append((edges, h, prev == last))
        if n == 8:
            return
        for j in range(3):
            for s in (1, -1):
                p = hop(v, j, s)
                if p != prev and sum(min(k, 6 - k) for k in p) <= 7 - n:
                    e = link(v if s == 1 else p, j)
                    nh = h ^ ((1 << j) if abs(v[j] - p[j]) == 5 else 0)
                    cycle(p, v, edges | e, n + 1, nh)

    cycle(plusx, origin, 1, 1, 0)
    assert len(walks[4]) == 4
    ps = [(e, touch) for e, h, touch in walks[4]]
    allsq = []
    for v in product(range(6), repeat=3):
        for j, k in combinations(range(3), 2):
            allsq.append(link(v, j) | link(v, k) | link(hop(v, j, 1), k) | link(hop(v, k, 1), j))
    assert len(set(allsq)) == 648
    hood = {p: [q for q in allsq if q & p] for p, _ in ps}
    assert all(len(v) == 13 for v in hood.values())
    vals = {n: (1 + 3 * T**n) * X**n for n in walks}
    a = Q**2 * vals[4] ** 2
    for m, h in keys(t):
        ban = masks[m]
        for n in walks:
            cnt = turn = 0
            for mask, s, touch in walks[n]:
                if not mask & ban:
                    sign = (-1) ** pop(h & s)
                    cnt += sign
                    turn += sign * touch
            linkval = cnt * vals[n] if n != 4 else 0
            passed = turn * vals[n] if n != 4 else 0
            raw = turn * vals[n]
            if n == 8:
                for p, touch in ps:
                    if not p & ban:
                        for q in hood[p]:
                            if not q & ban:
                                linkval += a
                                if touch:
                                    passed += a
                                    raw += a * pop(p & q)
            yield m, h, n // 2, (linkval, passed, raw)


def encl(pair, q):
    assert pair[0] * q.denominator <= q.numerator * DEN <= pair[1] * q.denominator


def validate(t, data):
    count = 0
    for m, h, i, values in direct(t):
        for arr, q in zip(data[m, h][1:], values):
            encl(arr[i], F(q))
            count += 1
    return count


def uniform(data):
    # Scalar power-series solution by cubic symmetry. Count walks on
    # the double cover using the arc recurrence (no vertex inverse).
    hist = sq.returns(N, 1, 1)
    count = 0
    for twist in (0, 7):

        def plain(l, j):
            signed = sum((-1) ** (w * bool(twist)) * item[j] for w, item in enumerate(hist[l]))
            assert signed % (1296 * (4 if j else 1)) == 0
            return signed // (1296 * (4 if j else 1)) * (1 + 3 * T**l) * X**l

        weights = {l: [plain(l, j) for j in (0, 1)] for l in range(4, N + 1, 2)}
        z4 = weights[4][1]
        H = [F(0)] * (N // 2 + 1)
        U = H.copy()
        J = H.copy()
        L = H.copy()
        a = H.copy()
        b = H.copy()
        exps = {l: [F(1)] for l in weights}
        eh = [F(1)]
        eu = [F(1)]

        def growth(f, g, l, n):
            if n > 0:
                f.append(sum(j * l * g[j] * f[n - j] for j in range(1, n + 1)) / n)
            return f[n]

        for n in range(2, N // 2 + 1):
            vals = [F(0), F(0)]
            for l in range(4, 2 * n + 1, 2):
                v = growth(exps[l], L, l, n - l // 2)
                if l > 4:
                    for j in (0, 1):
                        vals[j] += weights[l][j] * v
            C = vals[0] + 4 * vals[1]
            H[n] = Q**2 * z4 * growth(eh, b, 1, n - 2)
            J[n] = 4 * Q**2 * C + 13 * sum(H[k] * J[n - k] for k in range(2, n))
            Z = z4 * growth(eu, U, 4, n - 2)
            face = (H[n] + sum(H[k] * J[n - k] for k in range(2, n))) / Q**2 - Z
            a[n] = C + 4 * face
            U[n] = (3 - 2 * DELTA) * a[n]
            L[n] = U[n] + 4 * H[n]
            b[n] = 4 * U[n] + 13 * H[n]
            for k in (0, 1):
                cm, at, rp, cp = data[k][0, twist]
                for x, y in [
                    (cm[n], 648 * a[n] / (2 * n)),
                    (at[n], a[n]),
                    (rp[n], vals[1 - k] + (0 if k else face)),
                    (cp[n], vals[1 - k] + (0 if k else z4 * exps[4][-1])),
                ]:
                    encl(x, y)
                    count += 1
    return count


def check_unmasked(data):
    # All incident passes of one link and all links give two unrooting checks.
    def get(t, h):
        return data[t][orbits(t)[0, h]]

    def intersects(a, b):
        assert a[0] <= b[1] and b[0] <= a[1]

    for h in range(8):
        xy = (h & 4) | ((h & 1) << 1) | ((h & 2) >> 1)
        xz = (h & 2) | ((h & 1) << 2) | ((h & 4) >> 2)
        yz = (h & 1) | ((h & 2) << 1) | ((h & 4) >> 1)
        cm, first, c, _ = get(0, h)
        _, _, d, _ = get(0, yz)
        cm1, e, s, _ = get(1, h)
        # The turn orbit may interchange the two axes. Only the
        # straight orbit always preserves the marked link separately.
        ey, ez = get(1, xy)[1], get(1, xz)[1]
        for n in range(2, N // 2 + 1):
            intersects(cm[n], cm1[n])
            intersects(first[n], e[n] if orbits(0)[0, h] == (0, h) else ey[n])
            intersects(e[n], tuple(2 * c[n][i] + 2 * d[n][i] + s[n][i] for i in (0, 1)))
            intersects(
                tuple(2 * n * a for a in cm[n]),
                tuple(216 * (e[n][i] + ey[n][i] + ez[n][i]) for i in (0, 1)),
            )


def add(a, b):
    return a[0] + b[0], a[1] + b[1]


def invert_masks(t, data):
    # Mark one pass anywhere, keep a tree of degree >=22 somewhere.
    # Pull out 1/N and 1/8 after all integral transformations.
    raw = {}
    for k, (cm, _, ap, _) in data.items():
        all_terms = marked(cm, ap)
        tiny = lambda x: x[:11] + [(0, 0)] * (len(x) - 11)
        small = marked(tiny(cm), tiny(ap))
        raw[k] = [sub(x, y) for x, y in zip(all_terms, small)]
    result = {}
    worst = 0
    for n in range(11, N // 2 + 1):
        v = [raw[orbits(t)[m, h]][n] for m in range(256) for h in range(8)]
        for bit in range(11):
            for i in range(2048):
                if i & (1 << bit):
                    continue
                j = i ^ (1 << bit)
                if bit < 3:  # Walsh inversion
                    v[i], v[j] = add(v[i], v[j]), sub(v[i], v[j])
                else:  # from forbidden sets to exact absent sets
                    v[i] = sub(v[i], v[j])
        # Record exact counts of occupied opposite links and the corner flag.
        for i, (x, y) in enumerate(v):
            assert y >= 0
            worst = max(worst, y - x)
            m, h = divmod(i, 8)
            k = 2 * n, 8 - pop(m), t == 0 and m & 17 == 17, pop(h)
            result[k] = add(result.get(k, (0, 0)), (max(0, x), y))
    return result, ceil(F(worst, 8 * DEN) * 10**18)


def weighted(g):
    turn, straight, naked = g
    # The third graph is a subset of the second with identical remaining masks.
    groups = []
    for table, npasses, t in [(turn, 2592, 0), (straight, 648, 1), (naked, 648, 2)]:
        for k, pair in table.items():
            n, p, corner, w = k
            if t == 1:
                pair = sub(pair, naked[k])
                assert pair[1] >= 0
                pair = max(0, pair[0]), pair[1]
            weight = RHO * npasses / (8 * DEN * comb(3, w) * n)
            discount = R ** n if corner else S**n if t == 2 else 1
            groups.append((n, w, weight * D ** ((n // 2) * p) * discount, pair))
    by_degree = {i: [[F(0), F(0)] for _ in range(4)] for i in range(22, N + 1, 2)}
    for n, w, factor, (x, y) in groups:
        by_degree[n][w][0] += factor * x
        by_degree[n][w][1] += factor * y
    unit = 10**15
    out = []
    for n, row in by_degree.items():
        assert all(0 <= y - x < F(1, unit) for x, y in row), n
        out.append([n] + [ceil(y * unit) for _, y in row])
    return out


def budget(rows):
    hi = sq.budget(*load_tail())["70"][0]
    low = [sum(row[i + 1] for row in rows) for i in range(4)]
    full = [a + 1000 * b for a, b in zip(low, hi)]
    x, y, m = F(".001015"), F(".005565"), F(".131970")

    def charge(a, b, c, d):
        return a + (6 * x * b + 2 * y * max(b, c, d) + 3 * b * b + 3 * c * c + d * d) / m

    a, b, c, d = [F(j, 10**15) for j in full]
    assert 2 * (x + y + max(b, c, d)) + F(".000454") < m
    total = charge(a, b, c, d)
    # Earlier rounded terms in WILSON_ADJOINT_DETOURS §6.
    # Triples (T, U+, slope) are in millionths.
    earlier = [
        (34859, 7890, 6782),
        (46670, 5960, 1790),
        (12044, 2065, 13122),
        (5127, 710, 10640),
        (1813, 266, 15687),
        (5030, 599, 3737),
        (727, 91, 4093),
        (208, 39, 17046),
        (1331, 142, 2969),
    ]
    price = F(".000674") * F(".191773")
    price += sum(F(s * (T0 - U0), 10**12) + m * F(U0, 10**6) for T0, U0, s in earlier)
    price += m * F(".036820") + 3 * x * x + 2 * x * y + y * y
    assert price == F(".007861354867")
    assert total < F(".01847"), float(total)
    caps = [F(v, 10**5) for v in (1663, 435, 136, 56)]
    assert all(i <= j for i, j in zip((a, b, c, d), caps)), full
    assert price + m * charge(*caps) == F(".010193552867") < F(".01020")
    assert price + m * total < F(".01020")
    assert F(".01030") < F(".31858") ** 4
    return dict(
        low_e15=low,
        high_e12=hi,
        full_e15=full,
        charge_e12=ceil(10**12 * total),
        previous_e12=ceil(10**12 * price),
        comparison_e12=ceil(10**12 * (price + m * total)),
        low_charge_e12=ceil(10**12 * charge(*[F(i, 10**15) for i in low])),
    )


def load_tail():
    _, E = sq.gas(sq.returns(sq.DEG, sq.WS, sq.WT), sq.DEG)
    return E, sq.excess()[-1]


def replay(folder):
    root = Path(folder)
    costs = price(160)
    assert costs == price(256)
    table = vertex()
    data = [{k: read(root, t, *k) for k in keys(t)} for t in range(3)]
    counts = [validate(t, d) for t, d in enumerate(data)]
    check_unmasked(data)
    g, width = zip(*(invert_masks(t, d) for t, d in enumerate(data)))
    rows = weighted(g)
    return dict(
        dilation=costs,
        vertex=table,
        streams=list(map(len, data)),
        short_checks=counts,
        scalar_checks=uniform(data),
        widths_e18=width,
        by_degree_e15=rows,
        budget=budget(rows),
    )


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("--write", action="store_true")
    parser.add_argument("--jobs", type=int, default=1)
    args = parser.parse_args()
    with TemporaryDirectory() as folder:
        build(Path(folder), args.jobs)
        answer = replay(folder)
    body = json.dumps(answer, indent=2) + "\n"
    if args.write:
        OUT.write_text(body)
    else:
        assert OUT.read_text() == body
    print(answer["budget"])


if __name__ == "__main__":
    main()
