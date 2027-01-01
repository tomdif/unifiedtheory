"""Dressed degree-ten features on the Wilson spatial six-torus."""

from collections import Counter
from functools import lru_cache
from fractions import Fraction as Fr
from itertools import permutations, product, combinations
from math import prod
from pathlib import Path
import json, subprocess, argparse
from tempfile import TemporaryDirectory
from flint import arb
import wilson_loop_orbits as ori
import wilson_link_detours as det
import wilson_edge_removals as rem
from wilson_unused_sides import record
from wilson_link_dilation import up

if not __debug__:
    raise RuntimeError("Use Python with assertions enabled")

SOURCE = Path(__file__).resolve().with_suffix(".cpp")
OUT = SOURCE.parents[1] / "data/wilson_adjoint_detours.json"
STEPS = {
    "theta": (1, 2),
    "chain": (0, 3),
    "polygon": (4, 0),
    "leaf": (4, 0),
    "bridge": (0, 2),
    "four": (7, 0),
}

sites = ori.SITES


def ordered(w, x=(0, 0, 0)):
    E = []
    for d in w:
        E.append(ori.edge(x, d))
        x = ori.step(x, d)
    return tuple(sorted(E))


def trials(n):
    zero = (0, 0, 0)

    def visit(p, w, m):
        if len(w) == n:
            if p == zero and w[-1] != -1:
                yield w
            return
        for a in range(-m, min(m + 1, 3) + 1):
            if a == 0 or a == -w[-1]:
                continue
            h = abs(a) - 1
            y = list(p)
            y[h] += 1 if a > 0 else -1
            if sum(map(abs, y)) + len(w) + 1 > n:
                continue
            yield from visit(tuple(y), w + (a,), max(abs(a), m))

    yield from visit((1, 0, 0), (1,), 1)


def translate(i, x):
    y = ((i // 108 + x[0]) % 6, (i // 18 % 6 + x[1]) % 6, (i // 3 % 6 + x[2]) % 6)
    return ori.edge(y, 1 + i % 3)


@lru_cache(None)
def shifts():
    return [[translate(i, x) for i in range(648)] for x in sites]


def orbit(w):
    rels = set()
    for h in permutations((1, 2, 3)):
        for s in product((-1, 1), repeat=3):
            r = tuple((1 if a > 0 else -1) * s[abs(a) - 1] * h[abs(a) - 1] for a in w)
            rels.add(ordered(r))
    return {tuple(sorted(z[i] for i in p)) for z in shifts() for p in rels}


def label(w):
    seen = Counter()
    x = (0, 0, 0)
    for d in w:
        seen[x] += 1
        x = ori.step(x, d)
    E = Counter(ordered(w))
    assert max(seen.values()) <= 2
    excess = sum(m - 1 for m in E.values())
    rep = sum(j - 1 for j in seen.values())
    assert (not excess and 0 <= rep <= 2) or (excess in (1, 2, 3) and rep == excess + 1)
    assert max(E.values()) <= 2
    if excess == rep == 0:
        return "polygon"
    if not excess and rep == 1:
        return "leaf"
    if not excess:
        return "four"
    if excess == 1:
        # At one repeated link the ends are either on the same
        # cycle of single links or on two separate cycles.
        singles = {i for i in E if E[i] == 1}
        return "bridge" if any(f <= singles for f in ori.FACES) else "theta"
    return "chain"


def generate(folder, n=10):
    seen = set()
    count = Counter()
    reps = []
    for w in trials(n):
        ids = ordered(w)
        if ids in seen:
            continue
        allw = orbit(w)
        assert ids in allw
        seen.update(v for v in allw if v[0] == 0)
        name = label(w)
        count[name] += len(allw)
        reps.append((name, len(allw), w))
    assert n == 10 and len(reps) == 110
    assert count == {
        "polygon": 520992,
        "leaf": 124416,
        "theta": 69984,
        "chain": 18144,
        "bridge": 41472,
        "four": 2592,
    }
    assert (
        sum(count.values())
        == record("chord_walks")["counts"]["(10, 0)"]
        + record("edge_removals")["census"]["counts"]["(10, 0)"]
    )
    print(n, len(reps), count, flush=True)
    with (Path(folder) / "words").open("w") as f:
        for k, r, w in sorted(reps):
            print(k, r, *w, file=f)
    return sorted(reps)


def load(folder="."):
    for l in (Path(folder) / "words").read_text().splitlines():
        k, h, *w = l.split()
        yield k, int(h), tuple(map(int, w))


Q = 10**12
P = 10**6


def moments(k):
    def upper(x):
        return (x.numerator * P + x.denominator - 1) // x.denominator

    def integral(n):
        return Fr(4, 4 + n) * (Fr(6, 6 + n) if k == 2 else 1)

    for d in range(5):
        A = Fr(21 * d, 40)
        co = [Fr(1), A / 8, A**2 / 192, A**3 / 9216]
        vals = [sum(c * integral(m + 2 * j) for j, c in enumerate(co)) / sum(co) for m in range(9)]
        yield [upper(vals[0])] + [upper(y / x) for x, y in zip(vals, vals[1:])]


def prepare(folder):
    base = record("loop_orbits")["schur"]["prices_e8"]
    extra = record("link_detours_eight")["terminal_e8"]
    assert list(moments(1)) == list(det.moment_table())
    with open(folder / "inputs", "w") as f:
        for k in (1, 2):
            for a in moments(k):
                print(*a, file=f)
        for s in [base, extra]:
            for v in s.values():
                print(*v, file=f)
        for p in ori.FACES:
            print(*sorted(p), file=f)
        f.write((folder / "words").read_text())


NAMES = {
    "polygon": Fr(4),
    "leaf": Fr(16, 3),
    "theta": Fr(12),
    "chain": Fr(12),
    "bridge": Fr(16, 3),
    "four": Fr(32),
}


def matrix(tag, path, bits=160):
    S = list(load(Path(path).parent))
    ori.setup(bits)
    rows = [i for i, t in enumerate(S) if t[0] == tag]
    work = {}
    for line in Path(path).read_text().splitlines():
        i, j, z, v = map(int, line.split())
        assert i in rows and j in rows and i <= j and z == S[j][1] and (i, j) not in work
        assert 0 < v <= z * Q
        work[i, j] = v
    assert len(work) == len(rows) * (len(rows) + 1) // 2
    M = NAMES[tag]

    def col(i):
        v = ori.c(2, ori.b)
        u = ori.u
        t = 10 - len(set(ordered(S[i][2])))
        return u ** (10 - 2 * t) * v**t * M.numerator / M.denominator / arb(".97796") ** 2

    L = {i: sum(bool(set(ordered(S[i][2])) & p) for p in ori.FACES) for i in rows}

    def entry(i, j):
        a = arb(work[i, j]) if i <= j else arb(work[j, i]) * S[j][1] / S[i][1]
        return up(a / Q * col(j) / ori.cc ** (arb(L[i] + L[j]) / 2), 10**12)

    cost = [[entry(i, j) for j in rows] for i in rows]
    vec = [1] * len(rows)
    for _ in range(32):
        y = [sum(a * b for a, b in zip(vec, row)) for row in cost]
        vec = [1 + t * 10**8 // max(y) for t in y]
    ratios = [(sum(a * b for a, b in zip(vec, row)) + v - 1) // v for row, v in zip(cost, vec)]
    return dict(
        vector=vec,
        cap_e12=max(ratios),
        min_e12=min(ratios),
        sums_e12=[[i, j, s] for (i, j), s in sorted(work.items())],
    )


ends = {i: frozenset({x, ori.step(x, a)}) for x in sites for a in [1, 2, 3] for i in [ori.edge(x, a)]}
orders = [[p for p in ori.FACES if i in p] for i in range(648)]


def segment(s, d):
    # partition the simple cycle between the two ends of the doubled path
    cnt = Counter(x for e in d for x in ends[e])
    assert sum(z == 1 for z in cnt.values()) == 2 and max(cnt.values()) <= 2
    start, stop = sorted(x for x, z in cnt.items() if z == 1)
    x = start
    path = set()
    while x != stop:
        opts = sorted(e for e in s - path if x in ends[e])
        assert len(opts) == 1 + int(x == start)
        e = opts[0]
        path.add(e)
        (x,) = ends[e] - {x}
    return frozenset(path)


def geometry(tag, w):
    E = Counter(ordered(w))
    assert max(E.values()) <= 2
    O = frozenset(E.keys())
    S = frozenset(i for i in E if E[i] == 1)
    D = O - S
    pieces = [p for p in ori.FACES if p <= S] if tag in ("leaf", "bridge") else []
    assert len(pieces) == int(tag == "leaf") + 2 * int(tag == "bridge")
    A = segment(S, D) if tag in ("theta", "chain") else frozenset()
    if tag == "leaf":
        A = S - pieces[0]

    @lru_cache(None)
    def spec(H):
        inc = Counter(p for i in H for p in orders[i])
        n = Counter(inc.values())
        l = len(H & S)
        i = len(H & D)
        r = sum(p <= H for p in pieces)
        a = len(H & A)
        deg = ()
        if tag == "polygon":
            deg = tuple(sorted(sum(inc[p] == 2 for p in orders[e]) for e in H))
            assert not n[4]
        return (tag, len(D), l, i, a, r, n[2], n[3], n[4], deg)

    h = Counter()
    for p in ori.FACES:
        if O & p:
            continue
        if not any(O & ori.NEAR[i] for i in p):
            h[((4, O),)] += 1
            continue
        sets = {}
        for j in (2, 3, 4):
            for B in combinations(p, j):
                H = O - frozenset().union(*(ori.NEAR[e] for e in B))
                sets[H] = j
        h[
            tuple(
                sorted(((j, H) for H, j in sets.items()), key=lambda pair: (pair[0], sorted(pair[1])))
            )
        ] += 1
    return O, spec, h


def pricer(bits):
    params, c = rem.setup(bits)
    ori.setup(bits)
    rows = record("link_dilation")["rows"]
    mks = record("loop_orbits")["marked_e9"]
    allm = {}
    A = {}
    for n in params:
        A[n] = [[arb(y) / 10**9 for y in x] for x in rows[str(n)]["simple_e9"]]
        for j in (2, 3, 4):
            w = ori.factors(n, j)
            if j != 4:
                assert w == mks[str(n) + "_" + str(j)]
            assert all(0 < w[i] < w[0] for i in (2, 3, 4)) and w[2] > w[3] > w[4]
            allm[n, j] = w
    unit = 10**23

    @lru_cache(None)
    def base(desc):
        tag, n2, l, i, a, r, q, s, e, deg = desc
        alt = []
        for n, (W, f, g, h, t, D, R, *_) in params.items():
            b = g**s * h**e * c[1] ** (10 - 2 * n2 - l) * c[2] ** (n2 - i)
            if tag == "polygon":
                assert len(deg) == l
                b *= sum(k * prod(A[n][z][p] for z in deg) for p, k in enumerate((1, 3)))
            else:
                b *= W ** (l + 2 * i) * R**i * f**q
                if tag == "leaf":
                    b *= arb(4) / 3 * D**r * (1 + 3 * t**a)
                elif tag == "bridge":
                    b *= arb(16) / 3 * D**r
                elif tag == "four":
                    b *= 32
                else:
                    assert tag in ("theta", "chain")
                    b *= 1 + 2 * t**a + 2 * t ** (l - a) + 7 * t**l
            j = 4 if e > r else (3 if s else 2)
            assert 0 <= r <= e
            alt.append(
                [up(ori.z * b, unit)]
                + [up(ori.z * b * allm[n, j][a] / 10**9, unit) for a in (2, 3, 4)]
            )
        return tuple(map(min, zip(*alt)))

    def row(tag, z, w):
        O, spec, h = geometry(tag, w)

        @lru_cache(None)
        def best(H):
            s = base(spec(H))
            if not H:
                return s
            return tuple(map(min, zip(s, *(best(H - {e}) for e in H))))

        full = best(O)[0]
        cost = sum(count * min(best(H)[j - 1] for j, H in keys) for keys, count in h.items())
        return [(z * v + 10**8 - 1) // 10**8 for v in (full, cost)]

    return row, allm


def total(bits, folder):
    f, allm = pricer(bits)
    T = Counter()
    src = []
    for tag, z, w in load(folder):
        v = f(tag, z, w)
        for i, x in enumerate(v):
            T[tag, i] += x
        src.append(v)
    return dict(
        rows_e15=src,
        group_e15={g: [T[g, i] for i in range(2)] for g in NAMES},
        four_e9={str(n): v for (n, j), v in allm.items() if j == 4},
    )


def reference(sample, folder):
    # No mutable occupancy arrays. Recalculate the face coefficient from
    # both original supports, including on faces reached for the first time.
    S = list(load(folder))
    tab0 = record("loop_orbits")["schur"]["prices_e8"]
    tab1 = record("link_detours_eight")["terminal_e8"]
    moments_table = {k: list(moments(k)) for k in (1, 2)}

    @lru_cache(None)
    def price(k, c2, c3, c4, root):
        y = Q
        for d in [tab0, tab1] if root else [tab1]:
            for row in d.values():
                t = Q
                for power, fee in zip((k, c2, c3, c4), row):
                    for _ in range(power):
                        t = -(-t * fee // 10**8)
                y = min(y, t)
        return y

    def solve(A, B, times):
        T = Counter(A + B)
        singles = frozenset(e for e, h in T.items() if h == 1)
        crowded = frozenset(T) - singles
        adj = frozenset(e for e in crowded if T[e] == 2 and (e not in A or e not in B))
        marked = [frozenset(p for e in vec for p in orders[e]) for vec in (A, B)]

        def rate(p):
            return 262050 - 3525 * sum(p in chain for chain in marked)

        def step(S, C, D, prev, left):
            hit = Counter(p for e in S for p in orders[e])
            nc = Counter(hit.values())
            y = price(len(S), nc[2], nc[3], nc[4], not prev)
            if (not D or not left[1]) and (not S or not left[0]):
                return y
            cnt = Counter(p for e, _, _, _ in prev for p in orders[e])
            k = 2 if D and left[1] else 1

            def score(e):
                s = 0
                for f in orders[e]:
                    l, r = hit[f], len(C & f)
                    if k == 1:
                        table = ((62, 75, 100, 144), (100, 133, 193), (157, 226), (255,))
                        s += table[l - 1][r] * (100, 81, 66, 54, 44, 36, 29, 24, 20)[cnt[f]]
                    else:
                        s += 30 * l + 21 * r - 15 * cnt[f]
                return s, e

            e = min(D if k == 2 else S, key=score)
            fresh = sum(cnt[p] == 0 for p in orders[e])
            total = 0
            for p in orders[e]:
                for q in orders[e] if k == 2 else [p]:
                    if p != q and orders[e].index(p) > orders[e].index(q):
                        continue
                    faces = (p,) if k == 1 else (p, q)
                    weight = -(-rate(p) * moments_table[k][fresh][0] // P)
                    if k == 2:
                        weight = -(-weight * rate(q) * (4 if p != q else 2) // (3 * P))
                    nodes = list(prev)
                    for f in faces:
                        for j, (old, d, a, i) in enumerate(nodes):
                            if old in f:
                                weight = -(-weight * moments_table[a][d][i + 1] // P)
                                nodes[j] = (old, d, a, i + 1)
                    nodes.append((e, fresh, k, 0))
                    added = Counter(g for f in faces for g in f if g != e)
                    new = frozenset(added)
                    nC = (C - {e}) | (S & new) | frozenset(g for g in added if added[g] > 1)
                    nS = ((S - {e}) | new) - nC
                    nD = D - new - {e}
                    options = (left[0] - int(k == 1), left[1] - int(k == 2))
                    total += weight * step(nS, nC, nD, nodes, options)
                    if total >= P * y:
                        return y
            return -(-total // P)

        return step(singles, crowded, adj, [], times)

    checked = {}
    for tag, path in sample.items():
        for line in path.read_text().splitlines():
            i, t, *B = map(int, line.split())
            label0, _, w = S[i]
            assert label0 == tag and len(B) == 10 and i not in checked
            value = solve(ordered(w), tuple(B), STEPS[tag])
            assert t == value, (i, t, value)
            checked[i] = value
    assert len(checked) == len(S)
    return [checked[i] for i in range(len(S))]


def remaining():
    simple = record("chord_walks")
    cost = sum(
        v
        for name, v in simple["weights_e12"].items()
        if name in {str((n, 0)) for n in (12, 14, 16, 18)}
    )
    assert cost + simple["tail_e12"]["12"] <= 2112000000
    old = record("edge_removals")["by_length_e15"]
    short = record("shortest_returns")
    solo = sum(old[str((n, 0))] for n in (12, 14, 16)) * 10**5
    solo += sum(short["solo_e20"][str(n)][0] for n in (18, 20))
    assert Fr(1080704, 967086) * solo / 10**20 < Fr(".011163")
    assert short["solo_e12"][1] <= 959000000
    assert short["products"]["dressed_e12"][0] <= 10765000000
    assert short["products"]["dressed_e12"][1] <= 912000000
    assert sum(
        Fr(x) for x in (".00146", ".003352", ".002112", ".011163", ".007968", ".010765")
    ) == Fr(".036820")
    assert sum(Fr(x) for x in (".00231", ".000959", ".001384", ".000912")) == Fr(".005565")


# Inputs to the cubic in millionths. The four columns give magnetic cap,
# full trace, marked trace and slope on the empty coordinate.
RATES = {
    "J": (18294, 34859, 7890, 6782),
    "K": (11170, 46670, 5960, 1790),
    "Y": (9350, 12044, 2065, 13122),
    "polygon": (3720, 5127, 710, 10640),
    "leaf": (2639, 1813, 266, 15687),
    "theta": (2886, 5030, 599, 3737),
    "chain": (420, 727, 91, 4093),
    "bridge": (404, 208, 39, 17046),
    "four": (338, 1331, 142, 2969),
}


def gains(bits):
    ori.setup(bits)
    u = ori.u
    omega = (
        list(map(arb, ("0", "1", ".24", ".235", ".196", ".144", ".074", ".042", ".023")))
        + [arb(".012")] * 645
    )
    v = 2 * u**3
    A = v * arb(3888).sqrt()

    def B(i):
        return 2 * arb(6 * i).sqrt()

    def C(i):
        return (2 * v + v**3) * arb(6 * i).sqrt()

    def row(i):
        return A * omega[i] + B(i + 1) * omega[i + 1] + C(i + 2) * omega[i + 2]

    G = [arb(0)]
    for i in range(1, 649):
        x = A * row(i) + B(i) * row(i - 1)
        if i >= 2:
            x += C(i) * row(i - 2)
        G.append(1 + (1 + (arb("1.54") + 2 * arb("3.39")) / 3) * u**4 / ori.cc**2 * x / omega[i])
    return G


def budget(bits, rates=RATES, pn=674, mn=131970):
    G = gains(bits)
    H, p, m, s = arb(".31858"), arb(pn) / P, arb(mn) / P, arb(".20")

    def f(i):
        return p * i * 2 ** (i - 1)

    assert all(f(i) * G[i + 1] < f(i + 1) * G[i] for i in range(1, 648))
    assert f(8) < s * G[8] and s * G[9] < f(9) and H ** 4 > arb(".01030") and H ** 2 < m < s
    moves = []
    for i, cap in enumerate((12791, 753, 880, 772, 543, 318, 161, 71), 1):
        moves.append((f(i) / G[i], G[i] * cap / P, f(i) * cap / P, str(i)))
    cost = p * arb(".191773") + m * arb(".036820")
    for name, v in rates.items():
        d, T, U, a = [arb(x) / P for x in v]
        assert 0 < a < m and 0 < U < T
        moves.append((a, d, a * d, name))
        cost += a * T + (m - a) * U
    moves.sort(key=lambda z: z[0])
    X = Y = last = arb(0)
    pts = {}
    for a, x, y, name in moves + [(s, None, None, "H")]:
        assert last < a
        last = a
        if x is None:
            assert X < H
            Y += a * (H - X)
            X = H
        else:
            X += x
            Y += y
        assert X**3 < Y and H**3 < Y + m * (H - X), (name, X, Y, X**3 - Y, H**3 - Y - m * (H - X))
        pts[name] = [up(X, 10**10), -up(-Y, 10**10)]
    x, y = arb(".003045") / 3, arb(".005565")
    assert 2 * (x + y) + arb(".000454") + arb(".031") / arb("1.67219") < m
    raw = ((arb(".01030") - cost - 3 * x**2 - 2 * x * y - y**2) / m) * arb("1.67219") - arb(".000876")
    return dict(
        vertices=pts,
        order=[name for _, _, _, name in moves] + ["H"],
        raw_e12=-up(-raw, Q),
        normalized_e12=-up(-raw / arb("1.67219"), Q),
    )


def replay(folder, deep=False):
    d = Path(folder)
    remaining()
    inputs = reference({t: d / (t + ".test") for t in STEPS}, d)
    marks = total(160, d)
    assert marks == total(256, d)
    magnetic = {}
    for g in STEPS:
        p = d / ("poly0.dat" if g == "polygon" and not deep else g + ".dat")
        M = matrix(g, p, 160)
        assert M == matrix(g, p, 256)
        x, a, b, _ = RATES[g]
        assert M["cap_e12"] <= x * 10**6
        t, u = marks["group_e15"][g]
        assert t <= a * 10**9 and u <= b * 10**9
        magnetic[g] = M
    result = budget(160)
    assert result == budget(256)
    assert result["raw_e12"] >= 30020000000 and Fr(".01795") * Fr("1.67219") < Fr(".03002")
    return dict(
        cases=list(load(d)),
        sample_e12=inputs,
        magnetic=magnetic,
        traces=marks,
        rates_e6=RATES,
        cubic=result,
    )


def run(folder, deep=False):
    d = Path(folder)
    exe = d / "check"
    generate(d)
    prepare(d)
    subprocess.run(
        [
            "c++",
            "-std=c++17",
            "-Wall",
            "-Wextra",
            "-Werror",
            "-O3",
            "-fsanitize=undefined",
            "-fno-sanitize-recover=all",
            str(SOURCE),
            "-o",
            str(exe),
        ],
        check=True,
    )

    def calculate(tag, a, b, out, sample=False):
        cmd = [str(exe), tag, str(a), str(b)] + (["sample"] if sample else [])
        with (d / "inputs").open() as f, (d / out).open("w") as g:
            subprocess.run(cmd, stdin=f, stdout=g, check=True)

    for g, (a, b) in STEPS.items():
        calculate(g, a, b, g + ".test", True)
        if g == "polygon" and not deep:
            calculate(g, 0, 0, "poly0.dat")
        else:
            calculate(g, a, b, g + ".dat")
    return replay(d, deep)


def as_json(x):
    return json.dumps(x, sort_keys=True, indent=2) + "\n"


if __name__ == "__main__":
    ap = argparse.ArgumentParser()
    ap.add_argument("--deep", action="store_true")
    ap.add_argument("--write", action="store_true")
    args = ap.parse_args()
    with TemporaryDirectory() as d:
        data = run(d, args.deep)
    if args.deep:
        print("four-step polygon cap", data["magnetic"]["polygon"]["cap_e12"])
    else:
        text = as_json(data)
        if args.write:
            OUT.write_text(text)
        assert OUT.read_text() == text
    print("consistent at 160 and 256 bits", data["cubic"]["raw_e12"])
