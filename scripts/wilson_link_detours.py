"""Sharp magnetic Schur bound by exact directed detours on the spatial cube."""

from fractions import Fraction as Fr
from itertools import permutations, product
from pathlib import Path
from tempfile import TemporaryDirectory
import subprocess, json, argparse
from flint import arb
import wilson_loop_orbits as orb
import wilson_link_dilation as dil
from wilson_link_dilation import up

if not __debug__:
    raise RuntimeError("Use python without -O")

OUT = Path(__file__).resolve().parents[1] / "data/wilson_link_detours.json"
SRC = Path(__file__).with_suffix(".cpp")
DEPTH = 8
P = 10**6
Q = 10**12


def costs(row):
    n = row[0]
    ell = 1 + arb(n) / 1000
    s = orb.b + 2 * orb.beta
    dil.b = s
    try:
        pairs = [dil.face(ell, m, n) for m in range(1, 5)]
    finally:
        dil.b = orb.b
    x = s
    total = arb(0)
    q = []
    for B, C in pairs:
        assert x < B < arb("1.45")
        step = (B - x) / 32
        for j in range(1, 33):
            total += step * orb.sp_pressure(x + j * step)
        x = B
        q.append(total + C)
    env = dil.angular(*row)
    wt = [
        (4 * q[0] + i * (q[1] - 2 * q[0]) / 2).exp() * dil.smooth0(env, i * s).sqrt()
        for i in range(5)
    ]
    W = wt[0]
    f = max(up((wt[i] / W) ** (arb(2) / i), 10**8) for i in range(1, 5))
    assert all(wt[i] ** 2 < W**2 * (arb(f) / 10**8) ** i for i in range(1, 5))
    return [up(W, 10**8), f, up((q[2] - 3 * q[0]).exp(), 10**8), up((q[3] - 4 * q[0]).exp(), 10**8)]


def prices(bits):
    orb.setup(bits)
    assert orb.r0**2 * (1 - dil.c(1, arb("4.35")) ** 2) > arb(".525")
    # b=51/50 and beta=141/10000 in the orbit calculation.
    assert all(
        abs(orb.b + (2 - i) * orb.beta - arb(262050 - 3525 * i) * 4 / P) < arb("1e-40")
        for i in range(3)
    )
    return {r[0]: costs(r) for r in dil.ENVELOPES}


def moment_table():
    def upper(x):
        return (x.numerator * P + x.denominator - 1) // x.denominator

    for d in range(5):
        A = Fr(21 * d, 40)
        c = [Fr(1), A / 8, A**2 / 192, A**3 / 9216]
        h = [sum(y * 4 / (4 + m + 2 * j) for j, y in enumerate(c)) / sum(c) for m in range(DEPTH + 1)]
        yield [upper(h[0])] + [upper(v / u) for u, v in zip(h, h[1:])]


def stabilizer(A):
    # Any symmetry sends the origin to an endpoint of a link of A.
    pts = [(i // 108, i // 18 % 6, i // 3 % 6) for i in range(648)]
    V = {v for e in A for v in (pts[e], orb.step(pts[e], 1 + e % 3))}
    for p in permutations((1, 2, 3)):
        for signs in product((-1, 1), repeat=3):
            directions = [k * z for k, z in zip(p, signs)]
            for t in sorted(V):

                def tr(e):
                    v = list(t)
                    for d, x in zip(directions, pts[e]):
                        i = abs(d) - 1
                        v[i] = (v[i] + (1 if d > 0 else -1) * x) % 6
                    return orb.edge(v, directions[e % 3])

                if {tr(e) for e in A} == A:
                    g = tuple(tr(e) for e in range(648))
                    assert len(set(g)) == 648
                    yield g


def cases(data):
    V = [orb.columns(r["word"]) for r in data]
    assert len(set().union(*V)) == 45576
    for i, r in enumerate(data):
        A = orb.edges(r["word"])
        group = list(stabilizer(A))
        assert A in V[i] and len(group) * len(V[i]) == 48 * 216
        for j, S in enumerate(V):
            if (len(S), j) < (len(V[i]), i):
                continue
            left = S.copy()
            for B in sorted(tuple(sorted(x)) for x in S):
                if frozenset(B) not in left:
                    continue
                imgs = {frozenset(g[e] for e in B) for g in group}
                assert frozenset(B) in imgs and imgs <= left
                left.difference_update(imgs)
                yield [i, j, len(imgs), len(A), len(B), *sorted(A), *B]
            assert not left


def inputs(base, rows, data, path):
    sizes = {}
    with path.open("w") as f:

        def put(*x):
            print(*x, file=f)

        put(DEPTH, P, Q, len(rows))
        for x in moment_table():
            put(*x)
        for r in (base, rows):
            for v in r.values():
                put(*v)
        for p in orb.FACES:
            put(*sorted(p))
        for row in cases(data):
            put(*row)
            i, j = row[:2]
            sizes[i, j] = sizes.get((i, j), 0) + 1
        put(-1)
    assert len(sizes) == 78
    return sizes


def matrix(bits, data, sums):
    orb.setup(bits)
    entries = []
    for i, u in enumerate(data):
        row = []
        for j, v in enumerate(data):
            loss = sum(u["faces"]) + sum(v["faces"])
            pref = orb.u ** len(v["word"]) / arb(".97796") ** 2 / orb.cc ** (arb(loss) / 2)
            a = arb(sums[i, j]) if (i, j) in sums else arb(sums[j, i]) * v["count"] / u["count"]
            row.append(up(pref * 4 * a / Q, 10**10))
        entries.append(row)
    vec = [1] * len(data)
    for _ in range(22):
        y = [sum(a * v for a, v in zip(row, vec)) for row in entries]
        vec = [1 + t * 10**8 // max(y) for t in y]
    cap = max((sum(a * x for a, x in zip(row, vec)) + t - 1) // t for row, t in zip(entries, vec))
    return dict(matrix_e10=entries, vector=vec, cap_e10=cap)


def result(data, src, out, rows, depth):
    counts = {}
    sums = {}
    with src.open() as f, out.open() as g:
        for _ in range(1 + 5 + 2 * len(rows) + 648):
            next(f)
        for line in f:
            if line.strip() == "-1":
                break
            i, j, m, v = map(int, next(g).split())
            assert list(map(int, line.split()[:3])) == [i, j, m] and 0 < v <= Q
            sums[i, j] = sums.get((i, j), 0) + v * m
            counts[i, j] = counts.get((i, j), 0) + m
        assert not f.read().strip() and not g.read().strip()
    assert len(sums) == 78 and all(counts[i, j] == data[j]["count"] for i, j in sums)
    r = matrix(160, data, sums)
    assert r == matrix(256, data, sums)
    r["depth"] = depth
    r["terminal_e8"] = {str(k): v for k, v in rows.items()}
    r["moments_e6"] = list(moment_table())
    r["rows_e12"] = [[i, j, sums[i, j]] for i, j in sorted(sums)]
    return r


def prepare(src):
    data = orb.census()
    rows = prices(160)
    assert rows == prices(256)
    base = {r[0]: orb.magnet_costs(r) for r in dil.ENVELOPES}
    assert sum(inputs(base, rows, data, src).values()) == 116742
    return data, rows


def run(depth):
    with TemporaryDirectory() as tmp:
        exe, src, out = [Path(tmp) / x for x in ("det", "cases", "out")]
        data, rows = prepare(src)
        subprocess.run(
            [
                "c++",
                "-std=c++17",
                "-O3",
                "-fsanitize=undefined",
                "-fno-sanitize-recover=undefined",
                str(SRC),
                "-o",
                str(exe),
            ],
            check=True,
        )
        with src.open() as f, out.open("w") as g:
            subprocess.run([str(exe), str(depth)], stdin=f, stdout=g, check=True)
        return result(data, src, out, rows, depth)


def budget(bits, strings):
    orb.setup(bits)
    u = orb.u
    K, p, q, r, t, l = map(arb, strings)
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
        G.append(1 + (1 + (arb("1.54") + 2 * arb("3.39")) / 3) * u**4 / orb.cc**2 * x / omega[i])
    D = [arb(x) / 10**6 for x in (12791, 753, 880, 772, 543, 318, 161, 71)]

    def f(i):
        return p * i * 2 ** (i - 1)

    assert all(f(i) * G[i + 1] < f(i + 1) * G[i] for i in range(1, 648))
    J, T, M = map(arb, (".018294", ".034859", ".007890"))
    s = arb(".15")
    assert 0 < r < q < t < l < s
    j_pos = 3 if q * G[4] < f(4) else 4
    for i, price in ((2, r), (j_pos, q), (4, t), (8, s)):
        assert f(i) < price * G[i] and price * G[i + 1] < f(i + 1)
    moves = [(G[i] * D[i - 1], f(i) * D[i - 1]) for i in range(1, 9)]
    for i, x, price in ((2, K, r), (1 + j_pos, J, q), (6, arb(".00935"), t)):
        moves.insert(i, (x, x * price))
    H = arb(".31858")
    assert H**4 > arb(".01030") and H ** 3 < l * H
    X = Y = arb(0)
    pts = []
    for x, y in moves + [(None, None)]:
        if x is None:
            assert X < H
            Y += s * (H - X)
            X = H
        else:
            X += x
            Y += y
        assert X**3 < Y and H**3 < Y + l * (H - X), (X, Y, Y - X**3, Y + l * (H - X) - H**3)
        pts.append([up(X, 10**10), -up(-Y, 10**10)])
    x = arb(".003045") / 3
    y = arb(".004792")
    cost = p * arb(".191773") + q * T + (l - q) * M
    cost += (
        r * arb(".04667") + (l - r) * arb(".00596") + t * arb(".012044") + (l - t) * arb(".002065")
    )
    cost += l * (arb(".00146") + arb(".003352") + arb(".007614") + arb(".033393"))
    cost += 3 * x**2 + 2 * x * y + y**2
    raw = (arb(".01030") - cost) * arb("1.67219") / l - arb(".000876")
    assert 0 < raw < arb(".03") and 2 * (x + y) + arb(".000454") + arb(".031") / arb("1.67219") < l
    return dict(
        rates=strings,
        vertices_e10=pts,
        raw_low_e10=-up(-raw, 10**10),
        normalized_low_e10=-up(-raw / arb("1.67219"), 10**10),
    )


RATES = [".01360", ".000549", ".006569", ".002349", ".011239", ".12831"]


EIGHT = [".01120", ".000579", ".005800", ".002005", ".010376", ".12718"]


def finish(r):
    rates = RATES if r["depth"] == 7 else EIGHT
    assert r["cap_e10"] <= int(Fr(rates[0]) * 10**10)
    r["test"] = budget(160, rates)
    assert r["test"] == budget(256, rates)
    return r


if __name__ == "__main__":
    parser = argparse.ArgumentParser()
    parser.add_argument("--eight", action="store_true")
    extra = parser.parse_args().eight
    check = finish(run(8 if extra else 7))
    path = OUT.with_name("wilson_link_detours_eight.json") if extra else OUT
    assert check == json.loads(path.read_text())
    print(check["cap_e10"], check["test"])
