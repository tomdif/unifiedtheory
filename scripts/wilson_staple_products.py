"""Mixed products of three-staple fields, one through four sides of a deleted face."""

from collections import Counter
from functools import lru_cache
from itertools import combinations, product
from math import prod, factorial
from pathlib import Path
from flint import arb, ctx
import wilson_magnetic_hexagons as M
import wilson_magnetic_pairs as pairs
import wilson_magnetic_rows as single
import wilson_two_slice_square as z
from wilson_eigenvalue_budget import record
import json

DATA = Path(__file__).resolve().parents[1] / "data/wilson_staple_products.json"
if not __debug__:
    raise RuntimeError("Assertions required")


def groups(paths):
    # For each detour, choose a consecutive pair, a single, or nothing.
    n = len(paths)
    occ = Counter(e for p in paths for e in p)
    choices = []
    for path in paths:
        options = [path[:2], path[1:], path[:1], path[1:2], path[2:]]
        opts = []
        for g in options:
            if any(occ[e] != 1 for e in g):
                continue
            assert any(set(g) <= f and set(path) <= f for f in M.G[g[0]])
            mask = sum(1 << FACE_ID[f] for f in set().union(*(M.G[e] for e in g)))
            opts.append((mask, len(g) == 2, len(g) == 1))
        choices.append(opts + [(0, False, False)])
    # Pareto frontier of counts of disjoint groups.
    best = [-1] * (n + 1)
    choices.sort(key=len)

    def dfs(i, used, r, s):
        if any(v >= s + n - i for v in best[r + n - i :]):
            return
        if i == n:
            best[r] = max(best[r], s)
            return
        for b, j, k in choices[i]:
            if not b & used:
                dfs(i + 1, used | b, r + j, s + k)

    dfs(0, 0, 0, 0)
    return tuple((j, y) for j, y in enumerate(best) if y >= 0 and y > max(best[j + 1 :], default=-1))


FACE_ID = {f: i for i, f in enumerate(M.F)}


def possibilities():
    p = M.F[0]
    t = {e: tuple(v for q, v in M.st(e).items() if q != p) for e in p}
    assert all(len(s) == 3 for s in t.values())
    out = {}
    for k in (2, 3, 4):
        H = []
        for A in combinations(sorted(p), k):
            h = Counter()
            for cfg in product(*(combinations(t[e], 2) for e in A)):
                h[groups(tuple(u for g in cfg for u in g))] += 1
            H.append(h)
            assert sum(h.values()) == 3**k
        out[k] = H
    return out


def setup(bits):
    global b, u, w, t, B, kappa, c0
    ctx.prec = bits
    b = z.B = arb(102) / 100
    u = z.char(1)
    w = u**4
    t = 2 * u * w
    kappa = 2 * t
    B = b + 2 * kappa
    c0 = 1 + 2 * t * (2 * u) + t**2 * (1 + 3 * z.char(2))
    z.Fields.coeffs.cache_clear()


def mixed(stats):
    from math import comb

    R, P, N, loss = single.local(kappa)
    U = z.char(1, 4 * B) + loss(4)
    D = (
        (arb(".07902") + 9 * (B / b) ** 2 * arb(".0206")).sqrt()
        + loss(6)
        + 2 * kappa / (1 - kappa * kappa).sqrt()
    )
    I = [arb(1), 3 * R]

    @lru_cache(None)
    def price(front):
        fees = []
        for i, j in front:
            n = min(i + j, 4)
            for p in range(max(0, n - j), min(i, n) + 1):
                q = n - p
                fees.append(z.up((P**p * N**q).sqrt().sqrt() * D ** (i - p) * U ** (j - q)))
        return min(fees)

    for k in (2, 3, 4):
        I.append(arb(max(sum(n * price(f) for f, n in h.items()) for h in stats[k])) / 10**10)
    S = [sum(comb(k, i) * I[i] * 2**i * 3 ** (k - i) for i in range(k + 1)) for k in range(5)]
    return S, dict(
        group_sup_e10=[z.up(D), z.up(U)],
        mixed_e10=list(map(z.up, I)),
        S_e10=list(map(z.up, S)),
        fronts={
            k: [sorted([list(map(list, f)), n] for f, n in h.items()) for h in hist]
            for k, hist in stats.items()
        },
    )


def extra(S):
    from math import comb

    # Envelopes h_l(s) on the whole allowed interval.
    g = arb(".01229")
    a, d = arb(".04970"), arb(".0364")
    assert B**4 * (arb(9) / 4096) / 256 < g
    for i in range(4096):
        x, y = arb(9) * i / 4096, arb(9) * (i + 1) / 4096
        v = z.char(1, B * y.sqrt())
        assert v * v < a + d * x
        assert not i or v**4 < g * x
    _, _, _, loss = single.local(kappa)
    v = arb(".39451")
    assert single.variance(kappa, loss) > v
    L = arb("1.767")
    assert L < 2 * (z.alpha(1) + t * z.alpha(2))
    out = {}
    fees = {}
    for l, h, s in ((2, a, d), (4, arb(0), g)):
        sub = 3 * v * (s + h / 9)
        assert h + 3 * s > sub

        def total(k):
            return sum(comb(k, i) * s**i * h ** (k - i) * S[i] for i in range(k + 1))

        x = [total(k) for k in range(5)]
        y = [x[k] - sub * x[k - 1] for k in range(1, 5)]
        assert all(z0 > 0 for z0 in y)
        f = [arb(pairs.F[0]) / 1000]
        for k in range(1, 5):
            hi = arb(pairs.F[k]) / 1000 - L
            assert hi > 0
            f.append(arb(".002") + L * y[k - 1] ** (arb(1) / l) + hi * x[k] ** (arb(1) / l))
        fees[l] = f
        out[l] = dict(
            power_e10=list(map(z.up, x)), angular_e10=list(map(z.up, y)), F_e10=list(map(z.up, f))
        )
    return fees, out


def beta_single(fees):
    _, counts = single.geom(6)
    assert counts == {(4, 4): 585, (3, 4): 28, (3, 3): 24, (2, 2): 10}
    D = [arb(x) / 1000 for x in pairs.D]
    f = fees[2]
    return w * (D[4] / c0 + sum(n * f[i] * f[j] for (i, j), n in counts.items()) / c0**2)


def beta_pair(fees, lines):
    pairs.constants()
    D = [arb(x) / 1000 for x in pairs.D]

    def cost(n, code):
        q = [code // 5**i % 5 for i in range(n)]
        h = prod(D[j] for j in q[: 4 - n])
        if n > 2:
            h *= prod(fees[2 * n - 4][j] for j in q[4 - n :])
        return z.up(h / c0**n)

    table = {(n, c): cost(n, c) for n, c in sorted(set((x[3], x[5]) for x in lines))}
    vals = [[0] * 4 for _ in range(648)]
    kind = {}
    counts = Counter()
    for i, r, g, n, _, c, num in lines:
        assert kind.setdefault(i, r) == r
        vals[i][g] += num * table[n, c]
        counts[i, n] += num
        counts[i, g + 6] += num
    freq = [585, 28, 24, 10]
    assert Counter(kind.values()) == Counter(dict(enumerate(freq)))
    for i in range(1, 648):
        assert [counts[i, j] for j in (2, 3, 4)] == [1, 1292, 208335]
        assert all(counts[i, g + 6] == 324 * freq[g] for g in range(4))
    top = [
        [z.up(w**2 * max(vals[i][g] for i in kind if kind[i] == r) / 10**10) for g in range(4)]
        for r in range(4)
    ]
    v0 = [1] * 4
    for i in range(20):
        x = [sum(a * b for a, b in zip(row, v0)) for row in top]
        v0 = [1 + 10**6 * y // max(x) for y in x]
    rows = [(sum(a * b for a, b in zip(row, v0)) + t0 - 1) // t0 for row, t0 in zip(top, v0)]
    return dict(
        table_e10=top,
        vector=v0,
        rows_e10=rows,
        cap_e10=max(rows),
        prices_e10={str(k): x for k, x in table.items()},
    )


def degrees5(y1, y2):
    R = arb("3.18")
    K = arb("22.491422")
    out = [y1, y2]
    for k in range(3, 6):
        term = (k - 2) * R ** (k - 1) * (K - 9 * R - 1).exp() / (9 - (k - 1) / R)
        out.append((2 * y2 * R ** (k - 2) + term) / factorial(k))
    return dict(beta_e10=list(map(z.up, out)), caps_e10=[z.up(x / arb(".97796") ** 2) for x in out])


def magnetic(bits, lines, opt):
    setup(bits)
    S, v = mixed(opt)
    ff, e = extra(S)
    y1 = beta_single(ff)
    p = beta_pair(ff, lines)
    d = degrees5(y1, arb(p["cap_e10"]) / 10**10)
    return dict(mixed=v, envelope=e, pairs=p, magnetic=d)


def combined(d):
    from wilson_eigenvalue_budget import extraction

    sig = [arb(1), arb("2.15")]
    eps = [arb(".011"), arb(".013")]
    margins = [extraction(v, e) for v, e in zip(sig, eps)]
    jj = [1 + 1 / v + e for v, e in zip(sig, eps)]
    c = 1 + 4 * u**6
    q0 = record("marked_faces")
    mat = [
        [arb(x) * e / 10**10 * u**6 / arb(".97796") ** 2 for e, x in zip(jj, row)]
        for row in q0["diagonal"]["gram_e10"]
    ]
    a0, b0 = mat[0]
    c1, d1 = mat[1]
    cap = (a0 + d1 + ((a0 - d1) ** 2 + 4 * b0 * c1).sqrt()) / 2
    common = 1296 * u**6 * arb("1.080704") / (arb(".967086") * c**2)
    scale = [common * jj[0], 2 * common * jj[1]]
    tr = sum(v * (arb(q0["paths_e10"][k]) / 10**10) ** 2 for v, k in zip(scale, ["(3, 0)", "(1, 2)"]))
    mk = sum(v * arb(x) / 10**10 for v, x in zip(scale, q0["prices_e10"]))
    J, T0, N0 = map(arb, (".020782", ".039705", ".009019"))
    assert cap < J and tr < T0 and mk < N0
    omega = list(map(arb, ("0", "1", ".435", ".348", ".219", ".164", ".017"))) + [arb(".027")] * 645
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
        G.append(1 + (1 + (sig[0] + 2 * sig[1]) / 3) * w / c**2 * x / omega[i])
    D = list(map(arb, (".01992", ".003934", ".004338", ".003594", ".002385")))
    assert all(x < y * 10**10 for x, y in zip(d["caps_e10"], D))
    p, q, r, t0, m = map(arb, (".004811", ".000477", ".014935", ".028394", ".14998"))

    def f(i):
        return p * i * 2 ** (i - 1)

    assert all(f(i) * G[i + 1] < f(i + 1) * G[i] for i in range(1, 648))
    assert 0 < q < r < t0 < m and q * G[1] < f(1)
    assert f(2) < r * G[2] and r * G[3] < f(3)
    assert f(3) < t0 * G[3] and t0 * G[4] < f(4)
    s = arb(".16")
    assert f(5) < s * G[5] and s * G[6] < f(6)
    moves = [(G[i] * D[i - 1], f(i) * D[i - 1]) for i in range(1, 6)]
    for j, y, price in ((0, J, q), (3, arb(".03215"), r), (5, arb(".00935"), t0)):
        moves.insert(j, (y, y * price))
    H = arb(".31858")
    assert H**4 > arb(".01030") and H ** 3 < m * H
    pts = []
    X = Y = arb(0)
    for x, y in moves + [(None, None)]:
        if x is None:
            assert X < H
            Y += s * (H - X)
            X = H
        else:
            X += x
            Y += y
        xu = z.up(X)
        yl = -z.up(-Y)
        XU, YL = arb(xu) / 10**10, arb(yl) / 10**10
        assert XU**3 < YL and H**3 < YL + m * (H - XU), (X, Y, XU**3 - YL, H**3 - YL - m * (H - XU))
        pts.append([xu, yl])
    x, y = arb(".003045") / 3, arb(".00231")
    cost = p * arb(".191773") + q * T0 + (m - q) * N0
    cost += r * arb(".04667") + (m - r) * arb(".005960")
    cost += t0 * arb(".012044") + (m - t0) * arb(".002065")
    cost += m * (arb(".00146") + arb(".003352") + arb(".007614")) + 3 * x * x + 2 * x * y + y * y
    raw = (arb(".01030") - cost) * arb("1.67219") / m - arb(".000876")
    assert 2 * (x + y) + arb(".000454") + arb(".05") / arb("1.67219") < m and raw > arb(".04414")
    return dict(
        margins=margins,
        gram_e10=[[z.up(x) for x in row] for row in mat],
        J_e10=[z.up(x) for x in (cap, tr, mk)],
        gains_e10=list(map(z.up, G[1:7])),
        vertices_e10=pts,
        raw_low_e10=-z.up(-raw),
    )


def main():
    import argparse

    parser = argparse.ArgumentParser()
    parser.add_argument("--write", action="store_true")
    args = parser.parse_args()
    opt = possibilities()
    lines = pairs.compute_rows()

    def run(bits):
        out = magnetic(bits, lines, opt)
        out["combined"] = combined(out["magnetic"])
        return out

    out = run(160)
    assert out == run(256)
    data = json.dumps(out, indent=2, sort_keys=True) + "\n"
    if args.write:
        DATA.write_text(data)
    assert data == DATA.read_text()
    print(out["magnetic"], out["combined"])


if __name__ == "__main__":
    main()
