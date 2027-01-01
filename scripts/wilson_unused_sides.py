"""Angular estimates for one- and two-square magnetic Gram matrices on 6^3."""

import argparse
import json
from collections import Counter
from functools import lru_cache
from itertools import combinations_with_replacement, product
from math import comb, prod, factorial
from pathlib import Path
from flint import arb
import wilson_staple_products as m
import wilson_magnetic_pairs as pairs
import wilson_magnetic_rows as single
import wilson_magnetic_hexagons as M
import wilson_two_slice_square as z
from wilson_eigenvalue_budget import record, extraction

if not __debug__:
    raise RuntimeError("Assertions required")
DATA = Path(__file__).resolve().parents[1] / "data/wilson_unused_sides.json"
SCALE = 10**10


def group_fees():
    R, P, N, err = single.local(m.kappa)
    U = z.char(1, 4 * m.B) + err(4)
    D = (
        (arb(".07902") + 9 * (m.B / m.b) ** 2 * arb(".02060")).sqrt()
        + err(6)
        + 2 * m.kappa / (1 - m.kappa**2).sqrt()
    )
    H = z.char(2, 4 * m.B) + err(4)
    g = arb(".00092")
    for i in range(1024):
        x = 4 * m.B * i / 1024
        y = 4 * m.B * (i + 1) / 1024
        if not i:
            assert y**6 / 24**4 < g
        else:
            assert z.char(2, y) ** 4 < g * x**2
    A = (g * m.B**2 * (4 + 12 * R)).sqrt().sqrt() + err(4)
    assert A < H and H < D and H < U

    @lru_cache(None)
    def fee(r, s, t):
        n = min(4, r + s + t)
        return min(
            z.up((P**i * N**j).sqrt().sqrt() * A**k * D ** (r - i) * U ** (s - j) * H ** (t - k))
            for i, j, k in product(range(r + 1), range(s + 1), range(t + 1))
            if i + j + k == n
        )

    return fee, list(map(z.up, [U, D, H, A]))


def angular_groups():
    p = M.F[0]
    detours = [tuple(path for f, path in M.st(e).items() if f != p) for e in sorted(p)]
    assert all(len(r) == 3 for r in detours)

    def options(cfg):
        paths = []
        skip = set()
        pre = 1
        for u, local in zip(cfg, detours):
            if not u:
                skip.update(e for g in local for e in g)
            elif u[0] == u[1]:
                paths.append((local[u[0]], True))
            else:
                paths.extend((local[i], False) for i in u)
                pre *= 2
        occ = Counter(e for a, _ in paths for e in a)
        choices = []
        for a, adj in paths:
            groups = [a[:1], a[1:2], a[2:]]
            if not adj:
                groups.extend([a[:2], a[1:]])
            q = []
            for g in groups:
                if any(occ[e] != 1 or e in skip for e in g):
                    continue
                assert any(set(g) <= f and set(a) <= f for f in M.G[g[0]])
                mask = sum(1 << m.FACE_ID[f] for f in set().union(*(M.G[e] for e in g)))
                q.append((mask, len(g) == 2, len(g) == 1 and not adj, adj))
            choices.append(q + [(0, False, False, False)])
        choices.sort(key=len)
        # Pareto frontier indexed by the number of pairs and single fundamentals.
        best = {}

        def visit(i, b, r, s, t):
            if i == len(choices):
                best[r, s] = max(best.get((r, s), -1), t)
                return
            for h, j, k, l in choices[i]:
                if not b & h:
                    visit(i + 1, b | h, r + j, s + k, t + l)

        visit(0, 0, 0, 0, 0)
        return pre, tuple(sorted((i, j, k) for (i, j), k in best.items()))

    configs = Counter()
    for cfg in product([()] + list(combinations_with_replacement(range(3), 2)), repeat=4):
        n = sum(bool(v) for v in cfg)
        pre, key = options(cfg)
        configs[n, key] += pre
    assert all(
        sum(t for (i, k), t in configs.items() if i == n) == comb(4, n) * 9**n for n in range(5)
    )
    return configs


def adjoint(configs):
    fee, lim = group_fees()
    bound = [0] * 5
    for (n, front), cnt in configs.items():
        bound[n] += cnt * min(fee(*p) for p in front)
    return [arb(x) / SCALE for x in bound], dict(adjoint_e10=bound, limits_e10=lim)


def mul(p, q):
    out = [arb(0) for _ in range(len(p) + len(q) - 1)]
    for i, x in enumerate(p):
        for j, y in enumerate(q):
            for k in range(abs(i - j), i + j + 1, 2):
                out[k] += x * y
    return out


def coefficients():
    _, _, _, err = single.local(m.kappa)

    # F^+ = (X-2u)(1+t X) v.
    def d(i):
        return (i + 1) * z.char(i) if i >= 0 else arb(0)

    def d1(i):
        return d(i - 1) + d(i + 1) if i >= 0 else arb(0)

    f = [
        abs(d1(i) - 2 * m.u * d(i) + m.t * (d1(i - 1) + d1(i + 1) - 2 * m.u * d1(i)))
        for i in range(13)
    ]
    pairs.constants()
    tail = 14 * 12**2 * (m.b / 2) ** 11 / factorial(12)
    E = f[0] + tail + err(12) * arb("3.810")
    U = z.char(1, 3 * m.B)
    assert E < arb(".002")
    F = [arb(0)] + f[1:]

    def norm(k, l):
        # k < 4. Angular means are taken on all the other sides of this face.
        p = [x * (z.char(i, 3 * m.B) / U) ** k for i, x in enumerate(F)]
        t = mul(p, p)
        if l == 4:
            t = mul(t, t)
        value = t[0] + sum(
            (i + 1) * x * (z.char(i, 3 * m.B) + err(3)) ** (4 - k) for i, x in enumerate(t) if i
        )
        return value.sqrt() if l == 2 else value.sqrt().sqrt()

    return E, norm


def fees(moments, adj):
    E, norm = coefficients()
    m.extra(moments)
    out = {}
    info = {}
    for l, h, s in [(2, arb(".04970"), arb(".0364")), (4, arb(0), arb(".01229"))]:
        P = [
            sum(comb(k, i) * s**i * h ** (k - i) * moments[i] for i in range(k + 1)) for k in range(5)
        ]
        A = sum(s**i * h ** (4 - i) * adj[i] for i in range(5))
        Q = (P[4] + 3 * A) / 4
        assert Q < P[4]
        F = [E + norm(k, l) * P[k] ** (arb(1) / l) for k in range(4)]
        F.append(arb(".002") + arb("1.767") * Q ** (arb(1) / l) + arb(".050") * P[4] ** (arb(1) / l))
        out[l] = F
        info[str(l)] = dict(
            prices_e10=list(map(z.up, F)), P_e10=list(map(z.up, P)), adj_e10=z.up(A), q_e10=z.up(Q)
        )
    return out, info


def magnetic(bits, lines, configs):
    m.setup(bits)
    ref = record("staple_products")["mixed"]
    S = [arb(v) / SCALE for v in ref["S_e10"]]
    adj, info = adjoint(configs)
    f, info["fees"] = fees(S, adj)
    beta1 = m.beta_single(f)
    mat = m.beta_pair(f, lines)
    beta2 = arb(mat["cap_e10"]) / SCALE
    info["matrix"] = mat
    info["d"] = powers(beta1, beta2)
    return info


def powers(beta1, beta2):
    R = arb("3.39")
    out = [beta1, beta2]
    for k in range(3, 9):
        term = (k - 2) * R ** (k - 1) * (arb("22.491422") - 9 * R - 1).exp() / (9 - (k - 1) / R)
        out.append((2 * beta2 * R ** (k - 2) + term) / factorial(k))
    return dict(beta_e10=list(map(z.up, out)), caps_e10=[z.up(x / arb(".97796") ** 2) for x in out])


def test(caps):
    u = m.u
    sig = list(map(arb, ("1.54", "3.39")))
    eps = list(map(arb, (".0113", ".0134")))
    margins = [extraction(s, e) for s, e in zip(sig, eps)]
    jj = [1 + 1 / s + e for s, e in zip(sig, eps)]
    c = 1 + 4 * u**6
    marked = record("marked_faces")
    M0 = [
        [arb(x) * e / SCALE * u**6 / arb(".97796") ** 2 for e, x in zip(jj, row)]
        for row in marked["diagonal"]["gram_e10"]
    ]
    (a, b), (c1, d) = M0
    cap = (a + d + ((a - d) ** 2 + 4 * b * c1).sqrt()) / 2
    scalar = 1296 * u**6 * arb("1.080704") / (arb(".967086") * c**2)
    scale = [scalar * jj[0], 2 * scalar * jj[1]]
    tr = sum(
        v * (arb(marked["paths_e10"][k]) / SCALE) ** 2 for v, k in zip(scale, ["(3, 0)", "(1, 2)"])
    )
    mk = sum(v * arb(x) / SCALE for v, x in zip(scale, marked["prices_e10"]))
    J, T, N = map(arb, (".018294", ".034859", ".007890"))
    assert cap < J and tr < T and mk < N, (cap, tr, mk)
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
        G.append(1 + (1 + (sig[0] + 2 * sig[1]) / 3) * m.w / c**2 * x / omega[i])
    D = [arb(x) / 10**6 for x in (12791, 753, 880, 772, 543, 318, 161, 71)]
    assert len(caps) == 8 and all(x < y * SCALE for x, y in zip(caps, D)), caps
    p, q, r, t, l = map(arb, (".000516", ".002924", ".010917", ".019942", ".13725"))

    def f(i):
        return p * i * 2 ** (i - 1)

    assert all(f(i) * G[i + 1] < f(i + 1) * G[i] for i in range(1, 648))
    assert 0 < q < r < t < l
    s = arb(".15")
    for i, price in ((3, q), (4, r), (5, t), (8, s)):
        assert f(i) < price * G[i] and price * G[i + 1] < f(i + 1)
    moves = [(G[i] * D[i - 1], f(i) * D[i - 1]) for i in range(1, 9)]
    for j, y, price in ((3, J, q), (5, arb(".03215"), r), (7, arb(".00935"), t)):
        moves.insert(j, (y, y * price))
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
        xu, yl = z.up(X), -z.up(-Y)
        XU, YL = arb(xu) / SCALE, arb(yl) / SCALE
        assert XU**3 < YL and H**3 < YL + l * (H - XU), (XU, YL, XU**3 - YL, H**3 - YL - l * (H - XU))
        pts.append([xu, yl])
    x, y = arb(".003045") / 3, arb(".00231")
    cost = p * arb(".191773") + q * T + (l - q) * N
    cost += (
        r * arb(".04667") + (l - r) * arb(".00596") + t * arb(".012044") + (l - t) * arb(".002065")
    )
    cost += l * (arb(".00146") + arb(".003352") + arb(".007614"))

    def left(price, wind):
        total = cost + l * price + 3 * x**2 + 2 * x * wind + wind**2
        return (arb(".01030") - total) * arb("1.67219") / l - arb(".000876")

    raw = []
    for a, b in [("0", "0"), (".025425", ".001098"), (".007968", ".001384"), (".033393", ".002482")]:
        delta = y + arb(b)
        res = left(arb(a), delta)
        assert (
            0 < res < arb(".08")
            and 2 * (x + delta) + arb(".000454") + arb(".081") / arb("1.67219") < l
        )
        raw.append(-z.up(-res))
    assert raw[-1] > 109000000
    return dict(
        J_e10=list(map(z.up, [cap, tr, mk])),
        margins=margins,
        vertices_e10=pts,
        gains_e10=list(map(z.up, G[1:10])),
        raw_low_e10=raw,
    )


def replay(lines):
    configs = angular_groups()

    def run(bits):
        out = magnetic(bits, lines, configs)
        out["test"] = test(out["d"]["caps_e10"])
        return out

    data = run(160)
    assert data == run(256)
    return data


if __name__ == "__main__":
    p = argparse.ArgumentParser()
    p.add_argument("--write", action="store_true")
    args = p.parse_args()
    data = replay(pairs.compute_rows())
    if args.write:
        DATA.write_text(json.dumps(data, indent=2, sort_keys=True) + "\n")
    assert data == json.loads(DATA.read_text())
    print(data["d"], data["test"])
