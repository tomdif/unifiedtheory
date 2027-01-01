"""Cyclic words with every four-step word meeting another on a link."""

import argparse
from collections import Counter
from fractions import Fraction as F
from itertools import combinations, product
import json
from math import factorial, comb
from pathlib import Path
from flint import arb
import wilson_link_dilation as dil
from wilson_occupied_tail import companion

if not __debug__:
    raise RuntimeError("Run without -O")
OUT = Path(__file__).resolve().parents[1] / "data/wilson_routed_squares.json"
DEG = 298
UNIT = 10**24
WS, WT = 167761, 178532
T = 967413
Q = F(83, 100)
RHO = F(1080704, 967086)


def ceil(x):
    return -(-x.numerator // x.denominator)


def price(bits):
    dil.setup(bits)
    ell = arb(1015) / 1000
    b, u = dil.b, dil.u
    A, _ = dil.costs(ell, 15)
    v = A[4] + 8 * A[0]
    delta = A[1] - 2 * A[0]
    g = (2 * (A[2] - 3 * A[0])).exp()
    h = (2 * (A[3] - 4 * A[0])).exp()
    env = dil.angular(15, 511423, 295704, 396127, 8967)
    assert 15 not in dil.HARMONICS
    dil.HARMONICS[15] = (239582, 417148, 9493)
    try:
        J, K = dil.temporal(15, env)
    finally:
        del dil.HARMONICS[15]
    R = dil.adjoint(ell)
    x, r = dil.high(ell)
    raw = [(v + i * delta).exp() for i in range(5)]
    B = [u * cost * dil.smooth_square(J, i * b) for i, cost in enumerate(raw)]
    C = [u * cost * dil.smooth_square(K, i * b) for i, cost in enumerate(raw)]
    M = [u * cost * dil.smooth0(env, (1 + i) * b) for i, cost in enumerate(raw)]
    W, f = arb(149742245) / 10**9, arb(1058137965) / 10**9
    t = arb(T) / 10**6
    a, beta = arb(1064844) / 10**6, arb(1090420) / 10**6
    straight = arb(10006) / 10000
    assert W * f * f * straight < arb(WS) / 10**6 and W * f * f * a < arb(WT) / 10**6
    assert 1 < straight < a and f > 1 and beta > 1
    assert g < f * f.sqrt() * a**2 and h < f**2 * a**4 * beta
    e = arb(1246) / 1000
    rawprice = []
    for i, cost in enumerate(raw):
        U = cost / (f ** (arb(i) / 2))
        assert B[i] < W * f ** (arb(i) / 2) and C[i] < t * W * f ** (arb(i) / 2)
        assert M[i] < W * f ** (arb(i) / 2)
        P = 6 * dil.c(2, b) / 4 * R * U / (W * t) ** 2
        L = 24 * dil.c(3, b) / 8 * x * U * (r / (W * t)) ** 3
        assert P < e and L < e**2
        rawprice.append([dil.up(j) for j in (M[i], B[i], C[i], P, L)])
    Y = b * r / (4 * W * t)
    assert Y < e and r > 0
    return dict(rows_e9=rawprice, g_h_growth_e9=[dil.up(j) for j in (g, h, Y)])


def mark_check():
    # Sum over the choices of a marked singleton or pair at a site.
    def D(m):
        return F(2**m, factorial(m + 1))

    ans = []
    for m in range(4):
        for q in range(4):
            choices = q if m == 1 else comb(q, 2) if m == 0 else 0
            r = D(m + q) / D(m) * (1 + F(choices, 2))
            assert r <= 1
            ans.append(str(r))
    assert D(2) == F(2, 3) and (1 - D(2)) / D(2) == F(1, 2)
    return ans


def vertex():
    # Vertex types modulo permutation and reversal of axes.
    types = [
        [0, 1],
        [0, 2],
        [0, 1, 2],
        [0, 2, 4],
        [0, 1, 2, 3],
        [0, 1, 2, 4],
        list(range(5)),
        list(range(6)),
    ]

    def sig(V):
        return tuple(sorted(Counter(i // 2 for i in V).values()))

    assert {sig(t) for t in types} == {sig(t) for j in range(2, 7) for t in combinations(range(6), j)}
    assert len({sig(t) for t in types}) == len(types)
    f = F(1058137965, 10**9)
    a, beta = F(1064844, 10**6), F(1090420, 10**6)
    e = F(1246, 1000)
    s = F(10006, 10000)
    table = []
    for v in types:
        d = len(v)
        cs = [(i, j) for i, j in combinations(v, 2) if i // 2 != j // 2]
        c = len(cs)
        maxpower = 0
        cases = 0
        for j in range(c + 1):
            for ps in combinations(cs, j):
                cases += 1
                load = Counter(t for p in ps for t in p)
                power = sum(12 // (1 + (load[i] >= 2) + (load[k] >= 2)) for i, k in ps)
                if d == 2:
                    power = 3 * len(ps)
                if d == 4 and power > 20:
                    assert len(ps) == 2 and len(load) == 4 and max(load.values()) == 1
                    # Another high endpoint or an extra unused corner at the join.
                    assert beta ** (24 - 20) <= a ** (12 * (c - 2))
                    power = 20
                maxpower = max(power, maxpower)
        record = []
        assert 2 * e / (101 * f * f * s) < Q
        for m in range(max(2, (d + 1) // 2), 100):
            turns = 0
            if (d, m) == (3, 2):
                turns = c - 1
            if (d, m, c) == (4, 2, 5) or (d, m) == (5, 3):
                turns = 1
            # Twelfth power removes all roots.
            factor = (
                F(2**m, factorial(m + 1)) * f ** (d - 2 * m) * a ** (c - turns) * s ** (turns - m)
            ) ** 12
            factor *= beta**maxpower * e ** (6 * (2 * m - d))
            assert factor <= 1
            if d < 2 * m:
                assert factor <= Q ** (12 * (m - 1))
            if m <= 4:
                record.append(
                    dil.up(
                        (arb(factor.numerator) / arb(factor.denominator)) ** (arb(1) / (12 * (m - 1)))
                    )
                )
        table.append([d, c, cases, maxpower, record])
    return table


def returns(limit, ws, wt, period=12):
    # Integer trace via a single row. Arc (x,i) starts at x and goes in direction i.
    assert period in (6, 12)

    def ix(x):
        a, b, c = x
        return 6 * ((a * period + b) * period + c)

    def pre(x, j):
        y = list(x)
        y[j // 2] = (y[j // 2] + (1 if j % 2 else -1)) % period
        return ix(y) + j

    sites = list(product(range(period), repeat=3))
    tab = [[] for i in range(2)]
    dest = [[] for h in range(4)]
    for x in sites:
        pred = [pre(x, j) for j in range(6)]
        tab[sum(x) % 2].append((ix(x), pred))
        if all(i % 6 == 0 for i in x):
            dest[sum(x) // 6].append(pred)
    V = 6 * period**3
    A = [0] * V
    A[0] = 1
    hist = {}
    for n in range(1, limit + 1):
        if n % 2 == 0:
            hist[n] = [
                (
                    1296 * ws * sum(A[p[0]] for p in row),
                    1296 * wt * sum(A[j] for p in row for j in p[2:]),
                )
                for row in dest
            ]
        Z = [0] * V
        for base, (i, j, k, l, r, s) in tab[n % 2]:
            a, b, c, d, e, f = A[i], A[j], A[k], A[l], A[r], A[s]
            u = (c + d + e + f) * wt
            v = (a + b + e + f) * wt
            w = (a + b + c + d) * wt
            Z[base] = u + a * ws
            Z[base + 1] = u + b * ws
            Z[base + 2] = v + c * ws
            Z[base + 3] = v + d * ws
            Z[base + 4] = w + e * ws
            Z[base + 5] = w + f * ws
        A = Z
    return hist


def tree(p, k):
    # p possible first contacts. Later contacts have at most nine choices.
    return p * (p + 9 * k) ** (k - 1) if k else 1


def gas(hist, limit):
    assert limit % 2 == 0
    occ = F(T, 10**6)
    s = (1 + 3 * occ**4) * F(WT, 10**6) ** 4
    t = s * Q**2
    L = limit // 2
    B = [[0] * 8 for _ in range(L + 1)]
    for k in range(2, limit // 4 + 1):
        w = 648 * s * t ** (k - 1) * tree(13, k - 1) / factorial(k)
        B[2 * k][0] += ceil(w * UNIT)
    for l in range(6, limit + 1, 2):
        scale = (1 + 3 * occ**l) / (2 * l * 10 ** (6 * l))
        # Replace the convex polynomial of the attachment count by its secant.
        for k in range((limit - l) // 4 + 1):
            h = scale * t**k / factorial(k)
            row = B[l // 2 + 2 * k]
            for j, (a, b) in enumerate(hist[l]):
                w = h * (tree(4 * l, k) * a + tree(3 * l, k) * b) / comb(3, j)
                w = ceil(w * UNIT)
                for i in range(8):
                    if bin(i).count("1") == j:
                        row[i] += w
    E = [[UNIT] + [0] * 7]
    for n in range(1, L + 1):
        row = [0] * 8
        for j in range(1, n + 1):
            for x, w in enumerate(B[j]):
                if not w:
                    continue
                t = w * j
                for y, z in enumerate(E[n - j]):
                    row[x ^ y] += t * z
        E.append([(u + n * UNIT - 1) // (n * UNIT) for u in row])
    assert E[1] == E[2] == [0] * 8
    for row in E:
        assert row[1] == row[2] == row[4] and row[3] == row[5] == row[6]
    return B, E


def excess():
    z = F(1075, 1000)
    t = F(T, 10**6)
    s = (1 + 3 * t**4) * (F(WT, 10**6) * z) ** 4
    y = F(4, 1000)
    assert s * Q**2 < y * (1 - 9 * y)
    # Upper bound on the sum of the free square groups, with their first label rooted.
    free = 648 * s * 13 * y / (1 - 13 * y)
    r = 5 * F(WT, 10**6) * z / (1 - 4 * y)
    assert r < 1
    c = companion(40)
    finite = sum(F(c[l], 5**l) * r**l * (1 + 3 * t**l) / (2 * l) for l in range(6, 41, 2))
    C = 2 + 1296 * F(4, 5) ** 42
    upper = C * (1 + 3 * t**42) * r**42 / (84 * (1 - r * r))
    M = ceil(free + finite + upper)
    assert M <= 4
    tail = F(3**M, 1) / z ** (DEG + 2)
    return [ceil(u * 10**9) for u in (free, r, finite, upper)] + [M, ceil(tail * UNIT)]


def budget(E, tail):
    x, y, m = F(".003045") / 3, F(".005565"), F(".13197")
    # Keep the previous cubic comparison but release the old raw tail.
    assert F(".01847") < F(".01795") + F(".000876") / F("1.67219")
    checks = {}
    for n in range(44, 102, 2):
        row = [
            ceil(RHO * F(sum(p[i] for p in E[n // 2 :]) + tail, UNIT) * 10**12) for i in (0, 1, 3, 7)
        ]
        a, b, c, d = [F(i, 10**12) for i in row]
        loss = 6 * x * b + 2 * y * max(b, c, d) + 3 * b * b + 3 * c * c + d * d
        target = F(".01847") - a - loss / m
        allow = target.numerator * 10**9 // target.denominator
        assert target > 0 and 2 * (x + y + max(b, c, d)) + F(".000454") + F(allow, 10**9) < m
        checks[str(n)] = [row, allow]
    assert checks["70"][1] >= 18020000
    assert checks["60"][1] >= 16790000
    assert checks["44"][1] >= 2650000
    return checks


def replay():
    costs = price(160)
    assert costs == price(256)
    checks = mark_check()
    local = vertex()
    c = companion(DEG)
    raw = returns(DEG, 1, 1)
    assert all(sum(a + b for a, b in raw[n]) == c[n] for n in raw)
    h = returns(DEG, WS, WT)
    direct = returns(DEG, WS, WT, 6)
    for n in h:
        for j in (0, 1):
            assert sum(p[j] for p in h[n]) == direct[n][0][j]
    assert h[4] == [(0, 648 * 8 * WT**4)] + [(0, 0)] * 3
    assert h[6][1] == (108 * 12 * WS**6, 0)
    B, E = gas(h, DEG)
    tail = excess()

    def cap(n):
        a = sum(p[0] for p in E[n // 2 :])
        b = sum(sum(p[1:]) for p in E[n // 2 :])
        return [ceil(F(x + tail[-1], UNIT) * RHO * 10**12) for x in (a, b, a + b)]

    cut = {str(n): cap(n) for n in range(22, 102, 2)}
    return dict(
        marks=checks,
        dilation=costs,
        vertex=local,
        upper=tail,
        cut_e12=cut,
        budget=budget(E, tail[-1]),
        units_e24=[[p[k] for k in (0, 1, 3, 7)] for p in B],
        full_e24=[[p[k] for k in (0, 1, 3, 7)] for p in E],
    )


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("--write", action="store_true")
    args = parser.parse_args()
    answer = replay()
    body = json.dumps(answer, indent=2) + "\n"
    if args.write:
        OUT.write_text(body)
    else:
        assert OUT.read_text() == body
    print(answer["upper"], answer["cut_e12"]["68"], answer["cut_e12"]["80"])


if __name__ == "__main__":
    main()
