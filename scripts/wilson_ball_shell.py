#!/usr/bin/env python3
"""Exact midpoint geometry and sufficient local inputs for WILSON_BALL_SHELL.md.

The integer profiles are trial vectors, with no optimality assumption.
NumPy is used for bounded int64 operations. All ratios are rational.
No Monte Carlo or genuine local gap values enter the verification.
"""
import argparse
from fractions import Fraction as F
from itertools import product, combinations_with_replacement
import json
from math import factorial
from pathlib import Path

import numpy as np

ROOT = Path(__file__).resolve().parents[1]
INPUT = ROOT / "data/wilson_shell_profiles.json"
OUTPUT = ROOT / "data/wilson_ball_shell.json"
BETA = F(23, 10)
H = 105000
U = 10**8


def floor(q):
    return q.numerator * U // q.denominator


def ceil(q):
    return -floor(-q)


def group(p, axis=0):
    return (abs(p[axis]),) + tuple(sorted(abs(v) for i, v in enumerate(p) if i != axis))


def inner(q):
    return sum(x * x for x in q)


def offset(q, j):
    assert len(q) == 4 and all((x - (i == j)) % 2 == 0 for i, x in enumerate(q))
    return tuple((x - (i == j)) // 2 for i, x in enumerate(q))


def reps(rr):
    # Doubled displacement j-i, with i in direction 0 and j in 0 or 1.
    # Reflections give nonnegative coordinates. Sort the unused axes.
    lim = (2 * rr + 10) // 5
    for a in range(0, lim + 1, 2):
        for b, c, d in combinations_with_replacement(range(0, lim + 1, 2), 3):
            if 25 * inner((a, b, c, d)) <= (2 * rr + 10) ** 2 and a + b + c + d > 0:
                yield 0, (a, b, c, d)
    for a, b in product(range(1, lim + 1, 2), repeat=2):
        for c, d in combinations_with_replacement(range(0, lim + 1, 2), 2):
            if 25 * inner((a, b, c, d)) <= (2 * rr + 10) ** 2:
                yield 1, (a, b, c, d)


def check(rr, rows):
    assert rr in (16, 21, 26, 31, 36, 40, 43, 50, 60)
    prof = {tuple(row[:4]): tuple(row[4:]) for row in rows}
    assert len(prof) == len(rows) and all(
        len(row) == 6 and all(type(z) is int for z in row) for row in rows
    )
    assert all(0 < min(v) <= max(v) < 10**6 for v in prof.values())
    m = (rr + 9) // 10
    # p=2(x_i-z). The lower corner coordinate is u=(p-e0)/2.
    pts = []
    for u in product(range(-m, m + 1), repeat=4):
        p = tuple(2 * x + (i == 0) for i, x in enumerate(u))
        if 25 * inner(p) < rr**2:
            pts.append((p, u, prof[group(p)]))
    assert set(group(t[0]) for t in pts) == set(prof)
    n = len(pts)
    assert n * 10**12 < 2**63
    D = [sum(t[2][j] ** 2 for t in pts) for j in range(2)]
    B = sum(t[2][0] for t in pts)
    a = np.array([t[2][0] for t in pts], dtype=np.int64)
    b = np.array([t[2][1] for t in pts], dtype=np.int64)
    coeff = 2 * H * a - H**2
    pos = coeff.clip(min=0)
    cplus = F(int(pos.sum()), D[0])
    cminus = F(int(coeff.sum() - pos.sum()), D[0])
    # All int64 products in weighted overlaps are bounded by n*10^12.
    # For a shifted position q=p+h, v=(q-e_j)/2=u+(h+e0-e_j)/2.
    width = 4 * m + 4
    strides = [width**j for j in range(4)]
    assert width**4 < 2**31

    def enc(u):
        return sum(i * s for i, s in zip(u, strides))

    base = np.array([enc(tuple(x + m + 1 for x in u)) for p, u, w in pts], dtype=np.int64)
    lookup = []
    for j in [0, 1]:
        field = np.zeros((3, width**4), dtype=np.int64)
        for v in product(range(-m - 1, m + 2), repeat=4):
            p = tuple(2 * x + (i == j) for i, x in enumerate(v))
            r2 = 25 * inner(p)
            code = enc(tuple(x + m + 1 for x in v))
            if r2 < rr**2:
                field[:2, code] = prof[group(p, j)]
            elif r2 <= (rr + 10) ** 2:
                field[2, code] = 1
        lookup.append(field)
    distances = {}
    worst = (F(0), None)
    for j, delta in reps(rr):
        step = offset(tuple(d + (i == 0) for i, d in enumerate(delta)), j)
        assert min(step) >= 0 and max(step) <= 2 * m + 2
        indices = base + enc(step)
        va, vb, shell = lookup[j][:, indices]
        costs = (D[0] - int(a @ va), D[1] - int(b @ vb))
        assert 0 < costs[0] <= D[0] and 0 < costs[1] <= D[1]
        shell_charge = int(pos @ shell)
        prices = [F(x, d) for x, d in zip(costs, D)]
        distances[j, delta] = (prices, F(shell_charge, D[0]))
        candidate = F(shell_charge, costs[0])
        if candidate > worst[0]:
            worst = (candidate, [j, *delta])
    # The tiny outward rounding is used as the shell denominator.
    K = F(ceil(worst[0]), U)
    assert K > 0
    adj = (1, (1, 1, 0, 0))
    parallel = (0, (0, 0, 0, 2))
    opposite = (0, (2, 0, 0, 0))
    # i is along e0. The outer link is at the far end of a spoke
    # perpendicular to i or collinear with i.
    perp = [(parallel, 2), ((0, (2, 0, 0, 2)), 1), ((1, (1, 3, 0, 0)), 1), ((1, (1, 1, 0, 2)), 4)]
    axial = [((0, (4, 0, 0, 0)), 1), ((1, (3, 1, 0, 0)), 6)]

    def delta(key, shell=False):
        v, u = distances[key]
        return v[0] - (u / K if shell else 0)

    for key in distances:
        assert delta(key, True) >= 0

    def ward(shell=False):
        def spread(others):
            if any(delta(key, shell) == 0 for key, n in others):
                return F(0)
            return 1 / sum(n / delta(key, shell) for key, n in others)

        return min(delta(adj, shell) + spread(perp), delta(opposite, shell) + spread(axial))

    A = distances[adj][0]
    O = distances[parallel][0]
    assert all(o <= 2 * u for u, o in zip(A, O))
    loss = [BETA * (12 * u + 2 * o) for u, o in zip(A, O)]
    sigma = F(B * B, n * D[0])
    scalar = (loss[0] - ward()) / sigma
    # A Hodge criterion uses the second profile, with no Ward rebate.
    stats = dict(
        radius_tenths=rr,
        links=4 * n,
        orbits=len(prof),
        displacements=len(distances),
        coefficient_grid=U,
        scalar_threshold_up=ceil(scalar),
        form_threshold_up=ceil(loss[1]),
        scalar_efficiency_down=floor(sigma),
        loss_up=ceil(loss[0]),
        scalar_ward_down=floor(ward()),
        shell_ward_down=floor(ward(True)),
        shell_ratio_up=ceil(K),
        worst=worst[1],
        Cplus_down=floor(cplus),
        Cminus_down=floor(cminus),
    )
    return stats, (cplus, cminus, K, loss[0] - ward(True), loss[1])


def diffusion(q, p, T):
    assert T > 0 and 0 < p < 1 and q > 0
    ep = sum((T * q) ** k / factorial(k) for k in range(25))
    w = F(ceil(1 - p + p / ep), U)
    assert 0 < w < 1
    z = (1 - w) / (1 + w)
    return F(floor(2 * sum(z ** (2 * k + 1) / (2 * k + 1) for k in range(25)) / T), U)


def bisection(ok):
    lo, hi = 0, 4 * U
    assert ok(lo) and not ok(hi)
    while hi - lo > 1:
        m = (hi + lo) // 2
        if ok(m):
            lo = m
        else:
            hi = m
    return F(lo, U)


def sweep(q, p):
    r = F(3, 2)

    def ok(n):
        m = F(n, U)
        return m < r and m * (r + q - m) <= p * r * q

    return bisection(ok)


def transfer(G):
    # Give a lower bound on arcosh using a rational upper bound on cosh.
    assert G > 0

    def test(d):
        def ok(n):
            x = F(n, U)
            if x >= 3:
                return False
            y = x * x
            c = sum(y**j / factorial(2 * j) for j in range(10))
            c += y**10 / factorial(20) / (1 - y / (21 * 22))
            return c <= 1 + d / (3 * BETA)

        v = bisection(ok)
        a = G * v * v / (G + d)
        return floor(bisection(lambda n: F(n, U) ** 2 <= a)), d

    return max(test(d) for d in range(1, 10))


def examples(rr, geometry):
    if rr < 31:
        return []
    cp, cm, K, fee, form = geometry
    rows = []

    def trial(l, p, t=None, hodge=False):
        q = l if hodge else K * l
        m = diffusion(q, p, t) if t else sweep(q, p)
        G = (m - form) if hodge else (cp * m / K + cm * l - fee)
        n = floor(G)
        assert n > 0
        rate, d = transfer(F(n, U))
        rows.append(
            dict(
                test="form" if hodge else "scalar",
                local=str(l),
                probability=str(p),
                kernel="heat " + str(t) if t else "sweep",
                m_down=floor(m),
                Gamma_down=n,
                Q_minus_Gamma=d,
                gamma_down=rate,
            )
        )

    p = F(9, 10)
    u = F(19, 20)
    l = {31: F(9, 2), 36: F(4), 40: F(3), 43: F(3), 50: F(2), 60: F(3, 2)}[rr]
    h = {31: F(4), 36: F(7, 2), 40: F(3), 43: F(3), 50: F(2), 60: F(3, 2)}[rr]
    if rr >= 36:
        trial(l, p, F(1, 2))
    trial(l, u, F(1, 2))
    if rr == 60:
        trial(l, p)
    if rr >= 50:
        trial(l, u)
    trial(h, p, F(1, 2), True)
    if rr == 60:
        trial(h, p, None, True)
    if rr == 50:
        trial(F(3), p, F(1, 2))
    return rows


def main():
    if not __debug__:
        raise RuntimeError("enable assertions")
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--write", action="store_true")
    args = parser.parse_args()
    rows = json.loads(INPUT.read_text())
    output = {}
    for key, row in rows.items():
        stats, geometry = check(int(key), row)
        stats["examples"] = examples(int(key), geometry)
        print(key, stats["scalar_threshold_up"], stats["form_threshold_up"], flush=True)
        for item in stats["examples"]:
            print(*item.values(), flush=True)
        output[key] = stats
    if args.write:
        OUTPUT.write_text(json.dumps(output, indent=2) + "\n")
    else:
        assert output == json.loads(OUTPUT.read_text())


if __name__ == "__main__":
    main()
