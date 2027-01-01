#!/usr/bin/env python3
"""Rational local checks for WILSON_APE2_DEFECTS.md. Only the standard library."""
from argparse import ArgumentParser
from collections import Counter
from fractions import Fraction as F
from itertools import combinations, product
from math import isqrt, prod
from pathlib import Path
import json

from wilson_ape2_response import trial

OUT = Path(__file__).resolve().parents[1] / "data" / "wilson_ape2_defects.json"
ORIGIN = (0, 0, 0, 0)
DIG = 10**14


def step(x, j):
    return tuple(y + ((i + 1 == abs(j)) * (1 if j > 0 else -1)) for i, y in enumerate(x))


def path(x, word):
    out = []
    for j in word:
        y = step(x, j)
        out.append(((min(x, y), abs(j) - 1), 1 if j > 0 else -1))
        x = y
    return out


def pin(x, i):
    h = i + 1
    return [path(x, (h, h))] + [path(x, (j, h, h, -j)) for j in range(-4, 5) if j and abs(j) != h]


def affected(edges):
    # Enumerate by incidence, not by a guessed patch radius.
    d, p = set(), set()
    for x, i in edges:
        for j in range(4):
            if i != j:
                lo, hi = sorted([i + 1, j + 1])
                for y in (x, step(x, -(j + 1))):
                    d.add((y, lo, hi))
    for i in range(4):
        for row in pin(ORIGIN, i):
            for (y, j), _ in row:
                for x, k in edges:
                    if k != j:
                        continue
                    z = tuple(t - u for t, u in zip(x, y))
                    if all(t % 2 == 0 for t in z):
                        p.add((z, i))
    faces = [path(y, (a, b, -a, -b)) for y, a, b in sorted(d)]
    pins = {e: pin(*e) for e in sorted(p)}
    assert all(len({k for row in rows for k, _ in row}) == 26 for rows in pins.values())
    return faces, pins


def sum_angle(t, row):
    return sum(t.get(e, 0) * s for e, s in row)


def trial_sum(m):
    t = Counter()
    for j in range(m):
        perm = list(range(4))
        perm[0], perm[j] = j, 0
        for (x, i), a in trial().items():
            t[tuple(x[k] for k in perm), perm[i]] += a
    return {e: a for e, a in t.items() if a}


def opposite():
    # Reflect through the plane x[0] = 0 and add as one-forms.
    t = Counter(trial())
    for (x, i), a in trial().items():
        y = (-x[0] - int(i == 0),) + x[1:]
        t[y, i] += -a if i == 0 else a
    return {e: a for e, a in t.items() if a}


def linear(t, m):
    faces, pins = affected(t)
    W = [4, 1, 1, 1, 1, 1, 1]
    curl = 100 * sum(sum_angle(t, r) ** 2 for r in faces)
    p = {e: sum(w * sum_angle(t, r) for r, w in zip(rows, W)) for e, rows in pins.items()}
    gross = sum(v**2 for v in p.values())
    reversed_sq = sum(p[ORIGIN, i] ** 2 for i in range(m))
    if m == 0:
        reversed_sq = p[ORIGIN, 0] ** 2 + p[(-2, 0, 0, 0), 0] ** 2
    net = 2 * reversed_sq - gross
    assert net > 0
    return dict(
        edges=len(t),
        faces=len(faces),
        pins=len(pins),
        curl100=curl,
        gross100=gross,
        flipped100=reversed_sq,
        net100=net,
        critical=str(F(curl, net)),
        ratio4=str(F(8 * reversed_sq, curl + 4 * gross)),
    )


def cayley(a, d):
    return (d * d - a * a, 2 * a * d, d * d + a * a)


def circle(U, row):
    a, b, d = 1, 0, 1
    for e, s in row:
        if e in U:
            x, y, z = U[e]
            a, b, d = a * x - s * b * y, b * x + s * a * y, d * z
    assert a * a + b * b == d * d
    return a, b, d


def finite(U, m):
    faces, pins = affected(U)
    E = P = 0
    R = DIG
    for row in faces:
        a, _, d = circle(U, row)
        E += DIG - (DIG * a // d)
    for (x, i), rows in pins.items():
        r = s = F(0)
        for k, row in enumerate(rows):
            a, b, d = circle(U, row)
            w = 4 if k == 0 else 1
            r += F(w * a, 10 * d)
            s += F(w * b, 10 * d)
        q = r * r + s * s
        assert q > 0
        R = min(R, isqrt(int(DIG * DIG * q)))
        sign = -1 if x == ORIGIN and i < m else 1
        lo = isqrt(int(DIG * DIG * r * r / q))
        if r * sign < 0:
            lo = -lo - 1
        P += DIG - lo
    assert all((ORIGIN, i) in pins for i in range(m))
    return dict(
        edges=len(U), faces=len(faces), pins=len(pins), upper_E=E, upper_P=P, min_mean_lower=R
    )


def graph():
    # Constant, odd and even modes for one three-site path with free endpoints.
    phi = ((1, 1, 1), (-1, 0, 1), (1, -2, 1))
    lam = (0, 1, 3)
    norm = (3, 2, 6)
    for j, w in enumerate(phi):
        u, v, z = w
        assert (u - v, 2 * v - u - z, z - v) == tuple(lam[j] * t for t in w)
        assert sum(t * t for t in w) == norm[j]
    gram = [[F(0) for _ in range(3)] for _ in range(3)]
    for k in product(range(3), repeat=4):
        if not any(k):
            continue
        p = prod(phi[u][1] for u in k)
        g = [p - prod(phi[u][1 + (i == j)] for i, u in enumerate(k)) for j in range(3)]
        den = prod(norm[u] for u in k) * sum(lam[u] for u in k)
        for i, j in product(range(3), repeat=2):
            gram[i][j] += F(g[i] * g[j], den)
    d, o = gram[0][:2]
    assert o > 0 and all(gram[i][j] == (d if i == j else o) for i, j in product(range(3), repeat=2))
    assert d + 2 * o == F(5533, 11340) < F(1, 2)
    cross = F(0)
    for k in product(range(3), repeat=4):
        if not any(k):
            continue
        base = prod(phi[u][1] for u in k[1:])
        a, b, c = phi[k[0]]
        cross += F((b - a) * (b - c) * base**2, prod(norm[u] for u in k) * sum(lam[u] for u in k))
    assert d + abs(cross) < F(1, 2)
    return [str(d + j * o) for j in range(3)] + [str(d + abs(cross))]


def zero_price():
    # Each odd entry labels the midpoint of a coarse transverse edge.
    # A value +/-j means that sin of the double angle is +/- j*s/4.
    a, b = (2, -2, 4), (3, -3, -4)
    flow = Counter()
    for p, q in product(a, b):
        if abs(p) == abs(q):
            continue
        w = 2 if 4 in (abs(p), abs(q)) else 1
        for mid, sign in [
            (step(ORIGIN, p), 1),
            (step(step(step(ORIGIN, p), p), q), -1),
            (step(step(step(ORIGIN, q), q), p), 1),
            (step(ORIGIN, q), -1),
        ]:
            flow[mid] += w * sign
    assert Counter(map(abs, flow.values())) == Counter({4: 6, 2: 8, 1: 8})
    assert all(sum(abs(x) % 2 for x in u) == 1 and u[0] == 0 for u in flow)
    V = {(ORIGIN, 0): "minus"}
    for x, w in flow.items():
        for y in (x, step(x, 1)):
            V[y, 0] = w
    faces, pins = affected(V)

    def terms(row):
        k = 0
        L = []
        for e, s in row:
            if V.get(e) == "minus":
                k ^= 1
            elif e in V:
                L.append(s * V[e])
        return k, L

    costs = Counter()
    for row in faces:
        k, L = terms(row)
        assert len(L) <= 1
        if L:
            costs[abs(L[0]), k] += 1
        else:
            assert k == 0
    assert costs == Counter({(4, 0): 66, (4, 1): 6, (2, 0): 96, (1, 0): 96})
    c = F(91, 100)
    d = 2 * c * c - 1
    y = 1 - d * d
    assert 0 < d < F(2, 3)
    # Lower bounds on the cosines of the two smaller half angles.
    lowers = {1: F(99550, 100000), 2: F(98134, 100000)}
    for k, u in lowers.items():
        assert 0 < 2 * u * u - 1 and (2 * u * u - 1) ** 2 < 1 - y * k * k / 16
    E = 12 + 60 * (1 - c) + 96 * sum(1 - u for u in lowers.values())
    assert E < F(19624, 1000)
    rev = 0
    touched = 0
    for e, rows in pins.items():
        im = 0
        re = []
        for w, row in zip([4, 1, 1, 1, 1, 1, 1], rows):
            k, L = terms(row)
            if not L:
                re.append((w * (-1) ** k, 0))
            else:
                assert k == 0 and len(L) == 2 and L[0] == L[1]
                im += w * L[0]
                re.append((w, abs(L[0])))
        assert im == 0
        if e == (ORIGIN, 0):
            assert re == [(-4, 0)] + [(1, 4)] * 6
            rev += 1
        else:
            assert re[0] == (4, 0)
            assert sum(v if not j else v * d for v, j in re) > 0
        touched += any(j or v < 0 for v, j in re)
    assert rev == 1
    return dict(
        fine_links=len(V),
        faces=len(faces),
        pins=len(pins),
        affected_pins=touched,
        root_mean=str((-4 + 6 * d) / 10),
        E_upper=str(E),
        P=0,
    )


def main():
    ap = ArgumentParser()
    ap.add_argument("--write", action="store_true")
    args = ap.parse_args()
    assert __debug__
    rec = {"units": DIG, "graph": graph(), "exact_pin": zero_price()}
    for m in range(4):
        T = trial_sum(m) if m else opposite()
        r = linear(T, m)
        assert F(r["critical"]) < {0: 5, 1: 6, 2: F(10, 3), 3: 2}[m]
        print(m, r, flush=True)
        if m > 1:
            v = finite({e: cayley(3 * t, 800000) for e, t in T.items()}, m)
            r["trial"] = v
            print(m, v, flush=True)
            if m == 2:
                assert v["upper_E"] + 4 * v["upper_P"] < 15759 * DIG // 1000
                assert 100 * v["min_mean_lower"] > 97 * DIG
        rec[str(m) if m else "opposite"] = r
    assert F(28 - 7 * 2, 197) > F(1, 20) and 56**3 > 16 * 100**2
    if args.write:
        OUT.write_text(json.dumps(rec, indent=2, sort_keys=True) + "\n")
    assert rec == json.loads(OUT.read_text())
    print(rec["exact_pin"], rec["graph"])


if __name__ == "__main__":
    main()
