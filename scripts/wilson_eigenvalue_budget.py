"""Interval and finite geometry checks for WILSON_EIGENVALUE_BUDGET.md."""

from pathlib import Path
import argparse
import json
from itertools import combinations, product
from collections import Counter
from math import factorial
from flint import arb, ctx

import wilson_two_slice_square as z
from wilson_square_products import a, down
from wilson_dressed_rectangles import magnetic, rectangle
from wilson_rectangle_paths import ROWS
from wilson_joint_polygons import price, record

DATA = Path(__file__).resolve().parents[1] / "data/wilson_eigenvalue_budget.json"
if not __debug__:
    raise RuntimeError("Do not run with -O. All checks must be enabled.")


def figures():
    def shift(x, i):
        return tuple((y + (j == i)) % 6 for j, y in enumerate(x))

    def face(x, i, j):
        return frozenset([(x, i), (x, j), (shift(x, i), j), (shift(x, j), i)])

    def verts(p):
        return {x for x, i in p} | {shift(x, i) for x, i in p}

    faces = [face(x, i, j) for x in product(range(6), repeat=3) for i, j in combinations(range(3), 2)]
    p = faces[0]
    hist = Counter()
    for q in faces:
        if len(verts(p) & verts(q)) != 1:
            continue
        assert p.isdisjoint(q)
        assert {i for x, i in p} & {j for x, j in q}
        other = [r for r in faces if r not in [p, q]]
        assert all(sum(e in r for r in other) == 3 for e in p | q)
        count = sum(all(len(((p | q) - {e, f}) & r) <= 1 for r in other) for e in p for f in q)
        assert count > 0
        hist[count] += 1
    assert hist == {1: 16, 2: 4}
    assert sum(hist.values()) * len(faces) == 2 * 6480
    return dict(sorted(hist.items()))


def loopcounts():
    # Trace of the directed nonreversing matrix on a 6-cube via Fourier blocks.
    out = [0] * 11
    for q in product([2, 1, -1, -2, -1, 1], repeat=3):
        s = sum(q)
        v, t = 2, s
        for i in range(2, 11):
            v, t = t, s * t - 5 * v
            if i % 2 == 0:
                out[i] += 4 + t
    assert out[2] == 0 and out[4] == 8 * 648 and out[6] == 12 * 4860
    return out


def higher():
    b = z.B

    def d(i):
        return (i + 1) * z.char(i) if i >= 0 else 0

    G = [d(i - 2) + (d(i) if i >= 1 else 0) + d(i + 2) for i in range(13)]
    ans = arb(0)
    s, t, v = magnetic(3)
    for i, j in product(range(13), repeat=2):
        D = arb((i + 1) * (j + 1))
        if (min(i, j), max(i, j)) in ROWS:
            p = ROWS[min(i, j), max(i, j)]
            e = (p[0] + 2 * p[1] * s + p[2] * t + p[3] * v) / 10**9
            q = (e ** (arb(1) / 6) + 4 * D ** (arb(1) / 6) / 10**6) ** 4 * D ** (arb(1) / 3)
        else:
            q = D * z.char(max(i, j), 4 * b) ** 4
        ans += G[i] * G[j] * q
    # In the adjoint-character expansion after truncating the terms j>=13.
    # They can arise only from degrees >=11 of v, with dimension increase 3.
    j = 11
    tail = 6 * (j + 1) ** 2 * (b / 2) ** j / factorial(j + 1)
    assert (arb(j + 2) / (j + 1)) ** 2 * (b / 2) / (j + 2) < a(".5")
    total = sum((j + 1) * x for j, x in enumerate(G))
    ans += tail * (2 * total + tail)
    q = z.char(2)
    c = 1 + 4 * z.char(1) ** 6
    adj = 648 * q**4 * ans / c
    # All vertex-simple loops in higher irreducibles.
    counts = loopcounts()

    def walks(h):
        assert 5 * h < 1
        return sum(counts[k] * h**k / (2 * k) for k in [6, 8, 10]) + arb(1296) / 24 * (
            5 * h
        ) ** 12 / (1 - (5 * h) ** 2)

    rest = 9 * walks(q)
    for j in range(3, 13):
        x = z.char(j)
        rest += (j + 1) ** 2 * (648 * x**4 + walks(x))
    # For j>=13 every length here is at least four, so the successive
    # ratio for the factorial majorants, including (j+1)^2, is below 1/2.
    j = 13
    x = (b / 2) ** j / factorial(j + 1)
    assert (arb(j + 2) / (j + 1)) ** 2 * ((b / 2) / (j + 2)) ** 4 < a(".5")
    rest += 2 * (j + 1) ** 2 * (648 * x**4 + walks(x))
    return adj + rest, dict(adj_point=z.up(ans), adj=z.up(adj), higher=z.up(rest), returns=counts)


def extraction(sig, eps):
    # Direct Schur complement after eliminating the common linear term.
    u = z.char(1)
    v = z.char(2)
    d = 1 + sig
    R = 1 + 1 / sig
    A = 1 + 3 * v - 4 * u**2
    B = 1 - v
    C = 1 + v / 3
    assert d > A
    i = R + eps - A - A * A / (d - A)
    j = R - eps - B - A * B / (d - A)
    k = R + eps - C - B * B / (d - A)
    assert i > 0 and i * k > j * j
    return [down(t) for t in [d - A, i, i * k - j * j]]


def linear(sig):
    u = z.char(1)
    t = 2 * u**3
    c = 1 + t**2
    v = [arb(0), arb(1), a(".55"), a(".566"), a(".51"), a(".245")] + [a(".03")] * 645
    A = t * arb(3888).sqrt()

    def B(i):
        return 2 * arb(6 * i).sqrt()

    def C(i):
        return (2 * t + t**3) * arb(6 * i).sqrt()

    def row(i):
        return A * v[i] + B(i + 1) * v[i + 1] + C(i + 2) * v[i + 2]

    gain = [arb(0)]
    for i in range(1, 649):
        m = A * row(i) + B(i) * row(i - 1)
        if i >= 2:
            m += C(i) * row(i - 2)
        gain.append(1 + (1 + (sig[0] + 2 * sig[1]) / 3) * u**4 / c**2 * m / v[i])
    return gain


def spectral(G):
    g = record("magnetic_rows")
    assert g["local"]["beta"] < 324090000
    assert g["coherence"]["edge"] + g["coherence"]["dup"] < 220400000
    bs = [arb(324090000) / 10**10] + [
        arb(b) / 10**10 for b in record("magnetic_degrees")["magnetic"][:4]
    ]
    caps = [b / a(".97796") ** 2 for b in bs]
    h = a(".31858")
    e = a(".00525")
    m = a(".1454")
    f = lambda i: e * i * (1 << (i - 1))
    assert all(f(i) * G[i + 1] < f(i + 1) * G[i] for i in range(1, 648))
    slope = a(".18")
    assert f(5) / G[5] < slope < f(6) / G[6]
    points = []
    X = Y = arb(0)
    for i, beta in enumerate(caps, 1):
        X += G[i] * beta
        Y += f(i) * beta
        assert Y > X**3 and Y > h**3 - m * (h - X)
        points.append([z.up(X), down(Y)])
    assert X < h and Y + slope * (h - X) > h**3
    points.append([3185800000, down(Y + slope * (h - X))])
    # Adverse rounding used by the Lean vertices.
    for (x, y), (u, l) in zip(
        points,
        [
            (47062555, 177902),
            (67596593, 388691),
            (91504849, 1062520),
            (112746630, 2500707),
            (128956393, 4806677),
            (318580000, 38938926),
        ],
    ):
        assert x <= 10 * u and 10 * l <= y
    assert h**3 < m * h and h**4 > a(".01030")
    return dict(gains=[z.up(i) for i in G[1:8]], caps=[z.up(i) for i in caps], vertices=points)


def run(bits):
    ctx.prec = bits
    z.B = arb(102) / 100
    z.Fields.coeffs.cache_clear()
    u = z.char(1)
    c = 1 + 4 * u**6
    mult = a("1.080704") / a(".967086")
    sig = [a("1.18"), a("2.56")]
    ep = [a(".011"), a(".013")]
    out = dict(reserves=[extraction(s, e) for s, e in zip(sig, ep)])
    out.update(spectral(linear(sig)))
    d2, _ = price()
    assert d2 < a(".191773")
    assert rectangle(*magnetic(3)) < a(".090177")
    assert record("bent_paths")["dressed"]["total"] <= 1950890000
    assert record("dressed_rectangles")["wind"] < 45320000
    high, more = higher()
    out.update(more)
    fp = 6480 * u**8 * 4 * a(".090177") ** 2 / (3 * c * c)
    path = (
        lambda e: 1296
        * u**6
        * mult
        / c**2
        * sum(
            k * (1 + 1 / s + eps) * cc**2
            for k, s, eps, cc in zip([1, 2], sig, e, [a(".090177"), a(".195089")])
        )
    )
    out.update(figure=z.up(fp * mult), all_spin=z.up(high * mult))
    for tag, r in [
        ("original", path([arb(0)] * 2)),
        ("theta", path(ep)),
        ("full", path(ep) + (fp + high) * mult),
    ]:
        cost = (a(".01029999") - a(".00525") * a(".191773")) / a(".1454")
        allowance = (cost - r) * a("1.67219")
        reserve = allowance - a(".004532") * a("1.67219")
        flux = allowance - a(".004532") ** 2 * a("1.67219") / (3 * a(".1454"))
        out[tag] = dict(
            path=z.up(r), low=down(reserve), flux_low=down(flux), neutral_low=down(allowance)
        )
    for tag, old, new in [("original", 3668, 4418), ("theta", 3612, 4362), ("full", 3368, 4118)]:
        assert out[tag]["low"] > old * 10**5 and out[tag]["flux_low"] > new * 10**5
    assert out["all_spin"] <= 4540000
    assert a(".04418") + a(".000454") * a("1.67219") < a(".045")
    return out


def main():
    arg = argparse.ArgumentParser()
    arg.add_argument("--write", action="store_true")
    args = arg.parse_args()
    vals = run(160)
    assert vals == run(256)
    vals["pair_choices"] = figures()
    data = json.dumps(vals, sort_keys=True, indent=2) + "\n"
    if args.write:
        DATA.write_text(data)
    assert data == DATA.read_text()
    print(data, end="")


if __name__ == "__main__":
    main()
