"""Rational upper bounds for the conditional seam gap proof in WILSON_SEAM_BIPARTITE.md."""

import argparse
from fractions import Fraction as F
from functools import lru_cache
import json
from pathlib import Path

if not __debug__:
    raise RuntimeError("Enable assertions to verify bounds.")

ROOT = Path(__file__).resolve().parents[1]
OUT = ROOT / "data/wilson_seam_bipartite.json"
CAP = F(286, 1000)
SLOPE = F(2693, 10000)
A1 = F(100078, 100000)
A2 = F(99775, 100000)
TOP = 10**8


def up(x):
    return -((-x * TOP) // 1)


def down(x):
    return (x * TOP) // 1


def bound(G, ell, goal):
    """Prove the two-dimensional scalar inequality on the compact portion."""
    assert 0 < G < F(3, 4) and 1 <= ell <= 2
    dmax = G * G * (1 + G * G / 8) / 12
    assert 6 * dmax < CAP < 1 and SLOPE * (4 - CAP) > 1
    assert 4 + 2 * G < G + 8 / G
    assert 4 * G**2 / 36 < F(4, 9)

    @lru_cache(None)
    def d(r):
        assert 0 <= r < G + 8 / G
        return G**2 * r**2 * (F(2) / (8 + r * r + G * G) + F(1) / (8 + (r - G) ** 2)) / 36

    @lru_cache(None)
    def a(h):
        return 1 - (1 - CAP) * h**2 / (24 + 3 * h**2 / 2)

    # Unbounded H or r.
    max_h = F(5, 2)
    assert a(max_h) + SLOPE * CAP < goal
    zmin = (1 - G * max_h / 12) / (F(12, 16) + F(9, 8) * (1 + G / 4) ** 2)
    assert goal > SLOPE * CAP and 1 - zmin < (goal - SLOPE * CAP) ** 2
    counts = [0, 0]

    def visit(lo, hi, v, w, depth):
        assert depth < 44
        num = lo**2 + 2 * G**2 / 3 - hi * G * w / 3
        z = max(F(0), num) / (12 + F(9, 8) * (hi + G) ** 2)
        extra = SLOPE * (ell * d(hi) + (6 - ell) * d(hi + 2 * G))
        assert 0 <= z < 1 and 0 < a(v) and goal > extra
        if a(v) ** 2 * (1 - z) < (goal - extra) ** 2:
            counts[0] += 1
            counts[1] = max(counts[1], depth)
            return
        if 4 * (hi - lo) >= w - v:
            x = (lo + hi) / 2
            visit(lo, x, v, w, depth + 1)
            visit(x, hi, v, w, depth + 1)
        else:
            x = (v + w) / 2
            visit(lo, hi, v, x, depth + 1)
            visit(lo, hi, x, w, depth + 1)

    visit(F(0), F(4), F(0), max_h, 0)
    return dict(endpoint=str(G), shared=ell, ceiling=str(goal), cells=counts[0], depth=counts[1])


def geometry(n):
    assert n % 2 == 0 and n >= 4

    def adj(x):
        return [
            tuple((a + sign * (i == k)) % n for i, a in enumerate(x))
            for k in range(3)
            for sign in (-1, 1)
        ]

    paths = {}
    for y in adj((0, 0, 0)):
        for z in adj(y):
            if any(z):
                paths[z] = paths.get(z, 0) + 1
    assert sum(paths.values()) == 30 and set(paths.values()) <= {1, 2}
    assert sum(v for v in paths.values() if v == 2) >= 24
    return [list(paths.values()).count(j) for j in (1, 2)]


def rates(G, cubic):
    k = G**2 / 16
    cost = k * (6 * A1 + 24 * A2 if cubic else 30 * A1)
    # Star eigenvalue and lifting with rate one per spin.
    assert F(245, 100) ** 2 > 6 and cost < 1
    star = 1 - F(245, 100) * G / 4
    hb = (1 - cost) * star / (6 + (1 - cost) * star)
    assert hb > 0
    return dict(
        b=str(G),
        cubic=cubic,
        decimated=down(1 - cost),
        star=down(star),
        heat=down(hb),
        diffusion=down(3 * hb),
    )


def solve():
    # The scalar inequalities hold for all strengths up to this G
    # after the monotonicity reduction in the proof.
    G = F(1461, 2000)
    geom = {str(n): geometry(n) for n in (4, 6, 8, 12, 16, 32)}
    tests = [
        bound(t, ell, cap)
        for t in [F(i, 1000) for i in (670, 700, 720, 725, 729, 730)] + [G]
        for ell, cap in [(1, A1), (2, A2)]
    ]
    rows = [rates(F(i, 1000), False) for i in (670, 700, 720, 725, 729, 730)]
    rows += [rates(F(i, 1000), True) for i in (700, 720, 729, 730)] + [rates(G, True)]
    return dict(denominator=TOP, bounds=tests, geometry=geom, rows=rows)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--write", action="store_true")
    args = parser.parse_args()
    result = json.dumps(solve(), indent=2, sort_keys=True) + "\n"
    if args.write:
        OUT.write_text(result)
    print(result, end="")
