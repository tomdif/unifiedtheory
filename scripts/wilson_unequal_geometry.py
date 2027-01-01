#!/usr/bin/env python3
"""Link incidences and exact polynomial estimates for WILSON_UNEQUAL_LINKS.md."""
import argparse, json
from itertools import product, combinations
from collections import Counter
from fractions import Fraction as R
from pathlib import Path
from functools import lru_cache
from flint import fmpq_poly as Poly, fmpq as Q
from wilson_staple_geometry import (
    ROOT,
    FORBIDDEN,
    arms,
    select,
    check,
    closed,
    bernstein_min,
    cosh_upper,
)
from wilson_unequal_links import INPUTS

RECORD = Path(__file__).resolve().parents[1] / "data" / "wilson_unequal_geometry.json"
B, G, S, C = [R(k, 1000) for k in INPUTS]
M = R(4782, 10000)
OFFSET = R(1192, 10000)
LINEAR = R(46, 100)
THETA = R(39, 100)
LOSS = R(426, 10000)
PENALTIES = [30, 60, 90, 150]


def q(x):
    return Q(x.numerator, x.denominator)


def fraction(x, last):
    # Return numerator, denominator of 1/(4+x/(6+x/(8+...))).
    a, b = Poly([1]), Poly([last])
    for k in range(last - 2, 3, -2):
        a, b = b, k * b + x * a
    return a, b


def moments():
    assert 0 < B and (6 * B) ** 2 < 24 and 0 < M < 1 and min(OFFSET, LINEAR, THETA, LOSS) > 0
    t = Poly([0, 1])
    x = q((6 * B) ** 2) * t
    a, b = fraction(x, 16)
    assert x(1) * a(1) ** 2 < q(M) * b(1) ** 2
    m1 = bernstein_min((q(OFFSET) + q(LINEAR) * t) * b**2 - x * a**2, 32)
    # R is the magnitude of the five remaining staples. Use 0 <= R <= 5B.
    y = q(5 * B) * t
    x = (q(B) + y) ** 2
    a, b = fraction(x, 16)
    l, h = fraction(x, 18)
    r = l - q(B**2 / 48) * h
    m2 = bernstein_min(r, 16)
    m3 = bernstein_min(
        q(1 - M) * y**2 * r**2 * b**2 + (q(LOSS) * b**2 - q(THETA) * x * a**2) * h**2, 64
    )
    assert min(m1, m2, m3) > 0
    return [str(m) for m in (m1, m2, m3)]


@lru_cache(None)
def plan(f):
    if f in FORBIDDEN:
        assert f != ROOT
        paths = [z for z in arms(f) if ROOT not in z]
        selected = tuple(z[0] for z in paths)
        assert len(paths) == 5
    else:
        paths = arms(f)
        selected = select(f)
        assert len(paths) == 6
    check(f, paths, selected)
    extra = []
    for i, z in enumerate(paths):
        extra.append(
            [
                x
                for x in z
                if x != selected[i]
                and x not in FORBIDDEN
                and all(x not in closed(e) for e in selected if e != selected[i])
            ]
        )

    def score(pair):
        g, h = pair
        conflict = g is not None and h is not None and g in closed(h)
        collinear = sum(1 for x in pair if x is not None and x[1] == 0 and x[0][1:] == (0, 0, 0))
        return int(conflict) + collinear

    plans = []
    for i, j in combinations(range(len(paths)), 2):
        options = list(product(extra[i] or [None], extra[j] or [None]))
        val = min(map(score, options))
        choices = [p for p in options if score(p) == val]
        for g, h in choices:
            assert g != h or g is None
            plans.append((i, j, g, h, len(choices)))
    return selected, plans


def up(x, grid=10**9):
    return R(-(-x.numerator * grid // x.denominator), grid)


def run():
    margins = moments()
    z = 6 * S
    cost = R(0)
    rows = Counter({i: R(1, 18) for i in FORBIDDEN - {ROOT}})
    assert len(rows) == 18
    main, other = Counter(), Counter()
    work = Counter()
    levels = []
    for level, t in enumerate(PENALTIES):
        nxt = Counter()
        n = 5 if level == 0 else 6
        layer = R(0)
        for f, w in rows.items():
            assert w > 0
            selected, plans = plan(f)
            assert n == len(selected)
            layer += w / n
            work[f] += w
            gain = [R(0)] * n
            for i, j, g, h, div in plans:
                eta = 1 - C if g is not None and h is not None and g in closed(h) else R(1)
                for x, k in ((g, i), (h, j)):
                    if x is None:
                        continue
                    gain[k] += eta * t / (t + 4 * M) / (n * n * div)
                    other[x] += w * t / eta / (n * n * div)
            for e, a in zip(selected, gain):
                coef = R(n - 1, n * n) - THETA * a
                assert coef > 0
                nxt[e] += w * coef
                layer += w * LOSS * a
                main[e] += w
        levels.append(
            dict(
                inputs=len(rows),
                distinct=len(nxt),
                weight=str(up(sum(rows.values()))),
                direct=str(up(layer)),
                next_weight=str(up(sum(nxt.values()))),
            )
        )
        cost += layer
        if level + 1 == len(PENALTIES):
            cost += M * sum(nxt.values())
        else:
            cost += OFFSET * sum(nxt.values())
            rows = Counter({e: w * LINEAR for e, w in nxt.items()})
    prices = Counter()
    extra = R(0)
    for f, w in work.items():
        chosen = plan(f)[0]
        x = min((1 / z - other[e]) / main[e] - 1 for e in chosen)
        assert x > 0
        n = len(chosen)
        V = R(n - 1, n**3) * ((n - 1) * M + R(1, 2))
        extra += w * V / x
        for e in chosen:
            prices[e] += w * x
    assert all(z * (main[e] + other[e] + prices[e]) <= 1 for e in set(main) | set(other))
    assert not (set(main) | set(other)) & FORBIDDEN
    lower = 6 * G - 5 - z * up(cost + extra)
    gap = R(12, 1000)
    rate = R(2075, 10000)
    assert lower > gap and 0 < rate < 1 and 3 * C * (cosh_upper(rate) - 1) < gap
    return dict(
        bernstein_min=margins,
        rate=str(rate),
        levels=levels,
        main_links=len(main),
        other_links=len(other),
        updates=len(work),
        max_main=str(up(max(main.values()))),
        max_other=str(up(max(other.values()))),
        max_both=str(up(max((main + other).values()))),
        constant=str(up(cost)),
        mixed=str(up(extra)),
        total=str(up(cost + extra)),
        gap=str(lower),
    )


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run without -O")
    p = argparse.ArgumentParser()
    p.add_argument("--write", action="store_true")
    args = p.parse_args()
    out = json.dumps(run(), indent=2) + "\n"
    if args.write:
        RECORD.write_text(out)
    else:
        assert RECORD.read_text() == out
    print(out, end="")
