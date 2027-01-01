#!/usr/bin/env python3
"""Fixed rectangle geometry and estimates for WILSON_STAPLE_WALL.md.
Reuses the tilted one-link bound and link enumeration in wilson_staple_geometry.py.
"""
import argparse
from collections import Counter
from fractions import Fraction as R
from functools import lru_cache
import json
from pathlib import Path
from wilson_staple_geometry import (
    ROOT,
    FORBIDDEN,
    arms,
    closed,
    check,
    sqrt_up,
    mean_check,
    cosh_upper,
)

RECORD = Path(__file__).resolve().parents[1] / "data" / "wilson_staple_wall.json"


def inside(e):
    return e not in FORBIDDEN and all(x >= a for x, a in zip(e[0], (0, -1, -1, -1)))


@lru_cache(None)
def pick(f, initial):
    paths = [z for z in arms(f) if not initial or ROOT not in z]
    assert len(paths) == (5 if initial else 6)
    allowed = [[e for e in path if inside(e)] for path in paths]
    paths = [p for p, v in zip(paths, allowed) if v]
    allowed = [v for v in allowed if v]

    def choices(j, used):
        if j == len(allowed):
            yield tuple(used)
            return
        for e in allowed[j]:
            if all(e not in closed(g) for g in used):
                yield from choices(j + 1, used + [e])

    out = next(choices(0, []))
    check(f, paths, out)
    assert all(inside(e) for e in out)
    return out


def run():
    mean_check()
    M = R(452, 1000)
    m = R(673, 1000)
    assert m * m >= M
    linear = R(14, 25)
    w = Counter({e: R(1, 18) for group in arms(ROOT) for e in group})
    assert len(w) == 18
    fixed = R(0)
    total_variance = R(0)
    cost = Counter()
    table = []
    for level in range(4):
        n = 5 if level == 0 else 6
        if level > 0:
            fixed += sum(w.values()) * R(103, 1000)
            w = Counter({e: v * R(44, 100) for e, v in w.items()})
        charges = Counter()
        nextw = Counter()
        counts = Counter()
        v = R(0)
        for f, weight in w.items():
            order = pick(f, level == 0)
            s = len(order)
            k = n - s
            assert s > 0 and weight > 0
            counts[k] += 1
            fixed += weight * (n + k * (k - 1) + s * k * linear) / n**2
            coeff = (s - 1 + k / linear) / n**2
            v += weight * s * (((s - 1) * m + k) ** 2 + R(s - 1, 2)) / n**4
            for e in order:
                nextw[e] += weight * coeff
                charges[e] += weight
        p = max(charges.values())
        cost.update(charges)
        total_variance += v
        table.append(
            dict(
                unselected=sorted(counts.items()),
                distinct=len(nextw),
                max_weight=str(p),
                variance=str(v),
            )
        )
        w = nextw
    fixed += sum(w.values()) * M
    diag = max(cost.values())
    mixed = 2 * sqrt_up(total_variance * diag)
    bounds = [R(506, 1000), R(22, 100), R(12, 100)]
    assert all(x < y for x, y in zip([fixed, mixed, diag], bounds))
    a, b, c = bounds
    gap = 6 * R(865, 1000) - 5 - R(36, 100) * a - (R(36, 100) * b) ** 2 / (4 * (1 - R(36, 100) * c))
    tangent = 1 - 5 * (1 - R(805, 1000))
    lower = R(6, 1000)
    assert min(gap, tangent) > lower
    rate = R(3, 20)
    delta = lower - 3 * R(173, 1000) * (cosh_upper(rate) - 1)
    assert delta > R(1, 10000)
    return dict(
        levels=table,
        fixed=str(fixed),
        mixed=str(mixed),
        diagonal=str(diag),
        rounded=list(map(str, bounds)),
        gap_after_square=str(gap),
        tangent=str(tangent),
        gap=str(lower),
        rate=str(rate),
        inverse_prefactor=10000,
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
        assert out == RECORD.read_text()
    print(out, end="")
