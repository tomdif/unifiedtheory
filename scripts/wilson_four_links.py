#!/usr/bin/env python3
"""Replay the four-link Wilson gap through b=.660 in four dimensions.

The finite inequalities are re-evaluated over Q. Only the kernel and final
decay estimates use Arb. No solver and no sampling. See WILSON_FOUR_LINKS.md.
"""
import argparse
from fractions import Fraction as F
from functools import lru_cache
from hashlib import sha256
from itertools import combinations_with_replacement, combinations, permutations
import json
from pathlib import Path
import sys

from flint import arb as A, ctx

ROOT = Path(__file__).resolve().parents[1]
SOURCE = ROOT.parent / "yang_mills_mass_gap" / "circle" / "plaquette_gap_20261211" / "physical"
RECORD = ROOT / "data" / "wilson_four_links.json"
FILES = {
    "../certify.py": "09e535b8ee4cbe77c92633d304bca28225ee8780a43635292f7d235d7f3d6639",
    "star/gram.py": "0bb9102a31dd4d8550e7c584d97b5e6e8003d0815f0d1f9a5042fc9ea9a8669f",
    "sharp/improve.py": "423a702a4271defff44207102dc97f22d9440ab5da974b41be732b325fc02f97",
    "sharp/sdef.py": "f34114df557a994d30112939eaa93b64a897de83f43c5a08a324343dbaca2e51",
}
BETA = 660
MU = 835
U = 10**6
CAP = 166000


def inequalities(base, X, g, C, T, R, S, D, Q, j):
    c = (4 - g) / 4
    t = c * (4 * c - 1) / 3
    a, b, r, s, d, e = X
    v = (1 - g) * a
    w = (2 - g) * b / 2
    u = T * T * a + (1 - T * T) * R * R * a
    w1 = T * T * a + (1 - T * T) * r
    w2 = T * T * b + (1 - T * T) * a
    ub = a + r - 2 * d
    G = C * a + (1 - C) * d - v
    H = 2 * (C * b + (1 - C) * s - w)
    I = 2 * (C * a + (1 - C) * w1 - d)
    return base(X, g, C, T, R, S, D, Q, j) + [
        [[j, a, b], [a, (a + 3 * r) / 4, (a + d) / 2], [b, (a + d) / 2, (b + 4 * s + e) / 6]],
        [
            [a - r, a - v, 2 * (a - d)],
            [a - v, c * j - t * j, 2 * (b - w)],
            [2 * (a - d), 2 * (b - w), 2 * (b - e)],
        ],
        [[b - 2 * s + e]],
        [
            [C * c * j + (1 - C) * b - t * j, G, H],
            [G, C * a + (1 - C) * u - r, I],
            [H, I, C * (2 * b + 2 * s) + (1 - C) * (4 * w2 - 2 * ub) - 2 * (s + e)],
        ],
    ]


def verify(base, record):
    bounds, rows = record
    assert len(bounds) == 6 and all(type(q) is int and 0 <= q < U for q in bounds)
    params = [F(MU, 1000)] + [F(x, U) for x in bounds]

    def form(i):
        mats = inequalities(base, [F(int(k == i)) for k in range(6)], *params, F(int(i == 6)))
        assert len(mats) == len(rows)
        out = F(0)
        for mat, tests in zip(mats, rows):
            for v in tests:
                assert len(mat) == len(v) and all(type(x) is int for x in v)
                out += sum(x * a * b for a, row in zip(v, mat) for b, x in zip(v, row))
        return out

    upper = form(6) + sum(abs(form(i)) for i in range(6))
    assert upper < 0
    return -upper


def cell(c, box):
    J = range(4)
    C, R, T, D = {}, {}, {}, {}
    for i, j in combinations(J, 2):
        rest = [p for p in J if p != i and p != j]
        x, y = sorted([box[i], box[j]])
        C[i, j] = C[j, i] = c.pair(x, y, ())
        R[i, j] = R[j, i] = c.pair(x, y, tuple(box[p] for p in rest))
        for p in rest:
            T[i, j, p] = T[j, i, p] = c.pair(x, y, (box[p],))
    assert max(max(C.values()), max(R.values()), max(T.values())) < 1
    for i, j in permutations(J, 2):
        D[i, j] = min(c.descend(T[i, k, j], R[i, 6 - i - j - k] ** 2) for k in J if k not in (i, j))
    Q = max(min(c.descend(C[i, j], D[i, j]) for j in J if i != j) for i in J)
    d = max(c.hi(sum(D[i, j] for j in J if i != j) / 3) for i in J)
    # The positive diagonal shift suppresses oscillation of the trial vector.
    # Only the final Collatz-Wielandt ratios for the original R are used.
    v = [A(1)] * 4
    for _ in range(14):
        assert min(v) > 0
        w = [c.hi(sum(R[i, j] * v[j] for j in J if i != j)) for i in J]
        S = max(c.hi(a / (3 * b)) for a, b in zip(w, v))
        v = [c.hi(a + b * max(R.values()) * 2) for a, b in zip(w, v)]
    values = [
        c.ceiling(c.hi(x) * U) for x in [max(C.values()), max(T.values()), max(R.values()), S, d, Q]
    ]
    assert all(0 <= x < U for x in values)
    values[0] = min(values[0], CAP)
    values[5] = min(values[5], values[4] + (values[0] ** 2 * (U - values[4]) + U**2 - 1) // U**2)
    return values


def run(source, bits):
    for name, expected in FILES.items():
        assert sha256((source / name).read_bytes()).hexdigest() == expected, name
    for p in ("star", "sharp"):
        sys.path.insert(0, str((source / p).resolve()))
    import gram, sdef, improve

    c = improve.c
    for mod, name in zip(
        (gram, sdef, improve, c),
        ("star/gram.py", "sharp/sdef.py", "sharp/improve.py", "../certify.py"),
    ):
        assert Path(mod.__file__).resolve() == (source / name).resolve()
    assert bits >= 128
    ctx.prec = bits
    c.B = A(BETA) / 1000
    data = json.loads(RECORD.read_text())
    assert (data["B"], data["M"], data["cap"]) == (BETA, MU, CAP)
    cells = data["cells"]
    margin = min(verify(sdef.inequalities, w) for w in cells)
    limit = c.ceiling(6 * c.B * c.D)

    # An interpolated field is also bounded by the larger endpoint, at most 6B.
    @lru_cache(None)
    def minimum(n):
        return -c.extent(0, min(n, limit))[11]

    gram.minimum = minimum
    knots = [(i, min(i + 48, limit)) for i in range(0, limit, 48)]
    pairmax = max(gram.pair(BETA, x, y) for x, y in combinations_with_replacement(knots, 2))
    assert pairmax < A(163) / 1000 < A(CAP) / U
    end = c.ceiling(5 * c.B * c.D)
    todo = [((0, end),) * 4]
    count = leaves = 0
    while todo:
        box = todo.pop()
        values = cell(c, box)
        count += 1
        if any(all(a >= b for a, b in zip(bounds, values)) for bounds, _ in cells):
            leaves += 1
        else:
            assert max(b - a for a, b in box) > 1, (box, values)
            todo.extend(c.children(box))
    gamma = 6 * F(MU, 1000) - 5
    assert gamma == F(1, 100)
    rate = (1 + A(10) / 489).acosh()
    assert rate > A(2018) / 10000
    return dict(
        beta_milli=BETA,
        mu_milli=MU,
        gamma=str(gamma),
        dual_witnesses=len(cells),
        dual_margin_floor=margin.numerator // margin.denominator,
        pair_boxes=len(knots) * (len(knots) + 1) // 2,
        pair_cap_1e10=c.ceiling(pairmax * 10**10),
        boxes=count,
        leaves=leaves,
        mass_floor_1e8=c.floor(rate * 10**8),
    )


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run without -O")
    p = argparse.ArgumentParser()
    p.add_argument("--source", type=Path, default=SOURCE)
    p.add_argument("--bits", type=int, default=192)
    args = p.parse_args()
    print(json.dumps(run(args.source, args.bits), indent=2))
