#!/usr/bin/env python3
"""Wilson full-space heat bath with an exterior-field dependent local gap.

See WILSON_STAPLE_GAP.md. Replay needs python-flint and the same four
companion files as wilson_four_links.py. The numerical solver is not needed.
"""
import argparse
from functools import lru_cache
from hashlib import sha256
from itertools import combinations, combinations_with_replacement, permutations
import json
from pathlib import Path
import sys

from flint import arb as A, ctx, fmpq as F, fmpq_mat as Mat

from wilson_four_links import ROOT, SOURCE, FILES, inequalities

RECORD = ROOT / "data" / "wilson_staple_gap.json"
BETA = 700
GRID = 10**8
RATE = 863
SLOPE = 60
STEP = 64
J = range(4)
EDGES = list(combinations(J, 2))


class Bounds:
    def __init__(self, source, bits, beta=BETA, step=STEP, exterior=5):
        assert exterior in (3, 5)
        self.exterior = exterior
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
        c.B = A(beta) / 1000
        # Set every integration node at the requested precision before caching.
        nodes = [(A(i) / (c.N + 1)).cos_pi() for i in range(1, c.N + 1)]
        c.quad = [(t, 2 * (1 - t * t) / (c.N + 1)) for t in nodes]
        limit = ((exterior + 1) * beta * c.D + 999) // 1000
        self.root = (exterior * beta * c.D + 999) // 1000
        self.beta = beta
        self.base = sdef.inequalities
        self.c = c

        @lru_cache(None)
        def minimum(n):
            return -c.extent(0, min(n, limit))[11]

        gram.minimum = minimum
        knots = [(i, min(i + step, limit)) for i in range(0, limit, step)]
        self.table = {
            (i, j): gram.pair(beta, knots[i], knots[j])
            for i, j in combinations_with_replacement(range(len(knots)), 2)
        }

        def tiles(x):
            return range(x[0] // step, (min(limit, x[1]) + step - 1) // step)

        @lru_cache(None)
        def direct(x, y):
            ix = tiles(c.tilted(x, y, c.hi(c.B)))
            iy = tiles(c.tilted(y, x, c.hi(c.B)))
            val = max(self.table[min(i, j), max(i, j)] for i in ix for j in iy)
            return min(val, c.pair(x, y, ()))

        self.direct = direct

    def local(self, box, rate=RATE, slope=SLOPE):
        c = self.c
        C, R, T, D = {}, {}, {}, {}
        for i, j in EDGES:
            rest = [p for p in J if p != i and p != j]
            x, y = sorted([box[i], box[j]])
            C[i, j] = C[j, i] = self.direct(x, y)
            R[i, j] = R[j, i] = c.pair(x, y, tuple(box[p] for p in rest))
            for p in rest:
                T[i, j, p] = T[j, i, p] = c.pair(x, y, (box[p],))
        assert max(max(C.values()), max(R.values()), max(T.values())) < 1
        for i, j in permutations(J, 2):
            D[i, j] = min(
                c.descend(T[i, k, j], R[i, 6 - i - j - k] ** 2) for k in J if k not in (i, j)
            )
        q = [min(c.descend(C[i, j], D[i, j]) for j in J if i != j) for i in J]
        d = [c.hi(sum(D[i, j] for j in J if j != i) / 3) for i in J]
        rounded = [
            c.ceiling(c.hi(x) * GRID)
            for x in [
                max(C.values()),
                max(T.values()),
                max(R.values()),
                *d,
                *q,
                *[R[k] for k in EDGES],
            ]
        ]
        assert all(0 <= x < GRID for x in rounded)
        squares = sum((s * 1000) ** 2 for s in sorted(x for x, y in box)[:3])
        mu = rate * (GRID // 1000) - (slope * (GRID // 1000) * squares) // (
            3 * (self.exterior * self.beta * c.D) ** 2
        )
        assert 0 < mu < GRID
        return (mu, *rounded)


def test(base, params, rows):
    # Pay for D, Q, and all the individual pair correlations in a single
    # quadratic form on the four unequal singleton norms.
    g, C, T, R, *costs = (F(v, GRID) for v in params)
    d, q, r = costs[:4], costs[4:8], costs[8:]
    if len(rows) != 9:
        raise ValueError("bad witness")
    u = [sum(v[0] ** 2 for v in rows[k]) for k in (0, 1, 2)]
    wr, wq, wd = u
    wd += sum(v[1] ** 2 for v in rows[3]) * (1 - C)

    def form(i):
        M = inequalities(
            base, [F(int(k == i)) for k in range(6)], g, C, T, R, F(0), F(0), F(0), F(int(i == 6))
        )
        val = F(0)
        for mat, vs in zip(M, rows):
            for v in vs:
                assert len(mat) == len(v) and all(type(k) is int for k in v)
                val += sum(x * a * b for a, line in zip(v, mat) for b, x in zip(v, line))
        return val

    bound = form(6) + sum(abs(form(i)) for i in range(1, 6))
    if bound >= 0:
        return False
    diag = bound + form(0)
    mat = Mat(4, 4)
    for i in J:
        mat[i, i] = -diag - wd * d[i] - wq * q[i]
    for (i, j), a in zip(EDGES, r):
        mat[i, j] = mat[j, i] = -wr * a / 3
    # Symmetric positive definiteness by leading principal minors.
    return all(Mat([[mat[i, j] for i in range(n)] for j in range(n)]).det() > 0 for n in range(1, 5))


def cover(B, records, propose=None, rate=RATE, slope=SLOPE, progress=None):
    todo = [((0, B.root),) * 4]
    count = leaves = 0
    while todo:
        box = todo.pop()
        width = max(b - a for a, b in box)
        if propose is not None:
            record = None
            if width <= (B.root + 3) // 4:
                params = B.local(box, rate, slope)
                record = propose(B.base, params)
            records.append(record)
        else:
            record = records[count]
            if record is not None:
                params = B.local(box, rate, slope)
                assert test(B.base, params, record), (box, params)
        count += 1
        if record is None:
            assert width > 1, box
            todo.extend(B.c.children(box))
        else:
            leaves += 1
        if progress is not None and count % 2000 == 0:
            progress(count, leaves, box)
    assert count == len(records)
    return dict(
        boxes=count,
        leaves=leaves,
        pairs=len(B.table),
        pair_ceiling=B.c.ceiling(max(B.table.values()) * GRID),
    )


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run without -O")
    p = argparse.ArgumentParser()
    p.add_argument("--source", type=Path, default=SOURCE)
    p.add_argument("--bits", type=int, default=192)
    args = p.parse_args()
    B = Bounds(args.source, args.bits)
    data = json.loads(RECORD.read_text())
    assert [BETA, RATE, SLOPE] == data["inputs"]
    report = cover(B, data["tree"])
    assert report == data["report"]
    print(json.dumps(report, indent=2))
