#!/usr/bin/env python3
"""Exact four-link replay for WILSON_UNEQUAL_LINKS.md.

The optimizer only suggests integer rows. It is not imported for replay.
"""
import argparse
import gzip
import json
from pathlib import Path

from flint import fmpq as F, fmpq_mat as Mat
from wilson_staple_gap import Bounds, J, EDGES, GRID, SOURCE, ROOT

RECORD = ROOT / "data" / "wilson_unequal_links.jsonl.gz"
# Units of 1/1000 for the four inputs.
INPUTS = [750, 880, 114, 185]
TAU = F(38, 100)
LAM = F(5, 6)


def parameters(B, box, inputs):
    beta, rate, slope, cos = inputs
    assert B.beta == beta and B.exterior == 5 and len(box) == 4
    C, T, R, *tail = (F(a, GRID) for a in B.local(box)[1:])
    assert C <= F(cos, 1000)
    D, Q, r = tail[:4], tail[4:8], tail[8:]
    lengths = [F(lo * 1000, 5 * beta * B.c.D) ** 2 for lo, hi in box]
    mu = [F(rate, 1000) - F(slope, 3000) * (sum(lengths) - x) for x in lengths]
    top = max(mu)
    center = (top + min(mu)) / 2
    complement = 2 * (1 - 3 * C) / (1 - C)
    assert top < complement
    target = [m + (m - center) ** 2 / (complement - m) for m in mu]
    g = max(target)
    delta = [g - z for z in target]
    ell = [LAM**2 * (d - (1 + 3 * R) * d**2 / TAU) for d in delta]
    return (C, T, R, g, TAU, LAM, D, Q, r, ell)


def arrays(X, C, T, R, g, tau, lam):
    a, b, c, r, s, t, d, e, v, w, j, Sa, Da, Qa, L = X
    u = T * T * a + (1 - T * T) * R * R * a
    w1 = T * T * a + (1 - T * T) * r
    w2 = T * T * b + (1 - T * T) * a
    G = C * a + (1 - C) * d - v
    K = 2 * (C * b + (1 - C) * s - w)
    I = 2 * (C * a + (1 - C) * w1 - d)
    h2 = 4 * j - 7 * c + 3 * t
    return [
        [[Sa - r]],
        [
            [Qa, v, 3 * r, 3 * d],
            [v, c, 3 * a, 3 * b],
            [3 * r, 3 * a, 3 * a + 6 * r, 6 * a + 3 * d],
            [3 * d, 3 * b, 6 * a + 3 * d, 3 * b + 6 * s],
        ],
        [[Da, d, 2 * r], [d, b, 2 * a], [2 * r, 2 * a, 2 * a + 2 * r]],
        [[C * c + (1 - C) * b - t, -G], [-G, C * a + (1 - C) * Da - r]],
        [
            [T * b + (1 - T) * a - s, d - T * a - (1 - T) * r],
            [d - T * a - (1 - T) * r, (T + (1 - T) * R * R) * a - r],
        ],
        [
            [j, a, b, c],
            [a, (a + 3 * r) / 4, (a + d) / 2, (3 * a + v) / 4],
            [b, (a + d) / 2, (b + 4 * s + e) / 6, (b + w) / 2],
            [c, (3 * a + v) / 4, (b + w) / 2, (c + 3 * t) / 4],
        ],
        [[b - 2 * s + e]],
        [
            [a - r, a - v, 2 * (a - d)],
            [a - v, c - t, 2 * (b - w)],
            [2 * (a - d), 2 * (b - w), 2 * (b - e)],
        ],
        [
            [C * c + (1 - C) * b - t, G, K],
            [G, C * a + (1 - C) * u - r, I],
            [K, I, C * (2 * b + 2 * s) + (1 - C) * (4 * w2 - 2 * (a + r - 2 * d)) - 2 * (s + e)],
        ],
        [[g * (j - c) - h2 - L + tau * (h2 - 2 * lam * (j - c) + lam * lam * j / 4)]],
    ]


BASIS = [[F(int(k == i)) for k in range(15)] for i in range(15)]
DIMS = [1, 4, 3, 2, 2, 4, 1, 3, 3, 1]


def check(pars, rows):
    assert len(rows) == len(DIMS)
    weights = []
    for k, V in zip(DIMS, rows):
        assert all(len(v) == k and all(type(m) is int for m in v) for v in V)
        weights.append(
            [
                (i, j, (1 if i == j else 2) * sum(v[i] * v[j] for v in V))
                for i in range(k)
                for j in range(i + 1)
            ]
            if V
            else []
        )

    def form(x):
        blocks = arrays(x, *pars[:6])
        return sum(a[i][j] * m for a, ws in zip(blocks, weights) for i, j, m in ws)

    z = list(map(form, BASIS))
    bound = z[10] + sum(abs(v) for v in z[1:10])
    if bound >= 0:
        return False
    D, Q, r, ell = pars[6:]
    A = Mat(4, 4)
    for i in J:
        A[i, i] = -bound - z[0] - z[12] * D[i] - z[13] * Q[i] - z[14] * ell[i]
    for (i, j), v in zip(EDGES, r):
        A[i, j] = A[j, i] = -z[11] * v / 3
    return all(Mat([[A[i, j] for i in range(n)] for j in range(n)]).det() > 0 for n in range(1, 5))


def cover(B, inputs, records, propose=None, progress=None):
    todo = [((0, B.root),) * 4]
    count = leaves = 0
    while todo:
        box = todo.pop()
        width = max(b - a for a, b in box)
        if propose is not None:
            record = None
            if width <= (B.root + 3) // 4:
                pars = parameters(B, box, inputs)
                record = propose(pars)
            records(record)
        else:
            record = json.loads(next(records))
            if record is not None:
                pars = parameters(B, box, inputs)
                assert check(pars, record), (box, pars)
        count += 1
        if record is None:
            assert width > 1, box
            todo.extend(B.c.children(box))
        else:
            leaves += 1
        if progress is not None and count % 2000 == 0:
            progress(count, leaves, box)
    ceiling = B.c.ceiling(max(B.table.values()) * GRID)
    assert ceiling <= inputs[3] * (GRID // 1000)
    return dict(boxes=count, leaves=leaves, pairs=len(B.table), pair_ceiling=ceiling)


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("run without -O")
    p = argparse.ArgumentParser()
    p.add_argument("--source", type=Path, default=SOURCE)
    p.add_argument("--bits", type=int, default=192)
    args = p.parse_args()
    B = Bounds(args.source, args.bits, INPUTS[0])
    with gzip.open(RECORD, "rb") as records:
        assert INPUTS == json.loads(next(records))
        report = cover(B, INPUTS, records)
        assert report == json.loads(next(records)) and not records.read(1)
    print(json.dumps(report, indent=2))
