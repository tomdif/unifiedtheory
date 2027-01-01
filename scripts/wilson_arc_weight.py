"""Replay WILSON_ARC_WEIGHT constants and check the Hilbert argument on finite spin rings."""

import os

for key in ("VECLIB_MAXIMUM_THREADS", "OPENBLAS_NUM_THREADS", "OMP_NUM_THREADS", "MKL_NUM_THREADS"):
    os.environ[key] = "1"

import argparse
from fractions import Fraction as Q
from math import factorial
import json
from pathlib import Path
import numpy as np

OUT = Path(__file__).resolve().parents[1] / "data" / "wilson_arc_weight.json"


def constants():
    m = Q(".2086")
    gamma = 6 * Q(".880") - 5 - Q(".684") * Q(".391653721")
    assert gamma == Q(".012108854836")

    def upper(x):
        assert x * x / (13 * 14) < Q(1, 2)
        return sum(x**i / factorial(i) for i in range(2, 11, 2)) + 2 * x**12 / factorial(12)

    a, b = upper(m / 2), upper(m)
    row = Q(".185") * max(12 * a, 4 * a + 2 * b)
    assert row < Q(".012108008") < gamma and (7 * m) ** 2 > 2
    return dict(gamma=str(gamma), upper=str(row), slack_nano_floor=int(10**9 * (gamma - row)))


def close(x, y, tol=2e-10):
    np.testing.assert_allclose(x, y, atol=tol, rtol=tol)


def hodge(n, p):
    # Coordinates are sqrt(p)*values in the ambient Euclidean space.
    S = np.arange(2**n)
    root = np.sqrt(p)

    def frames(i, j=None):
        # Columns span ran Q_i (one centered contrast per i-fiber)
        # or ran Q_i ∩ ran Q_j (a centered checkerboard in every pair-fiber).
        masks = [0, 1 << i]
        if j is not None:
            masks += [x + (1 << j) for x in masks]
        base = S[(S & masks[-1]) == 0]
        frame = np.zeros((len(S), len(base)))
        for k, u in enumerate(masks):
            frame[base + u, np.arange(len(base))] = (1 if k in (0, 3) else -1) / root[base + u]
        return frame / np.linalg.norm(frame, axis=0)

    F = [frames(i) for i in range(n)]
    d = np.hstack(F).T
    k = len(d) // n
    D = []
    for i in range(n):
        for j in range(i):
            r = frames(i, j).T
            Tij = np.zeros((len(r), len(d)))
            for l, t in [(i, 1), (j, -1)]:
                Tij[:, l * k : (l + 1) * k] = t * (r @ F[l])
            D.append(Tij)
    D = np.vstack(D)
    close(D @ d, 0)
    A = d @ d.T + D.T @ D
    inv = np.linalg.inv(A)
    close(d.T @ inv @ d, np.eye(len(p)) - np.outer(root, root))
    row = np.zeros((n, n))
    for i in range(n):
        for j in range(i):
            block = A[i * k : (i + 1) * k, j * k : (j + 1) * k]
            row[i, j] = row[j, i] = np.linalg.norm(block, ord=2)
            if (i - j) not in (1, n - 1):
                close(block, 0)
    floor = np.linalg.eigvalsh(A)[0]
    assert floor > 0
    rate = np.arccosh(1 + 0.999 * floor / row.sum(axis=1).max())
    return d, A, inv, rate


def cases(n, b, h):
    inds = np.arange(2**n)
    spins = ((inds[:, None] >> np.arange(n)) & 1) * 2 - 1
    p = np.exp(b * np.sum(spins * np.roll(spins, 1, axis=1), axis=1) + spins @ np.asarray(h))
    p /= p.sum()
    root = np.sqrt(p)
    d, A, inv, rate = hodge(n, p)

    def read(S):
        z = (spins[:, S] + 1) // 2 @ (1 << np.arange(len(S)))
        cols = np.eye(1 << len(S))[z] * root[:, None]
        cols /= np.linalg.norm(cols, axis=0)
        return cols - np.outer(root, root @ cols)

    trial = 0
    ratios = []
    for a in range(n - 1):
        t = np.arange(n)
        delta = np.minimum(np.maximum(t - a, 0), n - t)
        left = read(np.arange(a + 1))
        for s in range(1, (n - a) // 2 + 1):
            right = read(np.where(delta >= s)[0])
            w = rate * np.minimum(s, delta)
            y = np.repeat(w, len(d) // n)
            sym = np.cosh(np.subtract.outer(y, y))
            assert np.linalg.eigvalsh(A * sym)[0] > 0
            corr = left.T @ right
            rho = np.linalg.norm(corr, ord=2)
            c = np.cosh(s * rate)
            ratios.append(c * rho)
            assert c * rho <= 1 + 1e-11
            U = np.hstack([left, right])
            G = d @ U
            block = G.T @ (inv * sym) @ G
            target = np.block([[left.T @ left, c * corr], [c * corr.T, right.T @ right]])
            close(block, target)
            assert np.linalg.eigvalsh(block)[0] > -1e-11
            trial += 1
    # One function per weight level, with the full real inner product on each cut.
    cols = np.hstack([read([i])[:, 0:1] for i in range(n)])
    w = rate * np.minimum(np.arange(n), n - np.arange(n))
    y = np.repeat(w, len(d) // n)
    G = d @ cols
    z = G.T @ (inv * np.cosh(np.subtract.outer(y, y))) @ G
    close(z, cols.T @ cols * np.cosh(np.subtract.outer(w, w)))
    assert np.linalg.eigvalsh(z)[0] > -1e-11
    return dict(
        sites=n,
        checks=trial,
        min_log10=round(float(np.log10(p.min())), 5),
        rate=round(float(rate), 7),
        worst_ratio=round(float(max(ratios)), 7),
    )


def main():
    p = argparse.ArgumentParser()
    p.add_argument("--write", action="store_true")
    args = p.parse_args()
    record = dict(
        constants=constants(),
        scope="Finite spin rings test the algebra only",
        rings=[
            cases(n, b, h * np.cos(np.arange(n) + 0.4))
            for n in (4, 5, 6)
            for b, h in [(0.38, 0), (-0.72, 0.2), (0.6, 5), (1.1, -1.3)]
        ],
    )
    record["two_list_checks"] = sum(i["checks"] for i in record["rings"])
    if args.write:
        OUT.write_text(json.dumps(record, sort_keys=True, indent=2) + "\n")
    else:
        assert record == json.loads(OUT.read_text())
    print(
        record["constants"], record["two_list_checks"], max(i["worst_ratio"] for i in record["rings"])
    )


if __name__ == "__main__":
    main()
