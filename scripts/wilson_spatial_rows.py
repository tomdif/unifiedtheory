"""Independent numerical row and pole checks for WILSON_SPATIAL_POLE.

Build the exact signed paths in tree coordinates and evaluate their Bloch
symbols in complex double precision. This checks conventions. The companion
integer certificate proves the polynomial inequality on the full cube.
"""

from itertools import product, permutations, combinations
from fractions import Fraction
from math import factorial, acosh
from pathlib import Path
import json
import os

for var in ["OMP_NUM_THREADS", "OPENBLAS_NUM_THREADS", "MKL_NUM_THREADS", "VECLIB_MAXIMUM_THREADS"]:
    os.environ[var] = "1"

import numpy as np
from scipy.linalg import eigh, null_space, det as determinant

OUT = Path(__file__).resolve().parents[1] / "data" / "wilson_spatial_rows.json"
AX = range(4)
O = (0,) * 4
CORNERS = list(product((0, 1), repeat=4))
ID = {u: i for i, u in enumerate(CORNERS)}


def step(x, i, d):
    return tuple(a + (i == j) * d for j, a in enumerate(x))


tree = set()
for x in CORNERS[1:]:
    mu = next(j for j in AX if x[j])
    tree.add(4 * ID[step(x, mu, -1)] + mu)
KEEP = [i for i in range(64) if i not in tree]


def segments(seq, x=O):
    for i, d in seq:
        if d == -1:
            x = step(x, i, -1)
        index = 4 * ID[tuple(a % 2 for a in x)] + i
        yield index, tuple(a // 2 for a in x), d
        if d == 1:
            x = step(x, i, 1)


def detours():
    for y in product((-1, 0, 1), repeat=3):
        w = Fraction(1, 2 ** (3 + sum(bool(i) for i in y)))
        steps = [(i, d) for i, d in enumerate(y, 1) if d]
        for seq in permutations(steps):
            yield w / factorial(len(seq)), list(seq)


def build():
    G = {}

    def add(r, i, x, q):
        if x not in G:
            G[x] = np.zeros((100, 64))
        G[x][r, i] += float(q)

    r = 0
    for x in CORNERS:
        for i, j in combinations(AX, 2):
            for u, z, q in segments([(i, 1), (j, 1), (i, -1), (j, -1)], x):
                add(r, u, z, q)
            r += 1
    for i in AX:
        for a, f in detours():
            seq = f + [(i, 1)] * 2 + [(j, -d) for j, d in f[::-1]]
            for u, z, q in segments(seq):
                add(96 + i, u, z, a * q)
    assert len(list(detours())) == 79
    assert sum(a for a, f in detours()) == 1
    return {z: A[:, KEEP] for z, A in G.items()}


G = build()


def raw(k, s, t):
    def W(k):
        return sum(A * np.exp(1j * np.dot(k, z)) for z, A in G.items())

    return W(-k).T @ (np.array([1] * 96 + [t, s, s, s])[:, None] * W(k))


def modes(k, s, t):
    if np.linalg.norm(k) < 1.0e-9:
        return np.array(
            sorted([s] * 3 + [4 * j * (4 * j + 4) for j in [1, 1, 1, 2, 2, 2, 3] for _ in range(2)])
        )
    diag = []
    masses = []
    pin = []
    B = 1 / t
    for bit in product([0, 1], repeat=3):
        p = np.array(k) / 2 + np.pi * np.array(bit)
        r = 2 * np.sin(p / 2)
        d = (1 - 2 * np.array(bit)) * 2 * np.cos(p / 2)
        u = null_space(r.reshape((1, 3)))
        C = np.prod((d / 2) ** 2) / np.sqrt(8)
        l = r @ r
        B += 2 * C * C / l
        diag.extend([l * (l + 4) / (l + 2)] * 2)
        masses.extend([1 / (l + 2)] * 2)
        pin.append(C * d[:, None] * u)
    pin.append(2 * np.sin(np.array(k)[:, None] / 2))
    P = np.column_stack(pin)
    H = np.diag(diag + [0]) + s * P.T @ P
    return eigh(H, np.diag(masses + [1 / B]), eigvals_only=True)


def threshold(s, t):
    return min(12, s, s * (0.25 + 4 / t), s * (0.125 + 8 / t), s * (0.0625 + 12 / t))


def main():
    ks = [
        [0.0, 0.0, 0.0],
        [np.pi, 0.0, 0.0],
        [np.pi, np.pi, 0.0],
        [np.pi] * 3,
        [0.12, 0.41, 1.73],
        [2.83, 2.71, -2.1],
        [-0.13, 2.94, 0.0],
    ]
    strengths = [
        (4.0, 4.0),
        (12.0, 16 / 3),
        (18.0, 18.0),
        (32.0, 32.0),
        (48.0, 64.0),
        (130.0, 420.0),
        (250.0, 10000.0),
    ]
    data = []
    for s, t in strengths:
        det = []
        lo = []
        for k in ks:
            eig = modes(k, s, t)
            lo.append(eig[0])
            h = raw(np.array([0] + k), s, t)
            assert np.linalg.eigvalsh(h)[0] > 1e-7
            for w in (0.74, 0.38j, 2.51, 0.71 + 0.21j):
                left = determinant(raw(np.array([w] + k), s, t)) / determinant(h)
                right = np.prod(1 + (2 - 2 * np.cos(w)) / eig)
                det.append(abs(left / right - 1))
        assert max(det) < 2.0e-10, (s, t, max(det))
        y = threshold(s, t)
        assert abs(min(lo) - y) < 1.0e-10
        mass = acosh(1 + y / 2)
        k = ks[np.argmin(lo)]
        singular = np.linalg.svd(raw(np.array([mass * 1j] + k), s, t), compute_uv=False)
        assert singular[-1] < 2.0e-10
        data.append(
            {
                "s": s,
                "t": t,
                "Y": y,
                "mass": mass,
                "corner_Y": lo[:4],
                "determinant_ratios": len(det),
                "max_relative_error": max(det),
                "min_singular_at_predicted_pole": singular[-1],
            }
        )
    OUT.write_text(json.dumps(data, indent=2) + "\n")
    print(
        len(KEEP),
        sum(a["determinant_ratios"] for a in data),
        max(a["max_relative_error"] for a in data),
    )
    for a in data:
        print(a["s"], a["t"], a["Y"], a["mass"])


if __name__ == "__main__":
    main()
