"""Small independent checks of the Schur and interpolation identities.

Double precision diagnostics. These values do not set constants in the proof.
"""

import argparse
import json
from itertools import product
from pathlib import Path
import numpy as np

if not __debug__:
    raise RuntimeError("Enable assertions")
OUT = Path(__file__).resolve().parents[1] / "data/wilson_isotropic_curvature.json"
bits = np.array(list(product(range(2), repeat=4)))
I = np.eye(4)


def adj(a):
    return np.swapaxes(a.conj(), -1, -2)


def op(a):
    return float(np.max(np.abs(a)))


def g(p):
    return np.expm1(1j * p)


def om(p):
    return (abs(g(p)) ** 2).sum(-1)


def maps(p, shift=True):
    x = np.sin(p / 2) ** 2
    z = g(2 * p)
    e = -g(-p)
    q = np.zeros(p.shape + (4,), complex)
    for j in range(4):
        t = [x[..., u] for u in range(4) if u != j]
        a, b, c = t
        q[..., j, j] = (1 + np.exp(1j * p[..., j])) * (1 - a) * (1 - b) * (1 - c) / 4
        for i in range(4):
            if i != j:
                u, v = [x[..., r] for r in range(4) if r not in (i, j)]
                q[..., i, j] = -z[..., i] * e[..., j] * (1 - (u + v) / 2 + u * v / 3) / 16
        if shift:
            P = 1 - (a + b + c) / 2 + (a * b + b * c + a * c) / 3
            q[..., :, j] += z * (e[..., j] * P / 16)[..., None]
    return q


def covariance(q, n, shift=True):
    if not n:
        return I / om(q)[..., None, None]
    p = q[..., None, :] / 2 + np.pi * bits
    A = maps(p, shift)
    return (A @ covariance(p, n - 1, shift) @ adj(A)).sum(axis=-3) + I / 12


def matrix(q, r):
    p = q[None, :]
    mat = I[None, ...]
    for _ in range(r):
        p = (p[:, None, :] / 2 + np.pi * bits).reshape(-1, 4)
        mat = np.repeat(mat, 16, axis=0) @ maps(p)
    return p, mat


def precision(q, m):
    a = np.linalg.inv(m)
    h = g(q)
    u = a @ h
    return a - np.outer(u, u.conj()) / (h.conj() @ u)


def curl(p):
    h = g(p)
    return np.stack(
        [h[..., i, None] * I[j] - h[..., j, None] * I[i] for i in range(4) for j in range(i + 1, 4)],
        axis=-2,
    )


def main():
    qs = np.array(
        [
            [0.22, 0.71, 1.3, 2.1],
            [0.97, -2.02, 0.61, -1.4],
            [np.pi, np.pi, 0, 0],
            [0.04, 0, 0.07, -0.09],
            [0.2, 0.05, -0.32, 0.08],
        ]
    )
    residual = {
        key: 0
        for key in [
            "shift",
            "transposed_shift",
            "precision",
            "assembly",
            "curl",
            "block00",
            "cross",
            "row0",
            "gradient",
        ]
    }
    maxima = {}

    def bound(key, a, b):
        residual[key] = max(residual[key], op(a - b) / max(1, op(a), op(b)))

    count = 0
    for q in qs:
        for j, r in [(0, 1), (0, 2), (0, 3), (1, 1), (1, 2), (2, 1)]:
            count += 1
            s = j + r
            n = 2**r
            p, Q = matrix(q, r)
            h = g(q)
            M = covariance(q, s)
            K = precision(q, M)
            bound("precision", K, precision(q, covariance(q, s, False)))
            bound("gradient", K @ h, np.zeros(4))
            D = np.linalg.inv(M)
            W = I.astype(complex) / 12
            for t in range(1, r):
                _, L = matrix(q, t)
                W += (L @ adj(L)).sum(0) / 12
            A = covariance(p, j)
            B = Q @ A @ adj(Q)
            R = B[1:].sum(0) + W
            bound("assembly", R + B[0], M)
            rawp = q[None, :]
            raw = I[None, ...]
            for _ in range(r):
                rawp = (rawp[:, None, :] / 2 + np.pi * bits).reshape(-1, 4)
                raw = np.repeat(raw, 16, axis=0) @ maps(rawp, False)
            # Raw and shifted maps agree on the tested sources.
            bound("shift", adj(Q) @ K, adj(raw) @ K)
            bound("transposed_shift", K @ Q, K @ raw)
            C = curl(p)
            response = C @ A @ adj(Q) @ K
            actual = C @ covariance(p, j, False) @ adj(raw) @ K
            bound("curl", response, actual)
            Z = A / (n * n)
            U = Q * n
            G = Z[0] - Z[0] @ adj(U[0]) @ D @ U[0] @ Z[0]
            if np.linalg.cond(U[0]) < 50 and np.linalg.norm(q) < 2.7:
                E = np.linalg.inv(U[0])
                bound("block00", G, E @ (R - R @ D @ R) @ adj(E))
                bound(
                    "cross", -Z[0] @ adj(U[0]) @ D @ U[1:] @ Z[1:], -E @ (I - R @ D) @ U[1:] @ Z[1:]
                )
                bound("row0", response[0], C[0] @ np.linalg.inv(Q[0]) @ (I - R @ K))
            Y = np.array(list(product(range(n), repeat=4)))
            # Only samples of cell rows. No extrapolation in n.
            phase = np.exp(1j * Y[:19] @ p.T)
            rows = (phase @ response.reshape(len(p), -1)) / max(1e-20, np.linalg.norm(g(q)))
            maxima[r] = max(maxima.get(r, 0), op(rows))
    assert all(t < 2e-10 for t in residual.values()), residual
    return {
        "real_modes": len(qs),
        "stacks": count,
        "tested_equations": sorted(residual),
        "relative_entry_tolerance": 2e-10,
        "sampled_scaled_row_maxima": [round(maxima[i], 7) for i in (1, 2, 3)],
    }


if __name__ == "__main__":
    par = argparse.ArgumentParser()
    par.add_argument("--write", action="store_true")
    args = par.parse_args()
    data = json.dumps(main(), sort_keys=True, indent=2) + "\n"
    if args.write:
        OUT.write_text(data)
    assert OUT.read_text() == data
    print(data, end="")
