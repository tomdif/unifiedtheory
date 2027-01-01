"""Floating comparison of WILSON_SYM19_ZONE with Route B Wave 28.

The polynomial replay in wilson_sym19_zone.py is independent of this diagnostic.
No verifier main program or optimization run is invoked here.
"""

import os

for k in ("VECLIB_MAXIMUM_THREADS", "OPENBLAS_NUM_THREADS", "OMP_NUM_THREADS", "MKL_NUM_THREADS"):
    os.environ[k] = "1"

from itertools import product
from pathlib import Path
import sys
import numpy as np

base = Path(__file__).resolve().parents[1] / "mass_gap_swarm_20261221" / "route_b_affinity"
sys.path.insert(0, str(base))
import verify_wave28 as route

cell = route._build_cell_tuple(4, "polar_sym27", {"w1": 0.1, "w2": 0.15, "w3": 0.0})
origin = np.array(list(product((0, 1), repeat=4)))
aliases = origin.astype(bool)


def compare(k):
    H, B = route.v27._build_H0_B0_k(cell, 19.0, k)
    phase = np.exp(0.5j * k)
    t = np.sin(k / 4) ** 2
    y = np.where(aliases, 1 - t, t)
    a = 2 * np.sqrt(y)
    b = 4 * np.sqrt(t * (1 - t))
    lam = 4 * y.sum(1)
    w = lam[0] / lam
    d = 2 * np.sqrt(1 - y)
    g = (7 - 3 * (y.sum(1)[:, None, None] - y[:, :, None] - y[:, None, :])) / 34
    eye = np.eye(4)
    J = (
        eye[None, :, :]
        + g * a[:, :, None] * a[:, None, :]
        - 4 * eye[None, :, :] * (g * y[:, None, :]).sum(2)[:, :, None]
    )
    Q = d[:, :, None] * J / 4
    # Compare not only the response but the path symbols before solving.
    q = k[None, :] / 2 + np.pi * aliases
    e = np.exp(1j * (origin @ q.T)[:, :, None] + 0.5j * q[None, :, :]) / 4
    transforms = (eye[None, :, None, :] * e.transpose(0, 2, 1)[:, :, :, None]).reshape(64, 64)
    direct = (
        (phase.conj()[:, None] * (B.conj().T @ transforms) / 19).reshape(4, 16, 4).transpose(1, 0, 2)
    )
    np.testing.assert_allclose(direct, Q, atol=1e-13)
    M = Q @ Q.swapaxes(1, 2)
    U = (w[:, None, None] * M).sum(0) + lam[0] / 19 * eye
    V = ((w**2)[:, None, None] * M).sum(0)
    W = w.sum()
    z = U @ b
    C = V + (16 * lam[0] / W / (b @ b) ** 2) * np.outer(z, z)
    basis = np.linalg.svd(b[:, None])[0][:, 1:]
    A = np.linalg.inv(basis.T @ U @ basis)
    reduced = A @ basis.T @ C @ basis @ A
    f = phase[:, None] * basis
    vals, vec = np.linalg.eigh(H)
    assert abs(vals[:15]).max() < 1e-9 and vals[15] > 1e-9
    response = (vec[:, 15:].conj().T @ B @ f) / vals[15:, None]
    actual = response.conj().T @ response
    err = np.abs(actual - reduced).max()
    np.testing.assert_allclose(actual, reduced, atol=2e-10, rtol=2e-10)
    return np.abs(direct - Q).max(), err, np.linalg.eigvalsh(actual)[-1]


if __name__ == "__main__":
    pts = [
        np.array([x] * j + [0.0] * (4 - j))
        for x in (np.pi, 0.01, 0.3, 2 * np.pi / 3, np.pi / 2)
        for j in (1, 2, 3, 4)
    ]
    pts.extend(np.random.default_rng(1931).uniform(0, np.pi, (100, 4)))
    result = np.array([compare(k) for k in pts])
    assert round(max(result[:4, 2]), 5) == 2.02962
    print(
        len(pts),
        "momenta. Symbol and response errors:",
        result[:, :2].max(axis=0),
        "L=2 max:",
        max(result[:4, 2]),
    )
