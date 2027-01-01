"""Z2 lattice gauge theory on a 2x2 spatial torus: the transfer-matrix gap closes as beta grows.

Same kernel as WilsonOneBoxTransfer.lean (half potential, heat step averaged over gauge changes).
Illustration of SU2.fixed_volume_gap_closes in a case small enough to diagonalize exactly.
"""
import itertools
import os
for v in ("OPENBLAS_NUM_THREADS", "VECLIB_MAXIMUM_THREADS"):
    os.environ[v] = "2"
import numpy as np

sites = list(itertools.product(range(2), range(2)))
ix = {s: i for i, s in enumerate(sites)}
step = lambda s, m: tuple((c + 1) % 2 if j == m else c for j, c in enumerate(s))
link = lambda s, m: 2 * ix[s] + m
us = np.array(list(itertools.product([1, -1], repeat=8)))
pot = sum(us[:, link(s, 0)] * us[:, link(step(s, 0), 1)] * us[:, link(step(s, 1), 0)]
          * us[:, link(s, 1)] for s in sites)
prev = np.inf
for b in (0.5, 1.0, 2.0, 3.0, 4.0):
    K = 0
    for h in itertools.product([1, -1], repeat=4):
        gauge = np.array([h[ix[s]] * h[ix[step(s, e)]] for s in sites for e in range(2)])
        K = K + np.exp(b * (us @ (us * gauge).T - 8))
    half = np.exp(b / 2 * (pot - 4))
    e = np.sort(np.linalg.eigvalsh(K * half[:, None] * half[None, :]))[::-1]
    gap = -np.log(e[1] / e[0])
    print(f"beta={b}: gap={gap:.3e}")
    assert 0 < gap < prev
    prev = gap
print("PASS")
