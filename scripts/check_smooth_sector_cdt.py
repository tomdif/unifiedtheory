#!/usr/bin/env python3
"""Cross-check diffusion against scipy.sparse.linalg.expm_multiply."""
from pathlib import Path

import numpy as np
import scipy.sparse as sp
from scipy.sparse.linalg import expm_multiply

from smooth_sector_cdt import expansion, moments, read_graph


def main():
    p, central = read_graph(Path("cdt_mc/runs/v4_T64_small.cfg"))
    n = p.shape[0]
    z = np.random.default_rng(4200).choice([-1., 1.], size=(n, 3))
    z[:, 1] *= central
    z[:, 2] = 0
    z[22, 2] = 1
    samples = np.array([32., 64., 128.])
    got = expansion(samples)[0] @ moments(p, z)
    for t, estimate in zip(samples, got):
        direct = expm_multiply((p-sp.eye(n))*(t/2), z)
        target = np.einsum("ij,ij->j", z, direct)
        np.testing.assert_allclose(estimate, target, rtol=2e-11, atol=2e-12)
        print(n, t, "maximum absolute difference", np.max(np.abs(estimate-target)))


if __name__ == "__main__":
    main()
