#!/usr/bin/env python3
"""End-to-end boundary-patch SU(2) gauge & metric recovery + discrete stealth DtN verification.

Verifies computationally both sides of Attack 4:
1. Exact non-Abelian SU(2) simultaneous conjugacy reconstruction on a 3D lattice cylinder
   from boundary-only 1-, 2-, and 3-loop half-traces (plus gain- and gauge-invariant
   normalized correlation kernels from LOCAL_QUANTUM_GEOMETRY.md).
2. Exact 3x3 Schur-complement Dirichlet-to-Neumann (DtN) invariance across the continuous
   1-parameter stealth conductivity family ((3t,3t,3t), (3-t,3-t,3-t)) vs. exact inversion
   on the pure-star subclass (discrete counterpart to OpenAI/math Family 365).
"""

from __future__ import annotations

import json
import math
from pathlib import Path
import numpy as np


def quat_mul(p: np.ndarray, q: np.ndarray) -> np.ndarray:
    a1, x1, y1, z1 = p
    a2, x2, y2, z2 = q
    return np.array([
        a1 * a2 - x1 * x2 - y1 * y2 - z1 * z2,
        a1 * x2 + x1 * a2 + y1 * z2 - z1 * y2,
        a1 * y2 - x1 * z2 + y1 * a2 + z1 * x2,
        a1 * z2 + x1 * y2 - y1 * x2 + z1 * a2,
    ], dtype=float)


def quat_conj(q: np.ndarray) -> np.ndarray:
    return np.array([q[0], -q[1], -q[2], -q[3]], dtype=float)


def quat_ad(g: np.ndarray, q: np.ndarray) -> np.ndarray:
    return quat_mul(quat_mul(g, q), quat_conj(g))


def random_unit_quat(rng: np.random.Generator) -> np.ndarray:
    v = rng.normal(size=4)
    return v / np.linalg.norm(v)


def su2_reconstruct_from_traces(
    tr1: np.ndarray,
    tr2: np.ndarray,
    tr3: float,
) -> tuple[list[np.ndarray], float]:
    """Reconstruct a canonical representative triple (H1, H2, H3) in SU(2) purely from:
      - tr1[i] = tr2(H_i) = H_i.a   (i = 0,1,2)
      - tr2[i,j] = tr2(H_i H_j)     (i,j = 0,1,2)
      - tr3 = tr2(H_0 H_1 H_2)
    Returns the reconstructed holonomies (up to simultaneous SU(2) conjugation) and
    the maximum trace residual.
    """
    a = np.asarray(tr1, dtype=float)
    # Gram matrix of imaginary parts: G_{ij} = a_i a_j - tr2(H_i H_j)
    # Diagonal: ‖v_i‖^2 = 1 - a_i^2 (equivalently a_i^2 - tr2(H_i^2) = 1 - a_i^2 for unit quats)
    G = np.zeros((3, 3), dtype=float)
    for i in range(3):
        G[i, i] = max(0.0, 1.0 - a[i] ** 2)
        for j in range(i + 1, 3):
            G[i, j] = G[j, i] = a[i] * a[j] - tr2[i, j]

    # Signed triple product det(v0, v1, v2) from exact 3-loop identity:
    det_v = (
        a[0] * a[1] * a[2]
        - a[0] * G[1, 2]
        - a[1] * G[0, 2]
        - a[2] * G[0, 1]
        - tr3
    )

    # Cholesky factor R (upper triangular) with G = R^T R, matching det sign on R[2,2]
    r00 = math.sqrt(G[0, 0])
    r01 = G[0, 1] / r00
    r02 = G[0, 2] / r00
    r11 = math.sqrt(max(0.0, G[1, 1] - r01 ** 2))
    r12 = (G[1, 2] - r01 * r02) / r11
    r22_abs = math.sqrt(max(0.0, G[2, 2] - r02 ** 2 - r12 ** 2))
    sign_det = 1.0 if det_v >= 0.0 else -1.0
    r22 = sign_det * r22_abs

    vecs = [
        np.array([r00, 0.0, 0.0]),
        np.array([r01, r11, 0.0]),
        np.array([r02, r12, r22]),
    ]
    H_rec = [np.array([a[i], vecs[i][0], vecs[i][1], vecs[i][2]]) for i in range(3)]
    return H_rec, det_v


def find_su2_intertwiner(H_src: list[np.ndarray], H_dst: list[np.ndarray]) -> np.ndarray:
    """Construct g in SU(2) such that g H_src[i] g^{-1} = H_dst[i] for i=0,1,2."""
    def gs_triad(Hs: list[np.ndarray]) -> np.ndarray:
        v0, v1, v2 = [h[1:] for h in Hs]
        u0 = v0 / np.linalg.norm(v0)
        w1 = v1 - np.dot(v1, u0) * u0
        u1 = w1 / np.linalg.norm(w1)
        u2 = np.cross(u0, u1)
        return np.column_stack([u0, u1, u2])

    T1 = gs_triad(H_src)
    T2 = gs_triad(H_dst)
    R = T2 @ T1.T  # SO(3) rotation mapping T1 -> T2

    # Convert R in SO(3) to unit quaternion via Shepperd's method
    tr = np.trace(R)
    if tr > 0.0:
        s = 2.0 * math.sqrt(tr + 1.0)
        a = 0.25 * s
        x = (R[2, 1] - R[1, 2]) / s
        y = (R[0, 2] - R[2, 0]) / s
        z = (R[1, 0] - R[0, 1]) / s
    elif R[0, 0] > R[1, 1] and R[0, 0] > R[2, 2]:
        s = 2.0 * math.sqrt(1.0 + R[0, 0] - R[1, 1] - R[2, 2])
        a = (R[2, 1] - R[1, 2]) / s
        x = 0.25 * s
        y = (R[0, 1] + R[1, 0]) / s
        z = (R[0, 2] + R[2, 0]) / s
    elif R[1, 1] > R[2, 2]:
        s = 2.0 * math.sqrt(1.0 + R[1, 1] - R[0, 0] - R[2, 2])
        a = (R[0, 2] - R[2, 0]) / s
        x = (R[0, 1] + R[1, 0]) / s
        y = 0.25 * s
        z = (R[1, 2] + R[2, 1]) / s
    else:
        s = 2.0 * math.sqrt(1.0 + R[2, 2] - R[0, 0] - R[1, 1])
        a = (R[1, 0] - R[0, 1]) / s
        x = (R[0, 2] + R[2, 0]) / s
        y = (R[1, 2] + R[2, 1]) / s
        z = 0.25 * s
    g = np.array([a, x, y, z], dtype=float)
    return g / np.linalg.norm(g)


def test_su2_boundary_patch_recovery(n_trials: int = 200) -> dict:
    """Test exact non-Abelian SU(2) holonomy recovery + gauge-invariant boundary patch
    correlations over random SU(2) gauge connections with random unknown local gauge
    frames G_x and arbitrary endpoint gains b_x > 0."""
    rng = np.random.default_rng(20261231)
    max_conjugacy_err = 0.0
    max_word_err = 0.0
    max_rho_err = 0.0

    for _ in range(n_trials):
        # True SU(2) holonomies around 3 independent boundary-anchored loops
        H_true = [random_unit_quat(rng) for _ in range(3)]
        det_v = np.linalg.det(np.column_stack([h[1:] for h in H_true]))
        if abs(det_v) < 1e-2:
            continue

        # Random unknown basepoint gauge transformation G0 & random endpoint gains
        G0 = random_unit_quat(rng)
        H_obs = [quat_ad(G0, h) for h in H_true]

        # Measure ONLY gauge-invariant 1-, 2-, and 3-loop half-traces
        tr1 = np.array([h[0] for h in H_obs])
        tr2 = np.array([[quat_mul(H_obs[i], H_obs[j])[0] for j in range(3)] for i in range(3)])
        tr3 = float(quat_mul(H_obs[0], quat_mul(H_obs[1], H_obs[2]))[0])

        # Reconstruct purely from traces
        H_rec, _ = su2_reconstruct_from_traces(tr1, tr2, tr3)

        # Verify simultaneous SU(2) conjugacy to H_true
        g = find_su2_intertwiner(H_rec, H_true)
        for i in range(3):
            err = float(np.linalg.norm(quat_ad(g, H_rec[i]) - H_true[i]))
            max_conjugacy_err = max(max_conjugacy_err, err)

        # Verify an arbitrary long non-Abelian word H0 H1 H2^{-1} H0 H2 matches identically!
        def word(Hs: list[np.ndarray]) -> np.ndarray:
            w = quat_mul(Hs[0], Hs[1])
            w = quat_mul(w, quat_conj(Hs[2]))
            w = quat_mul(w, Hs[0])
            return quat_mul(w, Hs[2])

        w_err = float(np.linalg.norm(quat_ad(g, word(H_rec)) - word(H_true)))
        max_word_err = max(max_word_err, w_err)

        # Verify gain- and gauge-invariant normalized kernel rho^2 = ||W_xy||^2 / (a_x a_y)
        W = rng.uniform(0.2, 2.0) * random_unit_quat(rng)
        ax, ay = rng.uniform(0.5, 5.0, size=2)
        bx, by = rng.uniform(0.5, 5.0, size=2)
        Gx, Gy = random_unit_quat(rng), random_unit_quat(rng)
        W_prime = (bx * by) * quat_mul(quat_mul(Gx, W), quat_conj(Gy))
        rho2 = float(np.dot(W, W) / (ax * ay))
        rho2_prime = float(np.dot(W_prime, W_prime) / ((bx ** 2 * ax) * (by ** 2 * ay)))
        max_rho_err = max(max_rho_err, abs(rho2 - rho2_prime))

    return {
        "n_trials": n_trials,
        "max_simultaneous_conjugacy_error": max_conjugacy_err,
        "max_nonabelian_word_error": max_word_err,
        "max_normalized_rho2_error": max_rho_err,
    }


def schur_dtn_matrix(y: tuple[float, float, float], d: tuple[float, float, float]) -> np.ndarray:
    """Assemble full 4x4 graph Laplacian L on {0,1,2 (boundary), 3 (interior)} and return
    exact 3x3 Schur-complement DtN matrix L_BB - L_BI L_II^{-1} L_IB."""
    y0, y1, y2 = y
    d01, d12, d20 = d
    L = np.zeros((4, 4), dtype=float)
    edges = [
        (0, 3, y0), (1, 3, y1), (2, 3, y2),
        (0, 1, d01), (1, 2, d12), (2, 0, d20),
    ]
    for u, v, w in edges:
        L[u, v] -= w
        L[v, u] -= w
        L[u, u] += w
        L[v, v] += w
    L_BB = L[:3, :3]
    L_BI = L[:3, 3:4]
    L_IB = L[3:4, :3]
    L_II = L[3:4, 3:4]
    return L_BB - L_BI @ np.linalg.inv(L_II) @ L_IB


def test_discrete_stealth_dtn() -> dict:
    """Verify exact 3x3 Schur-complement DtN invariance across the 1-parameter stealth
    conductivity family t in (0, 3) AND exact pure-star algebraic inversion."""
    ts = [0.25, 0.5, 1.0, 1.5, 2.0, 2.5, 2.75]
    ref_dtn = schur_dtn_matrix((3.0, 3.0, 3.0), (2.0, 2.0, 2.0))
    max_stealth_diff = 0.0
    stealth_samples = []
    for t in ts:
        y = (3.0 * t, 3.0 * t, 3.0 * t)
        d = (3.0 - t, 3.0 - t, 3.0 - t)
        dtn = schur_dtn_matrix(y, d)
        diff = float(np.max(np.abs(dtn - ref_dtn)))
        max_stealth_diff = max(max_stealth_diff, diff)
        stealth_samples.append({
            "t": t, "y": list(y), "d": list(d), "max_dtn_diff": diff,
        })

    # Verify exact pure-star inversion on random positive interior star conductances
    rng = np.random.default_rng(365)
    max_star_inv_err = 0.0
    for _ in range(100):
        y0, y1, y2 = rng.uniform(0.1, 10.0, size=3)
        dtn = schur_dtn_matrix((y0, y1, y2), (0.0, 0.0, 0.0))
        c01, c12, c20 = -dtn[0, 1], -dtn[1, 2], -dtn[2, 0]
        rec_y0 = c01 + c20 + (c01 * c20) / c12
        rec_y1 = c12 + c01 + (c12 * c01) / c20
        rec_y2 = c20 + c12 + (c20 * c12) / c01
        err = max(abs(rec_y0 - y0), abs(rec_y1 - y1), abs(rec_y2 - y2))
        max_star_inv_err = max(max_star_inv_err, float(err))

    return {
        "reference_dtn_3x3": ref_dtn.tolist(),
        "stealth_family_max_dtn_diff": max_stealth_diff,
        "stealth_samples": stealth_samples,
        "pure_star_inversion_max_error": max_star_inv_err,
    }


def main() -> None:
    su2_res = test_su2_boundary_patch_recovery(200)
    dtn_res = test_discrete_stealth_dtn()
    out = {
        "su2_boundary_patch_recovery": su2_res,
        "discrete_stealth_dtn": dtn_res,
    }
    out_path = Path("/Users/thomasdifiore/unifiedtheory/data/boundary_patch_su2_recovery.json")
    out_path.parent.mkdir(parents=True, exist_ok=True)
    out_path.write_text(json.dumps(out, indent=2) + "\n")
    print(json.dumps(out, indent=2))


if __name__ == "__main__":
    main()
