#!/usr/bin/env python3
"""Gauge-invariant 4D SU(2) Schrodinger-functional boundary-face stiffness flow (L = 2, 3, 4).

Measures the EXACT gauge-invariant boundary-face twist stiffness H_SF(L, beta) on a
pinned 4D hypercube [0..L]^4:
  - All links on the boundary of [0..L]^4 are pinned to I.
  - We twist ONLY the pinned boundary links U_1(L, x1, x2, x3) on the x0 = L face by
    exp(i phi sigma_3 / 2). Every plaquette touching this face starts on the pinned
    boundary, so its ENTIRE SU(2) matrix P_bdry(x1, x2, x3) is strictly invariant under
    ALL interior gauge transformations g(x) (g|_{boundary} = I)!
  - Exact second derivative of -log Z(phi) at phi = 0:
      H_SF(L, beta) = (beta / 4) <sum P_bdry,0> - (beta^2 / 4) Var(sum P_bdry,3)
  - Exact 4D lattice-Maxwell tree-level screened stiffness:
      H_tree(L, beta) = c_SF(L) * beta
    computed directly from the discrete 4D Maxwell Schur complement on interior links.
  - Renormalized Schrodinger-functional coupling:
      beta_SF(L, beta) := H_SF(L, beta) / c_SF(L)
    equals beta IDENTICALLY at tree level (zero classical artifact, zero interior gauge
    contamination!). Any drop (beta - beta_SF) and scale-doubling drop
    Delta_beta(L=2 -> 4) = beta_SF(2, beta) - beta_SF(4, beta) is 100% PURE QUANTUM
    4D non-Abelian fluctuation, compared directly to the exact 4D SU(2) 1-loop
    asymptotic freedom doubling step 11 ln(2) / (3 pi^2) = 0.257512!
"""

from __future__ import annotations

import json
import math
import time
from pathlib import Path
import numpy as np


def qmul(p: np.ndarray, q: np.ndarray) -> np.ndarray:
    pa, px, py, pz = p[..., 0], p[..., 1], p[..., 2], p[..., 3]
    qa, qx, qy, qz = q[..., 0], q[..., 1], q[..., 2], q[..., 3]
    return np.stack([
        pa * qa - px * qx - py * qy - pz * qz,
        pa * qx + px * qa + py * qz - pz * qy,
        pa * qy - px * qz + py * qa + pz * qx,
        pa * qz + px * qy - py * qx + pz * qa,
    ], axis=-1)


def qconj(q: np.ndarray) -> np.ndarray:
    out = q.copy()
    out[..., 1:] *= -1.0
    return out


def sample_su2_heatbath_batch(rng: np.random.Generator, beta: float, S: np.ndarray) -> np.ndarray:
    """Vectorized Creutz-Kennedy-Pendleton exact SU(2) heat-bath for staples S (..., 4)."""
    shape = S.shape[:-1]
    n = int(np.prod(shape))
    S_flat = S.reshape(n, 4)
    k = np.linalg.norm(S_flat, axis=-1)
    V = np.zeros_like(S_flat)
    nz = k > 1e-12
    V[nz] = S_flat[nz] / k[nz, None]
    V[~nz, 0] = 1.0

    alpha = beta * k
    x0 = np.empty(n, dtype=np.float64)
    out = np.empty((n, 4), dtype=np.float64)
    zero_mask = alpha < 1e-9
    if np.any(zero_mask):
        q = rng.normal(size=(int(np.sum(zero_mask)), 4))
        q /= np.linalg.norm(q, axis=-1, keepdims=True)
        out[zero_mask] = q

    pending = np.where(~zero_mask)[0]
    while pending.size > 0:
        m = pending.size
        a_p = alpha[pending]
        r1 = np.maximum(1e-15, rng.random(m))
        r2 = np.maximum(1e-15, rng.random(m))
        r3 = rng.random(m)
        r4 = rng.random(m)
        lam2 = -(np.log(r1) + (np.cos(2.0 * math.pi * r3) ** 2) * np.log(r2)) / (2.0 * a_p)
        acc = (lam2 < 1.0) & (r4 * r4 <= np.maximum(0.0, 1.0 - lam2))
        if np.any(acc):
            idx = pending[acc]
            x0[idx] = 1.0 - 2.0 * lam2[acc]
            pending = pending[~acc]

    act = np.where(~zero_mask)[0]
    if act.size > 0:
        nvec = rng.normal(size=(act.size, 3))
        nvec /= np.linalg.norm(nvec, axis=-1, keepdims=True)
        s = np.sqrt(np.maximum(0.0, 1.0 - x0[act] ** 2))
        X = np.concatenate([x0[act, None], s[:, None] * nvec], axis=-1)
        out[act] = qmul(X, V[act])

    return out.reshape(*shape, 4)


def compute_staple_slice(U: np.ndarray, coords: np.ndarray, mu: int) -> np.ndarray:
    """Vectorized staple computation returning qconj(sum A_i) so (U * A)_0 = U · S."""
    x0, x1, x2, x3 = coords[:, 0], coords[:, 1], coords[:, 2], coords[:, 3]
    S = np.zeros((coords.shape[0], 4), dtype=np.float64)
    for nu in range(4):
        if nu == mu:
            continue
        xm = coords.copy(); xm[:, mu] += 1
        xn = coords.copy(); xn[:, nu] += 1
        u1 = U[xm[:, 0], xm[:, 1], xm[:, 2], xm[:, 3], nu]
        u2 = qconj(U[xn[:, 0], xn[:, 1], xn[:, 2], xn[:, 3], mu])
        u3 = qconj(U[x0, x1, x2, x3, nu])
        S += qmul(qmul(u1, u2), u3)

        xmn = coords.copy(); xmn[:, nu] -= 1
        xm_mn = xmn.copy(); xm_mn[:, mu] += 1
        b1 = qconj(U[xm_mn[:, 0], xm_mn[:, 1], xm_mn[:, 2], xm_mn[:, 3], nu])
        b2 = qconj(U[xmn[:, 0], xmn[:, 1], xmn[:, 2], xmn[:, 3], mu])
        b3 = U[xmn[:, 0], xmn[:, 1], xmn[:, 2], xmn[:, 3], nu]
        S += qmul(qmul(b1, b2), b3)
    return qconj(S)


def exact_sf_tree_stiffness_coeff(L: int) -> tuple[float, int]:
    """Exact 4D lattice-Maxwell classical screened stiffness c_SF(L) for twisting all
    pinned boundary links U_1(L, x1, x2, x3) (x1 in 0..L-1, x2,x3 in 1..L-1) on the
    x0 = L face by exp(i phi sigma_3 / 2).

    Each such link participates in exactly ONE interior (0,1)-plaquette:
      P_bdry(x1, x2, x3) = U_1(L, x1, x2, x3) U_0(L-1, x1+1, x2, x3)^†
                           U_1(L-1, x1, x2, x3)^† U_0(L-1, x1, x2, x3)
    with phase f_bdry(a) + phi. Returns (c_SF(L), n_bdry_plaqs).
    """
    link_idx: dict[tuple[int, int, int, int, int], int] = {}
    for mu in range(4):
        ranges = [range(0, L) if nu == mu else range(1, L) for nu in range(4)]
        for a in ranges[0]:
            for b in ranges[1]:
                for c in ranges[2]:
                    for d in ranges[3]:
                        link_idx[(a, b, c, d, mu)] = len(link_idx)
    n_int = len(link_idx)

    rows = []
    is_bdry_01 = []
    for mu in range(4):
        for nu in range(mu + 1, 4):
            ranges = [range(0, L) if (k == mu or k == nu) else range(0, L + 1) for k in range(4)]
            for a in ranges[0]:
                for b in ranges[1]:
                    for c in ranges[2]:
                        for d in ranges[3]:
                            x = [a, b, c, d]
                            xm = list(x); xm[mu] += 1
                            xn = list(x); xn[nu] += 1
                            entries = [
                                ((x[0], x[1], x[2], x[3], mu), +1.0),
                                ((xm[0], xm[1], xm[2], xm[3], nu), +1.0),
                                ((xn[0], xn[1], xn[2], xn[3], mu), -1.0),
                                ((x[0], x[1], x[2], x[3], nu), -1.0),
                            ]
                            row = np.zeros(n_int, dtype=np.float64)
                            touched = False
                            for key, sgn in entries:
                                idx = link_idx.get(key)
                                if idx is not None:
                                    row[idx] += sgn
                                    touched = True
                            if touched:
                                rows.append(row)
                                is_bdry_01.append(
                                    mu == 0 and nu == 1 and a == L - 1
                                    and (1 <= c <= L - 1) and (1 <= d <= L - 1)
                                )
    D = np.array(rows, dtype=np.float64)
    mask = np.array(is_bdry_01, dtype=bool)
    n_bdry = int(np.sum(mask))
    D_bdry = D[mask]
    rhs = np.sum(D_bdry, axis=0)
    Hmat = D.T @ D
    a_opt, _, _, _ = np.linalg.lstsq(Hmat, rhs, rcond=1e-10)
    relax = float(rhs @ a_opt)
    # Total stiffness H_tree = (beta / 4) * (n_bdry - relax), so c_SF = 0.25 * (n_bdry - relax)
    return 0.25 * (n_bdry - relax), n_bdry


def precompute_checkerboard_links(L: int) -> list[tuple[int, np.ndarray]]:
    batches = []
    for mu in range(4):
        ranges = [range(0, L) if nu == mu else range(1, L) for nu in range(4)]
        grid = np.array(
            [[a, b, c, d] for a in ranges[0] for b in ranges[1] for c in ranges[2] for d in ranges[3]],
            dtype=np.int64,
        )
        par = (grid.sum(axis=1)) % 2
        for p in (0, 1):
            sub = grid[par == p]
            if sub.shape[0] > 0:
                batches.append((mu, sub))
    return batches


def run_sf_stiffness_mc(
    L: int,
    beta: float,
    n_therm: int = 200,
    n_meas: int = 1200,
    n_overrelax: int = 0,
    seed: int = 100,
) -> dict:
    rng = np.random.default_rng(seed)
    N = L + 1
    U = np.zeros((N, N, N, N, 4, 4), dtype=np.float64)
    U[..., 0] = 1.0
    batches = precompute_checkerboard_links(L)
    c_sf, n_bdry = exact_sf_tree_stiffness_coeff(L)

    # Boundary-anchored (0,1)-plaquettes touching the x0 = L face:
    # P_bdry(x1,x2,x3) = U_1(L,x1,x2,x3) U_0(L-1,x1+1,x2,x3)^† U_1(L-1,x1,x2,x3)^† U_0(L-1,x1,x2,x3)
    # Starting at pinned boundary vertex (L, x1, x2, x3) => 100% invariant under ALL interior gauge trafos!
    bcoords = np.array(
        [[x1, x2, x3] for x1 in range(L) for x2 in range(1, L) for x3 in range(1, L)],
        dtype=np.int64,
    )
    b1, b2, b3 = bcoords[:, 0], bcoords[:, 1], bcoords[:, 2]

    def sweep():
        for mu, coords in batches:
            S = compute_staple_slice(U, coords, mu)
            U[coords[:, 0], coords[:, 1], coords[:, 2], coords[:, 3], mu] = (
                sample_su2_heatbath_batch(rng, beta, S)
            )

    for _ in range(n_therm):
        sweep()

    e_arr = np.empty(n_meas, dtype=np.float64)
    j_arr = np.empty(n_meas, dtype=np.float64)
    for m in range(n_meas):
        sweep()
        # U_1(L, b1, b2, b3) is pinned = I; product of the remaining 3 links:
        l1 = qconj(U[L - 1, b1 + 1, b2, b3, 0])
        l2 = qconj(U[L - 1, b1, b2, b3, 1])
        l3 = U[L - 1, b1, b2, b3, 0]
        P_bdry = qmul(qmul(l1, l2), l3)
        # Note: exact SU(2) gauge invariance test holds because P_bdry starts and ends at pinned x0 = L!
        e_arr[m] = float(np.sum(P_bdry[:, 0]))
        j_arr[m] = float(np.sum(P_bdry[:, 3]))

    # Jackknife over 12 blocks
    n_blk = 12
    bsz = n_meas // n_blk
    e_b = e_arr[: n_blk * bsz].reshape(n_blk, bsz)
    j_b = j_arr[: n_blk * bsz].reshape(n_blk, bsz)

    def calc_beta_sf(e_s: np.ndarray, j_s: np.ndarray) -> float:
        me = float(np.mean(e_s))
        vj = float(np.var(j_s, ddof=1))
        h_sf = (beta / 4.0) * me - (beta * beta / 4.0) * vj
        return h_sf / c_sf

    beta_sf = calc_beta_sf(e_arr, j_arr)
    jk = []
    for k in range(n_blk):
        mask = np.ones(n_blk, dtype=bool)
        mask[k] = False
        jk.append(calc_beta_sf(e_b[mask].ravel(), j_b[mask].ravel()))
    jk_arr = np.array(jk)
    beta_sf_se = float(math.sqrt((n_blk - 1) / n_blk * np.sum((jk_arr - np.mean(jk_arr)) ** 2)))

    return {
        "L": L,
        "beta": beta,
        "n_bdry_plaqs": n_bdry,
        "c_sf_tree": round(c_sf, 8),
        "mean_bdry_plaq": round(float(np.mean(e_arr) / n_bdry), 6),
        "beta_sf": round(beta_sf, 6),
        "beta_sf_se": round(beta_sf_se, 6),
        "quantum_saving_O1": round(beta - beta_sf, 6),
    }


def verify_exact_interior_gauge_invariance(L: int = 3) -> float:
    """Numerically verify that P_bdry is invariant to machine precision under an
    arbitrary random interior SU(2) gauge transformation g(x) (g|_{boundary} = I)."""
    rng = np.random.default_rng(999)
    N = L + 1
    U = rng.normal(size=(N, N, N, N, 4, 4))
    U /= np.linalg.norm(U, axis=-1, keepdims=True)
    # Pin boundary links to I
    G = np.zeros((N, N, N, N, 4), dtype=np.float64)
    G[..., 0] = 1.0
    # Random gauge transformation strictly on interior vertices (1..L-1)^4
    g_int = rng.normal(size=(L - 1, L - 1, L - 1, L - 1, 4))
    g_int /= np.linalg.norm(g_int, axis=-1, keepdims=True)
    G[1:L, 1:L, 1:L, 1:L] = g_int

    U_tr = U.copy()
    for mu in range(4):
        sl_u = [slice(0, L) if k == mu else slice(0, N) for k in range(4)]
        sl_v = [slice(1, N) if k == mu else slice(0, N) for k in range(4)]
        U_tr[tuple(sl_u) + (mu,)] = qmul(
            qmul(G[tuple(sl_u)], U[tuple(sl_u) + (mu,)]),
            qconj(G[tuple(sl_v)]),
        )

    bcoords = np.array(
        [[x1, x2, x3] for x1 in range(L) for x2 in range(1, L) for x3 in range(1, L)],
        dtype=np.int64,
    )
    b1, b2, b3 = bcoords[:, 0], bcoords[:, 1], bcoords[:, 2]

    def p_bdry(arr: np.ndarray) -> np.ndarray:
        return qmul(
            qmul(qconj(arr[L - 1, b1 + 1, b2, b3, 0]), qconj(arr[L - 1, b1, b2, b3, 1])),
            arr[L - 1, b1, b2, b3, 0],
        )

    return float(np.max(np.abs(p_bdry(U) - p_bdry(U_tr))))


def main() -> None:
    t0 = time.time()
    gi_err = verify_exact_interior_gauge_invariance(L=3)
    betas = [2.0, 4.0, 6.0, 8.0, 12.0]
    Ls = [2, 3, 4]
    one_loop_step_2_to_4 = 11.0 * math.log(2.0) / (3.0 * math.pi ** 2)

    runs = []
    by_beta: dict[float, dict[int, dict]] = {b: {} for b in betas}
    for L in Ls:
        n_meas = 1500 if L == 2 else (1200 if L == 3 else 720)
        for b in betas:
            rec = run_sf_stiffness_mc(L=L, beta=b, n_therm=180, n_meas=n_meas,
                                      seed=2000 * L + int(10 * b))
            runs.append(rec)
            by_beta[b][L] = rec

    summary = []
    for b in betas:
        r2, r3, r4 = by_beta[b][2], by_beta[b][3], by_beta[b][4]
        drop_2_4 = r2["beta_sf"] - r4["beta_sf"]
        drop_2_4_se = math.hypot(r2["beta_sf_se"], r4["beta_sf_se"])
        summary.append({
            "beta": b,
            "beta_sf_L2": r2["beta_sf"],
            "beta_sf_L3": r3["beta_sf"],
            "beta_sf_L4": r4["beta_sf"],
            "saving_O1_L2": r2["quantum_saving_O1"],
            "saving_O1_L3": r3["quantum_saving_O1"],
            "saving_O1_L4": r4["quantum_saving_O1"],
            "drop_L2_to_L4": round(drop_2_4, 6),
            "drop_L2_to_L4_se": round(drop_2_4_se, 6),
            "one_loop_su2_doubling_ref": round(one_loop_step_2_to_4, 6),
        })

    out = {
        "elapsed_sec": round(time.time() - t0, 2),
        "exact_interior_gauge_invariance_max_err": gi_err,
        "one_loop_su2_doubling_step": round(one_loop_step_2_to_4, 6),
        "sf_step_scaling_summary": summary,
        "detailed_runs": runs,
    }
    out_path = Path("/Users/thomasdifiore/unifiedtheory/data/wilson_4d_multiscale_stiffness.json")
    out_path.parent.mkdir(parents=True, exist_ok=True)
    out_path.write_text(json.dumps(out, indent=2) + "\n")
    print(json.dumps(out, indent=2))


if __name__ == "__main__":
    main()
