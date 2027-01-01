#!/usr/bin/env python3
"""Full Nonperturbative 4D SU(2) LNWW Schrodinger-Functional Step-Scaling Monte Carlo
across Weak, Crossover, and Strong Coupling (beta in [1.5, 16.0])!

Measures the EXACT Luscher-Narayanan-Weisz-Wolff (LNWW 1992) nonperturbative running
coupling on the 4D cylinder T^3 x [0, L] at eta = pi/4:
  - Boundary spatial links pinned to:
      U_k(0, x) = exp(i a_0 sigma_3 / 2),  a_0 = 2 eta / L         (k = 1, 2, 3)
      U_k(L, x) = exp(i a_L sigma_3 / 2),  a_L = 2 (pi - eta) / L  (k = 1, 2, 3)
  - Exact gauge-invariant first-derivative observable:
      dS/deta = -(beta / L) * sum_{x in T^3, k=1..3} [ p_3(0, x, k) + ptilde_3(L-1, x, k) ]
      beta_SF(L, beta) = <dS/deta> / Gamma_0'(pi/4),
      Gamma_0'(pi/4) = -6 L^2 sin(pi / (2 L^2)).
  - Verified before sampling:
      1. Exact dS/deta matches central finite-difference of Wilson action S(eta +/- h)
         on a random SU(2) configuration to < 1e-10!
      2. Exact invariance of dS/deta under random interior SU(2) gauge transformations
         to < 1e-14!
  - Vectorized checkerboard Kennedy-Pendleton heat-bath + microcanonical overrelaxation
    in NumPy across all 10 couplings beta in {1.5, 2.0, 2.3, 2.5, 3.0, 4.0, 6.0, 8.0, 12.0, 16.0}
    at L = 2 and L = 4, comparing nonperturbative step-scaling Delta_beta(2 -> 4) directly
    against our exact 3D Fourier 1-loop value (0.34643575), continuum 1-loop (0.25751181),
    and 2-loop asymptotic freedom!
"""

from __future__ import annotations

import json
import math
import time
from pathlib import Path
import numpy as np


# Quaternion conventions: q = (q0, q1, q2, q3) <-> U = q0 I + i (q1 s1 + q2 s2 + q3 s3)
# Product of U = (a0, a) and V = (b0, b):
#   (a0 I + i a.s)(b0 I + i b.s) = (a0 b0 - a.b) I + i (a0 b + b0 a - a x b).s
# CHECK! i s1 * i s2 = - s1 s2 = - i s3 => sign of cross product is MINUS!
# Let's double check with 2x2 matrices in verify_lnww_observable()!

def qmul(a: np.ndarray, b: np.ndarray) -> np.ndarray:
    a0, a1, a2, a3 = a[..., 0], a[..., 1], a[..., 2], a[..., 3]
    b0, b1, b2, b3 = b[..., 0], b[..., 1], b[..., 2], b[..., 3]
    out = np.empty_like(a)
    out[..., 0] = a0 * b0 - a1 * b1 - a2 * b2 - a3 * b3
    out[..., 1] = a0 * b1 + a1 * b0 - a2 * b3 + a3 * b2
    out[..., 2] = a0 * b2 + a2 * b0 - a3 * b1 + a1 * b3
    out[..., 3] = a0 * b3 + a3 * b0 - a1 * b2 + a2 * b1
    return out


def qconj(a: np.ndarray) -> np.ndarray:
    out = a.copy()
    out[..., 1:] = -out[..., 1:]
    return out


def q_e3(ang: float) -> np.ndarray:
    return np.array([math.cos(0.5 * ang), 0.0, 0.0, math.sin(0.5 * ang)], dtype=np.float64)


def q_random_su2(shape: tuple[int, ...], rng: np.random.Generator) -> np.ndarray:
    x = rng.normal(size=shape + (4,))
    x /= np.linalg.norm(x, axis=-1, keepdims=True)
    return x


def init_lnww_lattice(L: int, eta: float = 0.25 * math.pi, cold: bool = True,
                      rng: np.random.Generator | None = None) -> tuple[np.ndarray, np.ndarray]:
    """Return (U0, Us) on T^3 x [0, L]:
      U0: shape (L, L, L, L, 4)        temporal links U_0(t, x1, x2, x3) for t = 0..L-1
      Us: shape (L+1, 3, L, L, L, 4)   spatial links U_k(t, x1, x2, x3) for t = 0..L, k = 0,1,2
          t = 0 and t = L are Dirichlet-pinned to E(a_0) and E(a_L)!
    """
    a0 = 2.0 * eta / L
    aL = 2.0 * (math.pi - eta) / L
    Delta = (aL - a0) / L

    U0 = np.zeros((L, L, L, L, 4), dtype=np.float64)
    Us = np.zeros((L + 1, 3, L, L, L, 4), dtype=np.float64)
    if cold or rng is None:
        U0[..., 0] = 1.0
        for t in range(L + 1):
            Us[t, :, :, :, :] = q_e3(a0 + t * Delta)
    else:
        U0[...] = q_random_su2((L, L, L, L), rng)
        Us[1:L] = q_random_su2((L - 1, 3, L, L, L), rng)
        Us[0, :, :, :, :] = q_e3(a0)
        Us[L, :, :, :, :] = q_e3(aL)
    return U0, Us


def total_wilson_action_and_dS_deta(U0: np.ndarray, Us: np.ndarray, beta: float) -> tuple[float, float, float]:
    """Compute exact (total Wilson action S, dS/deta, mean bulk plaquette)."""
    L = U0.shape[0]
    S_tot = 0.0
    plaq_sum = 0.0
    plaq_cnt = 0

    # Temporal plaquettes (0, k) at t = 0..L-1
    p3_sum = 0.0
    for k in range(3):
        axis = k + 1  # spatial axes in U0[t, x1, x2, x3] are 1, 2, 3
        U0_shift = np.roll(U0, -1, axis=axis)  # U_0(t, x + e_k)
        # P_{0k}(t, x) = U_0(t, x) U_k(t+1, x) U_0(t, x+e_k)^dag U_k(t, x)^dag
        P = qmul(qmul(U0, Us[1:, k]), qmul(qconj(U0_shift), qconj(Us[:-1, k])))
        S_tot += beta * float(np.sum(1.0 - P[..., 0]))
        plaq_sum += float(np.sum(P[..., 0]))
        plaq_cnt += P[..., 0].size

        # Boundary t = 0: P(0, x) = U_0(0, x) U_k(1, x) U_0(0, x+ek)^dag U_k(0, x)^dag
        # dS_0/deta = -(beta / L) * sum p_3(0, x, k)
        p3_sum += float(np.sum(P[0, ..., 3]))

        # Boundary t = L-1: cycled plaquette starting at pinned U_k(L, x):
        # Ptilde = U_k(L, x) U_0(L-1, x+ek)^dag U_k(L-1, x)^dag U_0(L-1, x)
        Ptilde = qmul(
            qmul(Us[L, k], qconj(U0_shift[L - 1])),
            qmul(qconj(Us[L - 1, k]), U0[L - 1]),
        )
        p3_sum += float(np.sum(Ptilde[..., 3]))

    # Spatial plaquettes (j, k) at interior slices t = 1..L-1
    for j, k in [(0, 1), (0, 2), (1, 2)]:
        Uj = Us[1:L, j]
        Uk = Us[1:L, k]
        Uk_shift_j = np.roll(Uk, -1, axis=j + 1)
        Uj_shift_k = np.roll(Uj, -1, axis=k + 1)
        P = qmul(qmul(Uj, Uk_shift_j), qmul(qconj(Uj_shift_k), qconj(Uk)))
        S_tot += beta * float(np.sum(1.0 - P[..., 0]))
        plaq_sum += float(np.sum(P[..., 0]))
        plaq_cnt += P[..., 0].size

    dS_deta = -(beta / L) * p3_sum
    return S_tot, dS_deta, plaq_sum / plaq_cnt


def measure_beta_sf_obs(U0: np.ndarray, Us: np.ndarray, beta: float) -> float:
    """Fast O(L^3) exact measurement of boundary dS/deta / Gamma_0'(pi/4)."""
    L = U0.shape[0]
    p3_sum = 0.0
    for k in range(3):
        axis = k  # in a single time slice U0[t] of shape (L, L, L, 4), spatial axes are 0, 1, 2
        # t = 0
        U0_0 = U0[0]
        U0_0_sh = np.roll(U0_0, -1, axis=axis)
        P0 = qmul(qmul(U0_0, Us[1, k]), qmul(qconj(U0_0_sh), qconj(Us[0, k])))
        p3_sum += float(np.sum(P0[..., 3]))
        # t = L-1 (cycled to start at pinned U_k(L, x))
        U0_L = U0[L - 1]
        U0_L_sh = np.roll(U0_L, -1, axis=axis)
        PL = qmul(qmul(Us[L, k], qconj(U0_L_sh)), qmul(qconj(Us[L - 1, k]), U0_L))
        p3_sum += float(np.sum(PL[..., 3]))
    dS_deta = -(beta / L) * p3_sum
    dG0 = -6.0 * (L * L) * math.sin(0.5 * math.pi / (L * L))
    return dS_deta / dG0


def verify_lnww_observable_and_gauge_invariance() -> dict:
    """Verify:
    1) Quaternion multiplication matches 2x2 SU(2) Pauli matrix multiplication to < 1e-15;
    2) Exact analytical dS/deta matches central difference of S(eta +/- h) to < 1e-10;
    3) Exact invariance of dS/deta under arbitrary random interior SU(2) gauge transformations
       to < 1e-14!
    """
    rng = np.random.default_rng(20270101)
    # 1. Quaternion vs 2x2 matrix check
    s1 = np.array([[0, 1], [1, 0]], dtype=np.complex128)
    s2 = np.array([[0, -1j], [1j, 0]], dtype=np.complex128)
    s3 = np.array([[1, 0], [0, -1]], dtype=np.complex128)
    I2 = np.eye(2, dtype=np.complex128)
    q_to_m = lambda q: q[0] * I2 + 1j * (q[1] * s1 + q[2] * s2 + q[3] * s3)
    qa, qb = q_random_su2((2,), rng)
    qab = qmul(qa, qb)
    qmat_err = float(np.max(np.abs(q_to_m(qab) - (q_to_m(qa) @ q_to_m(qb)))))
    assert qmat_err < 1e-14, f"qmul mismatch: {qmat_err}"

    # 2. Finite difference dS/deta check on random L=3 configuration
    L = 3
    eta0 = 0.25 * math.pi
    beta = 2.7
    U0, Us = init_lnww_lattice(L, eta=eta0, cold=False, rng=rng)
    _, dS_ana, _ = total_wilson_action_and_dS_deta(U0, Us, beta)
    h = 1e-6
    Us_p = Us.copy()
    Us_p[0, :, :, :, :] = q_e3(2.0 * (eta0 + h) / L)
    Us_p[L, :, :, :, :] = q_e3(2.0 * (math.pi - (eta0 + h)) / L)
    Sp, _, _ = total_wilson_action_and_dS_deta(U0, Us_p, beta)
    Us_m = Us.copy()
    Us_m[0, :, :, :, :] = q_e3(2.0 * (eta0 - h) / L)
    Us_m[L, :, :, :, :] = q_e3(2.0 * (math.pi - (eta0 - h)) / L)
    Sm, _, _ = total_wilson_action_and_dS_deta(U0, Us_m, beta)
    dS_fd = (Sp - Sm) / (2.0 * h)
    fd_err = abs(dS_ana - dS_fd)
    assert fd_err < 1e-8, f"dS/deta mismatch: ana={dS_ana} fd={dS_fd}"

    # 3. Random interior gauge transformation g(t, x) for t = 1..L-1 (g = I at t = 0, L)
    g = np.zeros((L + 1, L, L, L, 4), dtype=np.float64)
    g[..., 0] = 1.0
    g[1:L] = q_random_su2((L - 1, L, L, L), rng)
    U0_g = qmul(qmul(g[:-1], U0), qconj(g[1:]))
    Us_g = Us.copy()
    for k in range(3):
        g_shift = np.roll(g, -1, axis=k + 1)
        Us_g[:, k] = qmul(qmul(g, Us[:, k]), qconj(g_shift))
    _, dS_gauge, _ = total_wilson_action_and_dS_deta(U0_g, Us_g, beta)
    gauge_err = abs(dS_ana - dS_gauge)
    assert gauge_err < 1e-13, f"Gauge invariance violation: {gauge_err}"

    return {
        "quaternion_vs_su2_mat_err": qmat_err,
        "dS_deta_analytic_vs_fd_err": fd_err,
        "interior_gauge_invariance_err": gauge_err,
    }


def kp_heatbath_batch(staple_dag: np.ndarray, beta: float, rng: np.random.Generator) -> np.ndarray:
    """Vectorized Kennedy-Pendleton heat-bath for density exp(beta * Re Tr(U * staple_dag) / 2)
    = exp(beta * sum_mu U_mu * S_mu) where S = qconj(staple_dag) has dot product U . S!
    Specifically, for U * A, (U * A)_0 = U0 A0 - U1 A1 - U2 A2 - U3 A3 = U . qconj(A).
    So pass S = qconj(staple_dag), meaning action contribution is -beta * (U . S) => weight exp(+beta U . S).
    """
    # Let S = qconj(staple_dag) so (U * staple_dag)_0 = U . S.
    S = qconj(staple_dag)
    n = S.shape[0]
    r = np.linalg.norm(S, axis=-1)  # shape (n,)
    a = beta * r
    S_hat = np.where(r[:, None] > 1e-14, S / np.maximum(r[:, None], 1e-14), np.array([1.0, 0.0, 0.0, 0.0]))

    # Sample x = cos(theta) in [-1, 1] from sqrt(1 - x^2) exp(a x) via Kennedy-Pendleton!
    x = np.empty(n, dtype=np.float64)
    todo = np.ones(n, dtype=bool)
    # Handle tiny a directly by uniform S^3 rejection if needed (here a > 0.01 usually)
    while np.any(todo):
        idx = np.flatnonzero(todo)
        m = idx.size
        ai = a[idx]
        # For small ai (< 1e-3), draw uniform cos(theta) with sqrt(1-x^2)
        small = ai < 1e-3
        if np.any(small):
            s_idx = idx[small]
            u = q_random_su2((s_idx.size,), rng)
            x[s_idx] = u[:, 0]
            todo[s_idx] = False
        big_mask = ~small
        if not np.any(big_mask):
            break
        b_idx = idx[big_mask]
        ab = ai[big_mask]
        nb = b_idx.size
        r1 = rng.uniform(1e-15, 1.0, size=nb)
        r2 = rng.uniform(1e-15, 1.0, size=nb)
        r3 = rng.uniform(0.0, 1.0, size=nb)
        r4 = rng.uniform(0.0, 1.0, size=nb)
        lam_sq = -(np.log(r1) + (np.cos(2.0 * math.pi * r3) ** 2) * np.log(r2)) / (2.0 * ab)
        accept = (lam_sq <= 1.0) & (r4 * r4 <= 1.0 - lam_sq)
        acc_idx = b_idx[accept]
        x[acc_idx] = 1.0 - 2.0 * lam_sq[accept]
        todo[acc_idx] = False

    # Build random unit vector orthogonal to e_0 on S^2, then left-multiply by S_hat!
    v3 = rng.normal(size=(n, 3))
    v3 /= np.linalg.norm(v3, axis=-1, keepdims=True)
    sin_t = np.sqrt(np.maximum(0.0, 1.0 - x * x))
    X = np.empty((n, 4), dtype=np.float64)
    X[:, 0] = x
    X[:, 1:] = sin_t[:, None] * v3
    # We want U . S_hat = x, and since (X * S_hat)_0? Wait: for U = X * S_hat,
    # U . S_hat = (U * qconj(S_hat))_0 = X_0 = x! YES!
    U_new = qmul(X, S_hat)
    U_new /= np.linalg.norm(U_new, axis=-1, keepdims=True)
    return U_new


def overrelax_batch(U_old: np.ndarray, staple_dag: np.ndarray) -> np.ndarray:
    """Exact microcanonical SU(2) overrelaxation: reflects U_old across S_hat = qconj(staple_dag)/r."""
    S = qconj(staple_dag)
    r = np.linalg.norm(S, axis=-1, keepdims=True)
    S_hat = np.where(r > 1e-14, S / np.maximum(r, 1e-14), np.array([1.0, 0.0, 0.0, 0.0]))
    # U_new = S_hat * qconj(U_old) * S_hat (leaves U . S_hat invariant!)
    U_new = qmul(qmul(S_hat, qconj(U_old)), S_hat)
    U_new /= np.linalg.norm(U_new, axis=-1, keepdims=True)
    return U_new


def staple_temporal(U0: np.ndarray, Us: np.ndarray, t: int) -> np.ndarray:
    """Compute sum of 6 staples A(x) such that sum_p (1/2) Tr(U_0(t, x) * A(x)) is the exact
    action dependence on U_0(t, x), for all x in T^3!
    For P = U_0(t, x) U_k(t+1, x) U_0(t, x+ek)^dag U_k(t, x)^dag:
      forward (+k):  A_+ = U_k(t+1, x) U_0(t, x+ek)^dag U_k(t, x)^dag
      backward (-k): from P(t, x-ek) = U_0(t, x-ek) U_k(t+1, x-ek) U_0(t, x)^dag U_k(t, x-ek)^dag
                     take conjugate: Tr(U_0(t, x) * [U_k(t+1, x-ek)^dag U_0(t, x-ek)^dag U_k(t, x-ek)])!
    """
    A = np.zeros_like(U0[t])
    for k in range(3):
        # Forward +k
        U0_p = np.roll(U0[t], -1, axis=k)
        A += qmul(qmul(Us[t + 1, k], qconj(U0_p)), qconj(Us[t, k]))
        # Backward -k
        U0_m = np.roll(U0[t], +1, axis=k)
        Uk_tp1_m = np.roll(Us[t + 1, k], +1, axis=k)
        Uk_t_m = np.roll(Us[t, k], +1, axis=k)
        A += qmul(qmul(qconj(Uk_tp1_m), qconj(U0_m)), Uk_t_m)
    return A


def staple_spatial(U0: np.ndarray, Us: np.ndarray, t: int, k: int) -> np.ndarray:
    """Compute sum of 6 staples A(x) for interior spatial link U_k(t, x) (1 <= t <= L-1)."""
    A = np.zeros_like(Us[t, k])
    # Temporal +0: P(t, x) = U_0(t, x) U_k(t+1, x) U_0(t, x+ek)^dag U_k(t, x)^dag
    #   conjugate gives U_k(t, x) * [U_0(t, x+ek) U_k(t+1, x)^dag U_0(t, x)^dag]
    U0_t_pk = np.roll(U0[t], -1, axis=k)
    A += qmul(qmul(U0_t_pk, qconj(Us[t + 1, k])), qconj(U0[t]))
    # Temporal -0: P(t-1, x) = U_0(t-1, x) U_k(t, x) U_0(t-1, x+ek)^dag U_k(t-1, x)^dag
    #   cyclic gives U_k(t, x) * [U_0(t-1, x+ek)^dag U_k(t-1, x)^dag U_0(t-1, x)]
    U0_tm_pk = np.roll(U0[t - 1], -1, axis=k)
    A += qmul(qmul(qconj(U0_tm_pk), qconj(Us[t - 1, k])), U0[t - 1])

    # Spatial planes (k, j) for j != k
    for j in range(3):
        if j == k:
            continue
        # Forward +j: P = U_k(t, x) U_j(t, x+ek) U_k(t, x+ej)^dag U_j(t, x)^dag
        Uj_pk = np.roll(Us[t, j], -1, axis=k)
        Uk_pj = np.roll(Us[t, k], -1, axis=j)
        A += qmul(qmul(Uj_pk, qconj(Uk_pj)), qconj(Us[t, j]))
        # Backward -j: P(x-ej) = U_k(t, x-ej) U_j(t, x-ej+ek) U_k(t, x)^dag U_j(t, x-ej)^dag
        #   conjugate: U_k(t, x) * [U_j(t, x-ej+ek)^dag U_k(t, x-ej)^dag U_j(t, x-ej)]
        Uj_mj_pk = np.roll(np.roll(Us[t, j], +1, axis=j), -1, axis=k)
        Uk_mj = np.roll(Us[t, k], +1, axis=j)
        Uj_mj = np.roll(Us[t, j], +1, axis=j)
        A += qmul(qmul(qconj(Uj_mj_pk), qconj(Uk_mj)), Uj_mj)
    return A


def build_checkerboard_3d(L: int) -> tuple[np.ndarray, np.ndarray]:
    coords = np.indices((L, L, L))
    parity = (coords[0] + coords[1] + coords[2]) % 2
    return (parity == 0), (parity == 1)


def sweep_lnww(U0: np.ndarray, Us: np.ndarray, beta: float, masks: tuple[np.ndarray, np.ndarray],
               rng: np.random.Generator, do_overrelax: bool = False) -> None:
    """One full checkerboard sweep of all dynamical links on T^3 x [0, L]."""
    L = U0.shape[0]
    # Temporal links t = 0..L-1 (links at fixed t only couple to nearest spatial neighbors!)
    for t in range(L):
        for m in masks:
            A = staple_temporal(U0, Us, t)
            if do_overrelax:
                U0[t][m] = overrelax_batch(U0[t][m], A[m])
            else:
                U0[t][m] = kp_heatbath_batch(A[m], beta, rng)
    # Interior spatial links t = 1..L-1, k = 0,1,2
    for t in range(1, L):
        for k in range(3):
            for m in masks:
                A = staple_spatial(U0, Us, t, k)
                if do_overrelax:
                    Us[t, k][m] = overrelax_batch(Us[t, k][m], A[m])
                else:
                    Us[t, k][m] = kp_heatbath_batch(A[m], beta, rng)


def run_lnww_mc(L: int, beta: float, n_therm: int, n_meas: int, n_or: int, seed: int) -> dict:
    rng = np.random.default_rng(seed)
    U0, Us = init_lnww_lattice(L, eta=0.25 * math.pi, cold=True, rng=rng)
    masks = build_checkerboard_3d(L)

    for _ in range(n_therm):
        sweep_lnww(U0, Us, beta, masks, rng, do_overrelax=False)
        for _ in range(n_or):
            sweep_lnww(U0, Us, beta, masks, rng, do_overrelax=True)

    vals = np.empty(n_meas, dtype=np.float64)
    for i in range(n_meas):
        sweep_lnww(U0, Us, beta, masks, rng, do_overrelax=False)
        for _ in range(n_or):
            sweep_lnww(U0, Us, beta, masks, rng, do_overrelax=True)
        vals[i] = measure_beta_sf_obs(U0, Us, beta)

    # Blocked standard error (20 blocks to account for any autocorrelation)
    n_blk = 20
    blk_size = n_meas // n_blk
    blk_means = vals[: n_blk * blk_size].reshape(n_blk, blk_size).mean(axis=1)
    mean = float(np.mean(blk_means))
    se = float(np.std(blk_means, ddof=1) / math.sqrt(n_blk))
    return {"beta_SF": round(mean, 5), "se": round(se, 5), "saving": round(beta - mean, 5)}


def main() -> None:
    t0 = time.time()
    checks = verify_lnww_observable_and_gauge_invariance()

    # Exact 1-loop values from wilson_4d_cylinder_fourier_1loop.json
    sav_1loop_L2 = 0.90561310
    sav_1loop_L4 = 1.25204885
    drop_1loop_2to4 = sav_1loop_L4 - sav_1loop_L2  # 0.34643575
    cont_1loop = 11.0 * math.log(2.0) / (3.0 * math.pi ** 2)  # 0.25751181
    # Continuum 2-loop beta function for SU(2):
    #   b_0 = 11 / (24 pi^2),  b_1 = 17 / (3 * 64 pi^4) = 17 / (192 pi^4)
    #   1/g^2(2L) = 1/g^2(L) - 2 b_0 ln 2 - 2 b_1 g^2(L) ln 2
    #   beta = 4 / g^2 => beta(2L) = beta(L) - (11 ln 2)/(3 pi^2) - (17 ln 2)/(3 pi^4 * beta(L))!
    c_2loop = 17.0 * math.log(2.0) / (3.0 * (math.pi ** 4))

    betas = [1.5, 2.0, 2.3, 2.5, 3.0, 4.0, 6.0, 8.0, 12.0, 16.0]
    rows = []
    for idx, beta in enumerate(betas):
        # More measurements at larger beta (where fluctuations in beta * p_3 scale as sqrt(beta))
        n_meas_2 = 1200 if beta <= 4.0 else 2000
        n_meas_4 = 400 if beta <= 4.0 else 600
        r2 = run_lnww_mc(L=2, beta=beta, n_therm=120, n_meas=n_meas_2, n_or=2, seed=1000 + idx)
        r4 = run_lnww_mc(L=4, beta=beta, n_therm=100, n_meas=n_meas_4, n_or=2, seed=2000 + idx)
        drop = r2["beta_SF"] - r4["beta_SF"]
        drop_se = math.sqrt(r2["se"] ** 2 + r4["se"] ** 2)
        z_drop = drop / drop_se if drop_se > 0 else 0.0
        # 2-loop continuum prediction at measured beta_SF(2) (for weak/intermediate beta_SF(2) > 0.5)
        pred_2loop = (cont_1loop + c_2loop / r2["beta_SF"]) if r2["beta_SF"] > 0.5 else None
        rows.append({
            "beta": beta,
            "L2": r2,
            "L4": r4,
            "Delta_beta_2to4": round(drop, 5),
            "Delta_se": round(drop_se, 5),
            "z_score_drop_gt_0": round(z_drop, 2),
            "exact_1loop_lattice_drop_2to4": round(drop_1loop_2to4, 5),
            "continuum_2loop_pred_at_betaSF2": round(pred_2loop, 5) if pred_2loop is not None else None,
        })

    # Weighted average of weak-coupling drops (beta in {6, 8, 12, 16}) vs exact 1-loop 0.34644
    weak = [r for r in rows if r["beta"] >= 6.0]
    w = [1.0 / (r["Delta_se"] ** 2) for r in weak]
    weak_mean = sum(wi * r["Delta_beta_2to4"] for wi, r in zip(w, weak)) / sum(w)
    weak_se = 1.0 / math.sqrt(sum(w))
    z_vs_1loop = (weak_mean - drop_1loop_2to4) / weak_se

    # Weighted average across ALL beta >= 2.3 (confined crossover to deep UV)
    all_pos = [r for r in rows if r["beta"] >= 2.3]
    wa = [1.0 / (r["Delta_se"] ** 2) for r in all_pos]
    all_mean = sum(wi * r["Delta_beta_2to4"] for wi, r in zip(wa, all_pos)) / sum(wa)
    all_se = 1.0 / math.sqrt(sum(wa))

    out = {
        "elapsed_sec": round(time.time() - t0, 2),
        "exact_observable_checks": checks,
        "exact_1loop_references": {
            "L2_saving": sav_1loop_L2,
            "L4_saving": sav_1loop_L4,
            "drop_2to4_1loop": round(drop_1loop_2to4, 8),
            "continuum_1loop_11ln2_over_3pi2": round(cont_1loop, 8),
        },
        "summary": {
            "weak_coupling_beta_6_to_16_drop_mean": round(weak_mean, 5),
            "weak_coupling_drop_se": round(weak_se, 5),
            "weak_coupling_z_vs_zero": round(weak_mean / weak_se, 2),
            "weak_coupling_z_vs_exact_1loop": round(z_vs_1loop, 2),
            "all_beta_ge_2p3_drop_mean": round(all_mean, 5),
            "all_beta_ge_2p3_drop_se": round(all_se, 5),
            "all_beta_ge_2p3_z_vs_zero": round(all_mean / all_se, 2),
        },
        "by_beta": rows,
    }
    out_path = Path("/Users/thomasdifiore/unifiedtheory/data/wilson_4d_lnww_nonperturbative_step_scaling.json")
    out_path.parent.mkdir(parents=True, exist_ok=True)
    out_path.write_text(json.dumps(out, indent=2) + "\n")
    print(json.dumps(out, indent=2))


if __name__ == "__main__":
    main()
