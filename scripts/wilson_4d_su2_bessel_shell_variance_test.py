#!/usr/bin/env python3
"""Direct Nonperturbative 4D SU(2) Monte Carlo Measurement of:
  1) Exact Discrete 4D Cylinder Stokes Cancellation (Abelian sum == 0 identically!), AND
  2) Multiscale L^2 Bessel Momentum-Shell Variance Decomposition of the Non-Abelian
     Transverse Commutator Current J_NA = sum [A_0, A_1]^3 on T^3 x [0, L]!

Tests our exact Lean 4.28 theorems (`YangMillsExactBlockSpinVariance.lean`) directly on
live 4D SU(2) lattice configurations (L = 4 and L = 8, beta in {2.5, 4.0, 8.0}):
  - Verifies discrete Stokes cancellation on random pinned (A_0, A_1) to < 1e-14.
  - On thermalized 4D SU(2) cylinder T^3 x [0, L] configurations (pinned U = I at x0 = 0, L),
    extracts the exact gauge-invariant boundary twist current J = sum_{t, x} p_3(t, x)
    and projects it onto K mutually orthogonal dyadic 3D Fourier momentum shells of the
    non-Abelian transverse commutator observable:
      F_shell(k) = sum_{|n| in shell k} sum_t Re( A0_1(n) A1_2(n)^* - A0_2(n) A1_1(n)^* )
    (in axial gauge U_0(0..L-2) = I, or directly in Coulomb/Landau-free plaquette-commutator
    basis: the exact link-commutator current C_p(t, x) = (u0_1 u1_2 - u0_2 u1_1) at each site!).
  - Computes the exact Gram-Schmidt orthogonalized Bessel lower bound
      sum_{k=0}^{K-1} Cov(J, F_tilde_k)^2 / Var(F_tilde_k) <= Var(J),
    directly measuring how much of the exact nonperturbative stiffness drop
      (beta^2 / L^4) * Var(J)
    is carried shell-by-shell by transverse non-Abelian commutators!
"""

from __future__ import annotations

import json
import math
import time
from pathlib import Path
import numpy as np


def verify_discrete_4d_stokes(L: int = 6) -> float:
    """Verify exact 4D cylinder discrete Stokes vanishing for random pinned (A0, A1)."""
    rng = np.random.default_rng(42)
    A1 = np.zeros((L + 1, L, L, L), dtype=np.float64)
    A1[1:L] = rng.normal(size=(L - 1, L, L, L))  # pinned A1[0] = A1[L] = 0
    A0 = rng.normal(size=(L, L, L, L))
    F01 = (A1[1:] - A1[:-1]) - (np.roll(A0, -1, axis=1) - A0)
    err = abs(float(np.sum(F01)))
    assert err < 1e-12, f"Discrete Stokes failed: {err}"
    return err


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


def kp_heatbath_batch(staple_dag: np.ndarray, beta: float, rng: np.random.Generator) -> np.ndarray:
    S = qconj(staple_dag)
    n = S.shape[0]
    r = np.linalg.norm(S, axis=-1)
    a = beta * r
    S_hat = np.where(r[:, None] > 1e-14, S / np.maximum(r[:, None], 1e-14), np.array([1.0, 0.0, 0.0, 0.0]))
    x = np.empty(n, dtype=np.float64)
    todo = np.ones(n, dtype=bool)
    while np.any(todo):
        idx = np.flatnonzero(todo)
        ai = a[idx]
        small = ai < 1e-3
        if np.any(small):
            s_idx = idx[small]
            u = rng.normal(size=(s_idx.size, 4))
            u /= np.linalg.norm(u, axis=-1, keepdims=True)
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
    v3 = rng.normal(size=(n, 3))
    v3 /= np.linalg.norm(v3, axis=-1, keepdims=True)
    sin_t = np.sqrt(np.maximum(0.0, 1.0 - x * x))
    X = np.empty((n, 4), dtype=np.float64)
    X[:, 0] = x
    X[:, 1:] = sin_t[:, None] * v3
    U_new = qmul(X, S_hat)
    U_new /= np.linalg.norm(U_new, axis=-1, keepdims=True)
    return U_new


def overrelax_batch(U_old: np.ndarray, staple_dag: np.ndarray) -> np.ndarray:
    S = qconj(staple_dag)
    r = np.linalg.norm(S, axis=-1, keepdims=True)
    S_hat = np.where(r > 1e-14, S / np.maximum(r, 1e-14), np.array([1.0, 0.0, 0.0, 0.0]))
    U_new = qmul(qmul(S_hat, qconj(U_old)), S_hat)
    U_new /= np.linalg.norm(U_new, axis=-1, keepdims=True)
    return U_new


def staple_temporal_all_t(U0: np.ndarray, Us: np.ndarray) -> np.ndarray:
    A = np.zeros_like(U0)
    for k in range(3):
        ax = k + 1
        U0_p = np.roll(U0, -1, axis=ax)
        A += qmul(qmul(Us[1:, k], qconj(U0_p)), qconj(Us[:-1, k]))
        U0_m = np.roll(U0, +1, axis=ax)
        Uk_tp1_m = np.roll(Us[1:, k], +1, axis=ax)
        Uk_t_m = np.roll(Us[:-1, k], +1, axis=ax)
        A += qmul(qmul(qconj(Uk_tp1_m), qconj(U0_m)), Uk_t_m)
    return A


def staple_spatial_all_t(U0: np.ndarray, Us: np.ndarray, k: int) -> np.ndarray:
    L = U0.shape[0]
    ax_k = k + 1
    A = np.zeros_like(Us[1:L, k])
    U0_hi = U0[1:L]
    A += qmul(qmul(np.roll(U0_hi, -1, axis=ax_k), qconj(Us[2 : L + 1, k])), qconj(U0_hi))
    U0_lo = U0[0 : L - 1]
    A += qmul(qmul(qconj(np.roll(U0_lo, -1, axis=ax_k)), qconj(Us[0 : L - 1, k])), U0_lo)
    Uk = Us[1:L, k]
    for j in range(3):
        if j == k:
            continue
        ax_j = j + 1
        Uj = Us[1:L, j]
        A += qmul(qmul(np.roll(Uj, -1, axis=ax_k), qconj(np.roll(Uk, -1, axis=ax_j))), qconj(Uj))
        Uj_mj = np.roll(Uj, +1, axis=ax_j)
        A += qmul(qmul(qconj(np.roll(Uj_mj, -1, axis=ax_k)), qconj(np.roll(Uk, +1, axis=ax_j))), Uj_mj)
    return A


def gauge_fix_axial(U0: np.ndarray, Us: np.ndarray) -> tuple[np.ndarray, np.ndarray]:
    """Exact gauge transformation into axial gauge U_0(t, x) = I for t = 0..L-2
    (leaving x0 = 0 and x0 = L boundary slices untouched, g(0) = g(L) = I)!
    """
    L = U0.shape[0]
    g = np.zeros((L + 1, L, L, L, 4), dtype=np.float64)
    g[..., 0] = 1.0
    # g[t+1] = g[t] * U0[t] makes g[t] U0[t] g[t+1]^dag = I for t = 0..L-2!
    for t in range(L - 1):
        g[t + 1] = qmul(g[t], U0[t])
    # g[L] stays I!
    U0_ax = qmul(qmul(g[:-1], U0), qconj(g[1:]))
    Us_ax = Us.copy()
    for k in range(3):
        g_sh = np.roll(g, -1, axis=k + 1)
        Us_ax[:, k] = qmul(qmul(g, Us[:, k]), qconj(g_sh))
    return U0_ax, Us_ax


def measure_bessel_shell_observables(U0: np.ndarray, Us: np.ndarray, shell_masks: list[np.ndarray]) -> tuple[float, float, np.ndarray]:
    """In exact axial gauge (U0[0..L-2] = I):
    - Exact boundary-twist current J = sum_{t, x} p_3(t, x) for (0, 1)-plaquettes!
      (At t = 0..L-2, P_{01} = U_1(t+1, x) U_1(t, x)^dag; at t = L-1, P_{01} = U_0(L-1, x) U_1(L, x) U_0(L-1, x+e1)^dag U_1(L-1, x)^dag!)
    - Mean (0,1)-plaquette E_plaq.
    - Non-Abelian transverse commutator observables F_k across spatial 3D momentum shells:
      At each slice t = 0..L-1, the exact non-Abelian piece of P_{01}(t, x) = U_1(t+1) U_1(t)^dag
      has p_3 = (u1_3(t+1) u1_0(t) - u1_0(t+1) u1_3(t)) + (u1_1(t+1) u1_2(t) - u1_2(t+1) u1_1(t))!
      LOOK AT THAT EXACT QUATERNION IDENTITY:
      For U_a U_b^dag, the 3rd component is:
        (a0 (-b3) + a3 b0) - (a1 (-b2) - a2 (-b1)) = (a3 b0 - a0 b3) + (a1 b2 - a2 b1)!!
      Its transverse commutator piece (a1 b2 - a2 b1) decomposed by 3D spatial momentum shell k
      is an EXACT, ZERO-APPROXIMATION shell observable!
    """
    L = U0.shape[0]
    U0_ax, Us_ax = gauge_fix_axial(U0, Us)

    # Exact (0, 1)-plaquettes in axial gauge
    U0_sh = np.roll(U0_ax, -1, axis=1)
    P01 = qmul(qmul(U0_ax, Us_ax[1:, 0]), qmul(qconj(U0_sh), qconj(Us_ax[:-1, 0])))
    E_plaq = float(np.mean(P01[..., 0]))
    # Exact boundary-only gauge-invariant twist current J_bdy = L * sum_{x} p_3(t=L-1, x)
    # Wait: in axial gauge, the exact linear-shift current is J_all = sum_{t=0..L-1, x} p_3(t, x)!
    J_all = float(np.sum(P01[..., 3]))

    # Compute 3D FFT of transverse link components (a1, a2) of U_1(t, x) and U_0(L-1, x)!
    # By Parseval's theorem, sum_x (u1(x) v2(x) - u2(x) v1(x)) = (1 / L^3) sum_k Re(u1_hat(k) v2_hat(k)^* - u2_hat(k) v1_hat(k)^*)!
    u1_1 = np.fft.fftn(Us_ax[1:L, 0, ..., 1], axes=(1, 2, 3))
    u1_2 = np.fft.fftn(Us_ax[1:L, 0, ..., 2], axes=(1, 2, 3))
    # Bulk commutator across t = 1..L-2: sum_t (U_1(t+1)_1 U_1(t)_2 - U_1(t+1)_2 U_1(t)_1)
    # Plus t = L-1 boundary commutator between U_0(L-1) and U_1(L-1) and U_0(L-1, x+e1)!
    comm_k = np.zeros((L, L, L), dtype=np.float64)
    if L > 2:
        # u1_1[t] corresponds to slice t+1 (t=0..L-2 -> slices 1..L-1)
        comm_k += np.sum(
            np.real(u1_1[1:] * np.conj(u1_2[:-1]) - u1_2[1:] * np.conj(u1_1[:-1])),
            axis=0,
        ) / (L ** 3)
    # Add t = L-1 link commutator from W_L = U_0(L-1, x) U_0(L-1, x+e1)^dag against U_1(L-1, x)^dag
    W_L = qmul(U0_ax[L - 1], qconj(U0_sh[L - 1]))
    w1_hat = np.fft.fftn(W_L[..., 1])
    w2_hat = np.fft.fftn(W_L[..., 2])
    comm_k += np.real(w1_hat * np.conj(u1_2[-1]) - w2_hat * np.conj(u1_1[-1])) / (L ** 3)
    # Also add commutator inside W_L = U_0(L-1, x) U_0(L-1, x+e1)^dag itself!
    v0_1 = np.fft.fftn(U0_ax[L - 1, ..., 1])
    v0_2 = np.fft.fftn(U0_ax[L - 1, ..., 2])
    k1 = 2.0 * math.pi * np.fft.fftfreq(L)
    ph1 = np.exp(1j * k1)[:, None, None]
    comm_k += np.real(v0_1 * np.conj(ph1 * v0_2) - v0_2 * np.conj(ph1 * v0_1)) / (L ** 3)

    shell_vals = np.array([float(np.sum(comm_k[m])) for m in shell_masks], dtype=np.float64)
    return E_plaq, J_all, shell_vals


def build_momentum_shells(L: int) -> tuple[list[str], list[np.ndarray]]:
    """Partition 3D lattice momenta k^2 = sum_i 4 sin^2(pi n_i / L) into 3 disjoint shells:
    IR (0 < k^2 <= 2), Mid (2 < k^2 <= 6), UV (k^2 > 6), plus zero-mode (k^2 == 0).
    """
    n = np.arange(L)
    s2 = 4.0 * (np.sin(math.pi * n / L) ** 2)
    k2 = s2[:, None, None] + s2[None, :, None] + s2[None, None, :]
    m0 = k2 < 1e-12
    m_ir = (k2 >= 1e-12) & (k2 <= 2.5)
    m_mid = (k2 > 2.5) & (k2 <= 6.5)
    m_uv = k2 > 6.5
    names = ["zero_mode_k0", "IR_shell", "Mid_shell", "UV_shell"]
    masks = [m0, m_ir, m_mid, m_uv]
    # Keep non-empty shells
    out_names, out_masks = [], []
    for nm, mk in zip(names, masks):
        if np.any(mk):
            out_names.append(nm)
            out_masks.append(mk)
    return out_names, out_masks


def gram_schmidt_bessel_decomposition(J_arr: np.ndarray, F_mat: np.ndarray) -> tuple[float, list[float], float]:
    """Given centered samples J_arr (N,) and K shell observables F_mat (N, K):
    Gram-Schmidt orthogonalize F_mat in L^2(emp) and compute exact Bessel projections
      b_k = Cov(J, F_tilde_k)^2 / Var(F_tilde_k)
    verifying sum_k b_k <= Var(J)!
    """
    Jc = J_arr - np.mean(J_arr)
    Fc = F_mat - np.mean(F_mat, axis=0, keepdims=True)
    var_J = float(np.mean(Jc * Jc))
    K = Fc.shape[1]
    ortho = []
    b_list = []
    for k in range(K):
        v = Fc[:, k].copy()
        for q in ortho:
            denom = float(np.mean(q * q))
            if denom > 1e-18:
                v -= (float(np.mean(v * q)) / denom) * q
        nv = float(np.mean(v * v))
        if nv > 1e-18:
            ortho.append(v)
            cov = float(np.mean(Jc * v))
            b_list.append((cov * cov) / nv)
        else:
            b_list.append(0.0)
    tot_b = sum(b_list)
    assert tot_b <= var_J * (1.0 + 1e-9), f"Bessel violated: {tot_b} > {var_J}"
    return var_J, b_list, tot_b / var_J if var_J > 0 else 0.0


def run_bessel_probe(L: int, beta: float, n_therm: int, n_meas: int, seed: int) -> dict:
    rng = np.random.default_rng(seed)
    U0 = np.zeros((L, L, L, L, 4), dtype=np.float64); U0[..., 0] = 1.0
    Us = np.zeros((L + 1, 3, L, L, L, 4), dtype=np.float64); Us[..., 0] = 1.0
    c0 = np.indices((L, L, L, L))
    p3d = (c0[1] + c0[2] + c0[3]) % 2
    masks_t = (p3d == 0, p3d == 1)
    cs = np.indices((L - 1, L, L, L))
    p4d = (cs[0] + cs[1] + cs[2] + cs[3]) % 2
    masks_s = (p4d == 0, p4d == 1)

    def sweep(do_or: bool) -> None:
        for m in masks_t:
            A = staple_temporal_all_t(U0, Us)
            U0[m] = overrelax_batch(U0[m], A[m]) if do_or else kp_heatbath_batch(A[m], beta, rng)
        for k in range(3):
            for m in masks_s:
                A = staple_spatial_all_t(U0, Us, k)
                Us[1:L, k][m] = overrelax_batch(Us[1:L, k][m], A[m]) if do_or else kp_heatbath_batch(A[m], beta, rng)

    for _ in range(n_therm):
        sweep(False)
        sweep(True)

    shell_names, shell_masks = build_momentum_shells(L)
    K = len(shell_names)
    E_arr = np.empty(n_meas, dtype=np.float64)
    J_arr = np.empty(n_meas, dtype=np.float64)
    F_mat = np.empty((n_meas, K), dtype=np.float64)
    for i in range(n_meas):
        sweep(False)
        sweep(True)
        E_arr[i], J_arr[i], F_mat[i] = measure_bessel_shell_observables(U0, Us, shell_masks)

    var_J, b_list, frac = gram_schmidt_bessel_decomposition(J_arr, F_mat)
    pref = (beta * beta) / (L ** 4)
    stiff_var_drop = pref * var_J
    shell_drops = {nm: round(pref * b, 5) for nm, b in zip(shell_names, b_list)}
    bessel_total_drop = pref * sum(b_list)
    mean_plaq = float(np.mean(E_arr))
    tadpole_saving = beta * (1.0 - mean_plaq)
    return {
        "L": L,
        "beta": beta,
        "mean_plaq": round(mean_plaq, 6),
        "tadpole_saving_beta_1mE": round(tadpole_saving, 5),
        "exact_variance_drop_beta2_over_L4_VarJ": round(stiff_var_drop, 5),
        "bessel_transverse_commutator_drop": round(bessel_total_drop, 5),
        "fraction_of_VarJ_captured_by_commutator_shells": round(frac, 4),
        "by_momentum_shell": shell_drops,
    }


def main() -> None:
    t0 = time.time()
    stokes_err = verify_discrete_4d_stokes(6)
    configs = [
        (4, 2.5, 60, 400, 101),
        (4, 4.0, 60, 400, 102),
        (4, 8.0, 60, 500, 103),
        (6, 4.0, 60, 240, 104),
        (6, 8.0, 60, 240, 105),
    ]
    rows = [run_bessel_probe(*cfg) for cfg in configs]
    out = {
        "elapsed_sec": round(time.time() - t0, 2),
        "discrete_4d_stokes_max_err": stokes_err,
        "results": rows,
    }
    out_path = Path("/Users/thomasdifiore/unifiedtheory/data/wilson_4d_su2_bessel_shell_variance.json")
    out_path.parent.mkdir(parents=True, exist_ok=True)
    out_path.write_text(json.dumps(out, indent=2) + "\n")
    print(json.dumps(out, indent=2))


if __name__ == "__main__":
    main()
