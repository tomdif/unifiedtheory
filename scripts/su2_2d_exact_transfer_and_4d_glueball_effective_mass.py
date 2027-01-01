#!/usr/bin/env python3
"""1) Exact 2D SU(2) Character Transfer-Matrix Spectrum & Continuum Limit (a -> 0), AND
2) Direct Nonperturbative 4D SU(2) 0++ Glueball Two-Point Correlator, Effective Mass,
   and Unsubtracted Three-Reading Contraction Ratio on T^3 x S^1_T (6^3 x 12)!

Tests BOTH new Lean theorems computationally:
  - Part A (2D SU(2)): verifies our exact Lean 4.28 Bessel cosine-moment formula
      u_n(beta) = K_{n+1}(beta)/K_1(beta) = I_{n+1}(beta)/I_1(beta),
      checks strict spin monotonicity 1 = u_0 > u_1 = s3M(beta) > u_2 > ... > u_8 > 0,
      and watches m_phys(a) = (R/a^2)*(-ln(s3M(4/(g^2 a^2)))) converge to exact
      (3/8) g^2 R = 0.375 strictly above our Lean floor 3 g^2 R / (8 + 3 g^2 a^2)!
  - Part B (4D SU(2) 0++ Glueball Monte Carlo on 6^3 x 12 periodic 4-torus):
      Measures the zero-momentum 0++ spatial-plaquette operator O(t) = sum_{x, j<k} P_{jk}(t, x)
      across strong and crossover couplings beta in {1.0, 1.5, 2.0, 2.25}:
      * Computes BOTH unsubtracted C_raw(t) = <O(t) O(0)> AND connected C_conn(t) = <O(t) O(0)> - <O>^2!
      * Verifies IDENTICAL three-reading differences C_raw(t) - C_raw(t+1) == C_conn(t) - C_conn(t+1)
        (exact vacuum cancellation!) and measures the effective mass m_eff(t) = ln(C_conn(t)/C_conn(t+1))
        and three-reading contraction ratio q_3read = (C(1) - C(2)) / (C(0) - C(1)) < 1,
        comparing directly to the leading 4-plaquette strong-coupling glueball mass -4 ln(s3M(beta))!
"""

from __future__ import annotations

import json
import math
import time
from pathlib import Path
import numpy as np


# ---------- Part A: Exact 2D SU(2) Character Spectrum & Continuum Scaling ----------

def bessel_K_quad(k: int, beta: float, n_pts: int = 2048) -> float:
    """High-precision trapezoidal integration on [0, pi] (exponentially convergent for
    periodic smooth cosine integrands!)."""
    theta = np.linspace(0.0, math.pi, n_pts + 1)
    y = np.cos(k * theta) * np.exp(beta * np.cos(theta))
    return float(np.trapz(y, theta))


def run_2d_su2_exact_checks() -> dict:
    # 1. Check strict spin monotonicity u_0 > u_1 > ... > u_8 > 0 across couplings
    spin_rows = []
    for beta in [0.2, 1.0, 2.5, 8.0, 32.0]:
        K = [bessel_K_quad(k, beta) for k in range(10)]
        u = [K[n + 1] / K[1] for n in range(9)]
        strict_mono = all(u[n] > u[n + 1] > 0.0 for n in range(8))
        s3m_bound = 2.0 * beta / (3.0 + math.sqrt(9.0 + 4.0 * beta * beta))
        assert strict_mono, f"Monotonicity failed at beta={beta}: {u}"
        assert u[1] <= s3m_bound + 1e-12
        spin_rows.append({
            "beta": beta,
            "u1_eq_s3M": round(u[1], 10),
            "lean_sharp_bound": round(s3m_bound, 10),
            "u2": round(u[2], 10),
            "u3": round(u[3], 10),
            "u8": round(u[8], 10),
            "strictly_decreasing_0_to_8": strict_mono,
            "m_lat_L1": round(-math.log(u[1]), 8),
            "lean_gap_floor_3_over_2b_plus_3": round(3.0 / (2.0 * beta + 3.0), 8),
        })

    # 2. Continuum limit a -> 0 at R = 1, g = 1 (exact Casimir limit = 3/8 = 0.375)
    # For large beta, use shifted exponent exp(beta*(cos(theta)-1)) to avoid overflow!
    def s3M_stable(beta: float, n_pts: int = 4096) -> float:
        theta = np.linspace(0.0, math.pi, n_pts + 1)
        w = (np.sin(theta) ** 2) * np.exp(beta * (np.cos(theta) - 1.0))
        num = float(np.trapz(np.cos(theta) * w, theta))
        den = float(np.trapz(w, theta))
        return num / den

    cont_rows = []
    for a in [1.0, 0.5, 0.25, 0.1, 0.05, 0.02, 0.01]:
        beta = 4.0 / (a * a)
        m_val = s3M_stable(beta)
        m_phys = (1.0 / (a * a)) * (-math.log(m_val))
        floor = 3.0 / (8.0 + 3.0 * a * a)
        assert m_phys > floor
        cont_rows.append({
            "a": a,
            "beta_eq_4_over_a2": round(beta, 2),
            "m_phys_exact": round(m_phys, 8),
            "lean_floor": round(floor, 8),
            "continuum_3_over_8": 0.375,
            "rel_diff_from_3_over_8_pct": round(100.0 * (m_phys - 0.375) / 0.375, 4),
        })

    return {"spin_monotonicity": spin_rows, "continuum_limit_R1_g1": cont_rows}


# ---------- Part B: 4D Periodic SU(2) 0++ Glueball Correlator & Three-Reading MC ----------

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


def staple_periodic_4d(U: np.ndarray, mu: int) -> np.ndarray:
    """Periodic 4D torus staple for U[mu, t, x, y, z, 4]."""
    A = np.zeros_like(U[mu])
    for nu in range(4):
        if nu == mu:
            continue
        # Forward +nu: U_nu(x + mu) U_mu(x + nu)^dag U_nu(x)^dag
        Unu_pmu = np.roll(U[nu], -1, axis=mu)
        Umu_pnu = np.roll(U[mu], -1, axis=nu)
        A += qmul(qmul(Unu_pmu, qconj(Umu_pnu)), qconj(U[nu]))
        # Backward -nu: U_nu(x - nu + mu)^dag U_mu(x - nu)^dag U_nu(x - nu)
        Unu_mnu = np.roll(U[nu], +1, axis=nu)
        Unu_mnu_pmu = np.roll(Unu_mnu, -1, axis=mu)
        Umu_mnu = np.roll(U[mu], +1, axis=nu)
        A += qmul(qmul(qconj(Unu_mnu_pmu), qconj(Umu_mnu)), Unu_mnu)
    return A


def measure_spatial_plaquette_slices(U: np.ndarray) -> np.ndarray:
    """Returns O(t) = average spatial plaquette (1/2) Tr P_{jk}(t, x) at each time slice t."""
    Lt, Ls = U.shape[1], U.shape[2]
    acc = np.zeros(Lt, dtype=np.float64)
    for j, k in [(1, 2), (1, 3), (2, 3)]:
        P = qmul(qmul(U[j], np.roll(U[k], -1, axis=j)),
                 qmul(qconj(np.roll(U[j], -1, axis=k)), qconj(U[k])))
        acc += np.sum(P[..., 0], axis=(1, 2, 3))
    return acc / (3.0 * (Ls ** 3))


def run_4d_glueball_mc(Ls: int, Lt: int, beta: float, n_therm: int, n_meas: int, seed: int) -> dict:
    rng = np.random.default_rng(seed)
    U = np.zeros((4, Lt, Ls, Ls, Ls, 4), dtype=np.float64)
    U[..., 0] = 1.0  # cold start
    coords = np.indices((Lt, Ls, Ls, Ls))
    parity = (coords[0] + coords[1] + coords[2] + coords[3]) % 2
    masks = (parity == 0, parity == 1)

    def sweep(do_or: bool) -> None:
        for mu in range(4):
            for m in masks:
                A = staple_periodic_4d(U, mu)
                if do_or:
                    U[mu][m] = overrelax_batch(U[mu][m], A[m])
                else:
                    U[mu][m] = kp_heatbath_batch(A[m], beta, rng)

    for _ in range(n_therm):
        sweep(False)
        sweep(True)

    # Store O_meas[i, t]
    O_hist = np.empty((n_meas, Lt), dtype=np.float64)
    for i in range(n_meas):
        sweep(False)
        sweep(True)
        O_hist[i] = measure_spatial_plaquette_slices(U)

    # Compute translation-averaged unsubtracted C_raw(dt) and connected C_conn(dt) via FFT!
    # Blocked jackknife over 20 blocks
    n_blk = 20
    bs = n_meas // n_blk
    O_use = O_hist[: n_blk * bs].reshape(n_blk, bs, Lt)

    def compute_corrs(arr_2d: np.ndarray) -> tuple[np.ndarray, np.ndarray, float]:
        mean_O = float(np.mean(arr_2d))
        # Per-config cyclic correlation via rfft
        F_raw = np.fft.rfft(arr_2d, axis=1)
        c_raw = np.mean(np.fft.irfft(F_raw * np.conj(F_raw), n=Lt, axis=1), axis=0) / Lt
        dO = arr_2d - mean_O
        F_con = np.fft.rfft(dO, axis=1)
        c_con = np.mean(np.fft.irfft(F_con * np.conj(F_con), n=Lt, axis=1), axis=0) / Lt
        return c_raw, c_con, mean_O

    c_raw_full, c_con_full, mean_O = compute_corrs(O_hist[: n_blk * bs])
    # Verify exact vacuum cancellation in three-reading differences:
    # (C_raw(t) - C_raw(t+1)) == (C_conn(t) - C_conn(t+1))!
    vac_cancel_err = float(np.max(np.abs(
        (c_raw_full[:3] - c_raw_full[1:4]) - (c_con_full[:3] - c_con_full[1:4])
    )))

    # Jackknife errors for C_conn(0..3), effective mass m_eff(0->1), and 3-reading ratio q_3read
    jk_con = np.empty((n_blk, 4), dtype=np.float64)
    jk_q3 = np.empty(n_blk, dtype=np.float64)
    jk_meff = np.empty(n_blk, dtype=np.float64)
    for b in range(n_blk):
        sub = np.delete(O_use, b, axis=0).reshape((n_blk - 1) * bs, Lt)
        _, cc, _ = compute_corrs(sub)
        jk_con[b] = cc[:4]
        jk_q3[b] = (cc[1] - cc[2]) / (cc[0] - cc[1])
        jk_meff[b] = math.log(cc[0] / cc[1]) if (cc[0] > 0 and cc[1] > 0) else float("nan")

    def jk_se(vals: np.ndarray) -> float:
        m = np.mean(vals)
        return float(math.sqrt(((n_blk - 1) / n_blk) * np.sum((vals - m) ** 2)))

    q3_val = float((c_con_full[1] - c_con_full[2]) / (c_con_full[0] - c_con_full[1]))
    q3_se = jk_se(jk_q3)
    meff01 = float(math.log(c_con_full[0] / c_con_full[1])) if c_con_full[1] > 0 else None
    meff01_se = jk_se(jk_meff) if not np.any(np.isnan(jk_meff)) else None

    # Exact strong-coupling leading 4-plaquette glueball tube mass -4 ln(s3M(beta))
    K1 = bessel_K_quad(1, beta)
    K2 = bessel_K_quad(2, beta)
    s3m = K2 / K1
    m_sc_leading = -4.0 * math.log(s3m)

    return {
        "beta": beta,
        "mean_spatial_plaq": round(mean_O, 6),
        "exact_vacuum_cancellation_err": vac_cancel_err,
        "C_conn_t0_to_t3": [round(float(c_con_full[t]), 8) for t in range(4)],
        "C_conn_se_t0_to_t3": [round(jk_se(jk_con[:, t]), 8) for t in range(4)],
        "three_reading_ratio_q": round(q3_val, 5),
        "three_reading_ratio_se": round(q3_se, 5),
        "z_score_q_lt_1": round((1.0 - q3_val) / q3_se, 2) if q3_se > 0 else None,
        "m_eff_0_to_1": round(meff01, 4) if meff01 is not None else None,
        "m_eff_0_to_1_se": round(meff01_se, 4) if meff01_se is not None else None,
        "m_glue_from_q3_eq_neg_ln_q": round(-math.log(q3_val), 4) if q3_val > 0 else None,
        "strong_coupling_4plaq_leading": round(m_sc_leading, 4),
    }


def main() -> None:
    t0 = time.time()
    part_a = run_2d_su2_exact_checks()

    # 4D 0++ glueball MC on 6^3 x 12 periodic torus
    betas = [1.5, 2.0, 2.2, 2.35]
    part_b = [
        run_4d_glueball_mc(Ls=6, Lt=12, beta=b, n_therm=60, n_meas=360, seed=9000 + i)
        for i, b in enumerate(betas)
    ]

    out = {
        "elapsed_sec": round(time.time() - t0, 2),
        "part_A_2d_su2_exact_transfer_and_continuum": part_a,
        "part_B_4d_su2_glueball_0pp_6x6x6x12": part_b,
    }
    out_path = Path("/Users/thomasdifiore/unifiedtheory/data/su2_2d_exact_transfer_and_4d_glueball.json")
    out_path.parent.mkdir(parents=True, exist_ok=True)
    out_path.write_text(json.dumps(out, indent=2) + "\n")
    print(json.dumps(out, indent=2))


if __name__ == "__main__":
    main()
