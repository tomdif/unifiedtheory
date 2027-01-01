#!/usr/bin/env python3
"""
Wave 37 Part 2 — Direct 12-Core Exact Reversible Riemannian MALA Test of
OpenAI #71 WILSON_SCALAR_FLOW (L_0 = d^* d Scalar Spectral Gap & 2-Seam Covariance).

Strictly confined to mass_gap_swarm_20261221/route_f_formal_comp/.
Run with:
  OPENBLAS_NUM_THREADS=1 OMP_NUM_THREADS=1 VECLIB_MAXIMUM_THREADS=1 \
    python3 wave37_scalar_flow_mala_lab.py
"""

import ctypes
import json
import math
import os
import sys
import time
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path

import numpy as np
from scipy.special import iv

HERE = Path(__file__).resolve().parent
SO_PATH = HERE / "_wave37_scalar_flow_mala_kernel.so"
OUT_JSON = HERE / "wave37_scalar_flow_mala_results.json"

lib = ctypes.CDLL(str(SO_PATH))

c_dbl_p = ctypes.POINTER(ctypes.c_double)

lib.self_test_gradients.argtypes = [
    ctypes.c_int, ctypes.c_int, ctypes.c_double, ctypes.c_double,
    ctypes.c_uint64, c_dbl_p,
]
lib.self_test_gradients.restype = None

lib.self_test_one_link_mala.argtypes = [
    ctypes.c_int, ctypes.c_double, ctypes.c_double,
    ctypes.c_int, ctypes.c_int, ctypes.c_uint64, c_dbl_p,
]
lib.self_test_one_link_mala.restype = None

lib.calibrate_mala_h.argtypes = [
    ctypes.c_int, ctypes.c_int, ctypes.c_int, ctypes.c_double, ctypes.c_double,
    ctypes.c_double, ctypes.c_int, ctypes.c_uint64, c_dbl_p,
]
lib.calibrate_mala_h.restype = ctypes.c_double

lib.run_mala_chain.argtypes = [
    ctypes.c_int, ctypes.c_int, ctypes.c_int, ctypes.c_double, ctypes.c_double,
    ctypes.c_double, ctypes.c_int, ctypes.c_int, ctypes.c_int, ctypes.c_int,
    ctypes.c_uint64, c_dbl_p, c_dbl_p,
]
lib.run_mala_chain.restype = None

GRP_NAMES = {0: "SU(2)", 1: "U(1)", 2: "TRUE_O(2)"}


def fft_autocorr(series_1d: np.ndarray, mu: float, max_lag: int) -> np.ndarray:
    """Exact unbiased autocorrelation C(k) for k = 0..max_lag using global mean mu."""
    x = series_1d - mu
    n = len(x)
    nfft = 1 << (2 * n - 1).bit_length()
    fx = np.fft.rfft(x, n=nfft)
    ac = np.fft.irfft(fx * np.conj(fx), n=nfft)[: max_lag + 1]
    counts = np.arange(n, n - max_lag - 1, -1, dtype=np.float64)
    return ac / counts


def jackknife_se(vals: np.ndarray) -> float:
    m = len(vals)
    if m <= 1:
        return 0.0
    mean_v = float(np.mean(vals))
    return math.sqrt((m - 1.0) / m * float(np.sum((vals - mean_v) ** 2)))


def analyze_observable(
    chains_X: np.ndarray,
    chains_gn2: np.ndarray,
    dt: float,
) -> dict:
    """
    chains_X: shape (n_chains, n_samples)
    chains_gn2: shape (n_chains,) exact mean |nabla O|^2 per chain
    dt: physical Langevin time between consecutive recorded samples (stride * h)
    """
    n_c, n_s = chains_X.shape
    max_lag = min(n_s // 3, 2000)

    mu_all = float(np.mean(chains_X))
    var_all = float(np.mean((chains_X - mu_all) ** 2))
    gn2_all = float(np.mean(chains_gn2))
    R0_all = gn2_all / var_all if var_all > 1e-30 else float("nan")

    # Per-chain unbiased autocorrelation with global pooled mean
    C_mat = np.empty((n_c, max_lag + 1), dtype=np.float64)
    for c in range(n_c):
        C_mat[c] = fft_autocorr(chains_X[c], mu_all, max_lag)

    C_mean = np.mean(C_mat, axis=0)
    C0 = float(C_mean[0])
    if C0 <= 1e-30:
        return {
            "mean": mu_all, "var": var_all, "gn2": gn2_all,
            "R0": float("nan"), "R0_se": float("nan"),
            "R0_dyn_1": float("nan"), "tau_int": float("nan"),
            "lam_int": float("nan"), "lam_int_se": float("nan"),
            "lam_exp": float("nan"), "lam_exp_se": float("nan"),
            "slow_tail": True, "fit_note": "zero_var",
        }

    rho = C_mean / C0
    # Jackknife SE of rho(k) across chains
    rho_jk = np.empty((n_c, max_lag + 1), dtype=np.float64)
    sum_C = np.sum(C_mat, axis=0)
    for c in range(n_c):
        C_loo = (sum_C - C_mat[c]) / (n_c - 1.0)
        rho_jk[c] = C_loo / C_loo[0]
    rho_se = np.sqrt((n_c - 1.0) / n_c * np.sum((rho_jk - np.mean(rho_jk, axis=0)) ** 2, axis=0))

    # Short-time dynamical Rayleigh slope at lag 1
    R0_dyn_1 = -math.log(max(float(rho[1]), 1e-12)) / dt

    # Madras-Sokal automatic windowing for tau_int
    tau_cum = 0.5 * dt
    kw = max_lag
    for k in range(1, max_lag + 1):
        if rho[k] <= 0.0:
            kw = k - 1
            break
        tau_cum += dt * float(rho[k])
        if k * dt >= 6.0 * tau_cum and rho[k] < 2.0 * rho_se[k]:
            kw = k
            break

    tau_int = float(dt * (0.5 + np.sum(rho[1 : kw + 1])))
    lam_int = 1.0 / tau_int if tau_int > 1e-15 else float("nan")
    slow_tail = bool(kw == max_lag and rho[max_lag] > 0.10)

    # Jackknife SE for R0, tau_int, lam_int
    R0_loo = np.empty(n_c, dtype=np.float64)
    lam_int_loo = np.empty(n_c, dtype=np.float64)
    sum_gn2 = float(np.sum(chains_gn2))
    sum_x = float(np.sum(chains_X))
    sum_x2 = float(np.sum(chains_X ** 2))
    N_tot = n_c * n_s
    for c in range(n_c):
        n_loo = N_tot - n_s
        m_loo = (sum_x - float(np.sum(chains_X[c]))) / n_loo
        v_loo = (sum_x2 - float(np.sum(chains_X[c] ** 2))) / n_loo - m_loo * m_loo
        g_loo = (sum_gn2 - float(chains_gn2[c])) / (n_c - 1.0)
        R0_loo[c] = g_loo / max(v_loo, 1e-30)
        ti_loo = float(dt * (0.5 + np.sum(rho_jk[c, 1 : kw + 1])))
        lam_int_loo[c] = 1.0 / max(ti_loo, 1e-15)
    R0_se = jackknife_se(R0_loo)
    lam_int_se = jackknife_se(lam_int_loo)

    # Long-time exponential decay rate lam_exp from concave -log(rho(tau)) plateau
    lags = np.arange(1, max_lag + 1)
    taus = lags * dt
    r_pos = rho[1:]
    se_pos = rho_se[1:]

    fit_note = "standard_[0.03,0.30]"
    mask = (r_pos >= 0.03) & (r_pos <= 0.30) & (r_pos > 4.0 * se_pos)
    if np.sum(mask) < 5:
        fit_note = "wide_[0.02,0.50]"
        mask = (r_pos >= 0.02) & (r_pos <= 0.50) & (r_pos > 3.0 * se_pos)
    if np.sum(mask) < 4:
        # Either ultra-fast (decayed below 0.02 in <4 lags) or ultra-slow (stayed > 0.50)
        if r_pos[0] < 0.30:
            fit_note = "fast_early"
            mask = (r_pos >= 0.01) & (r_pos > 2.5 * se_pos)
        else:
            fit_note = "ultra_slow_tail"
            half = max(1, max_lag // 2)
            mask = np.zeros_like(r_pos, dtype=bool)
            mask[half:] = (r_pos[half:] > 0.01) & (r_pos[half:] > 3.0 * se_pos[half:])

    idx = np.where(mask)[0]
    if len(idx) >= 2:
        # Restrict to contiguous first block to avoid noisy tail re-entry
        diffs = np.diff(idx)
        breaks = np.where(diffs > 3)[0]
        if len(breaks) > 0:
            idx = idx[: breaks[0] + 1]

    if len(idx) >= 2:
        t_fit = taus[idx]
        y_fit = -np.log(r_pos[idx])
        # Weights proportional to SNR^2 = (rho / se)^2, capped for stability
        snr = r_pos[idx] / np.maximum(se_pos[idx], 1e-8)
        w = np.minimum(snr ** 2, 1e6)

        def wls_slope(t_arr, y_arr, w_arr):
            W = np.sum(w_arr)
            tm = np.sum(w_arr * t_arr) / W
            ym = np.sum(w_arr * y_arr) / W
            denom = np.sum(w_arr * (t_arr - tm) ** 2)
            if denom <= 1e-30:
                return float("nan")
            return float(np.sum(w_arr * (t_arr - tm) * (y_arr - ym)) / denom)

        lam_exp = wls_slope(t_fit, y_fit, w)
        lam_exp_loo = np.empty(n_c, dtype=np.float64)
        for c in range(n_c):
            r_c = np.maximum(rho_jk[c, 1 + idx], 1e-12)
            lam_exp_loo[c] = wls_slope(t_fit, -np.log(r_c), w)
        lam_exp_se = jackknife_se(lam_exp_loo)
        fit_tau_range = [float(t_fit[0]), float(t_fit[-1])]
        fit_rho_range = [float(r_pos[idx[0]]), float(r_pos[idx[-1]])]
    else:
        lam_exp = R0_dyn_1
        lam_exp_se = float("nan")
        fit_note = "fallback_lag1"
        fit_tau_range = [dt, dt]
        fit_rho_range = [float(rho[1]), float(rho[1])]

    return {
        "mean": mu_all,
        "var": var_all,
        "gn2": gn2_all,
        "R0": R0_all,
        "R0_se": R0_se,
        "R0_dyn_1": R0_dyn_1,
        "tau_int": tau_int,
        "lam_int": lam_int,
        "lam_int_se": lam_int_se,
        "lam_exp": lam_exp,
        "lam_exp_se": lam_exp_se,
        "kw_tau": float(kw * dt),
        "rho_at_max_lag": float(rho[max_lag]),
        "slow_tail": slow_tail,
        "fit_note": fit_note,
        "fit_tau_range": fit_tau_range,
        "fit_rho_range": fit_rho_range,
    }


def analyze_poly_odd(
    chains_P123: np.ndarray,
    chains_gn2_avg: np.ndarray,
    dt: float,
) -> dict:
    """
    Pool the 3 symmetric spatial Polyakov axes (P1, P2, P3) across all 12 chains
    (36 symmetric trajectories, jackknifed over the 12 independent chains!).
    chains_P123: shape (n_chains, n_samples, 3)
    """
    n_c, n_s, _ = chains_P123.shape
    max_lag = min(n_s // 3, 2000)

    # Global pooled mean per axis (zero by symmetry, but use empirical pooled mean)
    mu_ax = np.mean(chains_P123, axis=(0, 1))
    var_all = float(np.mean((chains_P123 - mu_ax[None, None, :]) ** 2))
    gn2_all = float(np.mean(chains_gn2_avg))
    R0_all = gn2_all / var_all if var_all > 1e-30 else float("nan")

    C_mat = np.empty((n_c, max_lag + 1), dtype=np.float64)
    for c in range(n_c):
        ac_sum = np.zeros(max_lag + 1, dtype=np.float64)
        for ax in range(3):
            ac_sum += fft_autocorr(chains_P123[c, :, ax], float(mu_ax[ax]), max_lag)
        C_mat[c] = ac_sum / 3.0

    C_mean = np.mean(C_mat, axis=0)
    C0 = float(C_mean[0])
    rho = C_mean / C0
    sum_C = np.sum(C_mat, axis=0)
    rho_jk = np.empty((n_c, max_lag + 1), dtype=np.float64)
    for c in range(n_c):
        C_loo = (sum_C - C_mat[c]) / (n_c - 1.0)
        rho_jk[c] = C_loo / C_loo[0]
    rho_se = np.sqrt((n_c - 1.0) / n_c * np.sum((rho_jk - np.mean(rho_jk, axis=0)) ** 2, axis=0))

    R0_dyn_1 = -math.log(max(float(rho[1]), 1e-12)) / dt
    tau_cum = 0.5 * dt
    kw = max_lag
    for k in range(1, max_lag + 1):
        if rho[k] <= 0.0:
            kw = k - 1
            break
        tau_cum += dt * float(rho[k])
        if k * dt >= 6.0 * tau_cum and rho[k] < 2.0 * rho_se[k]:
            kw = k
            break

    tau_int = float(dt * (0.5 + np.sum(rho[1 : kw + 1])))
    lam_int = 1.0 / tau_int if tau_int > 1e-15 else float("nan")
    slow_tail = bool(kw == max_lag and rho[max_lag] > 0.10)

    # Jackknife SE
    R0_loo = np.empty(n_c, dtype=np.float64)
    lam_int_loo = np.empty(n_c, dtype=np.float64)
    sum_gn2 = float(np.sum(chains_gn2_avg))
    for c in range(n_c):
        # Leave-one-chain-out variance
        mask_c = np.arange(n_c) != c
        sub = chains_P123[mask_c]
        m_sub = np.mean(sub, axis=(0, 1))
        v_loo = float(np.mean((sub - m_sub[None, None, :]) ** 2))
        g_loo = (sum_gn2 - float(chains_gn2_avg[c])) / (n_c - 1.0)
        R0_loo[c] = g_loo / max(v_loo, 1e-30)
        ti_loo = float(dt * (0.5 + np.sum(rho_jk[c, 1 : kw + 1])))
        lam_int_loo[c] = 1.0 / max(ti_loo, 1e-15)
    R0_se = jackknife_se(R0_loo)
    lam_int_se = jackknife_se(lam_int_loo)

    lags = np.arange(1, max_lag + 1)
    taus = lags * dt
    r_pos = rho[1:]
    se_pos = rho_se[1:]
    fit_note = "standard_[0.03,0.30]"
    mask = (r_pos >= 0.03) & (r_pos <= 0.30) & (r_pos > 4.0 * se_pos)
    if np.sum(mask) < 5:
        fit_note = "wide_[0.02,0.50]"
        mask = (r_pos >= 0.02) & (r_pos <= 0.50) & (r_pos > 3.0 * se_pos)
    if np.sum(mask) < 4:
        if r_pos[0] < 0.30:
            fit_note = "fast_early"
            mask = (r_pos >= 0.01) & (r_pos > 2.5 * se_pos)
        else:
            fit_note = "ultra_slow_tail"
            half = max(1, max_lag // 2)
            mask = np.zeros_like(r_pos, dtype=bool)
            mask[half:] = (r_pos[half:] > 0.01) & (r_pos[half:] > 3.0 * se_pos[half:])

    idx = np.where(mask)[0]
    if len(idx) >= 2:
        diffs = np.diff(idx)
        breaks = np.where(diffs > 3)[0]
        if len(breaks) > 0:
            idx = idx[: breaks[0] + 1]

    if len(idx) >= 2:
        t_fit = taus[idx]
        y_fit = -np.log(r_pos[idx])
        snr = r_pos[idx] / np.maximum(se_pos[idx], 1e-8)
        w = np.minimum(snr ** 2, 1e6)

        def wls_slope(t_arr, y_arr, w_arr):
            W = np.sum(w_arr)
            tm = np.sum(w_arr * t_arr) / W
            ym = np.sum(w_arr * y_arr) / W
            denom = np.sum(w_arr * (t_arr - tm) ** 2)
            return float(np.sum(w_arr * (t_arr - tm) * (y_arr - ym)) / denom) if denom > 1e-30 else float("nan")

        lam_exp = wls_slope(t_fit, y_fit, w)
        lam_exp_loo = np.empty(n_c, dtype=np.float64)
        for c in range(n_c):
            r_c = np.maximum(rho_jk[c, 1 + idx], 1e-12)
            lam_exp_loo[c] = wls_slope(t_fit, -np.log(r_c), w)
        lam_exp_se = jackknife_se(lam_exp_loo)
    else:
        lam_exp = R0_dyn_1
        lam_exp_se = float("nan")
        fit_note = "fallback_lag1"

    return {
        "var": var_all,
        "gn2": gn2_all,
        "R0": R0_all,
        "R0_se": R0_se,
        "R0_dyn_1": R0_dyn_1,
        "tau_int": tau_int,
        "lam_int": lam_int,
        "lam_int_se": lam_int_se,
        "lam_exp": lam_exp,
        "lam_exp_se": lam_exp_se,
        "rho_at_max_lag": float(rho[max_lag]),
        "slow_tail": slow_tail,
        "fit_note": fit_note,
    }


def analyze_two_seam_cov(chains_H0: np.ndarray, chains_H1: np.ndarray) -> dict:
    """Exact 2-seam covariance Cov_s(H0, H1) and ratio Cov_s(H0, H1) / Var_s(H0) with jackknife SE."""
    n_c, n_s = chains_H0.shape

    def compute_stats(h0_2d, h1_2d):
        m0 = float(np.mean(h0_2d))
        m1 = float(np.mean(h1_2d))
        d0 = h0_2d - m0
        d1 = h1_2d - m1
        v0 = float(np.mean(d0 * d0))
        v1 = float(np.mean(d1 * d1))
        vm = 0.5 * (v0 + v1)
        cov = float(np.mean(d0 * d1))
        rat = cov / vm if vm > 1e-30 else float("nan")
        return v0, v1, vm, cov, rat

    v0, v1, vm, cov, rat = compute_stats(chains_H0, chains_H1)
    cov_loo = np.empty(n_c)
    rat_loo = np.empty(n_c)
    vm_loo = np.empty(n_c)
    for c in range(n_c):
        mask = np.arange(n_c) != c
        _, _, vm_c, cov_c, rat_c = compute_stats(chains_H0[mask], chains_H1[mask])
        vm_loo[c] = vm_c
        cov_loo[c] = cov_c
        rat_loo[c] = rat_c

    return {
        "var_H0": v0,
        "var_H1": v1,
        "var_H_sym": vm,
        "var_H_sym_se": jackknife_se(vm_loo),
        "cov_H0_H1": cov,
        "cov_H0_H1_se": jackknife_se(cov_loo),
        "cov_over_var": rat,
        "cov_over_var_se": jackknife_se(rat_loo),
    }


def run_self_tests() -> dict:
    print("=" * 80)
    print("RUNNING MANDATORY SELF-TEST SUITE ST1 (FD GRADIENTS + 1-LINK MALA + 4D RAYLEIGH)")
    print("=" * 80)

    # ST1A: Exact gradients vs central FD on all 3 groups (2^4, b=2.30, s=0.5)
    errs = np.zeros(9, dtype=np.float64)
    lib.self_test_gradients(2, 2, 2.30, 0.5, 370001, errs.ctypes.data_as(c_dbl_p))
    names = [
        "SU2_F_grad", "SU2_gO_seam", "SU2_gO_plaq", "SU2_gO_pabs", "SU2_gO_podd",
        "U1_F_grad", "U1_gO_max", "O2_F_grad", "O2_gO_max",
    ]
    st1a = {k: float(v) for k, v in zip(names, errs)}
    print("[ST1A] Gradient FD max errors:")
    for k, v in st1a.items():
        print(f"  {k:15s} = {v:.3e}")
        assert v < 1e-7, f"ST1A FAILED on {k}: {v}"

    # ST1B: Exact 1-link MALA equilibrium & Rayleigh calibration (8 independent seeds each!)
    st1b = {}
    for label, grp, b_val, exact_mean, exact_R0 in [
        ("SU2_b2.30", 0, 2.30, float(iv(2, 2.30) / iv(1, 2.30)), 4.307051),
        ("SU2_b0.00", 0, 0.00, 0.0, 3.000000),
        ("U1_b2.30", 1, 2.30, float(iv(1, 2.30) / iv(0, 2.30)), 2.570632),
    ]:
        h_test = 0.004
        outs = np.zeros((8, 7), dtype=np.float64)
        for sd in range(8):
            lib.self_test_one_link_mala(
                grp, b_val, h_test, 10000, 500000, 370100 + grp * 100 + int(b_val * 10) + sd * 17,
                outs[sd].ctypes.data_as(c_dbl_p),
            )
        m_avg = float(np.mean(outs[:, 0]))
        v_avg = float(np.mean(outs[:, 1]))
        r0_avg = float(np.mean(outs[:, 3]))
        rd1_avg = float(np.mean(outs[:, 4]))
        rd2_avg = float(np.mean(outs[:, 5]))
        acc_avg = float(np.mean(outs[:, 6]))
        mean_err = abs(m_avg - exact_mean)
        ray_rel = abs(rd1_avg - r0_avg) / r0_avg
        r0_exact_rel = abs(r0_avg - exact_R0) / exact_R0
        st1b[label] = {
            "mean": m_avg,
            "exact_mean": exact_mean,
            "mean_abs_err": float(mean_err),
            "var": v_avg,
            "R0_analytic": r0_avg,
            "R0_exact_theory": exact_R0,
            "R0_exact_rel_err": float(r0_exact_rel),
            "R0_dyn_1step": rd1_avg,
            "R0_dyn_2step": rd2_avg,
            "rayleigh_rel_err": float(ray_rel),
            "acc_rate": acc_avg,
        }
        print(
            f"[ST1B] {label:10s}: mean={m_avg:.5f} (exact {exact_mean:.5f}, err={mean_err:.2e}), "
            f"R0={r0_avg:.4f} (exact {exact_R0:.4f}, rel={100*r0_exact_rel:.2f}%), "
            f"R0_dyn={rd1_avg:.4f} (dyn_rel={100*ray_rel:.3f}%), acc={100*acc_avg:.3f}%"
        )
        assert acc_avg > 0.99, f"ST1B low acceptance on {label}: {acc_avg}"
        assert mean_err < 0.005, f"ST1B equilibrium mismatch on {label}: {mean_err}"
        assert ray_rel < 0.010, f"ST1B Rayleigh mismatch on {label}: {ray_rel}"
        assert r0_exact_rel < 0.020, f"ST1B R0 vs exact theory mismatch on {label}: {r0_exact_rel}"

    # ST1C: Full 4D 2^4 SU(2) short-time Rayleigh calibration (stride=1, h=0.0005, 12 chains)
    n_c = 12
    h_4d = 0.0005
    n_samp = 12000
    obs_all = np.empty((n_c, n_samp, 8), dtype=np.float64)
    stats_all = np.empty((n_c, 10), dtype=np.float64)

    def _run_st1c(c_idx):
        lib.run_mala_chain(
            0, 2, 2, 2.30, 1.0, h_4d, 300, 1500, n_samp, 1,
            370500 + c_idx,
            obs_all[c_idx].ctypes.data_as(c_dbl_p),
            stats_all[c_idx].ctypes.data_as(c_dbl_p),
        )

    with ThreadPoolExecutor(max_workers=12) as ex:
        list(ex.map(_run_st1c, range(n_c)))

    acc_4d = float(np.mean(stats_all[:, 0]))
    max_gH0_sq = float(np.max(stats_all[:, 5]))
    bound_42 = 42.0 * (2.30 ** 2) * (2 ** 3)
    res_seam = analyze_observable(obs_all[:, :, 2], stats_all[:, 1], h_4d)
    res_plaq = analyze_observable(obs_all[:, :, 3], stats_all[:, 2], h_4d)
    rel_seam = abs(res_seam["R0_dyn_1"] - res_seam["R0"]) / res_seam["R0"]
    rel_plaq = abs(res_plaq["R0_dyn_1"] - res_plaq["R0"]) / res_plaq["R0"]
    st1c = {
        "acc_rate": acc_4d,
        "max_gH0_sq": max_gH0_sq,
        "bound_42_b2_V": bound_42,
        "O_seam_R0": res_seam["R0"],
        "O_seam_R0_dyn_1": res_seam["R0_dyn_1"],
        "O_seam_rel_err": rel_seam,
        "O_plaq_R0": res_plaq["R0"],
        "O_plaq_R0_dyn_1": res_plaq["R0_dyn_1"],
        "O_plaq_rel_err": rel_plaq,
    }
    print(
        f"[ST1C] 4D 2^4 SU(2) b=2.30: acc={100*acc_4d:.3f}%, max|nabla H0|^2={max_gH0_sq:.2f} <= {bound_42:.2f}\n"
        f"       O_seam: R0={res_seam['R0']:.4f}, R0_dyn={res_seam['R0_dyn_1']:.4f} (rel={100*rel_seam:.3f}%)\n"
        f"       O_plaq: R0={res_plaq['R0']:.4f}, R0_dyn={res_plaq['R0_dyn_1']:.4f} (rel={100*rel_plaq:.3f}%)"
    )
    assert acc_4d > 0.99, f"ST1C low acceptance: {acc_4d}"
    assert max_gH0_sq <= bound_42 + 1e-6, f"ST1C violated 42 b^2 V bound!"
    assert rel_seam < 0.015, f"ST1C O_seam Rayleigh rel err too large: {rel_seam}"
    assert rel_plaq < 0.015, f"ST1C O_plaq Rayleigh rel err too large: {rel_plaq}"
    print("[ST1] ALL SELF-TESTS PASSED 100%!\n")
    return {"ST1A_grad_fd": st1a, "ST1B_one_link": st1b, "ST1C_4d_rayleigh": st1c, "ALL_PASS": True}


def run_point(
    grp: int, Nt: int, Ls: int, b: float, seam_s: float,
    T_chain: float, n_chains: int, seed_base: int,
) -> dict:
    t0 = time.time()
    E = 4 * Nt * (Ls ** 3)
    # Initial conservative guess for h giving acc >= 0.985
    h_guess = 0.008 / ((E ** 0.35) * (1.0 + 0.6 * b))
    if grp != 0:
        h_guess *= 1.35

    n_metro = 400 if Ls <= 3 else 300
    acc_cal = ctypes.c_double(0.0)
    h = lib.calibrate_mala_h(
        grp, Nt, Ls, b, seam_s, h_guess, n_metro, seed_base, ctypes.byref(acc_cal)
    )

    # Choose stride so dt = stride * h is ~0.008..0.012 (clean autocorrelation resolution)
    target_dt = 0.008 if b <= 2.5 else 0.006
    stride = max(1, int(round(target_dt / h)))
    dt = stride * h
    n_samples = max(1500, int(round(T_chain / dt)))
    n_burn_mala = max(800, int(round(1.5 / h)))

    obs_all = np.empty((n_chains, n_samples, 8), dtype=np.float64)
    stats_all = np.empty((n_chains, 10), dtype=np.float64)

    def _worker(c_idx):
        lib.run_mala_chain(
            grp, Nt, Ls, b, seam_s, h,
            n_metro, n_burn_mala, n_samples, stride,
            seed_base + 1000 + 7919 * c_idx,
            obs_all[c_idx].ctypes.data_as(c_dbl_p),
            stats_all[c_idx].ctypes.data_as(c_dbl_p),
        )

    with ThreadPoolExecutor(max_workers=min(12, n_chains)) as ex:
        list(ex.map(_worker, range(n_chains)))

    acc_mean = float(np.mean(stats_all[:, 0]))
    max_gH0_sq = float(np.max(stats_all[:, 5]))
    bound_42 = 42.0 * (b ** 2) * (Ls ** 3)
    assert max_gH0_sq <= bound_42 + 1e-5, f"42 b^2 V bound violated: {max_gH0_sq} > {bound_42}"

    o_seam = analyze_observable(obs_all[:, :, 2], stats_all[:, 1], dt)
    o_plaq = analyze_observable(obs_all[:, :, 3], stats_all[:, 2], dt)
    o_pabs = analyze_observable(obs_all[:, :, 4], stats_all[:, 3], dt)
    o_podd = analyze_poly_odd(obs_all[:, :, 5:8], stats_all[:, 4], dt)
    seam_cov = analyze_two_seam_cov(obs_all[:, :, 0], obs_all[:, :, 1])

    elapsed = time.time() - t0
    rec = {
        "group": GRP_NAMES[grp],
        "Nt": Nt,
        "Ls": Ls,
        "D_sep": (Nt // 2 - 1) if (Nt % 2 == 0) else 0,
        "b": b,
        "seam_s": seam_s,
        "h": float(h),
        "stride": int(stride),
        "dt": float(dt),
        "n_chains": int(n_chains),
        "n_samples": int(n_samples),
        "T_chain": float(n_samples * dt),
        "T_total": float(n_chains * n_samples * dt),
        "acc_rate": acc_mean,
        "acc_min_chain": float(np.min(stats_all[:, 0])),
        "max_gH0_sq": max_gH0_sq,
        "bound_42_b2_V": bound_42,
        "mean_alice_frac": float(np.mean(stats_all[:, 6])),
        "mean_triv_det": float(np.mean(stats_all[:, 7])),
        "warmup_sflip_acc": float(np.mean(stats_all[:, 8])),
        "O_seam": o_seam,
        "O_plaq": o_plaq,
        "O_poly_abs": o_pabs,
        "O_poly_odd": o_podd,
        "two_seam_cov": seam_cov,
        "elapsed_s": elapsed,
    }
    print(
        f"  [{GRP_NAMES[grp]:9s} {Nt}x{Ls}^3 b={b:.2f} s={seam_s:.1f}] "
        f"acc={100*acc_mean:5.2f}% h={h:.5f} T={n_samples*dt:4.1f}x{n_chains} | "
        f"O_seam: R0={o_seam['R0']:6.2f} lam_int={o_seam['lam_int']:6.3f}±{o_seam['lam_int_se']:.3f} "
        f"lam_exp={o_seam['lam_exp']:6.3f}±{o_seam['lam_exp_se']:.3f} | "
        f"Cov/Var={seam_cov['cov_over_var']:+.4f}±{seam_cov['cov_over_var_se']:.4f} | "
        f"O_plaq exp={o_plaq['lam_exp']:5.2f} | |P| exp={o_pabs['lam_exp']:5.2f} "
        f"({elapsed:.1f}s)",
        flush=True,
    )
    return rec


def save_checkpoint(data: dict):
    tmp = OUT_JSON.with_suffix(".json.tmp")
    tmp.write_text(json.dumps(data, indent=2) + "\n")
    os.replace(tmp, OUT_JSON)


def main():
    t_start = time.time()
    results = {
        "wave": 37,
        "experiment": "Direct 12-Core Exact Reversible Riemannian MALA Test of OpenAI #71 WILSON_SCALAR_FLOW",
        "ST1": None,
        "exp_A1_isotropic": [],
        "exp_A2_even_time_seams": [],
    }

    results["ST1"] = run_self_tests()
    save_checkpoint(results)

    seed_counter = 371000

    # =========================================================================
    # EXP A1: ISOTROPIC 2^4, 3^4, 4^4 at b in {2.30, 4.00}, s in {1.0, 0.5}
    #         SU(2) vs KT-1 U(1) vs KT-2 Ordered TRUE O(2)
    # =========================================================================
    print("=" * 80)
    print("EXP A1: ISOTROPIC 2^4, 3^4, 4^4 (b in {2.30, 4.00}, s in {1.0, 0.5})")
    print("=" * 80)
    iso_specs = [
        (2, 2, 42.0),
        (3, 3, 36.0),
        (4, 4, 26.0),
    ]
    for Nt, Ls, T_chain in iso_specs:
        print(f"\n--- Isotropic {Nt}x{Ls}^3 (T_chain={T_chain}, 12 chains) ---", flush=True)
        for b in [2.30, 4.00]:
            for seam_s in [1.0, 0.5]:
                for grp in [0, 1, 2]:
                    seed_counter += 100000
                    rec = run_point(grp, Nt, Ls, b, seam_s, T_chain, 12, seed_counter)
                    results["exp_A1_isotropic"].append(rec)
        save_checkpoint(results)

    # =========================================================================
    # EXP A2: EXACT EVEN-TIME DIAMETRICALLY-OPPOSITE #71 SEAMS:
    #         4x2^3 (D=1), 6x3^3 (D=2), 8x4^3 (D=3) at b=2.30, s in {1.0, 0.5}
    # =========================================================================
    print("\n" + "=" * 80)
    print("EXP A2: EXACT EVEN-TIME DIAMETRICALLY-OPPOSITE #71 SEAMS (4x2^3, 6x3^3, 8x4^3)")
    print("=" * 80)
    even_specs = [
        (4, 2, 42.0),
        (6, 3, 30.0),
        (8, 4, 18.0),
    ]
    for Nt, Ls, T_chain in even_specs:
        print(f"\n--- Exact #71 Seam Box {Nt}x{Ls}^3 (D={Nt//2 - 1}, T_chain={T_chain}, 12 chains) ---", flush=True)
        for seam_s in [1.0, 0.5]:
            for grp in [0, 1, 2]:
                seed_counter += 100000
                rec = run_point(grp, Nt, Ls, 2.30, seam_s, T_chain, 12, seed_counter)
                results["exp_A2_even_time_seams"].append(rec)
        save_checkpoint(results)

    results["total_elapsed_s"] = time.time() - t_start
    save_checkpoint(results)
    print(f"\nALL WAVE 37 PART 2 RUNS COMPLETE IN {results['total_elapsed_s']:.1f}s -> {OUT_JSON}")


if __name__ == "__main__":
    main()
