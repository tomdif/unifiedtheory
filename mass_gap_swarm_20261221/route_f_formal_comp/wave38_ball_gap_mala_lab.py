#!/usr/bin/env python3
"""
Wave 38 Part 2 — Direct 12-Core Exact Reversible Riemannian MALA Test of
OpenAI #72 WILSON_BALL_GAP (Finite-Ball Diffusion Gap lambda_*(B_R) & Thin-Shell Healing P_{z,T}).

Strictly confined to mass_gap_swarm_20261221/route_f_formal_comp/.
Run with:
  OPENBLAS_NUM_THREADS=1 OMP_NUM_THREADS=1 VECLIB_MAXIMUM_THREADS=1 \
    python3 -u wave38_ball_gap_mala_lab.py
"""

import ctypes
import json
import math
import os
import time
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path

import numpy as np

HERE = Path(__file__).resolve().parent
SO_PATH = HERE / "_wave38_ball_gap_mala_kernel.so"
OUT_JSON = HERE / "wave38_ball_gap_mala_results.json"

lib = ctypes.CDLL(str(SO_PATH))
c_dbl_p = ctypes.POINTER(ctypes.c_double)

lib.self_test_ball_gradients.argtypes = [
    ctypes.c_int, ctypes.c_double, ctypes.c_double, ctypes.c_uint64, c_dbl_p,
]
lib.self_test_ball_gradients.restype = None

lib.calibrate_ball_h.argtypes = [
    ctypes.c_int, ctypes.c_int, ctypes.c_double, ctypes.c_int, ctypes.c_int,
    ctypes.c_double, ctypes.c_double, ctypes.c_uint64, c_dbl_p,
]
lib.calibrate_ball_h.restype = ctypes.c_double

lib.run_ball_mala_chain.argtypes = [
    ctypes.c_int, ctypes.c_int, ctypes.c_double, ctypes.c_int, ctypes.c_double,
    ctypes.c_double, ctypes.c_double,
    ctypes.c_double, ctypes.c_int, ctypes.c_int, ctypes.c_int,
    ctypes.c_int, ctypes.c_int, ctypes.c_uint64,
    c_dbl_p, c_dbl_p,
]
lib.run_ball_mala_chain.restype = None

GRP_NAMES = {0: "SU(2)", 1: "U(1)", 2: "TRUE_O(2)"}
EXT_NAMES = {0: "FLAT", 1: "THERM", 2: "FRUST", 3: "O2_ALICE_FRUST"}

# Exact precomputed vertex-centered z=(4,4,4,4) geometry inside 8^4 host torus
BALL_GEOM = {
    1.6: {
        "R": 1.6, "n_ball_links": 160, "n_v_int": 9, "n_shell_links": 760,
        "n_inc_plaq": 456, "n_full_int_plaq": 120, "diam_len": 4,
        "exact_u1_1ph_lam1_over_b": 1.60610, "exact_u1_R2_lam1_over_b": 4.112,
        "exact_scalar_dir_R2_lam1": 13.239,
    },
    2.1: {
        "R": 2.1, "n_ball_links": 416, "n_v_int": 65, "n_shell_links": 1432,
        "n_inc_plaq": 912, "n_full_int_plaq": 264, "diam_len": 4,
        "exact_u1_1ph_lam1_over_b": 0.85307, "exact_u1_R2_lam1_over_b": 3.762,
        "exact_scalar_dir_R2_lam1": 11.676,
    },
    2.6: {
        "R": 2.6, "n_ball_links": 920, "n_v_int": 89, "n_shell_links": 2344,
        "n_inc_plaq": 2208, "n_full_int_plaq": 960, "diam_len": 6,
        "exact_u1_1ph_lam1_over_b": 0.77882, "exact_u1_R2_lam1_over_b": 5.265,
        "exact_scalar_dir_R2_lam1": 15.536,
    },
    3.1: {
        "R": 3.1, "n_ball_links": 1848, "n_v_int": 297, "n_shell_links": 3632,
        "n_inc_plaq": 3888, "n_full_int_plaq": 1872, "diam_len": 6,
        "exact_u1_1ph_lam1_over_b": 0.84856, "exact_u1_R2_lam1_over_b": 8.155,
        "exact_scalar_dir_R2_lam1": 13.720,
    },
}


def fft_autocorr(series_1d: np.ndarray, mu: float, max_lag: int) -> np.ndarray:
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
    mv = float(np.mean(vals))
    return math.sqrt((m - 1.0) / m * float(np.sum((vals - mv) ** 2)))


def fit_exp_rate(rho: np.ndarray, rho_se: np.ndarray, rho_jk: np.ndarray, dt: float) -> tuple:
    n_c = rho_jk.shape[0]
    max_lag = len(rho) - 1
    lags = np.arange(1, max_lag + 1)
    taus = lags * dt
    r_pos = rho[1:]
    se_pos = rho_se[1:]

    fit_note = "std_[0.03,0.35]"
    mask = (r_pos >= 0.03) & (r_pos <= 0.35) & (r_pos > 4.0 * se_pos)
    if np.sum(mask) < 5:
        fit_note = "wide_[0.02,0.55]"
        mask = (r_pos >= 0.02) & (r_pos <= 0.55) & (r_pos > 3.0 * se_pos)
    if np.sum(mask) < 4:
        if r_pos[0] < 0.35:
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
            den = np.sum(w_arr * (t_arr - tm) ** 2)
            return float(np.sum(w_arr * (t_arr - tm) * (y_arr - ym)) / den) if den > 1e-30 else float("nan")

        lam_exp = wls_slope(t_fit, y_fit, w)
        loo = np.empty(n_c, dtype=np.float64)
        for c in range(n_c):
            rc = np.maximum(rho_jk[c, 1 + idx], 1e-12)
            loo[c] = wls_slope(t_fit, -np.log(rc), w)
        return lam_exp, jackknife_se(loo), fit_note
    else:
        lam1 = -math.log(max(float(rho[1]), 1e-12)) / dt
        return lam1, float("nan"), "fallback_lag1"


def analyze_scalar_channel(
    chains_X: np.ndarray, chains_gn2: np.ndarray, dt: float, same_exterior: bool
) -> dict:
    """
    chains_X: shape (n_chains, n_samples)
    same_exterior=True: pool global mean across chains (FLAT / static FRUST).
    same_exterior=False: center EACH chain by its OWN conditional mean (distinct THERM / shell-healed exteriors!).
    """
    n_c, n_s = chains_X.shape
    max_lag = min(n_s // 3, 2000)

    if same_exterior:
        mu_all = float(np.mean(chains_X))
        C_mat = np.empty((n_c, max_lag + 1), dtype=np.float64)
        for c in range(n_c):
            C_mat[c] = fft_autocorr(chains_X[c], mu_all, max_lag)
        var_all = float(np.mean((chains_X - mu_all) ** 2))
        gn2_all = float(np.mean(chains_gn2))
        R0_all = gn2_all / max(var_all, 1e-30)
        C_mean = np.mean(C_mat, axis=0)
        rho = C_mean / max(float(C_mean[0]), 1e-30)
        sum_C = np.sum(C_mat, axis=0)
        rho_jk = np.empty((n_c, max_lag + 1), dtype=np.float64)
        for c in range(n_c):
            Cl = (sum_C - C_mat[c]) / (n_c - 1.0)
            rho_jk[c] = Cl / max(float(Cl[0]), 1e-30)
    else:
        # Distinct conditional law per chain c: center EACH chain by its own conditional mean!
        rho_mat = np.empty((n_c, max_lag + 1), dtype=np.float64)
        var_c = np.empty(n_c, dtype=np.float64)
        R0_c = np.empty(n_c, dtype=np.float64)
        for c in range(n_c):
            mc = float(np.mean(chains_X[c]))
            ac = fft_autocorr(chains_X[c], mc, max_lag)
            var_c[c] = max(float(ac[0]), 1e-30)
            R0_c[c] = float(chains_gn2[c]) / var_c[c]
            rho_mat[c] = ac / var_c[c]
        var_all = float(np.mean(var_c))
        gn2_all = float(np.mean(chains_gn2))
        R0_all = float(np.mean(R0_c))
        rho = np.mean(rho_mat, axis=0)
        sum_r = np.sum(rho_mat, axis=0)
        rho_jk = np.empty((n_c, max_lag + 1), dtype=np.float64)
        for c in range(n_c):
            rho_jk[c] = (sum_r - rho_mat[c]) / (n_c - 1.0)

    rho_se = np.sqrt((n_c - 1.0) / n_c * np.sum((rho_jk - np.mean(rho_jk, axis=0)) ** 2, axis=0))
    R0_dyn_1 = -math.log(max(float(rho[1]), 1e-12)) / dt

    # Madras-Sokal automatic cutoff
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
    lam_int = 1.0 / max(tau_int, 1e-15)
    slow_tail = bool(kw == max_lag and rho[max_lag] > 0.10)

    lam_int_loo = np.array([
        1.0 / max(float(dt * (0.5 + np.sum(rho_jk[c, 1 : kw + 1]))), 1e-15)
        for c in range(n_c)
    ])
    lam_int_se = jackknife_se(lam_int_loo)

    if same_exterior:
        sum_g = float(np.sum(chains_gn2))
        R0_loo = np.empty(n_c)
        for c in range(n_c):
            sub = chains_X[np.arange(n_c) != c]
            ml = float(np.mean(sub))
            vl = float(np.mean((sub - ml) ** 2))
            gl = (sum_g - float(chains_gn2[c])) / (n_c - 1.0)
            R0_loo[c] = gl / max(vl, 1e-30)
        R0_se = jackknife_se(R0_loo)
        per_ext_lam_int = None
    else:
        R0_se = float(np.std(R0_c, ddof=1) / math.sqrt(n_c))
        # Per-exterior integrated rate distribution across the 12 distinct exteriors!
        per_li = []
        for c in range(n_c):
            # Individual chain Sokal cutoff
            tc = 0.5 * dt
            kwc = max_lag
            for k in range(1, max_lag + 1):
                if rho_mat[c, k] <= 0.0:
                    kwc = k - 1; break
                tc += dt * float(rho_mat[c, k])
                if k * dt >= 5.0 * tc:
                    kwc = k; break
            ti_c = float(dt * (0.5 + np.sum(rho_mat[c, 1 : kwc + 1])))
            per_li.append(1.0 / max(ti_c, 1e-15))
        per_ext_lam_int = {
            "min": float(np.min(per_li)),
            "p10": float(np.percentile(per_li, 10)),
            "median": float(np.median(per_li)),
            "mean": float(np.mean(per_li)),
            "max": float(np.max(per_li)),
        }

    lam_exp, lam_exp_se, fit_note = fit_exp_rate(rho, rho_se, rho_jk, dt)
    return {
        "mean": float(np.mean(chains_X)),
        "var": var_all,
        "R0": R0_all,
        "R0_se": R0_se,
        "R0_dyn_1": R0_dyn_1,
        "tau_int": tau_int,
        "lam_int": lam_int,
        "lam_int_se": lam_int_se,
        "lam_exp": lam_exp,
        "lam_exp_se": lam_exp_se,
        "slow_tail": slow_tail,
        "fit_note": fit_note,
        "per_ext_lam_int": per_ext_lam_int,
    }


def analyze_vector_channel(
    chains_V: np.ndarray, chains_gn2: np.ndarray, dt: float, same_exterior: bool
) -> dict:
    """
    chains_V: shape (n_chains, n_samples, n_comp) (12 for SU(2) diameter lines, 4 for U(1)/O(2)).
    Pools autocorrelation across symmetric vector components inside each chain, jackknifed over chains!
    """
    n_c, n_s, n_comp = chains_V.shape
    max_lag = min(n_s // 3, 2000)

    if same_exterior:
        mu_comp = np.mean(chains_V, axis=(0, 1))
        C_mat = np.empty((n_c, max_lag + 1), dtype=np.float64)
        for c in range(n_c):
            acc = np.zeros(max_lag + 1, dtype=np.float64)
            for j in range(n_comp):
                acc += fft_autocorr(chains_V[c, :, j], float(mu_comp[j]), max_lag)
            C_mat[c] = acc / n_comp
        var_all = float(np.mean((chains_V - mu_comp[None, None, :]) ** 2))
        gn2_all = float(np.mean(chains_gn2))
        R0_all = gn2_all / max(var_all, 1e-30)
        C_mean = np.mean(C_mat, axis=0)
        rho = C_mean / max(float(C_mean[0]), 1e-30)
        sum_C = np.sum(C_mat, axis=0)
        rho_jk = np.empty((n_c, max_lag + 1), dtype=np.float64)
        for c in range(n_c):
            Cl = (sum_C - C_mat[c]) / (n_c - 1.0)
            rho_jk[c] = Cl / max(float(Cl[0]), 1e-30)
    else:
        rho_mat = np.empty((n_c, max_lag + 1), dtype=np.float64)
        var_c = np.empty(n_c, dtype=np.float64)
        R0_c = np.empty(n_c, dtype=np.float64)
        for c in range(n_c):
            acc = np.zeros(max_lag + 1, dtype=np.float64)
            for j in range(n_comp):
                mcj = float(np.mean(chains_V[c, :, j]))
                acc += fft_autocorr(chains_V[c, :, j], mcj, max_lag)
            acc /= n_comp
            var_c[c] = max(float(acc[0]), 1e-30)
            R0_c[c] = float(chains_gn2[c]) / var_c[c]
            rho_mat[c] = acc / var_c[c]
        var_all = float(np.mean(var_c))
        gn2_all = float(np.mean(chains_gn2))
        R0_all = float(np.mean(R0_c))
        rho = np.mean(rho_mat, axis=0)
        sum_r = np.sum(rho_mat, axis=0)
        rho_jk = np.empty((n_c, max_lag + 1), dtype=np.float64)
        for c in range(n_c):
            rho_jk[c] = (sum_r - rho_mat[c]) / (n_c - 1.0)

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
    lam_int = 1.0 / max(tau_int, 1e-15)
    slow_tail = bool(kw == max_lag and rho[max_lag] > 0.10)

    lam_int_loo = np.array([
        1.0 / max(float(dt * (0.5 + np.sum(rho_jk[c, 1 : kw + 1]))), 1e-15)
        for c in range(n_c)
    ])
    lam_int_se = jackknife_se(lam_int_loo)

    if same_exterior:
        sum_g = float(np.sum(chains_gn2))
        R0_loo = np.empty(n_c)
        for c in range(n_c):
            sub = chains_V[np.arange(n_c) != c]
            ml = np.mean(sub, axis=(0, 1))
            vl = float(np.mean((sub - ml[None, None, :]) ** 2))
            gl = (sum_g - float(chains_gn2[c])) / (n_c - 1.0)
            R0_loo[c] = gl / max(vl, 1e-30)
        R0_se = jackknife_se(R0_loo)
        per_ext_lam_int = None
    else:
        R0_se = float(np.std(R0_c, ddof=1) / math.sqrt(n_c))
        per_li = []
        for c in range(n_c):
            tc = 0.5 * dt
            kwc = max_lag
            for k in range(1, max_lag + 1):
                if rho_mat[c, k] <= 0.0:
                    kwc = k - 1; break
                tc += dt * float(rho_mat[c, k])
                if k * dt >= 5.0 * tc:
                    kwc = k; break
            ti_c = float(dt * (0.5 + np.sum(rho_mat[c, 1 : kwc + 1])))
            per_li.append(1.0 / max(ti_c, 1e-15))
        per_ext_lam_int = {
            "min": float(np.min(per_li)),
            "p10": float(np.percentile(per_li, 10)),
            "median": float(np.median(per_li)),
            "mean": float(np.mean(per_li)),
            "max": float(np.max(per_li)),
        }

    lam_exp, lam_exp_se, fit_note = fit_exp_rate(rho, rho_se, rho_jk, dt)
    return {
        "var": var_all,
        "R0": R0_all,
        "R0_se": R0_se,
        "R0_dyn_1": R0_dyn_1,
        "tau_int": tau_int,
        "lam_int": lam_int,
        "lam_int_se": lam_int_se,
        "lam_exp": lam_exp,
        "lam_exp_se": lam_exp_se,
        "slow_tail": slow_tail,
        "fit_note": fit_note,
        "per_ext_lam_int": per_ext_lam_int,
    }


def run_self_tests() -> dict:
    print("=" * 80)
    print("RUNNING MANDATORY SELF-TEST SUITE ST1 (BALL FD GRADIENTS + 4D BALL RAYLEIGH)")
    print("=" * 80)
    errs = np.zeros(9, dtype=np.float64)
    lib.self_test_ball_gradients(8, 1.6, 2.30, 380001, errs.ctypes.data_as(c_dbl_p))
    names = [
        "SU2_F_grad", "SU2_O_plq", "SU2_O_rad", "SU2_W2x2", "SU2_O_diam",
        "U1_F_grad", "U1_obs_max", "O2_F_grad", "O2_obs_max",
    ]
    st1a = {k: float(v) for k, v in zip(names, errs)}
    print("[ST1A] Ball R=1.6 Gradient FD max errors:")
    for k, v in st1a.items():
        print(f"  {k:14s} = {v:.3e}")
        assert v < 1e-7, f"ST1A FAILED on {k}: {v}"

    # ST1B: Full 4D conditional ball R=1.6 SU(2) short-time Rayleigh slope check (stride=1)
    n_c = 12
    h_test = 0.0004
    n_samp = 10000
    obs_all = np.empty((n_c, n_samp, 15), dtype=np.float64)
    stats_all = np.empty((n_c, 10), dtype=np.float64)

    def _w(c):
        lib.run_ball_mala_chain(
            0, 8, 1.6, 0, 2.30, 0.0, 0.001, h_test, 0, 150, 1200, n_samp, 1,
            380500 + 7919 * c,
            obs_all[c].ctypes.data_as(c_dbl_p),
            stats_all[c].ctypes.data_as(c_dbl_p),
        )

    with ThreadPoolExecutor(max_workers=12) as ex:
        list(ex.map(_w, range(n_c)))

    acc = float(np.mean(stats_all[:, 0]))
    r_plq = analyze_scalar_channel(obs_all[:, :, 0], stats_all[:, 1], h_test, True)
    r_rad = analyze_scalar_channel(obs_all[:, :, 1], stats_all[:, 2], h_test, True)
    r_w2 = analyze_scalar_channel(obs_all[:, :, 2], stats_all[:, 3], h_test, True)
    r_dm = analyze_vector_channel(obs_all[:, :, 3:15], stats_all[:, 4], h_test, True)
    st1b = {"acc_rate": acc}
    print(f"[ST1B] 4D Ball R=1.6 SU(2) Flat b=2.30: acc={100*acc:.3f}%")
    for lbl, r in [("O_plq", r_plq), ("O_rad", r_rad), ("W_2x2", r_w2), ("O_diam", r_dm)]:
        rel = abs(r["R0_dyn_1"] - r["R0"]) / r["R0"]
        st1b[lbl] = {"R0": r["R0"], "R0_dyn_1": r["R0_dyn_1"], "rel_err": rel}
        print(f"       {lbl:7s}: R0={r['R0']:7.4f}, R0_dyn={r['R0_dyn_1']:7.4f} (rel={100*rel:.3f}%)")
        assert rel < 0.02, f"ST1B Rayleigh mismatch on {lbl}: {rel}"
    assert acc > 0.992, f"ST1B low acceptance: {acc}"
    print("[ST1] ALL BALL SELF-TESTS PASSED 100%!\n")
    return {"ST1A_grad_fd": st1a, "ST1B_4d_ball_rayleigh": st1b, "ALL_PASS": True}


def run_ball_point(
    grp: int, R: float, ext_mode: int, b: float,
    T_chain: float, n_chains: int, seed_base: int,
    shell_T: float = 0.0,
) -> dict:
    t0 = time.time()
    geom = BALL_GEOM[R]
    nB = geom["n_ball_links"]
    nSh = geom["n_shell_links"]

    # Calibrate h_ball (acc >= 0.988)
    h_ball_init = 0.009 / ((nB ** 0.35) * (1.0 + 0.6 * b))
    if grp != 0:
        h_ball_init *= 1.35
    acc_cal = ctypes.c_double(0.0)
    h_ball = lib.calibrate_ball_h(
        grp, 8, R, 0, ext_mode, b, h_ball_init, seed_base + 1, ctypes.byref(acc_cal)
    )

    h_shell = 0.001
    if shell_T > 0.0:
        h_sh_init = 0.009 / ((nSh ** 0.35) * (1.0 + 0.6 * b))
        if grp != 0:
            h_sh_init *= 1.35
        acc_sh_cal = ctypes.c_double(0.0)
        h_shell = lib.calibrate_ball_h(
            grp, 8, R, 1, ext_mode, b, h_sh_init, seed_base + 2, ctypes.byref(acc_sh_cal)
        )

    target_dt = 0.008 if b <= 2.5 else 0.006
    stride = max(1, int(round(target_dt / h_ball)))
    dt = stride * h_ball
    n_samples = max(1600, int(round(T_chain / dt)))
    n_burn_mala = max(600, int(round(1.2 / h_ball)))
    n_host_sweeps = 180 if ext_mode == 1 else 0
    n_metro_int = 180

    obs_all = np.empty((n_chains, n_samples, 15), dtype=np.float64)
    stats_all = np.empty((n_chains, 10), dtype=np.float64)

    def _w(c):
        lib.run_ball_mala_chain(
            grp, 8, R, ext_mode, b,
            shell_T, h_shell,
            h_ball, n_host_sweeps, n_metro_int, n_burn_mala,
            n_samples, stride, seed_base + 1000 + 7919 * c,
            obs_all[c].ctypes.data_as(c_dbl_p),
            stats_all[c].ctypes.data_as(c_dbl_p),
        )

    with ThreadPoolExecutor(max_workers=min(12, n_chains)) as ex:
        list(ex.map(_w, range(n_chains)))

    same_ext = (ext_mode in (0, 2, 3)) and (shell_T == 0.0)
    n_comp = 12 if grp == 0 else 4

    r_plq = analyze_scalar_channel(obs_all[:, :, 0], stats_all[:, 1], dt, same_ext)
    r_rad = analyze_scalar_channel(obs_all[:, :, 1], stats_all[:, 2], dt, same_ext)
    r_w2 = analyze_scalar_channel(obs_all[:, :, 2], stats_all[:, 3], dt, same_ext)
    r_dm = analyze_vector_channel(obs_all[:, :, 3 : 3 + n_comp], stats_all[:, 4], dt, same_ext)

    # Empirical variational ball gaps (min across all 4 channels AND closed-loops-only)
    chans_loop = [("O_plq", r_plq), ("O_rad", r_rad), ("W_2x2", r_w2)]
    chans_all = chans_loop + [("O_diam", r_dm)]

    def min_rate(ch_list, key):
        best_nm, best_v, best_se = None, float("inf"), float("nan")
        for nm, r in ch_list:
            v = r[key]
            if not math.isnan(v) and v < best_v:
                best_nm, best_v, best_se = nm, v, r[key + "_se"]
        return best_nm, best_v, best_se

    min_all_nm, lam_star_exp, lam_star_exp_se = min_rate(chans_all, "lam_exp")
    min_loop_nm, lam_loop_exp, lam_loop_exp_se = min_rate(chans_loop, "lam_exp")
    _, lam_star_int, lam_star_int_se = min_rate(chans_all, "lam_int")

    R2_over_b = (R * R) / b
    elapsed = time.time() - t0
    rec = {
        "group": GRP_NAMES[grp],
        "R": R,
        "geom": geom,
        "ext_mode": EXT_NAMES[ext_mode],
        "b": b,
        "shell_T": shell_T,
        "h_ball": float(h_ball),
        "h_shell": float(h_shell) if shell_T > 0.0 else None,
        "stride": int(stride),
        "dt": float(dt),
        "T_chain": float(n_samples * dt),
        "n_chains": int(n_chains),
        "same_exterior": same_ext,
        "ball_acc": float(np.mean(stats_all[:, 0])),
        "ball_acc_min": float(np.min(stats_all[:, 0])),
        "shell_acc": float(np.mean(stats_all[:, 9])),
        "ball_alice_frac": float(np.mean(stats_all[:, 5])),
        "shell_W_all": float(np.mean(stats_all[:, 6])),
        "shell_W_all_se": float(np.std(stats_all[:, 6], ddof=1) / math.sqrt(n_chains)),
        "shell_W_12": float(np.mean(stats_all[:, 7])),
        "shell_W_12_se": float(np.std(stats_all[:, 7], ddof=1) / math.sqrt(n_chains)),
        "shell_alice_frac": float(np.mean(stats_all[:, 8])),
        "O_plq": r_plq,
        "O_rad": r_rad,
        "W_2x2": r_w2,
        "O_diam": r_dm,
        "lam_star_exp": lam_star_exp,
        "lam_star_exp_se": lam_star_exp_se,
        "lam_star_channel": min_all_nm,
        "R2_lam_star_over_b": lam_star_exp * R2_over_b,
        "R2_lam_star_over_b_se": lam_star_exp_se * R2_over_b if not math.isnan(lam_star_exp_se) else float("nan"),
        "lam_loop_exp": lam_loop_exp,
        "lam_loop_exp_se": lam_loop_exp_se,
        "lam_loop_channel": min_loop_nm,
        "R2_lam_loop_over_b": lam_loop_exp * R2_over_b,
        "lam_star_int": lam_star_int,
        "R2_lam_int_over_b": lam_star_int * R2_over_b,
        "elapsed_s": elapsed,
    }
    sh_str = f" T_sh={shell_T:4.2f} W12={rec['shell_W_12']:+.3f} shAl={rec['shell_alice_frac']:.3f}" if (shell_T > 0.0 or ext_mode in (2, 3)) else ""
    print(
        f"  [{GRP_NAMES[grp]:9s} R={R:.1f} {EXT_NAMES[ext_mode]:5s} b={b:.2f}{sh_str}] "
        f"acc={100*rec['ball_acc']:5.2f}% | "
        f"plq={r_plq['lam_exp']:5.2f} rad={r_rad['lam_exp']:5.2f} W22={r_w2['lam_exp']:5.2f} diam={r_dm['lam_exp']:5.2f} | "
        f"lam*={lam_star_exp:5.2f}({min_all_nm}) R2*lam*/b={rec['R2_lam_star_over_b']:6.2f} "
        f"[loop:{rec['R2_lam_loop_over_b']:6.2f}] ({elapsed:.1f}s)",
        flush=True,
    )
    return rec


def save_checkpoint(data: dict):
    tmp = OUT_JSON.with_suffix(".json.tmp")
    tmp.write_text(json.dumps(data, indent=2) + "\n")
    os.replace(tmp, OUT_JSON)


def main():
    t0 = time.time()
    results = {
        "wave": 38,
        "experiment": "Direct 12-Core Exact Reversible MALA Test of OpenAI #72 WILSON_BALL_GAP",
        "ball_geometry": {str(k): v for k, v in BALL_GEOM.items()},
        "ST1": None,
        "exp_A1_flat": [],
        "exp_A2_therm": [],
        "exp_A3_frust": [],
        "exp_B1_shell_heal": [],
        "exp_B2_o2_alice_shell_trap": [],
    }

    results["ST1"] = run_self_tests()
    save_checkpoint(results)

    sd = 381000
    T_map = {1.6: 32.0, 2.1: 28.0, 2.6: 22.0, 3.1: 16.0}

    # =========================================================================
    # EXP A1: FLAT EXTERIOR (U_ext = I) at b=2.30 (all 3 groups, R=1.6..3.1) + b=4.00 check
    # =========================================================================
    print("=" * 80)
    print("EXP A1: FLAT EXTERIOR (U_ext = I) — EXACT KT-1 DIRICHLET BENCHMARK VS SU(2)")
    print("=" * 80)
    for R in [1.6, 2.1, 2.6, 3.1]:
        for grp in [0, 1, 2]:
            sd += 100000
            results["exp_A1_flat"].append(run_ball_point(grp, R, 0, 2.30, T_map[R], 12, sd))
        save_checkpoint(results)
    print("\n--- Exp A1 Weak-Coupling Check (b = 4.00, Flat Exterior) ---")
    for R in [1.6, 2.1, 2.6]:
        for grp in [0, 1]:
            sd += 100000
            results["exp_A1_flat"].append(run_ball_point(grp, R, 0, 4.00, T_map[R] * 0.8, 12, sd))
        save_checkpoint(results)

    # =========================================================================
    # EXP A2: THERMALIZED TYPICAL EXTERIORS (12 independent U_ext ~ mu_b, b=2.30)
    # =========================================================================
    print("\n" + "=" * 80)
    print("EXP A2: THERMALIZED TYPICAL EXTERIORS (12 independent U_ext ~ mu_b, b=2.30)")
    print("=" * 80)
    for R in [1.6, 2.1, 2.6, 3.1]:
        for grp in [0, 1, 2]:
            sd += 100000
            results["exp_A2_therm"].append(run_ball_point(grp, R, 1, 2.30, T_map[R], 12, sd))
        save_checkpoint(results)

    # =========================================================================
    # EXP A3: ADVERSARIAL FRUSTRATED EXTERIOR (Route E W52: U_{(x,x+e1)} = (-1)^{x2} I, b=2.30)
    # =========================================================================
    print("\n" + "=" * 80)
    print("EXP A3: ADVERSARIAL FRUSTRATED EXTERIOR (U_{(x,x+e1)} = (-1)^{x2} I, b=2.30)")
    print("=" * 80)
    for R in [1.6, 2.1, 2.6, 3.1]:
        for grp in [0, 1, 2]:
            sd += 100000
            results["exp_A3_frust"].append(run_ball_point(grp, R, 2, 2.30, T_map[R], 12, sd))
        save_checkpoint(results)

    # =========================================================================
    # EXP B1: #72 SECTION 5 THIN-SHELL [R, R+1] HEALING P_{z,T} FROM U_ext^frust (b=2.30)
    # =========================================================================
    print("\n" + "=" * 80)
    print("EXP B1: #72 SECTION 5 THIN-SHELL [R, R+1] HEALING P_{z,T} FROM U_ext^frust (b=2.30)")
    print("=" * 80)
    print("--- R = 2.1 (|B_R|=416, |shell|=1432), T in {0, 0.1, 0.25, 0.5, 1.0, 2.0, 4.0} ---")
    for T_sh in [0.0, 0.1, 0.25, 0.5, 1.0, 2.0, 4.0]:
        for grp in [0, 1, 2]:
            sd += 100000
            results["exp_B1_shell_heal"].append(
                run_ball_point(grp, 2.1, 2, 2.30, 22.0, 12, sd, shell_T=T_sh)
            )
        save_checkpoint(results)

    print("\n--- R = 2.6 (|B_R|=920, |shell|=2344), T in {0, 0.25, 1.0, 4.0}, SU(2) vs U(1) ---")
    for T_sh in [0.0, 0.25, 1.0, 4.0]:
        for grp in [0, 1]:
            sd += 100000
            results["exp_B1_shell_heal"].append(
                run_ball_point(grp, 2.6, 2, 2.30, 18.0, 12, sd, shell_T=T_sh)
            )
        save_checkpoint(results)

    # =========================================================================
    # EXP B2: KT-2 TRUE O(2) ALICE-DOMAIN SHELL TRAP CONTROL (ext_mode=3, R=2.1, b=2.30)
    # =========================================================================
    print("\n" + "=" * 80)
    print("EXP B2: KT-2 TRUE O(2) ALICE-DOMAIN SHELL TRAP (s_e = x2%2 on e1-links, R=2.1, b=2.30)")
    print("=" * 80)
    for T_sh in [0.0, 0.5, 2.0, 4.0]:
        sd += 100000
        results["exp_B2_o2_alice_shell_trap"].append(
            run_ball_point(2, 2.1, 3, 2.30, 20.0, 12, sd, shell_T=T_sh)
        )
    save_checkpoint(results)

    results["total_elapsed_s"] = time.time() - t0
    save_checkpoint(results)
    print(f"\nALL WAVE 38 PART 2 RUNS COMPLETE IN {results['total_elapsed_s']:.1f}s -> {OUT_JSON}")


if __name__ == "__main__":
    main()
