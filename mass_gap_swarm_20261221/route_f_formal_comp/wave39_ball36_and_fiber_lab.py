#!/usr/bin/env python3
"""
Wave 39 Part 2:
  - Exp A: Direct 10^4 host R = 3.6 & R = 4.3 crossing of OpenAI #72's rigorous 36 b/R^2 threshold
           (SU(2) at b = 2.15, 2.30 vs KT-1 U(1) at b = 2.30, FLAT & THERM exteriors).
  - Exp B: Direct 4^4 -> 2^4 ape2(1/4) pinned fine-fiber conditional scalar gap lambda_fiber(U_coarse; b)
           supporting Route B Wave 22 Track Omega-1 (FLAT, THERM, FRUST; b = 2.30, 4.00; SU(2), U(1), TRUE O(2)).

Strictly confined to mass_gap_swarm_20261221/route_f_formal_comp/.
Run with:
  OPENBLAS_NUM_THREADS=1 OMP_NUM_THREADS=1 VECLIB_MAXIMUM_THREADS=1 \
    python3 -u wave39_ball36_and_fiber_lab.py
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
BALL_SO = HERE / "_wave38_ball_gap_mala_kernel.so"
FIBER_SO = HERE / "_wave39_fiber_mala_kernel.so"
OUT_JSON = HERE / "wave39_ball36_and_fiber_results.json"

c_dbl_p = ctypes.POINTER(ctypes.c_double)

# Load Wave 38 ball-gap kernel (reused cleanly for L_host = 10, R = 3.6 & 4.3!)
lib_ball = ctypes.CDLL(str(BALL_SO))
lib_ball.calibrate_ball_h.argtypes = [
    ctypes.c_int, ctypes.c_int, ctypes.c_double, ctypes.c_int, ctypes.c_int,
    ctypes.c_double, ctypes.c_double, ctypes.c_uint64, c_dbl_p,
]
lib_ball.calibrate_ball_h.restype = ctypes.c_double
lib_ball.run_ball_mala_chain.argtypes = [
    ctypes.c_int, ctypes.c_int, ctypes.c_double, ctypes.c_int, ctypes.c_double,
    ctypes.c_double, ctypes.c_double,
    ctypes.c_double, ctypes.c_int, ctypes.c_int, ctypes.c_int,
    ctypes.c_int, ctypes.c_int, ctypes.c_uint64,
    c_dbl_p, c_dbl_p,
]
lib_ball.run_ball_mala_chain.restype = None

# Load Wave 39 pinned-fiber kernel
lib_fib = ctypes.CDLL(str(FIBER_SO))
lib_fib.self_test_fiber_gradients.argtypes = [
    ctypes.c_double, ctypes.c_double, ctypes.c_uint64, c_dbl_p,
]
lib_fib.self_test_fiber_gradients.restype = None
lib_fib.calibrate_fiber_h.argtypes = [
    ctypes.c_int, ctypes.c_int, ctypes.c_double, ctypes.c_double,
    ctypes.c_double, ctypes.c_uint64, c_dbl_p,
]
lib_fib.calibrate_fiber_h.restype = ctypes.c_double
lib_fib.run_fiber_mala_chain.argtypes = [
    ctypes.c_int, ctypes.c_int, ctypes.c_double, ctypes.c_double, ctypes.c_double,
    ctypes.c_int, ctypes.c_int, ctypes.c_int, ctypes.c_uint64,
    c_dbl_p, c_dbl_p,
]
lib_fib.run_fiber_mala_chain.restype = None

GRP_NAMES = {0: "SU(2)", 1: "U(1)", 2: "TRUE_O(2)"}
EXT_NAMES = {0: "FLAT", 1: "THERM", 2: "FRUST"}

# Exact precomputed 10^4 host (center z=(5,5,5,5)) geometry & exact lattice Dirichlet benchmarks
BALL10_GEOM = {
    3.6: {
        "L_host": 10, "R": 3.6, "n_ball_links": 3264, "n_v_int": 521,
        "n_inc_plaq": 6456, "n_full_int_plaq": 3264, "diam_len": 8,
        "exact_u1_1ph_lam1_over_b": 0.62931, "exact_u1_R2_lam1_over_b": 8.156,
        "exact_scalar_dir_R2_lam1": 14.682,
    },
    4.3: {
        "L_host": 10, "R": 4.3, "n_ball_links": 6864, "n_v_int": 1273,
        "n_inc_plaq": 13128, "n_full_int_plaq": 7512, "diam_len": 8,
        "exact_u1_1ph_lam1_over_b": 0.54160, "exact_u1_R2_lam1_over_b": 10.014,
        "exact_scalar_dir_R2_lam1": 14.111,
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
    return -math.log(max(float(rho[1]), 1e-12)) / dt, float("nan"), "fallback_lag1"


def analyze_scalar_channel(chains_X: np.ndarray, chains_gn2: np.ndarray, dt: float, same_ext: bool) -> dict:
    n_c, n_s = chains_X.shape
    max_lag = min(n_s // 3, 2000)

    if same_ext:
        mu_all = float(np.mean(chains_X))
        C_mat = np.array([fft_autocorr(chains_X[c], mu_all, max_lag) for c in range(n_c)])
        var_all = float(np.mean((chains_X - mu_all) ** 2))
        R0_all = float(np.mean(chains_gn2)) / max(var_all, 1e-30)
        C_mean = np.mean(C_mat, axis=0)
        rho = C_mean / max(float(C_mean[0]), 1e-30)
        sum_C = np.sum(C_mat, axis=0)
        rho_jk = np.array([(sum_C - C_mat[c]) / max(float((sum_C - C_mat[c])[0]), 1e-30) for c in range(n_c)])
    else:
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
        R0_all = float(np.mean(R0_c))
        rho = np.mean(rho_mat, axis=0)
        sum_r = np.sum(rho_mat, axis=0)
        rho_jk = np.array([(sum_r - rho_mat[c]) / (n_c - 1.0) for c in range(n_c)])

    rho_se = np.sqrt((n_c - 1.0) / n_c * np.sum((rho_jk - np.mean(rho_jk, axis=0)) ** 2, axis=0))
    R0_dyn_1 = -math.log(max(float(rho[1]), 1e-12)) / dt

    tau_cum = 0.5 * dt
    kw = max_lag
    for k in range(1, max_lag + 1):
        if rho[k] <= 0.0:
            kw = k - 1; break
        tau_cum += dt * float(rho[k])
        if k * dt >= 6.0 * tau_cum and rho[k] < 2.0 * rho_se[k]:
            kw = k; break
    tau_int = float(dt * (0.5 + np.sum(rho[1 : kw + 1])))
    lam_int = 1.0 / max(tau_int, 1e-15)
    slow_tail = bool(kw == max_lag and rho[max_lag] > 0.10)
    lam_int_se = jackknife_se(np.array([
        1.0 / max(float(dt * (0.5 + np.sum(rho_jk[c, 1 : kw + 1]))), 1e-15) for c in range(n_c)
    ]))

    per_ext_min = None
    if same_ext:
        sum_g = float(np.sum(chains_gn2))
        R0_se = jackknife_se(np.array([
            ((sum_g - float(chains_gn2[c])) / (n_c - 1.0)) /
            max(float(np.var(chains_X[np.arange(n_c) != c])), 1e-30)
            for c in range(n_c)
        ]))
    else:
        R0_se = float(np.std(R0_c, ddof=1) / math.sqrt(n_c))
        per_li = []
        for c in range(n_c):
            tc = 0.5 * dt; kwc = max_lag
            for k in range(1, max_lag + 1):
                if rho_mat[c, k] <= 0.0: kwc = k - 1; break
                tc += dt * float(rho_mat[c, k])
                if k * dt >= 5.0 * tc: kwc = k; break
            per_li.append(1.0 / max(float(dt * (0.5 + np.sum(rho_mat[c, 1 : kwc + 1]))), 1e-15))
        per_ext_min = float(np.min(per_li))

    lam_exp, lam_exp_se, fit_note = fit_exp_rate(rho, rho_se, rho_jk, dt)
    return {
        "mean": float(np.mean(chains_X)), "var": var_all,
        "R0": R0_all, "R0_se": R0_se, "R0_dyn_1": R0_dyn_1,
        "tau_int": tau_int, "lam_int": lam_int, "lam_int_se": lam_int_se,
        "lam_exp": lam_exp, "lam_exp_se": lam_exp_se,
        "slow_tail": slow_tail, "fit_note": fit_note, "per_ext_min_li": per_ext_min,
    }


def analyze_vector_channel(chains_V: np.ndarray, chains_gn2: np.ndarray, dt: float, same_ext: bool) -> dict:
    n_c, n_s, n_comp = chains_V.shape
    max_lag = min(n_s // 3, 2000)

    if same_ext:
        mu_comp = np.mean(chains_V, axis=(0, 1))
        C_mat = np.empty((n_c, max_lag + 1), dtype=np.float64)
        for c in range(n_c):
            acc = np.zeros(max_lag + 1, dtype=np.float64)
            for j in range(n_comp): acc += fft_autocorr(chains_V[c, :, j], float(mu_comp[j]), max_lag)
            C_mat[c] = acc / n_comp
        var_all = float(np.mean((chains_V - mu_comp[None, None, :]) ** 2))
        R0_all = float(np.mean(chains_gn2)) / max(var_all, 1e-30)
        C_mean = np.mean(C_mat, axis=0)
        rho = C_mean / max(float(C_mean[0]), 1e-30)
        sum_C = np.sum(C_mat, axis=0)
        rho_jk = np.array([(sum_C - C_mat[c]) / max(float((sum_C - C_mat[c])[0]), 1e-30) for c in range(n_c)])
    else:
        rho_mat = np.empty((n_c, max_lag + 1), dtype=np.float64)
        var_c = np.empty(n_c, dtype=np.float64)
        R0_c = np.empty(n_c, dtype=np.float64)
        for c in range(n_c):
            acc = np.zeros(max_lag + 1, dtype=np.float64)
            for j in range(n_comp):
                acc += fft_autocorr(chains_V[c, :, j], float(np.mean(chains_V[c, :, j])), max_lag)
            acc /= n_comp
            var_c[c] = max(float(acc[0]), 1e-30)
            R0_c[c] = float(chains_gn2[c]) / var_c[c]
            rho_mat[c] = acc / var_c[c]
        var_all = float(np.mean(var_c))
        R0_all = float(np.mean(R0_c))
        rho = np.mean(rho_mat, axis=0)
        sum_r = np.sum(rho_mat, axis=0)
        rho_jk = np.array([(sum_r - rho_mat[c]) / (n_c - 1.0) for c in range(n_c)])

    rho_se = np.sqrt((n_c - 1.0) / n_c * np.sum((rho_jk - np.mean(rho_jk, axis=0)) ** 2, axis=0))
    R0_dyn_1 = -math.log(max(float(rho[1]), 1e-12)) / dt

    tau_cum = 0.5 * dt
    kw = max_lag
    for k in range(1, max_lag + 1):
        if rho[k] <= 0.0: kw = k - 1; break
        tau_cum += dt * float(rho[k])
        if k * dt >= 6.0 * tau_cum and rho[k] < 2.0 * rho_se[k]: kw = k; break
    tau_int = float(dt * (0.5 + np.sum(rho[1 : kw + 1])))
    lam_int = 1.0 / max(tau_int, 1e-15)
    slow_tail = bool(kw == max_lag and rho[max_lag] > 0.10)
    lam_int_se = jackknife_se(np.array([
        1.0 / max(float(dt * (0.5 + np.sum(rho_jk[c, 1 : kw + 1]))), 1e-15) for c in range(n_c)
    ]))

    per_ext_min = None
    if same_ext:
        sum_g = float(np.sum(chains_gn2))
        R0_se = jackknife_se(np.array([
            ((sum_g - float(chains_gn2[c])) / (n_c - 1.0)) /
            max(float(np.mean((chains_V[np.arange(n_c) != c] - np.mean(chains_V[np.arange(n_c) != c], axis=(0, 1))[None, None, :]) ** 2)), 1e-30)
            for c in range(n_c)
        ]))
    else:
        R0_se = float(np.std(R0_c, ddof=1) / math.sqrt(n_c))
        per_li = []
        for c in range(n_c):
            tc = 0.5 * dt; kwc = max_lag
            for k in range(1, max_lag + 1):
                if rho_mat[c, k] <= 0.0: kwc = k - 1; break
                tc += dt * float(rho_mat[c, k])
                if k * dt >= 5.0 * tc: kwc = k; break
            per_li.append(1.0 / max(float(dt * (0.5 + np.sum(rho_mat[c, 1 : kwc + 1]))), 1e-15))
        per_ext_min = float(np.min(per_li))

    lam_exp, lam_exp_se, fit_note = fit_exp_rate(rho, rho_se, rho_jk, dt)
    return {
        "var": var_all, "R0": R0_all, "R0_se": R0_se, "R0_dyn_1": R0_dyn_1,
        "tau_int": tau_int, "lam_int": lam_int, "lam_int_se": lam_int_se,
        "lam_exp": lam_exp, "lam_exp_se": lam_exp_se,
        "slow_tail": slow_tail, "fit_note": fit_note, "per_ext_min_li": per_ext_min,
    }


def run_self_tests() -> dict:
    print("=" * 80)
    print("RUNNING MANDATORY SELF-TEST SUITE ST1 (4^4->2^4 ape2(1/4) FIBER FD + RAYLEIGH)")
    print("=" * 80)
    errs = np.zeros(9, dtype=np.float64)
    lib_fib.self_test_fiber_gradients(2.30, 5.75, 390001, errs.ctypes.data_as(c_dbl_p))
    names = [
        "SU2_F_grad", "SU2_O_plq", "SU2_O_pin", "SU2_O_unp", "SU2_P_4D",
        "U1_F_grad", "U1_obs_max", "O2_F_grad", "O2_obs_max",
    ]
    st1a = {k: float(v) for k, v in zip(names, errs)}
    print("[ST1A] 4^4 -> 2^4 ape2(1/4) Fiber Gradient FD max errors:")
    for k, v in st1a.items():
        print(f"  {k:14s} = {v:.3e}")
        assert v < 1e-7, f"ST1A FAILED on {k}: {v}"

    # ST1B: Full 4^4 -> 2^4 SU(2) pinned-fiber short-time Rayleigh slope check (stride=1)
    n_c = 12
    h_test = 0.0002
    n_samp = 8000
    obs_all = np.empty((n_c, n_samp, 7), dtype=np.float64)
    stats_all = np.empty((n_c, 6), dtype=np.float64)

    def _w(c):
        lib_fib.run_fiber_mala_chain(
            0, 0, 2.30, 5.75, h_test, 3000, n_samp, 1, 390500 + 7919 * c,
            obs_all[c].ctypes.data_as(c_dbl_p), stats_all[c].ctypes.data_as(c_dbl_p),
        )

    with ThreadPoolExecutor(max_workers=12) as ex:
        list(ex.map(_w, range(n_c)))

    acc = float(np.mean(stats_all[:, 0]))
    r_plq = analyze_scalar_channel(obs_all[:, :, 0], stats_all[:, 1], h_test, True)
    r_pin = analyze_scalar_channel(obs_all[:, :, 1], stats_all[:, 2], h_test, True)
    r_unp = analyze_scalar_channel(obs_all[:, :, 2], stats_all[:, 3], h_test, True)
    r_p4 = analyze_vector_channel(obs_all[:, :, 3:7], stats_all[:, 4], h_test, True)
    st1b = {"acc_rate": acc}
    print(f"[ST1B] 4^4->2^4 SU(2) Pinned Fiber FLAT b=2.30 k=5.75: acc={100*acc:.3f}%")
    for lbl, r in [("O_plq", r_plq), ("O_pin", r_pin), ("O_unp", r_unp), ("P_4D", r_p4)]:
        rel = abs(r["R0_dyn_1"] - r["R0"]) / r["R0"]
        st1b[lbl] = {"R0": r["R0"], "R0_dyn_1": r["R0_dyn_1"], "rel_err": rel}
        print(f"       {lbl:6s}: R0={r['R0']:7.4f}, R0_dyn={r['R0_dyn_1']:7.4f} (rel={100*rel:.3f}%)")
        assert rel < 0.02, f"ST1B Rayleigh mismatch on {lbl}: {rel}"
    assert acc > 0.992, f"ST1B low acceptance: {acc}"
    print("[ST1] ALL PINNED-FIBER SELF-TESTS PASSED 100%!\n")
    return {"ST1A_grad_fd": st1a, "ST1B_fiber_rayleigh": st1b, "ALL_PASS": True}


def run_exp_a_point(grp: int, R: float, ext_mode: int, b: float, T_chain: float, sd: int) -> dict:
    t0 = time.time()
    geom = BALL10_GEOM[R]
    nB = geom["n_ball_links"]
    h_init = 0.0085 / ((nB ** 0.35) * (1.0 + 0.6 * b))
    if grp != 0:
        h_init *= 1.35
    acc_cal = ctypes.c_double(0.0)
    h_ball = lib_ball.calibrate_ball_h(
        grp, 10, R, 0, ext_mode, b, h_init, sd + 1, ctypes.byref(acc_cal)
    )
    target_dt = 0.008
    stride = max(1, int(round(target_dt / h_ball)))
    dt = stride * h_ball
    n_samples = max(1200, int(round(T_chain / dt)))
    n_burn = max(600, int(round(1.0 / h_ball)))
    n_host = 160 if ext_mode == 1 else 0
    n_metro = 150
    n_c = 12

    obs_all = np.empty((n_c, n_samples, 15), dtype=np.float64)
    stats_all = np.empty((n_c, 10), dtype=np.float64)

    def _w(c):
        lib_ball.run_ball_mala_chain(
            grp, 10, R, ext_mode, b, 0.0, 0.001, h_ball,
            n_host, n_metro, n_burn, n_samples, stride, sd + 1000 + 7919 * c,
            obs_all[c].ctypes.data_as(c_dbl_p), stats_all[c].ctypes.data_as(c_dbl_p),
        )

    with ThreadPoolExecutor(max_workers=12) as ex:
        list(ex.map(_w, range(n_c)))

    same_ext = (ext_mode == 0)
    n_comp = 12 if grp == 0 else 4
    r_plq = analyze_scalar_channel(obs_all[:, :, 0], stats_all[:, 1], dt, same_ext)
    r_rad = analyze_scalar_channel(obs_all[:, :, 1], stats_all[:, 2], dt, same_ext)
    r_w2 = analyze_scalar_channel(obs_all[:, :, 2], stats_all[:, 3], dt, same_ext)
    r_dm = analyze_vector_channel(obs_all[:, :, 3 : 3 + n_comp], stats_all[:, 4], dt, same_ext)

    chans = [("O_plq", r_plq), ("O_rad", r_rad), ("W_2x2", r_w2), ("O_diam", r_dm)]
    best_nm, best_v, best_se = min(
        ((nm, r["lam_exp"], r["lam_exp_se"]) for nm, r in chans if not math.isnan(r["lam_exp"])),
        key=lambda t: t[1],
    )
    loop_nm, loop_v, loop_se = min(
        ((nm, r["lam_exp"], r["lam_exp_se"]) for nm, r in chans[:3] if not math.isnan(r["lam_exp"])),
        key=lambda t: t[1],
    )
    R2_over_b = (R * R) / b
    rec = {
        "group": GRP_NAMES[grp], "L_host": 10, "R": R, "geom": geom,
        "ext_mode": EXT_NAMES[ext_mode], "b": b,
        "h_ball": float(h_ball), "dt": float(dt), "T_chain": float(n_samples * dt),
        "ball_acc": float(np.mean(stats_all[:, 0])),
        "ball_acc_min": float(np.min(stats_all[:, 0])),
        "O_plq": r_plq, "O_rad": r_rad, "W_2x2": r_w2, "O_diam": r_dm,
        "lam_star_exp": best_v, "lam_star_exp_se": best_se, "lam_star_channel": best_nm,
        "R2_lam_star_over_b": best_v * R2_over_b,
        "R2_lam_star_over_b_se": best_se * R2_over_b if not math.isnan(best_se) else float("nan"),
        "lam_loop_exp": loop_v, "lam_loop_exp_se": loop_se, "lam_loop_channel": loop_nm,
        "R2_lam_loop_over_b": loop_v * R2_over_b,
        "R2_lam_diam_over_b": r_dm["lam_exp"] * R2_over_b,
        "R2_lam_diam_over_b_se": r_dm["lam_exp_se"] * R2_over_b if not math.isnan(r_dm["lam_exp_se"]) else float("nan"),
        "clears_36": bool(best_v * R2_over_b > 36.0),
        "elapsed_s": time.time() - t0,
    }
    tag = ">>> CLEARS 36! <<<" if rec["clears_36"] else ""
    print(
        f"  [10^4 {GRP_NAMES[grp]:5s} R={R:.1f} {EXT_NAMES[ext_mode]:5s} b={b:.2f}] "
        f"acc={100*rec['ball_acc']:5.2f}% | plq={r_plq['lam_exp']:5.2f}±{r_plq['lam_exp_se']:.2f} "
        f"rad={r_rad['lam_exp']:5.2f} diam={r_dm['lam_exp']:5.2f}±{r_dm['lam_exp_se']:.2f} | "
        f"lam*={best_v:5.2f}±{best_se:.2f}({best_nm}) R2*lam*/b={rec['R2_lam_star_over_b']:6.2f}±{rec['R2_lam_star_over_b_se']:.2f} "
        f"[diam:{rec['R2_lam_diam_over_b']:6.2f}] ({rec['elapsed_s']:.1f}s) {tag}",
        flush=True,
    )
    return rec


def run_exp_b_point(grp: int, coarse_mode: int, b: float, T_chain: float, sd: int) -> dict:
    t0 = time.time()
    kappa = max(2.5 * b, 3.5)
    h_init = 0.004 / (1.0 + 0.5 * b + 0.15 * kappa)
    if grp != 0:
        h_init *= 1.35
    acc_cal = ctypes.c_double(0.0)
    h = lib_fib.calibrate_fiber_h(grp, coarse_mode, b, kappa, h_init, sd + 1, ctypes.byref(acc_cal))

    target_dt = 0.005 if b <= 2.5 else 0.003
    stride = max(1, int(round(target_dt / h)))
    dt = stride * h
    n_samples = max(2000, int(round(T_chain / dt)))
    T_burn = 4.0 if coarse_mode == 2 else 2.0
    n_burn = max(1500, int(round(T_burn / h)))
    n_c = 12

    obs_all = np.empty((n_c, n_samples, 7), dtype=np.float64)
    stats_all = np.empty((n_c, 6), dtype=np.float64)

    def _w(c):
        lib_fib.run_fiber_mala_chain(
            grp, coarse_mode, b, kappa, h, n_burn, n_samples, stride, sd + 1000 + 7919 * c,
            obs_all[c].ctypes.data_as(c_dbl_p), stats_all[c].ctypes.data_as(c_dbl_p),
        )

    with ThreadPoolExecutor(max_workers=12) as ex:
        list(ex.map(_w, range(n_c)))

    same_ext = (coarse_mode in (0, 2))
    r_plq = analyze_scalar_channel(obs_all[:, :, 0], stats_all[:, 1], dt, same_ext)
    r_pin = analyze_scalar_channel(obs_all[:, :, 1], stats_all[:, 2], dt, same_ext)
    r_unp = analyze_scalar_channel(obs_all[:, :, 2], stats_all[:, 3], dt, same_ext)
    r_p4 = analyze_vector_channel(obs_all[:, :, 3:7], stats_all[:, 4], dt, same_ext)

    chans = [("O_plq", r_plq), ("O_pin", r_pin), ("O_unp", r_unp), ("P_4D", r_p4)]
    best_nm, best_v, best_se = min(
        ((nm, r["lam_exp"], r["lam_exp_se"]) for nm, r in chans if not math.isnan(r["lam_exp"])),
        key=lambda t: t[1],
    )
    _, best_li, best_li_se = min(
        ((nm, r["lam_int"], r["lam_int_se"]) for nm, r in chans if not math.isnan(r["lam_int"])),
        key=lambda t: t[1],
    )
    rec = {
        "group": GRP_NAMES[grp], "coarse_mode": EXT_NAMES[coarse_mode],
        "b": b, "kappa": kappa, "h": float(h), "dt": float(dt),
        "T_chain": float(n_samples * dt), "n_chains": n_c,
        "acc": float(np.mean(stats_all[:, 0])), "acc_min": float(np.min(stats_all[:, 0])),
        "alice_frac": float(np.mean(stats_all[:, 5])),
        "mean_plq": r_plq["mean"], "mean_pin": r_pin["mean"],
        "O_plq": r_plq, "O_pin": r_pin, "O_unp": r_unp, "P_4D": r_p4,
        "lam_fiber_exp": best_v, "lam_fiber_exp_se": best_se, "lam_fiber_channel": best_nm,
        "lam_fiber_over_b": best_v / b,
        "lam_fiber_over_b_se": best_se / b if not math.isnan(best_se) else float("nan"),
        "lam_fiber_int": best_li, "lam_fiber_int_over_b": best_li / b,
        "elapsed_s": time.time() - t0,
    }
    print(
        f"  [FIBER {GRP_NAMES[grp]:9s} {EXT_NAMES[coarse_mode]:5s} b={b:.2f} k={kappa:4.2f}] "
        f"acc={100*rec['acc']:5.2f}% pin={rec['mean_pin']:+.3f} plq={rec['mean_plq']:+.3f} | "
        f"plq={r_plq['lam_exp']:5.2f} pin={r_pin['lam_exp']:5.2f} unp={r_unp['lam_exp']:5.2f} P4D={r_p4['lam_exp']:5.2f} | "
        f"lam_f={best_v:5.2f}±{best_se:.2f}({best_nm}) lam_f/b={rec['lam_fiber_over_b']:5.2f}±{rec['lam_fiber_over_b_se']:.2f} "
        f"({rec['elapsed_s']:.1f}s)",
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
        "wave": 39,
        "experiment": "Direct 10^4 R=3.6,4.3 Crossing of #72 36 b/R^2 Threshold + 4^4->2^4 ape2(1/4) Pinned Fine-Fiber Gap",
        "ball10_geometry": {str(k): v for k, v in BALL10_GEOM.items()},
        "ST1": None,
        "exp_A_ball36": [],
        "exp_B_pinned_fiber": [],
    }

    results["ST1"] = run_self_tests()
    save_checkpoint(results)

    sd = 391000

    # =========================================================================
    # EXP B FIRST (SUPER FAST ~60s!) — 4^4 -> 2^4 ape2(1/4) Pinned Fine-Fiber Gap
    # =========================================================================
    print("=" * 80)
    print("EXP B: 4^4 -> 2^4 ape2(1/4) PINNED FINE-FIBER SCALAR GAP (b=2.30 & 4.00)")
    print("=" * 80)
    for b in [2.30, 4.00]:
        T_ch = 22.0 if b <= 2.5 else 14.0
        for cmode in [0, 1, 2]:
            for grp in [0, 1, 2]:
                sd += 100000
                results["exp_B_pinned_fiber"].append(run_exp_b_point(grp, cmode, b, T_ch, sd))
            save_checkpoint(results)

    # =========================================================================
    # EXP A: DIRECT 10^4 HOST R = 3.6 & R = 4.3 CROSSING OF #72 36 b/R^2 THRESHOLD!
    # =========================================================================
    print("\n" + "=" * 80)
    print("EXP A: 10^4 HOST R = 3.6 & R = 4.3 — DIRECT CROSSING OF #72 36 b/R^2 THRESHOLD")
    print("=" * 80)
    for R, T_ch in [(3.6, 14.0), (4.3, 10.0)]:
        print(f"\n--- 10^4 Host Box R = {R:.1f} (|B_R|={BALL10_GEOM[R]['n_ball_links']}, exact U(1) R2*lam1/b={BALL10_GEOM[R]['exact_u1_R2_lam1_over_b']:.3f}) ---", flush=True)
        for ext_mode in [0, 1]:
            for grp, b in [(0, 2.15), (0, 2.30), (1, 2.30)]:
                sd += 100000
                results["exp_A_ball36"].append(run_exp_a_point(grp, R, ext_mode, b, T_ch, sd))
            save_checkpoint(results)

    results["total_elapsed_s"] = time.time() - t0
    save_checkpoint(results)
    print(f"\nALL WAVE 39 PART 2 RUNS COMPLETE IN {results['total_elapsed_s']:.1f}s -> {OUT_JSON}")


if __name__ == "__main__":
    main()
