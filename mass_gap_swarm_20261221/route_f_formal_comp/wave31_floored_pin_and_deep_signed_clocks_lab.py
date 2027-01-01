#!/usr/bin/env python3
"""
wave31_floored_pin_and_deep_signed_clocks_lab.py

Wave 31 12-Core Pillar-4 C-MC Lab (100% TRUE O(2) with ordered starts + det-line tracking):
  - Part 0 (4/4 Mandatory Exact Self-Tests):
      ST1: Exact <1e-13 gauge covariance of forward `ape2(1/4)` blocking + exact gauge invariance
           & R_u parity (+1,+1,+1,-1) of all 4 blocked Signed-Clocks channels on SU(2) & TRUE O(2).
      ST2: Exact b_HK = 0, w_st = 0.25, kappa = 3.0 joint-Gibbs detailed-balance self-test on
           TRUE O(2) Villain (<P_U>=0, <alice>=0.500, alignments == exact I_1(3)/(I_0(3)+1)).
      ST3: Exact b_HK = 0, w_st = 0, kappa = 3.0 Bessel alignment on U(1) Villain (_wave26).
      ST4: Exact b_0 = 0 Haar null on 2x2x8x8 SU(2) in _wave30_signed_clocks_kernel.so.
  - Exp A (Verification of Floored-Pin Schedule `kappa_j = max(2.5 b_0, 3.0)` on ape2^3 `16^4 -> 2^4`):
      A1: Re-test the 3 Wave 30 leaking 4D U(1) Villain couplings b_HK in {0.75, 0.85, 1.00}
          at kappa = max(2.5 b_HK, 3.0) = 3.0 (+ diagnostic b_HK = 0.75 at kappa = 3.5).
      A2: Ordered TRUE 4D O(2) Villain (`init_mode=0`, tracking `trivDet` & `<alice_frac>`)
          at b_HK in {0.85, 1.00, 1.25, 1.50} with kappa = max(2.5 b_HK, 3.0).
  - Exp B (Deep-Crossover `WILSON_SIGNED_CLOCKS.md` + Forward `ape2(1/4, 2.5)` Blocked `L+` / `0++`):
      B1: 4D SU(2) Signed Clocks at b_0 in {2.40, 2.50} (r in {4, 6}) + ordered TRUE O(2)
          at b_0 = 2.40 (r in {4, 6}) + 1-loop AF scaling check across b_0 in {2.10, 2.30, 2.40, 2.50}.
      B2: Forward 1-step & 2-step `ape2(1/4, alpha=2.5)` blocked `0++`, `inv_adj`, `L+`, `Z_mmp`
          on fine 8^3 x 32 -> 4^3 x 16 -> 2^3 x 8 (SU(2) b_0 in {2.30, 2.50}, ordered TRUE O(2) b_0 = 2.30).

Strictly confined to /Users/thomasdifiore/unifiedtheory/mass_gap_swarm_20261221/route_f_formal_comp/.
"""

import ctypes
import json
import math
import os
import time
from concurrent.futures import ThreadPoolExecutor

import numpy as np
from scipy.special import iv as bessel_iv

BASE_DIR = os.path.dirname(os.path.abspath(__file__))
LIB_W31 = ctypes.CDLL(os.path.join(BASE_DIR, "_wave31_o2_villain_and_blocked_sc_kernel.so"))
LIB_HK  = ctypes.CDLL(os.path.join(BASE_DIR, "_wave26_hk_ape2_kernel.so"))
LIB_SC  = ctypes.CDLL(os.path.join(BASE_DIR, "_wave30_signed_clocks_kernel.so"))

c_dbl_p = ctypes.POINTER(ctypes.c_double)

# --- Wave 31 kernel signatures ---
LIB_W31.run_o2_villain_b0_joint_test.argtypes = [
    ctypes.c_int, ctypes.c_double, ctypes.c_double,
    ctypes.c_int, ctypes.c_int, ctypes.c_uint64, c_dbl_p,
]
LIB_W31.run_o2_villain_b0_joint_test.restype = None

LIB_W31.run_o2_villain_ape2_3step_ward_chain.argtypes = [
    ctypes.c_int, ctypes.c_double, ctypes.c_double,
    ctypes.c_double, ctypes.c_double, ctypes.c_double,
    c_dbl_p, ctypes.c_int,
    ctypes.c_int, ctypes.c_int, ctypes.c_int, ctypes.c_uint64,
    c_dbl_p, c_dbl_p, c_dbl_p, c_dbl_p,
]
LIB_W31.run_o2_villain_ape2_3step_ward_chain.restype = None

LIB_W31.test_wave31_blocked_gauge_cov.argtypes = [
    ctypes.c_int, ctypes.c_uint64, c_dbl_p,
]
LIB_W31.test_wave31_blocked_gauge_cov.restype = None

LIB_W31.run_ape2_blocked_signed_clocks_chain.argtypes = [
    ctypes.c_int, ctypes.c_int, ctypes.c_double, ctypes.c_double, ctypes.c_double,
    ctypes.c_int, ctypes.c_int, ctypes.c_int, ctypes.c_uint64,
    c_dbl_p, c_dbl_p, c_dbl_p, c_dbl_p, c_dbl_p, c_dbl_p, c_dbl_p, c_dbl_p,
]
LIB_W31.run_ape2_blocked_signed_clocks_chain.restype = None

# --- Wave 26 HK kernel signature ---
LIB_HK.run_hk_ape2_3step_ward_chain.argtypes = [
    ctypes.c_int, ctypes.c_int, ctypes.c_int,
    ctypes.c_double, ctypes.c_double, ctypes.c_double, ctypes.c_double, ctypes.c_double,
    ctypes.c_int, ctypes.c_int, ctypes.c_int,
    ctypes.c_uint64, c_dbl_p, c_dbl_p,
]
LIB_HK.run_hk_ape2_3step_ward_chain.restype = None

# --- Wave 30 Signed Clocks kernel signature ---
LIB_SC.run_signed_clocks_chain.argtypes = [
    ctypes.c_int, ctypes.c_int, ctypes.c_int, ctypes.c_double,
    ctypes.c_int, ctypes.c_int, ctypes.c_int, ctypes.c_uint64,
    c_dbl_p, c_dbl_p, c_dbl_p,
]
LIB_SC.run_signed_clocks_chain.restype = None

N_WORKERS = 12
SC_CH_NAMES = [
    "inv_0pp_sm3", "inv_adj_sm3", "Lp_line_sm3", "Lp_adj_sm3",
    "Z_0mp_3d_sm3", "Z_0mp_FF_sm2", "Z_mmp_sm3", "Z_pmm_sm3",
]
BLK_CH_NAMES = ["inv_0pp", "inv_adj", "Lp_adj", "Z_mmp"]


def log(msg):
    print(msg, flush=True)


# =====================================================================================
# Helpers: Distances, Weighted Score-Ward, Cosh Effective Mass
# =====================================================================================
def coarse_idx(Lc, x0, x1, x2, x3):
    return ((x0 * Lc + x1) * Lc + x2) * Lc + x3


DIST_CACHE = {}


def get_dists(Lc):
    if Lc in DIST_CACHE:
        return DIST_CACHE[Lc]
    Nc = 4 * (Lc ** 4)
    d_site = np.zeros(Nc, dtype=np.int32)
    d_ep = np.zeros(Nc, dtype=np.int32)
    u0, u1 = (0, 0, 0, 0), (1 % Lc, 0, 0, 0)
    for y0 in range(Lc):
        for y1 in range(Lc):
            for y2 in range(Lc):
                for y3 in range(Lc):
                    Y = (y0, y1, y2, y3)
                    idY = coarse_idx(Lc, y0, y1, y2, y3)
                    ds = sum(min(c, Lc - c) for c in Y)
                    for nu in range(4):
                        f = 4 * idY + nu
                        d_site[f] = ds
                        Yp = list(Y); Yp[nu] = (Yp[nu] + 1) % Lc; Yp = tuple(Yp)
                        best = 999
                        for u in (u0, u1):
                            for v in (Y, Yp):
                                dist = sum(min((u[a] - v[a]) % Lc, (v[a] - u[a]) % Lc) for a in range(4))
                                if dist < best:
                                    best = dist
                        d_ep[f] = best
    DIST_CACHE[Lc] = (d_site, d_ep)
    return DIST_CACHE[Lc]


def analyze_ward_weighted(Lc, bg_mode, h_all, rows, n_train, extra_dict=None):
    n_ch = len(h_all)
    n_test = n_ch - n_train
    h_mean = float(h_all.mean())
    h_se = float(h_all.std(ddof=1) / math.sqrt(n_ch))

    f_ax = 4 * coarse_idx(Lc, 1 % Lc, 0, 0, 0) + 0
    j_all = rows[:, f_ax]
    j_mean = float(j_all.mean())
    w3_chains = 2.0 * np.abs(j_all) + 3.0 * np.abs(h_all - j_all)
    w3_mean = float(2.0 * abs(j_mean) + 3.0 * abs(h_mean - j_mean))
    w3_se = float(w3_chains.std(ddof=1) / math.sqrt(n_ch))

    train_mean = rows[:n_train, 1:].mean(axis=0)
    signs = np.where(train_mean >= 0.0, 1.0, -1.0)
    test_rows = rows[n_train:, 1:]
    d_site, d_ep = get_dists(Lc)
    ds_off, de_off = d_site[1:], d_ep[1:]

    w_site, w_ep = {}, {}
    for mval in (0.0, 0.25, 0.50):
        vals_s = test_rows @ (np.exp(mval * ds_off) * signs)
        w_site[f"m_{mval:.2f}"] = float(vals_s.mean())
        w_site[f"m_{mval:.2f}_se"] = float(vals_s.std(ddof=1) / math.sqrt(n_test))
        vals_e = test_rows @ (np.exp(mval * de_off) * signs)
        w_ep[f"m_{mval:.2f}"] = float(vals_e.mean())
        w_ep[f"m_{mval:.2f}_se"] = float(vals_e.std(ddof=1) / math.sqrt(n_test))

    out = {
        "Lc": Lc, "bg_mode": "V_flip" if bg_mode == 1 else "V_I",
        "h": h_mean, "h_se": h_se, "3h": 3.0 * h_mean, "3h_se": 3.0 * h_se,
        "ward_L3": w3_mean, "ward_L3_se": w3_se,
        "S_held_site": w_site, "S_held_ep": w_ep,
    }
    if bg_mode == 1:
        out["a_Flip"] = -h_mean
        out["a_Flip_se"] = h_se
    if extra_dict:
        out.update(extra_dict)
    return out


def solve_cosh_meff(ratio, Lt, dt):
    if not np.isfinite(ratio) or ratio <= 1.0:
        return 0.0
    a = 0.5 * Lt - dt
    b = a - 1.0
    if b < 0.0:
        return float("nan")
    lo, hi = 0.0, 15.0
    for _ in range(70):
        mid = 0.5 * (lo + hi)
        val = math.exp(mid * (a - b)) * (1.0 + math.exp(-2.0 * mid * a)) / (1.0 + math.exp(-2.0 * mid * b))
        if val < ratio:
            lo = mid
        else:
            hi = mid
    return 0.5 * (lo + hi)


def analyze_sc_8ch(r, means_arr, corrs_arr, diags_arr):
    n_ch = means_arr.shape[0]
    Lt = 4 * r
    scale_fn = math.sqrt(r) * ((1.0 + math.log(r)) ** (-1.25))
    ch_out = {}
    for c in range(8):
        sub_mean = (c < 2)
        is_rt_odd = (c == 5)
        m_full = means_arr[:, c].mean()
        C_full = corrs_arr[:, c, :].mean(axis=0) - (m_full * m_full if sub_mean else 0.0)
        C_jk = np.zeros((n_ch, 2 * r + 1), dtype=np.float64)
        for i in range(n_ch):
            m_i = (means_arr[:, c].sum() - means_arr[i, c]) / (n_ch - 1)
            c_i = (corrs_arr[:, c, :].sum(axis=0) - corrs_arr[i, c, :]) / (n_ch - 1)
            C_jk[i, :] = c_i - (m_i * m_i if sub_mean else 0.0)
        C_se = np.sqrt((n_ch - 1.0) / n_ch * np.sum((C_jk - C_jk.mean(axis=0)) ** 2, axis=0))

        meffs = {}
        dt_list = (1, 2, 3) if is_rt_odd else (0, 1, 2, 3)
        for dt in dt_list:
            if dt + 1 > 2 * r:
                continue
            sgn = -1.0 if (is_rt_odd and C_full[dt] < 0.0 and C_full[dt + 1] < 0.0) else 1.0
            c0, c1 = sgn * C_full[dt], sgn * C_full[dt + 1]
            snr1 = c1 / max(1e-18, C_se[dt + 1])
            if c0 > 0.0 and c1 > 0.0 and c0 > c1 and snr1 > 1.8:
                g_full = solve_cosh_meff(c0 / c1, Lt, dt)
                g_jks, ok_jk = [], True
                for i in range(n_ch):
                    j0, j1 = sgn * C_jk[i, dt], sgn * C_jk[i, dt + 1]
                    if j0 > 0.0 and j1 > 0.0:
                        g_jks.append(solve_cosh_meff(j0 / j1, Lt, dt))
                    else:
                        ok_jk = False
                        break
                if ok_jk:
                    gj = np.array(g_jks)
                    g_se = float(math.sqrt((n_ch - 1.0) / n_ch * np.sum((gj - gj.mean()) ** 2)))
                    meffs[f"dt_{dt}_{dt+1}"] = {
                        "gamma": float(g_full), "se": g_se,
                        "G_r": float(r * g_full), "G_r_se": float(r * g_se),
                        "S_klein": float(scale_fn * g_full), "S_klein_se": float(scale_fn * g_se),
                        "snr_t1": float(snr1), "sign_used": int(sgn),
                    }
        ch_out[SC_CH_NAMES[c]] = {
            "mean": float(m_full),
            "C_0_to_4": [float(x) for x in C_full[:min(5, len(C_full))]],
            "C_se_0_to_4": [float(x) for x in C_se[:min(5, len(C_se))]],
            "meffs": meffs,
        }
    return {
        "r": r, "Lt": Lt,
        "avg_plaq": float(diags_arr[:, 0].mean()),
        "avg_plaq_se": float(diags_arr[:, 0].std(ddof=1) / math.sqrt(n_ch)),
        "o2_triv_sector_frac": float(diags_arr[:, 5].mean()),
        "o2_det_lines": [float(diags_arr[:, 1 + j].mean()) for j in range(4)],
        "channels": ch_out,
    }


def analyze_blk_4ch(Ls, Lt, means_arr, corrs_arr):
    n_ch = means_arr.shape[0]
    half = Lt // 2 + 1
    out = {}
    for c in range(4):
        sub_mean = (c < 2)
        m_full = means_arr[:, c].mean()
        C_full = corrs_arr[:, c, :].mean(axis=0) - (m_full * m_full if sub_mean else 0.0)
        C_jk = np.zeros((n_ch, half), dtype=np.float64)
        for i in range(n_ch):
            m_i = (means_arr[:, c].sum() - means_arr[i, c]) / (n_ch - 1)
            c_i = (corrs_arr[:, c, :].sum(axis=0) - corrs_arr[i, c, :]) / (n_ch - 1)
            C_jk[i, :] = c_i - (m_i * m_i if sub_mean else 0.0)
        C_se = np.sqrt((n_ch - 1.0) / n_ch * np.sum((C_jk - C_jk.mean(axis=0)) ** 2, axis=0))

        meffs = {}
        for dt in range(min(4, half - 1)):
            c0, c1 = C_full[dt], C_full[dt + 1]
            snr1 = c1 / max(1e-18, C_se[dt + 1])
            if c0 > 0.0 and c1 > 0.0 and c0 > c1 and snr1 > 1.8:
                g_full = solve_cosh_meff(c0 / c1, Lt, dt)
                g_jks, ok_jk = [], True
                for i in range(n_ch):
                    j0, j1 = C_jk[i, dt], C_jk[i, dt + 1]
                    if j0 > 0.0 and j1 > 0.0:
                        g_jks.append(solve_cosh_meff(j0 / j1, Lt, dt))
                    else:
                        ok_jk = False
                        break
                if ok_jk:
                    gj = np.array(g_jks)
                    g_se = float(math.sqrt((n_ch - 1.0) / n_ch * np.sum((gj - gj.mean()) ** 2)))
                    meffs[f"dt_{dt}_{dt+1}"] = {
                        "gamma": float(g_full), "se": g_se,
                        "G_Ls": float(Ls * g_full), "G_Ls_se": float(Ls * g_se),
                        "snr_t1": float(snr1),
                    }
        out[BLK_CH_NAMES[c]] = {
            "mean": float(m_full),
            "C_0_to_4": [float(x) for x in C_full[:min(5, half)]],
            "C_se_0_to_4": [float(x) for x in C_se[:min(5, half)]],
            "meffs": meffs,
        }
    return out


# =====================================================================================
# Runners
# =====================================================================================
def run_u1_vil_ape2_3step(pool, b_hk, kappa, bg_mode, n_ch, n_tr, n_th, n_m, n_sk, seed):
    L3 = 2
    N3 = 4 * (L3 ** 4)
    def worker(ci):
        diag = np.zeros(10, dtype=np.float64)
        row = np.zeros(N3, dtype=np.float64)
        LIB_HK.run_hk_ape2_3step_ward_chain(
            1, L3, bg_mode, float(b_hk), float(kappa), float(kappa), float(kappa), 0.25,
            n_th, n_m, n_sk, ctypes.c_uint64((seed + 1000811 * (ci + 1)) & 0xFFFFFFFFFFFFFFFF),
            diag.ctypes.data_as(c_dbl_p), row.ctypes.data_as(c_dbl_p),
        )
        return diag, row
    res = list(pool.map(worker, range(n_ch)))
    diags = np.array([x[0] for x in res])
    rows  = np.array([x[1] for x in res])
    extra = {}
    for idx, name in [(2, "plaq_U"), (3, "plaq_V1"), (4, "plaq_V2"),
                      (5, "align_V1_B1"), (6, "align_V2_B2"), (7, "acc_U"), (8, "acc_V1"), (9, "acc_V2")]:
        extra[name] = float(diags[:, idx].mean())
        extra[name + "_se"] = float(diags[:, idx].std(ddof=1) / math.sqrt(n_ch))
    out = analyze_ward_weighted(L3, bg_mode, diags[:, 0], rows, n_tr, extra)
    out.update({"group": "U(1)_Vil", "b_hk": b_hk, "kappa": kappa})
    return out


def run_o2_vil_ape2_3step(pool, b_hk, kappa, bg_mode, init_mode, n_ch, n_tr, n_th, n_m, n_sk, seed):
    L3 = 2
    Nc = 4 * (L3 ** 4)  # 64
    V3_sgn = np.ones(Nc, dtype=np.float64)
    if bg_mode == 1:
        V3_sgn[0] = -1.0

    # Precompute L3=2 translation shift table for V_I averaging over all 16 mu=0 links
    shift_tab = np.zeros((16, Nc), dtype=np.int32)
    for x0 in range(2):
        for x1 in range(2):
            for x2 in range(2):
                for x3 in range(2):
                    X = coarse_idx(2, x0, x1, x2, x3)
                    for y0 in range(2):
                        for y1 in range(2):
                            for y2 in range(2):
                                for y3 in range(2):
                                    Y = coarse_idx(2, y0, y1, y2, y3)
                                    dX = coarse_idx(2, (y0 - x0) % 2, (y1 - x1) % 2, (y2 - x2) % 2, (y3 - x3) % 2)
                                    for nu in range(4):
                                        shift_tab[X, 4 * dX + nu] = 4 * Y + nu

    def worker(ci):
        b3_dot = np.zeros(Nc, dtype=np.float64)
        g_e    = np.zeros(Nc, dtype=np.float64)
        gg_ef  = np.zeros(Nc * Nc, dtype=np.float64)
        diag   = np.zeros(14, dtype=np.float64)
        LIB_W31.run_o2_villain_ape2_3step_ward_chain(
            L3, float(b_hk), 0.25, float(kappa), float(kappa), float(kappa),
            V3_sgn.ctypes.data_as(c_dbl_p), init_mode,
            n_th, n_m, n_sk, ctypes.c_uint64((seed + 1000837 * (ci + 1)) & 0xFFFFFFFFFFFFFFFF),
            b3_dot.ctypes.data_as(c_dbl_p), g_e.ctypes.data_as(c_dbl_p),
            gg_ef.ctypes.data_as(c_dbl_p), diag.ctypes.data_as(c_dbl_p),
        )
        gg = gg_ef.reshape((Nc, Nc))
        cov = gg - np.outer(g_e, g_e)
        if bg_mode == 0:
            h_e = kappa * b3_dot - np.diag(cov)
            h_val = float(h_e.mean())
            row = np.zeros(Nc, dtype=np.float64)
            for X in range(16):
                e = 4 * X + 0
                row += cov[e, shift_tab[X]]
            row /= 16.0
        else:
            h_val = float(kappa * b3_dot[0] - cov[0, 0])
            row = cov[0, :].copy()
        return h_val, row, diag

    res = list(pool.map(worker, range(n_ch)))
    h_all = np.array([x[0] for x in res])
    rows  = np.array([x[1] for x in res])
    diags = np.array([x[2] for x in res])
    extra = {}
    for idx, name in [(0, "plaq_U"), (1, "alice_U"), (2, "plaq_V1"), (3, "plaq_V2"),
                      (4, "align_V1_B1"), (5, "align_V2_B2"),
                      (6, "acc_U"), (7, "acc_V1"), (8, "acc_V2"), (13, "o2_triv_sector_frac")]:
        extra[name] = float(diags[:, idx].mean())
        extra[name + "_se"] = float(diags[:, idx].std(ddof=1) / math.sqrt(n_ch))
    extra["o2_det_lines"] = [float(diags[:, 9 + mu].mean()) for mu in range(4)]
    out = analyze_ward_weighted(L3, bg_mode, h_all, rows, n_tr, extra)
    out.update({"group": "O(2)_Vil", "b_hk": b_hk, "kappa": kappa, "init_mode": init_mode})
    return out


def run_sc_point(pool, gid, r, b0, n_ch, n_th, n_m, n_sk, seed):
    half = 2 * r + 1
    def worker(ci):
        means = np.zeros(8, dtype=np.float64)
        corrs = np.zeros((8, half), dtype=np.float64)
        diag  = np.zeros(6, dtype=np.float64)
        LIB_SC.run_signed_clocks_chain(
            gid, r, 0, float(b0), n_th, n_m, n_sk,
            ctypes.c_uint64((seed + 1000853 * (ci + 1)) & 0xFFFFFFFFFFFFFFFF),
            means.ctypes.data_as(c_dbl_p), corrs.ctypes.data_as(c_dbl_p), diag.ctypes.data_as(c_dbl_p),
        )
        return means, corrs, diag
    res = list(pool.map(worker, range(n_ch)))
    return analyze_sc_8ch(
        r, np.array([x[0] for x in res]), np.array([x[1] for x in res]), np.array([x[2] for x in res])
    )


def run_blocked_sc_point(pool, gid, L0, b0, alpha, n_ch, n_th, n_m, n_sk, seed):
    L1, L2 = L0 // 2, L0 // 4
    Lt0, Lt1, Lt2 = 4 * L0, 4 * L1, 4 * L2
    h0, h1, h2 = Lt0 // 2 + 1, Lt1 // 2 + 1, Lt2 // 2 + 1
    kappa = alpha * b0
    def worker(ci):
        plaqs = np.zeros(5, dtype=np.float64)
        means = np.zeros((5, 4), dtype=np.float64)
        c0    = np.zeros((4, h0), dtype=np.float64)
        c1s   = np.zeros((4, h1), dtype=np.float64)
        c1h   = np.zeros((4, h1), dtype=np.float64)
        c2s   = np.zeros((4, h2), dtype=np.float64)
        c2h   = np.zeros((4, h2), dtype=np.float64)
        extra = np.zeros(6, dtype=np.float64)
        LIB_W31.run_ape2_blocked_signed_clocks_chain(
            gid, L0, float(b0), 0.25, float(kappa), n_th, n_m, n_sk,
            ctypes.c_uint64((seed + 1000877 * (ci + 1)) & 0xFFFFFFFFFFFFFFFF),
            plaqs.ctypes.data_as(c_dbl_p), means.ctypes.data_as(c_dbl_p),
            c0.ctypes.data_as(c_dbl_p), c1s.ctypes.data_as(c_dbl_p), c1h.ctypes.data_as(c_dbl_p),
            c2s.ctypes.data_as(c_dbl_p), c2h.ctypes.data_as(c_dbl_p), extra.ctypes.data_as(c_dbl_p),
        )
        return plaqs, means, c0, c1s, c1h, c2s, c2h, extra

    res = list(pool.map(worker, range(n_ch)))
    plaqs = np.array([x[0] for x in res])
    means = np.array([x[1] for x in res])
    extra = np.array([x[7] for x in res])
    return {
        "group": "SU(2)" if gid == 0 else "O(2)",
        "L0": L0, "b0": b0, "alpha": alpha, "kappa": kappa,
        "plaqs": {
            "fine_U":      {"mean": float(plaqs[:, 0].mean()), "se": float(plaqs[:, 0].std(ddof=1) / math.sqrt(n_ch))},
            "step1_V1":    {"mean": float(plaqs[:, 1].mean()), "se": float(plaqs[:, 1].std(ddof=1) / math.sqrt(n_ch))},
            "step1_B1":    {"mean": float(plaqs[:, 2].mean()), "se": float(plaqs[:, 2].std(ddof=1) / math.sqrt(n_ch))},
            "step2_V2":    {"mean": float(plaqs[:, 3].mean()), "se": float(plaqs[:, 3].std(ddof=1) / math.sqrt(n_ch))},
            "step2_B2":    {"mean": float(plaqs[:, 4].mean()), "se": float(plaqs[:, 4].std(ddof=1) / math.sqrt(n_ch))},
        },
        "align_1": float(extra[:, 0].mean()),
        "align_2": float(extra[:, 1].mean()),
        "o2_triv_sector_frac": float(extra[:, 5].mean()),
        "levels": {
            "fine_8x32":      analyze_blk_4ch(L0, Lt0, means[:, 0, :], np.array([x[2] for x in res])),
            "step1_soft_4x16": analyze_blk_4ch(L1, Lt1, means[:, 1, :], np.array([x[3] for x in res])),
            "step1_hard_4x16": analyze_blk_4ch(L1, Lt1, means[:, 2, :], np.array([x[4] for x in res])),
            "step2_soft_2x8":  analyze_blk_4ch(L2, Lt2, means[:, 3, :], np.array([x[5] for x in res])),
            "step2_hard_2x8":  analyze_blk_4ch(L2, Lt2, means[:, 4, :], np.array([x[6] for x in res])),
        },
    }


def main():
    t_start = time.time()
    out_all = {
        "self_tests": {},
        "expA1_u1_villain_floored_pin": {},
        "expA2_o2_villain_floored_pin": {},
        "expB1_deep_signed_clocks": {},
        "expB1_af_scaling_check": {},
        "expB2_ape2_blocked_signed_clocks": {},
    }

    with ThreadPoolExecutor(max_workers=N_WORKERS) as pool:
        # =====================================================================
        # PART 0: 4/4 MANDATORY EXACT SELF-TESTS
        # =====================================================================
        log("=" * 108)
        log("WAVE 31 PART 0 — 4 MANDATORY EXACT SELF-TESTS (4/4 MUST PASS)")
        log("=" * 108)
        t0 = time.time()

        # ST1: Gauge covariance + op gauge invariance + R_u parity on SU(2) & TRUE O(2)
        st1 = {}
        for gid, gname in [(0, "SU(2)"), (1, "O(2)")]:
            errs = np.zeros(3, dtype=np.float64)
            LIB_W31.test_wave31_blocked_gauge_cov(gid, ctypes.c_uint64(3101 + gid), errs.ctypes.data_as(c_dbl_p))
            ok = bool(np.all(errs < 1e-12))
            st1[gname] = {"cov": float(errs[0]), "ops_gi": float(errs[1]), "Ru_par": float(errs[2]), "pass": ok}
            log(f"  [ST1 blocked cov/gi/par {gname:5s}] cov={errs[0]:.2e}, gi={errs[1]:.2e}, Ru={errs[2]:.2e} -> {'PASS' if ok else 'FAIL'}")
            assert ok, f"ST1 FAILED for {gname}: {errs}"
        out_all["self_tests"]["ST1_blocked_cov_and_parities"] = st1

        # ST2: Exact b_HK=0, w_st=0.25, kappa=3.0 joint-Gibbs DB test on TRUE O(2) Villain (8^4 -> 1^4)
        def st2_worker(ci):
            r = np.zeros(6, dtype=np.float64)
            LIB_W31.run_o2_villain_b0_joint_test(1, 0.25, 3.0, 40, 120, ctypes.c_uint64(3120 + ci), r.ctypes.data_as(c_dbl_p))
            return r
        r2 = np.array(list(pool.map(st2_worker, range(12))))
        ex_o2_al = float(bessel_iv(1, 3.0) / (bessel_iv(0, 3.0) + 1.0))
        p_m, p_se = r2[:, 0].mean(), r2[:, 0].std(ddof=1) / math.sqrt(12)
        a_m, a_se = r2[:, 1].mean(), r2[:, 1].std(ddof=1) / math.sqrt(12)
        al1_m, al1_se = r2[:, 2].mean(), r2[:, 2].std(ddof=1) / math.sqrt(12)
        al2_m, al2_se = r2[:, 3].mean(), r2[:, 3].std(ddof=1) / math.sqrt(12)
        al3_m, al3_se = r2[:, 4].mean(), r2[:, 4].std(ddof=1) / math.sqrt(12)
        z_p   = abs(p_m) / max(1e-12, p_se)
        z_a   = abs(a_m - 0.5) / max(1e-12, a_se)
        z_al1 = abs(al1_m - ex_o2_al) / max(1e-12, al1_se)
        z_al2 = abs(al2_m - ex_o2_al) / max(1e-12, al2_se)
        z_al3 = abs(al3_m - ex_o2_al) / max(1e-12, al3_se)
        ok2 = bool(max(z_p, z_a, z_al1, z_al2, z_al3) < 4.0)
        out_all["self_tests"]["ST2_o2_villain_b0_joint_db"] = {
            "P_U": float(p_m), "z_P": float(z_p),
            "alice_U": float(a_m), "z_alice": float(z_a),
            "exact_align": ex_o2_al,
            "al1": float(al1_m), "z_al1": float(z_al1),
            "al2": float(al2_m), "z_al2": float(z_al2),
            "al3": float(al3_m), "z_al3": float(z_al3),
            "acc_U": float(r2[:, 5].mean()), "pass": ok2,
        }
        log(f"  [ST2 O(2)_Vil b=0 joint DB] <P>={p_m:+.4f}(z={z_p:.1f}), alice={a_m:.4f}(z={z_a:.1f}), "
            f"al={al1_m:.4f}/{al2_m:.4f}/{al3_m:.4f} vs {ex_o2_al:.4f} (max z={max(z_al1,z_al2,z_al3):.1f}), acc={r2[:,5].mean():.3f} -> {'PASS' if ok2 else 'FAIL'}")
        assert ok2, "ST2 FAILED"

        # ST3: Exact b_HK=0, w_st=0, kappa=3.0 U(1) Villain alignment
        def st3_worker(ci):
            d = np.zeros(10, dtype=np.float64); rw = np.zeros(64, dtype=np.float64)
            LIB_HK.run_hk_ape2_3step_ward_chain(1, 2, 0, 0.0, 3.0, 3.0, 3.0, 0.0, 20, 60, 1, ctypes.c_uint64(3140 + ci), d.ctypes.data_as(c_dbl_p), rw.ctypes.data_as(c_dbl_p))
            return d
        r3 = np.array(list(pool.map(st3_worker, range(12))))
        ex_u1_al = float(bessel_iv(1, 3.0) / bessel_iv(0, 3.0))
        u_al1, u_al1_se = r3[:, 5].mean(), r3[:, 5].std(ddof=1) / math.sqrt(12)
        u_al2, u_al2_se = r3[:, 6].mean(), r3[:, 6].std(ddof=1) / math.sqrt(12)
        z_u1 = abs(u_al1 - ex_u1_al) / max(1e-12, u_al1_se)
        z_u2 = abs(u_al2 - ex_u1_al) / max(1e-12, u_al2_se)
        ok3 = bool(z_u1 < 4.0 and z_u2 < 4.0 and abs(r3[:, 7].mean() - 1.0) < 1e-9)
        out_all["self_tests"]["ST3_u1_villain_b0_kappa3"] = {
            "al1": float(u_al1), "al2": float(u_al2), "exact": ex_u1_al, "z1": float(z_u1), "z2": float(z_u2), "pass": ok3,
        }
        log(f"  [ST3 U(1)_Vil b=0 k=3] al1={u_al1:.4f}(z={z_u1:.1f}), al2={u_al2:.4f}(z={z_u2:.1f}) vs {ex_u1_al:.4f} -> {'PASS' if ok3 else 'FAIL'}")
        assert ok3, "ST3 FAILED"

        # ST4: Exact b=0 Haar null in _wave30_signed_clocks_kernel.so
        def st4_worker(ci):
            m = np.zeros(8, dtype=np.float64); c = np.zeros((8, 5), dtype=np.float64); dg = np.zeros(6, dtype=np.float64)
            LIB_SC.run_signed_clocks_chain(0, 2, 0, 0.0, 20, 150, 1, ctypes.c_uint64(3160 + ci), m.ctypes.data_as(c_dbl_p), c.ctypes.data_as(c_dbl_p), dg.ctypes.data_as(c_dbl_p))
            return dg[0]
        r4 = np.array(list(pool.map(st4_worker, range(12))))
        z4 = abs(r4.mean()) / max(1e-12, r4.std(ddof=1) / math.sqrt(12))
        ok4 = bool(z4 < 4.0)
        out_all["self_tests"]["ST4_sc_b0_haar"] = {"P": float(r4.mean()), "z": float(z4), "pass": ok4}
        log(f"  [ST4 SC b=0 Haar SU(2)] <P>={r4.mean():+.5f} (z={z4:.1f}) -> {'PASS' if ok4 else 'FAIL'}")
        assert ok4, "ST4 FAILED"
        log(f"ALL 4/4 MANDATORY SELF-TESTS PASSED in {time.time() - t0:.1f}s!\n")

        # =====================================================================
        # EXP A1: 4D U(1) VILLAIN WITH FLOORED PIN `kappa = max(2.5 b_0, 3.0)` (+ 3.5 check at 0.75)
        # =====================================================================
        log("=" * 108)
        log("EXP A1: 4D U(1) VILLAIN FLOORED-PIN VERIFICATION (`ape2^3`, 16^4->2^4, kappa=max(2.5*b, 3.0))")
        log("=" * 108)
        ta1 = time.time()
        u1_runs = [
            ("b0.75_k3.0", 0.75, 3.0),
            ("b0.85_k3.0", 0.85, 3.0),
            ("b1.00_k3.0", 1.00, 3.0),
            ("b0.75_k3.5", 0.75, 3.5),
        ]
        out_path = os.path.join(BASE_DIR, "wave31_floored_pin_and_deep_signed_clocks_results.json")
        def save_ckpt():
            out_all["total_wall_sec"] = float(time.time() - t_start)
            with open(out_path, "w") as fp:
                json.dump(out_all, fp, indent=2)

        for idx, (tag, b_hk, kap) in enumerate(u1_runs):
            ts = time.time()
            vi = run_u1_vil_ape2_3step(pool, b_hk, kap, 0, 12, 4, 30, 65, 2, 311000 + 200 * idx)
            vf = run_u1_vil_ape2_3step(pool, b_hk, kap, 1, 12, 4, 30, 65, 2, 311100 + 200 * idx)
            out_all["expA1_u1_villain_floored_pin"][tag] = {"V_I": vi, "V_flip": vf}
            log(f"  [U(1)_Vil {tag:10s}] ({time.time()-ts:5.1f}s) P:{vi['plaq_U']:.4f}->{vi['plaq_V1']:.4f}->{vi['plaq_V2']:.4f} | "
                f"3h={vi['3h']:.3f}±{vi['3h_se']:.3f} (vs 1.55), Sep(.50)={vi['S_held_ep']['m_0.50']:.2f}±{vi['S_held_ep']['m_0.50_se']:.2f} | "
                f"a_Flip={vf['a_Flip']:+.3f}±{vf['a_Flip_se']:.3f} (vs 0.79)")
            save_ckpt()
        log(f"Exp A1 finished in {time.time() - ta1:.1f}s!\n")

        # =====================================================================
        # EXP A2: ORDERED TRUE 4D O(2) VILLAIN WITH FLOORED PIN `kappa = max(2.5 b_0, 3.0)`
        # =====================================================================
        log("=" * 108)
        log("EXP A2: ORDERED TRUE 4D O(2) VILLAIN FLOORED-PIN (`ape2^3`, 16^4->2^4, kappa=max(2.5*b, 3.0))")
        log("=" * 108)
        ta2 = time.time()
        for idx, b_hk in enumerate([0.85, 1.00, 1.25, 1.50]):
            kap = max(2.5 * b_hk, 3.0)
            ts = time.time()
            vi = run_o2_vil_ape2_3step(pool, b_hk, kap, 0, 0, 12, 4, 30, 65, 2, 312000 + 200 * idx)
            vf = run_o2_vil_ape2_3step(pool, b_hk, kap, 1, 0, 12, 4, 30, 65, 2, 312100 + 200 * idx)
            out_all["expA2_o2_villain_floored_pin"][f"{b_hk:.2f}"] = {"V_I": vi, "V_flip": vf}
            log(f"  [O(2)_Vil b={b_hk:.2f} k={kap:.2f}] ({time.time()-ts:5.1f}s, trivDet={vi['o2_triv_sector_frac']:.2f}/{vf['o2_triv_sector_frac']:.2f}, alice={vi['alice_U']:.4f}) "
                f"P:{vi['plaq_U']:.4f}->{vi['plaq_V1']:.4f}->{vi['plaq_V2']:.4f} | "
                f"3h={vi['3h']:.3f}±{vi['3h_se']:.3f}, Sep(.50)={vi['S_held_ep']['m_0.50']:.2f}±{vi['S_held_ep']['m_0.50_se']:.2f} | "
                f"a_Flip={vf['a_Flip']:+.3f}±{vf['a_Flip_se']:.3f}")
            save_ckpt()
        log(f"Exp A2 finished in {time.time() - ta2:.1f}s!\n")

        # =====================================================================
        # EXP B1: DEEP-CROSSOVER `WILSON_SIGNED_CLOCKS.md` (SU(2) 2.40, 2.50 & TRUE O(2) 2.40)
        # =====================================================================
        log("=" * 108)
        log("EXP B1: DEEP-CROSSOVER `WILSON_SIGNED_CLOCKS.md` (r in {4, 6}, SU(2) b0=2.40,2.50 & TRUE O(2) b0=2.40)")
        log("=" * 108)
        tb1 = time.time()
        b1_jobs = [
            ("SU(2)_b2.40_r4", 0, 4, 2.40, 12, 300, 700, 2),
            ("SU(2)_b2.40_r6", 0, 6, 2.40, 12, 300, 450, 2),
            ("SU(2)_b2.50_r4", 0, 4, 2.50, 12, 350, 700, 2),
            ("SU(2)_b2.50_r6", 0, 6, 2.50, 12, 350, 450, 2),
            ("O(2)_b2.40_r4",  1, 4, 2.40, 12, 300, 600, 2),
            ("O(2)_b2.40_r6",  1, 6, 2.40, 12, 300, 400, 2),
        ]
        for idx, (tag, gid, r, b0, nch, nth, nm, nsk) in enumerate(b1_jobs):
            ts = time.time()
            res = run_sc_point(pool, gid, r, b0, nch, nth, nm, nsk, 313000 + 100 * idx)
            out_all["expB1_deep_signed_clocks"][tag] = res
            def fmt_ch(ch, order):
                ms = res["channels"][ch]["meffs"]
                for w in order:
                    if w in ms:
                        x = ms[w]
                        return f"{x['gamma']:.3f}±{x['se']:.3f}(G={x['G_r']:.2f},{w[3:]})"
                return "-"
            s_ia = fmt_ch("inv_adj_sm3",  ["dt_2_3", "dt_1_2", "dt_0_1"])
            s_0p = fmt_ch("inv_0pp_sm3",  ["dt_1_2", "dt_2_3", "dt_0_1"])
            s_lp = fmt_ch("Lp_adj_sm3",   ["dt_1_2", "dt_2_3", "dt_0_1"])
            s_ff = fmt_ch("Z_0mp_FF_sm2", ["dt_2_3", "dt_1_2", "dt_3_4"])
            s_3d = fmt_ch("Z_0mp_3d_sm3", ["dt_1_2", "dt_0_1"])
            s_zm = fmt_ch("Z_mmp_sm3",    ["dt_1_2", "dt_2_3", "dt_0_1"])
            triv_s = f" trivDet={res['o2_triv_sector_frac']:.2f}" if gid == 1 else ""
            log(f"  [{tag:15s}] ({time.time()-ts:5.1f}s{triv_s}) <P>={res['avg_plaq']:.5f} | "
                f"inv={s_ia} | 0++={s_0p} | L+={s_lp} | 0-+(FF)={s_ff} | 0-+(3d)={s_3d} | Z-={s_zm}")
            save_ckpt()

        # 1-loop AF scaling table across b0 in {2.10, 2.30, 2.40, 2.50} for r=6 SU(2)
        w30_path = os.path.join(BASE_DIR, "wave30_hk_ape2_25_and_signed_clocks_results.json")
        if os.path.exists(w30_path):
            w30 = json.load(open(w30_path))
            af_slope = 3.0 * (math.pi ** 2) / 11.0  # 2.69171
            af_rows = {}
            for b0, src in [
                (2.10, w30["expB_signed_clocks"]["b_2.10"]["SU(2)"]["r_6"]),
                (2.30, w30["expB_signed_clocks"]["b_2.30"]["SU(2)"]["r_6"]),
                (2.40, out_all["expB1_deep_signed_clocks"]["SU(2)_b2.40_r6"]),
                (2.50, out_all["expB1_deep_signed_clocks"]["SU(2)_b2.50_r6"]),
            ]:
                m0p = src["channels"]["inv_0pp_sm3"]["meffs"].get("dt_1_2") or src["channels"]["inv_0pp_sm3"]["meffs"].get("dt_2_3")
                m0m = src["channels"]["Z_0mp_FF_sm2"]["meffs"].get("dt_1_2") or src["channels"]["Z_0mp_FF_sm2"]["meffs"].get("dt_2_3")
                mz  = src["channels"]["Z_mmp_sm3"]["meffs"].get("dt_1_2") or src["channels"]["Z_mmp_sm3"]["meffs"].get("dt_0_1")
                af_factor = math.exp(-af_slope * (b0 - 2.30))
                af_rows[f"{b0:.2f}"] = {
                    "af_rel_to_2.30": af_factor,
                    "m_0pp": m0p["gamma"] if m0p else None, "se_0pp": m0p["se"] if m0p else None,
                    "m_0mp_FF": m0m["gamma"] if m0m else None, "se_0mp_FF": m0m["se"] if m0m else None,
                    "m_Zmmp": mz["gamma"] if mz else None, "se_Zmmp": mz["se"] if mz else None,
                }
            out_all["expB1_af_scaling_check"] = {"af_slope_3pi2_11": af_slope, "r6_su2": af_rows}
            log(f"  >>> 1-Loop AF Scaling (r=6 SU(2), exp(-3pi^2/11*(b-2.30))): {json.dumps(af_rows)}")
        log(f"Exp B1 finished in {time.time() - tb1:.1f}s!\n")

        # =====================================================================
        # EXP B2: FORWARD 1-STEP & 2-STEP `ape2(1/4, 2.5)` BLOCKED `WILSON_SIGNED_CLOCKS`
        #         Fine 8^3 x 32 -> 4^3 x 16 -> 2^3 x 8 (SU(2) b0=2.30, 2.50 & TRUE O(2) b0=2.30)
        # =====================================================================
        log("=" * 108)
        log("EXP B2: FORWARD 1-STEP & 2-STEP `ape2(1/4, 2.5)` BLOCKED TUBE GAPS (8^3x32 -> 4^3x16 -> 2^3x8)")
        log("=" * 108)
        tb2 = time.time()
        b2_jobs = [
            ("SU(2)_b2.30", 0, 2.30, 12, 250, 450, 2),
            ("SU(2)_b2.50", 0, 2.50, 12, 300, 450, 2),
            ("O(2)_b2.30",  1, 2.30, 12, 250, 400, 2),
        ]
        for idx, (tag, gid, b0, nch, nth, nm, nsk) in enumerate(b2_jobs):
            ts = time.time()
            res = run_blocked_sc_point(pool, gid, 8, b0, 2.5, nch, nth, nm, nsk, 314000 + 100 * idx)
            out_all["expB2_ape2_blocked_signed_clocks"][tag] = res
            pl = res["plaqs"]
            log(f"  [{tag:12s}] ({time.time()-ts:5.1f}s, al1={res['align_1']:.4f}, al2={res['align_2']:.4f}, trivDet={res['o2_triv_sector_frac']:.2f})")
            log(f"    Plaq cascade: Fine={pl['fine_U']['mean']:.4f} | Step1 soft={pl['step1_V1']['mean']:.4f} (hard={pl['step1_B1']['mean']:.4f}) | Step2 soft={pl['step2_V2']['mean']:.4f} (hard={pl['step2_B2']['mean']:.4f})")
            for lvl_name, lvl_d in res["levels"].items():
                parts = []
                for ch in BLK_CH_NAMES:
                    ms = lvl_d[ch]["meffs"]
                    pick = ms.get("dt_1_2") or ms.get("dt_2_3") or ms.get("dt_0_1")
                    if pick:
                        parts.append(f"{ch}={pick['gamma']:.3f}±{pick['se']:.3f}(G={pick['G_Ls']:.2f})")
                    else:
                        parts.append(f"{ch}=-")
                log(f"    {lvl_name:16s}: " + " | ".join(parts))
            save_ckpt()
        log(f"Exp B2 finished in {time.time() - tb2:.1f}s!\n")

    save_ckpt()
    log(f"Saved full Wave 31 Pillar-4 results to {out_path} (total wall time: {out_all['total_wall_sec']:.1f}s)")


if __name__ == "__main__":
    main()
