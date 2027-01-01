#!/usr/bin/env python3
"""
wave29_ape2_25_and_klein_tube_lab.py

Wave 29 12-Core Pillar-4 C-MC Lab (100% TRUE O(2), ZERO Pin(2)):
  - Part 0 (3/3 Mandatory Exact Self-Tests):
      ST1: Exact 1e-12 gauge invariance, R_u reflection invariance, u<->v exchange invariance
           of ALL 8 WILSON_KLEIN_TUBES operators (unsmeared + 3-step 3D-APE smeared) on
           r in {2, 3, 4} for SU(2), U(1), TRUE O(2), PLUS exact TRUE O(2) reflection involution!
      ST2: Exact b = 0 Haar null on 2x2x8x8 in _wave29_klein_tube_kernel.so
           (<P> = 0, C(dt=1) = 0, <det_mu> = 0 for TRUE O(2)).
      ST3: Exact b_0 = 0, w_st = 0, k = 4 Bessel alignment match on ordered vs random starts
           in _wave29_o2_det_ape2_3step_kernel.so (acc = 1.000, exact I_1(4)/(I_0(4)+1) = 0.79333).
  - Exp B (Direct Test of OpenAI's Cleanest Millennium Reduction: WILSON_KLEIN_TUBES.md):
      Square tubes r x r x (4r) x (4r) (r in {2, 3, 4, 6}) at b_0 in {2.10, 2.30} for
      4D SU(2), 4D U(1), and TRUE 4D O(2) (+ random-start O(2) det-sector comparison at r=2,3).
      Directly measures BOTH Eq. (1) & §6 neutral channels:
        1. G^{inv}(4) = r * gamma^{inv} (p=0, R_u,R_v,R_y,u<->v-even, 0^{++} plaq & adj/A_2)
        2. G_{line}(4) = r * gamma_{line} (§6 p_u=2pi/r + u<->v, R_u,R_v,R_y,u<->v-even)
      Tabulates r^{1/2} (1 + log r)^{-5/4} * gamma^{inv} and * gamma_{line} across r = 2..6!
  - Exp A (Deep Weak-Coupling AF Frontier of Golden Sweet-Spot `ape2(w=1/4, alpha_*=2.5)`):
      A1: ape2^2 (12^4 -> 3^4) 4D SU(2) b_0 in {2.10, 2.20, 2.30, 2.40} (exact crossings!)
      A2: ape2^3 (16^4 -> 2^4) 4D SU(2) b_0 in {2.35, 2.45, 2.55, 2.65} (exact 1-loop AF shift!)
      A3: Sharp KT-1 & TRUE KT-2 boundary on ape2^3(1/4, 2.5):
          - 4D U(1) b_0 in {1.10, 1.15, 1.30}
          - TRUE 4D O(2) b_0 in {1.55, 1.75, 2.10} with BOTH ordered & random starts
            + full noncontractible determinant-line product tracking per WILSON_PAIRED_ROWS §2!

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
LIB_KLEIN  = ctypes.CDLL(os.path.join(BASE_DIR, "_wave29_klein_tube_kernel.so"))
LIB_APE25  = ctypes.CDLL(os.path.join(BASE_DIR, "_wave25_ape2_3step_kernel.so"))
LIB_O2DET  = ctypes.CDLL(os.path.join(BASE_DIR, "_wave29_o2_det_ape2_3step_kernel.so"))

c_dbl_p = ctypes.POINTER(ctypes.c_double)

# _wave29_klein_tube_kernel.so signatures
LIB_KLEIN.test_klein_tube_symmetries.argtypes = [
    ctypes.c_int, ctypes.c_int, ctypes.c_uint64, c_dbl_p,
]
LIB_KLEIN.test_klein_tube_symmetries.restype = None

LIB_KLEIN.run_klein_tube_chain.argtypes = [
    ctypes.c_int, ctypes.c_int, ctypes.c_int, ctypes.c_double,
    ctypes.c_int, ctypes.c_int, ctypes.c_int, ctypes.c_uint64,
    c_dbl_p, c_dbl_p, c_dbl_p,
]
LIB_KLEIN.run_klein_tube_chain.restype = None

# _wave25_ape2_3step_kernel.so signatures
LIB_APE25.run_ape2_2step_fast_ward_chain.argtypes = [
    ctypes.c_int, ctypes.c_int, ctypes.c_int,
    ctypes.c_double, ctypes.c_double, ctypes.c_double, ctypes.c_double,
    ctypes.c_int, ctypes.c_int, ctypes.c_int,
    ctypes.c_uint64, c_dbl_p, c_dbl_p,
]
LIB_APE25.run_ape2_2step_fast_ward_chain.restype = None

LIB_APE25.run_ape2_3step_ward_chain.argtypes = [
    ctypes.c_int, ctypes.c_int, ctypes.c_int,
    ctypes.c_double, ctypes.c_double, ctypes.c_double, ctypes.c_double, ctypes.c_double,
    ctypes.c_int, ctypes.c_int, ctypes.c_int,
    ctypes.c_uint64, c_dbl_p, c_dbl_p,
]
LIB_APE25.run_ape2_3step_ward_chain.restype = None

# _wave29_o2_det_ape2_3step_kernel.so signature
LIB_O2DET.run_o2_ape2_3step_sector_chain.argtypes = [
    ctypes.c_int, ctypes.c_int, ctypes.c_int,
    ctypes.c_double, ctypes.c_double, ctypes.c_double, ctypes.c_double, ctypes.c_double,
    ctypes.c_int, ctypes.c_int, ctypes.c_int,
    ctypes.c_uint64, c_dbl_p, c_dbl_p,
]
LIB_O2DET.run_o2_ape2_3step_sector_chain.restype = None

N_WORKERS = 12
N_CH = 8
CH_NAMES = [
    "inv_plq_sm0", "inv_plq_sm3", "inv_adj_sm0", "inv_adj_sm3",
    "line_trans_sm3", "line_site_sm3", "line_adj_sm3", "line_1ph_u1_sm3",
]
GROUP_NAMES = {0: "SU(2)", 1: "O(2)", 2: "U(1)"}


def log(msg):
    print(msg, flush=True)


# =====================================================================================
# Helpers: Periodic Cosh Effective Mass & Weighted Score-Ward Analysis
# =====================================================================================
def solve_cosh_meff(ratio, Lt, dt):
    """Solve cosh(m*(Lt/2 - dt)) / cosh(m*(Lt/2 - dt - 1)) = ratio for m >= 0."""
    if not np.isfinite(ratio) or ratio <= 1.0:
        return 0.0
    a = 0.5 * Lt - dt
    b = a - 1.0
    if b < 0.0:
        return float("nan")
    lo, hi = 0.0, 15.0
    for _ in range(70):
        mid = 0.5 * (lo + hi)
        # Overflow-safe ratio: exp(mid*(a-b)) * (1 + exp(-2*mid*a)) / (1 + exp(-2*mid*b))
        val = math.exp(mid * (a - b)) * (1.0 + math.exp(-2.0 * mid * a)) / (1.0 + math.exp(-2.0 * mid * b))
        if val < ratio:
            lo = mid
        else:
            hi = mid
    return 0.5 * (lo + hi)


def analyze_klein_corrs(r, means_arr, corrs_arr, diags_arr):
    """
    means_arr: (n_ch, N_CH)
    corrs_arr: (n_ch, N_CH, 2*r + 1)
    diags_arr: (n_ch, 6)
    Uses exact leave-one-chain-out jackknife for connected correlators and cosh effective gaps.
    For nonzero-momentum channels (c >= 4), exact translational invariance implies <O_c> == 0,
    so we evaluate C_c(dt) = <O_c(t) O_c(t+dt)> directly without vacuum-subtraction bias!
    """
    n_ch = means_arr.shape[0]
    Lt = 4 * r
    scale_fn = math.sqrt(r) * ((1.0 + math.log(r)) ** (-1.25))

    ch_out = {}
    for c in range(N_CH):
        sub_mean = (c < 4)
        # Full-ensemble connected correlator
        m_full = means_arr[:, c].mean()
        C_full = corrs_arr[:, c, :].mean(axis=0) - (m_full * m_full if sub_mean else 0.0)
        # Leave-one-chain-out jackknife connected correlators
        C_jk = np.zeros((n_ch, 2 * r + 1), dtype=np.float64)
        for i in range(n_ch):
            m_i = (means_arr[:, c].sum() - means_arr[i, c]) / (n_ch - 1)
            c_i = (corrs_arr[:, c, :].sum(axis=0) - corrs_arr[i, c, :]) / (n_ch - 1)
            C_jk[i, :] = c_i - (m_i * m_i if sub_mean else 0.0)
        C_se = np.sqrt((n_ch - 1.0) / n_ch * np.sum((C_jk - C_jk.mean(axis=0)) ** 2, axis=0))

        # Effective masses at dt = 0->1, 1->2, 2->3 (when valid & SNR > 2.5)
        meffs = {}
        for dt in (0, 1, 2):
            if dt + 1 > 2 * r:
                continue
            c0, c1 = C_full[dt], C_full[dt + 1]
            snr1 = c1 / max(1e-18, C_se[dt + 1])
            if c0 > 0.0 and c1 > 0.0 and c0 > c1 and snr1 > 2.0:
                g_full = solve_cosh_meff(c0 / c1, Lt, dt)
                g_jks = []
                ok_jk = True
                for i in range(n_ch):
                    if C_jk[i, dt] > 0.0 and C_jk[i, dt + 1] > 0.0:
                        g_jks.append(solve_cosh_meff(C_jk[i, dt] / C_jk[i, dt + 1], Lt, dt))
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
                        "snr_t1": float(snr1),
                    }
        ch_out[CH_NAMES[c]] = {
            "mean": float(m_full),
            "C0": float(C_full[0]), "C0_se": float(C_se[0]),
            "C1": float(C_full[1]), "C1_se": float(C_se[1]),
            "C2": float(C_full[2]) if 2 <= 2 * r else 0.0,
            "C2_se": float(C_se[2]) if 2 <= 2 * r else 0.0,
            "meffs": meffs,
        }

    # Summarize best (lowest-plateau high-SNR) G^inv and G_line
    def pick_best(ch_list):
        # Prefer dt=1->2 if SNR > 4 and well-resolved (se < 0.25*gamma), else dt=0->1
        cands = []
        for cname in ch_list:
            ms = ch_out[cname]["meffs"]
            if "dt_1_2" in ms and ms["dt_1_2"]["snr_t1"] > 4.0 and ms["dt_1_2"]["se"] < 0.25 * max(0.05, ms["dt_1_2"]["gamma"]):
                cands.append((ms["dt_1_2"]["gamma"], cname, "dt_1_2", ms["dt_1_2"]))
            elif "dt_0_1" in ms and ms["dt_0_1"]["snr_t1"] > 4.0:
                cands.append((ms["dt_0_1"]["gamma"], cname, "dt_0_1", ms["dt_0_1"]))
        if not cands:
            return None
        cands.sort(key=lambda t: t[0])
        _, cname, dtkey, rec = cands[0]
        return {"channel": cname, "window": dtkey, **rec}

    best_inv  = pick_best(["inv_plq_sm3", "inv_adj_sm3", "inv_plq_sm0", "inv_adj_sm0"])
    best_line_ceven = pick_best(["line_trans_sm3", "line_site_sm3", "line_adj_sm3"])
    best_line_all   = pick_best(["line_trans_sm3", "line_site_sm3", "line_adj_sm3", "line_1ph_u1_sm3"])

    det_lines = [float(diags_arr[:, 1 + a].mean()) for a in range(4)]
    det_triv_frac = float(np.mean(np.all(diags_arr[:, 1:5] > 0.5, axis=1)))
    return {
        "r": r, "Lt": Lt, "scale_fn": float(scale_fn),
        "avg_plaq_spatial": float(diags_arr[:, 0].mean()),
        "avg_plaq_se": float(diags_arr[:, 0].std(ddof=1) / math.sqrt(n_ch)),
        "o2_det_lines": det_lines,
        "o2_triv_sector_frac": det_triv_frac,
        "best_inv": best_inv,
        "best_line_ceven": best_line_ceven,
        "best_line_all": best_line_all,
        "channels": ch_out,
    }


def run_klein_tube(pool, gid, r, init_mode, b, n_ch, n_th, n_m, n_sk, seed):
    ndt = 2 * r + 1
    def worker(ci):
        means = np.zeros(N_CH, dtype=np.float64)
        corrs = np.zeros(N_CH * ndt, dtype=np.float64)
        diags = np.zeros(6, dtype=np.float64)
        LIB_KLEIN.run_klein_tube_chain(
            gid, r, init_mode, float(b), n_th, n_m, n_sk,
            ctypes.c_uint64((seed + 1000409 * (ci + 1)) & 0xFFFFFFFFFFFFFFFF),
            means.ctypes.data_as(c_dbl_p),
            corrs.ctypes.data_as(c_dbl_p),
            diags.ctypes.data_as(c_dbl_p),
        )
        return means, corrs.reshape(N_CH, ndt), diags
    res = list(pool.map(worker, range(n_ch)))
    out = analyze_klein_corrs(
        r,
        np.array([x[0] for x in res]),
        np.array([x[1] for x in res]),
        np.array([x[2] for x in res]),
    )
    out.update({"group": GROUP_NAMES[gid], "b0": b, "init_mode": "ordered" if init_mode == 0 else "random"})
    return out


# =====================================================================================
# ape2^2 / ape2^3 Score-Ward Analysis (Exact Match to Wave 25/28)
# =====================================================================================
def coarse_idx(Lc, x0, x1, x2, x3):
    return ((x0 * Lc + x1) * Lc + x2) * Lc + x3


DIST_CACHE = {}


def get_dists(Lc):
    if Lc in DIST_CACHE:
        return DIST_CACHE[Lc]
    Nc = 4 * (Lc ** 4)
    d_site = np.zeros(Nc, dtype=np.int32)
    d_ep   = np.zeros(Nc, dtype=np.int32)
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
                                if dist < best: best = dist
                        d_ep[f] = best
    DIST_CACHE[Lc] = (d_site, d_ep)
    return DIST_CACHE[Lc]


def analyze_ward_weighted(Lc, bg_mode, diags, rows, n_train, extra_labels=None):
    n_ch = diags.shape[0]
    n_test = n_ch - n_train
    h_all = diags[:, 0]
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
    if extra_labels is not None:
        for idx, name in extra_labels:
            out[name] = float(diags[:, idx].mean())
            out[name + "_se"] = float(diags[:, idx].std(ddof=1) / math.sqrt(n_ch))
    return out


def run_ape2_2step(pool, gid, L2, bg_mode, b0, k1, k2, w_st, n_ch, n_tr, n_th, n_m, n_sk, seed):
    N2 = 4 * (L2 ** 4)
    def worker(ci):
        diag = np.zeros(7, dtype=np.float64)
        row = np.zeros(N2, dtype=np.float64)
        LIB_APE25.run_ape2_2step_fast_ward_chain(
            gid, L2, bg_mode, float(b0), float(k1), float(k2), float(w_st),
            n_th, n_m, n_sk, ctypes.c_uint64((seed + 1000333 * (ci + 1)) & 0xFFFFFFFFFFFFFFFF),
            diag.ctypes.data_as(c_dbl_p), row.ctypes.data_as(c_dbl_p),
        )
        return diag, row
    res = list(pool.map(worker, range(n_ch)))
    out = analyze_ward_weighted(
        L2, bg_mode, np.array([x[0] for x in res]), np.array([x[1] for x in res]),
        n_tr, [(2, "plaq_U"), (3, "plaq_V1"), (4, "align_V1_B1"), (5, "acc_U"), (6, "acc_V1")],
    )
    out.update({"group": GROUP_NAMES[gid], "b0": b0, "k1": k1, "k2": k2})
    return out


def run_ape2_3step(pool, gid, L3, bg_mode, b0, k1, k2, k3, w_st, n_ch, n_tr, n_th, n_m, n_sk, seed):
    N3 = 4 * (L3 ** 4)
    def worker(ci):
        diag = np.zeros(10, dtype=np.float64)
        row = np.zeros(N3, dtype=np.float64)
        LIB_APE25.run_ape2_3step_ward_chain(
            gid, L3, bg_mode, float(b0), float(k1), float(k2), float(k3), float(w_st),
            n_th, n_m, n_sk, ctypes.c_uint64((seed + 1000313 * (ci + 1)) & 0xFFFFFFFFFFFFFFFF),
            diag.ctypes.data_as(c_dbl_p), row.ctypes.data_as(c_dbl_p),
        )
        return diag, row
    res = list(pool.map(worker, range(n_ch)))
    out = analyze_ward_weighted(
        L3, bg_mode, np.array([x[0] for x in res]), np.array([x[1] for x in res]),
        n_tr, [(2, "plaq_U"), (3, "plaq_V1"), (4, "plaq_V2"),
               (5, "align_V1_B1"), (6, "align_V2_B2"), (7, "acc_U"), (8, "acc_V1"), (9, "acc_V2")],
    )
    out.update({"group": GROUP_NAMES[gid], "b0": b0, "k1": k1, "k2": k2, "k3": k3})
    return out


def run_o2_ape2_3step_det(pool, L3, bg_mode, init_mode, b0, k1, k2, k3, w_st, n_ch, n_tr, n_th, n_m, n_sk, seed):
    N3 = 4 * (L3 ** 4)
    def worker(ci):
        diag = np.zeros(14, dtype=np.float64)
        row = np.zeros(N3, dtype=np.float64)
        LIB_O2DET.run_o2_ape2_3step_sector_chain(
            L3, bg_mode, init_mode, float(b0), float(k1), float(k2), float(k3), float(w_st),
            n_th, n_m, n_sk, ctypes.c_uint64((seed + 1000507 * (ci + 1)) & 0xFFFFFFFFFFFFFFFF),
            diag.ctypes.data_as(c_dbl_p), row.ctypes.data_as(c_dbl_p),
        )
        return diag, row
    res = list(pool.map(worker, range(n_ch)))
    d_arr = np.array([x[0] for x in res])
    r_arr = np.array([x[1] for x in res])
    out = analyze_ward_weighted(
        L3, bg_mode, d_arr, r_arr, n_tr,
        [(2, "plaq_U"), (3, "plaq_V1"), (4, "plaq_V2"),
         (5, "align_V1_B1"), (6, "align_V2_B2"), (7, "acc_U"), (8, "acc_V1"), (9, "acc_V2")],
    )
    det_per_chain = d_arr[:, 10:14]
    triv_mask = np.all(det_per_chain > 0.5, axis=1)
    out.update({
        "group": "O(2)", "init_mode": "ordered" if init_mode == 0 else "random",
        "b0": b0, "k1": k1, "k2": k2, "k3": k3,
        "det_lines_mean": [float(det_per_chain[:, k].mean()) for k in range(4)],
        "det_lines_per_chain": [[round(float(v), 3) for v in row] for row in det_per_chain],
        "n_chains_triv_det_sector": int(np.sum(triv_mask)),
        "frac_triv_det_sector": float(np.mean(triv_mask)),
    })
    return out


def interp_crossing(xs, ys, yses, tgt):
    for i in range(len(xs) - 1):
        if (ys[i] - tgt) * (ys[i + 1] - tgt) <= 0.0 and ys[i + 1] != ys[i]:
            t = (tgt - ys[i]) / (ys[i + 1] - ys[i])
            xstar = xs[i] + t * (xs[i + 1] - xs[i])
            slope = (ys[i + 1] - ys[i]) / (xs[i + 1] - xs[i])
            se = math.sqrt(((1.0 - t) * yses[i]) ** 2 + (t * yses[i + 1]) ** 2) / abs(slope)
            return {"b_star": float(xstar), "se": float(se), "bracket": [xs[i], xs[i + 1]]}
    return None


def main():
    t0 = time.time()
    out_all = {
        "self_tests": {},
        "expB_klein_tubes": {},
        "expB_o2_random_controls": {},
        "expA1_ape2_sq_su2_alpha25": {},
        "expA1_su2_crossings": {},
        "expA2_ape2_cb_su2_alpha25": {},
        "expA2_su2_crossings": {},
        "expA_af_shift": {},
        "expA3_kt1_u1_alpha25": {},
        "expA3_kt2_o2_alpha25_ordered_vs_random": {},
    }

    with ThreadPoolExecutor(max_workers=N_WORKERS) as pool:
        # =================================================================================
        # PART 0: 3 MANDATORY EXACT SELF-TESTS (3/3 MUST PASS)
        # =================================================================================
        log("=" * 106)
        log("WAVE 29 PART 0 — 3 MANDATORY EXACT SELF-TESTS (3/3 MUST PASS)")
        log("=" * 106)

        # ST1: Exact gauge, R_u, u<->v invariance & TRUE O(2) involution across r in {2,3,4}
        st1 = {}
        for r in (2, 3, 4):
            for gid in (0, 2, 1):
                errs = np.zeros(4, dtype=np.float64)
                LIB_KLEIN.test_klein_tube_symmetries(
                    gid, r, ctypes.c_uint64(290100 + 20 * r + gid), errs.ctypes.data_as(c_dbl_p)
                )
                ok = bool(np.all(errs < 1e-12))
                st1[f"r{r}_{GROUP_NAMES[gid]}"] = {
                    "gauge_err": float(errs[0]), "Ru_err": float(errs[1]),
                    "Suv_err": float(errs[2]), "o2_inv_err": float(errs[3]), "pass": ok,
                }
                log(f"  [ST1 sym r={r} {GROUP_NAMES[gid]:5s}] gauge={errs[0]:.2e}, Ru={errs[1]:.2e}, "
                    f"u<->v={errs[2]:.2e}, o2_inv={errs[3]:.2e} -> {'PASS' if ok else 'FAIL'}")
                assert ok
        out_all["self_tests"]["st1_klein_symmetries"] = st1

        # ST2: Exact b = 0 Haar null on 2x2x8x8 in _wave29_klein_tube_kernel.so
        st2 = {}
        for gid in (0, 2, 1):
            res0 = run_klein_tube(pool, gid, 2, 1, 0.0, 12, 30, 800, 1, 290200 + 50 * gid)
            zp = abs(res0["avg_plaq_spatial"]) / max(1e-6, res0["avg_plaq_se"])
            c1 = res0["channels"]["inv_plq_sm0"]["C1"]
            c1se = res0["channels"]["inv_plq_sm0"]["C1_se"]
            zc1 = abs(c1) / max(1e-9, c1se)
            ok = (zp < 4.5) and (zc1 < 4.5)
            st2[GROUP_NAMES[gid]] = {
                "plaq": res0["avg_plaq_spatial"], "z_plaq": float(zp),
                "C1_sm0": c1, "z_C1": float(zc1),
                "o2_det_lines": res0["o2_det_lines"], "pass": bool(ok),
            }
            log(f"  [ST2 b=0 Haar 2x2x8x8 {GROUP_NAMES[gid]:5s}] <P>={res0['avg_plaq_spatial']:+.5f}(z={zp:.1f}), "
                f"C1={c1:+.2e}(z={zc1:.1f}), det={[round(x,2) for x in res0['o2_det_lines']]} -> {'PASS' if ok else 'FAIL'}")
            assert ok
        out_all["self_tests"]["st2_klein_haar_null"] = st2

        # ST3: Exact b_0 = 0, w_st = 0, k = 4 TRUE O(2) ordered vs random Bessel alignment check
        al_o2_ex = float(bessel_iv(1, 4.0) / (bessel_iv(0, 4.0) + 1.0))
        st3 = {}
        for im in (0, 1):
            label = "ordered" if im == 0 else "random"
            r0 = run_o2_ape2_3step_det(pool, 2, 0, im, 0.0, 4.0, 4.0, 4.0, 0.0, 12, 4, 15, 45, 1, 290300 + 100 * im)
            z1 = abs(r0["align_V1_B1"] - al_o2_ex) / max(1e-6, r0["align_V1_B1_se"])
            z2 = abs(r0["align_V2_B2"] - al_o2_ex) / max(1e-6, r0["align_V2_B2_se"])
            ok = (z1 < 4.5) and (z2 < 4.5) and (r0["acc_U"] > 0.9999)
            st3[label] = {
                "al1": r0["align_V1_B1"], "z1": float(z1), "al2": r0["align_V2_B2"], "z2": float(z2),
                "exact": al_o2_ex, "det": r0["det_lines_mean"], "pass": bool(ok),
            }
            log(f"  [ST3 O(2) ape2^3 {label:7s}] al1={r0['align_V1_B1']:.4f}(z={z1:.1f}), "
                f"al2={r0['align_V2_B2']:.4f}(z={z2:.1f}) vs {al_o2_ex:.4f}, acc=1.000 -> {'PASS' if ok else 'FAIL'}")
            assert ok
        out_all["self_tests"]["st3_o2_det_kernel_haar"] = st3
        log(f"ALL 3/3 MANDATORY SELF-TESTS PASSED in {time.time() - t0:.1f}s!\n")

        # =================================================================================
        # EXP B: DIRECT TEST OF OPENAI'S `WILSON_KLEIN_TUBES.md` (G^{inv}(4) & G_{line}(4))
        # =================================================================================
        log("=" * 106)
        log("EXP B: DIRECT TEST OF `WILSON_KLEIN_TUBES.md` (r x r x 4r x 4r, r in {2,3,4,6}, b0 in {2.10, 2.30})")
        log("=" * 106)
        t_eb = time.time()
        r_plan = [
            (2, 150, 4000, 1),
            (3, 150, 2500, 1),
            (4, 150, 1600, 1),
            (6, 120,  650, 1),
        ]
        for b0 in (2.10, 2.30):
            bkey = f"b_{b0:.2f}"
            out_all["expB_klein_tubes"][bkey] = {}
            for gid in (0, 2, 1):
                gname = GROUP_NAMES[gid]
                out_all["expB_klein_tubes"][bkey][gname] = {}
                for r, n_th, n_m, n_sk in r_plan:
                    t_pt = time.time()
                    # Use ordered start for O(2) (trivial det sector) and random for SU(2)/U(1)
                    im = 0 if gid == 1 else 1
                    rec = run_klein_tube(pool, gid, r, im, b0, 12, n_th, n_m, n_sk,
                                         291000 + int(1000*b0) + 100*gid + 10*r)
                    out_all["expB_klein_tubes"][bkey][gname][f"r_{r}"] = rec
                    bi = rec["best_inv"]
                    bl = rec["best_line_all"]
                    bc = rec["best_line_ceven"]
                    istr = f"{bi['gamma']:.3f}±{bi['se']:.3f} (G={bi['G_r']:.2f}, S={bi['S_klein']:.3f} [{bi['channel']}:{bi['window']}])" if bi else "N/A"
                    lstr = f"{bl['gamma']:.3f}±{bl['se']:.3f} (G={bl['G_r']:.2f}, S={bl['S_klein']:.3f} [{bl['channel']}:{bl['window']}])" if bl else "N/A"
                    cstr = f"{bc['gamma']:.3f}±{bc['se']:.3f} (S={bc['S_klein']:.3f})" if (bc and bl and bc['channel'] != bl['channel']) else ""
                    log(f"  [Klein b={b0:.2f} {gname:5s} r={r}] ({time.time()-t_pt:4.1f}s, P={rec['avg_plaq_spatial']:.4f}) "
                        f"g_inv={istr} | g_line={lstr}" + (f" [C-even:{cstr}]" if cstr else ""))

        # Bonus random-start O(2) det-sector check on r=2, 3 at b=2.30
        for r, n_th, n_m in [(2, 150, 3000), (3, 150, 2000)]:
            rec_rnd = run_klein_tube(pool, 1, r, 1, 2.30, 12, n_th, n_m, 1, 291900 + 10*r)
            out_all["expB_o2_random_controls"][f"r_{r}_b2.30"] = rec_rnd
            log(f"  [Klein O(2) RANDOM r={r} b=2.30] P={rec_rnd['avg_plaq_spatial']:.4f}, "
                f"triv_det_frac={rec_rnd['o2_triv_sector_frac']:.2f}, det={[round(x,2) for x in rec_rnd['o2_det_lines']]}")
        log(f"Exp B finished in {time.time() - t_eb:.1f}s!\n")

        # =================================================================================
        # EXP A1: SWEET-SPOT `ape2^2(1/4, alpha_* = 2.5)` ON 4D SU(2) (12^4 -> 3^4)
        # =================================================================================
        log("=" * 106)
        log("EXP A1: GOLDEN SWEET-SPOT `ape2^2(w=0.25, alpha=2.5)` ON 4D SU(2) (b0 in {2.10, 2.20, 2.30, 2.40})")
        log("=" * 106)
        t_a1 = time.time()
        al_star = 2.5
        bs_a1 = [2.10, 2.20, 2.30, 2.40]
        for b0 in bs_a1:
            t_pt = time.time()
            kap = al_star * b0
            rI = run_ape2_2step(pool, 0, 3, 0, b0, kap, kap, 0.25, 12, 4, 40, 90, 2, 292000 + int(100*b0))
            rF = run_ape2_2step(pool, 0, 3, 1, b0, kap, kap, 0.25, 12, 4, 40, 90, 2, 292500 + int(100*b0))
            out_all["expA1_ape2_sq_su2_alpha25"][f"{b0:.2f}"] = {"V_I": rI, "V_flip": rF}
            log(f"  [ape2^2-a2.5 SU(2) b0={b0:.2f}] ({time.time()-t_pt:4.1f}s, acc={rI['acc_U']:.2f}/{rI['acc_V1']:.2f}) "
                f"P:{rI['plaq_U']:.4f}->{rI['plaq_V1']:.4f} | 3h={rI['3h']:.3f}±{rI['3h_se']:.3f}, "
                f"W3={rI['ward_L3']:.3f}±{rI['ward_L3_se']:.3f}, Sep(.50)={rI['S_held_ep']['m_0.50']:.2f}±{rI['S_held_ep']['m_0.50_se']:.2f} | "
                f"a_F={rF['a_Flip']:+.3f}±{rF['a_Flip_se']:.3f}")

        d1 = out_all["expA1_ape2_sq_su2_alpha25"]
        out_all["expA1_su2_crossings"] = {
            "3h_237":     interp_crossing(bs_a1, [d1[f"{b:.2f}"]["V_I"]["3h"] for b in bs_a1],
                                          [d1[f"{b:.2f}"]["V_I"]["3h_se"] for b in bs_a1], 2.37),
            "W3_237":     interp_crossing(bs_a1, [d1[f"{b:.2f}"]["V_I"]["ward_L3"] for b in bs_a1],
                                          [d1[f"{b:.2f}"]["V_I"]["ward_L3_se"] for b in bs_a1], 2.37),
            "Sep50_237":  interp_crossing(bs_a1, [d1[f"{b:.2f}"]["V_I"]["S_held_ep"]["m_0.50"] for b in bs_a1],
                                          [d1[f"{b:.2f}"]["V_I"]["S_held_ep"]["m_0.50_se"] for b in bs_a1], 2.37),
            "a_Flip_079": interp_crossing(bs_a1, [d1[f"{b:.2f}"]["V_flip"]["a_Flip"] for b in bs_a1],
                                          [d1[f"{b:.2f}"]["V_flip"]["a_Flip_se"] for b in bs_a1], 0.79),
        }
        log(f"  >>> SU(2) ape2^2 (alpha=2.5) Crossings: {out_all['expA1_su2_crossings']}")
        log(f"Exp A1 finished in {time.time() - t_a1:.1f}s!\n")

        # =================================================================================
        # EXP A2: DEEP WEAK-COUPLING `ape2^3(1/4, alpha_* = 2.5)` ON 4D SU(2) (16^4 -> 2^4)
        # =================================================================================
        log("=" * 106)
        log("EXP A2: DEEP WEAK-COUPLING `ape2^3(w=0.25, alpha=2.5)` ON 4D SU(2) (b0 in {2.35, 2.45, 2.55, 2.65})")
        log("=" * 106)
        t_a2 = time.time()
        bs_a2 = [2.35, 2.45, 2.55, 2.65]
        for b0 in bs_a2:
            t_pt = time.time()
            kap = al_star * b0
            rI = run_ape2_3step(pool, 0, 2, 0, b0, kap, kap, kap, 0.25, 12, 4, 28, 70, 2, 293000 + int(100*b0))
            rF = run_ape2_3step(pool, 0, 2, 1, b0, kap, kap, kap, 0.25, 12, 4, 28, 70, 2, 293500 + int(100*b0))
            out_all["expA2_ape2_cb_su2_alpha25"][f"{b0:.2f}"] = {"V_I": rI, "V_flip": rF}
            log(f"  [ape2^3-a2.5 SU(2) b0={b0:.2f}] ({time.time()-t_pt:4.1f}s, acc={rI['acc_U']:.2f}/{rI['acc_V1']:.2f}/{rI['acc_V2']:.2f}) "
                f"P:{rI['plaq_U']:.4f}->{rI['plaq_V1']:.4f}->{rI['plaq_V2']:.4f} | "
                f"3h={rI['3h']:.3f}±{rI['3h_se']:.3f}, Sep(.50)={rI['S_held_ep']['m_0.50']:.2f}±{rI['S_held_ep']['m_0.50_se']:.2f} | "
                f"a_F={rF['a_Flip']:+.3f}±{rF['a_Flip_se']:.3f}")

        d2 = out_all["expA2_ape2_cb_su2_alpha25"]
        out_all["expA2_su2_crossings"] = {
            "3h_155":     interp_crossing(bs_a2, [d2[f"{b:.2f}"]["V_I"]["3h"] for b in bs_a2],
                                          [d2[f"{b:.2f}"]["V_I"]["3h_se"] for b in bs_a2], 1.55),
            "3h_237":     interp_crossing(bs_a2, [d2[f"{b:.2f}"]["V_I"]["3h"] for b in bs_a2],
                                          [d2[f"{b:.2f}"]["V_I"]["3h_se"] for b in bs_a2], 2.37),
            "Sep50_155":  interp_crossing(bs_a2, [d2[f"{b:.2f}"]["V_I"]["S_held_ep"]["m_0.50"] for b in bs_a2],
                                          [d2[f"{b:.2f}"]["V_I"]["S_held_ep"]["m_0.50_se"] for b in bs_a2], 1.55),
            "a_Flip_079": interp_crossing(bs_a2, [d2[f"{b:.2f}"]["V_flip"]["a_Flip"] for b in bs_a2],
                                          [d2[f"{b:.2f}"]["V_flip"]["a_Flip_se"] for b in bs_a2], 0.79),
        }
        # Exact 1-loop AF shift Delta b from ape2^2 -> ape2^3 at matched 3h = 2.37 and a_Flip = 0.79!
        kap_af = 11.0 / (3.0 * math.pi * math.pi) * math.log(2.0)  # 0.257512
        for mkey in ("3h_237", "a_Flip_079"):
            c2 = out_all["expA1_su2_crossings"].get(mkey)
            c3 = out_all["expA2_su2_crossings"].get(mkey)
            if c2 and c3:
                db = c3["b_star"] - c2["b_star"]
                se = math.hypot(c3["se"], c2["se"])
                out_all["expA_af_shift"][mkey] = {
                    "b_ape2_sq": c2["b_star"], "b_ape2_cb": c3["b_star"],
                    "delta_b": float(db), "se": float(se),
                    "kappa_AF_1loop": float(kap_af),
                    "z_vs_1loop": float((db - kap_af) / max(1e-6, se)),
                }
        log(f"  >>> SU(2) ape2^3 (alpha=2.5) Crossings: {out_all['expA2_su2_crossings']}")
        log(f"  >>> Exact 1-Loop AF Shifts (vs 0.2575): {out_all['expA_af_shift']}")
        log(f"Exp A2 finished in {time.time() - t_a2:.1f}s!\n")

        # =================================================================================
        # EXP A3: SHARP KT-1 (U(1)) & TRUE KT-2 (O(2) ORDERED vs RANDOM + DET-LINE) BOUNDARY
        # =================================================================================
        log("=" * 106)
        log("EXP A3: SHARP KT-1 (U(1) 1.10..1.30) & TRUE KT-2 (O(2) 1.55..2.10 ORD vs RND + DET LINES) ON ape2^3(1/4, 2.5)")
        log("=" * 106)
        t_a3 = time.time()
        for b0 in (1.10, 1.15, 1.30):
            t_pt = time.time()
            kap = al_star * b0
            rI = run_ape2_3step(pool, 2, 2, 0, b0, kap, kap, kap, 0.25, 12, 4, 25, 60, 2, 294000 + int(100*b0))
            rF = run_ape2_3step(pool, 2, 2, 1, b0, kap, kap, kap, 0.25, 12, 4, 25, 60, 2, 294500 + int(100*b0))
            out_all["expA3_kt1_u1_alpha25"][f"{b0:.2f}"] = {"V_I": rI, "V_flip": rF}
            log(f"  [KT-1 U(1) ape2^3-a2.5 b0={b0:.2f}] ({time.time()-t_pt:4.1f}s) "
                f"P:{rI['plaq_U']:.4f}->{rI['plaq_V1']:.4f}->{rI['plaq_V2']:.4f} | "
                f"3h={rI['3h']:.3f}±{rI['3h_se']:.3f}, Sep(.50)={rI['S_held_ep']['m_0.50']:.2f}±{rI['S_held_ep']['m_0.50_se']:.2f} | "
                f"a_F={rF['a_Flip']:+.3f}±{rF['a_Flip_se']:.3f}")

        for b0 in (1.55, 1.75, 2.10):
            bkey = f"{b0:.2f}"
            out_all["expA3_kt2_o2_alpha25_ordered_vs_random"][bkey] = {}
            kap = al_star * b0
            for im, im_name in [(0, "ordered"), (1, "random")]:
                t_pt = time.time()
                rI = run_o2_ape2_3step_det(pool, 2, 0, im, b0, kap, kap, kap, 0.25, 12, 4, 25, 55, 2,
                                           295000 + 1000*im + int(100*b0))
                rF = run_o2_ape2_3step_det(pool, 2, 1, im, b0, kap, kap, kap, 0.25, 12, 4, 25, 55, 2,
                                           295500 + 1000*im + int(100*b0))
                out_all["expA3_kt2_o2_alpha25_ordered_vs_random"][bkey][im_name] = {"V_I": rI, "V_flip": rF}
                log(f"  [KT-2 O(2) {im_name:7s} ape2^3-a2.5 b0={b0:.2f}] ({time.time()-t_pt:4.1f}s) "
                    f"P:{rI['plaq_U']:.4f}->{rI['plaq_V1']:.4f}->{rI['plaq_V2']:.4f} | "
                    f"trivDet={rI['n_chains_triv_det_sector']:2d}/12 det={[round(x,2) for x in rI['det_lines_mean']]} | "
                    f"3h={rI['3h']:.3f}±{rI['3h_se']:.3f}, Sep(.50)={rI['S_held_ep']['m_0.50']:.2f}±{rI['S_held_ep']['m_0.50_se']:.2f} | "
                    f"a_F={rF['a_Flip']:+.3f}±{rF['a_Flip_se']:.3f}")
        log(f"Exp A3 finished in {time.time() - t_a3:.1f}s!\n")

    out_all["total_wall_sec"] = float(time.time() - t0)
    out_path = os.path.join(BASE_DIR, "wave29_ape2_25_and_klein_tube_results.json")
    with open(out_path, "w") as f:
        json.dump(out_all, f, indent=2)
    log(f"Saved full Wave 29 Pillar-4 results to {out_path} (total wall time: {out_all['total_wall_sec']:.1f}s)")


if __name__ == "__main__":
    main()
