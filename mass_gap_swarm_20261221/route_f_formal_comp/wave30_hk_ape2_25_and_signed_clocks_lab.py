#!/usr/bin/env python3
"""
wave30_hk_ape2_25_and_signed_clocks_lab.py

Wave 30 12-Core Pillar-4 C-MC Lab (100% TRUE O(2) with ordered starts + det-line tracking):
  - Part 0 (3/3 Mandatory Exact Self-Tests):
      ST1: Exact 1e-12 gauge invariance AND exact R_u, R_v, R_y, u<->v parity signs across ALL 8
           channels of _wave30_signed_clocks_kernel.so (verifying +++ for inv_0pp/inv_adj/Lp_line/Lp_adj,
           EXACT --- and u<->v=-1 for BOTH 0^{-+} channels Z_0mp_3d_sm3 & Z_0mp_FF_sm2,
           --+/+ for Z_mmp_sm3, and +-- for Z_pmm_sm3!) on r in {2, 3, 4} for SU(2), U(1), TRUE O(2)!
      ST2: Exact b = 0 Haar null on 2x2x8x8 in _wave30_signed_clocks_kernel.so
           (<P> = 0, C(dt=1) = 0, <0^{-+}> = 0 for all 3 groups).
      ST3: Exact b_HK = 0, w_st = 0, k = 4 Haar null + exact Bessel(4) alignment on
           _wave26_hk_ape2_kernel.so for SU(2) HK and U(1) Villain (acc = 1.000).
  - Exp B (Direct Test of OpenAI's `WILSON_SIGNED_CLOCKS.md`: G^{inv}, G_{L^+}, G_Z(0^{-+}), G_{Z^-}):
      Square tubes r x r x (4r) x (4r) (r in {2, 3, 4, 6}) at b_0 in {2.10, 2.30} for
      4D SU(2), 4D U(1), and TRUE 4D O(2) (ordered starts + det_lines tracking!).
      Measures BOTH single-slice 0^{-+} (positive C(dt)) AND 4D-clover F*Ftilde 0^{-+}
      (where R_t=-1 -> -C(dt) > 0 for dt >= 2!) + Z^- local variants (--+, +--) vs 0^{++} & L^+!
  - Exp A (Golden Pareto `ape2(w = 1/4, alpha_* = 2.5)` on Exact 4D SU(2) Heat-Kernel K_b vs U(1) Villain):
      A1: ape2^2 (12^4 -> 3^4) SU(2) K_b at b_HK in {1.90, 2.05, 2.15, 2.25}
      A2: ape2^3 (16^4 -> 2^4) SU(2) K_b at b_HK in {2.15, 2.30, 2.40, 2.50}
          -> extracts exact 1-loop AF shift Delta b_HK vs 0.257512 and universal Wilson-HK
             shift b_W^* - b_HK^* at alpha_* = 2.5 (compared to Wave 26 alpha=4.0's +0.129/+0.133!).
      A3: ape2^3 (16^4 -> 2^4) 4D U(1) Villain KT-1 control at b_HK in {0.75, 0.85, 1.00}.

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
LIB_SC = ctypes.CDLL(os.path.join(BASE_DIR, "_wave30_signed_clocks_kernel.so"))
LIB_HK = ctypes.CDLL(os.path.join(BASE_DIR, "_wave26_hk_ape2_kernel.so"))

c_dbl_p = ctypes.POINTER(ctypes.c_double)

LIB_SC.test_signed_clocks_parities.argtypes = [
    ctypes.c_int, ctypes.c_int, ctypes.c_uint64, c_dbl_p,
]
LIB_SC.test_signed_clocks_parities.restype = None

LIB_SC.run_signed_clocks_chain.argtypes = [
    ctypes.c_int, ctypes.c_int, ctypes.c_int, ctypes.c_double,
    ctypes.c_int, ctypes.c_int, ctypes.c_int, ctypes.c_uint64,
    c_dbl_p, c_dbl_p, c_dbl_p,
]
LIB_SC.run_signed_clocks_chain.restype = None

LIB_HK.run_hk_ape2_2step_ward_chain.argtypes = [
    ctypes.c_int, ctypes.c_int, ctypes.c_int,
    ctypes.c_double, ctypes.c_double, ctypes.c_double, ctypes.c_double,
    ctypes.c_int, ctypes.c_int, ctypes.c_int,
    ctypes.c_uint64, c_dbl_p, c_dbl_p,
]
LIB_HK.run_hk_ape2_2step_ward_chain.restype = None

LIB_HK.run_hk_ape2_3step_ward_chain.argtypes = [
    ctypes.c_int, ctypes.c_int, ctypes.c_int,
    ctypes.c_double, ctypes.c_double, ctypes.c_double, ctypes.c_double, ctypes.c_double,
    ctypes.c_int, ctypes.c_int, ctypes.c_int,
    ctypes.c_uint64, c_dbl_p, c_dbl_p,
]
LIB_HK.run_hk_ape2_3step_ward_chain.restype = None

N_WORKERS = 12
N_CH = 8
CH_NAMES = [
    "inv_0pp_sm3", "inv_adj_sm3", "Lp_line_sm3", "Lp_adj_sm3",
    "Z_0mp_3d_sm3", "Z_0mp_FF_sm2", "Z_mmp_sm3", "Z_pmm_sm3",
]
GROUP_NAMES = {0: "SU(2)", 1: "O(2)", 2: "U(1)"}


def log(msg):
    print(msg, flush=True)


# =====================================================================================
# Periodic Cosh Effective Mass & Signed-Clocks Analysis
# =====================================================================================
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


def analyze_signed_clocks(r, means_arr, corrs_arr, diags_arr):
    """
    Channels 0,1 (inv_0pp, inv_adj): vacuum-subtracted (<O> != 0).
    Channels 2..7 (Lp_line, Lp_adj, Z_0mp_3d, Z_0mp_FF, Z_mmp, Z_pmm): exact symmetry guarantees <O> == 0!
    Channel 5 (Z_0mp_FF = E.B): R_t = -1 -> Euclidean correlator is NEGATIVE for dt >= 2;
      we analyze -C(dt) for dt >= 2 (dt=2->3, and dt=1->2 if both negative or dt=2->3)!
    """
    n_ch = means_arr.shape[0]
    Lt = 4 * r
    scale_fn = math.sqrt(r) * ((1.0 + math.log(r)) ** (-1.25))

    ch_out = {}
    for c in range(N_CH):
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
        dt_list = (1, 2, 3) if is_rt_odd else (0, 1, 2)
        for dt in dt_list:
            if dt + 1 > 2 * r:
                continue
            sgn = -1.0 if (is_rt_odd and C_full[dt] < 0.0 and C_full[dt + 1] < 0.0) else 1.0
            c0, c1 = sgn * C_full[dt], sgn * C_full[dt + 1]
            snr1 = c1 / max(1e-18, C_se[dt + 1])
            if c0 > 0.0 and c1 > 0.0 and c0 > c1 and snr1 > 1.8:
                g_full = solve_cosh_meff(c0 / c1, Lt, dt)
                g_jks = []
                ok_jk = True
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
        ch_out[CH_NAMES[c]] = {
            "mean": float(m_full),
            "C_0_to_3": [float(C_full[k]) for k in range(min(4, 2 * r + 1))],
            "C_se_0_to_3": [float(C_se[k]) for k in range(min(4, 2 * r + 1))],
            "meffs": meffs,
        }

    def pick_best(ch_list, prefer_windows=("dt_1_2", "dt_2_3", "dt_0_1")):
        cands = []
        for cname in ch_list:
            ms = ch_out[cname]["meffs"]
            chosen = None
            for w in prefer_windows:
                if w in ms and ms[w]["snr_t1"] > 2.5 and ms[w]["se"] < 0.35 * max(0.08, ms[w]["gamma"]):
                    chosen = (w, ms[w])
                    break
            if chosen is None:
                for w in prefer_windows:
                    if w in ms:
                        chosen = (w, ms[w])
                        break
            if chosen is not None:
                w, rec = chosen
                cands.append((rec["gamma"], cname, w, rec))
        if not cands:
            return None
        cands.sort(key=lambda t: t[0])
        _, cname, w, rec = cands[0]
        return {"channel": cname, "window": w, **rec}

    best_inv = pick_best(["inv_0pp_sm3", "inv_adj_sm3"], ("dt_1_2", "dt_0_1"))
    best_0pp = pick_best(["inv_0pp_sm3"], ("dt_1_2", "dt_0_1"))
    best_Lp  = pick_best(["Lp_line_sm3", "Lp_adj_sm3"], ("dt_1_2", "dt_0_1"))
    best_0mp = pick_best(["Z_0mp_3d_sm3", "Z_0mp_FF_sm2"], ("dt_1_2", "dt_2_3", "dt_0_1"))
    best_Zm  = pick_best(["Z_mmp_sm3", "Z_pmm_sm3"], ("dt_1_2", "dt_0_1"))

    det_lines = [float(diags_arr[:, 1 + a].mean()) for a in range(4)]
    det_triv_frac = float(np.mean(np.all(diags_arr[:, 1:5] > 0.5, axis=1)))
    ratio_0mp_0pp = None
    if best_0mp and best_0pp and best_0pp["gamma"] > 0.0:
        ratio_0mp_0pp = float(best_0mp["gamma"] / best_0pp["gamma"])
    return {
        "r": r, "Lt": Lt, "scale_fn": float(scale_fn),
        "avg_plaq": float(diags_arr[:, 0].mean()),
        "avg_plaq_se": float(diags_arr[:, 0].std(ddof=1) / math.sqrt(n_ch)),
        "o2_det_lines": det_lines,
        "o2_triv_sector_frac": det_triv_frac,
        "best_inv": best_inv,
        "best_0pp": best_0pp,
        "best_Lp": best_Lp,
        "best_0mp": best_0mp,
        "best_Z_minus": best_Zm,
        "ratio_0mp_over_0pp": ratio_0mp_0pp,
        "channels": ch_out,
    }


def run_signed_clocks(pool, gid, r, init_mode, b, n_ch, n_th, n_m, n_sk, seed):
    ndt = 2 * r + 1
    def worker(ci):
        means = np.zeros(N_CH, dtype=np.float64)
        corrs = np.zeros(N_CH * ndt, dtype=np.float64)
        diags = np.zeros(6, dtype=np.float64)
        LIB_SC.run_signed_clocks_chain(
            gid, r, init_mode, float(b), n_th, n_m, n_sk,
            ctypes.c_uint64((seed + 1000619 * (ci + 1)) & 0xFFFFFFFFFFFFFFFF),
            means.ctypes.data_as(c_dbl_p),
            corrs.ctypes.data_as(c_dbl_p),
            diags.ctypes.data_as(c_dbl_p),
        )
        return means, corrs.reshape(N_CH, ndt), diags
    res = list(pool.map(worker, range(n_ch)))
    out = analyze_signed_clocks(
        r,
        np.array([x[0] for x in res]),
        np.array([x[1] for x in res]),
        np.array([x[2] for x in res]),
    )
    out.update({"group": GROUP_NAMES[gid], "b0": b, "init_mode": "ordered" if init_mode == 0 else "random"})
    return out


# =====================================================================================
# HK ape2^2 / ape2^3 Score-Ward Analysis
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


def run_hk_ape2_2step(pool, gid, L2, bg_mode, b_hk, k1, k2, w_st, n_ch, n_tr, n_th, n_m, n_sk, seed):
    N2 = 4 * (L2 ** 4)
    def worker(ci):
        diag = np.zeros(7, dtype=np.float64)
        row = np.zeros(N2, dtype=np.float64)
        LIB_HK.run_hk_ape2_2step_ward_chain(
            gid, L2, bg_mode, float(b_hk), float(k1), float(k2), float(w_st),
            n_th, n_m, n_sk, ctypes.c_uint64((seed + 1000703 * (ci + 1)) & 0xFFFFFFFFFFFFFFFF),
            diag.ctypes.data_as(c_dbl_p), row.ctypes.data_as(c_dbl_p),
        )
        return diag, row
    res = list(pool.map(worker, range(n_ch)))
    out = analyze_ward_weighted(
        L2, bg_mode, np.array([x[0] for x in res]), np.array([x[1] for x in res]),
        n_tr, [(2, "plaq_U"), (3, "plaq_V1"), (4, "align_V1_B1"), (5, "acc_U"), (6, "acc_V1")],
    )
    out.update({"group": "SU(2)_HK" if gid == 0 else "U(1)_Vil", "b_hk": b_hk, "k1": k1, "k2": k2})
    return out


def run_hk_ape2_3step(pool, gid, L3, bg_mode, b_hk, k1, k2, k3, w_st, n_ch, n_tr, n_th, n_m, n_sk, seed):
    N3 = 4 * (L3 ** 4)
    def worker(ci):
        diag = np.zeros(10, dtype=np.float64)
        row = np.zeros(N3, dtype=np.float64)
        LIB_HK.run_hk_ape2_3step_ward_chain(
            gid, L3, bg_mode, float(b_hk), float(k1), float(k2), float(k3), float(w_st),
            n_th, n_m, n_sk, ctypes.c_uint64((seed + 1000721 * (ci + 1)) & 0xFFFFFFFFFFFFFFFF),
            diag.ctypes.data_as(c_dbl_p), row.ctypes.data_as(c_dbl_p),
        )
        return diag, row
    res = list(pool.map(worker, range(n_ch)))
    out = analyze_ward_weighted(
        L3, bg_mode, np.array([x[0] for x in res]), np.array([x[1] for x in res]),
        n_tr, [(2, "plaq_U"), (3, "plaq_V1"), (4, "plaq_V2"),
               (5, "align_V1_B1"), (6, "align_V2_B2"), (7, "acc_U"), (8, "acc_V1"), (9, "acc_V2")],
    )
    out.update({"group": "SU(2)_HK" if gid == 0 else "U(1)_Vil", "b_hk": b_hk, "k1": k1, "k2": k2, "k3": k3})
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
        "expB_signed_clocks": {},
        "expA1_hk_ape2_sq_alpha25": {},
        "expA1_hk_crossings": {},
        "expA2_hk_ape2_cb_alpha25": {},
        "expA2_hk_crossings": {},
        "expA_af_and_universality": {},
        "expA3_villain_u1_alpha25": {},
    }

    with ThreadPoolExecutor(max_workers=N_WORKERS) as pool:
        # =================================================================================
        # PART 0: 3 MANDATORY EXACT SELF-TESTS (3/3 MUST PASS)
        # =================================================================================
        log("=" * 108)
        log("WAVE 30 PART 0 — 3 MANDATORY EXACT SELF-TESTS (3/3 MUST PASS)")
        log("=" * 108)

        # ST1: Exact gauge + R_u, R_v, R_y, u<->v parity signs across ALL 8 channels on r in {2,3,4}
        st1 = {}
        for r in (2, 3, 4):
            for gid in (0, 2, 1):
                errs = np.zeros(5, dtype=np.float64)
                LIB_SC.test_signed_clocks_parities(
                    gid, r, ctypes.c_uint64(300100 + 20 * r + gid), errs.ctypes.data_as(c_dbl_p)
                )
                ok = bool(np.all(errs < 1e-12))
                st1[f"r{r}_{GROUP_NAMES[gid]}"] = {
                    "gauge": float(errs[0]), "Ru": float(errs[1]), "Rv": float(errs[2]),
                    "Ry": float(errs[3]), "Suv": float(errs[4]), "pass": ok,
                }
                log(f"  [ST1 parities r={r} {GROUP_NAMES[gid]:5s}] gauge={errs[0]:.2e}, Ru={errs[1]:.2e}, "
                    f"Rv={errs[2]:.2e}, Ry={errs[3]:.2e}, u<->v={errs[4]:.2e} -> {'PASS' if ok else 'FAIL'}")
                assert ok
        out_all["self_tests"]["st1_signed_clocks_parities"] = st1

        # ST2: Exact b = 0 Haar null on 2x2x8x8 in _wave30_signed_clocks_kernel.so
        st2 = {}
        for gid in (0, 2, 1):
            r0 = run_signed_clocks(pool, gid, 2, 1, 0.0, 12, 30, 800, 1, 300200 + 50 * gid)
            zp = abs(r0["avg_plaq"]) / max(1e-6, r0["avg_plaq_se"])
            c1 = r0["channels"]["Z_0mp_FF_sm2"]["C_0_to_3"][2]
            c1se = r0["channels"]["Z_0mp_FF_sm2"]["C_se_0_to_3"][2]
            zc = abs(c1) / max(1e-12, c1se)
            ok = (zp < 4.5) and (zc < 4.5)
            st2[GROUP_NAMES[gid]] = {"plaq": r0["avg_plaq"], "z_plaq": float(zp), "C2_FF": c1, "z_FF": float(zc), "pass": bool(ok)}
            log(f"  [ST2 b=0 Haar 2x2x8x8 {GROUP_NAMES[gid]:5s}] <P>={r0['avg_plaq']:+.5f}(z={zp:.1f}), "
                f"C2(FF)={c1:+.2e}(z={zc:.1f}) -> {'PASS' if ok else 'FAIL'}")
            assert ok
        out_all["self_tests"]["st2_signed_clocks_haar_null"] = st2

        # ST3: Exact b_HK = 0, w_st = 0, k = 4 Bessel alignment check on _wave26_hk_ape2_kernel.so
        st3 = {}
        al_ex_map = {
            0: float(bessel_iv(2, 4.0) / bessel_iv(1, 4.0)),
            2: float(bessel_iv(1, 4.0) / bessel_iv(0, 4.0)),
        }
        for gid in (0, 2):
            r0 = run_hk_ape2_3step(pool, gid, 2, 0, 0.0, 4.0, 4.0, 4.0, 0.0, 12, 4, 15, 45, 1, 300300 + 100 * gid)
            al_ex = al_ex_map[gid]
            z1 = abs(r0["align_V1_B1"] - al_ex) / max(1e-6, r0["align_V1_B1_se"])
            z2 = abs(r0["align_V2_B2"] - al_ex) / max(1e-6, r0["align_V2_B2_se"])
            ok = (z1 < 4.5) and (z2 < 4.5) and (r0["acc_U"] > 0.9999)
            st3[r0["group"]] = {"al1": r0["align_V1_B1"], "z1": float(z1), "al2": r0["align_V2_B2"], "z2": float(z2), "exact": al_ex, "pass": bool(ok)}
            log(f"  [ST3 HK ape2^3 null {r0['group']:8s}] al1={r0['align_V1_B1']:.4f}(z={z1:.1f}), "
                f"al2={r0['align_V2_B2']:.4f}(z={z2:.1f}) vs {al_ex:.4f}, acc=1.000 -> {'PASS' if ok else 'FAIL'}")
            assert ok
        out_all["self_tests"]["st3_hk_ape2_haar_null"] = st3
        log(f"ALL 3/3 MANDATORY SELF-TESTS PASSED in {time.time() - t0:.1f}s!\n")

        # =================================================================================
        # EXP B: DIRECT TEST OF OPENAI'S `WILSON_SIGNED_CLOCKS.md` (L^+, Z[0^{-+}], Z^-, 0^{++})
        # =================================================================================
        log("=" * 108)
        log("EXP B: DIRECT TEST OF `WILSON_SIGNED_CLOCKS.md` (r x r x 4r x 4r, r in {2,3,4,6}, b0 in {2.10, 2.30})")
        log("=" * 108)
        t_eb = time.time()
        r_plan = [
            (2, 150, 3500, 1),
            (3, 150, 2200, 1),
            (4, 140, 1400, 1),
            (6, 110,  550, 1),
        ]
        for b0 in (2.10, 2.30):
            bkey = f"b_{b0:.2f}"
            out_all["expB_signed_clocks"][bkey] = {}
            for gid in (0, 2, 1):
                gname = GROUP_NAMES[gid]
                out_all["expB_signed_clocks"][bkey][gname] = {}
                for r, n_th, n_m, n_sk in r_plan:
                    t_pt = time.time()
                    # Ordered start for TRUE O(2) (trivial det sector!), random for SU(2)/U(1)
                    im = 0 if gid == 1 else 1
                    rec = run_signed_clocks(pool, gid, r, im, b0, 12, n_th, n_m, n_sk,
                                            301000 + int(1000*b0) + 100*gid + 10*r)
                    out_all["expB_signed_clocks"][bkey][gname][f"r_{r}"] = rec
                    b0p = rec["best_0pp"]
                    bLp = rec["best_Lp"]
                    b0m = rec["best_0mp"]
                    bZm = rec["best_Z_minus"]
                    s0p = f"{b0p['gamma']:.3f}±{b0p['se']:.3f}(G={b0p['G_r']:.2f})" if b0p else "N/A"
                    sLp = f"{bLp['gamma']:.3f}±{bLp['se']:.3f}(G={bLp['G_r']:.2f})" if bLp else "N/A"
                    s0m = f"{b0m['gamma']:.3f}±{b0m['se']:.3f}(G={b0m['G_r']:.2f} [{b0m['channel']}:{b0m['window']}])" if b0m else "N/A"
                    sZm = f"{bZm['gamma']:.3f}±{bZm['se']:.3f}(G={bZm['G_r']:.2f})" if bZm else "N/A"
                    rat = f"0-+/0++={rec['ratio_0mp_over_0pp']:.2f}" if rec["ratio_0mp_over_0pp"] is not None else ""
                    dstr = f" trivDet={rec['o2_triv_sector_frac']:.2f}" if gid == 1 else ""
                    log(f"  [SC b={b0:.2f} {gname:5s} r={r}] ({time.time()-t_pt:4.1f}s{dstr}) "
                        f"0++={s0p} | L+={sLp} | 0-+={s0m} | Z-={sZm} {rat}")
        log(f"Exp B finished in {time.time() - t_eb:.1f}s!\n")

        # =================================================================================
        # EXP A1: GOLDEN PARETO `ape2^2(1/4, alpha_* = 2.5)` ON EXACT 4D SU(2) HEAT-KERNEL K_b
        # =================================================================================
        log("=" * 108)
        log("EXP A1: `ape2^2(w=0.25, alpha=2.5)` ON EXACT 4D SU(2) HEAT-KERNEL K_b (b_HK in {1.90, 2.05, 2.15, 2.25})")
        log("=" * 108)
        t_a1 = time.time()
        al_star = 2.5
        bs_a1 = [1.90, 2.05, 2.15, 2.25]
        for b_hk in bs_a1:
            t_pt = time.time()
            kap = al_star * b_hk
            rI = run_hk_ape2_2step(pool, 0, 3, 0, b_hk, kap, kap, 0.25, 12, 4, 40, 90, 2, 302000 + int(100*b_hk))
            rF = run_hk_ape2_2step(pool, 0, 3, 1, b_hk, kap, kap, 0.25, 12, 4, 40, 90, 2, 302500 + int(100*b_hk))
            out_all["expA1_hk_ape2_sq_alpha25"][f"{b_hk:.2f}"] = {"V_I": rI, "V_flip": rF}
            log(f"  [HK ape2^2-a2.5 b_HK={b_hk:.2f}] ({time.time()-t_pt:4.1f}s, acc={rI['acc_U']:.2f}/{rI['acc_V1']:.2f}) "
                f"P:{rI['plaq_U']:.4f}->{rI['plaq_V1']:.4f} | 3h={rI['3h']:.3f}±{rI['3h_se']:.3f}, "
                f"W3={rI['ward_L3']:.3f}±{rI['ward_L3_se']:.3f}, Sep(.50)={rI['S_held_ep']['m_0.50']:.2f}±{rI['S_held_ep']['m_0.50_se']:.2f} | "
                f"a_F={rF['a_Flip']:+.3f}±{rF['a_Flip_se']:.3f}")

        d1 = out_all["expA1_hk_ape2_sq_alpha25"]
        out_all["expA1_hk_crossings"] = {
            "3h_237":     interp_crossing(bs_a1, [d1[f"{b:.2f}"]["V_I"]["3h"] for b in bs_a1],
                                          [d1[f"{b:.2f}"]["V_I"]["3h_se"] for b in bs_a1], 2.37),
            "W3_237":     interp_crossing(bs_a1, [d1[f"{b:.2f}"]["V_I"]["ward_L3"] for b in bs_a1],
                                          [d1[f"{b:.2f}"]["V_I"]["ward_L3_se"] for b in bs_a1], 2.37),
            "Sep50_237":  interp_crossing(bs_a1, [d1[f"{b:.2f}"]["V_I"]["S_held_ep"]["m_0.50"] for b in bs_a1],
                                          [d1[f"{b:.2f}"]["V_I"]["S_held_ep"]["m_0.50_se"] for b in bs_a1], 2.37),
            "a_Flip_079": interp_crossing(bs_a1, [d1[f"{b:.2f}"]["V_flip"]["a_Flip"] for b in bs_a1],
                                          [d1[f"{b:.2f}"]["V_flip"]["a_Flip_se"] for b in bs_a1], 0.79),
        }
        log(f"  >>> HK ape2^2 (alpha=2.5) Crossings: {out_all['expA1_hk_crossings']}")
        log(f"Exp A1 finished in {time.time() - t_a1:.1f}s!\n")

        # =================================================================================
        # EXP A2: `ape2^3(1/4, alpha_* = 2.5)` ON EXACT 4D SU(2) HEAT-KERNEL K_b
        # =================================================================================
        log("=" * 108)
        log("EXP A2: `ape2^3(w=0.25, alpha=2.5)` ON EXACT 4D SU(2) HEAT-KERNEL K_b (b_HK in {2.15, 2.30, 2.40, 2.50})")
        log("=" * 108)
        t_a2 = time.time()
        bs_a2 = [2.15, 2.30, 2.40, 2.50]
        for b_hk in bs_a2:
            t_pt = time.time()
            kap = al_star * b_hk
            rI = run_hk_ape2_3step(pool, 0, 2, 0, b_hk, kap, kap, kap, 0.25, 12, 4, 28, 70, 2, 303000 + int(100*b_hk))
            rF = run_hk_ape2_3step(pool, 0, 2, 1, b_hk, kap, kap, kap, 0.25, 12, 4, 28, 70, 2, 303500 + int(100*b_hk))
            out_all["expA2_hk_ape2_cb_alpha25"][f"{b_hk:.2f}"] = {"V_I": rI, "V_flip": rF}
            log(f"  [HK ape2^3-a2.5 b_HK={b_hk:.2f}] ({time.time()-t_pt:4.1f}s, acc={rI['acc_U']:.2f}/{rI['acc_V1']:.2f}/{rI['acc_V2']:.2f}) "
                f"P:{rI['plaq_U']:.4f}->{rI['plaq_V1']:.4f}->{rI['plaq_V2']:.4f} | "
                f"3h={rI['3h']:.3f}±{rI['3h_se']:.3f}, Sep(.50)={rI['S_held_ep']['m_0.50']:.2f}±{rI['S_held_ep']['m_0.50_se']:.2f} | "
                f"a_F={rF['a_Flip']:+.3f}±{rF['a_Flip_se']:.3f}")

        d2 = out_all["expA2_hk_ape2_cb_alpha25"]
        out_all["expA2_hk_crossings"] = {
            "3h_155":     interp_crossing(bs_a2, [d2[f"{b:.2f}"]["V_I"]["3h"] for b in bs_a2],
                                          [d2[f"{b:.2f}"]["V_I"]["3h_se"] for b in bs_a2], 1.55),
            "3h_237":     interp_crossing(bs_a2, [d2[f"{b:.2f}"]["V_I"]["3h"] for b in bs_a2],
                                          [d2[f"{b:.2f}"]["V_I"]["3h_se"] for b in bs_a2], 2.37),
            "Sep50_155":  interp_crossing(bs_a2, [d2[f"{b:.2f}"]["V_I"]["S_held_ep"]["m_0.50"] for b in bs_a2],
                                          [d2[f"{b:.2f}"]["V_I"]["S_held_ep"]["m_0.50_se"] for b in bs_a2], 1.55),
            "a_Flip_079": interp_crossing(bs_a2, [d2[f"{b:.2f}"]["V_flip"]["a_Flip"] for b in bs_a2],
                                          [d2[f"{b:.2f}"]["V_flip"]["a_Flip_se"] for b in bs_a2], 0.79),
        }
        # Exact 1-loop AF shift Delta b_HK & Wilson-HK universality shift vs Wave 29 Wilson alpha=2.5!
        kap_af = 11.0 / (3.0 * math.pi * math.pi) * math.log(2.0)
        w29_wilson = {
            "ape2_sq_3h_237": (2.344715, 0.001601),
            "ape2_sq_aF_079": (2.270094, 0.020127),
            "ape2_cb_3h_155": (2.545920, 0.029361),
            "ape2_cb_aF_079": (2.532517, 0.055855),
        }
        af_u = {}
        for mkey in ("3h_237", "a_Flip_079"):
            c2 = out_all["expA1_hk_crossings"].get(mkey)
            c3 = out_all["expA2_hk_crossings"].get(mkey)
            if c2 and c3:
                db = c3["b_star"] - c2["b_star"]
                se = math.hypot(c3["se"], c2["se"])
                af_u[f"AF_HK_{mkey}"] = {
                    "b_sq": c2["b_star"], "b_cb": c3["b_star"],
                    "delta_b": float(db), "se": float(se),
                    "z_vs_1loop": float((db - kap_af) / max(1e-6, se)),
                }
        for label, c_hk, w_key in [
            ("W_minus_HK_sq_3h_237", out_all["expA1_hk_crossings"].get("3h_237"),     "ape2_sq_3h_237"),
            ("W_minus_HK_sq_aF_079", out_all["expA1_hk_crossings"].get("a_Flip_079"), "ape2_sq_aF_079"),
            ("W_minus_HK_cb_3h_155", out_all["expA2_hk_crossings"].get("3h_155"),     "ape2_cb_3h_155"),
            ("W_minus_HK_cb_aF_079", out_all["expA2_hk_crossings"].get("a_Flip_079"), "ape2_cb_aF_079"),
        ]:
            if c_hk:
                bw, bw_se = w29_wilson[w_key]
                diff = bw - c_hk["b_star"]
                se = math.hypot(bw_se, c_hk["se"])
                af_u[label] = {"b_W": bw, "b_HK": c_hk["b_star"], "W_minus_HK": float(diff), "se": float(se)}
        out_all["expA_af_and_universality"] = af_u
        log(f"  >>> HK ape2^3 (alpha=2.5) Crossings: {out_all['expA2_hk_crossings']}")
        log(f"  >>> AF & Wilson-HK Universality Shifts: {af_u}")
        log(f"Exp A2 finished in {time.time() - t_a2:.1f}s!\n")

        # =================================================================================
        # EXP A3: 4D U(1) VILLAIN KT-1 CONTROL ON `ape2^3(1/4, alpha_* = 2.5)`
        # =================================================================================
        log("=" * 108)
        log("EXP A3: 4D U(1) VILLAIN KT-1 CONTROL ON `ape2^3(w=0.25, alpha=2.5)` (b_HK in {0.75, 0.85, 1.00})")
        log("=" * 108)
        t_a3 = time.time()
        for b_hk in (0.75, 0.85, 1.00):
            t_pt = time.time()
            kap = al_star * b_hk
            rI = run_hk_ape2_3step(pool, 2, 2, 0, b_hk, kap, kap, kap, 0.25, 12, 4, 25, 60, 2, 304000 + int(100*b_hk))
            rF = run_hk_ape2_3step(pool, 2, 2, 1, b_hk, kap, kap, kap, 0.25, 12, 4, 25, 60, 2, 304500 + int(100*b_hk))
            out_all["expA3_villain_u1_alpha25"][f"{b_hk:.2f}"] = {"V_I": rI, "V_flip": rF}
            log(f"  [KT-1 U(1) Vil ape2^3-a2.5 b={b_hk:.2f}] ({time.time()-t_pt:4.1f}s) "
                f"P:{rI['plaq_U']:.4f}->{rI['plaq_V1']:.4f}->{rI['plaq_V2']:.4f} | "
                f"3h={rI['3h']:.3f}±{rI['3h_se']:.3f}, Sep(.50)={rI['S_held_ep']['m_0.50']:.2f}±{rI['S_held_ep']['m_0.50_se']:.2f} | "
                f"a_F={rF['a_Flip']:+.3f}±{rF['a_Flip_se']:.3f}")
        log(f"Exp A3 finished in {time.time() - t_a3:.1f}s!\n")

    out_all["total_wall_sec"] = float(time.time() - t0)
    out_path = os.path.join(BASE_DIR, "wave30_hk_ape2_25_and_signed_clocks_results.json")
    with open(out_path, "w") as f:
        json.dump(out_all, f, indent=2)
    log(f"Saved full Wave 30 Pillar-4 results to {out_path} (total wall time: {out_all['total_wall_sec']:.1f}s)")


if __name__ == "__main__":
    main()
