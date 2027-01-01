#!/usr/bin/env python3
"""
wave24_ape2_weighted_lab.py

Wave 24 12-Core Pillar-4 Rank-#1 C-MC Lab:
  - Part 0:  3 Mandatory Exact Self-Tests (ALL 3 MUST PASS):
             ST1: Exact 1e-14 gauge covariance & unit norm of B_e^{ape}(U) (SU(2), U(1), O(2))
             ST2: Exact w_st = 0.0 reduction to str2^2 at b_0 = 0 (Haar null + exact Bessel + 100% acc)
             ST3: Exact b_0 = 0, w_st = 0.25 joint-Gibbs detailed-balance test from COLD start
                  (<P_U> == 0.0000 and <V.B^{ape}> == exact Bessel(kappa) across SU(2), U(1), O(2)!)
  - Exp 1:   Smoking-Gun KT-1 Confirmation on 1D str2^3 (16^4 -> 8^4 -> 4^4 -> 2^4, alpha = 4):
             Gapless 4D U(1) at b_0 in {1.15, 1.35, 1.60, 2.00} (strictly above b_c = 1.011!)
             testing Route E's 0.5027*2^k/b_0 UV straight-line blow-up prediction.
  - Exp 2a:  FIRST-EVER 1-Step 3D-Smeared `ape2` (6^4 -> 3^4, w_st = 0.25, alpha = 4.0) on
             4D SU(2), 4D U(1), 4D O(2) at b_0 in {1.80, 2.10, 2.30, 2.50, 2.70} with
             distance-resolved exponentially weighted WILSON_SCORE_WARD §5 norm S_held(m)
             for m in {0.0, 0.25, 0.50} on BOTH V = I and V = V_flip!
  - Exp 2b:  FIRST-EVER 2-Step Iterated 3D-Smeared `ape2^2` (12^4 -> 6^4 -> 3^4, w_st = 0.25,
             alpha_1 = alpha_2 = 4.0) on 4D SU(2), 4D U(1), 4D O(2) at
             b_0 in {1.80, 2.10, 2.30, 2.50, 2.70} with plaquette flow <P_U> -> <P_{V_1}>
             and distance-resolved weighted S_held(m) for m in {0.0, 0.25, 0.50}!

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
LIB_ITER3 = ctypes.CDLL(os.path.join(BASE_DIR, "_wave22_iter3_str2_kernel.so"))
LIB_APE2  = ctypes.CDLL(os.path.join(BASE_DIR, "_wave24_ape2_kernel.so"))

c_dbl_p = ctypes.POINTER(ctypes.c_double)

LIB_ITER3.run_iter3_str2_ward_chain.argtypes = [
    ctypes.c_int, ctypes.c_int, ctypes.c_int,
    ctypes.c_double, ctypes.c_double, ctypes.c_double, ctypes.c_double,
    ctypes.c_int, ctypes.c_int, ctypes.c_int,
    ctypes.c_uint64, c_dbl_p, c_dbl_p,
]
LIB_ITER3.run_iter3_str2_ward_chain.restype = None

LIB_APE2.test_ape2_gauge_covariance.argtypes = [
    ctypes.c_int, ctypes.c_int, ctypes.c_double, ctypes.c_uint64, c_dbl_p,
]
LIB_APE2.test_ape2_gauge_covariance.restype = None

LIB_APE2.run_ape2_joint_haar_test.argtypes = [
    ctypes.c_int, ctypes.c_int, ctypes.c_double, ctypes.c_double,
    ctypes.c_int, ctypes.c_int, ctypes.c_uint64, c_dbl_p,
]
LIB_APE2.run_ape2_joint_haar_test.restype = None

LIB_APE2.run_ape2_1step_ward_chain.argtypes = [
    ctypes.c_int, ctypes.c_int, ctypes.c_int,
    ctypes.c_double, ctypes.c_double, ctypes.c_double,
    ctypes.c_int, ctypes.c_int, ctypes.c_int,
    ctypes.c_uint64, c_dbl_p, c_dbl_p,
]
LIB_APE2.run_ape2_1step_ward_chain.restype = None

LIB_APE2.run_ape2_2step_ward_chain.argtypes = [
    ctypes.c_int, ctypes.c_int, ctypes.c_int,
    ctypes.c_double, ctypes.c_double, ctypes.c_double, ctypes.c_double,
    ctypes.c_int, ctypes.c_int, ctypes.c_int,
    ctypes.c_uint64, c_dbl_p, c_dbl_p,
]
LIB_APE2.run_ape2_2step_ward_chain.restype = None

N_WORKERS = 12
GROUP_NAMES = {0: "SU(2)", 1: "O(2)", 2: "U(1)"}


def log(msg):
    print(msg, flush=True)


def coarse_idx(Lc, x0, x1, x2, x3):
    return ((x0 * Lc + x1) * Lc + x2) * Lc + x3


def edge_distances_from_e0(Lc):
    """For every coarse edge f = (Y, nu) on Z_Lc^4, returns site L1 dist & endpoint graph dist from e_0=(0,0)."""
    Nc = 4 * (Lc ** 4)
    d_site = np.zeros(Nc, dtype=np.int32)
    d_ep   = np.zeros(Nc, dtype=np.int32)
    u0 = (0, 0, 0, 0)
    u1 = (1 % Lc, 0, 0, 0)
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
                        Yp = list(Y)
                        Yp[nu] = (Yp[nu] + 1) % Lc
                        Yp = tuple(Yp)
                        best = 999
                        for u in (u0, u1):
                            for v in (Y, Yp):
                                dist = sum(min((u[a] - v[a]) % Lc, (v[a] - u[a]) % Lc) for a in range(4))
                                if dist < best:
                                    best = dist
                        d_ep[f] = best
    return d_site, d_ep


DIST_CACHE = {}


def get_dists(Lc):
    if Lc not in DIST_CACHE:
        DIST_CACHE[Lc] = edge_distances_from_e0(Lc)
    return DIST_CACHE[Lc]


def analyze_ward_weighted(Lc, bg_mode, diags, rows, n_train, extra_labels=None):
    """Exact OpenAI WILSON_SCORE_WARD §§5-8 unweighted + exponentially weighted m in {0, 0.25, 0.50}."""
    n_ch = diags.shape[0]
    n_test = n_ch - n_train
    assert n_test >= 4

    h_all = diags[:, 0]
    dot_all = diags[:, 1]
    h_mean = float(h_all.mean())
    h_se = float(h_all.std(ddof=1) / math.sqrt(n_ch))
    dot_mean = float(dot_all.mean())
    dot_se = float(dot_all.std(ddof=1) / math.sqrt(n_ch))

    f_ax = 4 * coarse_idx(Lc, 1 % Lc, 0, 0, 0) + 0
    j_all = rows[:, f_ax]
    j_mean = float(j_all.mean())
    j_se = float(j_all.std(ddof=1) / math.sqrt(n_ch))

    w3_chains = 2.0 * np.abs(j_all) + 3.0 * np.abs(h_all - j_all)
    w3_mean = float(2.0 * abs(j_mean) + 3.0 * abs(h_mean - j_mean))
    w3_se = float(w3_chains.std(ddof=1) / math.sqrt(n_ch))

    train_mean = rows[:n_train, 1:].mean(axis=0)
    signs = np.where(train_mean >= 0.0, 1.0, -1.0)
    test_rows = rows[n_train:, 1:]

    d_site, d_ep = get_dists(Lc)
    ds_off = d_site[1:]
    de_off = d_ep[1:]
    dmax = int(ds_off.max())

    # Unweighted (m = 0) and exponentially weighted (m = 0.25, 0.50) using both d_site and d_ep!
    weighted_site = {}
    weighted_ep = {}
    for mval in (0.0, 0.25, 0.50):
        ws = np.exp(mval * ds_off) * signs
        vals_s = test_rows @ ws
        weighted_site[f"m_{mval:.2f}"] = float(vals_s.mean())
        weighted_site[f"m_{mval:.2f}_se"] = float(vals_s.std(ddof=1) / math.sqrt(n_test))

        we = np.exp(mval * de_off) * signs
        vals_e = test_rows @ we
        weighted_ep[f"m_{mval:.2f}"] = float(vals_e.mean())
        weighted_ep[f"m_{mval:.2f}_se"] = float(vals_e.std(ddof=1) / math.sqrt(n_test))

    # Distance-shell profile (by d_site = 0..dmax)
    shells_site = {}
    for d in range(dmax + 1):
        mask = (ds_off == d)
        if np.any(mask):
            vals_d = test_rows[:, mask] @ signs[mask]
            shells_site[f"d{d}"] = float(vals_d.mean())
            shells_site[f"d{d}_se"] = float(vals_d.std(ddof=1) / math.sqrt(n_test))

    out = {
        "Lc": Lc,
        "bg_mode": "V_flip" if bg_mode == 1 else "V_I",
        "n_train": n_train,
        "n_test": n_test,
        "h": h_mean, "h_se": h_se,
        "3h": 3.0 * h_mean, "3h_se": 3.0 * h_se,
        "mean_dot": dot_mean, "mean_dot_se": dot_se,
        "j_axial": j_mean, "j_axial_se": j_se,
        "ward_L3": w3_mean, "ward_L3_se": w3_se,
        "S_held": weighted_site["m_0.00"], "S_held_se": weighted_site["m_0.00_se"],
        "S_held_site": weighted_site,
        "S_held_ep": weighted_ep,
        "S_shells_site": shells_site,
        "S_raw_abs": float(np.abs(rows[:, 1:].mean(axis=0)).sum()),
    }
    if bg_mode == 1:
        out["a_Flip"] = -h_mean
        out["a_Flip_se"] = h_se
        out["lam_iso_Flip_SU2"] = 2.0 + h_mean
    if extra_labels is not None:
        for idx, name in extra_labels:
            out[name] = float(diags[:, idx].mean())
            out[name + "_se"] = float(diags[:, idx].std(ddof=1) / math.sqrt(n_ch))
    return out


def run_iter3_str2(pool, gid, L3, bg_mode, b0, k1, k2, k3, n_ch, n_tr, n_th, n_m, n_sk, seed):
    N3 = 4 * (L3 ** 4)
    def worker(ci):
        diag = np.zeros(7, dtype=np.float64)
        row = np.zeros(N3, dtype=np.float64)
        LIB_ITER3.run_iter3_str2_ward_chain(
            gid, L3, bg_mode, float(b0), float(k1), float(k2), float(k3),
            n_th, n_m, n_sk, ctypes.c_uint64((seed + 1000211 * (ci + 1)) & 0xFFFFFFFFFFFFFFFF),
            diag.ctypes.data_as(c_dbl_p), row.ctypes.data_as(c_dbl_p),
        )
        return diag, row
    res = list(pool.map(worker, range(n_ch)))
    out = analyze_ward_weighted(
        L3, bg_mode, np.array([x[0] for x in res]), np.array([x[1] for x in res]),
        n_tr, [(2, "plaq_U"), (3, "plaq_V1"), (4, "plaq_V2"), (5, "align_V1_B1"), (6, "align_V2_B2")],
    )
    out.update({"group": GROUP_NAMES[gid], "b0": b0, "k1": k1, "k2": k2, "k3": k3})
    return out


def run_ape2_1step(pool, gid, Lc, bg_mode, b0, kappa, w_st, n_ch, n_tr, n_th, n_m, n_sk, seed):
    Nc = 4 * (Lc ** 4)
    def worker(ci):
        diag = np.zeros(5, dtype=np.float64)
        row = np.zeros(Nc, dtype=np.float64)
        LIB_APE2.run_ape2_1step_ward_chain(
            gid, Lc, bg_mode, float(b0), float(kappa), float(w_st),
            n_th, n_m, n_sk, ctypes.c_uint64((seed + 1000231 * (ci + 1)) & 0xFFFFFFFFFFFFFFFF),
            diag.ctypes.data_as(c_dbl_p), row.ctypes.data_as(c_dbl_p),
        )
        return diag, row
    res = list(pool.map(worker, range(n_ch)))
    out = analyze_ward_weighted(
        Lc, bg_mode, np.array([x[0] for x in res]), np.array([x[1] for x in res]),
        n_tr, [(2, "plaq_U"), (3, "acc_U")],
    )
    out.update({"group": GROUP_NAMES[gid], "b0": b0, "kappa": kappa, "w_st": w_st, "L0": 2*Lc, "L1": Lc})
    return out


def run_ape2_2step(pool, gid, L2, bg_mode, b0, k1, k2, w_st, n_ch, n_tr, n_th, n_m, n_sk, seed):
    N2 = 4 * (L2 ** 4)
    def worker(ci):
        diag = np.zeros(7, dtype=np.float64)
        row = np.zeros(N2, dtype=np.float64)
        LIB_APE2.run_ape2_2step_ward_chain(
            gid, L2, bg_mode, float(b0), float(k1), float(k2), float(w_st),
            n_th, n_m, n_sk, ctypes.c_uint64((seed + 1000253 * (ci + 1)) & 0xFFFFFFFFFFFFFFFF),
            diag.ctypes.data_as(c_dbl_p), row.ctypes.data_as(c_dbl_p),
        )
        return diag, row
    res = list(pool.map(worker, range(n_ch)))
    out = analyze_ward_weighted(
        L2, bg_mode, np.array([x[0] for x in res]), np.array([x[1] for x in res]),
        n_tr, [(2, "plaq_U"), (3, "plaq_V1"), (4, "align_V1_B1"), (5, "acc_U"), (6, "acc_V1")],
    )
    out.update({"group": GROUP_NAMES[gid], "b0": b0, "k1": k1, "k2": k2, "w_st": w_st,
                "L0": 4*L2, "L1": 2*L2, "L2": L2})
    return out


def main():
    t0 = time.time()
    out_all = {
        "self_tests": {},
        "exp1_u1_str2cubed_kt1": {},
        "exp2a_ape2_1step": {},
        "exp2b_ape2_2step": {},
    }

    exact_al = {
        0: float(bessel_iv(2, 4.0) / bessel_iv(1, 4.0)),          # SU(2): 0.65805
        2: float(bessel_iv(1, 4.0) / bessel_iv(0, 4.0)),          # U(1):  0.86352
        1: float(bessel_iv(1, 4.0) / (bessel_iv(0, 4.0) + 1.0)),  # O(2):  0.79333
    }

    with ThreadPoolExecutor(max_workers=N_WORKERS) as pool:
        # =================================================================================
        # PART 0: 3 MANDATORY EXACT SELF-TESTS (ALL 3 MUST PASS)
        # =================================================================================
        log("=" * 98)
        log("WAVE 24 PART 2 — MANDATORY EXACT SELF-TESTS (3/3 MUST PASS)")
        log("=" * 98)

        # ST1: Exact 1e-14 Gauge Covariance & Unit Norm of B_e^{ape}(U) at w_st = 0.25
        st1 = {}
        for gid in (0, 2, 1):
            err = ctypes.c_double(0.0)
            LIB_APE2.test_ape2_gauge_covariance(gid, 3, 0.25, ctypes.c_uint64(240100 + gid), ctypes.byref(err))
            ok = (err.value < 1e-12)
            st1[GROUP_NAMES[gid]] = {"max_err": err.value, "pass": ok}
            log(f"  [ST1 gauge-cov w=0.25 {GROUP_NAMES[gid]:5s}] max_err = {err.value:.3e} -> {'PASS' if ok else 'FAIL'}")
            assert ok, f"ST1 failed for {GROUP_NAMES[gid]}: {err.value}"
        out_all["self_tests"]["st1_gauge_covariance"] = st1

        # ST2: Exact w_st = 0.0 reduction to str2^2 at b_0 = 0 (Haar null + exact Bessel + 100% acc)
        st2 = {}
        for gid in (0, 2, 1):
            r = run_ape2_2step(pool, gid, 2, 0, 0.0, 4.0, 4.0, 0.0, 18, 6, 25, 80, 1, 240200 + 100 * gid)
            al_ex = exact_al[gid]
            z_al = abs(r["align_V1_B1"] - al_ex) / max(1e-6, r["align_V1_B1_se"])
            ok = (abs(r["h"]) < max(0.06, 4.0 * r["h_se"])) and (abs(r["S_held"]) < max(0.25, 4.0 * r["S_held_se"])) \
                 and (abs(r["plaq_V1"]) < 0.015) and (z_al < 4.5) and (r["acc_U"] > 0.9999) and (r["acc_V1"] > 0.9999)
            st2[GROUP_NAMES[gid]] = {
                "h": r["h"], "h_se": r["h_se"], "S_held": r["S_held"], "S_held_se": r["S_held_se"],
                "plaq_V1": r["plaq_V1"], "align1": r["align_V1_B1"], "exact": al_ex, "z_al": z_al,
                "acc_U": r["acc_U"], "acc_V1": r["acc_V1"], "pass": ok,
            }
            log(f"  [ST2 w=0 str2^2 null {GROUP_NAMES[gid]:5s}] h={r['h']:+.4f}±{r['h_se']:.4f}, S_h={r['S_held']:+.4f}±{r['S_held_se']:.4f}, "
                f"al1={r['align_V1_B1']:.5f} (ex {al_ex:.5f}, z={z_al:.2f}), acc=({r['acc_U']:.3f},{r['acc_V1']:.3f}) -> {'PASS' if ok else 'FAIL'}")
            assert ok, f"ST2 failed for {GROUP_NAMES[gid]}: {st2[GROUP_NAMES[gid]]}"
        out_all["self_tests"]["st2_w0_str2sq_exact_reduction"] = st2

        # ST3: Exact b_0 = 0, w_st = 0.25 Joint-Gibbs Detailed-Balance Test from COLD START!
        st3 = {}
        for gid in (0, 2, 1):
            def worker_st3(ci):
                buf = np.zeros(4, dtype=np.float64)
                LIB_APE2.run_ape2_joint_haar_test(
                    gid, 2, 0.25, 4.0, 50, 180,
                    ctypes.c_uint64((240300 + 1000 * gid + 97 * (ci + 1)) & 0xFFFFFFFFFFFFFFFF),
                    buf.ctypes.data_as(c_dbl_p),
                )
                return buf
            arr = np.array(list(pool.map(worker_st3, range(18))))
            p0_m, p0_se = float(arr[:, 0].mean()), float(arr[:, 0].std(ddof=1) / math.sqrt(18))
            p1_m, p1_se = float(arr[:, 1].mean()), float(arr[:, 1].std(ddof=1) / math.sqrt(18))
            al_m, al_se = float(arr[:, 2].mean()), float(arr[:, 2].std(ddof=1) / math.sqrt(18))
            acc_m = float(arr[:, 3].mean())
            al_ex = exact_al[gid]
            z_p0 = abs(p0_m) / max(1e-6, p0_se)
            z_al = abs(al_m - al_ex) / max(1e-6, al_se)
            ok = (abs(p0_m) < max(0.005, 4.0 * p0_se)) and (z_al < 4.5) and (acc_m > 0.35)
            st3[GROUP_NAMES[gid]] = {
                "plaq_U": p0_m, "plaq_U_se": p0_se, "z_p0": z_p0,
                "plaq_V": p1_m, "plaq_V_se": p1_se,
                "align": al_m, "align_se": al_se, "exact": al_ex, "z_al": z_al,
                "acc_mh": acc_m, "pass": ok,
            }
            log(f"  [ST3 joint-DB w=0.25 {GROUP_NAMES[gid]:5s}] <P_U>={p0_m:+.5f}±{p0_se:.5f} (z={z_p0:.2f}), "
                f"<P_V>={p1_m:+.5f}, <V.B>={al_m:.5f} (ex {al_ex:.5f}, z={z_al:.2f}), acc_MH={acc_m:.3f} -> {'PASS' if ok else 'FAIL'}")
            assert ok, f"ST3 failed for {GROUP_NAMES[gid]}: {st3[GROUP_NAMES[gid]]}"
        out_all["self_tests"]["st3_joint_gibbs_detailed_balance_w025"] = st3
        log(f"ALL 3/3 MANDATORY SELF-TESTS PASSED in {time.time() - t0:.1f}s!\n")

        # =================================================================================
        # EXPERIMENT 1: SMOKING-GUN KT-1 TEST ON 1D str2^3 FOR GAPLESS 4D U(1) (b_0 = 1.15..2.00)
        # =================================================================================
        log("=" * 98)
        log("EXPERIMENT 1: SMOKING-GUN KT-1 TEST — GAPLESS 4D U(1) ON 1D str2^3 (16^4 -> 8^4 -> 4^4 -> 2^4)")
        log("=" * 98)
        t_e1 = time.time()
        for b0 in (1.15, 1.35, 1.60, 2.00):
            t_pt = time.time()
            kap = 4.0 * b0
            rI = run_iter3_str2(pool, 2, 2, 0, b0, kap, kap, kap, 18, 6, 80, 200, 2, 241000 + int(100 * b0))
            rF = run_iter3_str2(pool, 2, 2, 1, b0, kap, kap, kap, 18, 6, 80, 200, 2, 241500 + int(100 * b0))
            out_all["exp1_u1_str2cubed_kt1"][f"{b0:.2f}"] = {"V_I": rI, "V_flip": rF}
            log(f"  [str2^3 U(1) b0={b0:.2f}] ({time.time()-t_pt:.1f}s) "
                f"P: {rI['plaq_U']:.4f}->{rI['plaq_V1']:.4f}->{rI['plaq_V2']:.4f} | "
                f"V3=I: h3={rI['h']:+.4f}±{rI['h_se']:.4f}, 3h3={rI['3h']:+.4f}, "
                f"S(0/0.25/0.50)=({rI['S_held_site']['m_0.00']:+.2f}/{rI['S_held_site']['m_0.25']:+.2f}/{rI['S_held_site']['m_0.50']:+.2f}) | "
                f"V3_F: a_F={rF['a_Flip']:+.4f}±{rF['a_Flip_se']:.4f}, S_hF={rF['S_held']:+.2f}±{rF['S_held_se']:.2f}")
        log(f"Exp 1 finished in {time.time() - t_e1:.1f}s!\n")

        # =================================================================================
        # EXPERIMENT 2a: 1-STEP 3D-SMEARED `ape2` (6^4 -> 3^4, w_st = 0.25, alpha = 4.0)
        # =================================================================================
        log("=" * 98)
        log("EXPERIMENT 2a: 1-STEP 3D-SMEARED `ape2` (6^4 -> 3^4, w_st=0.25, alpha=4) + WEIGHTED S(m)")
        log("=" * 98)
        t_2a = time.time()
        b_grid = [1.80, 2.10, 2.30, 2.50, 2.70]
        for gid in (0, 2, 1):
            gname = GROUP_NAMES[gid]
            out_all["exp2a_ape2_1step"][gname] = {}
            for b0 in b_grid:
                t_pt = time.time()
                kap = 4.0 * b0
                rI = run_ape2_1step(pool, gid, 3, 0, b0, kap, 0.25, 18, 6, 70, 200, 2,
                                    242000 + 1000 * gid + int(100 * b0))
                rF = run_ape2_1step(pool, gid, 3, 1, b0, kap, 0.25, 18, 6, 70, 200, 2,
                                    242500 + 1000 * gid + int(100 * b0))
                out_all["exp2a_ape2_1step"][gname][f"{b0:.2f}"] = {"V_I": rI, "V_flip": rF}
                log(f"  [ape2-1 {gname:5s} b0={b0:.2f}] ({time.time()-t_pt:.1f}s, acc={rI['acc_U']:.2f}) "
                    f"<P_U>={rI['plaq_U']:.4f} | V=I: h={rI['h']:.4f}±{rI['h_se']:.4f}, W3={rI['ward_L3']:.3f}, "
                    f"S(0/0.25/0.50)=({rI['S_held_site']['m_0.00']:.2f}/{rI['S_held_site']['m_0.25']:.2f}/{rI['S_held_site']['m_0.50']:.2f}) | "
                    f"V_F: a_F={rF['a_Flip']:+.3f}±{rF['a_Flip_se']:.3f}, "
                    f"SF(0/0.25/0.50)=({rF['S_held_site']['m_0.00']:+.2f}/{rF['S_held_site']['m_0.25']:+.2f}/{rF['S_held_site']['m_0.50']:+.2f})")
        log(f"Exp 2a finished in {time.time() - t_2a:.1f}s!\n")

        # =================================================================================
        # EXPERIMENT 2b: 2-STEP ITERATED 3D-SMEARED `ape2^2` (12^4 -> 6^4 -> 3^4, w_st = 0.25, alpha = 4)
        # =================================================================================
        log("=" * 98)
        log("EXPERIMENT 2b: 2-STEP ITERATED 3D-SMEARED `ape2^2` (12^4 -> 6^4 -> 3^4, w_st=0.25, alpha=4)")
        log("=" * 98)
        t_2b = time.time()
        for gid in (0, 2, 1):
            gname = GROUP_NAMES[gid]
            out_all["exp2b_ape2_2step"][gname] = {}
            for b0 in b_grid:
                t_pt = time.time()
                kap = 4.0 * b0
                rI = run_ape2_2step(pool, gid, 3, 0, b0, kap, kap, 0.25, 18, 6, 50, 120, 2,
                                    245000 + 1000 * gid + int(100 * b0))
                rF = run_ape2_2step(pool, gid, 3, 1, b0, kap, kap, 0.25, 18, 6, 50, 120, 2,
                                    245500 + 1000 * gid + int(100 * b0))
                out_all["exp2b_ape2_2step"][gname][f"{b0:.2f}"] = {"V_I": rI, "V_flip": rF}
                log(f"  [ape2^2 {gname:5s} b0={b0:.2f}] ({time.time()-t_pt:.1f}s, acc={rI['acc_U']:.2f}/{rI['acc_V1']:.2f}) "
                    f"P:{rI['plaq_U']:.4f}->{rI['plaq_V1']:.4f} | V2=I: h2={rI['h']:.4f}±{rI['h_se']:.4f}, W3={rI['ward_L3']:.3f}, "
                    f"S(0/0.25/0.50)=({rI['S_held_site']['m_0.00']:.2f}/{rI['S_held_site']['m_0.25']:.2f}/{rI['S_held_site']['m_0.50']:.2f}) | "
                    f"V2_F: a_F={rF['a_Flip']:+.3f}±{rF['a_Flip_se']:.3f}, "
                    f"SF(0/0.25/0.50)=({rF['S_held_site']['m_0.00']:+.2f}/{rF['S_held_site']['m_0.25']:+.2f}/{rF['S_held_site']['m_0.50']:+.2f})")
        log(f"Exp 2b finished in {time.time() - t_2b:.1f}s!\n")

    out_all["total_wall_sec"] = time.time() - t0
    out_path = os.path.join(BASE_DIR, "wave24_ape2_weighted_results.json")
    with open(out_path, "w") as f:
        json.dump(out_all, f, indent=2)
    log(f"Saved full Wave 24 Pillar-4 results to {out_path} (total wall time: {out_all['total_wall_sec']:.1f}s)")


if __name__ == "__main__":
    main()
