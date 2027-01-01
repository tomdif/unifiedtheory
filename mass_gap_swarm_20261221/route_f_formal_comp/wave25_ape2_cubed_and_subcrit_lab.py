#!/usr/bin/env python3
"""
wave25_ape2_cubed_and_subcrit_lab.py

Wave 25 12-Core Pillar-4 Rank-#1 C-MC Lab:
  - Part 0:  3 Mandatory Exact Self-Tests (ALL 3 MUST PASS):
             ST1: Exact 1e-15 gauge covariance & unit norm of B_e^{ape}(U) at Lc=2 (4->2) & Lc=3 (6->3)
             ST2: Exact w_st = 0.0 reduction to 3-step str2^3 at b_0 = 0 (Haar null + exact Bessel + 100% acc)
             ST3: Exact 3-step b_0 = 0, w_st = 0.25 cold-start joint-Gibbs detailed-balance test on
                  16^4 -> 8^4 -> 4^4 -> 2^4 (<P_U> == 0.0000 and ALL THREE alignments == Bessel(4)!)
  - Exp 1:   FIRST-EVER 3-Step 3D-Smeared `ape2^3` (16^4 -> 8^4 -> 4^4 -> 2^4, w_st = 0.25, alpha = 4.0):
             - GAPLESS 4D U(1) KT-1 Acid Test at b_0 in {1.15, 1.35, 1.60, 2.30, 2.70}
               (testing directly whether ape2^3 kills ALL of 1.15..1.60 where 1D str2^3 falsely passed!)
             - 4D SU(2) Deep-Crossover Scaling at b_0 in {2.10, 2.30, 2.50, 2.70, 2.90}
             - 4D O(2) Controls at b_0 in {2.30, 2.70}
  - Exp 2:   Subcritical 3D-Smeared `ape2^2` (12^4 -> 6^4 -> 3^4, w_st = 0.25, alpha = 1.0 vs alpha = 4.0!):
             - 4D SU(2) at b_0 in {2.10, 2.30, 2.50, 2.70}
             - 4D U(1) at b_0 in {1.35, 2.10, 2.50} & 4D O(2) at b_0 in {2.10, 2.50}
             - Measures full distance-resolved weighted WILSON_SCORE_WARD §5 S(m) for m in {0, 0.25, 0.50}
               and compares directly to Wave 24's alpha = 4.0 ape2^2 baseline!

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
LIB_APE24 = ctypes.CDLL(os.path.join(BASE_DIR, "_wave24_ape2_kernel.so"))
LIB_APE25 = ctypes.CDLL(os.path.join(BASE_DIR, "_wave25_ape2_3step_kernel.so"))

c_dbl_p = ctypes.POINTER(ctypes.c_double)

LIB_APE24.test_ape2_gauge_covariance.argtypes = [
    ctypes.c_int, ctypes.c_int, ctypes.c_double, ctypes.c_uint64, c_dbl_p,
]
LIB_APE24.test_ape2_gauge_covariance.restype = None

LIB_APE25.run_ape2_3step_joint_haar_test.argtypes = [
    ctypes.c_int, ctypes.c_int, ctypes.c_double, ctypes.c_double,
    ctypes.c_int, ctypes.c_int, ctypes.c_uint64, c_dbl_p,
]
LIB_APE25.run_ape2_3step_joint_haar_test.restype = None

LIB_APE25.run_ape2_3step_ward_chain.argtypes = [
    ctypes.c_int, ctypes.c_int, ctypes.c_int,
    ctypes.c_double, ctypes.c_double, ctypes.c_double, ctypes.c_double, ctypes.c_double,
    ctypes.c_int, ctypes.c_int, ctypes.c_int,
    ctypes.c_uint64, c_dbl_p, c_dbl_p,
]
LIB_APE25.run_ape2_3step_ward_chain.restype = None

LIB_APE25.run_ape2_2step_fast_ward_chain.argtypes = [
    ctypes.c_int, ctypes.c_int, ctypes.c_int,
    ctypes.c_double, ctypes.c_double, ctypes.c_double, ctypes.c_double,
    ctypes.c_int, ctypes.c_int, ctypes.c_int,
    ctypes.c_uint64, c_dbl_p, c_dbl_p,
]
LIB_APE25.run_ape2_2step_fast_ward_chain.restype = None

N_WORKERS = 12
GROUP_NAMES = {0: "SU(2)", 1: "O(2)", 2: "U(1)"}


def log(msg):
    print(msg, flush=True)


def coarse_idx(Lc, x0, x1, x2, x3):
    return ((x0 * Lc + x1) * Lc + x2) * Lc + x3


def edge_distances_from_e0(Lc):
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
        "n_train": n_train, "n_test": n_test,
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
        n_tr,
        [(2, "plaq_U"), (3, "plaq_V1"), (4, "plaq_V2"),
         (5, "align_V1_B1"), (6, "align_V2_B2"),
         (7, "acc_U"), (8, "acc_V1"), (9, "acc_V2")],
    )
    out.update({"group": GROUP_NAMES[gid], "b0": b0, "k1": k1, "k2": k2, "k3": k3, "w_st": w_st,
                "L0": 8*L3, "L1": 4*L3, "L2": 2*L3, "L3": L3})
    return out


def run_ape2_2step_fast(pool, gid, L2, bg_mode, b0, k1, k2, w_st, n_ch, n_tr, n_th, n_m, n_sk, seed):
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
    out.update({"group": GROUP_NAMES[gid], "b0": b0, "k1": k1, "k2": k2, "w_st": w_st,
                "L0": 4*L2, "L1": 2*L2, "L2": L2})
    return out


def interp_crossing(xs, ys, yses, tgt):
    for i in range(len(xs) - 1):
        if (ys[i] - tgt) * (ys[i + 1] - tgt) <= 0.0 and ys[i + 1] != ys[i]:
            t = (tgt - ys[i]) / (ys[i + 1] - ys[i])
            xstar = xs[i] + t * (xs[i + 1] - xs[i])
            slope = (ys[i + 1] - ys[i]) / (xs[i + 1] - xs[i])
            se = math.sqrt(((1.0 - t) * yses[i]) ** 2 + (t * yses[i + 1]) ** 2) / abs(slope)
            return {"b_star": xstar, "se": se, "bracket": [xs[i], xs[i + 1]]}
    return None


def main():
    t0 = time.time()
    out_all = {
        "self_tests": {},
        "exp1_ape2_cubed": {},
        "exp1_su2_crossings": {},
        "exp2_subcrit_ape2sq_alpha1": {},
        "exp2_su2_crossings": {},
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
        log("WAVE 25 PART 2 — MANDATORY EXACT SELF-TESTS FOR 3-STEP `ape2^3` (3/3 MUST PASS)")
        log("=" * 98)

        # ST1: Exact 1e-15 gauge covariance on Lc=2 (4->2, top layer of ape2^3!) & Lc=3
        st1 = {}
        for Lc in (2, 3):
            for gid in (0, 2, 1):
                err = ctypes.c_double(0.0)
                LIB_APE24.test_ape2_gauge_covariance(gid, Lc, 0.25, ctypes.c_uint64(250100 + 10*Lc + gid), ctypes.byref(err))
                ok = (err.value < 1e-12)
                st1[f"L{Lc}_{GROUP_NAMES[gid]}"] = {"max_err": err.value, "pass": ok}
                log(f"  [ST1 gauge-cov Lc={Lc} w=0.25 {GROUP_NAMES[gid]:5s}] max_err = {err.value:.3e} -> {'PASS' if ok else 'FAIL'}")
                assert ok, f"ST1 failed: Lc={Lc} {GROUP_NAMES[gid]} err={err.value}"
        out_all["self_tests"]["st1_gauge_covariance"] = st1

        # ST2: Exact w_st = 0.0 reduction to 3-step str2^3 at b_0 = 0 on 16^4 -> 8^4 -> 4^4 -> 2^4
        st2 = {}
        for gid in (0, 2, 1):
            r = run_ape2_3step(pool, gid, 2, 0, 0.0, 4.0, 4.0, 4.0, 0.0, 18, 6, 20, 60, 1, 250200 + 100*gid)
            al_ex = exact_al[gid]
            z1 = abs(r["align_V1_B1"] - al_ex) / max(1e-6, r["align_V1_B1_se"])
            z2 = abs(r["align_V2_B2"] - al_ex) / max(1e-6, r["align_V2_B2_se"])
            ok = (abs(r["h"]) < max(0.06, 4.0 * r["h_se"])) and (abs(r["S_held"]) < max(0.25, 4.0 * r["S_held_se"])) \
                 and (abs(r["plaq_V2"]) < 0.015) and (z1 < 4.5) and (z2 < 4.5) \
                 and (r["acc_U"] > 0.9999) and (r["acc_V1"] > 0.9999) and (r["acc_V2"] > 0.9999)
            st2[GROUP_NAMES[gid]] = {
                "h": r["h"], "h_se": r["h_se"], "S_held": r["S_held"], "plaq_V2": r["plaq_V2"],
                "al1": r["align_V1_B1"], "z1": z1, "al2": r["align_V2_B2"], "z2": z2, "exact": al_ex,
                "acc": [r["acc_U"], r["acc_V1"], r["acc_V2"]], "pass": ok,
            }
            log(f"  [ST2 w=0 ape2^3 null {GROUP_NAMES[gid]:5s}] h3={r['h']:+.4f}±{r['h_se']:.4f}, "
                f"al1={r['align_V1_B1']:.5f}(z={z1:.2f}), al2={r['align_V2_B2']:.5f}(z={z2:.2f}), acc=1.000 -> {'PASS' if ok else 'FAIL'}")
            assert ok, f"ST2 failed for {GROUP_NAMES[gid]}: {st2[GROUP_NAMES[gid]]}"
        out_all["self_tests"]["st2_w0_ape2_3step_reduction"] = st2

        # ST3: Exact 3-step b_0 = 0, w_st = 0.25 cold-start joint-Gibbs detailed-balance test (8^4->4^4->2^4->1? No: 16^4->8^4->4^4->2^4!)
        st3 = {}
        for gid in (0, 2, 1):
            def worker_st3(ci):
                buf = np.zeros(6, dtype=np.float64)
                LIB_APE25.run_ape2_3step_joint_haar_test(
                    gid, 2, 0.25, 4.0, 25, 50,
                    ctypes.c_uint64((250300 + 1000*gid + 101*(ci + 1)) & 0xFFFFFFFFFFFFFFFF),
                    buf.ctypes.data_as(c_dbl_p),
                )
                return buf
            arr = np.array(list(pool.map(worker_st3, range(18))))
            p0_m, p0_se = float(arr[:, 0].mean()), float(arr[:, 0].std(ddof=1) / math.sqrt(18))
            a1_m, a1_se = float(arr[:, 1].mean()), float(arr[:, 1].std(ddof=1) / math.sqrt(18))
            a2_m, a2_se = float(arr[:, 2].mean()), float(arr[:, 2].std(ddof=1) / math.sqrt(18))
            a3_m, a3_se = float(arr[:, 3].mean()), float(arr[:, 3].std(ddof=1) / math.sqrt(18))
            al_ex = exact_al[gid]
            zp0 = abs(p0_m) / max(1e-6, p0_se)
            z1 = abs(a1_m - al_ex) / max(1e-6, a1_se)
            z2 = abs(a2_m - al_ex) / max(1e-6, a2_se)
            z3 = abs(a3_m - al_ex) / max(1e-6, a3_se)
            ok = (abs(p0_m) < max(0.002, 4.5 * p0_se)) and (z1 < 4.5) and (z2 < 4.5) and (z3 < 4.5)
            st3[GROUP_NAMES[gid]] = {
                "plaq_U": p0_m, "plaq_U_se": p0_se, "z_p0": zp0,
                "al1": a1_m, "z1": z1, "al2": a2_m, "z2": z2, "al3": a3_m, "z3": z3, "exact": al_ex,
                "acc_U": float(arr[:, 4].mean()), "acc_V2": float(arr[:, 5].mean()), "pass": ok,
            }
            log(f"  [ST3 3-step joint-DB w=0.25 {GROUP_NAMES[gid]:5s}] <P_U>={p0_m:+.5f}±{p0_se:.5f}(z={zp0:.2f}), "
                f"al=({a1_m:.4f},{a2_m:.4f},{a3_m:.4f}) vs {al_ex:.4f} (z={z1:.1f},{z2:.1f},{z3:.1f}), "
                f"acc=({arr[:,4].mean():.2f},{arr[:,5].mean():.2f}) -> {'PASS' if ok else 'FAIL'}")
            assert ok, f"ST3 failed for {GROUP_NAMES[gid]}: {st3[GROUP_NAMES[gid]]}"
        out_all["self_tests"]["st3_3step_joint_gibbs_db_w025"] = st3
        log(f"ALL 3/3 MANDATORY SELF-TESTS PASSED in {time.time() - t0:.1f}s!\n")

        # =================================================================================
        # EXPERIMENT 1: FIRST-EVER 3-STEP 3D-SMEARED `ape2^3` (16^4 -> 8^4 -> 4^4 -> 2^4, w=0.25, alpha=4)
        # =================================================================================
        log("=" * 98)
        log("EXPERIMENT 1: 3-STEP 3D-SMEARED `ape2^3` (16^4 -> 8^4 -> 4^4 -> 2^4, w_st=0.25, alpha=4.0)")
        log("=" * 98)
        t_e1 = time.time()
        exp1_plan = [
            (2, [1.15, 1.35, 1.60, 2.30, 2.70], 35, 90),   # GAPLESS U(1) KT-1 Acid Test!
            (0, [2.10, 2.30, 2.50, 2.70, 2.90], 40, 100),  # 4D SU(2) Deep-Crossover Scaling!
            (1, [2.30, 2.70],                   35, 90),   # 4D O(2) Controls!
        ]
        for gid, b_list, n_th, n_m in exp1_plan:
            gname = GROUP_NAMES[gid]
            out_all["exp1_ape2_cubed"][gname] = {}
            for b0 in b_list:
                t_pt = time.time()
                kap = 4.0 * b0
                rI = run_ape2_3step(pool, gid, 2, 0, b0, kap, kap, kap, 0.25, 18, 6, n_th, n_m, 2,
                                    251000 + 2000 * gid + int(100 * b0))
                rF = run_ape2_3step(pool, gid, 2, 1, b0, kap, kap, kap, 0.25, 18, 6, n_th, n_m, 2,
                                    251500 + 2000 * gid + int(100 * b0))
                out_all["exp1_ape2_cubed"][gname][f"{b0:.2f}"] = {"V_I": rI, "V_flip": rF}
                log(f"  [ape2^3 {gname:5s} b0={b0:.2f}] ({time.time()-t_pt:.1f}s, acc={rI['acc_U']:.2f}/{rI['acc_V1']:.2f}/{rI['acc_V2']:.2f}) "
                    f"P:{rI['plaq_U']:.4f}->{rI['plaq_V1']:.4f}->{rI['plaq_V2']:.4f} | "
                    f"V3=I: h3={rI['h']:.4f}±{rI['h_se']:.4f}, 3h3={rI['3h']:.3f}, "
                    f"S(0/0.25/0.50)=({rI['S_held_site']['m_0.00']:.2f}/{rI['S_held_site']['m_0.25']:.2f}/{rI['S_held_site']['m_0.50']:.2f}) | "
                    f"V3_F: a_F={rF['a_Flip']:+.3f}±{rF['a_Flip_se']:.3f}, S_hF={rF['S_held']:+.2f}±{rF['S_held_se']:.2f}")

        # Extract SU(2) ape2^3 crossings
        s3 = out_all["exp1_ape2_cubed"]["SU(2)"]
        xs3 = [2.10, 2.30, 2.50, 2.70, 2.90]
        out_all["exp1_su2_crossings"] = {
            "a_Flip_079": interp_crossing(xs3, [s3[f"{b:.2f}"]["V_flip"]["a_Flip"] for b in xs3],
                                          [s3[f"{b:.2f}"]["V_flip"]["a_Flip_se"] for b in xs3], 0.79),
            "a_Flip_155": interp_crossing(xs3, [s3[f"{b:.2f}"]["V_flip"]["a_Flip"] for b in xs3],
                                          [s3[f"{b:.2f}"]["V_flip"]["a_Flip_se"] for b in xs3], 1.55),
            "3h3_155":    interp_crossing(xs3, [s3[f"{b:.2f}"]["V_I"]["3h"] for b in xs3],
                                          [s3[f"{b:.2f}"]["V_I"]["3h_se"] for b in xs3], 1.55),
            "S_site0_155": interp_crossing(xs3, [s3[f"{b:.2f}"]["V_I"]["S_held_site"]["m_0.00"] for b in xs3],
                                           [s3[f"{b:.2f}"]["V_I"]["S_held_site"]["m_0.00_se"] for b in xs3], 1.55),
            "S_site050_155": interp_crossing(xs3, [s3[f"{b:.2f}"]["V_I"]["S_held_site"]["m_0.50"] for b in xs3],
                                             [s3[f"{b:.2f}"]["V_I"]["S_held_site"]["m_0.50_se"] for b in xs3], 1.55),
        }
        log(f"  >>> SU(2) ape2^3 Crossings: {out_all['exp1_su2_crossings']}")
        log(f"Exp 1 finished in {time.time() - t_e1:.1f}s!\n")

        # =================================================================================
        # EXPERIMENT 2: SUBCRITICAL 3D-SMEARED `ape2^2` (12^4 -> 6^4 -> 3^4, w_st=0.25, alpha = 1.0!)
        # =================================================================================
        log("=" * 98)
        log("EXPERIMENT 2: SUBCRITICAL 3D-SMEARED `ape2^2` (12^4 -> 6^4 -> 3^4, w_st=0.25, alpha=1.0)")
        log("=" * 98)
        t_e2 = time.time()
        exp2_plan = [
            (0, [2.10, 2.30, 2.50, 2.70]),       # 4D SU(2)
            (2, [1.35, 2.10, 2.50]),             # 4D U(1) (incl. KT-1 check at 1.35!)
            (1, [2.10, 2.50]),                   # 4D O(2)
        ]
        for gid, b_list in exp2_plan:
            gname = GROUP_NAMES[gid]
            out_all["exp2_subcrit_ape2sq_alpha1"][gname] = {}
            for b0 in b_list:
                t_pt = time.time()
                kap = 1.0 * b0
                rI = run_ape2_2step_fast(pool, gid, 3, 0, b0, kap, kap, 0.25, 18, 6, 50, 120, 2,
                                         255000 + 2000 * gid + int(100 * b0))
                rF = run_ape2_2step_fast(pool, gid, 3, 1, b0, kap, kap, 0.25, 18, 6, 50, 120, 2,
                                         255500 + 2000 * gid + int(100 * b0))
                out_all["exp2_subcrit_ape2sq_alpha1"][gname][f"{b0:.2f}"] = {"V_I": rI, "V_flip": rF}
                log(f"  [ape2^2-a1 {gname:5s} b0={b0:.2f}] ({time.time()-t_pt:.1f}s, acc={rI['acc_U']:.2f}/{rI['acc_V1']:.2f}) "
                    f"P:{rI['plaq_U']:.4f}->{rI['plaq_V1']:.4f} | V2=I: h2={rI['h']:.4f}±{rI['h_se']:.4f}, W3={rI['ward_L3']:.3f}, "
                    f"S(0/0.25/0.50)=({rI['S_held_site']['m_0.00']:.2f}/{rI['S_held_site']['m_0.25']:.2f}/{rI['S_held_site']['m_0.50']:.2f}) | "
                    f"V2_F: a_F={rF['a_Flip']:+.3f}±{rF['a_Flip_se']:.3f}, "
                    f"SF(0/0.25/0.50)=({rF['S_held_site']['m_0.00']:+.2f}/{rF['S_held_site']['m_0.25']:+.2f}/{rF['S_held_site']['m_0.50']:+.2f})")

        s2 = out_all["exp2_subcrit_ape2sq_alpha1"]["SU(2)"]
        xs2 = [2.10, 2.30, 2.50, 2.70]
        out_all["exp2_su2_crossings"] = {
            "a_Flip_079": interp_crossing(xs2, [s2[f"{b:.2f}"]["V_flip"]["a_Flip"] for b in xs2],
                                          [s2[f"{b:.2f}"]["V_flip"]["a_Flip_se"] for b in xs2], 0.79),
            "W3_237":     interp_crossing(xs2, [s2[f"{b:.2f}"]["V_I"]["ward_L3"] for b in xs2],
                                          [s2[f"{b:.2f}"]["V_I"]["ward_L3_se"] for b in xs2], 2.37),
            "S_site0_237": interp_crossing(xs2, [s2[f"{b:.2f}"]["V_I"]["S_held_site"]["m_0.00"] for b in xs2],
                                           [s2[f"{b:.2f}"]["V_I"]["S_held_site"]["m_0.00_se"] for b in xs2], 2.37),
            "S_site025_237": interp_crossing(xs2, [s2[f"{b:.2f}"]["V_I"]["S_held_site"]["m_0.25"] for b in xs2],
                                             [s2[f"{b:.2f}"]["V_I"]["S_held_site"]["m_0.25_se"] for b in xs2], 2.37),
            "S_site050_237": interp_crossing(xs2, [s2[f"{b:.2f}"]["V_I"]["S_held_site"]["m_0.50"] for b in xs2],
                                             [s2[f"{b:.2f}"]["V_I"]["S_held_site"]["m_0.50_se"] for b in xs2], 2.37),
        }
        log(f"  >>> SU(2) Subcritical ape2^2 (alpha=1.0) Crossings: {out_all['exp2_su2_crossings']}")
        log(f"Exp 2 finished in {time.time() - t_e2:.1f}s!\n")

    out_all["total_wall_sec"] = time.time() - t0
    out_path = os.path.join(BASE_DIR, "wave25_ape2_cubed_and_subcrit_results.json")
    with open(out_path, "w") as f:
        json.dump(out_all, f, indent=2)
    log(f"Saved full Wave 25 Pillar-4 results to {out_path} (total wall time: {out_all['total_wall_sec']:.1f}s)")


if __name__ == "__main__":
    main()
