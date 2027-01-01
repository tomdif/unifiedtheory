#!/usr/bin/env python3
"""
wave22_str2_cubed_lab.py

Wave 22 12-Core Pillar-4 C-MC Lab:
  - Part 0:  3 Mandatory Exact Self-Tests (b0=0 Haar null + exact Bessel alignment for
             2-step HK+VMF/Villain str2^2 AND 3-step str2^3 across SU(2), U(1), O(2),
             plus HK+VMF acceptance & plaquette ordering check).
  - Exp 1a:  Exact Non-Parallel 12^4 -> 6^4 -> 3^4 2-Step str2^2 Wilson Ceiling:
             SU(2) at b_0 in {2.50, 2.60, 2.70, 2.80} + U(1) & O(2) controls at {2.60, 2.80}.
  - Exp 1b:  Exact Non-Parallel 12^4 -> 6^4 -> 3^4 2-Step str2^2 Hybrid HK+VMF:
             SU(2) K_b at b_HK in {2.15, 2.35, 2.50, 2.65} + U(1) Villain controls at {2.15, 2.50}.
  - Exp 2:   FIRST-EVER 3-Step Iterated str2^3 (16^4 -> 8^4 -> 4^4 -> 2^4, alpha_1=alpha_2=alpha_3=4.0)
             Deep-AF Ladder Test: SU(2) at b_0 in {2.60, 2.80, 3.00, 3.20} + U(1) & O(2) controls
             at {2.80, 3.20}, measuring full RG flow <P_U> -> <P_V1> -> <P_V2>, h_3, 3h_3,
             S_held(I), a_Flip, S_held(Flip)!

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
LIB_ITER2    = ctypes.CDLL(os.path.join(BASE_DIR, "_wave21_iter_str2_kernel.so"))
LIB_ITER2_HK = ctypes.CDLL(os.path.join(BASE_DIR, "_wave22_iter_hk_str2_kernel.so"))
LIB_ITER3    = ctypes.CDLL(os.path.join(BASE_DIR, "_wave22_iter3_str2_kernel.so"))

c_dbl_p = ctypes.POINTER(ctypes.c_double)

LIB_ITER2.run_iter_str2_ward_chain.argtypes = [
    ctypes.c_int, ctypes.c_int, ctypes.c_int,
    ctypes.c_double, ctypes.c_double, ctypes.c_double,
    ctypes.c_int, ctypes.c_int, ctypes.c_int,
    ctypes.c_uint64, c_dbl_p, c_dbl_p,
]
LIB_ITER2.run_iter_str2_ward_chain.restype = None

LIB_ITER2_HK.run_iter_hk_str2_ward_chain.argtypes = [
    ctypes.c_int, ctypes.c_int, ctypes.c_int,
    ctypes.c_double, ctypes.c_double, ctypes.c_double,
    ctypes.c_int, ctypes.c_int, ctypes.c_int,
    ctypes.c_uint64, c_dbl_p, c_dbl_p,
]
LIB_ITER2_HK.run_iter_hk_str2_ward_chain.restype = None

LIB_ITER3.run_iter3_str2_ward_chain.argtypes = [
    ctypes.c_int, ctypes.c_int, ctypes.c_int,
    ctypes.c_double, ctypes.c_double, ctypes.c_double, ctypes.c_double,
    ctypes.c_int, ctypes.c_int, ctypes.c_int,
    ctypes.c_uint64, c_dbl_p, c_dbl_p,
]
LIB_ITER3.run_iter3_str2_ward_chain.restype = None

N_WORKERS = 12
GROUP_NAMES = {0: "SU(2)", 1: "O(2)", 2: "U(1)"}


def log(msg):
    print(msg, flush=True)


def coarse_idx(Lc, x0, x1, x2, x3):
    return ((x0 * Lc + x1) * Lc + x2) * Lc + x3


def analyze_ward_chains(Lc, bg_mode, diags, rows, n_train, extra_labels=None):
    """Exact OpenAI WILSON_SCORE_WARD §§6-8 held-out train/test sign protocol!"""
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
    test_vals = rows[n_train:, 1:] @ signs
    s_held = float(test_vals.mean())
    s_held_se = float(test_vals.std(ddof=1) / math.sqrt(n_test))

    out = {
        "Lc": Lc,
        "bg_mode": "V_flip" if bg_mode == 1 else "V_I",
        "n_train": n_train,
        "n_test": n_test,
        "h": h_mean,
        "h_se": h_se,
        "3h": 3.0 * h_mean,
        "3h_se": 3.0 * h_se,
        "mean_dot": dot_mean,
        "mean_dot_se": dot_se,
        "j_axial": j_mean,
        "j_axial_se": j_se,
        "ward_L3": w3_mean,
        "ward_L3_se": w3_se,
        "S_held": s_held,
        "S_held_se": s_held_se,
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


def run_iter2_wilson(pool, gid, L2, bg_mode, b0, k1, k2, n_ch, n_tr, n_th, n_m, n_sk, seed):
    N2 = 4 * (L2 ** 4)
    def worker(ci):
        diag = np.zeros(5, dtype=np.float64)
        row = np.zeros(N2, dtype=np.float64)
        LIB_ITER2.run_iter_str2_ward_chain(
            gid, L2, bg_mode, float(b0), float(k1), float(k2),
            n_th, n_m, n_sk, ctypes.c_uint64((seed + 1000039 * (ci + 1)) & 0xFFFFFFFFFFFFFFFF),
            diag.ctypes.data_as(c_dbl_p), row.ctypes.data_as(c_dbl_p),
        )
        return diag, row
    res = list(pool.map(worker, range(n_ch)))
    out = analyze_ward_chains(L2, bg_mode, np.array([x[0] for x in res]), np.array([x[1] for x in res]),
                              n_tr, [(2, "plaq_U"), (3, "plaq_V1"), (4, "align_V1_B1")])
    out.update({"group": GROUP_NAMES[gid], "b0": b0, "k1": k1, "k2": k2, "L0": 4*L2, "L1": 2*L2, "L2": L2})
    return out


def run_iter2_hk(pool, gid, L2, bg_mode, b_hk, k1, k2, n_ch, n_tr, n_th, n_m, n_sk, seed):
    N2 = 4 * (L2 ** 4)
    def worker(ci):
        diag = np.zeros(7, dtype=np.float64)
        row = np.zeros(N2, dtype=np.float64)
        LIB_ITER2_HK.run_iter_hk_str2_ward_chain(
            gid, L2, bg_mode, float(b_hk), float(k1), float(k2),
            n_th, n_m, n_sk, ctypes.c_uint64((seed + 1000081 * (ci + 1)) & 0xFFFFFFFFFFFFFFFF),
            diag.ctypes.data_as(c_dbl_p), row.ctypes.data_as(c_dbl_p),
        )
        return diag, row
    res = list(pool.map(worker, range(n_ch)))
    out = analyze_ward_chains(
        L2, bg_mode, np.array([x[0] for x in res]), np.array([x[1] for x in res]),
        n_tr, [(2, "plaq_U"), (3, "plaq_V1"), (4, "align_V1_B1"), (5, "acc_global"), (6, "acc_mh")],
    )
    out.update({"model": "SU(2)_HK_VMF" if gid == 0 else "U(1)_Villain_VMF",
                "b_hk": b_hk, "k1": k1, "k2": k2, "L0": 4*L2, "L1": 2*L2, "L2": L2})
    return out


def run_iter3_wilson(pool, gid, L3, bg_mode, b0, k1, k2, k3, n_ch, n_tr, n_th, n_m, n_sk, seed):
    N3 = 4 * (L3 ** 4)
    def worker(ci):
        diag = np.zeros(7, dtype=np.float64)
        row = np.zeros(N3, dtype=np.float64)
        LIB_ITER3.run_iter3_str2_ward_chain(
            gid, L3, bg_mode, float(b0), float(k1), float(k2), float(k3),
            n_th, n_m, n_sk, ctypes.c_uint64((seed + 1000099 * (ci + 1)) & 0xFFFFFFFFFFFFFFFF),
            diag.ctypes.data_as(c_dbl_p), row.ctypes.data_as(c_dbl_p),
        )
        return diag, row
    res = list(pool.map(worker, range(n_ch)))
    out = analyze_ward_chains(
        L3, bg_mode, np.array([x[0] for x in res]), np.array([x[1] for x in res]),
        n_tr, [(2, "plaq_U"), (3, "plaq_V1"), (4, "plaq_V2"), (5, "align_V1_B1"), (6, "align_V2_B2")],
    )
    out.update({"group": GROUP_NAMES[gid], "b0": b0, "k1": k1, "k2": k2, "k3": k3,
                "L0": 8*L3, "L1": 4*L3, "L2": 2*L3, "L3": L3})
    return out


def main():
    t0 = time.time()
    out_all = {"self_tests": {}, "exp1a_str2sq_wilson": {}, "exp1b_str2sq_hk": {}, "exp2_str2cubed_af": {}}

    # Load Wave 20 str8 reference if present
    w20_path = os.path.join(BASE_DIR, "wave20_strL_hk_results.json")
    w20_ref = json.load(open(w20_path)) if os.path.exists(w20_path) else None

    exact_al = {
        0: float(bessel_iv(2, 4.0) / bessel_iv(1, 4.0)),          # SU(2): 0.65805
        2: float(bessel_iv(1, 4.0) / bessel_iv(0, 4.0)),          # U(1):  0.86352
        1: float(bessel_iv(1, 4.0) / (bessel_iv(0, 4.0) + 1.0)),  # O(2):  0.79333
    }

    with ThreadPoolExecutor(max_workers=N_WORKERS) as pool:
        log("=" * 90)
        log("WAVE 22 PART 2 — MANDATORY EXACT SELF-TESTS (3/3 MUST PASS)")
        log("=" * 90)

        # ---- ST1: 2-Step HK+VMF / Villain+VMF b0=0 Haar Null + Exact Bessel Alignment ----
        st1 = {}
        for gid in (0, 2):
            r = run_iter2_hk(pool, gid, 2, 0, 0.0, 4.0, 4.0, 18, 6, 30, 120, 1, 81000 + 100 * gid)
            al_ex = exact_al[gid]
            z_al = abs(r["align_V1_B1"] - al_ex) / max(1e-6, r["align_V1_B1_se"])
            ok = (abs(r["h"]) < max(0.05, 3.5 * r["h_se"])) and (abs(r["S_held"]) < max(0.25, 3.5 * r["S_held_se"])) and (abs(r["plaq_V1"]) < 0.01) and (z_al < 4.5)
            st1[GROUP_NAMES[gid]] = {
                "h": r["h"], "h_se": r["h_se"], "S_held": r["S_held"], "S_held_se": r["S_held_se"],
                "plaq_V1": r["plaq_V1"], "align_V1_B1": r["align_V1_B1"], "exact": al_ex, "z_al": z_al,
                "acc_global": r["acc_global"], "pass": ok,
            }
            log(f"  [ST1 iter2-HK b0=0 {GROUP_NAMES[gid]:5s}] h={r['h']:+.4f}±{r['h_se']:.4f}, S_h={r['S_held']:+.4f}±{r['S_held_se']:.4f}, "
                f"<V1.B1>={r['align_V1_B1']:.5f} (ex {al_ex:.5f}, z={z_al:.2f}), acc={r['acc_global']:.3f} -> {'PASS' if ok else 'FAIL'}")
            assert ok, f"ST1 failed for {GROUP_NAMES[gid]}: {st1[GROUP_NAMES[gid]]}"
        out_all["self_tests"]["st1_iter2_hk_haar_null"] = st1

        # ---- ST2: 3-Step str2^3 (16^4->8^4->4^4->2^4) b0=0 Haar Null + BOTH <V1.B1> & <V2.B2> Bessel Checks! ----
        st2 = {}
        for gid in (0, 2, 1):
            r = run_iter3_wilson(pool, gid, 2, 0, 0.0, 4.0, 4.0, 4.0, 18, 6, 25, 80, 1, 82000 + 100 * gid)
            al_ex = exact_al[gid]
            z1 = abs(r["align_V1_B1"] - al_ex) / max(1e-6, r["align_V1_B1_se"])
            z2 = abs(r["align_V2_B2"] - al_ex) / max(1e-6, r["align_V2_B2_se"])
            ok = (abs(r["h"]) < max(0.06, 3.5 * r["h_se"])) and (abs(r["S_held"]) < max(0.25, 3.5 * r["S_held_se"])) and (abs(r["plaq_V2"]) < 0.015) and (z1 < 4.5) and (z2 < 4.5)
            st2[GROUP_NAMES[gid]] = {
                "h": r["h"], "h_se": r["h_se"], "S_held": r["S_held"], "S_held_se": r["S_held_se"],
                "plaq_V1": r["plaq_V1"], "plaq_V2": r["plaq_V2"],
                "align1": r["align_V1_B1"], "z1": z1, "align2": r["align_V2_B2"], "z2": z2, "exact": al_ex, "pass": ok,
            }
            log(f"  [ST2 str2^3 b0=0 {GROUP_NAMES[gid]:5s}] h3={r['h']:+.4f}±{r['h_se']:.4f}, S_h={r['S_held']:+.4f}±{r['S_held_se']:.4f}, "
                f"al1={r['align_V1_B1']:.5f} (z={z1:.2f}), al2={r['align_V2_B2']:.5f} (z={z2:.2f}) -> {'PASS' if ok else 'FAIL'}")
            assert ok, f"ST2 failed for {GROUP_NAMES[gid]}: {st2[GROUP_NAMES[gid]]}"
        out_all["self_tests"]["st2_str2cubed_haar_null_and_bessel"] = st2

        # ---- ST3: iter2-HK SU(2) at b_HK=1.50 (8^4->4^4->2^4) KP acceptance & RG plaquette ordering check ----
        r_st3 = run_iter2_hk(pool, 0, 2, 0, 1.50, 6.0, 6.0, 18, 6, 40, 100, 1, 83000)
        ok_st3 = (r_st3["acc_global"] > 0.80) and (0.35 < r_st3["plaq_U"] < 0.45) and (0.002 < r_st3["plaq_V1"] < 0.08)
        out_all["self_tests"]["st3_iter2_hk_su2_b150"] = {
            "plaq_U": r_st3["plaq_U"], "plaq_V1": r_st3["plaq_V1"],
            "acc_global": r_st3["acc_global"], "acc_mh": r_st3["acc_mh"], "pass": ok_st3,
        }
        log(f"  [ST3 iter2-HK SU(2) b=1.50] <P_U>={r_st3['plaq_U']:.4f} -> <P_V1>={r_st3['plaq_V1']:.4f}, "
            f"acc_KP={r_st3['acc_global']:.3f}, acc_MH={r_st3['acc_mh']:.3f} -> {'PASS' if ok_st3 else 'FAIL'}")
        assert ok_st3, f"ST3 failed: {r_st3}"
        log(f"ALL 3/3 MANDATORY SELF-TESTS PASSED in {time.time() - t0:.1f}s!\n")

        # =================================================================================
        # EXPERIMENT 1a: EXACT NON-PARALLEL 12^4 -> 6^4 -> 3^4 str2^2 WILSON CEILING
        # =================================================================================
        log("=" * 90)
        log("EXPERIMENT 1a: NON-PARALLEL 12^4 -> 6^4 -> 3^4 str2^2 WILSON CEILING (alpha_1=alpha_2=4)")
        log("=" * 90)
        t_1a = time.time()
        grid_1a = {0: [2.50, 2.60, 2.70, 2.80], 2: [2.60, 2.80], 1: [2.60, 2.80]}
        for gid in (0, 2, 1):
            gname = GROUP_NAMES[gid]
            out_all["exp1a_str2sq_wilson"][gname] = {}
            for b0 in grid_1a[gid]:
                t_pt = time.time()
                rI = run_iter2_wilson(pool, gid, 3, 0, b0, 4.0*b0, 4.0*b0, 18, 6, 100, 260, 2,
                                      91000 + 2000*gid + int(100*b0))
                rF = run_iter2_wilson(pool, gid, 3, 1, b0, 4.0*b0, 4.0*b0, 18, 6, 100, 260, 2,
                                      95000 + 2000*gid + int(100*b0))
                out_all["exp1a_str2sq_wilson"][gname][f"{b0:.2f}"] = {"V_I": rI, "V_flip": rF}
                log(f"  [str2^2-W {gname:5s} b0={b0:.2f}] ({time.time()-t_pt:.1f}s) "
                    f"<P_U>={rI['plaq_U']:.4f} -> <P_V1>={rI['plaq_V1']:.4f} (al1={rI['align_V1_B1']:.4f}) | "
                    f"V2=I: h2={rI['h']:.4f}±{rI['h_se']:.4f}, W3={rI['ward_L3']:.4f}±{rI['ward_L3_se']:.4f}, S_h={rI['S_held']:.4f}±{rI['S_held_se']:.4f} | "
                    f"V2_F: a_F={rF['a_Flip']:+.4f}±{rF['a_Flip_se']:.4f}, S_hF={rF['S_held']:.4f}±{rF['S_held_se']:.4f}")
        log(f"Exp 1a finished in {time.time() - t_1a:.1f}s!\n")

        # =================================================================================
        # EXPERIMENT 1b: NON-PARALLEL 12^4 -> 6^4 -> 3^4 str2^2 HYBRID HK+VMF (K_b vs U(1) Villain)
        # =================================================================================
        log("=" * 90)
        log("EXPERIMENT 1b: NON-PARALLEL 12^4 -> 6^4 -> 3^4 str2^2 HYBRID HK+VMF (SU(2) K_b vs U(1) Villain)")
        log("=" * 90)
        t_1b = time.time()
        grid_1b = {0: [2.15, 2.35, 2.50, 2.65], 2: [2.15, 2.50]}
        for gid, mkey in [(0, "SU2_HK_VMF"), (2, "U1_Villain_VMF")]:
            out_all["exp1b_str2sq_hk"][mkey] = {}
            for b_hk in grid_1b[gid]:
                t_pt = time.time()
                rI = run_iter2_hk(pool, gid, 3, 0, b_hk, 4.0*b_hk, 4.0*b_hk, 18, 6, 60, 140, 2,
                                  101000 + 2000*gid + int(100*b_hk))
                rF = run_iter2_hk(pool, gid, 3, 1, b_hk, 4.0*b_hk, 4.0*b_hk, 18, 6, 60, 140, 2,
                                  105000 + 2000*gid + int(100*b_hk))
                out_all["exp1b_str2sq_hk"][mkey][f"{b_hk:.2f}"] = {"V_I": rI, "V_flip": rF}
                log(f"  [str2^2-{mkey:14s} b={b_hk:.2f}] ({time.time()-t_pt:.1f}s) "
                    f"<P_U>={rI['plaq_U']:.4f} -> <P_V1>={rI['plaq_V1']:.4f} (acc={rI['acc_global']:.2f}) | "
                    f"V2=I: h2={rI['h']:.4f}±{rI['h_se']:.4f}, W3={rI['ward_L3']:.4f}±{rI['ward_L3_se']:.4f}, S_h={rI['S_held']:.4f}±{rI['S_held_se']:.4f} | "
                    f"V2_F: a_F={rF['a_Flip']:+.4f}±{rF['a_Flip_se']:.4f}, S_hF={rF['S_held']:.4f}±{rF['S_held_se']:.4f}")
        log(f"Exp 1b finished in {time.time() - t_1b:.1f}s!\n")

        # =================================================================================
        # EXPERIMENT 2: FIRST-EVER 3-STEP ITERATED str2^3 (16^4 -> 8^4 -> 4^4 -> 2^4) DEEP-AF LADDER!
        # =================================================================================
        log("=" * 90)
        log("EXPERIMENT 2: FIRST-EVER 3-STEP str2^3 (16^4 -> 8^4 -> 4^4 -> 2^4, alpha_1=alpha_2=alpha_3=4)")
        log("=" * 90)
        t_2 = time.time()
        grid_2 = {0: [2.60, 2.80, 3.00, 3.20], 2: [2.80, 3.20], 1: [2.80, 3.20]}
        for gid in (0, 2, 1):
            gname = GROUP_NAMES[gid]
            out_all["exp2_str2cubed_af"][gname] = {}
            for b0 in grid_2[gid]:
                t_pt = time.time()
                kap = 4.0 * b0
                rI = run_iter3_wilson(pool, gid, 2, 0, b0, kap, kap, kap, 18, 6, 80, 200, 2,
                                      111000 + 2000*gid + int(100*b0))
                rF = run_iter3_wilson(pool, gid, 2, 1, b0, kap, kap, kap, 18, 6, 80, 200, 2,
                                      115000 + 2000*gid + int(100*b0))
                rec = {"V_I": rI, "V_flip": rF}
                if w20_ref and "str8_16to2" in w20_ref["exp1"]:
                    matches = [x for x in w20_ref["exp1"]["str8_16to2"]
                               if x.get("group") == gname and abs(x.get("b0", -1.0) - b0) < 1e-6]
                    if matches:
                        rec["w20_1step_str8_ref"] = matches[0]
                out_all["exp2_str2cubed_af"][gname][f"{b0:.2f}"] = rec
                log(f"  [str2^3 {gname:5s} b0={b0:.2f}] ({time.time()-t_pt:.1f}s) "
                    f"P: {rI['plaq_U']:.4f}->{rI['plaq_V1']:.4f}->{rI['plaq_V2']:.4f} | "
                    f"V3=I: h3={rI['h']:.4f}±{rI['h_se']:.4f}, 3h3={rI['3h']:.4f}, S_h={rI['S_held']:.4f}±{rI['S_held_se']:.4f} | "
                    f"V3_F: a_F={rF['a_Flip']:+.4f}±{rF['a_Flip_se']:.4f}, S_hF={rF['S_held']:.4f}±{rF['S_held_se']:.4f}")
        log(f"Exp 2 finished in {time.time() - t_2:.1f}s!\n")

    out_all["total_wall_sec"] = time.time() - t0
    out_path = os.path.join(BASE_DIR, "wave22_str2_cubed_results.json")
    with open(out_path, "w") as f:
        json.dump(out_all, f, indent=2)
    log(f"Saved full Wave 22 Pillar-4 results to {out_path} (total wall time: {out_all['total_wall_sec']:.1f}s)")


if __name__ == "__main__":
    main()
