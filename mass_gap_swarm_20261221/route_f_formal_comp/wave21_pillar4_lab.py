#!/usr/bin/env python3
"""
wave21_pillar4_lab.py

Wave 21 12-Core Pillar-4 C-MC Lab:
  - Part 0:  5 Mandatory Exact Self-Tests (Clenshaw vs Paired Dual, exact derivatives &
             Route A Wave 22 Thm 22B-1 antipode formula, b0=0 Haar null for HK+HK soft pin,
             b0=0 Haar null + exact Bessel alignment for 2-step str2->str2 on SU(2)/U(1)/O(2),
             and Wave 20 HK+VMF replay check).
  - Exp A1:  6^4 -> 3^4 str2 A/B Test: Hybrid HK+VMF vs HK+HK Soft Pin across
             b_HK in {1.50, 1.65, 1.80} (both V = I and V = V_flip), directly testing
             Route A Wave 22 Thm 22B-1's antipodal -pi^2/3 * kappa^2 blowup!
  - Exp A2:  12^4 -> 3^4 str4 Non-Parallel Hybrid HK+VMF (alpha = 4.0) for exact 4D SU(2)
             Heat-Kernel K_b across b_HK in {1.80, 1.95, 2.10, 2.25, 2.35, 2.45} vs
             4D U(1) Villain controls at {1.80, 2.10, 2.35} (both V = I and V = V_flip).
  - Exp B:   Direct 2-Step Iterated str2 -> str2 (12^4 -> 6^4 -> 3^4, alpha_1 = alpha_2 = 4.0)
             for 4D SU(2) Wilson at b_0 in {1.80, 2.00, 2.20, 2.30, 2.40} vs 4D U(1) & O(2)
             controls at {1.80, 2.00, 2.30} (both V_2 = I and V_2 = V_flip), comparing
             head-to-head against Wave 20 single-step str4 (12^4 -> 3^4) AND recording
             <P(U)>, <P(V_1)>, and <V_1 . B_1(U)>!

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
LIB_HK   = ctypes.CDLL(os.path.join(BASE_DIR, "_wave21_hk_strL_kernel.so"))
LIB_ITER = ctypes.CDLL(os.path.join(BASE_DIR, "_wave21_iter_str2_kernel.so"))

c_dbl_p = ctypes.POINTER(ctypes.c_double)

LIB_HK.test_su2_hk_duality_max_err.argtypes = [ctypes.c_double]
LIB_HK.test_su2_hk_duality_max_err.restype = ctypes.c_double

LIB_HK.test_su2_hk_derivs.argtypes = [ctypes.c_double, c_dbl_p]
LIB_HK.test_su2_hk_derivs.restype = None

LIB_HK.run_hk_strL_ward_chain.argtypes = [
    ctypes.c_int, ctypes.c_int, ctypes.c_int, ctypes.c_int, ctypes.c_int,
    ctypes.c_double, ctypes.c_double,
    ctypes.c_int, ctypes.c_int, ctypes.c_int,
    ctypes.c_uint64, c_dbl_p, c_dbl_p,
]
LIB_HK.run_hk_strL_ward_chain.restype = None

LIB_ITER.run_iter_str2_ward_chain.argtypes = [
    ctypes.c_int, ctypes.c_int, ctypes.c_int,
    ctypes.c_double, ctypes.c_double, ctypes.c_double,
    ctypes.c_int, ctypes.c_int, ctypes.c_int,
    ctypes.c_uint64, c_dbl_p, c_dbl_p,
]
LIB_ITER.run_iter_str2_ward_chain.restype = None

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

    plaq_nbrs = set()
    for nu in (1, 2, 3):
        c1 = [0, 0, 0, 0]; c1[0] = 1 % Lc
        c2 = [0, 0, 0, 0]; c2[nu] = 1 % Lc
        for f in (4 * coarse_idx(Lc, *c1) + nu, 4 * coarse_idx(Lc, *c2) + 0, 4 * coarse_idx(Lc, 0, 0, 0, 0) + nu):
            if f != 0:
                plaq_nbrs.add(f)
        cm = [0, 0, 0, 0]; cm[nu] = (Lc - 1) % Lc
        c1m = [0, 0, 0, 0]; c1m[0] = 1 % Lc; c1m[nu] = (Lc - 1) % Lc
        for f in (4 * coarse_idx(Lc, *c1m) + nu, 4 * coarse_idx(Lc, *cm) + 0, 4 * coarse_idx(Lc, *cm) + nu):
            if f != 0:
                plaq_nbrs.add(f)
    pn_idx = np.array(sorted(plaq_nbrs), dtype=int)
    signs_18 = np.where(rows[:n_train, pn_idx].mean(axis=0) >= 0.0, 1.0, -1.0)
    test_18 = rows[n_train:, pn_idx] @ signs_18
    s_held_18 = float(test_18.mean())
    s_held_18_se = float(test_18.std(ddof=1) / math.sqrt(n_test))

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
        "S_held_plaq": s_held_18,
        "S_held_plaq_se": s_held_18_se,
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


def run_hk_strL_point(pool, group_id, Lc, Lb, bg_mode, pin_mode, b_hk, kappa,
                      n_chains, n_train, n_therm, n_meas, n_skip, base_seed):
    Nc = 4 * (Lc ** 4)

    def worker(ci):
        diag = np.zeros(5, dtype=np.float64)
        row = np.zeros(Nc, dtype=np.float64)
        cseed = (base_seed + 1000033 * (ci + 1)) & 0xFFFFFFFFFFFFFFFF
        LIB_HK.run_hk_strL_ward_chain(
            group_id, Lc, Lb, bg_mode, pin_mode, float(b_hk), float(kappa),
            n_therm, n_meas, n_skip, ctypes.c_uint64(cseed),
            diag.ctypes.data_as(c_dbl_p), row.ctypes.data_as(c_dbl_p),
        )
        return diag, row

    res_list = list(pool.map(worker, range(n_chains)))
    diags = np.array([x[0] for x in res_list])
    rows = np.array([x[1] for x in res_list])
    out = analyze_ward_chains(
        Lc, bg_mode, diags, rows, n_train,
        extra_labels=[(2, "mean_plaq"), (3, "acc_global"), (4, "acc_mh")],
    )
    out.update({
        "model": "SU(2)_HK" if group_id == 0 else "U(1)_Villain",
        "pin_mode": "HK_pin" if pin_mode == 1 else "VMF_pin",
        "Lb": Lb, "Lf": Lc * Lb, "b_hk": b_hk, "kappa": kappa,
    })
    return out


def run_iter_str2_point(pool, group_id, L2, bg_mode, b0, kappa1, kappa2,
                        n_chains, n_train, n_therm, n_meas, n_skip, base_seed):
    N2 = 4 * (L2 ** 4)

    def worker(ci):
        diag = np.zeros(5, dtype=np.float64)
        row = np.zeros(N2, dtype=np.float64)
        cseed = (base_seed + 1000039 * (ci + 1)) & 0xFFFFFFFFFFFFFFFF
        LIB_ITER.run_iter_str2_ward_chain(
            group_id, L2, bg_mode, float(b0), float(kappa1), float(kappa2),
            n_therm, n_meas, n_skip, ctypes.c_uint64(cseed),
            diag.ctypes.data_as(c_dbl_p), row.ctypes.data_as(c_dbl_p),
        )
        return diag, row

    res_list = list(pool.map(worker, range(n_chains)))
    diags = np.array([x[0] for x in res_list])
    rows = np.array([x[1] for x in res_list])
    out = analyze_ward_chains(
        L2, bg_mode, diags, rows, n_train,
        extra_labels=[(2, "plaq_U"), (3, "plaq_V1"), (4, "align_V1_B1")],
    )
    out.update({
        "group": GROUP_NAMES[group_id],
        "L0": 4 * L2, "L1": 2 * L2, "L2": L2,
        "b0": b0, "kappa1": kappa1, "kappa2": kappa2,
    })
    return out


def main():
    t0 = time.time()
    out_all = {"self_tests": {}, "exp_a1_ab_hk_pin": {}, "exp_a2_hk_str4": {}, "exp_b_iter_str2": {}}

    # Load Wave 20 single-step str4 reference if available
    w20_ref_path = os.path.join(BASE_DIR, "wave20_strL_hk_results.json")
    w20_ref = json.load(open(w20_ref_path)) if os.path.exists(w20_ref_path) else None

    with ThreadPoolExecutor(max_workers=N_WORKERS) as pool:
        log("=" * 88)
        log("WAVE 21 PART 2 — MANDATORY EXACT SELF-TESTS (5/5 MUST PASS)")
        log("=" * 88)

        # ---- ST1: Dynamic Clenshaw vs Paired Menotti-Onofri Dual ----
        st1_errs = {str(b): float(LIB_HK.test_su2_hk_duality_max_err(b)) for b in (0.65, 1.50, 2.00, 2.45)}
        max_st1 = max(st1_errs.values())
        assert max_st1 < 1e-12, f"ST1 failed: {st1_errs}"
        out_all["self_tests"]["st1_clenshaw_vs_dual"] = {"errs": st1_errs, "max_err": max_st1, "pass": True}
        log(f"  [ST1 Clenshaw(kmax_eff) vs Paired Dual] max_rel_err = {max_st1:.2e} -> PASS")

        # ---- ST2: Exact HK Derivatives & Antipode Thm 22B-1 vs 4th-Order Central FD ----
        st2 = {}
        max_st2 = 0.0
        for kap in (1.50, 4.00, 6.00, 7.20, 10.0):
            errs = np.zeros(4, dtype=np.float64)
            LIB_HK.test_su2_hk_derivs(kap, errs.ctypes.data_as(c_dbl_p))
            e_list = [float(x) for x in errs]
            st2[str(kap)] = {"f1_fd": e_list[0], "f2_fd": e_list[1], "nf1s_fd": e_list[2], "antipode_22B1": e_list[3]}
            max_st2 = max(max_st2, max(e_list))
            assert max(e_list[:3]) < 1e-8 and e_list[3] < 1e-10, f"ST2 failed at kappa={kap}: {e_list}"
        out_all["self_tests"]["st2_hk_derivs_and_antipode"] = {"by_kappa": st2, "max_err": max_st2, "pass": True}
        log(f"  [ST2 HK f', f'', -f'/sin & Thm 22B-1 antipode] max_err = {max_st2:.2e} -> PASS")

        # ---- ST3: b0 = 0 Haar Null Check for HK+HK Soft Pin (pin_mode = 1, kappa = 6.0!) ----
        r_st3 = run_hk_strL_point(pool, 0, 3, 2, 0, 1, 0.0, 6.0, 18, 6, 40, 140, 1, 31000)
        ok_st3 = (abs(r_st3["h"]) < 0.06) and (abs(r_st3["S_held"]) < 0.25)
        out_all["self_tests"]["st3_hk_pin_haar_null"] = {
            "h": r_st3["h"], "h_se": r_st3["h_se"],
            "S_held": r_st3["S_held"], "S_held_se": r_st3["S_held_se"],
            "acc_global": r_st3["acc_global"], "acc_mh": r_st3["acc_mh"], "pass": ok_st3,
        }
        log(f"  [ST3 HK+HK pin b0=0, k=6.0 Haar null] h={r_st3['h']:+.4f}±{r_st3['h_se']:.4f}, "
            f"S_held={r_st3['S_held']:+.4f}±{r_st3['S_held_se']:.4f}, acc_kp={r_st3['acc_global']:.3f} -> {'PASS' if ok_st3 else 'FAIL'}")
        assert ok_st3, f"ST3 failed: {r_st3}"

        # ---- ST4: b0 = 0, k1 = k2 = 4.0 Haar Null + Exact Bessel Alignment for 2-Step str2->str2 ----
        exact_al = {
            0: float(bessel_iv(2, 4.0) / bessel_iv(1, 4.0)),          # SU(2): I_2(4)/I_1(4) = 0.659633
            2: float(bessel_iv(1, 4.0) / bessel_iv(0, 4.0)),          # U(1):  I_1(4)/I_0(4) = 0.863522
            1: float(bessel_iv(1, 4.0) / (bessel_iv(0, 4.0) + 1.0)),  # O(2):  I_1(4)/(I_0(4)+1) = 0.793326
        }
        st4 = {}
        for gid in (0, 2, 1):
            r = run_iter_str2_point(pool, gid, 2, 0, 0.0, 4.0, 4.0, 18, 6, 40, 160, 1, 32000 + 100 * gid)
            al_ex = exact_al[gid]
            z_al = abs(r["align_V1_B1"] - al_ex) / max(1e-6, r["align_V1_B1_se"])
            ok = (abs(r["h"]) < max(0.05, 3.5 * r["h_se"])) and (abs(r["S_held"]) < max(0.25, 3.5 * r["S_held_se"])) and (abs(r["plaq_V1"]) < 0.01) and (z_al < 4.5)
            st4[GROUP_NAMES[gid]] = {
                "h": r["h"], "h_se": r["h_se"], "S_held": r["S_held"], "S_held_se": r["S_held_se"],
                "plaq_V1": r["plaq_V1"], "align_V1_B1": r["align_V1_B1"], "align_exact": al_ex, "z_align": z_al, "pass": ok,
            }
            log(f"  [ST4 iter-str2 b0=0 {GROUP_NAMES[gid]:5s}] h={r['h']:+.4f}±{r['h_se']:.4f}, "
                f"S_held={r['S_held']:+.4f}±{r['S_held_se']:.4f}, "
                f"<V1.B1>={r['align_V1_B1']:.5f} (exact {al_ex:.5f}, z={z_al:.2f}) -> {'PASS' if ok else 'FAIL'}")
            assert ok, f"ST4 failed for {GROUP_NAMES[gid]}: {st4[GROUP_NAMES[gid]]}"
        out_all["self_tests"]["st4_iter_str2_haar_null_and_bessel"] = st4

        # ---- ST5: Wave 20 HK+VMF 6^4->3^4 str2 Replay at b_HK = 1.50 ----
        r_st5 = run_hk_strL_point(pool, 0, 3, 2, 0, 0, 1.50, 6.0, 18, 6, 100, 300, 2, 33000)
        w20_hk150 = [x["V_I"] for x in w20_ref["exp2"]["hk_and_villain_6to3"]
                     if x["model"] == "SU(2)_HK" and abs(x["b_hk"] - 1.50) < 1e-6][0]
        h_ref, h_ref_se = w20_hk150["h"], w20_hk150["h_se"]
        s_ref, s_ref_se = w20_hk150["S_held"], w20_hk150["S_held_se"]
        zh = abs(r_st5["h"] - h_ref) / math.sqrt(r_st5["h_se"]**2 + h_ref_se**2)
        zs = abs(r_st5["S_held"] - s_ref) / math.sqrt(r_st5["S_held_se"]**2 + s_ref_se**2)
        ok_st5 = (zh < 3.5) and (zs < 3.5)
        out_all["self_tests"]["st5_wave20_hk_vmf_replay"] = {
            "h": r_st5["h"], "h_se": r_st5["h_se"], "h_w20": h_ref, "zh": zh,
            "S_held": r_st5["S_held"], "S_held_se": r_st5["S_held_se"], "S_w20": s_ref, "zs": zs, "pass": ok_st5,
        }
        log(f"  [ST5 Wave 20 HK+VMF replay b=1.50] h={r_st5['h']:.5f}±{r_st5['h_se']:.5f} (W20 {h_ref:.5f}, z={zh:.2f}), "
            f"S_held={r_st5['S_held']:.4f}±{r_st5['S_held_se']:.4f} (W20 {s_ref:.4f}, z={zs:.2f}) -> {'PASS' if ok_st5 else 'FAIL'}")
        assert ok_st5, f"ST5 failed: zh={zh}, zs={zs}"
        log(f"ALL 5/5 MANDATORY SELF-TESTS PASSED in {time.time() - t0:.1f}s!\n")

        # =================================================================================
        # EXPERIMENT A1: 6^4 -> 3^4 str2 A/B TEST: Hybrid HK+VMF vs HK+HK Soft Pin!
        # =================================================================================
        log("=" * 88)
        log("EXPERIMENT A1: 6^4 -> 3^4 str2 A/B TEST — Hybrid HK+VMF vs. HK+HK Soft Pin (Thm 22B-1!)")
        log("=" * 88)
        t_a1 = time.time()
        for pin_mode, plabel in [(0, "HK_VMF"), (1, "HK_HK")]:
            out_all["exp_a1_ab_hk_pin"][plabel] = {}
            for b_hk in (1.50, 1.65, 1.80):
                kap = 4.0 * b_hk
                rI = run_hk_strL_point(pool, 0, 3, 2, 0, pin_mode, b_hk, kap, 18, 6, 120, 360, 2,
                                       41000 + 1000 * pin_mode + int(100 * b_hk))
                rF = run_hk_strL_point(pool, 0, 3, 2, 1, pin_mode, b_hk, kap, 18, 6, 120, 360, 2,
                                       45000 + 1000 * pin_mode + int(100 * b_hk))
                out_all["exp_a1_ab_hk_pin"][plabel][f"{b_hk:.2f}"] = {"V_I": rI, "V_flip": rF}
                log(f"  [{plabel:6s} b_HK={b_hk:.2f} k={kap:.1f}] "
                    f"V=I: h={rI['h']:.4f}±{rI['h_se']:.4f}, W3={rI['ward_L3']:.4f}, S_h={rI['S_held']:.4f}±{rI['S_held_se']:.4f}, acc={rI['acc_global']:.2f} | "
                    f"V_flip: a_F={rF['a_Flip']:+.4f}±{rF['a_Flip_se']:.4f}, S_hF={rF['S_held']:.4f}±{rF['S_held_se']:.4f}, dotF={rF['mean_dot']:+.4f}")
        log(f"Exp A1 finished in {time.time() - t_a1:.1f}s!\n")

        # =================================================================================
        # EXPERIMENT A2: 12^4 -> 3^4 str4 Non-Parallel Hybrid HK+VMF (SU(2) K_b vs U(1) Villain)
        # =================================================================================
        log("=" * 88)
        log("EXPERIMENT A2: 12^4 -> 3^4 str4 NON-PARALLEL HYBRID HK+VMF (SU(2) K_b vs U(1) Villain)")
        log("=" * 88)
        t_a2 = time.time()
        out_all["exp_a2_hk_str4"]["SU2_HK_VMF"] = {}
        for b_hk in (1.80, 1.95, 2.10, 2.25, 2.35, 2.45):
            kap = 4.0 * b_hk
            t_pt = time.time()
            rI = run_hk_strL_point(pool, 0, 3, 4, 0, 0, b_hk, kap, 18, 6, 60, 140, 2, 51000 + int(100 * b_hk))
            rF = run_hk_strL_point(pool, 0, 3, 4, 1, 0, b_hk, kap, 18, 6, 60, 140, 2, 55000 + int(100 * b_hk))
            out_all["exp_a2_hk_str4"]["SU2_HK_VMF"][f"{b_hk:.2f}"] = {"V_I": rI, "V_flip": rF}
            log(f"  [SU2_HK+VMF str4 b_HK={b_hk:.2f}] ({time.time()-t_pt:.1f}s) "
                f"<P>={rI['mean_plaq']:.4f} | "
                f"V=I: h={rI['h']:.4f}±{rI['h_se']:.4f}, W3={rI['ward_L3']:.4f}±{rI['ward_L3_se']:.4f}, S_h={rI['S_held']:.4f}±{rI['S_held_se']:.4f} | "
                f"V_flip: a_F={rF['a_Flip']:+.4f}±{rF['a_Flip_se']:.4f}, S_hF={rF['S_held']:.4f}±{rF['S_held_se']:.4f}")

        out_all["exp_a2_hk_str4"]["U1_Villain_VMF"] = {}
        for b_vil in (1.80, 2.10, 2.35):
            kap = 4.0 * b_vil
            t_pt = time.time()
            rI = run_hk_strL_point(pool, 2, 3, 4, 0, 0, b_vil, kap, 18, 6, 60, 140, 2, 58000 + int(100 * b_vil))
            rF = run_hk_strL_point(pool, 2, 3, 4, 1, 0, b_vil, kap, 18, 6, 60, 140, 2, 59000 + int(100 * b_vil))
            out_all["exp_a2_hk_str4"]["U1_Villain_VMF"][f"{b_vil:.2f}"] = {"V_I": rI, "V_flip": rF}
            log(f"  [U1_Vil+VMF str4 b_Vl={b_vil:.2f}] ({time.time()-t_pt:.1f}s) "
                f"<P>={rI['mean_plaq']:.4f} | "
                f"V=I: h={rI['h']:.4f}±{rI['h_se']:.4f}, W3={rI['ward_L3']:.4f}, S_h={rI['S_held']:.4f}±{rI['S_held_se']:.4f} | "
                f"V_flip: a_F={rF['a_Flip']:+.4f}±{rF['a_Flip_se']:.4f}, S_hF={rF['S_held']:.4f}±{rF['S_held_se']:.4f}")
        log(f"Exp A2 finished in {time.time() - t_a2:.1f}s!\n")

        # =================================================================================
        # EXPERIMENT B: DIRECT 2-STEP ITERATED str2 -> str2 (12^4 -> 6^4 -> 3^4, a1=a2=4.0)
        # =================================================================================
        log("=" * 88)
        log("EXPERIMENT B: 2-STEP ITERATED str2 -> str2 (12^4 -> 6^4 -> 3^4, alpha_1 = alpha_2 = 4.0)")
        log("=" * 88)
        t_b = time.time()
        b_grid = {
            0: [1.80, 2.00, 2.20, 2.30, 2.40],
            2: [1.80, 2.00, 2.30],
            1: [1.80, 2.00, 2.30],
        }
        for gid in (0, 2, 1):
            gname = GROUP_NAMES[gid]
            out_all["exp_b_iter_str2"][gname] = {}
            for b0 in b_grid[gid]:
                k1 = 4.0 * b0
                k2 = 4.0 * b0
                t_pt = time.time()
                rI = run_iter_str2_point(pool, gid, 3, 0, b0, k1, k2, 18, 6, 100, 260, 2,
                                         61000 + 2000 * gid + int(100 * b0))
                rF = run_iter_str2_point(pool, gid, 3, 1, b0, k1, k2, 18, 6, 100, 260, 2,
                                         71000 + 2000 * gid + int(100 * b0))
                rec = {"V_I": rI, "V_flip": rF}
                # Attach Wave 20 1-step str4 reference at matching (group, b0) if present
                if w20_ref and "str4_12to3" in w20_ref["exp1"]:
                    matches = [x for x in w20_ref["exp1"]["str4_12to3"]
                               if x.get("group") == gname and abs(x.get("b0", -1.0) - b0) < 1e-6]
                    if matches:
                        rec["w20_1step_str4_ref"] = matches[0]
                out_all["exp_b_iter_str2"][gname][f"{b0:.2f}"] = rec
                log(f"  [iter-str2 {gname:5s} b0={b0:.2f}] ({time.time()-t_pt:.1f}s) "
                    f"<P_U>={rI['plaq_U']:.4f}, <P_V1>={rI['plaq_V1']:.4f}, <V1.B1>={rI['align_V1_B1']:.4f} | "
                    f"V2=I: h2={rI['h']:.4f}±{rI['h_se']:.4f}, W3={rI['ward_L3']:.4f}, S_h={rI['S_held']:.4f}±{rI['S_held_se']:.4f} | "
                    f"V2_F: a_F={rF['a_Flip']:+.4f}±{rF['a_Flip_se']:.4f}, S_hF={rF['S_held']:.4f}±{rF['S_held_se']:.4f}")
        log(f"Exp B finished in {time.time() - t_b:.1f}s!\n")

    out_all["total_wall_sec"] = time.time() - t0
    out_path = os.path.join(BASE_DIR, "wave21_pillar4_results.json")
    with open(out_path, "w") as f:
        json.dump(out_all, f, indent=2)
    log(f"Saved full Wave 21 Pillar-4 results to {out_path} (total wall time: {out_all['total_wall_sec']:.1f}s)")


if __name__ == "__main__":
    main()
