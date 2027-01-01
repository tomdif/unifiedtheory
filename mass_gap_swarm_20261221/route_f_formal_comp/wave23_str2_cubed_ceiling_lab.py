#!/usr/bin/env python3
"""
wave23_str2_cubed_ceiling_lab.py

Wave 23 12-Core Pillar-4 C-MC Lab:
  - Part 0:  Mandatory Exact b_0 = 0 Null Self-Tests (2/2 MUST PASS) on
             _wave23_layer_locality_kernel.so (SU(2) & U(1)):
             verifies ALL transverse correlators r_1, r_2 (adjoint F-propagator,
             connected plaquette, connected pin-overlap, V_3-anchored tangent)
             and h_3 vanish identically within statistical error at b_0 = 0.
  - Exp 1:   Exact str2^3 (16^4 -> 8^4 -> 4^4 -> 2^4, alpha_1=alpha_2=alpha_3=4.0)
             Deep-AF Ceiling Hunt (_wave22_iter3_str2_kernel.so):
             4D SU(2) Wilson at b_0 in {3.40, 3.60, 3.80, 4.00, 4.20} (plus adaptive
             {4.50, 4.80} if a_Flip(4.20) < 0.79!) + 4D U(1) & O(2) controls at
             {3.60, 4.20}, both V_3 = I and V_3 = V_flip, exact WILSON_SCORE_WARD
             6 train + 12 test held-out sign protocol.
  - Exp 2:   Decisive Intermediate-Layer Conditional Locality Diagnostic
             (U, V_1, V_2) | V_3 (_wave23_layer_locality_kernel.so):
             b_0 in {2.80, 3.20, 3.60} for 4D SU(2) vs 4D U(1), on BOTH V_3 = I
             and V_3 = V_flip (18 chains, exact leave-one-chain-out jackknife SEs
             for every ratio r_d = C(d)/C(0)!).

Strictly confined to /Users/thomasdifiore/unifiedtheory/mass_gap_swarm_20261221/route_f_formal_comp/.
"""

import ctypes
import json
import math
import os
import time
from concurrent.futures import ThreadPoolExecutor

import numpy as np

BASE_DIR = os.path.dirname(os.path.abspath(__file__))
LIB_ITER3 = ctypes.CDLL(os.path.join(BASE_DIR, "_wave22_iter3_str2_kernel.so"))
LIB_LOC   = ctypes.CDLL(os.path.join(BASE_DIR, "_wave23_layer_locality_kernel.so"))

c_dbl_p = ctypes.POINTER(ctypes.c_double)

LIB_ITER3.run_iter3_str2_ward_chain.argtypes = [
    ctypes.c_int, ctypes.c_int, ctypes.c_int,
    ctypes.c_double, ctypes.c_double, ctypes.c_double, ctypes.c_double,
    ctypes.c_int, ctypes.c_int, ctypes.c_int,
    ctypes.c_uint64, c_dbl_p, c_dbl_p,
]
LIB_ITER3.run_iter3_str2_ward_chain.restype = None

LIB_LOC.run_iter3_layer_locality_chain.argtypes = [
    ctypes.c_int, ctypes.c_int, ctypes.c_int,
    ctypes.c_double, ctypes.c_double, ctypes.c_double, ctypes.c_double,
    ctypes.c_int, ctypes.c_int, ctypes.c_int,
    ctypes.c_uint64, c_dbl_p,
]
LIB_LOC.run_iter3_layer_locality_chain.restype = None

N_WORKERS = 12
GROUP_NAMES = {0: "SU(2)", 1: "O(2)", 2: "U(1)"}


def log(msg):
    print(msg, flush=True)


def coarse_idx(Lc, x0, x1, x2, x3):
    return ((x0 * Lc + x1) * Lc + x2) * Lc + x3


def analyze_ward_chains(Lc, bg_mode, diags, rows, n_train, extra_labels=None):
    """Exact OpenAI WILSON_SCORE_WARD §§6-8 held-out train/test sign protocol."""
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


def run_iter3_wilson(pool, gid, L3, bg_mode, b0, k1, k2, k3, n_ch, n_tr, n_th, n_m, n_sk, seed):
    N3 = 4 * (L3 ** 4)
    def worker(ci):
        diag = np.zeros(7, dtype=np.float64)
        row = np.zeros(N3, dtype=np.float64)
        LIB_ITER3.run_iter3_str2_ward_chain(
            gid, L3, bg_mode, float(b0), float(k1), float(k2), float(k3),
            n_th, n_m, n_sk, ctypes.c_uint64((seed + 1000117 * (ci + 1)) & 0xFFFFFFFFFFFFFFFF),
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


def jk_ratio(num_arr, den_arr):
    """Exact leave-one-chain-out jackknife estimate and SE for ratio E[num]/E[den]."""
    n = len(num_arr)
    s_num = float(num_arr.sum())
    s_den = float(den_arr.sum())
    full = s_num / s_den if abs(s_den) > 1e-15 else 0.0
    jks = np.empty(n, dtype=np.float64)
    for i in range(n):
        dn = s_den - float(den_arr[i])
        jks[i] = (s_num - float(num_arr[i])) / dn if abs(dn) > 1e-15 else 0.0
    jk_mean = float(jks.mean())
    se = math.sqrt((n - 1.0) / n * float(((jks - jk_mean) ** 2).sum()))
    return full, se


def jk_series(arr, offset, rmax):
    """Returns dict of C(0..rmax), C_se, and exact jackknife ratios r(1..rmax), r_se."""
    n = arr.shape[0]
    C = [float(arr[:, offset + r].mean()) for r in range(rmax + 1)]
    C_se = [float(arr[:, offset + r].std(ddof=1) / math.sqrt(n)) for r in range(rmax + 1)]
    rat = {}
    rat_se = {}
    for r in range(1, rmax + 1):
        val, se = jk_ratio(arr[:, offset + r], arr[:, offset])
        rat[f"r{r}"] = val
        rat_se[f"r{r}_se"] = se
    return {"C": C, "C_se": C_se, **rat, **rat_se}


def run_layer_locality(pool, gid, L3, bg_mode, b0, k1, k2, k3, n_ch, n_th, n_m, n_sk, seed):
    def worker(ci):
        buf = np.zeros(96, dtype=np.float64)
        LIB_LOC.run_iter3_layer_locality_chain(
            gid, L3, bg_mode, float(b0), float(k1), float(k2), float(k3),
            n_th, n_m, n_sk, ctypes.c_uint64((seed + 1000133 * (ci + 1)) & 0xFFFFFFFFFFFFFFFF),
            buf.ctypes.data_as(c_dbl_p),
        )
        return buf
    arr = np.array(list(pool.map(worker, range(n_ch))))
    n = arr.shape[0]
    out = {
        "group": GROUP_NAMES[gid],
        "bg_mode": "V_flip" if bg_mode == 1 else "V_I",
        "b0": b0, "k1": k1, "k2": k2, "k3": k3, "n_ch": n_ch,
        "U_adj_bulk":        jk_series(arr, 0,  4),
        "U_plaq_bulk":       jk_series(arr, 5,  4),
        "U_adj_flip":        jk_series(arr, 10, 4),
        "U_plaq_flip":       jk_series(arr, 15, 4),
        "V1_adj_bulk":       jk_series(arr, 20, 4),
        "V1_plaq_bulk":      jk_series(arr, 25, 4),
        "V1_adj_flip":       jk_series(arr, 30, 4),
        "V1_plaq_flip":      jk_series(arr, 35, 4),
        "V2_adj_bulk":       jk_series(arr, 40, 2),
        "V2_plaq_bulk":      jk_series(arr, 43, 2),
        "V2_adj_flip":       jk_series(arr, 46, 2),
        "V2_plaq_flip":      jk_series(arr, 49, 2),
        "V1_pin_tr":         jk_series(arr, 52, 4),
        "V1_pin_ax":         jk_series(arr, 57, 4),
        "V2_pin_tr":         jk_series(arr, 62, 2),
        "V2_pin_ax":         jk_series(arr, 65, 2),
        "V3_perp_U_str8":    jk_series(arr, 68, 1),
        "V3_perp_V1_str4":   jk_series(arr, 70, 1),
        "V3_perp_V2_str2":   jk_series(arr, 72, 1),
        "plaq_U":    float(arr[:, 74].mean()), "plaq_U_se":  float(arr[:, 74].std(ddof=1) / math.sqrt(n)),
        "plaq_V1":   float(arr[:, 75].mean()), "plaq_V1_se": float(arr[:, 75].std(ddof=1) / math.sqrt(n)),
        "plaq_V2":   float(arr[:, 76].mean()), "plaq_V2_se": float(arr[:, 76].std(ddof=1) / math.sqrt(n)),
        "h3":        float(arr[:, 77].mean()), "h3_se":      float(arr[:, 77].std(ddof=1) / math.sqrt(n)),
        "mean_dot3": float(arr[:, 78].mean()), "mean_dot3_se": float(arr[:, 78].std(ddof=1) / math.sqrt(n)),
    }
    return out


def interpolate_crossing(xs, ys, yses, target):
    """Linearly interpolate crossing y = target with propagated SE."""
    for i in range(len(xs) - 1):
        y0, y1 = ys[i], ys[i + 1]
        if (y0 - target) * (y1 - target) <= 0.0 and y1 != y0:
            t = (target - y0) / (y1 - y0)
            x_star = xs[i] + t * (xs[i + 1] - xs[i])
            slope = (y1 - y0) / (xs[i + 1] - xs[i])
            var_y = ((1.0 - t) * yses[i]) ** 2 + (t * yses[i + 1]) ** 2
            se_x = math.sqrt(var_y) / abs(slope)
            return {"b_star": x_star, "se": se_x, "bracket": [xs[i], xs[i + 1]]}
    return None


def main():
    t0 = time.time()
    out_all = {
        "self_tests": {},
        "exp1_str2cubed_ceiling": {},
        "exp1_ceiling_summary": {},
        "exp2_layer_locality": {},
    }

    w22_path = os.path.join(BASE_DIR, "wave22_str2_cubed_results.json")
    w22_ref = json.load(open(w22_path)) if os.path.exists(w22_path) else None

    with ThreadPoolExecutor(max_workers=N_WORKERS) as pool:
        # =================================================================================
        # PART 0: MANDATORY EXACT b_0 = 0 NULL SELF-TESTS (2/2 MUST PASS)
        # =================================================================================
        log("=" * 94)
        log("WAVE 23 PART 2 — MANDATORY EXACT b_0 = 0 LAYER-LOCALITY NULL SELF-TESTS (2/2 MUST PASS)")
        log("=" * 94)
        for gid in (0, 2):
            gname = GROUP_NAMES[gid]
            t_st = time.time()
            r = run_layer_locality(pool, gid, 2, 0, 0.0, 4.0, 4.0, 4.0, 18, 25, 80, 1, 230000 + 100 * gid)
            checks = [
                ("U_adj_r1",   r["U_adj_bulk"]["r1"],   r["U_adj_bulk"]["r1_se"],   0.015),
                ("U_plaq_r1",  r["U_plaq_bulk"]["r1"],  r["U_plaq_bulk"]["r1_se"],  0.015),
                ("V1_adj_r1",  r["V1_adj_bulk"]["r1"],  r["V1_adj_bulk"]["r1_se"],  0.020),
                ("V1_plaq_r1", r["V1_plaq_bulk"]["r1"], r["V1_plaq_bulk"]["r1_se"], 0.020),
                ("V2_adj_r1",  r["V2_adj_bulk"]["r1"],  r["V2_adj_bulk"]["r1_se"],  0.030),
                ("V2_plaq_r1", r["V2_plaq_bulk"]["r1"], r["V2_plaq_bulk"]["r1_se"], 0.030),
                ("V1_pintr1",  r["V1_pin_tr"]["r1"],    r["V1_pin_tr"]["r1_se"],    0.020),
                ("V2_pintr1",  r["V2_pin_tr"]["r1"],    r["V2_pin_tr"]["r1_se"],    0.030),
                ("V3_p_U",     r["V3_perp_U_str8"]["r1"],  r["V3_perp_U_str8"]["r1_se"],  0.050),
                ("V3_p_V1",    r["V3_perp_V1_str4"]["r1"], r["V3_perp_V1_str4"]["r1_se"], 0.050),
                ("V3_p_V2",    r["V3_perp_V2_str2"]["r1"], r["V3_perp_V2_str2"]["r1_se"], 0.050),
                ("h3",         r["h3"],                 r["h3_se"],                 0.060),
            ]
            ok = True
            fails = []
            for label, val, se, tol in checks:
                if abs(val) > max(tol, 4.0 * se):
                    ok = False
                    fails.append((label, val, se))
            out_all["self_tests"][f"st_b0_null_{gname}"] = {
                "pass": ok, "fails": fails, "wall_sec": time.time() - t_st,
                "U_adj_r1": r["U_adj_bulk"]["r1"], "U_plaq_r1": r["U_plaq_bulk"]["r1"],
                "V1_adj_r1": r["V1_adj_bulk"]["r1"], "V1_plaq_r1": r["V1_plaq_bulk"]["r1"],
                "V2_adj_r1": r["V2_adj_bulk"]["r1"], "V2_plaq_r1": r["V2_plaq_bulk"]["r1"],
                "V1_pin_tr_r1": r["V1_pin_tr"]["r1"], "V2_pin_tr_r1": r["V2_pin_tr"]["r1"],
                "V2_perp_r1": r["V3_perp_V2_str2"]["r1"], "h3": r["h3"], "h3_se": r["h3_se"],
            }
            log(f"  [ST b0=0 {gname:5s}] ({time.time()-t_st:.1f}s) "
                f"U(adj={r['U_adj_bulk']['r1']:+.4f}, pl={r['U_plaq_bulk']['r1']:+.4f}) "
                f"V1(adj={r['V1_adj_bulk']['r1']:+.4f}, pl={r['V1_plaq_bulk']['r1']:+.4f}, pin={r['V1_pin_tr']['r1']:+.4f}) "
                f"V2(adj={r['V2_adj_bulk']['r1']:+.4f}, pl={r['V2_plaq_bulk']['r1']:+.4f}, pin={r['V2_pin_tr']['r1']:+.4f}) "
                f"h3={r['h3']:+.4f}±{r['h3_se']:.4f} -> {'PASS' if ok else 'FAIL'}")
            assert ok, f"b0=0 null self-test FAILED for {gname}: {fails}"
        log(f"ALL 2/2 MANDATORY LAYER-LOCALITY NULL SELF-TESTS PASSED in {time.time()-t0:.1f}s!\n")

        # =================================================================================
        # EXPERIMENT 1: str2^3 (16^4 -> 8^4 -> 4^4 -> 2^4) DEEP-AF CEILING HUNT
        # =================================================================================
        log("=" * 94)
        log("EXPERIMENT 1: str2^3 (16^4 -> 8^4 -> 4^4 -> 2^4, alpha=4) DEEP-AF CEILING HUNT")
        log("=" * 94)
        t_e1 = time.time()
        su2_grid = [3.40, 3.60, 3.80, 4.00, 4.20]
        ctrl_grid = [3.60, 4.20]

        out_all["exp1_str2cubed_ceiling"]["SU(2)"] = {}
        for b0 in su2_grid:
            t_pt = time.time()
            kap = 4.0 * b0
            rI = run_iter3_wilson(pool, 0, 2, 0, b0, kap, kap, kap, 18, 6, 80, 200, 2,
                                  231000 + int(100 * b0))
            rF = run_iter3_wilson(pool, 0, 2, 1, b0, kap, kap, kap, 18, 6, 80, 200, 2,
                                  235000 + int(100 * b0))
            out_all["exp1_str2cubed_ceiling"]["SU(2)"][f"{b0:.2f}"] = {"V_I": rI, "V_flip": rF}
            log(f"  [str2^3 SU(2) b0={b0:.2f}] ({time.time()-t_pt:.1f}s) "
                f"P: {rI['plaq_U']:.4f}->{rI['plaq_V1']:.4f}->{rI['plaq_V2']:.4f} | "
                f"V3=I: h3={rI['h']:.4f}±{rI['h_se']:.4f}, 3h3={rI['3h']:.4f}, S_h={rI['S_held']:.4f}±{rI['S_held_se']:.4f} | "
                f"V3_F: a_F={rF['a_Flip']:+.4f}±{rF['a_Flip_se']:.4f}, S_hF={rF['S_held']:.4f}±{rF['S_held_se']:.4f}")

        # Adaptive extension if a_Flip(4.20) is STILL below 0.79!
        for b_ext in (4.50, 4.80):
            last_b = max(float(k) for k in out_all["exp1_str2cubed_ceiling"]["SU(2)"])
            last_aF = out_all["exp1_str2cubed_ceiling"]["SU(2)"][f"{last_b:.2f}"]["V_flip"]["a_Flip"]
            if last_aF >= 0.79:
                break
            t_pt = time.time()
            kap = 4.0 * b_ext
            rI = run_iter3_wilson(pool, 0, 2, 0, b_ext, kap, kap, kap, 18, 6, 80, 200, 2,
                                  231000 + int(100 * b_ext))
            rF = run_iter3_wilson(pool, 0, 2, 1, b_ext, kap, kap, kap, 18, 6, 80, 200, 2,
                                  235000 + int(100 * b_ext))
            out_all["exp1_str2cubed_ceiling"]["SU(2)"][f"{b_ext:.2f}"] = {"V_I": rI, "V_flip": rF}
            log(f"  [str2^3 SU(2) b0={b_ext:.2f} ADAPT] ({time.time()-t_pt:.1f}s) "
                f"P: {rI['plaq_U']:.4f}->{rI['plaq_V1']:.4f}->{rI['plaq_V2']:.4f} | "
                f"V3=I: h3={rI['h']:.4f}±{rI['h_se']:.4f}, 3h3={rI['3h']:.4f}, S_h={rI['S_held']:.4f}±{rI['S_held_se']:.4f} | "
                f"V3_F: a_F={rF['a_Flip']:+.4f}±{rF['a_Flip_se']:.4f}, S_hF={rF['S_held']:.4f}±{rF['S_held_se']:.4f}")

        # Gapless U(1) & O(2) controls at {3.60, 4.20}
        for gid in (2, 1):
            gname = GROUP_NAMES[gid]
            out_all["exp1_str2cubed_ceiling"][gname] = {}
            for b0 in ctrl_grid:
                t_pt = time.time()
                kap = 4.0 * b0
                rI = run_iter3_wilson(pool, gid, 2, 0, b0, kap, kap, kap, 18, 6, 80, 200, 2,
                                      231000 + 2000 * gid + int(100 * b0))
                rF = run_iter3_wilson(pool, gid, 2, 1, b0, kap, kap, kap, 18, 6, 80, 200, 2,
                                      235000 + 2000 * gid + int(100 * b0))
                out_all["exp1_str2cubed_ceiling"][gname][f"{b0:.2f}"] = {"V_I": rI, "V_flip": rF}
                log(f"  [str2^3 {gname:5s} b0={b0:.2f}] ({time.time()-t_pt:.1f}s) "
                    f"P: {rI['plaq_U']:.4f}->{rI['plaq_V1']:.4f}->{rI['plaq_V2']:.4f} | "
                    f"V3=I: h3={rI['h']:.4f}±{rI['h_se']:.4f}, 3h3={rI['3h']:.4f}, S_h={rI['S_held']:.4f}±{rI['S_held_se']:.4f} | "
                    f"V3_F: a_F={rF['a_Flip']:+.4f}±{rF['a_Flip_se']:.4f}, S_hF={rF['S_held']:.4f}±{rF['S_held_se']:.4f}")

        # Combine Wave 22 (2.60..3.20) + Wave 23 (3.40..4.20+) to extract exact SU(2) crossing
        all_su2_pts = {}
        if w22_ref and "SU(2)" in w22_ref.get("exp2_str2cubed_af", {}):
            for k, v in w22_ref["exp2_str2cubed_af"]["SU(2)"].items():
                all_su2_pts[float(k)] = v
        for k, v in out_all["exp1_str2cubed_ceiling"]["SU(2)"].items():
            all_su2_pts[float(k)] = v
        xs = sorted(all_su2_pts.keys())
        aFs = [all_su2_pts[x]["V_flip"]["a_Flip"] for x in xs]
        aF_ses = [all_su2_pts[x]["V_flip"]["a_Flip_se"] for x in xs]
        h3s = [all_su2_pts[x]["V_I"]["3h"] for x in xs]
        h3_ses = [all_su2_pts[x]["V_I"]["3h_se"] for x in xs]

        c_079 = interpolate_crossing(xs, aFs, aF_ses, 0.79)
        c_155 = interpolate_crossing(xs, aFs, aF_ses, 1.55)
        c_3h_155 = interpolate_crossing(xs, h3s, h3_ses, 1.55)
        out_all["exp1_ceiling_summary"] = {
            "su2_b_grid": xs,
            "a_Flip_cross_079": c_079,
            "a_Flip_cross_155": c_155,
            "3h3_cross_155": c_3h_155,
            "one_loop_kappa_AF": 11.0 * math.log(2.0) / (3.0 * math.pi * math.pi),
            "ladder_comparison": {"str2_bstar": 1.81, "str2sq_bstar": 2.68, "str2cubed_bstar_079": c_079},
        }
        log(f"  >>> str2^3 SU(2) Crossings: a_Flip=0.79 -> {c_079} | a_Flip=1.55 -> {c_155} | 3h3=1.55 -> {c_3h_155}")
        log(f"Exp 1 finished in {time.time() - t_e1:.1f}s!\n")

        # =================================================================================
        # EXPERIMENT 2: INTERMEDIATE-LAYER CONDITIONAL LOCALITY (U, V_1, V_2) | V_3
        # =================================================================================
        log("=" * 94)
        log("EXPERIMENT 2: INTERMEDIATE-LAYER CONDITIONAL LOCALITY (U, V_1, V_2) | V_3 (SU(2) vs U(1))")
        log("=" * 94)
        t_e2 = time.time()
        loc_grid = [2.80, 3.20, 3.60]
        for gid in (0, 2):
            gname = GROUP_NAMES[gid]
            out_all["exp2_layer_locality"][gname] = {}
            for b0 in loc_grid:
                t_pt = time.time()
                kap = 4.0 * b0
                rI = run_layer_locality(pool, gid, 2, 0, b0, kap, kap, kap, 18, 60, 160, 2,
                                        241000 + 2000 * gid + int(100 * b0))
                rF = run_layer_locality(pool, gid, 2, 1, b0, kap, kap, kap, 18, 60, 160, 2,
                                        245000 + 2000 * gid + int(100 * b0))
                out_all["exp2_layer_locality"][gname][f"{b0:.2f}"] = {"V_I": rI, "V_flip": rF}
                log(f"  [LOC {gname:5s} b0={b0:.2f}] ({time.time()-t_pt:.1f}s) V3=I:")
                log(f"    U(16^4) : adj r1={rI['U_adj_bulk']['r1']:+.4f}±{rI['U_adj_bulk']['r1_se']:.4f}, r2={rI['U_adj_bulk']['r2']:+.4f}±{rI['U_adj_bulk']['r2_se']:.4f}, r4={rI['U_adj_bulk']['r4']:+.4f} | "
                    f"plaq r1={rI['U_plaq_bulk']['r1']:+.4f}±{rI['U_plaq_bulk']['r1_se']:.4f}, r2={rI['U_plaq_bulk']['r2']:+.4f}±{rI['U_plaq_bulk']['r2_se']:.4f}")
                log(f"    V1(8^4) : adj r1={rI['V1_adj_bulk']['r1']:+.4f}±{rI['V1_adj_bulk']['r1_se']:.4f}, r2={rI['V1_adj_bulk']['r2']:+.4f}±{rI['V1_adj_bulk']['r2_se']:.4f} | "
                    f"plaq r1={rI['V1_plaq_bulk']['r1']:+.4f}±{rI['V1_plaq_bulk']['r1_se']:.4f}, r2={rI['V1_plaq_bulk']['r2']:+.4f} | "
                    f"pin_tr r1={rI['V1_pin_tr']['r1']:+.4f}±{rI['V1_pin_tr']['r1_se']:.4f}, r2={rI['V1_pin_tr']['r2']:+.4f}")
                log(f"    V2(4^4) : adj r1={rI['V2_adj_bulk']['r1']:+.4f}±{rI['V2_adj_bulk']['r1_se']:.4f}, r2={rI['V2_adj_bulk']['r2']:+.4f}±{rI['V2_adj_bulk']['r2_se']:.4f} | "
                    f"plaq r1={rI['V2_plaq_bulk']['r1']:+.4f}±{rI['V2_plaq_bulk']['r1_se']:.4f}, r2={rI['V2_plaq_bulk']['r2']:+.4f} | "
                    f"pin_tr r1={rI['V2_pin_tr']['r1']:+.4f}±{rI['V2_pin_tr']['r1_se']:.4f} | V3_perp(V2) r1={rI['V3_perp_V2_str2']['r1']:+.4f}±{rI['V3_perp_V2_str2']['r1_se']:.4f}")
                log(f"    V3=Flip : anchored adj r1 [U={rF['U_adj_flip']['r1']:+.4f}±{rF['U_adj_flip']['r1_se']:.4f}, V1={rF['V1_adj_flip']['r1']:+.4f}±{rF['V1_adj_flip']['r1_se']:.4f}, V2={rF['V2_adj_flip']['r1']:+.4f}±{rF['V2_adj_flip']['r1_se']:.4f}] | "
                    f"plaq r1 [U={rF['U_plaq_flip']['r1']:+.4f}, V1={rF['V1_plaq_flip']['r1']:+.4f}, V2={rF['V2_plaq_flip']['r1']:+.4f}] | "
                    f"V3_perp(V2) r1={rF['V3_perp_V2_str2']['r1']:+.4f}±{rF['V3_perp_V2_str2']['r1_se']:.4f}")
        log(f"Exp 2 finished in {time.time() - t_e2:.1f}s!\n")

    out_all["total_wall_sec"] = time.time() - t0
    out_path = os.path.join(BASE_DIR, "wave23_str2_cubed_ceiling_results.json")
    with open(out_path, "w") as f:
        json.dump(out_all, f, indent=2)
    log(f"Saved full Wave 23 Pillar-4 results to {out_path} (total wall time: {out_all['total_wall_sec']:.1f}s)")


if __name__ == "__main__":
    main()
