#!/usr/bin/env python3
"""
wave20_strL_hk_lab.py

Wave 20 12-Core Pillar-4 C-MC Lab:
  - Part 0: 5 Mandatory Exact Analytic & OpenAI Cross-Check Self-Tests (ALL MUST PASS!)
  - Exp 1:  High-Statistics Verification of str4 (8^4 -> 2^4 AND non-parallel 12^4 -> 3^4)
            & str8 (16^4 -> 2^4) Asymptotic-Freedom Scaling (SU(2) vs U(1) & O(2)),
            using OpenAI WILSON_SCORE_WARD §§6-8 exact zero-mean + held-out train/test signs
            (6 train + 12 test independent chains) at BOTH V = I and V = V_flip!
  - Exp 2:  Exact 4D SU(2) Heat-Kernel K_b (k_max = 40 Clenshaw) vs. 4D U(1) Villain
            (b_c^{Vil} = 0.642) & 4D SU(2) Wilson on 6^4 -> 3^4 (str2, alpha = 4.0) across
            b_HK in {0.65, 1.00, 1.50, 1.80, 2.00, 2.20}, measuring h(I), exact Ward LB
            W_{L=3} = 2|j| + 3|h-j|, held-out S_e(I), and V_flip (a_Flip, S_e(V_flip))
            directly against OpenAI's 2.37 / 0.79 (and L_c=3 2.10 / 1.05) criteria!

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
LIB_STRL = ctypes.CDLL(os.path.join(BASE_DIR, "_wave20_strL_ward_kernel.so"))
LIB_HK   = ctypes.CDLL(os.path.join(BASE_DIR, "_wave20_heat_kernel_kernel.so"))

c_dbl_p = ctypes.POINTER(ctypes.c_double)

LIB_STRL.run_strL_ward_chain.argtypes = [
    ctypes.c_int, ctypes.c_int, ctypes.c_int, ctypes.c_int,
    ctypes.c_double, ctypes.c_double,
    ctypes.c_int, ctypes.c_int, ctypes.c_int,
    ctypes.c_uint64, c_dbl_p, c_dbl_p,
]
LIB_STRL.run_strL_ward_chain.restype = None

LIB_HK.test_su2_hk_duality_max_err.argtypes = [ctypes.c_double]
LIB_HK.test_su2_hk_duality_max_err.restype = ctypes.c_double
LIB_HK.test_u1_villain_duality_max_err.argtypes = [ctypes.c_double]
LIB_HK.test_u1_villain_duality_max_err.restype = ctypes.c_double

LIB_HK.run_hk_ward_chain.argtypes = [
    ctypes.c_int, ctypes.c_int, ctypes.c_int,
    ctypes.c_double, ctypes.c_double,
    ctypes.c_int, ctypes.c_int, ctypes.c_int,
    ctypes.c_uint64, c_dbl_p, c_dbl_p,
]
LIB_HK.run_hk_ward_chain.restype = None

N_WORKERS = 12
GROUP_NAMES = {0: "SU(2)", 1: "O(2)", 2: "U(1)"}


def log(msg):
    print(msg, flush=True)


def coarse_idx(Lc, x0, x1, x2, x3):
    return ((x0 * Lc + x1) * Lc + x2) * Lc + x3


def analyze_ward_chains(Lc, bg_mode, diags, rows, n_train):
    """Exact OpenAI WILSON_SCORE_WARD §§6-8 held-out train/test sign analysis!
    diags: (n_ch, >=2), rows: (n_ch, Nc).
    - First n_train chains determine fixed signs s_f = sgn(mean_train(A_row[f])) for f != 0.
    - Remaining n_test chains evaluate exact linear functional S_held = sum_{f != 0} s_f * A_row[f],
      giving exact between-chain SE conditional on training signs (ZERO train/test bias!).
    - Also computes exact Ward lower tests:
        * Lc == 3: j = A_{0, (1,0,0,0), mu=0} (axial continuation), W_{L=3} = 2|j| + 3|h - j| (Eq. 16!)
        * Lc == 2: j_par = A_{0, (1,0,0,0), mu=0} (parallel partner on period-2 circle!)
        * 3*h (triangle-free Ward LB)
    - Also reports 18-plaquette-neighbor held-out sum S_held_18 (nearest coarse plaquettes).
    """
    n_ch = diags.shape[0]
    n_test = n_ch - n_train
    assert n_test >= 4

    h_all = diags[:, 0]
    dot_all = diags[:, 1]
    h_mean = float(h_all.mean())
    h_se = float(h_all.std(ddof=1) / math.sqrt(n_ch))
    dot_mean = float(dot_all.mean())

    # Axial continuation link along mu = 0: dX = (1, 0, 0, 0), nu = 0
    f_ax = 4 * coarse_idx(Lc, 1 % Lc, 0, 0, 0) + 0
    j_all = rows[:, f_ax]
    j_mean = float(j_all.mean())
    j_se = float(j_all.std(ddof=1) / math.sqrt(n_ch))

    # Exact Eq. (16) linear Ward lower test on Lc = 3 (using all chains!)
    w3_chains = 2.0 * np.abs(j_all) + 3.0 * np.abs(h_all - j_all)
    w3_mean = float(2.0 * abs(j_mean) + 3.0 * abs(h_mean - j_mean))
    w3_se = float(w3_chains.std(ddof=1) / math.sqrt(n_ch))

    # Held-out sign linear functional over ALL f != 0 (WILSON_SCORE_WARD §7!)
    train_mean = rows[:n_train, 1:].mean(axis=0)
    signs = np.where(train_mean >= 0.0, 1.0, -1.0)
    test_vals = rows[n_train:, 1:] @ signs  # shape (n_test,)
    s_held = float(test_vals.mean())
    s_held_se = float(test_vals.std(ddof=1) / math.sqrt(n_test))

    # Also compute exact 1-step coarse plaquette shell (links sharing a coarse plaquette with e=0)
    plaq_nbrs = set()
    for nu in (1, 2, 3):
        # Forward plaquette in (0, nu)
        c1 = [0, 0, 0, 0]; c1[0] = 1 % Lc
        c2 = [0, 0, 0, 0]; c2[nu] = 1 % Lc
        for f in (4 * coarse_idx(Lc, *c1) + nu, 4 * coarse_idx(Lc, *c2) + 0, 4 * coarse_idx(Lc, 0, 0, 0, 0) + nu):
            if f != 0:
                plaq_nbrs.add(f)
        # Backward plaquette in (0, nu)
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

    # Raw Ward divergence check: sum_{f in star(0)} ... or raw absolute sum (for diagnostic comparison!)
    raw_abs_all = float(np.abs(rows[:, 1:].mean(axis=0)).sum())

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
        "j_axial": j_mean,
        "j_axial_se": j_se,
        "ward_L3": w3_mean,
        "ward_L3_se": w3_se,
        "S_held": s_held,
        "S_held_se": s_held_se,
        "S_held_plaq": s_held_18,
        "S_held_plaq_se": s_held_18_se,
        "S_raw_abs": raw_abs_all,
    }
    if bg_mode == 1:
        out["a_Flip"] = -h_mean
        out["a_Flip_se"] = h_se
        out["lam_iso_Flip_SU2"] = 2.0 + h_mean
    if diags.shape[1] >= 5:
        out["mean_plaq"] = float(diags[:, 2].mean())
        out["mean_plaq_se"] = float(diags[:, 2].std(ddof=1) / math.sqrt(n_ch))
        out["acc_global"] = float(diags[:, 3].mean())
        out["acc_mh"] = float(diags[:, 4].mean())
    return out


def run_strL_point(pool, group_id, Lc, Lb, bg_mode, b0, alpha,
                   n_chains, n_train, n_therm, n_meas, n_skip, base_seed):
    Nc = 4 * (Lc ** 4)

    def worker(ci):
        diag = np.zeros(2, dtype=np.float64)
        row = np.zeros(Nc, dtype=np.float64)
        cseed = (base_seed + 1000003 * (ci + 1)) & 0xFFFFFFFFFFFFFFFF
        LIB_STRL.run_strL_ward_chain(
            group_id, Lc, Lb, bg_mode, float(b0), float(alpha),
            n_therm, n_meas, n_skip, ctypes.c_uint64(cseed),
            diag.ctypes.data_as(c_dbl_p), row.ctypes.data_as(c_dbl_p),
        )
        return diag, row

    res_list = list(pool.map(worker, range(n_chains)))
    diags = np.array([x[0] for x in res_list])
    rows = np.array([x[1] for x in res_list])
    out = analyze_ward_chains(Lc, bg_mode, diags, rows, n_train)
    out.update({"group": GROUP_NAMES[group_id], "Lb": Lb, "Lf": Lc * Lb, "b0": b0, "alpha": alpha})
    return out


def run_hk_point(pool, group_id, Lc, bg_mode, b_hk, alpha,
                 n_chains, n_train, n_therm, n_meas, n_skip, base_seed):
    Nc = 4 * (Lc ** 4)

    def worker(ci):
        diag = np.zeros(5, dtype=np.float64)
        row = np.zeros(Nc, dtype=np.float64)
        cseed = (base_seed + 1000033 * (ci + 1)) & 0xFFFFFFFFFFFFFFFF
        LIB_HK.run_hk_ward_chain(
            group_id, Lc, bg_mode, float(b_hk), float(alpha),
            n_therm, n_meas, n_skip, ctypes.c_uint64(cseed),
            diag.ctypes.data_as(c_dbl_p), row.ctypes.data_as(c_dbl_p),
        )
        return diag, row

    res_list = list(pool.map(worker, range(n_chains)))
    diags = np.array([x[0] for x in res_list])
    rows = np.array([x[1] for x in res_list])
    out = analyze_ward_chains(Lc, bg_mode, diags, rows, n_train)
    model_name = "SU(2)_HK" if group_id == 0 else "U(1)_Villain"
    out.update({"model": model_name, "Lb": 2, "Lf": 2 * Lc, "b_hk": b_hk, "alpha": alpha})
    return out


def main():
    t0 = time.time()
    out_all = {"self_tests": {}, "exp1": {}, "exp2": {}}

    with ThreadPoolExecutor(max_workers=N_WORKERS) as pool:
        log("=" * 82)
        log("WAVE 20 PART 2 — MANDATORY EXACT SELF-TESTS (5/5 MUST PASS)")
        log("=" * 82)

        # ---- ST1: Exact SU(2) Heat-Kernel Clenshaw vs Menotti-Onofri Poisson Dual ----
        hk_errs = {str(b): float(LIB_HK.test_su2_hk_duality_max_err(b)) for b in (0.65, 1.00, 1.50, 2.00, 2.20)}
        max_hk_err = max(hk_errs.values())
        assert max_hk_err < 1e-12, f"ST1 failed: {hk_errs}"
        out_all["self_tests"]["st1_su2_hk_menotti_onofri"] = {"errs": hk_errs, "max_err": max_hk_err, "pass": True}
        log(f"  [ST1 SU(2) HK kmax=40 vs Menotti-Onofri dual] max_rel_err = {max_hk_err:.2e} -> PASS")

        # ---- ST2: Exact U(1) Villain Poisson Dual vs Fourier Series ----
        vil_errs = {str(b): float(LIB_HK.test_u1_villain_duality_max_err(b)) for b in (0.50, 0.65, 1.00, 1.50, 2.20)}
        max_vil_err = max(vil_errs.values())
        assert max_vil_err < 1e-11, f"ST2 failed: {vil_errs}"
        out_all["self_tests"]["st2_u1_villain_poisson"] = {"errs": vil_errs, "max_err": max_vil_err, "pass": True}
        log(f"  [ST2 U(1) Villain dual vs Fourier series]     max_rel_err = {max_vil_err:.2e} -> PASS")

        # ---- ST3: b0 = 0, kappa = 4.0 Haar Null Check on str4 (8^4 -> 2^4) ALL 3 groups ----
        st3 = {}
        for gid in (0, 2, 1):
            r = run_strL_point(pool, gid, 2, 4, 0, 1e-12, 4e12, 18, 6, 40, 150, 1, 1000 + 100 * gid)
            ok = (abs(r["h"]) < 0.05) and (abs(r["S_held"]) < 0.25)
            st3[GROUP_NAMES[gid]] = {"h": r["h"], "h_se": r["h_se"], "S_held": r["S_held"], "S_held_se": r["S_held_se"], "pass": ok}
            log(f"  [ST3 str4 b0=0,k=4 {GROUP_NAMES[gid]:5s}] h={r['h']:+.4f}±{r['h_se']:.4f}, S_held={r['S_held']:+.4f}±{r['S_held_se']:.4f} -> {'PASS' if ok else 'FAIL'}")
            assert ok, f"ST3 failed for {GROUP_NAMES[gid]}"
        out_all["self_tests"]["st3_str4_haar_null"] = st3

        # ---- ST4: Exact OpenAI WILSON_SCORE_WARD §7 Reproduction (6^4 -> 3^4 str2, SU(2), b=1.50 & 1.75) ----
        st4 = {}
        for b_ref, h_oa, w3_oa, sh_oa in [(1.50, 0.15096, 0.45249, 0.4702), (1.75, 0.40340, 1.20427, 1.3241)]:
            r = run_strL_point(pool, 0, 3, 2, 0, b_ref, 4.0, 18, 6, 150, 450, 2, 2000 + int(100 * b_ref))
            zh = abs(r["h"] - h_oa) / math.sqrt(r["h_se"]**2 + 0.00131**2)
            zs = abs(r["S_held"] - sh_oa) / math.sqrt(r["S_held_se"]**2 + 0.022**2)
            ok = (zh < 3.5) and (zs < 3.5)
            st4[f"b_{b_ref:.2f}"] = {"h": r["h"], "h_se": r["h_se"], "h_oa": h_oa, "z_h": zh,
                                     "ward_L3": r["ward_L3"], "w3_oa": w3_oa,
                                     "S_held": r["S_held"], "S_held_se": r["S_held_se"], "sh_oa": sh_oa, "z_S": zs, "pass": ok}
            log(f"  [ST4 OpenAI str2 6^4 b={b_ref:.2f}] h={r['h']:.5f}±{r['h_se']:.5f} (OA {h_oa:.5f}, z={zh:.2f}), "
                f"W3={r['ward_L3']:.4f} (OA {w3_oa:.4f}), S_held={r['S_held']:.4f}±{r['S_held_se']:.4f} (OA {sh_oa:.4f}, z={zs:.2f}) -> {'PASS' if ok else 'FAIL'}")
            assert ok, f"ST4 failed at b={b_ref}"
        out_all["self_tests"]["st4_openai_score_ward_replay"] = st4

        # ---- ST5: 4D U(1) Villain Phase-Transition Sanity Check around b_c = 0.642 ----
        rv_lo = run_hk_point(pool, 2, 3, 0, 0.55, 4.0, 12, 4, 100, 200, 2, 3000)
        rv_hi = run_hk_point(pool, 2, 3, 0, 0.75, 4.0, 12, 4, 100, 200, 2, 3500)
        ok_st5 = (rv_lo["h"] < 0.30) and (rv_hi["h"] > 0.70) and (rv_hi["S_held"] > 2.5) and (rv_hi["S_held"] > 3.5 * rv_lo["S_held"])
        out_all["self_tests"]["st5_u1_villain_bc0642"] = {
            "b055": {"h": rv_lo["h"], "S_held": rv_lo["S_held"], "plaq": rv_lo["mean_plaq"]},
            "b075": {"h": rv_hi["h"], "S_held": rv_hi["S_held"], "plaq": rv_hi["mean_plaq"]},
            "pass": ok_st5,
        }
        log(f"  [ST5 U(1) Villain bc=0.642] b=0.55: h={rv_lo['h']:.4f}, S_held={rv_lo['S_held']:.4f}, <P>={rv_lo['mean_plaq']:.4f} | "
            f"b=0.75: h={rv_hi['h']:.4f}, S_held={rv_hi['S_held']:.4f}, <P>={rv_hi['mean_plaq']:.4f} -> {'PASS' if ok_st5 else 'FAIL'}")
        assert ok_st5, "ST5 failed!"
        log(f"ALL 5/5 MANDATORY SELF-TESTS PASSED in {time.time() - t0:.1f}s!\n")

        # =========================================================================
        # EXPERIMENT 1: str4 (8^4 -> 2^4 & 12^4 -> 3^4) AND str8 (16^4 -> 2^4)
        # =========================================================================
        t1 = time.time()
        seed_ctr = 10000

        log("=" * 82)
        log("EXP 1A — str4 (8^4 -> 2^4, alpha=4.0, 6 train + 12 test chains): SU(2) vs U(1) & O(2)")
        log("=" * 82)
        exp1a = []
        for b0 in (2.00, 2.20, 2.30, 2.40, 2.50):
            g_list = (0, 2, 1) if b0 in (2.00, 2.30, 2.50) else (0,)
            for gid in g_list:
                seed_ctr += 200
                rI = run_strL_point(pool, gid, 2, 4, 0, b0, 4.0, 18, 6, 140, 400, 2, seed_ctr)
                seed_ctr += 200
                rF = run_strL_point(pool, gid, 2, 4, 1, b0, 4.0, 18, 6, 140, 400, 2, seed_ctr)
                exp1a.append({"group": GROUP_NAMES[gid], "b0": b0, "V_I": rI, "V_flip": rF})
                log(f"  [str4 8^4->2^4] {GROUP_NAMES[gid]:5s} b0={b0:4.2f} | "
                    f"h={rI['h']:+.4f}±{rI['h_se']:.4f} 3h={rI['3h']:+.4f} S_held(I)={rI['S_held']:+.4f}±{rI['S_held_se']:.4f} (j={rI['j_axial']:+.4f}) | "
                    f"a_Flip={rF['a_Flip']:+.4f}±{rF['a_Flip_se']:.4f} S_held(Flip)={rF['S_held']:+.4f}±{rF['S_held_se']:.4f}")
        out_all["exp1"]["str4_8to2"] = exp1a

        log("\n" + "=" * 82)
        log("EXP 1B — str4 (NON-PARALLEL 12^4 -> 3^4, alpha=4.0, 6 train + 12 test): SU(2) vs U(1) & O(2)")
        log("=" * 82)
        exp1b = []
        for b0 in (2.00, 2.20, 2.30, 2.40, 2.50):
            g_list = (0, 2, 1) if b0 in (2.00, 2.30, 2.50) else (0,)
            for gid in g_list:
                seed_ctr += 200
                rI = run_strL_point(pool, gid, 3, 4, 0, b0, 4.0, 18, 6, 110, 280, 2, seed_ctr)
                seed_ctr += 200
                rF = run_strL_point(pool, gid, 3, 4, 1, b0, 4.0, 18, 6, 110, 280, 2, seed_ctr)
                exp1b.append({"group": GROUP_NAMES[gid], "b0": b0, "V_I": rI, "V_flip": rF})
                log(f"  [str4 12^4->3^4] {GROUP_NAMES[gid]:5s} b0={b0:4.2f} | "
                    f"h={rI['h']:+.4f}±{rI['h_se']:.4f} W3={rI['ward_L3']:.4f} S_held(I)={rI['S_held']:+.4f}±{rI['S_held_se']:.4f} (S18={rI['S_held_plaq']:+.4f}) | "
                    f"a_Flip={rF['a_Flip']:+.4f}±{rF['a_Flip_se']:.4f} S_held(Flip)={rF['S_held']:+.4f}±{rF['S_held_se']:.4f}")
        out_all["exp1"]["str4_12to3"] = exp1b

        log("\n" + "=" * 82)
        log("EXP 1C — str8 (16^4 -> 2^4, alpha=4.0, 6 train + 12 test): AF SCALING CURVE b_*(L=2,4,8)")
        log("=" * 82)
        exp1c = []
        for b0 in (2.30, 2.50, 2.65, 2.80):
            g_list = (0, 2, 1) if b0 in (2.30, 2.50) else (0,)
            for gid in g_list:
                seed_ctr += 200
                rI = run_strL_point(pool, gid, 2, 8, 0, b0, 4.0, 18, 6, 90, 200, 2, seed_ctr)
                seed_ctr += 200
                rF = run_strL_point(pool, gid, 2, 8, 1, b0, 4.0, 18, 6, 90, 200, 2, seed_ctr)
                exp1c.append({"group": GROUP_NAMES[gid], "b0": b0, "V_I": rI, "V_flip": rF})
                log(f"  [str8 16^4->2^4] {GROUP_NAMES[gid]:5s} b0={b0:4.2f} | "
                    f"h={rI['h']:+.4f}±{rI['h_se']:.4f} 3h={rI['3h']:+.4f} S_held(I)={rI['S_held']:+.4f}±{rI['S_held_se']:.4f} (j={rI['j_axial']:+.4f}) | "
                    f"a_Flip={rF['a_Flip']:+.4f}±{rF['a_Flip_se']:.4f} S_held(Flip)={rF['S_held']:+.4f}±{rF['S_held_se']:.4f}")
        out_all["exp1"]["str8_16to2"] = exp1c
        log(f"Experiment 1 complete in {time.time() - t1:.1f}s!\n")

        # =========================================================================
        # EXPERIMENT 2: EXACT 4D SU(2) HEAT-KERNEL K_b vs U(1) VILLAIN vs SU(2) WILSON (6^4 -> 3^4 str2)
        # =========================================================================
        t2 = time.time()
        log("=" * 82)
        log("EXP 2A — EXACT 4D SU(2) HEAT-KERNEL K_b vs 4D U(1) VILLAIN (6^4 -> 3^4, str2, alpha=4.0)")
        log("=" * 82)
        exp2_hk = []
        for b_hk in (0.65, 1.00, 1.50, 1.80, 2.00, 2.20):
            # SU(2) Heat-Kernel K_b (V = I and V = V_flip)
            seed_ctr += 200
            rI = run_hk_point(pool, 0, 3, 0, b_hk, 4.0, 18, 6, 100, 320, 2, seed_ctr)
            seed_ctr += 200
            rF = run_hk_point(pool, 0, 3, 1, b_hk, 4.0, 18, 6, 100, 320, 2, seed_ctr)
            u_hk = math.exp(-1.5 / b_hk)
            exp2_hk.append({"model": "SU(2)_HK", "b_hk": b_hk, "u_half": u_hk, "V_I": rI, "V_flip": rF})
            log(f"  [SU(2) HK ] b={b_hk:4.2f} (u1/2={u_hk:.4f}, <P>={rI['mean_plaq']:.4f}, ag={rI['acc_global']:.2f}) | "
                f"h={rI['h']:+.4f}±{rI['h_se']:.4f} W3={rI['ward_L3']:.4f} S_held(I)={rI['S_held']:+.4f}±{rI['S_held_se']:.4f} | "
                f"a_Flip={rF['a_Flip']:+.4f}±{rF['a_Flip_se']:.4f} S_held(Flip)={rF['S_held']:+.4f}±{rF['S_held_se']:.4f}")

            # U(1) Villain control (V = I and V = V_flip)
            if b_hk in (0.65, 1.00, 1.50, 2.00, 2.20):
                seed_ctr += 200
                vI = run_hk_point(pool, 2, 3, 0, b_hk, 4.0, 18, 6, 100, 320, 2, seed_ctr)
                seed_ctr += 200
                vF = run_hk_point(pool, 2, 3, 1, b_hk, 4.0, 18, 6, 100, 320, 2, seed_ctr)
                v1_vil = math.exp(-0.5 / b_hk)
                exp2_hk.append({"model": "U(1)_Villain", "b_hk": b_hk, "v_1": v1_vil, "V_I": vI, "V_flip": vF})
                log(f"  [U(1) Vil ] b={b_hk:4.2f} (v1  ={v1_vil:.4f}, <P>={vI['mean_plaq']:.4f}, ag={vI['acc_global']:.2f}) | "
                    f"h={vI['h']:+.4f}±{vI['h_se']:.4f} W3={vI['ward_L3']:.4f} S_held(I)={vI['S_held']:+.4f}±{vI['S_held_se']:.4f} | "
                    f"a_Flip={vF['a_Flip']:+.4f}±{vF['a_Flip_se']:.4f} S_held(Flip)={vF['S_held']:+.4f}±{vF['S_held_se']:.4f}")
        out_all["exp2"]["hk_and_villain_6to3"] = exp2_hk

        log("\n" + "=" * 82)
        log("EXP 2B — MATCHED 4D SU(2) WILSON str2 (6^4 -> 3^4, alpha=4.0) HEAD-TO-HEAD BENCHMARK")
        log("=" * 82)
        exp2_wil = []
        for b_w in (1.50, 1.75, 1.85, 2.00, 2.30):
            seed_ctr += 200
            rI = run_strL_point(pool, 0, 3, 2, 0, b_w, 4.0, 18, 6, 140, 400, 2, seed_ctr)
            seed_ctr += 200
            rF = run_strL_point(pool, 0, 3, 2, 1, b_w, 4.0, 18, 6, 140, 400, 2, seed_ctr)
            exp2_wil.append({"model": "SU(2)_Wilson", "b0": b_w, "V_I": rI, "V_flip": rF})
            log(f"  [SU(2) Wil] b={b_w:4.2f} | "
                f"h={rI['h']:+.4f}±{rI['h_se']:.4f} W3={rI['ward_L3']:.4f} S_held(I)={rI['S_held']:+.4f}±{rI['S_held_se']:.4f} | "
                f"a_Flip={rF['a_Flip']:+.4f}±{rF['a_Flip_se']:.4f} S_held(Flip)={rF['S_held']:+.4f}±{rF['S_held_se']:.4f}")
        out_all["exp2"]["su2_wilson_6to3"] = exp2_wil
        log(f"Experiment 2 complete in {time.time() - t2:.1f}s!")

    out_all["total_wall_sec"] = time.time() - t0
    out_path = os.path.join(BASE_DIR, "wave20_strL_hk_results.json")
    with open(out_path, "w") as f:
        json.dump(out_all, f, indent=2)
    log(f"\nSAVED {out_path} — TOTAL WALL TIME: {out_all['total_wall_sec']:.1f}s")


if __name__ == "__main__":
    main()
