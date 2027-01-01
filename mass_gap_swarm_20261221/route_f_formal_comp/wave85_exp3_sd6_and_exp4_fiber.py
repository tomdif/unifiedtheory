#!/usr/bin/env python3
"""
wave85_exp3_sd6_and_exp4_fiber.py
=================================
Wave 85 Part 2 (Route F — Agent 6, 12-Core Lab):
  - EXP 3 — Testing Wave 84 EXP 4's Prediction: `6x6` SD S_6 = (1x1, 1x2, L-bent, 2x2, 1x3, 2x3)
      * Evaluates S_3, S_4, S_5' (+1x3), & S_6 (+1x3, +2x3) simultaneously on IDENTICAL 16^4 -> 8^4 (V1)
        SYM79_ISO4D + REGPOLAR(0.05) samples at b_0 in {4.39, 8.00, 20.0} for SU(2) and U(1),
        at BOTH canonical Wave 81-83 pin (kp = 12.015 * b_0) AND tight Balaban pin (kp = 20.0 * b_0)!
      * Exact continuum IR weights: w = [1, 8, 16, 16, 18, 72] (verified in Phase 0 ST3!).
  - EXP 4 — Direct Decoupled (theta_p, delta_e) & Savvidy Commutator Norm Inside SYM79_ISO4D Fibers
      * Feeds Agent 2 `MH2P` Block 3 & Wave 180 `Patch MH2N-3A` / `Obs MH2O-3B`!
      * Measures on 16^4 -> 8^4 (b_0 in {4.39, 5.60, 8.00, 12.0}; SU(2) vs U(1); kp = 12.015*b_0 & 20.0*b_0):
        (a) fine plaquette angle theta_p & odd-site Balaban LG / full LG link angle delta_e quantiles (mean, p50, p90, p99, max),
        (b) exact fraction of 2^4 blocks inside Patch MH2N-3A (delta <= 0.0005), Obs MH2O-3B (0.0070, 0.0212),
            relaxed decoupled (theta_p, delta_e) boxes, & single-link wall pi/8 = 0.3927 rad,
        (c) fiber-local Savvidy commutator norm |[U_p, U_q]|_op = 2 |u_p x u_q| vs worst-case (sqrt(2)+1) sin(theta_p),
            plus Savvidy vector cancellation ratio R_Sav = |sum_{p ni e} u_p| / sum_{p ni e} sin(theta_p)!

Epistemic Tag: EMPIRICAL DIAGNOSTIC (4D Monte Carlo; ZERO #218 Rayleigh gap lower-bound claims).
Strictly confined to /Users/thomasdifiore/unifiedtheory/mass_gap_swarm_20261221/route_f_formal_comp/
"""

import ctypes
import json
import math
import multiprocessing
import os
import time
from concurrent.futures import ProcessPoolExecutor

import numpy as np

BASE_DIR = "/Users/thomasdifiore/unifiedtheory/mass_gap_swarm_20261221/route_f_formal_comp"
SO_PATH  = os.path.join(BASE_DIR, "_wave85_kernel.so")
OUT_JSON = os.path.join(BASE_DIR, "wave85_results.json")
N_WORKERS = 12
GRP_NAMES = {0: "SU2", 1: "U1"}
ETA = 0.05
KP_CANON = 12.0 * math.sqrt(1.0 + ETA * ETA)


def _json_default(o):
    if isinstance(o, np.bool_):
        return bool(o)
    if isinstance(o, np.integer):
        return int(o)
    if isinstance(o, np.floating):
        return float(o)
    raise TypeError(f"Not JSON serializable: {type(o)}")


def save_json(data):
    tmp = OUT_JSON + ".tmp"
    with open(tmp, "w") as f:
        json.dump(data, f, indent=2, default=_json_default)
    os.replace(tmp, OUT_JSON)


def load_lib():
    lib = ctypes.CDLL(SO_PATH)
    c_i   = ctypes.c_int
    c_d   = ctypes.c_double
    c_u64 = ctypes.c_uint64
    c_dp  = ctypes.POINTER(ctypes.c_double)

    lib.run_wave85_step1_sd6_allgrp.argtypes = [
        c_i, c_d, c_d, c_d, c_d, c_i, c_i, c_i, c_u64, c_dp, c_dp, c_dp
    ]
    lib.run_wave85_step1_sd6_allgrp.restype = None

    lib.run_wave85_exp4_fiber_angles.argtypes = [
        c_i, c_d, c_d, c_d, c_i, c_i, c_i, c_u64, c_dp
    ]
    lib.run_wave85_exp4_fiber_angles.restype = None
    return lib


def jk_mean_se(full_val, loo_vals):
    arr = np.asarray(loo_vals, dtype=np.float64)
    n = len(arr)
    m = float(np.mean(arr))
    se = float(math.sqrt(max(0.0, (n - 1.0) / n * float(np.sum((arr - m) ** 2)))))
    return float(full_val), se


# ==================== WORKERS ====================
def _w_sd6_chain(args):
    grp, b0, kp1, kp2, eta, n_therm, n_meas, n_skip, seed = args
    lib = load_lib()
    G1 = np.zeros(36); v1 = np.zeros(6); lp1 = np.zeros(6)
    lib.run_wave85_step1_sd6_allgrp(
        int(grp), float(b0), float(kp1), float(kp2), float(eta),
        int(n_therm), int(n_meas), int(n_skip), int(seed),
        G1.ctypes.data_as(ctypes.POINTER(ctypes.c_double)),
        v1.ctypes.data_as(ctypes.POINTER(ctypes.c_double)),
        lp1.ctypes.data_as(ctypes.POINTER(ctypes.c_double)),
    )
    return G1.reshape(6, 6), v1, lp1


def _w_exp4_fiber(args):
    grp, b0, kp1, eta, n_therm, n_meas, n_skip, seed = args
    lib = load_lib()
    out = np.zeros(48, dtype=np.float64)
    lib.run_wave85_exp4_fiber_angles(
        int(grp), float(b0), float(kp1), float(eta),
        int(n_therm), int(n_meas), int(n_skip), int(seed),
        out.ctypes.data_as(ctypes.POINTER(ctypes.c_double)),
    )
    return out


# ==================== EXP 3: `6x6` SD S_5' (+1x3) & S_6 (+1x3, +2x3) ====================
def solve_sd6_hierarchy(G_ch, v_ch, lp_ch, b0):
    W_IR = np.array([1.0, 8.0, 16.0, 16.0, 18.0, 72.0])
    C_num = G_ch.shape[0]
    G_f = np.mean(G_ch, axis=0); v_f = np.mean(v_ch, axis=0); lp_f = np.mean(lp_ch, axis=0)
    G_l = [np.delete(G_ch, i, axis=0).mean(axis=0) for i in range(C_num)]
    v_l = [np.delete(v_ch, i, axis=0).mean(axis=0) for i in range(C_num)]

    out = {"loop_means": [round(float(x), 6) for x in lp_f]}
    for deg, name in [(3, "S3"), (4, "S4"), (5, "S5_1x3"), (6, "S6_1x3_2x3")]:
        cf = np.linalg.solve(G_f[:deg, :deg], v_f[:deg])
        cl = [np.linalg.solve(G_l[i][:deg, :deg], v_l[i][:deg]) for i in range(C_num)]
        c_list = []; c_se = []
        for idx in range(deg):
            val, se = jk_mean_se(cf[idx], [c[idx] for c in cl])
            c_list.append(round(val, 6)); c_se.append(round(se, 6))
        bir_f = float(np.dot(W_IR[:deg], cf))
        bir_l = [float(np.dot(W_IR[:deg], c)) for c in cl]
        bir_v, bir_se = jk_mean_se(bir_f, bir_l)
        out[name] = {
            "c": c_list, "c_se": c_se,
            "c_over_b0": [round(x / b0, 6) for x in c_list],
            "b_IR": [round(bir_v, 6), round(bir_se, 6)],
            "b_IR_over_b0": [round(bir_v / b0, 6), round(bir_se / b0, 6)],
            "cond_G": round(float(np.linalg.cond(G_f[:deg, :deg])), 2),
        }
    return out


def run_exp3(pool):
    t0 = time.time()
    print("\n=== EXP 3: `6x6` SCHWINGER-DYSON S_5' (+1x3) & S_6 (+1x3, +2x3) ON SYM79_ISO4D + REGPOLAR(0.05) ===", flush=True)
    res = {
        "epistemic_tag": "EMPIRICAL DIAGNOSTIC",
        "ir_weights": {"1x1": 1, "1x2": 8, "L_bent": 16, "2x2": 16, "1x3": 18, "2x3": 72},
        "pins": {},
    }
    seed_base = 857000
    for pin_lbl, kp_unit in [("kp12_canon", KP_CANON), ("kp20_tight", 20.0)]:
        pd = {"kp_unit": round(kp_unit, 6), "points": {}, "na_af_differences": {}}
        for b0 in (4.39, 8.00, 20.0):
            for grp in (0, 1):
                kp1 = kp_unit * b0
                kp2 = kp_unit * max(0.5, b0 - (0.68 if grp == 0 else 0.0))
                seed_base += 100
                args = [(grp, b0, kp1, kp2, ETA, 40, 28, 2, seed_base + c) for c in range(N_WORKERS)]
                outs = list(pool.map(_w_sd6_chain, args))
                G1 = np.array([o[0] for o in outs]); v1 = np.array([o[1] for o in outs]); lp1 = np.array([o[2] for o in outs])
                ana = solve_sd6_hierarchy(G1, v1, lp1, b0)
                key = f"{GRP_NAMES[grp]}_b0_{b0:.2f}"
                pd["points"][key] = ana
                s4 = ana["S4"]; s5 = ana["S5_1x3"]; s6 = ana["S6_1x3_2x3"]
                print(f"  [EXP 3 {pin_lbl:10s} {key:13s}] b_IR/b0: S4={s4['b_IR_over_b0'][0]:.4f} -> "
                      f"S5'(+1x3)={s5['b_IR_over_b0'][0]:.4f}({s5['b_IR_over_b0'][1]:.4f}) [c13/b0={s5['c_over_b0'][4]:+.4f}, cond={s5['cond_G']:.0f}] -> "
                      f"S6(+2x3)={s6['b_IR_over_b0'][0]:.4f}({s6['b_IR_over_b0'][1]:.4f}) [c23/b0={s6['c_over_b0'][5]:+.4f}, cond={s6['cond_G']:.0f}]", flush=True)
            u1 = pd["points"][f"U1_b0_{b0:.2f}"]
            su = pd["points"][f"SU2_b0_{b0:.2f}"]
            na_d = {}
            for nm in ("S3", "S4", "S5_1x3", "S6_1x3_2x3"):
                du = u1[nm]["b_IR"][0] - su[nm]["b_IR"][0]
                se = math.hypot(u1[nm]["b_IR"][1], su[nm]["b_IR"][1])
                na_d[nm] = [round(du, 5), round(se, 5)]
            pd["na_af_differences"][f"b0_{b0:.2f}"] = na_d
            print(f"    [NA(U1-SU2) {pin_lbl} b0={b0:.2f}] S4={na_d['S4'][0]:+.4f}({na_d['S4'][1]:.4f}) | "
                  f"S5'={na_d['S5_1x3'][0]:+.4f}({na_d['S5_1x3'][1]:.4f}) | "
                  f"S6={na_d['S6_1x3_2x3'][0]:+.4f}({na_d['S6_1x3_2x3'][1]:.4f})", flush=True)
        res["pins"][pin_lbl] = pd
    res["elapsed_s"] = round(time.time() - t0, 2)
    print(f"=== EXP 3 COMPLETE ({res['elapsed_s']} s) ===", flush=True)
    return res


# ==================== EXP 4: DECOUPLED (theta_p, delta_e) & SAVVIDY COMMUTATOR IN FIBERS ====================
def unpack_exp4_stats(arr):
    # arr: (C, 48)
    C_num = arr.shape[0]
    m = np.mean(arr, axis=0)
    se = np.std(arr, axis=0, ddof=1) / math.sqrt(C_num)
    def q5(off):
        return {
            "mean": [round(float(m[off]), 5), round(float(se[off]), 5)],
            "p50":  round(float(m[off+1]), 5),
            "p90":  round(float(m[off+2]), 5),
            "p99":  round(float(m[off+3]), 5),
            "max":  round(float(m[off+4]), 5),
        }
    return {
        "theta_p_all": q5(0),
        "delta_e_oddLG_all": q5(5),
        "delta_e_fullLG_all": q5(10),
        "block_max_theta_p": q5(15),
        "block_max_delta_oddLG": q5(20),
        "block_max_delta_fullLG": q5(25),
        "block_frac_oddLG_le": {
            "0.0005_PatchMH2N3A": round(float(m[30]), 6),
            "0.0070_ObsMH2O3B_worst": round(float(m[31]), 6),
            "0.0212_ObsMH2O3B_sav": round(float(m[32]), 6),
            "0.20": round(float(m[33]), 6),
            "0.30": round(float(m[34]), 6),
            "pi_over_8_0.3927": round(float(m[35]), 6),
        },
        "block_frac_fullLG_le_pi8": round(float(m[36]), 6),
        "block_frac_decoupled_theta_fullLG": {
            "(0.20,0.20)": round(float(m[37]), 6),
            "(0.35,0.25)": round(float(m[38]), 6),
            "(0.50,0.30)": round(float(m[39]), 6),
            "(pi/4,pi/8)": round(float(m[40]), 6),
        },
        "savvidy_commutator": {
            "mean_comm_norm": [round(float(m[41]), 5), round(float(se[41]), 5)],
            "p99_comm_norm": round(float(m[42]), 5),
            "mean_worst_sq2p1_sin": round(float(m[43]), 5),
            "ratio_comm_over_worst": [round(float(m[44]), 5), round(float(se[44]), 5)],
            "mean_R_Sav_cancel": [round(float(m[45]), 5), round(float(se[45]), 5)],
            "p99_R_Sav_cancel": round(float(m[46]), 5),
            "mean_pin_angle": round(float(m[47]), 5),
        },
    }


def run_exp4(pool):
    t0 = time.time()
    print("\n=== EXP 4: DECOUPLED (theta_p, delta_e) & SAVVIDY COMMUTATOR NORM INSIDE SYM79_ISO4D FIBERS (16^4 -> 8^4) ===", flush=True)
    res = {"epistemic_tag": "EMPIRICAL DIAGNOSTIC", "pins": {}}
    seed_base = 858000
    for pin_lbl, kp_unit in [("kp12_canon", KP_CANON), ("kp20_tight", 20.0)]:
        pd = {"kp_unit": round(kp_unit, 6), "points": {}}
        for b0 in (4.39, 5.60, 8.00, 12.0):
            for grp in (0, 1):
                seed_base += 100
                args = [(grp, b0, kp_unit * b0, ETA, 35, 6, 2, seed_base + c) for c in range(N_WORKERS)]
                arr = np.array(list(pool.map(_w_exp4_fiber, args)))
                unp = unpack_exp4_stats(arr)
                key = f"{GRP_NAMES[grp]}_b0_{b0:.2f}"
                pd["points"][key] = unp
                tp = unp["theta_p_all"]; do = unp["delta_e_oddLG_all"]; df = unp["delta_e_fullLG_all"]
                bf = unp["block_frac_oddLG_le"]; dc = unp["block_frac_decoupled_theta_fullLG"]; sv = unp["savvidy_commutator"]
                print(f"  [EXP 4 {pin_lbl:10s} {key:13s}] th_p(p50/p99/max)={tp['p50']:.3f}/{tp['p99']:.3f}/{tp['max']:.3f} | "
                      f"d_odd(p50/p99)={do['p50']:.3f}/{do['p99']:.3f} d_ful(p50/p99)={df['p50']:.3f}/{df['p99']:.3f} | "
                      f"blk<=0.0005:{bf['0.0005_PatchMH2N3A']:.4f} <=pi/8(odd/ful):{bf['pi_over_8_0.3927']:.4f}/{unp['block_frac_fullLG_le_pi8']:.4f} "
                      f"(pi/4,pi/8):{dc['(pi/4,pi/8)']:.4f} | |[Up,Uq]|/wc={sv['ratio_comm_over_worst'][0]:.4f} R_Sav={sv['mean_R_Sav_cancel'][0]:.4f}", flush=True)
        res["pins"][pin_lbl] = pd
    res["elapsed_s"] = round(time.time() - t0, 2)
    print(f"=== EXP 4 COMPLETE ({res['elapsed_s']} s) ===", flush=True)
    return res


def main():
    t_all = time.time()
    if not os.path.exists(OUT_JSON):
        raise RuntimeError(f"{OUT_JSON} not found! Run wave85_phase0_exp1_369_exp2_371.py first.")
    with open(OUT_JSON) as f:
        data = json.load(f)

    ctx = multiprocessing.get_context("spawn")
    with ProcessPoolExecutor(max_workers=N_WORKERS, mp_context=ctx) as pool:
        data["exp3_sd6_1x3_2x3"] = run_exp3(pool)
        data["EXP3_COMPLETE"] = True
        save_json(data)

        data["exp4_fiber_decoupled_angles_and_savvidy"] = run_exp4(pool)
        data["EXP4_COMPLETE"] = True

        all_ok = bool(
            data.get("phase0", {}).get("ALL_PASS", False)
            and data.get("EXP1_COMPLETE", False)
            and data.get("EXP2_COMPLETE", False)
            and data.get("EXP3_COMPLETE", False)
            and data.get("EXP4_COMPLETE", False)
        )
        data["ALL_PASS"] = all_ok
        save_json(data)

    print(f"\n*** WAVE 85 PART 2 COMPLETE in {time.time() - t_all:.1f} s | GLOBAL ALL_PASS = {data['ALL_PASS']} ***", flush=True)


if __name__ == "__main__":
    main()
