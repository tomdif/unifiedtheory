#!/usr/bin/env python3
"""
wave73_exp2_crossover_core_anatomy.py
=====================================
Wave 73 EXP 2 — `EMPIRICAL DIAGNOSTIC` (ZERO Rayleigh gap lower-bound claims per #218!):
PROBING THE IRREDUCIBLE CROSSOVER CORE `b in [1.50, 4.00]` (`WALL A` ANATOMY!):

  1. EXP 2A (12^4 -> 6^4 Crossover-Core Running & OOB14 Truncation Anatomy):
     - Exact 1-step `S_*^{RP14} + REGPOLAR(0.05)` running Delta b_ray(b), NA(U1-SU2), NA(O2-SU2),
       and OOB14_free across b in {1.50, 2.00, 2.25, 2.50, 3.00, 4.00, 6.00} for SU(2), U(1), TRUE O(2)!
  2. EXP 2B (Exact Equilibrium Fiber Convexity Transition b_conv^eq on 8^4 -> 4^4):
     - Across b in {1.50, 2.00, 2.25, 2.50, 3.00, 4.00, 5.00, 6.00, 8.00} for SU(2) on b * S_*^{RP14}
       (plus pure Wilson benchmark at b in {2.25, 3.00, 4.00}):
       Samples 24 independent equilibrium pairs (U, V) ~ mu_b(U) T_reg^{(b)}(U -> V) and computes via
       exact Lanczos (`eigsh(which="SA", xi_gf=4.0)`):
         (i)  Direct equilibrium fine-fiber Hessian floor lambda_min(H_gf^{reg}(U, V)) / b
              -> P_eq = P(lambda_min(U, V) > 0) & full quantiles!
         (ii) Converged saddle-point fiber Hessian floor lambda_min(H_gf^{reg}(U_*(V), V)) / b
              -> P_sad = P(lambda_min(U_*(V), V) > 0) & full quantiles!
       Pinpointing BOTH b_conv^{eq, fine} AND b_conv^{eq, sad}!
  3. EXP 2C (Direct Multi-Step Autonomous Cascades Starting Right Inside the Crossover Core):
     - b_0 = 3.0 (8 steps) & b_0 = 4.0 (10 steps) on `S_*^{RP14} + REGPOLAR(0.05)` across
       SU(2), U(1), TRUE O(2) (100% RP&Pos check at every step) + direct 6^3 exit contraction check!

Merges cleanly into `wave73_mechanism_discovery_results.json`.
Strictly inside: /Users/thomasdifiore/unifiedtheory/mass_gap_swarm_20261221/route_f_formal_comp/
"""

import ctypes
import json
import math
import multiprocessing
import os
import sys
import time
from concurrent.futures import ProcessPoolExecutor

for _env in ("OMP_NUM_THREADS", "OPENBLAS_NUM_THREADS", "VECLIB_MAXIMUM_THREADS", "MKL_NUM_THREADS", "NUMEXPR_NUM_THREADS"):
    os.environ[_env] = "1"

import numpy as np

BASE_DIR = "/Users/thomasdifiore/unifiedtheory/mass_gap_swarm_20261221/route_f_formal_comp"
SO_MC73  = os.path.join(BASE_DIR, "_wave73_crossover_and_photon_kernel.so")
W70_JSON = os.path.join(BASE_DIR, "wave70_mechanism_discovery_results.json")
OUT_JSON = os.path.join(BASE_DIR, "wave73_mechanism_discovery_results.json")

sys.path.insert(0, BASE_DIR)
import wave63_mechanism_discovery_lab as w63
import wave65_mechanism_discovery_lab as w65
import wave66_mechanism_discovery_lab as w66
import wave68_mechanism_discovery_lab as w68
import wave72_exp1_regpolar_det as w72e1
import wave72_exp2_regpolar_cascades as w72e2

KP_SP = 12.0
KP_TM = 16.0 / 3.0
ETA   = 0.05

with open(W70_JSON) as _f:
    _d70 = json.load(_f)
S_STAR_RP14 = np.ascontiguousarray(_d70["exp1a_momentum_jacobian_and_fp"]["L32"]["RP14_SD"]["c_star"], dtype=np.float64)
RAY_WIL     = np.ascontiguousarray(w68.RAY_WILSON, dtype=np.float64)

_lib_mc73 = None
def _dp(a): return a.ctypes.data_as(ctypes.POINTER(ctypes.c_double))

def _get_mc73():
    global _lib_mc73
    if _lib_mc73 is None:
        L = ctypes.CDLL(SO_MC73)
        dp = ctypes.POINTER(ctypes.c_double)
        L.sample_wave73_eq_uv_batch.argtypes = [
            ctypes.c_int, ctypes.c_int, dp, ctypes.c_double, ctypes.c_double, ctypes.c_double,
            ctypes.c_int, ctypes.c_int, ctypes.c_int, ctypes.c_double, ctypes.c_int, ctypes.c_uint64,
            dp, dp, dp
        ]
        L.sample_wave73_eq_uv_batch.restype = None
        _lib_mc73 = L
    return _lib_mc73


def worker_eq_convexity_chain(args):
    """
    One chain worker for EXP 2B: samples `n_snap` equilibrated (U, V) pairs on L^4 -> (L/2)^4
    for SU(2) under `b_val * ray14` (or pure Wilson), then evaluates BOTH:
      1) Direct equilibrium fine-fiber Hessian floor lambda_min(H_gf^{reg}(U, V)) / b
      2) Converged saddle-point fiber Hessian floor lambda_min(H_gf^{reg}(U_*(V), V)) / b!
    """
    L, is_wilson, b_val, n_therm, n_snap, n_skip, seed = args
    lib_m = _get_mc73()
    lib_d = w72e1._get_det()
    ray = RAY_WIL.copy() if is_wilson else S_STAR_RP14.copy()
    c14_b = np.ascontiguousarray(b_val * ray, dtype=np.float64)
    kp_sp = KP_SP * b_val
    kp_tm = KP_TM * b_val
    eps_rw = min(1.2, 1.35 / math.sqrt(max(b_val, 0.25)))

    Lc = L // 2
    Ef = 4 * (L**4); Ec = 4 * (Lc**4)
    U_batch = np.zeros((n_snap, Ef, 4), dtype=np.float64)
    V_batch = np.zeros((n_snap, Ec, 4), dtype=np.float64)
    dg_batch = np.zeros((n_snap, 6), dtype=np.float64)
    lib_m.sample_wave73_eq_uv_batch(
        L, is_wilson, _dp(c14_b), kp_sp, kp_tm, ETA,
        n_therm, n_snap, n_skip, eps_rw, 1, seed,
        _dp(U_batch), _dp(V_batch), _dp(dg_batch)
    )

    act_all = np.ones(Ef, dtype=np.int32)
    recs = []
    for k in range(n_snap):
        U = np.ascontiguousarray(U_batch[k], dtype=np.float64)
        V = np.ascontiguousarray(V_batch[k], dtype=np.float64)
        # 1) Direct equilibrium fiber Hessian floor (per unit b, using unit ray and b_reg = b_val!)
        lmin_eq = w72e1.compute_lmin_reg_balaban_gf(L, ray, ETA, b_val, U, V, act_all, xi_gf=4.0, tol=1.5e-3, maxiter=220)
        # 2) Saddle-point fiber Hessian floor starting BB+Newton from equilibrium U!
        U_sad = np.zeros_like(U); si = np.zeros(8, dtype=np.float64)
        bb_n = 70 if b_val <= 2.5 else 30
        lib_d.wave72_reg_bb_newton_saddle(L, _dp(ray), KP_SP, KP_TM, ETA, b_val, _dp(V), _dp(U), bb_n, 25, 1e-11, _dp(U_sad), _dp(si))
        lmin_sad = w72e1.compute_lmin_reg_balaban_gf(L, ray, ETA, b_val, U_sad, V, act_all, xi_gf=4.0, tol=1.5e-3, maxiter=220)
        recs.append({
            "lmin_eq": float(lmin_eq), "lmin_sad": float(lmin_sad),
            "g_sad": float(si[1]), "min_M_sad": float(si[6]),
            "mean_plaq_U": float(dg_batch[k, 0]), "max_dev_U": float(dg_batch[k, 1]),
            "mean_plaq_V": float(dg_batch[k, 2]), "max_dev_V": float(dg_batch[k, 3]),
            "min_M_U": float(dg_batch[k, 4]), "mh_acc": float(dg_batch[k, 5]),
        })
    return recs


def main():
    t0 = time.time()
    print("=" * 118, flush=True)
    print("WAVE 73 EXP 2 — PROBING THE IRREDUCIBLE CROSSOVER CORE b in [1.50, 4.00] (`WALL A` ANATOMY!)", flush=True)
    print("  EMPIRICAL DIAGNOSTIC | ZERO Rayleigh gap lower-bound claims per #218!", flush=True)
    print("=" * 118, flush=True)

    if os.path.exists(OUT_JSON):
        with open(OUT_JSON) as f: results = json.load(f)
    else:
        results = {"meta": {"wave": 73, "date": "2026-12-26"}}
    def save_json():
        with open(OUT_JSON, "w") as f: json.dump(results, f, indent=2)

    exit_only = ("--exit-only" in sys.argv)
    mp_ctx = multiprocessing.get_context("spawn")
    with ProcessPoolExecutor(max_workers=12, mp_context=mp_ctx) as pool:
        if not exit_only:
            # ==============================================================================
            # EXP 2A: 12^4 -> 6^4 CROSSOVER-CORE 1-STEP RUNNING & OOB14 ANATOMY
            # ==============================================================================
            print("\n[EXP 2A: 12^4 -> 6^4 CROSSOVER-CORE 1-STEP `S_*^{RP14} + REGPOLAR(0.05)` RUNNING & OOB14 ANATOMY]", flush=True)
            t2a = time.time()
            exp2a = {}
            b_grid_2a = (1.50, 2.00, 2.25, 2.50, 3.00, 4.00, 6.00)
            for bidx, bv in enumerate(b_grid_2a):
                bkey = f"b_{bv:.2f}"
                exp2a[bkey] = {"L_fine": 12, "L_coarse": 6, "b_in": bv}
                c_in = bv * S_STAR_RP14
                for grp, gname in [(0, "SU2"), (1, "U1"), (2, "O2")]:
                    _, rec = w72e2.run_1step_regpolar(pool, 12, grp, 0, ETA, c_in, 732000 + bidx*300 + grp*30, nth=12, nms=10, nsk=2)
                    rec["delta_b_ray"] = float(bv - rec["b_ray"][0])
                    exp2a[bkey][gname] = rec
                su, u1, o2 = exp2a[bkey]["SU2"], exp2a[bkey]["U1"], exp2a[bkey]["O2"]
                na_u1 = [u1["b_ray"][0] - su["b_ray"][0], math.hypot(u1["b_ray"][1], su["b_ray"][1])]
                na_o2 = [o2["b_ray"][0] - su["b_ray"][0], math.hypot(o2["b_ray"][1], su["b_ray"][1])]
                exp2a[bkey]["NA_U1_SU2_ray"] = na_u1
                exp2a[bkey]["NA_O2_SU2_ray"] = na_o2
                print(f"  [12^4->6^4 b={bv:4.2f}] b_ray(SU2/U1/O2)=({su['b_ray'][0]:.4f}({su['b_ray'][1]:.4f}) / {u1['b_ray'][0]:.4f}({u1['b_ray'][1]:.4f}) / {o2['b_ray'][0]:.4f}({o2['b_ray'][1]:.4f})) | "
                      f"db_SU2={su['delta_b_ray']:+.4f} | NA(U1/O2)=({na_u1[0]:+.4f}({na_u1[1]:.4f}) / {na_o2[0]:+.4f}({na_o2[1]:.4f})) | "
                      f"OOB14(SU2/U1/O2)=({100*su['oob14_free']:.2f}%/{100*u1['oob14_free']:.2f}%/{100*o2['oob14_free']:.2f}%)", flush=True)
                results["exp2a_crossover_12to6_oob14"] = exp2a
                save_json()
            print(f"  [EXP 2A done in {time.time()-t2a:.1f}s]", flush=True)

            # ==============================================================================
            # EXP 2B: EXACT EQUILIBRIUM FIBER CONVEXITY TRANSITION b_conv^eq (8^4 -> 4^4)
            # ==============================================================================
            print("\n[EXP 2B: EXACT EQUILIBRIUM FIBER CONVEXITY TRANSITION b_conv^eq ON 8^4 -> 4^4 (24 SAMPLES / b)]", flush=True)
            t2b = time.time()
            exp2b = {"S*_RP14": {}, "WILSON": {}}

            for act_tag, is_w, b_list in [
                ("S*_RP14", 0, (1.50, 2.00, 2.25, 2.50, 3.00, 4.00, 5.00, 6.00, 8.00)),
                ("WILSON",  1, (2.25, 3.00, 4.00, 6.00)),
            ]:
                print(f"\n  [{act_tag} + REGPOLAR(0.05) on 8^4 -> 4^4 (xi_gf = 4.0, 24 equilibrium (U,V) draws per b):]", flush=True)
                for bidx, bv in enumerate(b_list):
                    nth = 35 if is_w else 24
                    nsk = 15 if is_w else 8
                    jobs = [(8, is_w, bv, nth, 2, nsk, 735000 + is_w*10000 + bidx*100 + c) for c in range(12)]
                    out_lists = list(pool.map(worker_eq_convexity_chain, jobs))
                    samples = [r for sub in out_lists for r in sub]
                    leq = np.array([s["lmin_eq"]  for s in samples], dtype=np.float64)
                    lsd = np.array([s["lmin_sad"] for s in samples], dtype=np.float64)
                    mdu = np.array([s["max_dev_U"] for s in samples], dtype=np.float64)
                    mdv = np.array([s["max_dev_V"] for s in samples], dtype=np.float64)
                    mm  = np.array([s["min_M_U"]   for s in samples], dtype=np.float64)
                    p_eq  = float(np.mean(leq > 0.0))
                    p_sad = float(np.mean(lsd > 0.0))
                    rec = {
                        "b": float(bv), "n_samples": len(samples),
                        "P_eq_pos": p_eq,   "n_eq_pos": int(np.sum(leq > 0.0)),
                        "P_sad_pos": p_sad, "n_sad_pos": int(np.sum(lsd > 0.0)),
                        "lmin_eq_stats":  {"min": float(np.min(leq)), "q10": float(np.quantile(leq, 0.10)),
                                           "median": float(np.median(leq)), "mean": float(np.mean(leq)), "max": float(np.max(leq))},
                        "lmin_sad_stats": {"min": float(np.min(lsd)), "q10": float(np.quantile(lsd, 0.10)),
                                           "median": float(np.median(lsd)), "mean": float(np.mean(lsd)), "max": float(np.max(lsd))},
                        "mean_plaq_U": float(np.mean([s["mean_plaq_U"] for s in samples])),
                        "mean_plaq_V": float(np.mean([s["mean_plaq_V"] for s in samples])),
                        "max_dev_U_mean_max": [float(np.mean(mdu)), float(np.max(mdu))],
                        "max_dev_V_mean_max": [float(np.mean(mdv)), float(np.max(mdv))],
                        "min_M_U_min_mean":   [float(np.min(mm)),  float(np.mean(mm))],
                        "max_g_sad": float(np.max([s["g_sad"] for s in samples])),
                        "samples": samples,
                    }
                    exp2b[act_tag][f"b_{bv:.2f}"] = rec
                    print(f"    b={bv:4.2f}: P_eq={100*p_eq:5.1f}% ({rec['n_eq_pos']:2d}/24) "
                          f"l_eq[min/med/max]=({rec['lmin_eq_stats']['min']:+.3f}/{rec['lmin_eq_stats']['median']:+.3f}/{rec['lmin_eq_stats']['max']:+.3f}) | "
                          f"P_sad={100*p_sad:5.1f}% ({rec['n_sad_pos']:2d}/24) "
                          f"l_sad[min/med]=({rec['lmin_sad_stats']['min']:+.3f}/{rec['lmin_sad_stats']['median']:+.3f}) | "
                          f"maxDev(U/V)=({rec['max_dev_U_mean_max'][0]:.3f}/{rec['max_dev_V_mean_max'][0]:.3f}) minM={rec['min_M_U_min_mean'][0]:.3f}", flush=True)
                results["exp2b_eq_fiber_convexity"] = exp2b
                save_json()
            print(f"  [EXP 2B done in {time.time()-t2b:.1f}s]", flush=True)

            # ==============================================================================
            # EXP 2C: AUTONOMOUS CROSSOVER-CORE CASCADES (b_0 = 3.0 [8] & b_0 = 4.0 [10])
            # ==============================================================================
            print("\n[EXP 2C: AUTONOMOUS `S_*^{RP14} + REGPOLAR(0.05)` CASCADES STARTING IN CROSSOVER CORE (b0=3.0 [8] & b0=4.0 [10])]", flush=True)
            t2c = time.time()
            casc = {}
            for cidx, (ckey, b0, n_steps) in enumerate([("b3_REGPOLAR0.05", 3.0, 8), ("b4_REGPOLAR0.05", 4.0, 10)]):
                casc[ckey] = {"b0": b0, "n_steps": n_steps, "eta": ETA}
                for grp, gname in [(0, "SU2"), (1, "U1"), (2, "O2")]:
                    traj = []
                    c_cur = np.zeros(14, dtype=np.float64); c_cur[0] = b0; c_cur[1] = b0
                    for step in range(1, n_steps + 1):
                        is_w = 1 if step == 1 else 0
                        sbase = 737000 + cidx*10000 + grp*1000 + step*20
                        c_cur, rec = w72e2.run_1step_regpolar(pool, 8, grp, is_w, ETA, c_cur, sbase, nth=14, nms=16, nsk=2)
                        rec["step"] = step
                        traj.append(rec)
                    b_vals = [r["b_ray"][0] for r in traj]
                    drift_pct = 100.0 * (b_vals[-1] - b_vals[0]) / (max(1, n_steps - 1) * max(1e-9, b_vals[0]))
                    rp_all = all(r["time_site_rp_exact"] and r["positivity_ok"] for r in traj)
                    casc[ckey][gname] = {
                        "steps": traj, "drift_k1_to_end_pct_per_step": float(drift_pct), "rp_and_pos_all": bool(rp_all),
                    }
                    b_str = " -> ".join(f"{x:.3f}" for x in b_vals)
                    print(f"  [{ckey:16s} {gname:3s}] b_IR: [{b_str}] | drift={drift_pct:+.3f}%/step | "
                          f"OOB14(k2/end)={100*traj[1]['oob14_free']:.2f}%/{100*traj[-1]['oob14_free']:.2f}% | RP&Pos={rp_all}", flush=True)
                su_e = casc[ckey]["SU2"]["steps"][-1]["b_ray"][0]
                u1_e = casc[ckey]["U1"]["steps"][-1]["b_ray"][0]
                o2_e = casc[ckey]["O2"]["steps"][-1]["b_ray"][0]
                casc[ckey]["lock_ratio_U1_over_SU2"] = float(u1_e / max(1e-6, su_e))
                casc[ckey]["lock_ratio_O2_over_SU2"] = float(o2_e / max(1e-6, su_e))
                print(f"    >>> [{ckey}] LOCK RATIOS: U(1)/SU(2)={casc[ckey]['lock_ratio_U1_over_SU2']:.1f}x | "
                      f"O(2)/SU(2)={casc[ckey]['lock_ratio_O2_over_SU2']:.1f}x", flush=True)
                results["exp2c_crossover_cascades"] = casc
                save_json()
        else:
            casc = results["exp2c_crossover_cascades"]
            t2c = time.time()

        # Direct 6^3 exit check on the b_0 = 3.0 & b_0 = 4.0 exits (NO Rayleigh gap lower bounds!)
        print("\n[EXP 2C-EXIT: DIRECT 6^3 TERMINAL CONTRACTION CHECK ON b0=3.0 (k=8) & b0=4.0 (k=10) EXITS]", flush=True)
        exit_specs = [("CALIB_W1.020", 1.020, 1.020, 0.0, [1.020, 1.020], None)]
        for ckey in ("b3_REGPOLAR0.05", "b4_REGPOLAR0.05"):
            st = casc[ckey]["SU2"]["steps"][-1]; c14_d = st["c14_out"]
            bs_ub = max(0.01, c14_d[0] + 8*abs(c14_d[2]) + 4*abs(c14_d[4]) + 4*abs(c14_d[5])
                        + 8*abs(c14_d[8]) + 16*abs(c14_d[9]) + 8*abs(c14_d[12]) + 16*abs(c14_d[13]))
            bt_ub = max(0.01, c14_d[1] + 4*abs(c14_d[3]) + 8*abs(c14_d[6]) + 4*abs(c14_d[7])
                        + 8*abs(c14_d[10]) + 8*abs(c14_d[11]) + 8*abs(c14_d[12]) + 16*abs(c14_d[13]))
            mcd = float(max(abs(x) for x in c14_d[2:]))
            exit_specs.append((f"{ckey}_k{st['step']}",    max(0.01, st["bs_plaq"]), max(0.01, st["bt_plaq"]), mcd, [st["fl_s"], st["fl_t"]], st["step"]))
            exit_specs.append((f"{ckey}_k{st['step']}_UB", bs_ub, bt_ub, mcd, [st["fl_s"], st["fl_t"]], st["step"]))
        exp2c_exit = {}; calib_ok = False
        for idx_e, (ename, bsp, btm, mcd, fls, k_st) in enumerate(exit_specs):
            usp = w66.su2_u1(bsp); utm = w66.su2_u1(btm)
            out = list(pool.map(w65.worker_exit63, [(6, bsp, btm, utm, usp, 150, 1200, 2, 739000 + idx_e*100 + c) for c in range(12)]))
            MZtr = np.array([r[0] for r in out]); MZti = np.array([r[1] for r in out])
            MZsr = np.array([r[2] for r in out]); MZsi = np.array([r[3] for r in out])
            sc   = np.array([r[4] for r in out])
            g_tm = w63.analyze_3x3_gram_jk(MZtr, MZti, 6); g_sp = w63.analyze_3x3_gram_jk(MZsr, MZsi, 6)
            Qexc_tm = w66.mean_se((sc[:, 6] - sc[:, 4]) / sc[:, 4]); Qexc_sp = w66.mean_se((sc[:, 13] - sc[:, 12]) / sc[:, 12])
            if ename == "CALIB_W1.020":
                D_cal = w66.mean_se(sc[:, 4])
                calib_ok = bool(0.0028 < g_tm["beta_op"][0] < 0.0038 and 1.74 < D_cal[0] < 1.79)
                assert calib_ok, f"6^3 CALIB FAILED: {g_tm['beta_op']}, {D_cal}"
            exp2c_exit[ename] = {
                "step": k_st, "bs_eff": float(bsp), "bt_eff": float(btm), "5u_tm": float(5.0*utm), "5u_sp": float(5.0*usp),
                "max_abs_cD": float(mcd), "pos_floors": fls,
                "mag_beta_op_tm": g_tm["beta_op"], "mag_beta_op_sp": g_sp["beta_op"],
                "Qexc_over_D_tm": Qexc_tm, "Qexc_over_D_sp": Qexc_sp,
            }
            print(f"  [{ename:24s}] (bs,bt)=({bsp:.4f},{btm:.4f}) | 5u=({5*utm:.4f},{5*usp:.4f}) | "
                  f"#208 beta_op=({g_tm['beta_op'][0]:.2e},{g_sp['beta_op'][0]:.2e}) | "
                  f"Qexc/D=({Qexc_tm[0]:+.2e},{Qexc_sp[0]:+.2e})", flush=True)
        print(f"  [EXP 2C done in {time.time()-t2c:.1f}s | CALIB_OK={calib_ok}]", flush=True)
        results["exp2c_exit63"] = exp2c_exit
        results["EXP2_CALIB_OK"] = bool(calib_ok)
        save_json()

    print(f"\n[EXP 2 COMPLETE in {time.time()-t0:.1f}s]", flush=True)


if __name__ == "__main__":
    main()
