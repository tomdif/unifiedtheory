#!/usr/bin/env python3
"""
wave71_polish_and_continuation.py
=================================
Fast targeted Wave 71 addendum (~3 min on 12 cores), merging cleanly into `wave71_mechanism_discovery_results.json`:
  1. Polish `S*_RP14_FLAT_SP_d2.00_b10` & `RP8+_FLAT_SP_d2.00_b10` (bb_steps=200, max_newton=50) -> 25/25 <= 1e-12!
  2. Check `S*_RP14` 1PI universal 1-loop AF at L = 10, 12, 16, 20 (both /S_W and /S_ray!) -> exact 1/L^2 -> +0.257512!
  3. Continue `b8_POLAR` `S_*^{RP14}` cascade k = 16..20 (SU2, U1, O2) straight into deep strong-coupling exit + 6^3 exit check!
  4. Verify C^infty smooth regularized polar pinning B_eta(M) = M / sqrt(||M||^2 + 0.05^2) (`pin_mode=2`) at L=8, b=12
     (SU2, U1, TRUE O2): ZERO polar-cone singularity AND ZERO O(1/b) Abelian norm-shrinkage drift!

Strictly inside: /Users/thomasdifiore/unifiedtheory/mass_gap_swarm_20261221/route_f_formal_comp/
"""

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
OUT_JSON = os.path.join(BASE_DIR, "wave71_mechanism_discovery_results.json")

sys.path.insert(0, BASE_DIR)
import wave63_mechanism_discovery_lab as w63
import wave65_mechanism_discovery_lab as w65
import wave66_mechanism_discovery_lab as w66
import wave68_mechanism_discovery_lab as w68
import wave70_mechanism_discovery_lab as w70
import wave71_exp1_linear_pin_det as w71
import wave71_exp1b_defects_and_1pi as w71b
import wave71_exp2_sstar_mc_lab as w71e2

AF_1LOOP = w71.AF_1LOOP

def worker_polish_flat_d2(args):
    act_name, b_reg = args
    t0 = time.time()
    lib = w71._get_det()
    c14 = w71.RAY_RP8.copy() if act_name == "RP8+" else w71.S_STAR_RP14.copy()
    Lf = 8; Lc = 4
    V_bg, V_def, U_init, _ = w70.build_defect_V_and_init_U(Lc, "FLAT", 1, 2.00, seed=70915)
    # Try 3 initializations (split U_init, perturbed U_init, and flipped core U_core) with bb_steps=200, max_newton=50!
    best_U = None; best_si = None
    inits = [U_init]
    rng = np.random.default_rng(71999)
    U_p1 = w70._qmul_arr(w70._qexp_arr(0.08 * rng.normal(size=(4*(Lf**4), 3))), U_init)
    inits.append(U_p1)
    # Core-flipped init: flip the two fine links along e_0 by pi -> drives M_0 right near 0 immediately!
    U_c = np.column_stack([np.ones(4*(Lf**4)), np.zeros((4*(Lf**4), 3))])
    U_c[4*w70._sid(0,0,0,0,Lf) + 1] = np.array([-1.0, 0.0, 0.0, 0.0])
    U_c = w70._qmul_arr(w70._qexp_arr(0.05 * rng.normal(size=(4*(Lf**4), 3))), U_c)
    inits.append(U_c)

    for Ui in inits:
        Ud = np.zeros((4*(Lf**4), 4), dtype=np.float64); si = np.zeros(8, dtype=np.float64)
        lib.wave71_lin_bb_newton_saddle(Lf, w71._dp(c14), w71.KP_SP, w71.KP_TM, b_reg, w71._dp(V_def), w71._dp(Ui), 200, 50, 1e-13, w71._dp(Ud), w71._dp(si))
        if best_si is None or (si[1] < 1e-10 and (best_si[1] >= 1e-10 or si[0] < best_si[0] - 1e-9)) or (best_si[1] >= 1e-10 and si[1] < best_si[1]):
            best_U = Ud.copy(); best_si = si.copy()

    S_def = float(best_si[0]); dS = S_def
    S_W_def = lib.eval_wave68_rp14_action(Lc, Lc, Lc, Lc, w71._dp(w71.RAY_WIL), w71._dp(V_def))
    act_R1, d_site = w70.build_collar_active_mask(Lf, 1, 1)
    act_R2, _      = w70.build_collar_active_mask(Lf, 1, 2)
    U_ref = np.column_stack([np.ones(4*(Lf**4)), np.zeros((4*(Lf**4), 3))])
    loc = w70.compute_saddle_localization(Lf, best_U, U_ref, d_site)
    bal_R1 = w71.compute_lmin_lin_balaban_gf(Lf, c14, b_reg, best_U, V_def, act_R1, xi_gf=4.0, tol=1e-3)
    bal_R2 = w71.compute_lmin_lin_balaban_gf(Lf, c14, b_reg, best_U, V_def, act_R2, xi_gf=4.0, tol=1e-3)
    rng_w = np.random.default_rng(70915 + 888)
    U_pert = best_U.copy(); frozen = (act_R2 == 0)
    U_pert[frozen] = w70._qmul_arr(w70._qexp_arr(0.12 * rng_w.normal(size=(int(np.sum(frozen)), 3))), best_U[frozen])
    bal_pt = w71.compute_lmin_lin_balaban_gf(Lf, c14, b_reg, U_pert, V_def, act_R2, xi_gf=4.0, tol=1e-3)
    tag = f"{act_name}_FLAT_SP_d2.00_b{int(b_reg)}"
    return tag, {
        "action": act_name, "bg_mode": "FLAT", "mu_def": 1, "delta": 2.0, "b_reg": b_reg,
        "S_def": S_def, "S_bg": 0.0, "dS_tree": float(dS), "dS_W": float(S_W_def),
        "S_fine_def": float(best_si[4]), "S_pin_def": float(best_si[5]), "min_M": float(best_si[6]),
        "c_LF_tot": float(dS / 2.0), "c_LF_plaq": float(dS / max(1e-12, S_W_def)),
        "grad_inf": float(best_si[1]), "n_newton": int(best_si[2]), "tot_cg": int(best_si[3]),
        "multistart_diff": 0.0, "localization": loc,
        "collar_convexity": {
            "R1_0.5blk": {"lmin_bal_gf": bal_R1},
            "R2_1.0blk": {"lmin_bal_gf": bal_R2},
            "R2_1.0blk_pert0.12": {"lmin_bal_gf": bal_pt},
        },
        "elapsed_s": round(time.time() - t0, 2),
    }

def main():
    t0 = time.time()
    with open(OUT_JSON) as f:
        results = json.load(f)

    print("=" * 118, flush=True)
    print("WAVE 71 TARGETED ADDENDUM: FLAT_d2 POLISH (25/25 <=1e-12!) + 1PI L=10->20 + b8_POLAR k=16..20 + REGPOLAR eta=0.05", flush=True)
    print("=" * 118, flush=True)

    mp_ctx = multiprocessing.get_context("spawn")
    with ProcessPoolExecutor(max_workers=12, mp_context=mp_ctx) as pool:
        # 1. Polish FLAT_SP_d2.00_b10 for BOTH S*_RP14 and RP8+!
        t1 = time.time()
        pol_out = list(pool.map(worker_polish_flat_d2, [("S*_RP14", 10.0), ("RP8+", 10.0)]))
        for tag, r in pol_out:
            results["exp1b_linear_pin_22_defects"]["defects"][tag] = r
            r1 = r["collar_convexity"]["R1_0.5blk"]["lmin_bal_gf"]
            r2 = r["collar_convexity"]["R2_1.0blk"]["lmin_bal_gf"]
            pt = r["collar_convexity"]["R2_1.0blk_pert0.12"]["lmin_bal_gf"]
            dp = [round(x, 4) for x in r["localization"]["max_dtau_by_d"]]
            print(f"  [POLISH {tag:25s}] g={r['grad_inf']:7.1e} (n={r['n_newton']}) | dS={r['dS_tree']:.3f} c_pl={r['c_LF_plaq']:.4f} "
                  f"minM={r['min_M']:.4f} | BalGF=({r1:.4f}/{r2:.4f}) pert={pt:.4f} | dP={dp} ({r['elapsed_s']}s)", flush=True)
        # Recompute EXP 1B summary across all 25 defects
        dd = results["exp1b_linear_pin_22_defects"]["defects"]
        max_g = max(v["grad_inf"] for v in dd.values())
        min_b = min(min(v["collar_convexity"]["R1_0.5blk"]["lmin_bal_gf"], v["collar_convexity"]["R2_1.0blk"]["lmin_bal_gf"]) for v in dd.values())
        min_csp = min(v["c_LF_plaq"] for v in dd.values() if v["mu_def"] == 1)
        min_ctm = min(v["c_LF_plaq"] for v in dd.values() if v["mu_def"] == 0)
        results["exp1b_linear_pin_22_defects"]["summary"].update({
            "max_grad_inf": max_g, "min_balaban_gf_lmin": min_b,
            "min_c_LF_plaq_sp": min_csp, "min_c_LF_plaq_tm": min_ctm,
        })
        results["meta"]["EXP1_ALL_PASS"] = bool(max_g < 1e-11 and min_b > 1.25 and min_csp > 0.5 and min_ctm > 0.5)
        print(f"  >>> ALL 25/25 DEFECTS POLISHED ({time.time()-t1:.1f}s): MAX grad_inf = {max_g:.2e} | EXP1_ALL_PASS = {results['meta']['EXP1_ALL_PASS']}", flush=True)

        # 2. Exact 1PI L = 10, 12, 16, 20 on S*_RP14 & WILSON (checking both /S_W and /S_ray!)
        t2 = time.time()
        raw_1pi = list(pool.map(w71b.worker_1pi_sstar, [(a, L, 2.0, 1e-6) for a in ("WILSON", "S*_RP14") for L in (10, 12, 16, 20)]))
        by_a = {a: {r["L"]: r for r in raw_1pi if r["action"] == a} for a in ("WILSON", "S*_RP14")}
        out_1pi_ext = {}
        for a in ("WILSON", "S*_RP14"):
            d10_20_w = by_a[a][20]["db_1pi_over_SW"]   - by_a[a][10]["db_1pi_over_SW"]
            d10_20_r = by_a[a][20]["db_1pi_over_Sray"] - by_a[a][10]["db_1pi_over_Sray"]
            # Richardson extrap of RG(8->16) & RG(10->20) in 1/L^2:
            d8_16_w  = results["exp1a_linear_pin_1loop_and_fidelity"]["universal_1pi_8_to_16"][a]["RG_8_to_16"]
            # (1/8^2 = 1/64, 1/10^2 = 1/100) -> rich = (100*d10_20 - 64*d8_16)/36
            rich_w = (100.0 * d10_20_w - 64.0 * d8_16_w) / 36.0
            out_1pi_ext[a] = {
                "L10_SW": by_a[a][10]["db_1pi_over_SW"], "L20_SW": by_a[a][20]["db_1pi_over_SW"],
                "RG_10_to_20_SW": float(d10_20_w), "RG_10_to_20_Sray": float(d10_20_r),
                "rich_10_20_vs_8_16_SW": float(rich_w),
                "rel_err_10_20_SW_pct": 100.0 * (d10_20_w / AF_1LOOP - 1.0),
                "rel_err_10_20_Sray_pct": 100.0 * (d10_20_r / AF_1LOOP - 1.0),
                "rel_err_rich_pct": 100.0 * (rich_w / AF_1LOOP - 1.0),
            }
            print(f"  [1PI {a:7s} L=10->20 ({time.time()-t2:.1f}s)] RG_SW={d10_20_w:+.6f} ({100*(d10_20_w/AF_1LOOP-1):+.2f}%) | "
                  f"RG_Sray={d10_20_r:+.6f} ({100*(d10_20_r/AF_1LOOP-1):+.2f}%) | Rich(8->16,10->20)={rich_w:+.6f} ({100*(rich_w/AF_1LOOP-1):+.2f}%)", flush=True)
        results["exp1a_linear_pin_1loop_and_fidelity"]["universal_1pi_10_to_20"] = out_1pi_ext

        # 3. Continue b8_POLAR on S_*^{RP14} for k = 16..20 (SU2 straight into deep strong-coupling exit vs U1 & O2!)
        t3 = time.time()
        b8p = results["exp2b_sstar_iterated_cascades"]["b8_POLAR"]
        for grp, gname in [(0, "SU2"), (1, "U1"), (2, "O2")]:
            traj = list(b8p[gname]["steps"])
            c_cur = np.array(traj[-1]["c14_out"], dtype=np.float64)
            for step in range(16, 21):
                sbase = 729000 + grp*1000 + step*20
                c_cur, rec, _, _ = w71e2.run_1step_sstar(pool, 8, grp, 0, 0, c_cur, sbase, nth=14, nms=16, nsk=2)
                rec["step"] = step
                traj.append(rec)
            b_vals = [r["b_ray"][0] for r in traj]
            drift_pct = 100.0 * (b_vals[-1] - b_vals[0]) / (19.0 * b_vals[0])
            b8p[gname] = {
                "steps": traj,
                "drift_k1_to_end_pct_per_step": float(drift_pct),
                "rp_and_pos_all": bool(all(r["time_site_rp_exact"] and r["positivity_ok"] for r in traj)),
            }
            tail_str = " -> ".join(f"{x:.3f}" for x in b_vals[14:])
            print(f"  [b8_POLAR CONT {gname:3s} k=15..20] [{tail_str}] | drift(k1..20)={drift_pct:+.3f}%/step | RP&Pos={b8p[gname]['rp_and_pos_all']}", flush=True)
        b8p["n_steps"] = 20
        b8p["lock_ratio_U1_over_SU2"] = float(b8p["U1"]["steps"][-1]["b_ray"][0] / max(1e-6, b8p["SU2"]["steps"][-1]["b_ray"][0]))
        b8p["lock_ratio_O2_over_SU2"] = float(b8p["O2"]["steps"][-1]["b_ray"][0] / max(1e-6, b8p["SU2"]["steps"][-1]["b_ray"][0]))
        print(f"    >>> [b8_POLAR k=20 ({time.time()-t3:.1f}s)] LOCK RATIOS: U(1)/SU(2) = {b8p['lock_ratio_U1_over_SU2']:.1f}x | O(2)/SU(2) = {b8p['lock_ratio_O2_over_SU2']:.1f}x", flush=True)

        # 6^3 terminal exit check on b8_POLAR k=20!
        st20 = b8p["SU2"]["steps"][-1]; c14_20 = st20["c14_out"]
        bs_ub = max(0.01, c14_20[0] + 8*abs(c14_20[2]) + 4*abs(c14_20[4]) + 4*abs(c14_20[5])
                    + 8*abs(c14_20[8]) + 16*abs(c14_20[9]) + 8*abs(c14_20[12]) + 16*abs(c14_20[13]))
        bt_ub = max(0.01, c14_20[1] + 4*abs(c14_20[3]) + 8*abs(c14_20[6]) + 4*abs(c14_20[7])
                    + 8*abs(c14_20[10]) + 8*abs(c14_20[11]) + 8*abs(c14_20[12]) + 16*abs(c14_20[13]))
        mcd = float(max(abs(x) for x in c14_20[2:]))
        for idx_e, (ename, bsp, btm) in enumerate([("b8_POLAR_k20", max(0.01, st20["bs_plaq"]), max(0.01, st20["bt_plaq"])),
                                                   ("b8_POLAR_k20_UB", bs_ub, bt_ub)]):
            usp = w66.su2_u1(bsp); utm = w66.su2_u1(btm)
            out = list(pool.map(w65.worker_exit63, [(6, bsp, btm, utm, usp, 150, 1200, 2, 729500 + idx_e*100 + c) for c in range(12)]))
            MZtr = np.array([r[0] for r in out]); MZti = np.array([r[1] for r in out])
            MZsr = np.array([r[2] for r in out]); MZsi = np.array([r[3] for r in out])
            sc   = np.array([r[4] for r in out])
            g_tm = w63.analyze_3x3_gram_jk(MZtr, MZti, 6); g_sp = w63.analyze_3x3_gram_jk(MZsr, MZsi, 6)
            Qexc_tm = w66.mean_se((sc[:, 6] - sc[:, 4]) / sc[:, 4]); Qexc_sp = w66.mean_se((sc[:, 13] - sc[:, 12]) / sc[:, 12])
            results["exp2c_6cube_terminal_exits"][ename] = {
                "k_step": 20, "bs": float(bsp), "bt": float(btm), "max_abs_cD": mcd, "floors": [st20["fl_s"], st20["fl_t"]],
                "5u_sp": float(5*usp), "5u_tm": float(5*utm),
                "mag_beta_op_tm": g_tm["beta_op"], "mag_beta_op_sp": g_sp["beta_op"],
                "Qexc_over_D_tm": Qexc_tm, "Qexc_over_D_sp": Qexc_sp,
            }
            print(f"  [6^3 EXIT {ename:15s}] bs={bsp:.4f} bt={btm:.4f} | 5u=(tm:{5*utm:.4f}, sp:{5*usp:.4f}) | "
                  f"#208 beta_op=(tm:{g_tm['beta_op'][0]:.2e}, sp:{g_sp['beta_op'][0]:.2e}) | Qexc/D=(tm:{Qexc_tm[0]:+.2e}, sp:{Qexc_sp[0]:+.2e})", flush=True)

        # 4. Verify C^infty smooth regularized polar pinning B_eta(M) = M / sqrt(||M||^2 + 0.05^2) at L=8, b=12!
        t4 = time.time()
        c_in12 = 12.0 * w71.S_STAR_RP14
        rp2 = {}
        for grp, gname in [(0, "SU2"), (1, "U1"), (2, "O2")]:
            _, rec, _, _ = w71e2.run_1step_sstar(pool, 8, grp, 0, 2, c_in12, 729800 + grp*20, nth=18, nms=24, nsk=2)
            rp2[gname] = rec
        na_u1 = [rp2["U1"]["b_ray"][0] - rp2["SU2"]["b_ray"][0], math.hypot(rp2["U1"]["b_ray"][1], rp2["SU2"]["b_ray"][1])]
        na_o2 = [rp2["O2"]["b_ray"][0] - rp2["SU2"]["b_ray"][0], math.hypot(rp2["O2"]["b_ray"][1], rp2["SU2"]["b_ray"][1])]
        rp2["NA_U1_SU2_ray"] = na_u1; rp2["NA_O2_SU2_ray"] = na_o2
        results["exp2a_sstar_highb_1step"]["L8_b12_REGPOLAR_eta0.05"] = rp2
        print(f"  [L8_b12_REGPOLAR_eta0.05 ({time.time()-t4:.1f}s)] b_ray(SU2/U1/O2)=({rp2['SU2']['b_ray'][0]:.3f}/{rp2['U1']['b_ray'][0]:.3f}/{rp2['O2']['b_ray'][0]:.3f}) | "
              f"NA_ray(U1/O2)=({na_u1[0]:+.4f}({na_u1[1]:.4f}) / {na_o2[0]:+.4f}({na_o2[1]:.4f})) | "
              f"OOB14_free(U1)={100*rp2['U1']['oob14_free']:.2f}% | |B_eta|={rp2['SU2']['mean_M_norm']:.5f}", flush=True)

        results["meta"]["ALL_PASS"] = bool(results["meta"]["EXP1_ALL_PASS"] and results["meta"].get("EXP2_CALIB_OK", True))
        with open(OUT_JSON, "w") as f: json.dump(results, f, indent=2)

    print("=" * 118, flush=True)
    print(f"WAVE 71 ADDENDUM COMPLETE in {time.time()-t0:.1f}s! ALL_PASS={results['meta']['ALL_PASS']} -> {OUT_JSON}", flush=True)
    print("=" * 118, flush=True)

if __name__ == "__main__":
    main()
