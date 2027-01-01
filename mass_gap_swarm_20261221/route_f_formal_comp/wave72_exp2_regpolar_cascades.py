#!/usr/bin/env python3
"""
wave72_exp2_regpolar_cascades.py
================================
Wave 72 EXP 2 — `EMPIRICAL DIAGNOSTIC` (ZERO Rayleigh gap lower-bound claims per #218!):
  1. EXP 2A: eta in {0.02, 0.05, 0.10} sensitivity scan on 1-step `S_*^{RP14} + REGPOLAR(eta)`
     at L=8, b=12 across SU(2), U(1), TRUE O(2) (comparing against POLAR & LINEAR!).
  2. EXP 2B: Live Autonomous `S_*^{RP14} + REGPOLAR(0.05)` Cascades across ALL 3 groups (SU(2), U(1), TRUE O(2)):
     - b_0 = 6.0 (12 steps = 4,096x coarsening!)
     - b_0 = 8.0 (20 steps = 1,048,576x coarsening!)
     Confirming 100% RP&Pos = True, ZERO downward Abelian drift on U(1) & TRUE O(2), and SU(2) marching
     cleanly through 1-loop + 2-loop AF into the strong-coupling exit basin (`b < 0.05`)!
  3. EXP 2C: Direct 6^3 strong-coupling terminal contraction check on the `b_0 = 6.0` & `b_0 = 8.0`
     `S_*^{RP14} + REGPOLAR(0.05)` exits (`CALIB_OK = True`, `5 u << 1`, `#208 beta_op << 0.032409`, ZERO Rayleigh claims!).

Merges cleanly into `wave72_mechanism_discovery_results.json`.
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
SO_MC    = os.path.join(BASE_DIR, "_wave72_mc_and_cr3_kernel.so")
W70_JSON = os.path.join(BASE_DIR, "wave70_mechanism_discovery_results.json")
OUT_JSON = os.path.join(BASE_DIR, "wave72_mechanism_discovery_results.json")

sys.path.insert(0, BASE_DIR)
import wave63_mechanism_discovery_lab as w63
import wave65_mechanism_discovery_lab as w65
import wave66_mechanism_discovery_lab as w66
import wave71_exp2_sstar_mc_lab as w71e2

with open(W70_JSON) as _f:
    _d70 = json.load(_f)
S_STAR_RP14 = np.ascontiguousarray(_d70["exp1a_momentum_jacobian_and_fp"]["L32"]["RP14_SD"]["c_star"], dtype=np.float64)

_lib_mc = None
def _dp(a): return a.ctypes.data_as(ctypes.POINTER(ctypes.c_double))

def _get_mc():
    global _lib_mc
    if _lib_mc is None:
        L = ctypes.CDLL(SO_MC)
        dbl_p = ctypes.POINTER(ctypes.c_double)
        L.run_wave72_rp14_rg_step_eta.argtypes = [
            ctypes.c_int, ctypes.c_int, ctypes.c_int, ctypes.c_int, ctypes.c_double, dbl_p,
            ctypes.c_double, ctypes.c_double,
            ctypes.c_int, ctypes.c_int, ctypes.c_int, ctypes.c_double, ctypes.c_int, ctypes.c_uint64,
            dbl_p, dbl_p, dbl_p
        ]
        L.run_wave72_rp14_rg_step_eta.restype = None
        _lib_mc = L
    return _lib_mc

def worker_rg_step_eta(args):
    L, grp, is_wilson, pin_mode, eta, c14_list, kp_sp, kp_tm, n_therm, n_meas, n_skip, eps_rw, n_hit, seed = args
    lib = _get_mc()
    c14 = np.ascontiguousarray(c14_list, dtype=np.float64)
    G = np.zeros((20, 20), dtype=np.float64); v = np.zeros(20, dtype=np.float64); dg = np.zeros(8, dtype=np.float64)
    lib.run_wave72_rp14_rg_step_eta(L, grp, is_wilson, pin_mode, eta, _dp(c14), kp_sp, kp_tm,
                                    n_therm, n_meas, n_skip, eps_rw, n_hit, seed, _dp(G), _dp(v), _dp(dg))
    return G, v, dg

def run_1step_regpolar(pool, L, grp, is_wilson, eta, c_cur, sbase, nth=14, nms=16, nsk=2):
    bs_ir, bt_ir = w66.ir_stiffness_14(c_cur)
    b_eff = 0.5 * (bs_ir + bt_ir)
    kp_sp, kp_tm = 12.0 * b_eff, (16.0 / 3.0) * b_eff
    eps_rw = min(1.2, 1.35 / math.sqrt(max(b_eff, 0.25)))
    jobs = [(L, grp, is_wilson, 2, eta, c_cur.tolist(), kp_sp, kp_tm, nth, nms, nsk, eps_rw, 1, sbase + c) for c in range(12)]
    outs = list(pool.map(worker_rg_step_eta, jobs))
    Gs = [x[0] for x in outs]; vs = [x[1] for x in outs]; dgs = np.array([x[2] for x in outs])
    Gm = np.mean(Gs, axis=0); vm = np.mean(vs, axis=0)
    b_ray, b_free, oob14_free, oob20_ray, oob14_rvf = w71e2.solve_rp14_free_and_oob(Gm, vm)
    c_next = b_ray * S_STAR_RP14
    fl_s, fl_t = w66.positivity_floors_14(c_next)
    Gsum = np.sum(Gs, axis=0); vsum = np.sum(vs, axis=0)
    br_jk = []
    for i in range(12):
        br_i, _, _, _, _ = w71e2.solve_rp14_free_and_oob((Gsum - Gs[i]) / 11.0, (vsum - vs[i]) / 11.0)
        br_jk.append(br_i)
    br_jk = np.array(br_jk)
    br_se = math.sqrt(11.0/12.0 * float(np.sum((br_jk - np.mean(br_jk))**2)))
    rec = {
        "b_in": float(b_eff), "b_ray": [float(b_ray), float(br_se)],
        "bs_plaq": float(c_next[0]), "bt_plaq": float(c_next[1]), "R_tm_long": float(c_next[7]),
        "fl_s": float(fl_s), "fl_t": float(fl_t),
        "time_site_rp_exact": bool(c_next[7] >= -1e-15),
        "positivity_ok": bool(fl_s > 0.0 and fl_t > 0.0),
        "oob14_free": float(oob14_free), "oob20_ray": float(oob20_ray),
        "mh_acc": float(np.mean(dgs[:, 4])), "mean_B_norm": float(np.mean(dgs[:, 7])),
        "c14_out": c_next.tolist(),
    }
    return c_next, rec

def main():
    t0 = time.time()
    print("=" * 118, flush=True)
    print("WAVE 72 EXP 2 — LIVE AUTONOMOUS `S_*^{RP14} + REGPOLAR(0.05)` CASCADES (b0=6 [12] & b0=8 [20 = 1,048,576x!])", flush=True)
    print("  EMPIRICAL DIAGNOSTIC | ZERO Rayleigh gap lower-bound claims per #218!", flush=True)
    print("=" * 118, flush=True)

    if os.path.exists(OUT_JSON):
        with open(OUT_JSON) as f: results = json.load(f)
    else:
        results = {"meta": {"wave": 72, "date": "2026-12-26"}}
    def save_json():
        with open(OUT_JSON, "w") as f: json.dump(results, f, indent=2)

    mp_ctx = multiprocessing.get_context("spawn")
    with ProcessPoolExecutor(max_workers=12, mp_context=mp_ctx) as pool:
        # EXP 2A: eta sensitivity scan (0.02, 0.05, 0.10) at L=8, b=12
        print("\n[EXP 2A: eta in {0.02, 0.05, 0.10} SENSITIVITY ON L=8, b=12 `S_*^{RP14} + REGPOLAR(eta)`]", flush=True)
        t2a = time.time()
        eta_scan = {}
        c_in12 = 12.0 * S_STAR_RP14
        for eidx, eta_v in enumerate((0.02, 0.05, 0.10)):
            ekey = f"eta_{eta_v:.2f}"
            eta_scan[ekey] = {"eta": eta_v}
            for grp, gname in [(0, "SU2"), (1, "U1"), (2, "O2")]:
                _, rec = run_1step_regpolar(pool, 8, grp, 0, eta_v, c_in12, 723000 + eidx*300 + grp*30, nth=18, nms=24, nsk=2)
                eta_scan[ekey][gname] = rec
            su, u1, o2 = eta_scan[ekey]["SU2"], eta_scan[ekey]["U1"], eta_scan[ekey]["O2"]
            na_u1 = [u1["b_ray"][0] - su["b_ray"][0], math.hypot(u1["b_ray"][1], su["b_ray"][1])]
            na_o2 = [o2["b_ray"][0] - su["b_ray"][0], math.hypot(o2["b_ray"][1], su["b_ray"][1])]
            eta_scan[ekey]["NA_U1_SU2_ray"] = na_u1; eta_scan[ekey]["NA_O2_SU2_ray"] = na_o2
            print(f"  [L8 b=12 {ekey}] b_ray(SU2/U1/O2)=({su['b_ray'][0]:.3f}/{u1['b_ray'][0]:.3f}/{o2['b_ray'][0]:.3f}) | "
                  f"NA_ray(U1/O2)=({na_u1[0]:+.4f}({na_u1[1]:.4f}) / {na_o2[0]:+.4f}({na_o2[1]:.4f})) | "
                  f"OOB14_free(U1)={100*u1['oob14_free']:.2f}% | |B_eta|(SU2)={su['mean_B_norm']:.5f}", flush=True)
        print(f"  [EXP 2A done in {time.time()-t2a:.1f}s]", flush=True)
        results["exp2a_eta_sensitivity_b12"] = eta_scan
        save_json()

        # EXP 2B: Autonomous b_0 = 6.0 (12 steps) & b_0 = 8.0 (20 steps = 1,048,576x!) on S_*^{RP14} + REGPOLAR(0.05)!
        print("\n[EXP 2B: AUTONOMOUS `S_*^{RP14} + REGPOLAR(0.05)` CASCADES (b_0 = 6.0 [12 steps] & b_0 = 8.0 [20 steps = 1,048,576x!])]", flush=True)
        t2b = time.time()
        casc = {}
        for cidx, (ckey, b0, n_steps) in enumerate([("b6_REGPOLAR0.05", 6.0, 12), ("b8_REGPOLAR0.05", 8.0, 20)]):
            casc[ckey] = {"b0": b0, "n_steps": n_steps, "eta": 0.05}
            for grp, gname in [(0, "SU2"), (1, "U1"), (2, "O2")]:
                traj = []
                c_cur = np.zeros(14, dtype=np.float64); c_cur[0] = b0; c_cur[1] = b0
                for step in range(1, n_steps + 1):
                    is_w = 1 if step == 1 else 0
                    sbase = 724000 + cidx*10000 + grp*1000 + step*20
                    c_cur, rec = run_1step_regpolar(pool, 8, grp, is_w, 0.05, c_cur, sbase, nth=14, nms=16, nsk=2)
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
                  f"O(2)/SU(2)={casc[ckey]['lock_ratio_O2_over_SU2']:.1f}x | "
                  f"Abelian drift: U(1)={casc[ckey]['U1']['drift_k1_to_end_pct_per_step']:+.3f}%/step, "
                  f"O(2)={casc[ckey]['O2']['drift_k1_to_end_pct_per_step']:+.3f}%/step", flush=True)
            results["exp2b_regpolar_cascades"] = casc
            save_json()
        print(f"  [EXP 2B done in {time.time()-t2b:.1f}s]", flush=True)

        # EXP 2C: Direct 6^3 terminal exit check on BOTH b_0 = 6.0 (k=12) and b_0 = 8.0 (k=20) exits!
        print("\n[EXP 2C: DIRECT 6^3 STRONG-COUPLING TERMINAL CONTRACTION CHECK ON `REGPOLAR(0.05)` EXITS (NO Rayleigh claims!)]", flush=True)
        t2c = time.time()
        exit_specs = [("CALIB_W1.020", 1.020, 1.020, 0.0, [1.020, 1.020], None)]
        for ckey in ("b6_REGPOLAR0.05", "b8_REGPOLAR0.05"):
            st = casc[ckey]["SU2"]["steps"][-1]; c14_d = st["c14_out"]
            bs_ub = max(0.01, c14_d[0] + 8*abs(c14_d[2]) + 4*abs(c14_d[4]) + 4*abs(c14_d[5])
                        + 8*abs(c14_d[8]) + 16*abs(c14_d[9]) + 8*abs(c14_d[12]) + 16*abs(c14_d[13]))
            bt_ub = max(0.01, c14_d[1] + 4*abs(c14_d[3]) + 8*abs(c14_d[6]) + 4*abs(c14_d[7])
                        + 8*abs(c14_d[10]) + 8*abs(c14_d[11]) + 8*abs(c14_d[12]) + 16*abs(c14_d[13]))
            mcd = float(max(abs(x) for x in c14_d[2:]))
            exit_specs.append((f"{ckey}_k{st['step']}",    max(0.01, st["bs_plaq"]), max(0.01, st["bt_plaq"]), mcd, [st["fl_s"], st["fl_t"]], st["step"]))
            exit_specs.append((f"{ckey}_k{st['step']}_UB", bs_ub, bt_ub, mcd, [st["fl_s"], st["fl_t"]], st["step"]))

        exp2c = {}; calib_ok = False
        for idx_e, (ename, bsp, btm, mcd, fls, k_st) in enumerate(exit_specs):
            usp = w66.su2_u1(bsp); utm = w66.su2_u1(btm)
            out = list(pool.map(w65.worker_exit63, [(6, bsp, btm, utm, usp, 150, 1200, 2, 729900 + idx_e*100 + c) for c in range(12)]))
            MZtr = np.array([r[0] for r in out]); MZti = np.array([r[1] for r in out])
            MZsr = np.array([r[2] for r in out]); MZsi = np.array([r[3] for r in out])
            sc   = np.array([r[4] for r in out])
            g_tm = w63.analyze_3x3_gram_jk(MZtr, MZti, 6); g_sp = w63.analyze_3x3_gram_jk(MZsr, MZsi, 6)
            Qexc_tm = w66.mean_se((sc[:, 6] - sc[:, 4]) / sc[:, 4]); Qexc_sp = w66.mean_se((sc[:, 13] - sc[:, 12]) / sc[:, 12])
            if ename == "CALIB_W1.020":
                D_cal = w66.mean_se(sc[:, 4])
                calib_ok = bool(0.0028 < g_tm["beta_op"][0] < 0.0038 and 1.74 < D_cal[0] < 1.79)
                assert calib_ok, f"6^3 CALIB FAILED: {g_tm['beta_op']}, {D_cal}"
            exp2c[ename] = {
                "k_step": k_st, "bs": float(bsp), "bt": float(btm), "max_abs_cD": float(mcd), "floors": fls,
                "5u_sp": float(5.0*usp), "5u_tm": float(5.0*utm),
                "mag_beta_op_tm": g_tm["beta_op"], "mag_beta_op_sp": g_sp["beta_op"],
                "Qexc_over_D_tm": Qexc_tm, "Qexc_over_D_sp": Qexc_sp,
            }
            print(f"  [{ename:22s}] bs={bsp:.4f} bt={btm:.4f} | 5u=(tm:{5*utm:.4f}, sp:{5*usp:.4f}) | "
                  f"#208 beta_op=(tm:{g_tm['beta_op'][0]:.2e}, sp:{g_sp['beta_op'][0]:.2e}) | Qexc/D=(tm:{Qexc_tm[0]:+.2e}, sp:{Qexc_sp[0]:+.2e})", flush=True)
        print(f"  [EXP 2C done in {time.time()-t2c:.1f}s | CALIB_OK={calib_ok}]", flush=True)
        results["exp2c_6cube_terminal_exits"] = exp2c
        results["meta"]["exp2_elapsed_s"] = round(time.time() - t0, 2)
        results["meta"]["EXP2_CALIB_OK"] = calib_ok
        save_json()

    print("=" * 118, flush=True)
    print(f"WAVE 72 EXP 2 COMPLETE in {time.time()-t0:.1f}s -> {OUT_JSON}", flush=True)
    print("=" * 118, flush=True)

if __name__ == "__main__":
    main()
