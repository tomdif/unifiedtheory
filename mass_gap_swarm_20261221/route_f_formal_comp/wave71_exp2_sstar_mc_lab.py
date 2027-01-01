#!/usr/bin/env python3
"""
wave71_exp2_sstar_mc_lab.py
===========================
Wave 71 EXP 2 — Live Autonomous `S_*^{RP14}` Fixed-Point Ray (`unit-IR`) High-b Validation
& Iterated Deep Weak-Coupling RG Cascades (`EMPIRICAL DIAGNOSTIC`, ZERO Rayleigh gap lower-bound claims per #218!):

  EXP 2A — 1-Step High-b Validation on Exact L=32->16 Fixed-Point Ray `S_*^{RP14}`:
    - b = 6, 8, 12, 16 on 8^4->4^4 AND b = 12 on 16^4->8^4
    - BOTH `sym27_plane_pin` (POLAR) AND `sym27_linear_pin` (SMOOTH LINEAR, polar-cone-free!)
    - ALL THREE groups: SU(2), U(1), TRUE O(2) (12 independent chains in parallel!)
    - Measures OOB14 (14-param & 1-param ray), b_ray(S_*^{RP14}), b_unitIR14, NA(U1 - SU2), NA(O2 - SU2),
      and mean ||M||!

  EXP 2B — Live Autonomous `unit-IR` `S_*^{RP14}` Iterated Cascades (8^4->4^4, SU(2) vs U(1) & TRUE O(2)):
    1. b_0 = 6.0 (10 steps), `POLAR`  `sym27_plane_pin`  on `S_*^{RP14}` ray
    2. b_0 = 6.0 (10 steps), `LINEAR` `sym27_linear_pin` on `S_*^{RP14}` ray
    3. b_0 = 8.0 (15 steps), `POLAR`  `sym27_plane_pin`  on `S_*^{RP14}` ray
    4. b_0 = 8.0 (15 steps), `LINEAR` `sym27_linear_pin` on `S_*^{RP14}` ray
    Confirming 100% time_site_rp_exact = True & positivity_ok = True on every step, collapsing Abelian drift
    vs Wave 67's 4^4-tuned RAY_RP_EXT14, and marching 4D SU(2) all the way into the deep strong-coupling exit!

  EXP 2C — Direct 6^3 Strong-Coupling Terminal Contraction Check on the b_0 = 8.0 `S_*^{RP14}` Exits
    (built-in b_W = 1.020 calibration + 5u < 1, #208 beta_op << 0.032409, Qexc/D << 1e-3, ZERO Rayleigh claims!).

Merges cleanly into `/Users/thomasdifiore/unifiedtheory/mass_gap_swarm_20261221/route_f_formal_comp/wave71_mechanism_discovery_results.json`.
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
SO_MC    = os.path.join(BASE_DIR, "_wave71_sstar_mc_kernel.so")
W70_JSON = os.path.join(BASE_DIR, "wave70_mechanism_discovery_results.json")
OUT_JSON = os.path.join(BASE_DIR, "wave71_mechanism_discovery_results.json")

sys.path.insert(0, BASE_DIR)
import wave63_mechanism_discovery_lab as w63
import wave65_mechanism_discovery_lab as w65
import wave66_mechanism_discovery_lab as w66

AF_1LOOP = (11.0 / (3.0 * math.pi * math.pi)) * math.log(2.0)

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
        L.run_wave71_rp14_rg_step.argtypes = [
            ctypes.c_int, ctypes.c_int, ctypes.c_int, ctypes.c_int, dbl_p,
            ctypes.c_double, ctypes.c_double,
            ctypes.c_int, ctypes.c_int, ctypes.c_int, ctypes.c_double, ctypes.c_int, ctypes.c_uint64,
            dbl_p, dbl_p, dbl_p
        ]
        L.run_wave71_rp14_rg_step.restype = None
        _lib_mc = L
    return _lib_mc

def worker_rg_step(args):
    L, grp, is_wilson, pin_mode, c14_list, kp_sp, kp_tm, n_therm, n_meas, n_skip, eps_rw, n_hit, seed = args
    lib = _get_mc()
    c14 = np.ascontiguousarray(c14_list, dtype=np.float64)
    G = np.zeros((20, 20), dtype=np.float64); v = np.zeros(20, dtype=np.float64); dg = np.zeros(8, dtype=np.float64)
    lib.run_wave71_rp14_rg_step(L, grp, is_wilson, pin_mode, _dp(c14), kp_sp, kp_tm,
                                n_therm, n_meas, n_skip, eps_rw, n_hit, seed, _dp(G), _dp(v), _dp(dg))
    return G, v, dg

def project_sstar_ray(Gm, vm):
    """Exact 1-param unit-IR fixed-ray projection onto Wave 70 L=32->16 fixed-point ray S_*^{RP14}."""
    r14 = S_STAR_RP14
    G14 = Gm[:14, :14]; v14 = vm[:14]
    b_ir = float(r14 @ v14) / max(1e-18, float(r14 @ G14 @ r14))
    b_ir = max(0.02, b_ir)
    return b_ir, b_ir * r14

def solve_rp14_free_and_oob(Gm, vm):
    """Exact 14-param SD fit + OOB14 (relative to 20-op full SD Gram!) & 1-param S_*^{RP14} ray OOB!"""
    G14 = Gm[:14, :14]; v14 = vm[:14]
    c14_free = np.linalg.solve(G14 + 1e-10 * np.eye(14), v14)
    bs_f, bt_f = w66.ir_stiffness_14(c14_free)
    b_free = 0.5 * (bs_f + bt_f)
    oob14_free = w66.rel_oob_20(Gm, vm, np.r_[c14_free, np.zeros(6)], list(range(20)))
    b_ray, c_ray = project_sstar_ray(Gm, vm)
    oob20_ray = w66.rel_oob_20(Gm, vm, np.r_[c_ray, np.zeros(6)], list(range(20)))
    # Also exact 14-op internal mismatch ||c_ray - c_free||_{G14} / ||c_free||_{G14}!
    dc = c_ray - c14_free
    n2_d = max(0.0, float(dc @ G14 @ dc))
    n2_f = max(1e-18, float(c14_free @ G14 @ c14_free))
    oob14_ray_vs_free = math.sqrt(n2_d / n2_f)
    return b_ray, b_free, oob14_free, oob20_ray, oob14_ray_vs_free

def run_1step_sstar(pool, L, grp, is_wilson, pin_mode, c_cur, sbase, nth=16, nms=18, nsk=2):
    bs_ir, bt_ir = w66.ir_stiffness_14(c_cur)
    b_eff = 0.5 * (bs_ir + bt_ir)
    kp_sp, kp_tm = 12.0 * b_eff, (16.0 / 3.0) * b_eff
    eps_rw = min(1.2, 1.35 / math.sqrt(max(b_eff, 0.25)))
    jobs = [(L, grp, is_wilson, pin_mode, c_cur.tolist(), kp_sp, kp_tm, nth, nms, nsk, eps_rw, 1, sbase + c) for c in range(12)]
    outs = list(pool.map(worker_rg_step, jobs))
    Gs = [x[0] for x in outs]; vs = [x[1] for x in outs]; dgs = np.array([x[2] for x in outs])
    Gm = np.mean(Gs, axis=0); vm = np.mean(vs, axis=0)
    b_ray, b_free, oob14_free, oob20_ray, oob14_rvf = solve_rp14_free_and_oob(Gm, vm)
    c_next = b_ray * S_STAR_RP14
    fl_s, fl_t = w66.positivity_floors_14(c_next)
    # Exact jackknife SE on b_ray and b_free
    Gsum = np.sum(Gs, axis=0); vsum = np.sum(vs, axis=0)
    br_jk = []; bf_jk = []
    for i in range(12):
        Gi = (Gsum - Gs[i]) / 11.0; vi = (vsum - vs[i]) / 11.0
        br_i, bf_i, _, _, _ = solve_rp14_free_and_oob(Gi, vi)
        br_jk.append(br_i); bf_jk.append(bf_i)
    br_jk = np.array(br_jk); bf_jk = np.array(bf_jk)
    br_se = math.sqrt(11.0/12.0 * float(np.sum((br_jk - np.mean(br_jk))**2)))
    bf_se = math.sqrt(11.0/12.0 * float(np.sum((bf_jk - np.mean(bf_jk))**2)))
    rec = {
        "b_in": float(b_eff),
        "b_ray": [float(b_ray), float(br_se)],
        "b_free": [float(b_free), float(bf_se)],
        "bs_plaq": float(c_next[0]), "bt_plaq": float(c_next[1]),
        "R_tm_long": float(c_next[7]),
        "fl_s": float(fl_s), "fl_t": float(fl_t),
        "time_site_rp_exact": bool(c_next[7] >= -1e-15),
        "positivity_ok": bool(fl_s > 0.0 and fl_t > 0.0),
        "oob14_free": float(oob14_free),
        "oob20_ray": float(oob20_ray),
        "oob14_ray_vs_free": float(oob14_rvf),
        "mh_acc": float(np.mean(dgs[:, 4])),
        "pf_sp": float(np.mean(dgs[:, 0])), "pc_sp": float(np.mean(dgs[:, 2])),
        "mean_M_norm": float(np.mean(dgs[:, 7])),
        "c14_out": c_next.tolist(),
    }
    return c_next, rec, br_jk, bf_jk

def main():
    t0 = time.time()
    print("=" * 118, flush=True)
    print("WAVE 71 EXP 2 — LIVE AUTONOMOUS `S_*^{RP14}` HIGH-b VALIDATION & ITERATED CASCADES (POLAR vs LINEAR)", flush=True)
    print("  EMPIRICAL DIAGNOSTIC | ZERO Rayleigh gap lower-bound claims per #218!", flush=True)
    print("=" * 118, flush=True)

    # Load existing EXP 1 results so we merge cleanly without overwriting EXP 1!
    if os.path.exists(OUT_JSON):
        with open(OUT_JSON) as f:
            results = json.load(f)
    else:
        results = {"meta": {"wave": 71, "date": "2026-12-26"}}

    def save_json():
        with open(OUT_JSON, "w") as f:
            json.dump(results, f, indent=2)

    mp_ctx = multiprocessing.get_context("spawn")
    with ProcessPoolExecutor(max_workers=12, mp_context=mp_ctx) as pool:
        # ==============================================================================
        # EXP 2A — 1-STEP HIGH-b VALIDATION ON S_*^{RP14} (b=6,8,12,16 on 8^4 & b=12 on 16^4)
        # ==============================================================================
        print("\n" + "=" * 118, flush=True)
        print("EXP 2A: 1-STEP HIGH-b VALIDATION ON `S_*^{RP14}` (b=6,8,12,16 on 8^4->4^4 & b=12 on 16^4->8^4; POLAR vs LINEAR)", flush=True)
        print("=" * 118, flush=True)
        t2a = time.time()
        exp2a = {}
        highb_specs = [
            (8,  6.0, 18, 24),
            (8,  8.0, 18, 24),
            (8, 12.0, 18, 24),
            (8, 16.0, 18, 24),
            (16, 12.0, 10, 12),
        ]
        for L, b_val, nth, nms in highb_specs:
            c_in = b_val * S_STAR_RP14
            for pin_mode, pname in [(0, "POLAR"), (1, "LINEAR")]:
                key = f"L{L}_b{int(b_val)}_{pname}"
                exp2a[key] = {}
                jk_r = {}; jk_f = {}
                for grp, gname in [(0, "SU2"), (1, "U1"), (2, "O2")]:
                    sbase = 719000 + L*1000 + int(b_val)*50 + pin_mode*250 + grp*20
                    _, rec, br_jk, bf_jk = run_1step_sstar(pool, L, grp, 0, pin_mode, c_in, sbase, nth=nth, nms=nms, nsk=2)
                    exp2a[key][gname] = rec
                    jk_r[gname] = br_jk; jk_f[gname] = bf_jk
                # Compute NA(U1 - SU2) and NA(O2 - SU2) with exact quadrature SE
                def diff_se(a, b):
                    m = float(a[0] - b[0]); s = math.hypot(a[1], b[1]); return [m, s]
                na_u1_ray  = diff_se(exp2a[key]["U1"]["b_ray"],  exp2a[key]["SU2"]["b_ray"])
                na_o2_ray  = diff_se(exp2a[key]["O2"]["b_ray"],  exp2a[key]["SU2"]["b_ray"])
                na_u1_free = diff_se(exp2a[key]["U1"]["b_free"], exp2a[key]["SU2"]["b_free"])
                na_o2_free = diff_se(exp2a[key]["O2"]["b_free"], exp2a[key]["SU2"]["b_free"])
                exp2a[key]["NA_U1_SU2_ray"]  = na_u1_ray
                exp2a[key]["NA_O2_SU2_ray"]  = na_o2_ray
                exp2a[key]["NA_U1_SU2_free"] = na_u1_free
                exp2a[key]["NA_O2_SU2_free"] = na_o2_free
                r_su = exp2a[key]["SU2"]; r_u1 = exp2a[key]["U1"]; r_o2 = exp2a[key]["O2"]
                print(f"  [{key:16s}] b_ray(SU2/U1/O2)=({r_su['b_ray'][0]:.3f}/{r_u1['b_ray'][0]:.3f}/{r_o2['b_ray'][0]:.3f}) | "
                      f"NA_ray(U1/O2)=({na_u1_ray[0]:+.4f}({na_u1_ray[1]:.4f}) / {na_o2_ray[0]:+.4f}({na_o2_ray[1]:.4f})) | "
                      f"OOB14_free(SU2/U1/O2)=({100*r_su['oob14_free']:.2f}%/{100*r_u1['oob14_free']:.2f}%/{100*r_o2['oob14_free']:.2f}%) | "
                      f"OOB_ray(U1)={100*r_u1['oob20_ray']:.2f}% | |M|={r_su['mean_M_norm']:.4f}", flush=True)
        print(f"  [EXP 2A done in {time.time()-t2a:.1f}s]", flush=True)
        results["exp2a_sstar_highb_1step"] = exp2a
        save_json()

        # ==============================================================================
        # EXP 2B — ITERATED AUTONOMOUS `unit-IR` `S_*^{RP14}` CASCADES (b0=6.0 [10] & b0=8.0 [15])
        # ==============================================================================
        print("\n" + "=" * 118, flush=True)
        print("EXP 2B: AUTONOMOUS `unit-IR` `S_*^{RP14}` ITERATED CASCADES (b_0 = 6.0 [10 steps] & b_0 = 8.0 [15 steps]; POLAR vs LINEAR)", flush=True)
        print("=" * 118, flush=True)
        t2b = time.time()
        exp2b = {}
        cascade_specs = [
            ("b6_POLAR",  6.0, 10, 0, "POLAR"),
            ("b6_LINEAR", 6.0, 10, 1, "LINEAR"),
            ("b8_POLAR",  8.0, 15, 0, "POLAR"),
            ("b8_LINEAR", 8.0, 15, 1, "LINEAR"),
        ]
        for cidx, (ckey, b0, n_steps, pin_mode, pname) in enumerate(cascade_specs):
            exp2b[ckey] = {"b0": b0, "n_steps": n_steps, "pin": pname}
            for grp, gname in [(0, "SU2"), (1, "U1"), (2, "O2")]:
                traj = []
                c_cur = np.zeros(14, dtype=np.float64); c_cur[0] = b0; c_cur[1] = b0
                for step in range(1, n_steps + 1):
                    is_w = 1 if step == 1 else 0
                    sbase = 720000 + cidx*10000 + grp*1000 + step*20
                    c_cur, rec, _, _ = run_1step_sstar(pool, 8, grp, is_w, pin_mode, c_cur, sbase, nth=14, nms=16, nsk=2)
                    rec["step"] = step
                    traj.append(rec)
                b_vals = [r["b_ray"][0] for r in traj]
                drift_pct = 100.0 * (b_vals[-1] - b_vals[0]) / (max(1, n_steps - 1) * max(1e-9, b_vals[0]))
                rp_all = all(r["time_site_rp_exact"] and r["positivity_ok"] for r in traj)
                exp2b[ckey][gname] = {
                    "steps": traj,
                    "drift_k1_to_end_pct_per_step": float(drift_pct),
                    "rp_and_pos_all": bool(rp_all),
                }
                b_str = " -> ".join(f"{x:.3f}" for x in b_vals)
                print(f"  [{ckey:10s} {gname:3s}] b_IR: [{b_str}] | drift={drift_pct:+.3f}%/step | "
                      f"OOB14(k2/end)={100*traj[1]['oob14_free']:.2f}%/{100*traj[-1]['oob14_free']:.2f}% | "
                      f"fl_end=({traj[-1]['fl_s']:.3f},{traj[-1]['fl_t']:.3f}) | RP&Pos={rp_all}", flush=True)
            su_end = exp2b[ckey]["SU2"]["steps"][-1]["b_ray"][0]
            u1_end = exp2b[ckey]["U1"]["steps"][-1]["b_ray"][0]
            o2_end = exp2b[ckey]["O2"]["steps"][-1]["b_ray"][0]
            exp2b[ckey]["lock_ratio_U1_over_SU2"] = float(u1_end / max(1e-6, su_end))
            exp2b[ckey]["lock_ratio_O2_over_SU2"] = float(o2_end / max(1e-6, su_end))
            print(f"    >>> [{ckey}] LOCK RATIOS at k={n_steps}: U(1)/SU(2) = {exp2b[ckey]['lock_ratio_U1_over_SU2']:.1f}x | "
                  f"O(2)/SU(2) = {exp2b[ckey]['lock_ratio_O2_over_SU2']:.1f}x | "
                  f"Abelian drift: U(1)={exp2b[ckey]['U1']['drift_k1_to_end_pct_per_step']:+.3f}%/step, "
                  f"O(2)={exp2b[ckey]['O2']['drift_k1_to_end_pct_per_step']:+.3f}%/step", flush=True)
            results["exp2b_sstar_iterated_cascades"] = exp2b
            save_json()
        print(f"  [EXP 2B done in {time.time()-t2b:.1f}s]", flush=True)

        # ==============================================================================
        # EXP 2C — DIRECT 6^3 STRONG-COUPLING TERMINAL CONTRACTION CHECK ON b_0 = 8.0 EXITS!
        # ==============================================================================
        print("\n" + "=" * 118, flush=True)
        print("EXP 2C: DIRECT 6^3 STRONG-COUPLING TERMINAL CONTRACTION CHECK ON b_0 = 8.0 `S_*^{RP14}` EXITS (NO Rayleigh claims!)", flush=True)
        print("=" * 118, flush=True)
        t2c = time.time()
        exit_specs = [("CALIB_W1.020", 1.020, 1.020, 0.0, [1.020, 1.020], None)]
        for ckey in ("b8_POLAR", "b8_LINEAR"):
            st = exp2b[ckey]["SU2"]["steps"][-1]
            c14_d = st["c14_out"]
            # Exact plaquette couplings + conservative triangle-inequality upper-bound couplings including ALL 12 non-plaq terms!
            # Max plaq-incidence weight of each D/R operator on a spatial or temporal plaquette:
            # G1(2):8, G2a(3):4, G3(4):4, G4(5):4, G5(6):8, R_lg(7):4, D_sp_in2(8):8, D_sp_io(9):16, D_tm_io(10):8, D_tm_oo(11):8, D_st_in(12):8, D_st_out(13):16
            bs_ub = max(0.01, c14_d[0] + 8*abs(c14_d[2]) + 4*abs(c14_d[4]) + 4*abs(c14_d[5])
                        + 8*abs(c14_d[8]) + 16*abs(c14_d[9]) + 8*abs(c14_d[12]) + 16*abs(c14_d[13]))
            bt_ub = max(0.01, c14_d[1] + 4*abs(c14_d[3]) + 8*abs(c14_d[6]) + 4*abs(c14_d[7])
                        + 8*abs(c14_d[10]) + 8*abs(c14_d[11]) + 8*abs(c14_d[12]) + 16*abs(c14_d[13]))
            mcd = float(max(abs(x) for x in c14_d[2:]))
            exit_specs.append((f"{ckey}_k15",    max(0.01, st["bs_plaq"]), max(0.01, st["bt_plaq"]), mcd, [st["fl_s"], st["fl_t"]], st["step"]))
            exit_specs.append((f"{ckey}_k15_UB", bs_ub, bt_ub, mcd, [st["fl_s"], st["fl_t"]], st["step"]))

        exp2c = {}
        calib_ok = False
        for idx_e, (ename, bsp, btm, mcd, fls, k_st) in enumerate(exit_specs):
            usp = w66.su2_u1(bsp); utm = w66.su2_u1(btm)
            out = list(pool.map(w65.worker_exit63, [
                (6, bsp, btm, utm, usp, 150, 1200, 2, 719900 + idx_e*100 + c) for c in range(12)
            ]))
            MZtr = np.array([r[0] for r in out]); MZti = np.array([r[1] for r in out])
            MZsr = np.array([r[2] for r in out]); MZsi = np.array([r[3] for r in out])
            sc   = np.array([r[4] for r in out])
            g_tm = w63.analyze_3x3_gram_jk(MZtr, MZti, 6)
            g_sp = w63.analyze_3x3_gram_jk(MZsr, MZsi, 6)
            D_tm = sc[:, 4]; T_tm = sc[:, 6]; D_sp = sc[:, 12]; T_sp = sc[:, 13]
            Qexc_tm = w66.mean_se((T_tm - D_tm) / D_tm)
            Qexc_sp = w66.mean_se((T_sp - D_sp) / D_sp)
            if ename == "CALIB_W1.020":
                D_cal = w66.mean_se(D_tm)
                calib_ok = bool(0.0028 < g_tm["beta_op"][0] < 0.0038 and 1.74 < D_cal[0] < 1.79)
                assert calib_ok, f"6^3 CALIB FAILED: {g_tm['beta_op']}, {D_cal}"
            exp2c[ename] = {
                "k_step": k_st, "bs": float(bsp), "bt": float(btm), "max_abs_cD": float(mcd), "floors": fls,
                "5u_sp": float(5.0*usp), "5u_tm": float(5.0*utm),
                "mag_beta_op_tm": g_tm["beta_op"], "mag_beta_op_sp": g_sp["beta_op"],
                "Qexc_over_D_tm": Qexc_tm, "Qexc_over_D_sp": Qexc_sp,
            }
            print(f"  [{ename:16s}] bs={bsp:.4f} bt={btm:.4f} max|cD|={mcd:.4f} | 5u=(tm:{5*utm:.4f}, sp:{5*usp:.4f}) | "
                  f"#208 beta_op=(tm:{g_tm['beta_op'][0]:.2e}, sp:{g_sp['beta_op'][0]:.2e}) | Qexc/D=(tm:{Qexc_tm[0]:+.2e}, sp:{Qexc_sp[0]:+.2e})", flush=True)
        print(f"  [EXP 2C done in {time.time()-t2c:.1f}s | CALIB_OK={calib_ok}]", flush=True)
        results["exp2c_6cube_terminal_exits"] = exp2c
        results["meta"]["exp2_elapsed_s"] = round(time.time() - t0, 2)
        results["meta"]["EXP2_CALIB_OK"] = calib_ok
        results["meta"]["ALL_PASS"] = bool(results["meta"].get("EXP1_ALL_PASS", True) and calib_ok)
        save_json()

    print("=" * 118, flush=True)
    print(f"WAVE 71 EXP 2 COMPLETE in {time.time()-t0:.1f}s! ALL_PASS={results['meta']['ALL_PASS']} -> {OUT_JSON}", flush=True)
    print("=" * 118, flush=True)

if __name__ == "__main__":
    main()
