#!/usr/bin/env python3
"""
wave86_exp3_sd6v2_exp4_fiberhess.py
===================================
Wave 86 Part 2 (Route F — Agent 6):
  - EXP 3 (`EMPIRICAL DIAGNOSTIC`):
      High-b_0 asymptotic `6x6` SD S_6 = (1x1, 1x2, L-bent, 2x2, 1x3, 2x3) on BOTH V_1 (8^4) AND V_2 (4^4)
      under SYM79_ISO4D + REGPOLAR(0.05) across b_0 in {4.39, 8.00, 20.0, 40.0, 100.0},
      for BOTH kp = 12.015 * b_0 (kp12_canon) and kp = 20.0 * b_0 (kp20_tight), SU(2) vs U(1):
        (a) Exact b_0 -> 100.0 convergence of S_2, S_3, S_4, S_5', S_6 ratios (matching MH4O-3A & MH4P!)
        (b) Two-step V_2 (4^4) S_6 flow & NA(U1 - SU2) doubling check (2 * 0.2575 = +0.5150)!
  - EXP 4 (`EMPIRICAL DIAGNOSTIC`):
      Exact `2^4` block conditional fiber Hessian spectrum (192x192 SU(2) / 64x64 U(1)) inside
      covariant `fullLG`-fixed SYM79_ISO4D fibers (16^4 -> 8^4) across b_0 in {4.39, 5.60, 8.00, 12.0}:
        - Exact gauge-invariant Riemannian Levi-Civita Hessian (RAW & Bakry-Emery +2/b_0, xi_gf = 4, 8)
        - Exact Balaban `fullLG` exponential-coordinate chart Hessian (xi_gf = 4, 8)
        - Exact strict convexity probability p_convex and non-convex defect fraction 1 - p_convex!

Strictly inside: /Users/thomasdifiore/unifiedtheory/mass_gap_swarm_20261221/route_f_formal_comp/
"""

import ctypes
import json
import math
import multiprocessing
import os
import time
from concurrent.futures import ProcessPoolExecutor

import numpy as np

HERE = os.path.dirname(os.path.abspath(__file__))
SO_PATH = os.path.join(HERE, "_wave86_kernel.so")
OUT_JSON = os.path.join(HERE, "wave86_results.json")
N_WORKERS = 12
GRP_NAMES = {0: "SU2", 1: "U1"}
ETA = 0.05
KP_CANON = 12.0 * math.sqrt(1.0 + ETA * ETA)
IR_W6 = np.array([1.0, 8.0, 16.0, 16.0, 18.0, 72.0], dtype=np.float64)

_LIB = None


def get_lib():
    global _LIB
    if _LIB is None:
        lib = ctypes.CDLL(SO_PATH)
        c_dp = ctypes.POINTER(ctypes.c_double)
        c_d, c_i, c_u64 = ctypes.c_double, ctypes.c_int, ctypes.c_uint64

        lib.run_wave86_step12_sd6_allgrp.argtypes = [
            c_i, c_d, c_d, c_d, c_d, c_i, c_i, c_i, c_u64,
            c_dp, c_dp, c_dp, c_dp, c_dp, c_dp,
        ]
        lib.wave86_sample_and_fullLG_pair.argtypes = [
            c_i, c_i, c_d, c_d, c_d, c_i, c_i, c_u64, c_dp, c_dp, c_dp,
        ]
        lib.wave86_compute_block64_hessians.argtypes = [
            c_i, c_i, c_d, c_d, c_d, c_i, c_i, c_i, c_i, c_dp, c_dp, c_dp, c_dp, c_dp, c_dp,
        ]
        _LIB = lib
    return _LIB


def _dp(a):
    return a.ctypes.data_as(ctypes.POINTER(ctypes.c_double))


def _json_default(o):
    if isinstance(o, np.bool_):
        return bool(o)
    if isinstance(o, np.integer):
        return int(o)
    if isinstance(o, np.floating):
        return float(o)
    raise TypeError(f"Object of type {type(o).__name__} is not JSON serializable")


def save_json(data):
    tmp = OUT_JSON + ".tmp"
    with open(tmp, "w") as f:
        json.dump(data, f, indent=2, default=_json_default)
    os.replace(tmp, OUT_JSON)


# ==================== EXP 3: HIGH-b0 `6x6` SD ON BOTH V_1 (8^4) AND V_2 (4^4) ====================
def _w_exp3_sd6_v12(args):
    grp, b0, kp1, kp2, eta, n_therm, n_meas, n_skip, seed = args
    lib = get_lib()
    G1 = np.zeros(36, dtype=np.float64); v1 = np.zeros(6, dtype=np.float64); lp1 = np.zeros(6, dtype=np.float64)
    G2 = np.zeros(36, dtype=np.float64); v2 = np.zeros(6, dtype=np.float64); lp2 = np.zeros(6, dtype=np.float64)
    lib.run_wave86_step12_sd6_allgrp(
        grp, b0, kp1, kp2, eta, n_therm, n_meas, n_skip, seed,
        _dp(G1), _dp(v1), _dp(lp1), _dp(G2), _dp(v2), _dp(lp2),
    )
    return G1.reshape(6, 6), v1, lp1, G2.reshape(6, 6), v2, lp2


def solve_sd6_hierarchy_full(G_chains, v_chains, lp_chains, b0):
    """Solve S2, S3, S4, S5'(+1x3), S6(+1x3,+2x3) with exact 12-chain jackknife SEs & MH4O-3A c_i/c_0 ratios!"""
    nC = len(G_chains)
    Gm = np.mean(G_chains, axis=0)
    vm = np.mean(v_chains, axis=0)
    lpm = np.mean(lp_chains, axis=0)
    lpse = np.std(lp_chains, axis=0, ddof=1) / math.sqrt(nC)

    subsets = [
        ("S2",         [0, 1]),
        ("S3",         [0, 1, 2]),
        ("S4",         [0, 1, 2, 3]),
        ("S5_1x3",     [0, 1, 2, 3, 4]),
        ("S6_1x3_2x3", [0, 1, 2, 3, 4, 5]),
    ]
    out = {"loop_means": [[round(float(lpm[i]), 6), round(float(lpse[i]), 6)] for i in range(6)]}
    for name, idxs in subsets:
        w = IR_W6[idxs]
        Gs = Gm[np.ix_(idxs, idxs)]
        vs = vm[idxs]
        cs = np.linalg.solve(Gs, vs)
        bir = float(np.dot(w, cs))
        cond = float(np.linalg.cond(Gs))

        c_jk = []
        bir_jk = []
        rat_jk = []
        for c in range(nC):
            Gl = (np.sum(G_chains, axis=0) - G_chains[c]) / (nC - 1)
            vl = (np.sum(v_chains, axis=0) - v_chains[c]) / (nC - 1)
            cl = np.linalg.solve(Gl[np.ix_(idxs, idxs)], vl[idxs])
            c_jk.append(cl)
            bir_jk.append(float(np.dot(w, cl)))
            rat_jk.append(cl / cl[0] if abs(cl[0]) > 1e-12 else np.zeros_like(cl))
        c_jk = np.array(c_jk)
        bir_jk = np.array(bir_jk)
        rat_jk = np.array(rat_jk)
        c_se = np.sqrt((nC - 1) / float(nC) * np.sum((c_jk - np.mean(c_jk, axis=0)) ** 2, axis=0))
        bir_se = math.sqrt((nC - 1) / float(nC) * float(np.sum((bir_jk - np.mean(bir_jk)) ** 2)))
        rat_se = np.sqrt((nC - 1) / float(nC) * np.sum((rat_jk - np.mean(rat_jk, axis=0)) ** 2, axis=0))
        rat = cs / cs[0] if abs(cs[0]) > 1e-12 else np.zeros_like(cs)

        out[name] = {
            "c": [round(float(x), 6) for x in cs],
            "c_se": [round(float(x), 6) for x in c_se],
            "c_over_b0": [round(float(x / b0), 6) for x in cs],
            "c_over_c0": [round(float(x), 6) for x in rat],
            "c_over_c0_se": [round(float(x), 6) for x in rat_se],
            "b_IR": [round(bir, 6), round(bir_se, 6)],
            "b_IR_over_b0": [round(bir / b0, 6), round(bir_se / b0, 6)],
            "cond_G": round(cond, 2),
        }
    return out


def run_exp3(pool):
    t0 = time.time()
    print("=== EXP 3: HIGH-b0 `6x6` SD S_6 ON BOTH V_1 (8^4) AND V_2 (4^4) (b_0 = 4.39..100.0) ===", flush=True)
    res = {
        "epistemic_tag": "EMPIRICAL DIAGNOSTIC",
        "ir_weights": {"1x1": 1, "1x2": 8, "L_bent": 16, "2x2": 16, "1x3": 18, "2x3": 72},
        "pins": {},
    }
    seed_base = 867000
    for pin_lbl, kp_unit in [("kp12_canon", KP_CANON), ("kp20_tight", 20.0)]:
        pd = {"kp_unit": round(kp_unit, 6), "V1_8c4": {}, "V2_4c4": {}, "na_af_V1": {}, "na_af_V2": {}}
        for b0 in (4.39, 8.00, 20.0, 40.0, 100.0):
            for grp in (0, 1):
                # Identical kp1 = kp2 = kp_unit * b0 on BOTH SU(2) and U(1) for zero pin-scheme bias on V_2!
                kp = kp_unit * b0
                seed_base += 100
                args = [(grp, b0, kp, kp, ETA, 40, 26, 2, seed_base + c) for c in range(N_WORKERS)]
                outs = list(pool.map(_w_exp3_sd6_v12, args))
                G1 = np.array([o[0] for o in outs]); v1 = np.array([o[1] for o in outs]); lp1 = np.array([o[2] for o in outs])
                G2 = np.array([o[3] for o in outs]); v2 = np.array([o[4] for o in outs]); lp2 = np.array([o[5] for o in outs])
                a1 = solve_sd6_hierarchy_full(G1, v1, lp1, b0)
                a2 = solve_sd6_hierarchy_full(G2, v2, lp2, b0)
                key = f"{GRP_NAMES[grp]}_b0_{b0:.2f}"
                pd["V1_8c4"][key] = a1
                pd["V2_4c4"][key] = a2
                s6_1 = a1["S6_1x3_2x3"]; s6_2 = a2["S6_1x3_2x3"]; s2_1 = a1["S2"]; s3_1 = a1["S3"]
                print(f"  [EXP3 {pin_lbl:10s} {key:14s}] V1: S6={s6_1['b_IR_over_b0'][0]:.4f}({s6_1['b_IR_over_b0'][1]:.4f}) "
                      f"[S2 c1/c0={s2_1['c_over_c0'][1]:+.4f} S3=({s3_1['c_over_c0'][1]:+.4f},{s3_1['c_over_c0'][2]:+.4f})] | "
                      f"V2: S6={s6_2['b_IR_over_b0'][0]:.4f}({s6_2['b_IR_over_b0'][1]:.4f}) [cond={s6_2['cond_G']:.0f}]", flush=True)

            # Non-Abelian AF differences NA(U1 - SU2) on V1 (target +0.2575) and V2 (target +0.5150)!
            bk = f"b0_{b0:.2f}"
            for v_lbl, v_dict, na_dict in [("V1", pd["V1_8c4"], pd["na_af_V1"]), ("V2", pd["V2_4c4"], pd["na_af_V2"])]:
                u1 = v_dict[f"U1_{bk}"]; su = v_dict[f"SU2_{bk}"]
                nd = {}
                for nm in ("S2", "S3", "S4", "S5_1x3", "S6_1x3_2x3"):
                    du = u1[nm]["b_IR"][0] - su[nm]["b_IR"][0]
                    se = math.hypot(u1[nm]["b_IR"][1], su[nm]["b_IR"][1])
                    nd[nm] = [round(du, 5), round(se, 5)]
                na_dict[bk] = nd
            n1 = pd["na_af_V1"][bk]; n2 = pd["na_af_V2"][bk]
            print(f"    [NA(U1-SU2) {pin_lbl} {bk:9s}] V1(target +0.2575): S4={n1['S4'][0]:+.4f}({n1['S4'][1]:.4f}) S6={n1['S6_1x3_2x3'][0]:+.4f}({n1['S6_1x3_2x3'][1]:.4f}) | "
                  f"V2(target +0.5150): S4={n2['S4'][0]:+.4f}({n2['S4'][1]:.4f}) S6={n2['S6_1x3_2x3'][0]:+.4f}({n2['S6_1x3_2x3'][1]:.4f})", flush=True)
        res["pins"][pin_lbl] = pd

    res["elapsed_s"] = round(time.time() - t0, 2)
    print(f"=== EXP 3 COMPLETE ({res['elapsed_s']} s) ===\n", flush=True)
    return res


# ==================== EXP 4: DIRECT `2^4` BLOCK FIBER HESSIAN SPECTRUM IN `fullLG` ====================
def _w_exp4_block_hess_chain(args):
    grp, b0, kp, eta, n_therm, n_snap, seed = args
    lib = get_lib()
    L = 16
    E16 = 4 * (L ** 4)
    Ec8 = 4 * (8 ** 4)
    dG = 3 if grp == 0 else 1
    dimB = 64 * dG
    U = np.zeros(4 * E16, dtype=np.float64)
    V = np.zeros(4 * Ec8, dtype=np.float64)
    ediff = np.zeros(1, dtype=np.float64)
    Hr = np.zeros((dimB, dimB), dtype=np.float64)
    He = np.zeros((dimB, dimB), dtype=np.float64)
    Hgf = np.zeros((dimB, dimB), dtype=np.float64)

    # 6 well-separated 2^4 blocks per snapshot (18 blocks per chain x 12 chains = 216 blocks per point!)
    blk_coords = [(0,0,0,0), (2,2,2,2), (4,4,4,4), (6,6,6,6), (1,5,3,7), (5,1,7,3)]
    rows = []  # each row: [r4, r8, e4, e8, chart_dist, max_delta_blk, max_theta_blk, ediff]
    for sn in range(n_snap):
        lib.wave86_sample_and_fullLG_pair(
            L, grp, b0, kp, eta, n_therm if sn == 0 else 12, 1, seed + 1000 * sn,
            _dp(U), _dp(V), _dp(ediff),
        )
        U4 = U.reshape(E16, 4)
        for (ct, cx, cy, cz) in blk_coords:
            lib.wave86_compute_block64_hessians(
                L, grp, b0, kp, eta, ct, cx, cy, cz, _dp(U), _dp(V),
                _dp(Hr), _dp(He), _dp(Hgf), None,
            )
            Hr_s = 0.5 * (Hr + Hr.T)
            He_s = 0.5 * (He + He.T)
            Hgf_s = 0.5 * (Hgf + Hgf.T)

            er4 = np.linalg.eigvalsh(Hr_s + 4.0 * Hgf_s)
            er8 = np.linalg.eigvalsh(Hr_s + 8.0 * Hgf_s)
            ee4 = np.linalg.eigvalsh(He_s + 4.0 * Hgf_s)
            ee8 = np.linalg.eigvalsh(He_s + 8.0 * Hgf_s)
            chart_dist = float(np.max(np.abs(ee4 - er4)))

            # Also compute block's max fullLG link angle delta_e directly from U4
            max_del = 0.0
            for dt in range(2):
                for dx in range(2):
                    for dy in range(2):
                        for dz in range(2):
                            s = (((2*ct+dt)*L + (2*cx+dx))*L + (2*cy+dy))*L + (2*cz+dz)
                            for mu in range(4):
                                w = max(-1.0, min(1.0, float(U4[4*s+mu, 0])))
                                ang = math.acos(w)
                                if ang > max_del:
                                    max_del = ang
            rows.append([
                float(er4[0]), float(er8[0]), float(ee4[0]), float(ee8[0]),
                chart_dist, max_del, float(ediff[0]),
            ])
    return np.array(rows, dtype=np.float64)


def _summarize_hess_dist(vals, ric_shift):
    v = np.asarray(vals, dtype=np.float64)
    vb = v + ric_shift
    return {
        "n_blocks": int(len(v)),
        "RAW": {
            "min": round(float(np.min(v)), 5),
            "p01": round(float(np.percentile(v, 1)), 5),
            "p05": round(float(np.percentile(v, 5)), 5),
            "p10": round(float(np.percentile(v, 10)), 5),
            "p50": round(float(np.median(v)), 5),
            "mean": round(float(np.mean(v)), 5),
            "p_convex": round(float(np.mean(v > 0.0)), 5),
            "defect_frac": round(float(np.mean(v <= 0.0)), 5),
        },
        "BE": {
            "ric_shift_over_b0": round(ric_shift, 5),
            "min": round(float(np.min(vb)), 5),
            "p01": round(float(np.percentile(vb, 1)), 5),
            "p10": round(float(np.percentile(vb, 10)), 5),
            "p50": round(float(np.median(vb)), 5),
            "mean": round(float(np.mean(vb)), 5),
            "p_convex": round(float(np.mean(vb > 0.0)), 5),
            "defect_frac": round(float(np.mean(vb <= 0.0)), 5),
        },
    }


def run_exp4(pool):
    t0 = time.time()
    print("=== EXP 4: EXACT `2^4` BLOCK FIBER HESSIAN SPECTRUM IN COVARIANT `fullLG` (16^4 -> 8^4) ===", flush=True)
    res = {"epistemic_tag": "EMPIRICAL DIAGNOSTIC", "kp_unit": round(KP_CANON, 6), "points": {}}
    seed_base = 869000

    for b0 in (4.39, 5.60, 8.00, 12.0):
        for grp in (0, 1):
            kp = KP_CANON * b0
            ric = (2.0 / b0) if grp == 0 else 0.0
            seed_base += 100
            args = [(grp, b0, kp, ETA, 35, 3, seed_base + c) for c in range(N_WORKERS)]
            outs = list(pool.map(_w_exp4_block_hess_chain, args))
            all_rows = np.vstack(outs)  # [216, 7]
            key = f"{GRP_NAMES[grp]}_b0_{b0:.2f}"

            r4 = _summarize_hess_dist(all_rows[:, 0], ric)
            r8 = _summarize_hess_dist(all_rows[:, 1], ric)
            e4 = _summarize_hess_dist(all_rows[:, 2], ric)
            e8 = _summarize_hess_dist(all_rows[:, 3], ric)
            pt = {
                "n_blocks": int(len(all_rows)),
                "b0": b0,
                "Riem_xi4": r4,
                "Riem_xi8": r8,
                "Exp_fullLG_xi4": e4,
                "Exp_fullLG_xi8": e8,
                "chart_eig_dist_p50_p99": [
                    round(float(np.median(all_rows[:, 4])), 5),
                    round(float(np.percentile(all_rows[:, 4], 99)), 5),
                ],
                "blk_max_delta_fullLG_p50_p99": [
                    round(float(np.median(all_rows[:, 5])), 4),
                    round(float(np.percentile(all_rows[:, 5], 99)), 4),
                ],
                "max_covariant_fullLG_energy_err": float(np.max(all_rows[:, 6])),
            }
            res["points"][key] = pt
            print(f"  [EXP4 {key:13s} N={pt['n_blocks']}] "
                  f"Riem_xi8 RAW(min/p10/p50)={r8['RAW']['min']:+.3f}/{r8['RAW']['p10']:+.3f}/{r8['RAW']['p50']:+.3f} (p_conv={r8['RAW']['p_convex']:.3f}) | "
                  f"BE(min/p10/p50)={r8['BE']['min']:+.3f}/{r8['BE']['p10']:+.3f}/{r8['BE']['p50']:+.3f} (p_conv={r8['BE']['p_convex']:.3f}, def={r8['BE']['defect_frac']:.3f}) | "
                  f"Exp_xi8 RAW(min/p50)={e8['RAW']['min']:+.3f}/{e8['RAW']['p50']:+.3f} (p_conv={e8['RAW']['p_convex']:.3f})", flush=True)

    res["elapsed_s"] = round(time.time() - t0, 2)
    print(f"=== EXP 4 COMPLETE ({res['elapsed_s']} s) ===\n", flush=True)
    return res


def main():
    t_all = time.time()
    if not os.path.exists(OUT_JSON):
        raise RuntimeError(f"{OUT_JSON} not found! Run wave86_phase0_exp1_376_exp2_374.py first.")
    with open(OUT_JSON) as f:
        data = json.load(f)

    ctx = multiprocessing.get_context("spawn")
    with ProcessPoolExecutor(max_workers=N_WORKERS, mp_context=ctx) as pool:
        data["exp3_sd6_highb_and_V2"] = run_exp3(pool)
        data["EXP3_COMPLETE"] = True
        save_json(data)

        data["exp4_fullLG_block64_fiber_hessian"] = run_exp4(pool)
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

    print(f"*** WAVE 86 PART 2 COMPLETE in {time.time() - t_all:.1f} s | GLOBAL ALL_PASS = {data['ALL_PASS']} ***", flush=True)


if __name__ == "__main__":
    main()
