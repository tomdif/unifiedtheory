#!/usr/bin/env python3
"""
wave84_exp4_kp12_addon.py
=========================
60-second apples-to-apples continuation of Wave 83 EXP 4A (`S_4`) to `5x5` SD `S_5 = (1x1, 1x2, L-bent, 2x2, 3D-chair)`
at the EXACT canonical Wave 81-83 pin `KP_ISO_UNIT = 12.0 * sqrt(1 + 0.05^2) = 12.014991`, saving into
`wave84_results.json["exp4_sd5_chair3d"]["canonical_kp12"]` alongside our `kp = 20 * b0` tight-pin table!
"""
import ctypes, json, math, multiprocessing, os, time
from concurrent.futures import ProcessPoolExecutor
import numpy as np

from wave84_exp3_handoff_and_exp4_sd5 import (
    OUT_JSON, N_WORKERS, GRP_NAMES, _w_sd5_chain, solve_sd_hierarchy, save_json
)

ETA = 0.05
KP_ISO_UNIT = 12.0 * math.sqrt(1.0 + ETA * ETA)


def main():
    t0 = time.time()
    with open(OUT_JSON) as f:
        data = json.load(f)
    e4 = data["exp4_sd5_chair3d"]
    e4["tight_pin_note"] = "Primary `points` table uses tight Balaban pin kp = 20.0 * b0; `canonical_kp12` uses exact Wave 81-83 pin KP_ISO_UNIT = 12.0 * sqrt(1 + 0.05^2) * b0."
    canon = {"kp_unit": round(KP_ISO_UNIT, 6), "points": {}, "na_af_differences": {}}

    ctx = multiprocessing.get_context("spawn")
    seed_base = 849000
    with ProcessPoolExecutor(max_workers=N_WORKERS, mp_context=ctx) as pool:
        for b0 in (4.39, 8.00, 20.0):
            for grp in (0, 1):
                b1_est = max(0.5, b0 - (0.68 if grp == 0 else 0.0))
                kp1 = KP_ISO_UNIT * b0
                kp2 = KP_ISO_UNIT * b1_est
                seed_base += 100
                args = [(grp, b0, kp1, kp2, ETA, 40, 28, 2, seed_base + c) for c in range(N_WORKERS)]
                outs = list(pool.map(_w_sd5_chain, args))
                G1 = np.array([o[0] for o in outs]); v1 = np.array([o[1] for o in outs]); lp1 = np.array([o[2] for o in outs])
                G2 = np.array([o[3] for o in outs]); v2 = np.array([o[4] for o in outs]); lp2 = np.array([o[5] for o in outs])
                key = f"{GRP_NAMES[grp]}_b0_{b0:.2f}"
                v1_ana = solve_sd_hierarchy(G1, v1, lp1, b0)
                v2_ana = solve_sd_hierarchy(G2, v2, lp2, b0)
                canon["points"][key] = {"b0": b0, "group": GRP_NAMES[grp], "V1_8c4": v1_ana, "V2_4c4": v2_ana}
                s3 = v1_ana["S3"]; s4 = v1_ana["S4"]; s5 = v1_ana["S5"]
                print(f"  [EXP 4 KP12 V1 {key:13s}] <P>={v1_ana['loop_means'][0]:.5f} | "
                      f"b_IR/b0: S3={s3['b_IR_over_b0'][0]:.4f} -> S4={s4['b_IR_over_b0'][0]:.4f} -> "
                      f"S5={s5['b_IR_over_b0'][0]:.4f}({s5['b_IR_over_b0'][1]:.4f}) | "
                      f"c4={s5['c'][4]:+.4f}({s5['c_se'][4]:.4f}) | cond4={s4['cond_G']:.0f} cond5={s5['cond_G']:.0f}", flush=True)
                s5_2 = v2_ana["S5"]
                print(f"  [EXP 4 KP12 V2 {key:13s}] b_IR/b0: S3={v2_ana['S3']['b_IR_over_b0'][0]:.4f} -> "
                      f"S4={v2_ana['S4']['b_IR_over_b0'][0]:.4f} -> S5={s5_2['b_IR_over_b0'][0]:.4f}({s5_2['b_IR_over_b0'][1]:.4f}) | "
                      f"c4={s5_2['c'][4]:+.4f}({s5_2['c_se'][4]:.4f}) | cond5={s5_2['cond_G']:.0f}", flush=True)
            u1 = canon["points"][f"U1_b0_{b0:.2f}"]
            su = canon["points"][f"SU2_b0_{b0:.2f}"]
            na_d = {}
            for lvl in ("V1_8c4", "V2_4c4"):
                for deg in ("S3", "S4", "S5"):
                    du = u1[lvl][deg]["b_IR"][0] - su[lvl][deg]["b_IR"][0]
                    se = math.hypot(u1[lvl][deg]["b_IR"][1], su[lvl][deg]["b_IR"][1])
                    na_d[f"{lvl}_{deg}"] = [round(du, 5), round(se, 5)]
            canon["na_af_differences"][f"b0_{b0:.2f}"] = na_d

    canon["elapsed_s"] = round(time.time() - t0, 2)
    e4["canonical_kp12"] = canon
    save_json(data)
    print(f"=== EXP 4 CANONICAL KP12 ADD-ON COMPLETE ({canon['elapsed_s']} s) ===", flush=True)


if __name__ == "__main__":
    main()
