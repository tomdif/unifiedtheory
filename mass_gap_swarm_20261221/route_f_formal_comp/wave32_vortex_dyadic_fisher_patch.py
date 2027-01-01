#!/usr/bin/env python3
"""
Surgical 2-minute refinement for Wave 32 C-MC Lab:
  1. Re-run Exp A U(1) & TRUE O(2) with exact (x0=0, x1=0)-centered classical flux init
     (eliminating the lam > r^2/(r^2+1) metastable n=-1 winding slide!).
  2. Extend Exp C Iwasaki (b=0.36..0.76) & DBW2 (b=0.06..0.30) downward + refine Pure Wilson
     & Heat-Kernel peaks so ALL FOUR 4D SU(2) actions have tightly bracketed interior C_V peaks on 6^4!
Merges cleanly into wave32_vortex_dyadic_fisher_results.json.
"""

import ctypes
import json
import math
import os
import time
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path

import numpy as np
import wave32_vortex_dyadic_fisher_lab as lab

DIR = Path("/Users/thomasdifiore/unifiedtheory/mass_gap_swarm_20261221/route_f_formal_comp")
OUT_JSON = DIR / "wave32_vortex_dyadic_fisher_results.json"


def main() -> None:
    t0 = time.time()
    results = json.loads(OUT_JSON.read_text())

    # Quick ST1/ST2 verification on freshly recompiled .so
    e1 = (ctypes.c_double * 4)()
    lab.lib.test_wave32_vortex_exact(ctypes.c_uint64(320001), e1)
    e2 = (ctypes.c_double * 2)()
    lab.lib.test_wave32_rect_and_hk_deriv(ctypes.c_uint64(320002), e2)
    assert max(e1[0], e1[1], e1[2], e1[3]) < 1e-12, f"ST1 fail: {[e1[i] for i in range(4)]}"
    assert e2[0] < 1e-12 and e2[1] < 1e-6, f"ST2 fail: {[e2[i] for i in range(2)]}"
    lab.log(f"Re-verified ST1 max={max(e1):.3e}, ST2 rect={e2[0]:.3e} hk={e2[1]:.3e} -> PASS!")

    with ThreadPoolExecutor(max_workers=12) as pool:
        # 1. Re-run Exp A U(1) & TRUE O(2) with exact (0,0)-centered classical flux init
        lab.log("=== PATCH 1: EXP A U(1) & TRUE O(2) WITH EXACT (0,0)-CENTERED FLUX INIT ===")
        for label, act_id, seed_base in [("U1_Wilson", 2, 3291000), ("TRUE_O2_Wilson", 3, 3292000)]:
            gdata = {}
            for bi, b in enumerate([2.10, 2.30]):
                gdata[f"{b:.2f}"] = {}
                for ri, r in enumerate([2, 3, 4, 6]):
                    rec = lab.run_vortex_point(
                        pool, act_id, r, 6, 6, b, n_knots=9, n_chains=12, n_therm=140, n_meas=280, n_skip=2,
                        base_seed=seed_base + bi * 100000 + ri * 10000,
                    )
                    gdata[f"{b:.2f}"][str(r)] = rec
                    lab.log(f"  [{label:14s}] b={b:.2f} r={r}: dF/(st)={rec['dF_per_area']:.5f} +- {rec['se']:.5f} "
                            f"(Coul={rec['coulomb_pi2_b_over_2r2']:.5f}, ratio={rec['ratio_to_coulomb']:.4f}, "
                            f"minTrivDet={rec['min_triv_det_frac']:.3f})")
            results["exp_a"][label] = gdata
        results["exp_a"]["u1_o2_init_patched_exact_00"] = True
        lab.save_ckpt(results)

        # 2. Extend Exp C downward for Iwasaki & DBW2 + refine Pure Wilson & Heat-Kernel peaks
        lab.log("=== PATCH 2: EXP C BRACKETING TRUE PEAKS FOR IWASAKI, DBW2, WILSON & HK ON 6^4 ===")
        extra_specs = [
            ("Pure_Wilson", 0, [2.20, 2.24, 2.28], 220, 750, 3293000),
            ("Heat_Kernel", 1, [1.86, 1.90, 1.95], 180, 500, 3294000),
            ("Iwasaki",     2, [0.36, 0.44, 0.52, 0.60, 0.68, 0.76], 220, 750, 3295000),
            ("DBW2",        3, [0.06, 0.10, 0.14, 0.18, 0.22, 0.26, 0.30], 220, 750, 3296000),
        ]
        for aname, act_id, bgrid, n_therm, n_meas, sbase in extra_specs:
            pts = list(results["exp_c"]["actions"][aname]["points"])
            existing_bs = {round(p["b"], 4) for p in pts}
            for bi, b in enumerate(bgrid):
                if round(b, 4) in existing_bs:
                    continue
                rec = lab.run_cv_point(
                    pool, act_id, 6, b, n_chains=12, n_therm=n_therm, n_meas=n_meas, n_skip=2,
                    base_seed=sbase + bi * 1000,
                )
                pts.append(rec)
                lab.log(f"  [{aname:11s}] b={b:.2f}: chi_pl={rec['chi_pl']:.4f}+-{rec['chi_pl_se']:.4f} "
                        f"(b^2*chi={rec['b2_chi_pl']:.3f}, C_V={rec['C_V_tot']:.1f}, y1={rec['y1_eff']:.5f}, "
                        f"y1/b={rec['y1_over_b']:.5f}, <P>={rec['plaq_1x1']:.4f})")
            pts.sort(key=lambda p: p["b"])
            summ = lab.summarize_cv_curve(pts)
            # Also track peak of dimensionless scale-invariant b^2 * chi_pl!
            idx_b2 = int(np.argmax([p["b2_chi_pl"] for p in pts]))
            pb2 = pts[idx_b2]
            summ["b_peak_b2chi"] = pb2["b"]
            summ["b2_chi_pl_peak"] = pb2["b2_chi_pl"]
            summ["b2_chi_pl_peak_se"] = pb2["b2_chi_pl_se"]
            summ["b2_chi_excess_above_075"] = pb2["b2_chi_pl"] - 0.75
            summ["y1_over_b_min"] = pb2["y1_over_b"]
            summ["plaq_at_b2chi_peak"] = pb2["plaq_1x1"]
            results["exp_c"]["actions"][aname]["points"] = pts
            results["exp_c"]["actions"][aname]["summary"] = summ
            lab.log(f"  >>> [{aname:11s}] chi_pl PEAK b*={summ['b_peak_parabolic']:.4f} (chi={summ['chi_pl_max']:.4f}) | "
                    f"b^2*chi PEAK at b={pb2['b']:.2f} (<P>={pb2['plaq_1x1']:.4f}): "
                    f"b^2*chi={pb2['b2_chi_pl']:.3f}+-{pb2['b2_chi_pl_se']:.3f} (excess={pb2['b2_chi_pl']-0.75:+.3f}), "
                    f"min(y1/b)={pb2['y1_over_b']:.5f}")
            lab.save_ckpt(results)

    results["patch_elapsed_s"] = round(time.time() - t0, 2)
    lab.save_ckpt(results)
    lab.log(f"PATCH COMPLETE in {results['patch_elapsed_s']:.1f}s -> {OUT_JSON}")


if __name__ == "__main__":
    main()
