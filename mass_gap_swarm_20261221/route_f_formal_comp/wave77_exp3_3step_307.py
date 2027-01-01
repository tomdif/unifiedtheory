#!/usr/bin/env python3
"""
wave77_exp3_3step_307.py
========================
Wave 77 EXP 3 (`EMPIRICAL DIAGNOSTIC`) — 3-Step `16^4 -> 8^4 -> 4^4 -> 2^4` `SYM79_ISO4D + REGPOLAR(0.05)` Cascades
Starting RIGHT AT OpenAI `#307`'s Rigorous Thresholds `b_0 = 4.39` (edge non-percolation) & `b_0 = 5.60` (edge summable animals)!

Tracks for `SU(2)`, `TRUE O(2)`, and `U(1)`:
  - Exact effective coupling trajectory `b_0 -> b_1 -> b_2 -> b_3` (via isotropic B4_sym3 SD20 at k=1,2 and 1-param Wilson ray at k=3)
  - Exact step-by-step decrements `b_0 - b_1`, `b_1 - b_2`, `b_2 - b_3` vs `#272` exact 1+2-loop (`0.2575 / 0.268`) & transient (`-0.8290`!)
  - Exact blocked plaquette defect fraction `p_def(pi/2)` at all 4 levels `k = 0, 1, 2, 3`
  - Spatial/temporal anisotropy (`aniso_sd` and `P_sp - P_tm`) at every level!

Merges cleanly into `wave77_results.json`.
Strictly inside: /Users/thomasdifiore/unifiedtheory/mass_gap_swarm_20261221/route_f_formal_comp/
"""

import ctypes
import json
import math
import multiprocessing
import os
import time
from concurrent.futures import ProcessPoolExecutor

for _env in ("OMP_NUM_THREADS", "OPENBLAS_NUM_THREADS", "VECLIB_MAXIMUM_THREADS", "MKL_NUM_THREADS", "NUMEXPR_NUM_THREADS"):
    os.environ[_env] = "1"

import numpy as np

BASE_DIR = "/Users/thomasdifiore/unifiedtheory/mass_gap_swarm_20261221/route_f_formal_comp"
SO_W77   = os.path.join(BASE_DIR, "_wave77_kernel.so")
OUT_JSON = os.path.join(BASE_DIR, "wave77_results.json")

ETA         = 0.05
KP_ISO_UNIT = 12.0 * math.sqrt(1.0 + ETA * ETA)
KAPPA_1LOOP = 11.0 * math.log(2.0) / (3.0 * math.pi * math.pi)  # 0.25751181...
C2_2LOOP    = 17.0 * math.log(2.0) / (3.0 * (math.pi ** 4))     # 0.04032300...

_lib = None
def _dp(a): return a.ctypes.data_as(ctypes.POINTER(ctypes.c_double))

def _get_lib():
    global _lib
    if _lib is None:
        L = ctypes.CDLL(SO_W77)
        dp = ctypes.POINTER(ctypes.c_double)
        L.run_wave77_3step_16_with_defects.argtypes = [
            ctypes.c_int, ctypes.c_double, ctypes.c_double, ctypes.c_double, ctypes.c_double, ctypes.c_double,
            ctypes.c_int, ctypes.c_int, ctypes.c_int, ctypes.c_uint64, dp, dp, dp, dp, dp, dp
        ]
        L.run_wave77_3step_16_with_defects.restype = None
        _lib = L
    return _lib


def solve_b4_sym3_sd(Gm, vm):
    cols_ax8 = [0, 1, 2, 3, 4, 5, 6, 14]
    G8 = Gm[np.ix_(cols_ax8, cols_ax8)]
    b8 = np.linalg.solve(G8 + 1e-12 * np.eye(8), vm[cols_ax8])
    W3 = np.zeros((20, 3), dtype=np.float64)
    W3[[0, 1], 0] = 1.0; W3[[2, 3, 14], 1] = 1.0; W3[[4, 5, 6], 2] = 1.0
    c3 = np.linalg.solve(W3.T @ Gm @ W3 + 1e-12 * np.eye(3), W3.T @ vm)
    oob3 = float(np.linalg.norm(Gm @ (W3 @ c3) - vm) / max(1e-18, np.linalg.norm(vm)))
    w_ray = np.zeros(20); w_ray[0] = 1.0; w_ray[1] = 1.0
    b_wil = float(w_ray @ vm) / max(1e-18, float(w_ray @ Gm @ w_ray))
    return float(c3[0]), float(b8[0] - b8[1]), oob3, b_wil


def worker_3step16_def(args):
    grp, bw, kp1, kp2, kp3, eta, nth, nms, nsk, seed = args
    lib = _get_lib()
    G1 = np.zeros((20, 20), dtype=np.float64); v1 = np.zeros(20, dtype=np.float64)
    G2 = np.zeros((20, 20), dtype=np.float64); v2 = np.zeros(20, dtype=np.float64)
    G3v3 = np.zeros(2, dtype=np.float64); dg = np.zeros(16, dtype=np.float64)
    lib.run_wave77_3step_16_with_defects(grp, bw, kp1, kp2, kp3, eta, nth, nms, nsk, seed,
                                         _dp(G1), _dp(v1), _dp(G2), _dp(v2), _dp(G3v3), _dp(dg))
    return G1, v1, G2, v2, G3v3, dg


def main():
    t0 = time.time()
    print("=" * 118, flush=True)
    print("WAVE 77 EXP 3 — 3-STEP `16^4 -> 8^4 -> 4^4 -> 2^4` `SYM79_ISO4D` CASCADES AT `#307` b_0 = 4.39 & b_0 = 5.60", flush=True)
    print("  EMPIRICAL DIAGNOSTIC (Tracks b_k -> b_{k+1} vs `#272` 1+2-loop, blocked p_def(pi/2), & anisotropy!)", flush=True)
    print("=" * 118, flush=True)

    if os.path.exists(OUT_JSON):
        with open(OUT_JSON) as f: results = json.load(f)
    else:
        results = {"meta": {"wave": 77, "date": "2026-12-26"}}
    def save_json():
        with open(OUT_JSON, "w") as f: json.dump(results, f, indent=2)

    exp3 = {"kappa_1loop": KAPPA_1LOOP, "b0_runs": {}}
    # Self-consistent scale-covariant pin estimates for SU(2) at k=2,3 (matching #272's ~0.65 first step & ~0.27 subsequent step):
    b1_cal = {4.39: 3.74, 5.60: 4.98}
    b2_cal = {4.39: 3.46, 5.60: 4.71}

    mp_ctx = multiprocessing.get_context("spawn")
    with ProcessPoolExecutor(max_workers=12, mp_context=mp_ctx) as pool:
        for bi, b0 in enumerate((4.39, 5.60)):
            tb = time.time()
            bkey = f"b0_{b0:.2f}"
            exp3["b0_runs"][bkey] = {"b0": b0}
            for grp, gn in [(0, "SU2"), (2, "O2"), (1, "U1")]:
                kp1 = KP_ISO_UNIT * b0
                kp2 = KP_ISO_UNIT * (b1_cal[b0] if grp == 0 else b0)
                kp3 = KP_ISO_UNIT * (b2_cal[b0] if grp == 0 else b0)
                nth = 25 if grp < 2 else 40
                jobs = [(grp, b0, kp1, kp2, kp3, ETA, nth, 18, 2, 778000 + bi*400 + grp*40 + c) for c in range(12)]
                outs = list(pool.map(worker_3step16_def, jobs))

                def agg20(iG, iv):
                    Gs = [o[iG] for o in outs]; vs = [o[iv] for o in outs]
                    b3, an, oob, bw = solve_b4_sym3_sd(np.mean(Gs, axis=0), np.mean(vs, axis=0))
                    Gsum = np.sum(Gs, axis=0); vsum = np.sum(vs, axis=0)
                    j3, jw, ja = [], [], []
                    for i in range(12):
                        b3i, ani, _, bwi = solve_b4_sym3_sd((Gsum - Gs[i])/11.0, (vsum - vs[i])/11.0)
                        j3.append(b3i); jw.append(bwi); ja.append(ani)
                    se3 = math.sqrt(11.0/12.0 * float(np.sum((np.array(j3) - np.mean(j3))**2)))
                    sew = math.sqrt(11.0/12.0 * float(np.sum((np.array(jw) - np.mean(jw))**2)))
                    sea = math.sqrt(11.0/12.0 * float(np.sum((np.array(ja) - np.mean(ja))**2)))
                    return {"b_sym3": [b3, se3], "b_wil": [bw, sew], "aniso_sd": [an, sea], "oob3": oob}

                s1 = agg20(0, 1); s2 = agg20(2, 3)
                g3s = np.array([o[4] for o in outs])
                bw3 = float(np.mean(g3s[:, 1]) / max(1e-18, np.mean(g3s[:, 0])))
                jk3 = [float((np.sum(g3s[:, 1]) - g3s[i, 1]) / max(1e-18, np.sum(g3s[:, 0]) - g3s[i, 0])) for i in range(12)]
                se3 = math.sqrt(11.0/12.0 * float(np.sum((np.array(jk3) - np.mean(jk3))**2)))

                dgs = np.array([o[5] for o in outs])  # (12, 16)
                plaq_mean = [float(np.mean(0.5 * (dgs[:, 2*k] + dgs[:, 2*k+1]))) for k in range(4)]
                plaq_aniso = [[float(np.mean(dgs[:, 2*k] - dgs[:, 2*k+1])),
                               float(np.std(dgs[:, 2*k] - dgs[:, 2*k+1], ddof=1)/math.sqrt(12))] for k in range(4)]
                pdef_pi2 = [[float(np.mean(dgs[:, 11+k])), float(np.std(dgs[:, 11+k], ddof=1)/math.sqrt(12))] for k in range(4)]
                min_M = [float(np.mean(dgs[:, 8+k])) for k in range(3)]
                exp3["b0_runs"][bkey][gn] = {
                    "step1_8c4": s1, "step2_4c4": s2, "step3_2c4_b_wil": [bw3, se3],
                    "plaqs_k0123": plaq_mean, "plaq_aniso_k0123": plaq_aniso,
                    "p_def_pi2_k0123": pdef_pi2, "min_M_k123": min_M,
                }

            su, o2, u1 = exp3["b0_runs"][bkey]["SU2"], exp3["b0_runs"][bkey]["O2"], exp3["b0_runs"][bkey]["U1"]
            def rat_b(d_g, d_u, key="b_sym3"):
                a, ea = d_g[key]; c, ec = d_u[key]
                return [b0 * a / c, b0 * math.hypot(ea/c, a*ec/(c*c))]
            b1_su = rat_b(su["step1_8c4"], u1["step1_8c4"])
            b2_su = rat_b(su["step2_4c4"], u1["step2_4c4"])
            b3_su = rat_b(su, u1, key="step3_2c4_b_wil")
            b1_o2 = rat_b(o2["step1_8c4"], u1["step1_8c4"])
            b2_o2 = rat_b(o2["step2_4c4"], u1["step2_4c4"])
            b3_o2 = rat_b(o2, u1, key="step3_2c4_b_wil")
            db01 = [b0 - b1_su[0], b1_su[1]]
            db12 = [b1_su[0] - b2_su[0], math.hypot(b1_su[1], b2_su[1])]
            db23 = [b2_su[0] - b3_su[0], math.hypot(b2_su[1], b3_su[1])]
            # Also 2-loop prediction for step 1->2 at b1_su:
            af_12_pred = KAPPA_1LOOP + C2_2LOOP / max(1.0, b1_su[0])
            z_af_12 = (db12[0] - af_12_pred) / max(1e-12, db12[1])
            exp3["b0_runs"][bkey]["summary"] = {
                "SU2_b_norm_k0123": [b0, b1_su, b2_su, b3_su],
                "O2_b_norm_k0123":  [b0, b1_o2, b2_o2, b3_o2],
                "SU2_decrements_01_12_23": [db01, db12, db23],
                "af_1plus2loop_pred_step12": af_12_pred,
                "z_step12_vs_af": z_af_12,
                "elapsed_s": round(time.time() - tb, 1),
            }
            ps = su["plaqs_k0123"]; ds = [x[0] for x in su["p_def_pi2_k0123"]]
            do = [x[0] for x in o2["p_def_pi2_k0123"]]
            print(f"  [EXP3 b0={b0:.2f} ({time.time()-tb:.1f}s)]", flush=True)
            print(f"    SU2 b_norm: {b0:.2f} -> {b1_su[0]:.4f}({b1_su[1]:.4f}) -> {b2_su[0]:.4f}({b2_su[1]:.4f}) -> {b3_su[0]:.4f}({b3_su[1]:.4f})", flush=True)
            print(f"    SU2 drops : d01={db01[0]:+.4f}({db01[1]:.4f}) | d12={db12[0]:+.4f}({db12[1]:.4f}) [vs #272 1+2L={af_12_pred:.4f}, {z_af_12:+.2f}sig] | d23={db23[0]:+.4f}({db23[1]:.4f})", flush=True)
            print(f"    O2  b_norm: {b0:.2f} -> {b1_o2[0]:.4f}({b1_o2[1]:.4f}) -> {b2_o2[0]:.4f}({b2_o2[1]:.4f}) -> {b3_o2[0]:.4f}({b3_o2[1]:.4f})", flush=True)
            print(f"    SU2 p_def(pi/2) k=0..3: ({ds[0]:.5f}, {ds[1]:.5f}, {ds[2]:.5f}, {ds[3]:.5f}) vs O2 ({do[0]:.5f}, {do[1]:.5f}, {do[2]:.5f}, {do[3]:.5f})", flush=True)
            print(f"    SU2 aniso_sd(k1/k2)=({su['step1_8c4']['aniso_sd'][0]:+.4f}/{su['step2_4c4']['aniso_sd'][0]:+.4f}) | <P>=({ps[0]:.4f}->{ps[1]:.4f}->{ps[2]:.4f}->{ps[3]:.4f})", flush=True)
            results["exp3_307_3step_cascades"] = exp3
            save_json()

    results["EXP3_COMPLETE"] = True
    save_json()
    print(f"\n[WAVE 77 EXP 3 COMPLETE in {time.time()-t0:.1f}s]", flush=True)


if __name__ == "__main__":
    main()
