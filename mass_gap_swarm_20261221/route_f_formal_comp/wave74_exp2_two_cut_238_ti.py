#!/usr/bin/env python3
"""
wave74_exp2_two_cut_238_ti.py
=============================
Wave 74 EXP 2 — `EMPIRICAL DIAGNOSTIC` (Feeding Route C `MH3W`!):
Exact Physical `#238` Two-Cut Free-Energy Profile:
  Delta F_b(n) = log Z_b(4n; (6n)^3) - (1/2) log Z_b(8n; (6n)^3)
via Exact Thermodynamic Integration (ZERO sign problem, CRN-coupled exact heat-bath!):
  d/db Delta F_b(n) = 6 * (4n) * (6n)^3 * ( <P>_{4n x (6n)^3} - <P>_{8n x (6n)^3} ),   Delta F_0(n) = 0.

Runs BOTH:
  - Stride n = 1 (`4x6^3` vs `8x6^3`, 6*V_1 = 5,184): dense 22-point grid b in [0, 2.50] across SU(2), U(1), TRUE O(2)
  - Stride n = 2 (`8x12^3` vs `16x12^3`, 6*V_1 = 82,944): dense 16-point grid b in [0, 2.50] across SU(2), U(1), TRUE O(2)

Pinpoints the exact physical threshold b_{#238}^{phys}(n) where Delta F_b(n) crosses log(1.01030) = 0.0102473!
Merges cleanly into `wave74_results.json`.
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
SO_W74M  = os.path.join(BASE_DIR, "_wave74_mc_suite_kernel.so")
OUT_JSON = os.path.join(BASE_DIR, "wave74_results.json")

TARGET_238_R2 = math.log(1.01030)  # 0.010247335...
TARGET_238_R1 = math.log(1.01020)  # 0.010148341...

_lib_m = None
def _dp(a): return a.ctypes.data_as(ctypes.POINTER(ctypes.c_double))

def _get_m():
    global _lib_m
    if _lib_m is None:
        L = ctypes.CDLL(SO_W74M)
        dp = ctypes.POINTER(ctypes.c_double)
        L.run_wave74_coupled_2cut_ti.argtypes = [
            ctypes.c_int, ctypes.c_int, ctypes.c_int, ctypes.c_double,
            ctypes.c_int, ctypes.c_int, ctypes.c_int, ctypes.c_uint64, dp
        ]
        L.run_wave74_coupled_2cut_ti.restype = None
        _lib_m = L
    return _lib_m

def worker_coupled_ti(args):
    Nt_s, Ls, grp, bv, nth, nms, nsk, seed = args
    if bv <= 1e-12:
        return np.array([0.0, 0.0, 0.0, 0.0, 0.0, 1.0], dtype=np.float64)
    lib = _get_m()
    out = np.zeros(6, dtype=np.float64)
    lib.run_wave74_coupled_2cut_ti(Nt_s, Ls, grp, bv, nth, nms, nsk, seed, _dp(out))
    return out

def exact_free_maxwell_deltaF_osc(n_sc):
    """Exact 2-polarization non-zero-momentum free-Maxwell oscillator contribution to log Z(4n) - 0.5 log Z(8n)!"""
    Ls = 6 * n_sc; Nt_s = 4 * n_sc
    tot = 0.0
    for qx in range(Ls):
        s2x = math.sin(math.pi * qx / Ls)**2
        for qy in range(Ls):
            s2y = math.sin(math.pi * qy / Ls)**2
            for qz in range(Ls):
                if qx == 0 and qy == 0 and qz == 0:
                    continue
                s2z = math.sin(math.pi * qz / Ls)**2
                w = 2.0 * math.asinh(math.sqrt(s2x + s2y + s2z))
                e = math.exp(-Nt_s * w)
                tot += math.log((1.0 + e) / (1.0 - e))
    # Plus exact 3-toron weak-coupling leading log term: 3 * (1/4) log(2) = 0.51986!
    toron_asymp = 0.75 * math.log(2.0)
    return {"osc_2pol": float(tot), "toron_asymp": float(toron_asymp), "total_asymp": float(tot + toron_asymp)}

def integrate_curve_with_se(b_grid, dF_chains):
    """
    Exact cumulative trapezoidal integration of dF_chains [n_b, 12] along b_grid [n_b]
    with exact independent-chain error propagation across the 12 chains!
    """
    nb, nc = dF_chains.shape
    F_chains = np.zeros((nb, nc), dtype=np.float64)
    for i in range(1, nb):
        db = b_grid[i] - b_grid[i - 1]
        F_chains[i] = F_chains[i - 1] + 0.5 * db * (dF_chains[i - 1] + dF_chains[i])
    F_mean = np.mean(F_chains, axis=1)
    F_se   = np.std(F_chains, axis=1, ddof=1) / math.sqrt(nc)
    dF_mean = np.mean(dF_chains, axis=1)
    dF_se   = np.std(dF_chains, axis=1, ddof=1) / math.sqrt(nc)
    return F_mean, F_se, dF_mean, dF_se

def find_crossing_with_se(b_grid, F_mean, F_se, target):
    """Locate first crossing where F_mean(b) crosses `target`, with conservative +/- 1sigma bracket!"""
    cross_m = None
    for i in range(len(b_grid) - 1):
        if F_mean[i] <= target < F_mean[i + 1]:
            frac = (target - F_mean[i]) / max(1e-18, F_mean[i + 1] - F_mean[i])
            cross_m = float(b_grid[i] + frac * (b_grid[i + 1] - b_grid[i]))
            break
    # Conservative 1sigma lower/upper curves
    F_hi = F_mean + F_se
    F_lo = F_mean - F_se
    c_lo = None; c_hi = None
    for i in range(len(b_grid) - 1):
        if c_lo is None and F_hi[i] <= target < F_hi[i + 1]:
            c_lo = float(b_grid[i] + (target - F_hi[i]) / max(1e-18, F_hi[i + 1] - F_hi[i]) * (b_grid[i + 1] - b_grid[i]))
        if c_hi is None and F_lo[i] <= target < F_lo[i + 1]:
            c_hi = float(b_grid[i] + (target - F_lo[i]) / max(1e-18, F_lo[i + 1] - F_lo[i]) * (b_grid[i + 1] - b_grid[i]))
    return {"b_cross": cross_m, "b_cross_lo1sig": c_lo, "b_cross_hi1sig": c_hi}


def main():
    t0 = time.time()
    print("=" * 118, flush=True)
    print("WAVE 74 EXP 2 — EXACT PHYSICAL `#238` TWO-CUT FREE-ENERGY PROFILE Delta F_b(n) (STRIDES n = 1 & n = 2)", flush=True)
    print(f"  Target log(1.01030) = {TARGET_238_R2:.6f} | CRN-Coupled Exact Heat-Bath TI | EMPIRICAL DIAGNOSTIC!", flush=True)
    print("=" * 118, flush=True)

    ref_n1 = exact_free_maxwell_deltaF_osc(1)
    ref_n2 = exact_free_maxwell_deltaF_osc(2)
    print(f"  [FREE-MAXWELL U(1) CASIMIR+TORON ASYMPTOTIC REF]: n=1: osc={ref_n1['osc_2pol']:.4f} + tor={ref_n1['toron_asymp']:.4f} = {ref_n1['total_asymp']:.4f} | "
          f"n=2: osc={ref_n2['osc_2pol']:.4f} + tor={ref_n2['toron_asymp']:.4f} = {ref_n2['total_asymp']:.4f}", flush=True)

    if os.path.exists(OUT_JSON):
        with open(OUT_JSON) as f: results = json.load(f)
    else:
        results = {"meta": {"wave": 74, "date": "2026-12-26"}}
    def save_json():
        with open(OUT_JSON, "w") as f: json.dump(results, f, indent=2)

    exp2 = {
        "target_log_1p01030": TARGET_238_R2,
        "target_log_1p01020": TARGET_238_R1,
        "free_maxwell_ref": {"n1": ref_n1, "n2": ref_n2},
        "strides": {},
    }

    stride_configs = [
        # n = 1: 4x6^3 vs 8x6^3 (6*V1 = 5,184), 22 dense grid points across [0, 2.50]!
        (1, 4,  6, 60, 1200, 2,
         [0.00, 0.25, 0.50, 0.70, 0.85, 0.95, 1.00, 1.02, 1.05, 1.15, 1.25, 1.35, 1.50, 1.65, 1.80, 1.90, 2.00, 2.10, 2.20, 2.25, 2.35, 2.50]),
        # n = 2: 8x12^3 vs 16x12^3 (6*V1 = 82,944), 16 dense grid points across [0, 2.50]!
        (2, 8, 12, 40,  260, 2,
         [0.00, 0.40, 0.80, 0.98, 1.05, 1.25, 1.40, 1.60, 1.80, 1.95, 2.05, 2.15, 2.25, 2.35, 2.45, 2.50]),
    ]

    mp_ctx = multiprocessing.get_context("spawn")
    with ProcessPoolExecutor(max_workers=12, mp_context=mp_ctx) as pool:
        for n_sc, Nt_s, Ls, nth, nms, nsk, b_grid in stride_configs:
            ts = time.time()
            V_fac = float(6 * Nt_s * Ls * Ls * Ls)
            skey = f"n{n_sc}_{Nt_s}x{Ls}c3"
            print(f"\n  === STRIDE n = {n_sc} ({Nt_s}x{Ls}^3 vs {2*Nt_s}x{Ls}^3, 6*V_1 = {int(V_fac):,d}, {len(b_grid)} b-points) ===", flush=True)
            exp2["strides"][skey] = {"n": n_sc, "Nt_short": Nt_s, "Nt_long": 2*Nt_s, "Ls": Ls, "V_fac": V_fac, "b_grid": b_grid, "groups": {}}

            for grp, gname in [(0, "SU2"), (1, "U1"), (2, "O2")]:
                tg = time.time()
                dF_chains = np.zeros((len(b_grid), 12), dtype=np.float64)
                rows = []
                for bi, bv in enumerate(b_grid):
                    jobs = [(Nt_s, Ls, grp, bv, nth, nms, nsk, 746000 + n_sc*100000 + grp*10000 + bi*100 + c) for c in range(12)]
                    outs = np.array(list(pool.map(worker_coupled_ti, jobs)))  # (12, 6)
                    dF_chains[bi] = V_fac * outs[:, 2]
                    v_crn = float(np.mean(outs[:, 3]))
                    v_unc = float(np.mean(outs[:, 4]))
                    vrf   = v_unc / max(1e-30, v_crn) if bv > 0.0 else 1.0
                    sync  = float(np.mean(outs[:, 5]))
                    rows.append({
                        "b": bv, "P_short": float(np.mean(outs[:, 0])), "P_long": float(np.mean(outs[:, 1])),
                        "dF_db": [float(np.mean(dF_chains[bi])), float(np.std(dF_chains[bi], ddof=1)/math.sqrt(12))],
                        "var_reduction_factor": vrf, "sync_frac": sync,
                    })
                F_m, F_se, dF_m, dF_se = integrate_curve_with_se(b_grid, dF_chains)
                for bi in range(len(b_grid)):
                    rows[bi]["Delta_F"] = [float(F_m[bi]), float(F_se[bi])]
                cross_r2 = find_crossing_with_se(b_grid, F_m, F_se, TARGET_238_R2)
                cross_r1 = find_crossing_with_se(b_grid, F_m, F_se, TARGET_238_R1)
                exp2["strides"][skey]["groups"][gname] = {
                    "rows": rows, "crossing_log1p01030": cross_r2, "crossing_log1p01020": cross_r1,
                    "elapsed_s": round(time.time() - tg, 1),
                }
                print(f"    [{skey} {gname:3s}] ({time.time()-tg:.1f}s) | b_cross(#238 0.01025) = {cross_r2['b_cross']} "
                      f"[1sig: {cross_r2['b_cross_lo1sig']} .. {cross_r2['b_cross_hi1sig']}]", flush=True)
                # Print compact key-point trajectory!
                for r in rows:
                    if r["b"] in (0.80, 0.85, 0.98, 1.00, 1.02, 1.05, 1.25, 1.40, 1.50, 1.60, 1.80, 2.00, 2.05, 2.15, 2.25, 2.35, 2.50):
                        print(f"      b={r['b']:4.2f}: <P_s>={r['P_short']:.5f} dF/db={r['dF_db'][0]:+8.4f}({r['dF_db'][1]:.4f}) | "
                              f"Delta_F={r['Delta_F'][0]:+8.5f}({r['Delta_F'][1]:.5f}) | VRF={r['var_reduction_factor']:7.1f}x sync={100*r['sync_frac']:5.1f}%", flush=True)
                results["exp2_two_cut_238_ti"] = exp2
                save_json()
            print(f"  [Stride n={n_sc} done in {time.time()-ts:.1f}s]", flush=True)

    results["EXP2_COMPLETE"] = True
    save_json()
    print(f"\n[WAVE 74 EXP 2 COMPLETE in {time.time()-t0:.1f}s]", flush=True)


if __name__ == "__main__":
    main()
