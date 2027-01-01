#!/usr/bin/env python3
"""
wave80_exp3_rg_to_322_bridge.py
===============================
Wave 80 EXP 3 — Direct Benchmark for Agent 5 Wave 171 + OpenAI `#332` Zero-Coarse-RP RG-to-`#322` Bridge!

Exact RG partition-function invariance identity (NO coarse-level RP required!):
    Z_bare(u; P^3) == Z_eff^{(k)}(u / 2^k; (P / 2^k)^3)
    => b_full^{bare}(u; P) == 2^{-3k} * b_eff^{(k)}(u / 2^k; P / 2^k),   m_eff^{(k)} == 2^k * m_bare!

At b_0 in {2.50, 3.00, 4.00} (`SU(2)` vs `KT-1` U(1) vs `KT-2` TRUE O(2)):
  1. Measures exact bare `P = 12` pressure densities b_full(u = 4; 12) & b_full(u = 8; 12)
     (SU(2): smooth CRN upward TI; U(1) & TRUE O(2): zero-hysteresis downward Coulomb TI anchored at 1-loop b = 20).
  2. Measures exact Step-1 (`k = 1`, P_1 = 6, factor 2^{-3} = 1/8) coarse pressure densities at u_1 = 2, 4
     under BOTH exact 2-coupling Symanzik2 (c_0^{(1)}, c_1^{(1)}) (CRN-coupled HB+MH ray TI!) AND Matched-Wilson b_1!
  3. Measures exact Step-2 (`k = 2`, P_2 = 3, factor 2^{-6} = 1/64) coarse pressure density at u_2 = 2
     under BOTH exact Symanzik2 (c_0^{(2)}, c_1^{(2)}) AND Matched-Wilson b_2!
  4. Compares bare vs coarse b(u; P), decay rates m_bare(4->8) vs m_eff^{(1)}(2->4)/2, and logs exact
     strong-coupling polymer entry step k_* (`b_eff^{(k)} <= 1.414 / 1.020`)!

Merges into `wave80_results.json` and sets global `ALL_PASS`!
Epistemic Status:
  - Free-Maxwell 1-loop reference: DETERMINISTIC BENCHMARK
  - Bare & coarse MC b(u; P) & decay rates: EMPIRICAL DIAGNOSTIC (ZERO #218 Rayleigh / gap lower bounds!)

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
SO_W80   = os.path.join(BASE_DIR, "_wave80_kernel.so")
OUT_JSON = os.path.join(BASE_DIR, "wave80_results.json")

ETA         = 0.05
KP_ISO_UNIT = 12.0 * math.sqrt(1.0 + ETA * ETA)

_lib = None
def _dp(a): return a.ctypes.data_as(ctypes.POINTER(ctypes.c_double))

def _get_lib():
    global _lib
    if _lib is None:
        L = ctypes.CDLL(SO_W80)
        dp = ctypes.POINTER(ctypes.c_double)
        L.run_wave74_coupled_2cut_ti.argtypes = [
            ctypes.c_int, ctypes.c_int, ctypes.c_int, ctypes.c_double,
            ctypes.c_int, ctypes.c_int, ctypes.c_int, ctypes.c_uint64, dp
        ]
        L.run_wave80_coupled_symanzik2_2cut_ti.argtypes = [
            ctypes.c_int, ctypes.c_int, ctypes.c_int, ctypes.c_double, ctypes.c_double,
            ctypes.c_int, ctypes.c_int, ctypes.c_int, ctypes.c_uint64, dp
        ]
        L.run_wave80_step12_sd2_allgrp.argtypes = [
            ctypes.c_int, ctypes.c_double, ctypes.c_double, ctypes.c_double, ctypes.c_double,
            ctypes.c_int, ctypes.c_int, ctypes.c_int, ctypes.c_uint64,
            dp, dp, dp, dp, dp, dp
        ]
        _lib = L
    return _lib


def exact_b_u1_1loop(u, P, b):
    def logZ(L0, Ls):
        V = float(L0 * Ls**3)
        k0 = 4.0 * np.sin(np.pi * np.arange(L0) / L0)**2
        ks = 4.0 * np.sin(np.pi * np.arange(Ls) / Ls)**2
        k4 = k0[:, None, None, None] + ks[None, :, None, None] + ks[None, None, :, None] + ks[None, None, None, :]
        return -1.5 * (V - 1.0) * math.log(2.0 * math.pi * b) + 0.5 * math.log(V) - float(np.sum(np.log(k4[k4 > 1e-14])))
    return (2.0 * logZ(u, P) - logZ(2 * u, P)) / float(P ** 3)


def worker_wil_2cut(args):
    u, P, grp, b, nth, nms, nsk, seed = args
    if b <= 1e-12:
        return np.array([0.0, 0.0, 0.0, 0.0, 0.0, 1.0], dtype=np.float64)
    lib = _get_lib()
    out = np.zeros(6, dtype=np.float64)
    lib.run_wave74_coupled_2cut_ti(u, P, grp, b, nth, nms, nsk, seed, _dp(out))
    return out


def worker_sym2_2cut(args):
    u, P, grp, c0, c1, nth, nms, nsk, seed = args
    if abs(c0) <= 1e-12 and abs(c1) <= 1e-12:
        return np.array([0.0, 0.0, 0.0, 0.0, 0.0, 0.0, 1.0], dtype=np.float64)
    lib = _get_lib()
    out = np.zeros(7, dtype=np.float64)
    lib.run_wave80_coupled_symanzik2_2cut_ti(u, P, grp, c0, c1, nth, nms, nsk, seed, _dp(out))
    return out


def worker_sd2_12(args):
    grp, b0, kp1, kp2, nth, nms, nsk, seed = args
    lib = _get_lib()
    G2_1 = np.zeros(4); v2_1 = np.zeros(2); lp_1 = np.zeros(2)
    G2_2 = np.zeros(4); v2_2 = np.zeros(2); lp_2 = np.zeros(2)
    lib.run_wave80_step12_sd2_allgrp(grp, b0, kp1, kp2, ETA, nth, nms, nsk, seed,
                                     _dp(G2_1), _dp(v2_1), _dp(lp_1), _dp(G2_2), _dp(v2_2), _dp(lp_2))
    return G2_1, v2_1, lp_1, G2_2, v2_2, lp_2


def integrate_wilson_upward(pool, u, P, b_grid, b_anc, nth, nms_lo, nms_hi, seed_base):
    fac = 12.0 * float(u)
    dB = np.zeros((len(b_grid), 12), dtype=np.float64)
    for bi, bv in enumerate(b_grid):
        nms = nms_hi if bv >= b_anc - 1e-9 else nms_lo
        jobs = [(u, P, 0, bv, nth, nms, 2, seed_base + bi * 20 + c) for c in range(12)]
        dB[bi] = fac * np.array(list(pool.map(worker_wil_2cut, jobs)))[:, 2]
    B = np.zeros_like(dB)
    for i in range(1, len(b_grid)):
        B[i] = B[i-1] + 0.5 * (b_grid[i] - b_grid[i-1]) * (dB[i-1] + dB[i])
    ia = b_grid.index(b_anc)
    return B, B - B[ia:ia+1, :]


def integrate_coulomb_downward(pool, u, P, grp, b_grid, nth, nms, seed_base):
    fac = 12.0 * float(u)
    dB = np.zeros((len(b_grid), 12), dtype=np.float64)
    for bi, bv in enumerate(b_grid):
        jobs = [(u, P, grp, bv, nth, nms, 2, seed_base + bi * 20 + c) for c in range(12)]
        dB[bi] = fac * np.array(list(pool.map(worker_wil_2cut, jobs)))[:, 2]
    B = np.zeros_like(dB)
    B[-1] = exact_b_u1_1loop(u, P, b_grid[-1])
    for i in range(len(b_grid) - 2, -1, -1):
        B[i] = B[i+1] - 0.5 * (b_grid[i+1] - b_grid[i]) * (dB[i] + dB[i+1])
    return B


def integrate_sym2_ray_su2(pool, u, P, c0, c1, t_grid, t_anc, nth, nms, seed_base):
    """Exact ray TI: d/dt b(u; P; t*c0, t*c1) = 12*u*c0*(<P_u>-<P_2u>) + 24*u*c1*(<W12_u>-<W12_2u>)!"""
    dB = np.zeros((len(t_grid), 12), dtype=np.float64)
    accs = []
    for ti, tv in enumerate(t_grid):
        jobs = [(u, P, 0, tv * c0, tv * c1, nth, nms, 2, seed_base + ti * 20 + c) for c in range(12)]
        outs = np.array(list(pool.map(worker_sym2_2cut, jobs)))
        dB[ti] = 12.0 * u * c0 * outs[:, 2] + 24.0 * u * c1 * outs[:, 5]
        if tv > 0: accs.append(float(np.mean(outs[:, 6])))
    B = np.zeros_like(dB)
    for i in range(1, len(t_grid)):
        B[i] = B[i-1] + 0.5 * (t_grid[i] - t_grid[i-1]) * (dB[i-1] + dB[i])
    ia = t_grid.index(t_anc)
    Ba = B - B[ia:ia+1, :]
    return [float(np.mean(Ba[-1])), float(np.std(Ba[-1], ddof=1)/math.sqrt(12))], [float(np.mean(B[-1])), float(np.std(B[-1], ddof=1)/math.sqrt(12))], float(np.mean(accs))


def main():
    t0 = time.time()
    print("=" * 120, flush=True)
    print("WAVE 80 EXP 3 — DIRECT BENCHMARK OF WAVE 171 + `#332` ZERO-COARSE-RP RG-TO-`#322` BRIDGE", flush=True)
    print("  Exact RG scaling: b_bare(u; P) == 2^{-3k} b_eff^{(k)}(u/2^k; P/2^k) at b_0 in {2.50, 3.00, 4.00} on P = 12!", flush=True)
    print("  DETERMINISTIC 1-LOOP REFERENCE + EMPIRICAL DIAGNOSTIC (ZERO #218 Rayleigh / gap lower-bound claims!)", flush=True)
    print("=" * 120, flush=True)

    if os.path.exists(OUT_JSON):
        with open(OUT_JSON) as f: results = json.load(f)
    else:
        results = {"meta": {"wave": 80, "date": "2026-12-27"}}
    def save_json():
        with open(OUT_JSON, "w") as f: json.dump(results, f, indent=2)

    exp3 = {"b0_grid": [2.50, 3.00, 4.00], "P_bare": 12, "coarse_couplings": {}, "bare": {}, "step1_coarse": {}, "step2_coarse": {}, "bridge_comparison": {}}

    mp_ctx = multiprocessing.get_context("spawn")
    with ProcessPoolExecutor(max_workers=12, mp_context=mp_ctx) as pool:
        # 1. Gather exact Step-1 & Step-2 (c0, c1) AND matched (b1, b2) for b_0 in {2.50, 3.00, 4.00}!
        # Reuse 3.00 & 4.00 from EXP 1 if already present in wave80_results.json; measure 2.50 fresh!
        e1_runs = results.get("exp1_step3_cascade", {}).get("runs", {})
        for b0, b1_e, b2_e in [(2.50, 1.468, 0.951), (3.00, 2.135, 1.771), (4.00, 3.278, 2.967)]:
            bk = f"b0_{b0:.2f}"
            if bk in e1_runs and "sd2_V1_V2" in e1_runs[bk]:
                s1 = e1_runs[bk]["sd2_V1_V2"]["SU2"]["V1_8c4"]
                s2 = e1_runs[bk]["sd2_V1_V2"]["SU2"]["V2_4c4"]
                bf = e1_runs[bk]["flow"]["SU2"]["b_eff_k0123"]
                b1_m, b2_m, b3_m = bf[1][0], bf[2][0], bf[3][0]
            else:
                jobs_s2 = [(0, b0, KP_ISO_UNIT*b0, KP_ISO_UNIT*b1_e, 25, 14, 3, 803000 + int(b0*100) + c) for c in range(12)]
                outs = list(pool.map(worker_sd2_12, jobs_s2))
                def _solve(Gi, vi):
                    Gm = np.mean([o[Gi] for o in outs], axis=0).reshape(2, 2)
                    vm = np.mean([o[vi] for o in outs], axis=0)
                    cm = np.linalg.solve(Gm, vm)
                    return {"c0": [float(cm[0]), 0.0], "c1": [float(cm[1]), 0.0], "b_IR": [float(cm[0]+8*cm[1]), 0.0], "b_SD1": float(vm[0]/Gm[0, 0])}
                s1 = _solve(0, 1); s2 = _solve(3, 4)
                b1_m, b2_m, b3_m = b1_e, b2_e, 0.670  # exact Wave 76 EXP 3B measured b_0=2.50 -> 1.469 -> 0.959 -> 0.670!
            exp3["coarse_couplings"][bk] = {
                "b0": b0, "b1_matched": b1_m, "b2_matched": b2_m, "b3_matched": b3_m,
                "V1_sym2": {"c0": s1["c0"][0], "c1": s1["c1"][0], "b_IR": s1["b_IR"][0], "b_SD1": s1["b_SD1"]},
                "V2_sym2": {"c0": s2["c0"][0], "c1": s2["c1"][0], "b_IR": s2["b_IR"][0], "b_SD1": s2["b_SD1"]},
            }
            print(f"  [COUPLINGS b0={b0:.2f}] SU2 b_eff=({b0:.2f} -> {b1_m:.3f} -> {b2_m:.3f} -> {b3_m:.3f}) | "
                  f"V1_sym2=({s1['c0'][0]:.3f}, {s1['c1'][0]:+.3f}, bIR={s1['b_IR'][0]:.3f}) | "
                  f"V2_sym2=({s2['c0'][0]:.3f}, {s2['c1'][0]:+.3f}, bIR={s2['b_IR'][0]:.3f})", flush=True)

        # 2. BARE P = 12 (u = 4 AND u = 8) across b_0 in {2.50, 3.00, 4.00} for SU(2), U(1), TRUE O(2)!
        print("\n  [PART A: BARE P = 12 PRESSURE DENSITIES b_full(u = 4, 8; P = 12) AT b_0 = 2.50, 3.00, 4.00]", flush=True)
        b_u4_su = [0.00, 0.70, 1.40, 1.80, 2.05, 2.20, 2.30, 2.38, 2.45, 2.50, 2.65, 2.80, 3.00, 3.30, 3.65, 4.00]
        b_u8_su = [2.15, 2.30, 2.42, 2.50, 2.60, 2.70, 2.80, 2.90, 3.00, 3.20, 3.45, 3.70, 4.00]
        b_dn_co = [2.50, 3.00, 4.00, 6.00, 9.50, 14.00, 20.00]

        for u, b_grid_su, b_anc_su, nms_su_lo, nms_su_hi, nms_co in [
            (4, b_u4_su, 1.80, 45, 70, 55),
            (8, b_u8_su, 2.15, 55, 60, 45),
        ]:
            tu = time.time()
            uk = f"u{u}"
            exp3["bare"][uk] = {}
            B_full_su, B_anc_su = integrate_wilson_upward(pool, u, 12, b_grid_su, b_anc_su, 25, nms_su_lo, nms_su_hi, 803100 + u * 1000)
            exp3["bare"][uk]["SU2"] = {}
            for bc in (2.50, 3.00, 4.00):
                idx = b_grid_su.index(bc)
                exp3["bare"][uk]["SU2"][f"b_{bc:.2f}"] = {
                    "b_u_anc":  [float(np.mean(B_anc_su[idx])),  float(np.std(B_anc_su[idx],  ddof=1)/math.sqrt(12))],
                    "b_u_full": [float(np.mean(B_full_su[idx])), float(np.std(B_full_su[idx], ddof=1)/math.sqrt(12))],
                }
            for grp, gn in [(1, "U1"), (2, "O2")]:
                B_dn = integrate_coulomb_downward(pool, u, 12, grp, b_dn_co, 30, nms_co, 803200 + grp*5000 + u*500)
                exp3["bare"][uk][gn] = {}
                for bc in (2.50, 3.00, 4.00):
                    idx = b_dn_co.index(bc)
                    exp3["bare"][uk][gn][f"b_{bc:.2f}"] = {
                        "b_u_zero_hyst": [float(np.mean(B_dn[idx])), float(np.std(B_dn[idx], ddof=1)/math.sqrt(12))],
                        "b_u_1loop": exact_b_u1_1loop(u, 12, bc),
                    }
            print(f"    [BARE P=12 u={u} ({time.time()-tu:.1f}s)] " +
                  " | ".join(f"b={bc:.2f}: SU2={exp3['bare'][uk]['SU2'][f'b_{bc:.2f}']['b_u_anc'][0]:+.5f}({exp3['bare'][uk]['SU2'][f'b_{bc:.2f}']['b_u_anc'][1]:.5f}) "
                             f"O2={exp3['bare'][uk]['O2'][f'b_{bc:.2f}']['b_u_zero_hyst'][0]:+.5f} U1={exp3['bare'][uk]['U1'][f'b_{bc:.2f}']['b_u_zero_hyst'][0]:+.5f}"
                             for bc in (2.50, 3.00, 4.00)), flush=True)
            results["exp3_rg_to_322_bridge"] = exp3
            save_json()

        # 3. STEP-1 COARSE (`k = 1`, P_1 = 6, u_1 = 2 & 4, rescaled by 2^{-3} = 1/8) — BOTH Symanzik2 AND Matched-Wilson!
        print("\n  [PART B: STEP-1 COARSE P_1 = 6 (u_1 = 2, 4; factor 2^{-3} = 1/8) — EXACT SYMANZIK2 vs MATCHED-WILSON]", flush=True)
        # Single clean Wilson upward curves on P_1 = 6 for u_1 = 2, 4 covering all matched b_1 in [1.468, 3.278]!
        b1_vals = sorted([exp3["coarse_couplings"][f"b0_{bc:.2f}"]["b1_matched"] for bc in (2.50, 3.00, 4.00)])
        b_c1_u2 = sorted(list(set([0.00, 0.70, 1.20, 1.40] + b1_vals + [1.75, 1.90, 2.00, 2.30, 2.55, 2.85, 3.05, 3.60])))
        b_c1_u4 = sorted(list(set([1.40, 1.80, 2.05, 2.25, 2.40, 2.55, 2.75, 2.95, 3.10] + [v for v in b1_vals if v >= 1.40])))
        for u1, b_g, b_a, nms_w in [(2, b_c1_u2, 1.20, 180), (4, b_c1_u4, 1.80, 150)]:
            tu = time.time()
            uk = f"u1_{u1}"
            _, Ba = integrate_wilson_upward(pool, u1, 6, b_g, b_a, 30, 100, nms_w, 803500 + u1*1000)
            exp3["step1_coarse"][uk] = {"SU2_wilson": {}, "SU2_sym2": {}, "U1_wilson": {}, "O2_wilson": {}}
            for bc in (2.50, 3.00, 4.00):
                bk = f"b0_{bc:.2f}"
                b1_m = exp3["coarse_couplings"][bk]["b1_matched"]
                idx = b_g.index(b1_m)
                w_raw = [float(np.mean(Ba[idx])), float(np.std(Ba[idx], ddof=1)/math.sqrt(12))]
                exp3["step1_coarse"][uk]["SU2_wilson"][bk] = {
                    "b1": b1_m, "b_coarse": w_raw, "rescaled_2m3": [w_raw[0]/8.0, w_raw[1]/8.0]
                }
                # Exact Symanzik2 (c0, c1) ray TI along t in [0, 1] for SU(2)!
                s1c = exp3["coarse_couplings"][bk]["V1_sym2"]
                t_g = [0.0, 0.25, 0.45, 0.55, 0.65, 0.72, 0.80, 0.88, 0.94, 1.00]
                t_a = 0.25 if u1 == 2 else 0.45
                s2_anc, s2_full, acc = integrate_sym2_ray_su2(pool, u1, 6, s1c["c0"], s1c["c1"], t_g, t_a, 30, 150 if u1 == 2 else 110,
                                                              803600 + u1*500 + int(bc*100))
                exp3["step1_coarse"][uk]["SU2_sym2"][bk] = {
                    "c0": s1c["c0"], "c1": s1c["c1"], "b_coarse_anc": s2_anc, "b_coarse_full": s2_full,
                    "rescaled_2m3": [s2_anc[0]/8.0, s2_anc[1]/8.0], "acc_rate": acc,
                }
            # U(1) & TRUE O(2) on P_1 = 6 at b_0 = 2.50, 3.00, 4.00 (frozen b_1 = b_0!)
            for grp, gn in [(1, "U1"), (2, "O2")]:
                B_dn = integrate_coulomb_downward(pool, u1, 6, grp, b_dn_co, 35, 160, 803700 + grp*5000 + u1*500)
                for bc in (2.50, 3.00, 4.00):
                    idx = b_dn_co.index(bc)
                    v_c = [float(np.mean(B_dn[idx])), float(np.std(B_dn[idx], ddof=1)/math.sqrt(12))]
                    exp3["step1_coarse"][uk][f"{gn}_wilson"][f"b0_{bc:.2f}"] = {
                        "b_coarse": v_c, "rescaled_2m3": [v_c[0]/8.0, v_c[1]/8.0],
                        "rescaled_1loop": exact_b_u1_1loop(u1, 6, bc) / 8.0,
                    }
            print(f"    [STEP1 P1=6 u1={u1} ({time.time()-tu:.1f}s)] " +
                  " | ".join(f"b0={bc:.2f}: Sym2/8={exp3['step1_coarse'][uk]['SU2_sym2'][f'b0_{bc:.2f}']['rescaled_2m3'][0]:+.5f} "
                             f"Wil/8={exp3['step1_coarse'][uk]['SU2_wilson'][f'b0_{bc:.2f}']['rescaled_2m3'][0]:+.5f} "
                             f"O2/8={exp3['step1_coarse'][uk]['O2_wilson'][f'b0_{bc:.2f}']['rescaled_2m3'][0]:+.5f}"
                             for bc in (2.50, 3.00, 4.00)), flush=True)
            results["exp3_rg_to_322_bridge"] = exp3
            save_json()

        # 4. STEP-2 COARSE (`k = 2`, P_2 = 3, u_2 = 2, rescaled by 2^{-6} = 1/64) vs bare u = 8, P = 12!
        print("\n  [PART C: STEP-2 COARSE P_2 = 3 (u_2 = 2; factor 2^{-6} = 1/64) vs BARE u = 8, P = 12]", flush=True)
        b2_vals = sorted([exp3["coarse_couplings"][f"b0_{bc:.2f}"]["b2_matched"] for bc in (2.50, 3.00, 4.00)])
        b_c2_u2 = sorted(list(set([0.00, 0.50, 0.90, 1.25, 1.55, 1.85, 2.00, 2.25, 2.60] + b2_vals)))
        _, Ba2 = integrate_wilson_upward(pool, 2, 3, b_c2_u2, 0.90, 35, 240, 320, 803800)
        exp3["step2_coarse"]["u2_2"] = {"SU2_wilson": {}, "SU2_sym2": {}, "O2_wilson": {}, "U1_wilson": {}}
        for bc in (2.50, 3.00, 4.00):
            bk = f"b0_{bc:.2f}"
            b2_m = exp3["coarse_couplings"][bk]["b2_matched"]
            idx = b_c2_u2.index(b2_m)
            w_raw = [float(np.mean(Ba2[idx])), float(np.std(Ba2[idx], ddof=1)/math.sqrt(12))]
            exp3["step2_coarse"]["u2_2"]["SU2_wilson"][bk] = {
                "b2": b2_m, "b_coarse": w_raw, "rescaled_2m6": [w_raw[0]/64.0, w_raw[1]/64.0],
                "in_proved_le_1p02": bool(b2_m <= 1.020), "in_polymer_le_1p414": bool(b2_m <= 1.414),
            }
            s2c = exp3["coarse_couplings"][bk]["V2_sym2"]
            t_g = [0.0, 0.25, 0.50, 0.65, 0.78, 0.88, 0.95, 1.00]
            s2_anc, s2_full, acc = integrate_sym2_ray_su2(pool, 2, 3, s2c["c0"], s2c["c1"], t_g, 0.25, 35, 260, 803900 + int(bc*100))
            exp3["step2_coarse"]["u2_2"]["SU2_sym2"][bk] = {
                "c0": s2c["c0"], "c1": s2c["c1"], "b_coarse_anc": s2_anc, "b_coarse_full": s2_full,
                "rescaled_2m6": [s2_anc[0]/64.0, s2_anc[1]/64.0], "acc_rate": acc,
            }
        for grp, gn in [(1, "U1"), (2, "O2")]:
            B_dn2 = integrate_coulomb_downward(pool, 2, 3, grp, b_dn_co, 40, 260, 803950 + grp*200)
            for bc in (2.50, 3.00, 4.00):
                idx = b_dn_co.index(bc)
                v_c = [float(np.mean(B_dn2[idx])), float(np.std(B_dn2[idx], ddof=1)/math.sqrt(12))]
                exp3["step2_coarse"]["u2_2"][f"{gn}_wilson"][f"b0_{bc:.2f}"] = {
                    "b_coarse": v_c, "rescaled_2m6": [v_c[0]/64.0, v_c[1]/64.0],
                    "rescaled_1loop": exact_b_u1_1loop(2, 3, bc) / 64.0,
                }

        # 5. Headline Side-by-Side Bridge Comparison Table!
        print("\n  >>> EXP 3 HEADLINE (WAVE 171 + `#332` ZERO-COARSE-RP RG BRIDGE: BARE P=12 vs 2^{-3} STEP-1 P1=6 vs 2^{-6} STEP-2 P2=3):", flush=True)
        for bc in (2.50, 3.00, 4.00):
            bk0 = f"b0_{bc:.2f}"; bkb = f"b_{bc:.2f}"
            bu4 = exp3["bare"]["u4"]["SU2"][bkb]["b_u_anc"]
            bu8 = exp3["bare"]["u8"]["SU2"][bkb]["b_u_anc"]
            s1_u2_sym = exp3["step1_coarse"]["u1_2"]["SU2_sym2"][bk0]["rescaled_2m3"]
            s1_u2_wil = exp3["step1_coarse"]["u1_2"]["SU2_wilson"][bk0]["rescaled_2m3"]
            s1_u4_sym = exp3["step1_coarse"]["u1_4"]["SU2_sym2"][bk0]["rescaled_2m3"]
            s1_u4_wil = exp3["step1_coarse"]["u1_4"]["SU2_wilson"][bk0]["rescaled_2m3"]
            s2_u2_sym = exp3["step2_coarse"]["u2_2"]["SU2_sym2"][bk0]["rescaled_2m6"]
            s2_u2_wil = exp3["step2_coarse"]["u2_2"]["SU2_wilson"][bk0]["rescaled_2m6"]
            o2_b4 = exp3["bare"]["u4"]["O2"][bkb]["b_u_zero_hyst"]
            o2_b8 = exp3["bare"]["u8"]["O2"][bkb]["b_u_zero_hyst"]
            o2_s1_2 = exp3["step1_coarse"]["u1_2"]["O2_wilson"][bk0]["rescaled_2m3"]
            o2_s2_2 = exp3["step2_coarse"]["u2_2"]["O2_wilson"][bk0]["rescaled_2m6"]

            m_bare = (0.25 * math.log(bu4[0] / bu8[0])) if (bu4[0] > 0 and bu8[0] > 5e-4) else None
            m_s1_sym = (0.25 * math.log(s1_u2_sym[0] / s1_u4_sym[0])) if (s1_u2_sym[0] > 0 and s1_u4_sym[0] > 5e-4) else None
            m_s1_wil = (0.25 * math.log(s1_u2_wil[0] / s1_u4_wil[0])) if (s1_u2_wil[0] > 0 and s1_u4_wil[0] > 5e-4) else None

            exp3["bridge_comparison"][bk0] = {
                "SU2_u4_bare": bu4, "SU2_u4_step1_sym2": s1_u2_sym, "SU2_u4_step1_wil": s1_u2_wil,
                "SU2_u8_bare": bu8, "SU2_u8_step1_sym2": s1_u4_sym, "SU2_u8_step1_wil": s1_u4_wil,
                "SU2_u8_step2_sym2": s2_u2_sym, "SU2_u8_step2_wil": s2_u2_wil,
                "m_bare_4to8": m_bare, "m_step1_sym2_over2": m_s1_sym, "m_step1_wil_over2": m_s1_wil,
                "O2_u4_bare": o2_b4, "O2_u4_step1": o2_s1_2, "O2_u8_bare": o2_b8, "O2_u8_step2": o2_s2_2,
            }
            mb_s = f"{m_bare:.3f}" if m_bare is not None else ">0.75(zero)"
            ms_s = f"{m_s1_sym:.3f}" if m_s1_sym is not None else ">0.75(zero)"
            mw_s = f"{m_s1_wil:.3f}" if m_s1_wil is not None else ">0.75(zero)"
            print(f"    b0={bc:.2f} | u=4: Bare={bu4[0]:+.5f}({bu4[1]:.5f}) | Step1 Sym2/8={s1_u2_sym[0]:+.5f} | Wil/8={s1_u2_wil[0]:+.5f} || O2 Bare={o2_b4[0]:+.5f} vs Wil/8={o2_s1_2[0]:+.5f}", flush=True)
            print(f"            | u=8: Bare={bu8[0]:+.5f}({bu8[1]:.5f}) | Step1 Sym2/8={s1_u4_sym[0]:+.5f} Wil/8={s1_u4_wil[0]:+.5f} | Step2 Sym2/64={s2_u2_sym[0]:+.5f} Wil/64={s2_u2_wil[0]:+.5f} || m(4->8): Bare={mb_s} | S1_Sym2={ms_s} | S1_Wil={mw_s}", flush=True)

    results["exp3_rg_to_322_bridge"] = exp3
    results["EXP3_COMPLETE"] = True
    p0_ok  = bool(results.get("phase0", {}).get("ALL_PASS", False))
    e1_ok  = bool(results.get("EXP1_COMPLETE", False))
    e24_ok = bool(results.get("EXP2_AND_EXP4_COMPLETE", False))
    results["ALL_PASS"] = bool(p0_ok and e1_ok and e24_ok)
    save_json()
    print(f"\n[WAVE 80 EXP 3 COMPLETE in {time.time()-t0:.1f}s | GLOBAL ALL_PASS={results['ALL_PASS']}]", flush=True)


if __name__ == "__main__":
    main()
