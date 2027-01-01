#!/usr/bin/env python3
"""
wave82_exp4_s3_asymp_and_handoff.py
===================================
Wave 82 EXP 4:
  - EXP 4A: High-b S_3 (1x1, 1x2, L-bent) Classical Fixed-Point Asymptotics (b_0 in {4.39, 5.60, 8.00, 12.0, 20.0}
    for SU(2) + {8.00, 12.0, 20.0} for U(1)) on 16^4 -> 8^4 -> 4^4 for Agent 4 `MH4O` Block 3 (`K_1`, `K_*`)!
  - EXP 4B: Crossover-Core k = 3, 4, 5, 6, 7 S_3 vs Wilson BE-Convexity Handoff along Wave 81 EXP 2's
    `b_0 = 4.39` cascade (b_in in [2.115, 3.405] -> b_out in [1.720, 3.130]) on identical 24 equilibrium Step-2 draws!

Epistemic Status: EMPIRICAL DIAGNOSTIC (ZERO #218 Rayleigh gap lower-bound claims; ZERO gap lower bounds!)
Merges into `wave82_results.json` and sets global `ALL_PASS`!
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
from scipy.sparse.linalg import ArpackNoConvergence, LinearOperator, eigsh

BASE_DIR = "/Users/thomasdifiore/unifiedtheory/mass_gap_swarm_20261221/route_f_formal_comp"
SO_W82   = os.path.join(BASE_DIR, "_wave82_kernel.so")
W81_JSON = os.path.join(BASE_DIR, "wave81_results.json")
OUT_JSON = os.path.join(BASE_DIR, "wave82_results.json")

ETA         = 0.05
KP_ISO_UNIT = 12.0 * math.sqrt(1.0 + ETA * ETA)

_lib = None
def _dp(a): return a.ctypes.data_as(ctypes.POINTER(ctypes.c_double))


def _get_lib():
    global _lib
    if _lib is None:
        L = ctypes.CDLL(SO_W82)
        dp = ctypes.POINTER(ctypes.c_double)
        L.run_wave81_step12_sd3_allgrp.argtypes = [
            ctypes.c_int, ctypes.c_double, ctypes.c_double, ctypes.c_double, ctypes.c_double,
            ctypes.c_int, ctypes.c_int, ctypes.c_int, ctypes.c_uint64,
            dp, dp, dp, dp, dp, dp
        ]
        L.wave78_sample_step2_uv_allgrp.argtypes = [
            ctypes.c_int, ctypes.c_double, ctypes.c_double, ctypes.c_double, ctypes.c_double,
            ctypes.c_int, ctypes.c_int, ctypes.c_int, ctypes.c_uint64, dp, dp, dp
        ]
        L.wave81_eval_sym3_cond_energy_grad.argtypes = [
            ctypes.c_int, ctypes.c_int, ctypes.c_double, ctypes.c_double, ctypes.c_double,
            ctypes.c_double, ctypes.c_double, dp, dp, dp
        ]
        L.wave81_eval_sym3_cond_energy_grad.restype = ctypes.c_double
        L.wave81_sym3_gf_matvec_precomp_g0.argtypes = [
            ctypes.c_int, ctypes.c_int, ctypes.c_double, ctypes.c_double, ctypes.c_double,
            ctypes.c_double, ctypes.c_double, ctypes.c_double, ctypes.c_double, dp, dp, dp, dp, dp
        ]
        _lib = L
    return _lib


def worker_step12_sd3(args):
    grp, b0, kp1, kp2, nth, nms, nsk, seed = args
    lib = _get_lib()
    G1 = np.zeros(9); v1 = np.zeros(3); l1 = np.zeros(3)
    G2 = np.zeros(9); v2 = np.zeros(3); l2 = np.zeros(3)
    lib.run_wave81_step12_sd3_allgrp(grp, b0, kp1, kp2, ETA, nth, nms, nsk, seed,
                                     _dp(G1), _dp(v1), _dp(l1), _dp(G2), _dp(v2), _dp(l2))
    return G1, v1, l1, G2, v2, l2


def solve_sd3_jk(G_list, v_list, lp_list, b0):
    Ga = np.array(G_list); va = np.array(v_list); la = np.array(lp_list)
    M = Ga.shape[0]
    Gm = np.mean(Ga, axis=0).reshape(3, 3); vm = np.mean(va, axis=0)
    cm = np.linalg.solve(Gm, vm)
    bir = float(cm[0] + 8.0 * cm[1] + 16.0 * cm[2])
    cjk = np.array([np.linalg.solve(np.mean(Ga[np.arange(M) != j], axis=0).reshape(3, 3),
                                    np.mean(va[np.arange(M) != j], axis=0)) for j in range(M)])
    def jk_err(arr):
        return float(math.sqrt(float(M - 1) / float(M) * np.sum((arr - np.mean(arr)) ** 2)))
    errs = [jk_err(cjk[:, i]) for i in range(3)]
    r1_jk = cjk[:, 1] / cjk[:, 0]
    r2_jk = cjk[:, 2] / cjk[:, 0]
    bir_jk = cjk[:, 0] + 8.0 * cjk[:, 1] + 16.0 * cjk[:, 2]
    f0_jk = cjk[:, 0] / bir_jk
    f1_jk = 8.0 * cjk[:, 1] / bir_jk
    f2_jk = 16.0 * cjk[:, 2] / bir_jk
    return {
        "c0": [float(cm[0]), errs[0]], "c1": [float(cm[1]), errs[1]], "c2": [float(cm[2]), errs[2]],
        "r1_c1_over_c0": [float(cm[1] / cm[0]), jk_err(r1_jk)],
        "r2_c2_over_c0": [float(cm[2] / cm[0]), jk_err(r2_jk)],
        "f0_over_bIR":   [float(cm[0] / bir), jk_err(f0_jk)],
        "f1_8c1_over_bIR": [float(8.0 * cm[1] / bir), jk_err(f1_jk)],
        "f2_16c2_over_bIR": [float(16.0 * cm[2] / bir), jk_err(f2_jk)],
        "b_IR": [bir, jk_err(bir_jk)],
        "b_IR_over_b0": [bir / b0, jk_err(bir_jk) / b0],
        "loops": [float(np.mean(la[:, i])) for i in range(3)],
    }


def _run_eigsh(dim, mv, seed_tag, v0_hint=None, tol=4.5e-3, maxiter=320):
    op = LinearOperator((dim, dim), matvec=mv, dtype=np.float64)
    rng = np.random.default_rng(seed_tag)
    v0 = (v0_hint / max(1e-12, float(np.linalg.norm(v0_hint))) + 0.08 * rng.normal(size=dim) / math.sqrt(dim)) if v0_hint is not None else rng.normal(size=dim)
    try:
        ev, vec = eigsh(op, k=1, which="SA", v0=v0, tol=tol, maxiter=maxiter, ncv=24)
        return float(ev[0]), vec[:, 0]
    except ArpackNoConvergence as exc1:
        v1 = rng.normal(size=dim)
        try:
            ev, vec = eigsh(op, k=1, which="SA", v0=v1, tol=max(tol, 7e-3), maxiter=600, ncv=36)
            return float(ev[0]), vec[:, 0]
        except ArpackNoConvergence as exc2:
            if hasattr(exc2, "eigenvalues") and len(exc2.eigenvalues) > 0:
                idx = int(np.argmin(exc2.eigenvalues))
                return float(exc2.eigenvalues[idx]), exc2.eigenvectors[:, idx]
            if hasattr(exc1, "eigenvalues") and len(exc1.eigenvalues) > 0:
                idx = int(np.argmin(exc1.eigenvalues))
                return float(exc1.eigenvalues[idx]), exc1.eigenvectors[:, idx]
            ev_hi, _ = eigsh(op, k=1, which="LA", v0=v1, tol=1e-2, maxiter=100)
            M = float(ev_hi[0]) + 10.0
            op_sh = LinearOperator((dim, dim), matvec=lambda x: M * x - mv(x), dtype=np.float64)
            ev_s, vec_s = eigsh(op_sh, k=1, which="LA", v0=v1, tol=7e-3, maxiter=320, ncv=24)
            return float(M - ev_s[0]), vec_s[:, 0]


def worker_handoff_pair(args):
    """On IDENTICAL Step-2 equilibrium draws (8^4 -> 4^4 prepared at b0_prep), evaluate BOTH
       Wilson (c0=b_in, 0, 0) AND Full S_3 (c0, c1, c2) conditional fiber BE spectra at xi = 4, 8!"""
    b0_prep, b_in, c0, c1, c2, b_ir, nth, n_snap, nsk, seed = args
    lib = _get_lib()
    L = 8; Ef = 4 * (8 ** 4); Ec = 4 * (4 ** 4); dim = 3 * Ef
    kp1 = KP_ISO_UNIT * b0_prep
    kp2 = KP_ISO_UNIT * b_in
    U_b = np.zeros((n_snap, Ef, 4)); V_b = np.zeros((n_snap, Ec, 4)); dg = np.zeros((n_snap, 6))
    lib.wave78_sample_step2_uv_allgrp(0, b0_prep, kp1, kp2, ETA, nth, n_snap, nsk, seed, _dp(U_b), _dp(V_b), _dp(dg))

    recs = []
    for k in range(n_snap):
        U = np.ascontiguousarray(U_b[k], dtype=np.float64)
        V = np.ascontiguousarray(V_b[k], dtype=np.float64)
        # 1. Wilson fiber Hessian (c0 = b_in, c1 = c2 = 0, b_norm = b_in, kp_pin = KP_ISO_UNIT * b_in)
        g_w = np.zeros(dim, dtype=np.float64)
        lib.wave81_eval_sym3_cond_energy_grad(L, 0, b_in, 0.0, 0.0, kp2, ETA, _dp(U), _dp(V), _dp(g_w))
        def mv_w(xi):
            def mv(x):
                w = np.zeros(dim)
                lib.wave81_sym3_gf_matvec_precomp_g0(L, 0, b_in, 0.0, 0.0, b_in, kp2, ETA, xi, _dp(U), _dp(V), _dp(g_w), _dp(np.ascontiguousarray(x)), _dp(w))
                return w
            return mv
        w4, vw4 = _run_eigsh(dim, mv_w(4.0), seed + k*20 + 1)
        w8, _   = _run_eigsh(dim, mv_w(8.0), seed + k*20 + 2, v0_hint=vw4)

        # 2. Full S_3 fiber Hessian (c0, c1, c2, b_norm = b_ir, kp_pin = KP_ISO_UNIT * b_in)
        g_s = np.zeros(dim, dtype=np.float64)
        lib.wave81_eval_sym3_cond_energy_grad(L, 0, c0, c1, c2, kp2, ETA, _dp(U), _dp(V), _dp(g_s))
        def mv_s(xi):
            def mv(x):
                w = np.zeros(dim)
                lib.wave81_sym3_gf_matvec_precomp_g0(L, 0, c0, c1, c2, b_ir, kp2, ETA, xi, _dp(U), _dp(V), _dp(g_s), _dp(np.ascontiguousarray(x)), _dp(w))
                return w
            return mv
        s4, vs4 = _run_eigsh(dim, mv_s(4.0), seed + k*20 + 3, v0_hint=vw4)
        s8, _   = _run_eigsh(dim, mv_s(8.0), seed + k*20 + 4, v0_hint=vs4)
        recs.append({"w4": w4, "w8": w8, "s4": s4, "s8": s8})
    return recs


def summarize_eigs(arr, ric_shift):
    a = np.array(arr, dtype=np.float64); ab = a + ric_shift
    return {
        "min": float(np.min(a)), "p05": float(np.percentile(a, 5)), "median": float(np.median(a)),
        "pos_rate": float(np.mean(a > 0.0)), "n_pos": int(np.sum(a > 0.0)),
        "BE_min": float(np.min(ab)), "BE_p05": float(np.percentile(ab, 5)), "BE_median": float(np.median(ab)),
        "BE_pos_rate": float(np.mean(ab > 0.0)), "BE_n_pos": int(np.sum(ab > 0.0)),
    }


def wls_1_over_b_extrap(b_vals, y_vals, e_vals):
    """Weighted linear fit y(b) = a_inf + a_1 / b returning a_inf +/- se, a_1 +/- se, chi2!"""
    x = 1.0 / np.array(b_vals, dtype=np.float64)
    y = np.array(y_vals, dtype=np.float64)
    w = 1.0 / np.maximum(1e-12, np.array(e_vals, dtype=np.float64) ** 2)
    X = np.vstack([np.ones_like(x), x]).T
    cov = np.linalg.inv((X.T * w) @ X)
    beta = cov @ ((X.T * w) @ y)
    res = y - X @ beta
    chi2 = float(np.sum(w * res * res))
    return {
        "limit_inf": [float(beta[0]), float(math.sqrt(cov[0, 0]))],
        "slope_1_over_b": [float(beta[1]), float(math.sqrt(cov[1, 1]))],
        "chi2": chi2, "dof": int(len(b_vals) - 2),
    }


def main():
    t0 = time.time()
    if os.path.exists(OUT_JSON):
        with open(OUT_JSON) as f:
            results = json.load(f)
    else:
        results = {"meta": {"wave": 82, "date": "2026-12-27"}}
    def save_json():
        with open(OUT_JSON, "w") as f:
            json.dump(results, f, indent=2)

    mp_ctx = multiprocessing.get_context("spawn")
    with ProcessPoolExecutor(max_workers=12, mp_context=mp_ctx) as pool:
        # ==================== EXP 4A: HIGH-b S_3 CLASSICAL FIXED-POINT ASYMPTOTICS ====================
        t4a = time.time()
        print("=" * 115, flush=True)
        print("EXP 4A: HIGH-b S_3 (1x1, 1x2, L-bent) CLASSICAL FIXED-POINT ASYMPTOTICS (b_0 = 4.39..20.0) FOR `MH4O` BLOCK 3!", flush=True)
        print("=" * 115, flush=True)
        exp4a = {"runs": {}, "extrap_b_inf": {}}
        specs = [
            (0, "SU2", 4.39, 3.70),
            (0, "SU2", 5.60, 4.97),
            (0, "SU2", 8.00, 7.36),
            (0, "SU2", 12.0, 11.35),
            (0, "SU2", 20.0, 19.35),
            (1, "U1",  8.00, 8.00),
            (1, "U1",  12.0, 12.0),
            (1, "U1",  20.0, 20.0),
        ]
        for idx, (grp, gn, b0, b1_est) in enumerate(specs):
            key = f"{gn}_b0_{b0:.2f}"
            kp1 = KP_ISO_UNIT * b0; kp2 = KP_ISO_UNIT * b1_est
            jobs = [(grp, b0, kp1, kp2, 24, 6, 3, 824000 + idx*100 + c) for c in range(12)]
            outs = list(pool.map(worker_step12_sd3, jobs))
            v1 = solve_sd3_jk([o[0] for o in outs], [o[1] for o in outs], [o[2] for o in outs], b0)
            v2 = solve_sd3_jk([o[3] for o in outs], [o[4] for o in outs], [o[5] for o in outs], b0)
            exp4a["runs"][key] = {"grp": gn, "b0": b0, "b1_pin": b1_est, "V1_8c4": v1, "V2_4c4": v2}
            print(f"  [EXP4A {key:12s}] V1: r1={v1['r1_c1_over_c0'][0]:+.4f}({v1['r1_c1_over_c0'][1]:.4f}) "
                  f"r2={v1['r2_c2_over_c0'][0]:+.4f}({v1['r2_c2_over_c0'][1]:.4f}) "
                  f"f=(c0/8c1/16c2)=({v1['f0_over_bIR'][0]:.3f}/{v1['f1_8c1_over_bIR'][0]:.3f}/{v1['f2_16c2_over_bIR'][0]:.3f}) bIR/b0={v1['b_IR_over_b0'][0]:.4f} || "
                  f"V2: r1={v2['r1_c1_over_c0'][0]:+.4f}({v2['r1_c1_over_c0'][1]:.4f}) "
                  f"r2={v2['r2_c2_over_c0'][0]:+.4f}({v2['r2_c2_over_c0'][1]:.4f}) "
                  f"f=({v2['f0_over_bIR'][0]:.3f}/{v2['f1_8c1_over_bIR'][0]:.3f}/{v2['f2_16c2_over_bIR'][0]:.3f}) bIR/b0={v2['b_IR_over_b0'][0]:.4f}", flush=True)

        # Extrapolate b_0 -> infinity linearly in 1/b_0 using b_0 in {8, 12, 20} for BOTH SU(2) and U(1)!
        for gn in ("SU2", "U1"):
            exp4a["extrap_b_inf"][gn] = {}
            bs = [8.00, 12.0, 20.0]
            for layer in ("V1_8c4", "V2_4c4"):
                d_l = {}
                for field in ("r1_c1_over_c0", "r2_c2_over_c0", "f0_over_bIR", "f1_8c1_over_bIR", "f2_16c2_over_bIR", "b_IR_over_b0"):
                    ys = [exp4a["runs"][f"{gn}_b0_{bv:.2f}"][layer][field][0] for bv in bs]
                    es = [exp4a["runs"][f"{gn}_b0_{bv:.2f}"][layer][field][1] for bv in bs]
                    d_l[field] = wls_1_over_b_extrap(bs, ys, es)
                exp4a["extrap_b_inf"][gn][layer] = d_l
                print(f"  [EXTRAP b->inf {gn:3s} {layer}] r1*={d_l['r1_c1_over_c0']['limit_inf'][0]:+.4f}({d_l['r1_c1_over_c0']['limit_inf'][1]:.4f}) "
                      f"r2*={d_l['r2_c2_over_c0']['limit_inf'][0]:+.4f}({d_l['r2_c2_over_c0']['limit_inf'][1]:.4f}) | "
                      f"f*=({d_l['f0_over_bIR']['limit_inf'][0]:.4f}/{d_l['f1_8c1_over_bIR']['limit_inf'][0]:.4f}/{d_l['f2_16c2_over_bIR']['limit_inf'][0]:.4f}) | "
                      f"(bIR/b0)*={d_l['b_IR_over_b0']['limit_inf'][0]:.4f}({d_l['b_IR_over_b0']['limit_inf'][1]:.4f})", flush=True)
        exp4a["elapsed_s"] = round(time.time() - t4a, 1)

        # ==================== EXP 4B: CROSSOVER-CORE k = 3..7 S_3 vs WILSON BE HANDOFF ====================
        t4b = time.time()
        print("\n" + "=" * 115, flush=True)
        print("EXP 4B: CROSSOVER-CORE k = 3, 4, 5, 6, 7 S_3 vs WILSON BE-CONVEXITY HANDOFF ALONG WAVE 81 `b_0 = 4.39` CASCADE!", flush=True)
        print("=" * 115, flush=True)
        with open(W81_JSON) as f:
            w81 = json.load(f)
        steps_439 = w81["exp2_full_307_cascade"]["cascades"]["SU2_b0_4.39"]["steps"]
        exp4b = {"runs": {}}
        for s in steps_439:
            k_step = int(s["k"])
            if k_step < 3 or k_step > 7:
                continue
            b0_prep = float(s["b0_prep"])
            b_in    = float(s["b_in"])
            b_out   = float(s["b_out"][0])
            # 1. Measure exact V1 S_3 couplings at b0_prep (12 chains x 6 snaps)
            kp1 = KP_ISO_UNIT * b0_prep; kp2 = KP_ISO_UNIT * b_in
            jobs_sd = [(0, b0_prep, kp1, kp2, 24, 6, 3, 824500 + k_step*100 + c) for c in range(12)]
            outs_sd = list(pool.map(worker_step12_sd3, jobs_sd))
            sd_v1 = solve_sd3_jk([o[0] for o in outs_sd], [o[1] for o in outs_sd], [o[2] for o in outs_sd], b0_prep)
            c0, c1, c2 = sd_v1["c0"][0], sd_v1["c1"][0], sd_v1["c2"][0]
            b_ir = sd_v1["b_IR"][0]

            # 2. Evaluate BOTH Wilson AND full S_3 fiber BE spectra on IDENTICAL 24 Step-2 equilibrium draws!
            jobs_be = [(b0_prep, b_in, c0, c1, c2, b_ir, 26, 2, 5, 824700 + k_step*100 + c) for c in range(12)]
            outs_be = list(pool.map(worker_handoff_pair, jobs_be))
            eqs = [r for o in outs_be for r in o]
            ric_w  = 2.0 / b_in
            ric_s3 = 2.0 / b_ir
            w4 = summarize_eigs([r["w4"] for r in eqs], ric_w)
            w8 = summarize_eigs([r["w8"] for r in eqs], ric_w)
            s4 = summarize_eigs([r["s4"] for r in eqs], ric_s3)
            s8 = summarize_eigs([r["s8"] for r in eqs], ric_s3)
            exp4b["runs"][f"k{k_step}"] = {
                "k": k_step, "b0_prep": b0_prep, "b_in": b_in, "b_out": b_out,
                "sd3_V1": sd_v1, "ric_wil": ric_w, "ric_s3": ric_s3,
                "wil_xi4": w4, "wil_xi8": w8, "s3_xi4": s4, "s3_xi8": s8,
            }
            print(f"  [HANDOFF k={k_step} b_in={b_in:.3f}->b_out={b_out:.3f} (b0p={b0_prep:.3f})] "
                  f"c=({c0:.3f},{c1:+.3f},{c2:+.3f}) bIR={b_ir:.3f} | "
                  f"WIL xi8 BE({w8['BE_min']:+.3f}/{w8['BE_median']:+.3f},{100*w8['BE_pos_rate']:3.0f}%) | "
                  f"S3 xi4 BE({s4['BE_min']:+.3f}/{s4['BE_median']:+.3f},{100*s4['BE_pos_rate']:3.0f}%) "
                  f"S3 xi8 RAW({s8['min']:+.3f}/{s8['median']:+.3f},{100*s8['pos_rate']:3.0f}%) BE({s8['BE_min']:+.3f}/{s8['BE_median']:+.3f},{100*s8['BE_pos_rate']:3.0f}%)", flush=True)
        exp4b["elapsed_s"] = round(time.time() - t4b, 1)

    results["exp4_s3_asymp_and_handoff"] = {"exp4a_highb_asymp": exp4a, "exp4b_crossover_handoff": exp4b}
    results["EXP4_COMPLETE"] = True
    p0_ok = bool(results.get("phase0", {}).get("ALL_PASS", False))
    e1_ok = bool(results.get("EXP1_COMPLETE", False))
    e2_ok = bool(results.get("EXP2_COMPLETE", False))
    e3_ok = bool(results.get("EXP3_COMPLETE", False))
    results["ALL_PASS"] = bool(p0_ok and e1_ok and e2_ok and e3_ok)
    save_json()
    print(f"\n[WAVE 82 EXP 4 COMPLETE in {time.time()-t0:.1f}s | GLOBAL ALL_PASS = {results['ALL_PASS']}]", flush=True)


if __name__ == "__main__":
    main()
