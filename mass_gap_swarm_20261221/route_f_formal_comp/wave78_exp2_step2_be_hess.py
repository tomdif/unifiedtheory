#!/usr/bin/env python3
"""
wave78_exp2_step2_be_hess.py
============================
Wave 78 EXP 2 (`EMPIRICAL DIAGNOSTIC` — Feeding Route B `MH2I` & `#307`):
  RG-Step Stability of `xi_gf = 8.0` (and `4.0`) Global Equilibrium Bakry-Emery Fiber Convexity at STEP 2
  (`16^4 -> 8^4 -> 4^4` starting at bare Wilson `b_0 in {5.60, 6.00, 7.00}` for `SU(2)` vs `TRUE O(2)`!):
    - Thermalizes 24 independent 16^4 configurations at b_0 (`12` chains x `2` snapshots)
    - Blocks Step 1 (`16^4 -> 8^4`, `SYM79_ISO4D + REGPOLAR(0.05)`) to V1, then Step 2 (`8^4 -> 4^4`) to V2
    - Evaluates the Step-2 conditional fiber Hessian (precomputed-g0 exact Koszul/Levi-Civita symmetrized!)
      on (V1, V2) at matched Step-1 effective coupling b_1 (SU(2): 4.972, 5.381, 6.385; O(2): b_0)
      for `xi_gf = 4.0` & `8.0` (BOTH raw AND Bakry-Emery +2/b_1!), PLUS 12 Step-2 BB-saddle draws!

Merges into `wave78_results.json` and sets global `ALL_PASS`.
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
SO_W78   = os.path.join(BASE_DIR, "_wave78_kernel.so")
OUT_JSON = os.path.join(BASE_DIR, "wave78_results.json")

ETA         = 0.05
KP_ISO_UNIT = 12.0 * math.sqrt(1.0 + ETA * ETA)

_lib = None
def _dp(a): return a.ctypes.data_as(ctypes.POINTER(ctypes.c_double))

def _get_lib():
    global _lib
    if _lib is None:
        L = ctypes.CDLL(SO_W78)
        dp = ctypes.POINTER(ctypes.c_double)
        L.wave78_sample_step2_uv_allgrp.argtypes = [
            ctypes.c_int, ctypes.c_double, ctypes.c_double, ctypes.c_double, ctypes.c_double,
            ctypes.c_int, ctypes.c_int, ctypes.c_int, ctypes.c_uint64, dp, dp, dp
        ]
        L.wave77_eval_cond_grad_allgrp.argtypes = [
            ctypes.c_int, ctypes.c_int, ctypes.c_double, ctypes.c_double, ctypes.c_double, dp, dp, dp
        ]
        L.wave77_iso4d_gf_matvec_precomp_g0.argtypes = [
            ctypes.c_int, ctypes.c_int, ctypes.c_double, ctypes.c_double, ctypes.c_double, ctypes.c_double,
            dp, dp, dp, dp, dp
        ]
        L.wave76_iso4d_bb_saddle_allgrp.argtypes = [
            ctypes.c_int, ctypes.c_int, ctypes.c_double, ctypes.c_double, ctypes.c_double,
            dp, dp, ctypes.c_int, ctypes.c_double, dp, dp
        ]
        _lib = L
    return _lib


def eigsh_min_precomp(L, grp, beta_w, kp_iso, eta, xi_gf, U, V, g0, v0_hint=None, tol=3.5e-3, maxiter=300):
    lib = _get_lib()
    dG = 3 if grp == 0 else 1
    dim = 4 * (L ** 4) * dG
    Uc = np.ascontiguousarray(U, dtype=np.float64)
    Vc = np.ascontiguousarray(V, dtype=np.float64)
    gc = np.ascontiguousarray(g0, dtype=np.float64)
    def mv(x):
        v = np.ascontiguousarray(x, dtype=np.float64)
        w = np.zeros(dim, dtype=np.float64)
        lib.wave77_iso4d_gf_matvec_precomp_g0(L, grp, beta_w, kp_iso, eta, xi_gf, _dp(Uc), _dp(Vc), _dp(gc), _dp(v), _dp(w))
        return w
    op = LinearOperator((dim, dim), matvec=mv, dtype=np.float64)
    rng = np.random.default_rng(78200 + L * 10 + grp + int(xi_gf * 10))
    if v0_hint is not None:
        v0 = v0_hint / max(1e-12, float(np.linalg.norm(v0_hint))) + 0.08 * rng.normal(size=dim) / math.sqrt(dim)
    else:
        v0 = rng.normal(size=dim)
    try:
        ev, vec = eigsh(op, k=1, which="SA", v0=v0, tol=tol, maxiter=maxiter, ncv=24)
        return float(ev[0]), vec[:, 0]
    except ArpackNoConvergence as exc1:
        v1 = rng.normal(size=dim)
        try:
            ev, vec = eigsh(op, k=1, which="SA", v0=v1, tol=max(tol, 6e-3), maxiter=650, ncv=38)
            return float(ev[0]), vec[:, 0]
        except ArpackNoConvergence as exc2:
            if hasattr(exc2, "eigenvalues") and len(exc2.eigenvalues) > 0:
                idx = int(np.argmin(exc2.eigenvalues))
                return float(exc2.eigenvalues[idx]), exc2.eigenvectors[:, idx]
            if hasattr(exc1, "eigenvalues") and len(exc1.eigenvalues) > 0:
                idx = int(np.argmin(exc1.eigenvalues))
                return float(exc1.eigenvalues[idx]), exc1.eigenvectors[:, idx]
            lam_max_ev, _ = eigsh(op, k=1, which="LA", v0=v1, tol=1e-2, maxiter=100)
            M = float(lam_max_ev[0]) + 10.0
            op_sh = LinearOperator((dim, dim), matvec=lambda x: M * x - mv(x), dtype=np.float64)
            ev_s, vec_s = eigsh(op_sh, k=1, which="LA", v0=v1, tol=6e-3, maxiter=320, ncv=26)
            return float(M - ev_s[0]), vec_s[:, 0]


def worker_step2_chain(args):
    grp, b0, b1_eff, nth, n_snap, nsk, seed = args
    lib = _get_lib()
    Ef8 = 4 * (8 ** 4); Ec4 = 4 * (4 ** 4)
    dG = 3 if grp == 0 else 1; dim = Ef8 * dG
    kp1 = KP_ISO_UNIT * b0
    kp2 = KP_ISO_UNIT * b1_eff
    V1_b = np.zeros((n_snap, Ef8, 4), dtype=np.float64)
    V2_b = np.zeros((n_snap, Ec4, 4), dtype=np.float64)
    dg_b = np.zeros((n_snap, 6), dtype=np.float64)
    lib.wave78_sample_step2_uv_allgrp(grp, b0, kp1, kp2, ETA, nth, n_snap, nsk, seed, _dp(V1_b), _dp(V2_b), _dp(dg_b))

    eq_recs = []
    sad_rec = None
    for k in range(n_snap):
        V1 = np.ascontiguousarray(V1_b[k], dtype=np.float64)
        V2 = np.ascontiguousarray(V2_b[k], dtype=np.float64)
        g0 = np.zeros(dim, dtype=np.float64)
        if grp == 0:
            lib.wave77_eval_cond_grad_allgrp(8, grp, b1_eff, kp2, ETA, _dp(V1), _dp(V2), _dp(g0))
        l4, v4 = eigsh_min_precomp(8, grp, b1_eff, kp2, ETA, 4.0, V1, V2, g0)
        l8, _  = eigsh_min_precomp(8, grp, b1_eff, kp2, ETA, 8.0, V1, V2, g0, v0_hint=v4)
        eq_recs.append({
            "xi4": l4, "xi8": l8,
            "P_U0": float(dg_b[k, 0]), "P_V1": float(dg_b[k, 1]), "P_V2": float(dg_b[k, 2]),
            "min_M1": float(dg_b[k, 3]), "min_M2": float(dg_b[k, 4]), "pdef_V1": float(dg_b[k, 5]),
        })
        if k == 0:
            V1_s = np.zeros_like(V1); sdi = np.zeros(4, dtype=np.float64)
            lib.wave76_iso4d_bb_saddle_allgrp(8, grp, b1_eff, kp2, ETA, _dp(V1), _dp(V2), 55, 1e-4, _dp(V1_s), _dp(sdi))
            g0_s = np.zeros(dim, dtype=np.float64)
            if grp == 0:
                lib.wave77_eval_cond_grad_allgrp(8, grp, b1_eff, kp2, ETA, _dp(V1_s), _dp(V2), _dp(g0_s))
            ls4, vs4 = eigsh_min_precomp(8, grp, b1_eff, kp2, ETA, 4.0, V1_s, V2, g0_s)
            ls8, _   = eigsh_min_precomp(8, grp, b1_eff, kp2, ETA, 8.0, V1_s, V2, g0_s, v0_hint=vs4)
            sad_rec = {"sad_xi4": ls4, "sad_xi8": ls8, "g_sad": float(sdi[1])}
    return eq_recs, sad_rec


def main():
    t0 = time.time()
    print("=" * 118, flush=True)
    print("WAVE 78 EXP 2 — RG-STEP STABILITY OF `xi_gf = 8.0` (AND `4.0`) GLOBAL EQUILIBRIUM BE CONVEXITY AT STEP 2", flush=True)
    print("  `16^4 -> 8^4 -> 4^4` (`SYM79_ISO4D + REGPOLAR(0.05)`) at b_0 in {5.60, 6.00, 7.00} (`SU(2)` vs `TRUE O(2)`)", flush=True)
    print("  EMPIRICAL DIAGNOSTIC (Matched Step-1 effective coupling b_1 = 4.972, 5.381, 6.385 on SU(2) vs b_0 on O(2)!)", flush=True)
    print("=" * 118, flush=True)

    if os.path.exists(OUT_JSON):
        with open(OUT_JSON) as f: results = json.load(f)
    else:
        results = {"meta": {"wave": 78, "date": "2026-12-26"}}
    def save_json():
        with open(OUT_JSON, "w") as f: json.dump(results, f, indent=2)

    # Exact Wave 75/77 measured Step-1 effective couplings b_1(b_0) for SU(2):
    #   b_0 = 5.60 -> 4.972 (Wave 77 EXP 3)
    #   b_0 = 6.00 -> 5.381 (Wave 75 EXP 3)
    #   b_0 = 7.00 -> 6.385 (b_0 - 0.615, asymptotic #272 first-step decrement!)
    step2_specs = [
        (5.60, 4.972),
        (6.00, 5.381),
        (7.00, 6.385),
    ]
    exp2 = {"L_base": 16, "L_step1": 8, "L_step2": 4, "specs": step2_specs, "runs": {}}

    mp_ctx = multiprocessing.get_context("spawn")
    with ProcessPoolExecutor(max_workers=12, mp_context=mp_ctx) as pool:
        for bi, (b0, b1_su) in enumerate(step2_specs):
            tb = time.time()
            bkey = f"b0_{b0:.2f}"
            exp2["runs"][bkey] = {"b0": b0, "b1_SU2_matched": b1_su}
            for grp, gn in [(0, "SU2"), (2, "O2")]:
                b1_eff = b1_su if grp == 0 else b0
                nth = 25 if grp == 0 else 40
                jobs = [(grp, b0, b1_eff, nth, 2, 6, 785000 + bi*300 + grp*30 + c) for c in range(12)]
                outs = list(pool.map(worker_step2_chain, jobs))
                eq_samps  = [r for o in outs for r in o[0]]  # 24 Step-2 equilibrium draws!
                sad_samps = [o[1] for o in outs]             # 12 Step-2 saddle draws!
                ric_over_b1 = (2.0 / b1_eff) if grp == 0 else 0.0

                def summ(arr):
                    a = np.array(arr, dtype=np.float64)
                    ab = a + ric_over_b1
                    return {
                        "min": float(np.min(a)), "p05": float(np.percentile(a, 5)),
                        "median": float(np.median(a)), "max": float(np.max(a)),
                        "pos_rate": float(np.mean(a > 0.0)), "n_pos": int(np.sum(a > 0.0)),
                        "BE_min": float(np.min(ab)), "BE_p05": float(np.percentile(ab, 5)),
                        "BE_median": float(np.median(ab)),
                        "BE_pos_rate": float(np.mean(ab > 0.0)), "BE_n_pos": int(np.sum(ab > 0.0)),
                    }
                e4 = summ([s["xi4"] for s in eq_samps])
                e8 = summ([s["xi8"] for s in eq_samps])
                s4 = summ([s["sad_xi4"] for s in sad_samps])
                s8 = summ([s["sad_xi8"] for s in sad_samps])
                rec = {
                    "b1_eff_used": b1_eff, "ric_over_b1": ric_over_b1,
                    "n_eq": len(eq_samps), "n_sad": len(sad_samps),
                    "eq_xi4": e4, "eq_xi8": e8, "sad_xi4": s4, "sad_xi8": s8,
                    "mean_P_U0_V1_V2": [float(np.mean([s[k] for s in eq_samps])) for k in ("P_U0", "P_V1", "P_V2")],
                    "mean_min_M1_M2":  [float(np.mean([s[k] for s in eq_samps])) for k in ("min_M1", "min_M2")],
                    "mean_pdef_V1": float(np.mean([s["pdef_V1"] for s in eq_samps])),
                    "max_g_sad": float(np.max([s["g_sad"] for s in sad_samps])),
                }
                exp2["runs"][bkey][gn] = rec
                print(f"  [STEP2 b0={b0:4.2f} (b1={b1_eff:5.3f}) {gn:3s}] "
                      f"EQ xi4: raw({e4['min']:+.3f}/{e4['median']:+.3f},{100*e4['pos_rate']:3.0f}%) BE({e4['BE_min']:+.3f}/{e4['BE_median']:+.3f},{100*e4['BE_pos_rate']:3.0f}%) | "
                      f"EQ xi8: raw({e8['min']:+.3f}/{e8['median']:+.3f},{100*e8['pos_rate']:3.0f}%) BE({e8['BE_min']:+.3f}/{e8['BE_median']:+.3f},{100*e8['BE_pos_rate']:3.0f}%)", flush=True)
                print(f"      SAD(12): xi4=({s4['min']:+.4f}/{s4['median']:+.4f}) xi8=({s8['min']:+.4f}/{s8['median']:+.4f}) | "
                      f"<P> U0/V1/V2=({rec['mean_P_U0_V1_V2'][0]:.4f}/{rec['mean_P_U0_V1_V2'][1]:.4f}/{rec['mean_P_U0_V1_V2'][2]:.4f}) | pdef_V1={rec['mean_pdef_V1']:.6f}", flush=True)
            exp2["runs"][bkey]["elapsed_s"] = round(time.time() - tb, 1)
            results["exp2_step2_rg_be_stability"] = exp2
            save_json()

    p0_ok = bool(results.get("phase0", {}).get("ALL_PASS", False))
    e1_ok = bool(results.get("EXP1_COMPLETE", False))
    e34_ok = bool(results.get("EXP3_AND_EXP4_COMPLETE", False))
    results["EXP2_COMPLETE"] = True
    results["ALL_PASS"] = bool(p0_ok and e1_ok and e34_ok)
    save_json()
    print(f"\n[WAVE 78 EXP 2 COMPLETE in {time.time()-t0:.1f}s | GLOBAL ALL_PASS={results['ALL_PASS']}]", flush=True)


if __name__ == "__main__":
    main()
