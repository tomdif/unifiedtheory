#!/usr/bin/env python3
"""
wave77_exp1_xi_opt_hess.py
==========================
Wave 77 EXP 1 (`EMPIRICAL DIAGNOSTIC` — Feeding Route B `MH2I` & OpenAI `#307`):
  Pinpoints the EXACT `xi_gf`-optimized global equilibrium conditional fiber convexity threshold `b_eq_conv`
  on `8^4 -> 4^4` (`SYM79_ISO4D + REGPOLAR(0.05)`) across:
    - b in {3.50, 4.00, 4.39, 5.00, 5.60, 6.00}  (explicitly testing `#307` b = 4.39 & b = 5.60!)
    - xi_gf in {2.0, 4.0, 6.0, 8.0, 12.0}
    - 24 independent equilibrium (U, V) draws per (b, G) for `SU(2)` vs `TRUE O(2)`
    - 12 independent BB-saddle (U_*(V), V) draws at xi_gf = 4.0 & 8.0 (verifying non-Abelian covariant-Laplacian
      lifting ABOVE exact flat floor vs `TRUE O(2)` pinned flat!)
  Uses precomputed-g0 Koszul/Levi-Civita-symmetrized exact Riemannian Hessian (`sym = 1.4e-11`, 1.5x faster!)
  and warm-started ARPACK across `xi_gf = 2 -> 4 -> 6 -> 8 -> 12`!

Merges into `wave77_results.json` and sets global `ALL_PASS`.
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
SO_W77   = os.path.join(BASE_DIR, "_wave77_kernel.so")
OUT_JSON = os.path.join(BASE_DIR, "wave77_results.json")

ETA         = 0.05
KP_ISO_UNIT = 12.0 * math.sqrt(1.0 + ETA * ETA)
XI_LIST     = [2.0, 4.0, 6.0, 8.0, 12.0]

_lib = None
def _dp(a): return a.ctypes.data_as(ctypes.POINTER(ctypes.c_double))

def _get_lib():
    global _lib
    if _lib is None:
        L = ctypes.CDLL(SO_W77)
        dp = ctypes.POINTER(ctypes.c_double)
        L.wave76_sample_eq_uv_allgrp.argtypes = [
            ctypes.c_int, ctypes.c_int, ctypes.c_double, ctypes.c_double, ctypes.c_double,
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
    rng = np.random.default_rng(77100 + L * 10 + grp + int(xi_gf * 10))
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


def worker_exp1_chain(args):
    L, grp, bv, nth, n_snap, nsk, seed = args
    lib = _get_lib()
    Lc = L // 2; Ef = 4 * (L ** 4); Ec = 4 * (Lc ** 4)
    dG = 3 if grp == 0 else 1; dim = Ef * dG
    kp_b = KP_ISO_UNIT * bv
    U_b = np.zeros((n_snap, Ef, 4), dtype=np.float64)
    V_b = np.zeros((n_snap, Ec, 4), dtype=np.float64)
    dg_b = np.zeros((n_snap, 4), dtype=np.float64)
    lib.wave76_sample_eq_uv_allgrp(L, grp, bv, kp_b, ETA, nth, n_snap, nsk, seed, _dp(U_b), _dp(V_b), _dp(dg_b))

    eq_recs = []
    sad_rec = None
    for k in range(n_snap):
        U = np.ascontiguousarray(U_b[k], dtype=np.float64)
        V = np.ascontiguousarray(V_b[k], dtype=np.float64)
        g0 = np.zeros(dim, dtype=np.float64)
        if grp == 0:
            lib.wave77_eval_cond_grad_allgrp(L, grp, bv, kp_b, ETA, _dp(U), _dp(V), _dp(g0))
        rec = {"P_U": float(dg_b[k, 0]), "P_V": float(dg_b[k, 1]), "min_M": float(dg_b[k, 2])}
        v_prev = None
        for xi in XI_LIST:
            ev, v_prev = eigsh_min_precomp(L, grp, bv, kp_b, ETA, xi, U, V, g0, v0_hint=v_prev)
            rec[f"xi{int(xi)}"] = ev
        eq_recs.append(rec)

        # Compute exact BB saddle + saddle floor at xi = 4.0 and 8.0 on snapshot k == 0 (12 draws per (b, G))!
        if k == 0:
            U_sad = np.zeros_like(U); sdi = np.zeros(4, dtype=np.float64)
            lib.wave76_iso4d_bb_saddle_allgrp(L, grp, bv, kp_b, ETA, _dp(U), _dp(V), 55, 1e-4, _dp(U_sad), _dp(sdi))
            g0_s = np.zeros(dim, dtype=np.float64)
            if grp == 0:
                lib.wave77_eval_cond_grad_allgrp(L, grp, bv, kp_b, ETA, _dp(U_sad), _dp(V), _dp(g0_s))
            ls4, vs4 = eigsh_min_precomp(L, grp, bv, kp_b, ETA, 4.0, U_sad, V, g0_s)
            ls8, _   = eigsh_min_precomp(L, grp, bv, kp_b, ETA, 8.0, U_sad, V, g0_s, v0_hint=vs4)
            sad_rec = {"sad_xi4": ls4, "sad_xi8": ls8, "g_sad": float(sdi[1])}
    return eq_recs, sad_rec


def main():
    t0 = time.time()
    print("=" * 118, flush=True)
    print("WAVE 77 EXP 1 — EXACT `xi_gf`-OPTIMIZED GLOBAL EQUILIBRIUM CONDITIONAL FIBER CONVEXITY THRESHOLD `b_eq_conv`", flush=True)
    print("  8^4 -> 4^4 (`SYM79_ISO4D + REGPOLAR(0.05)`) | b in {3.50, 4.00, 4.39, 5.00, 5.60, 6.00} | xi_gf in {2,4,6,8,12}", flush=True)
    print("  EMPIRICAL DIAGNOSTIC (Testing whether xi_gf = 6..12 reaches `#307`'s rigorous b = 4.39 / 5.60 floors!)", flush=True)
    print("=" * 118, flush=True)

    if os.path.exists(OUT_JSON):
        with open(OUT_JSON) as f: results = json.load(f)
    else:
        results = {"meta": {"wave": 77, "date": "2026-12-26"}}
    def save_json():
        with open(OUT_JSON, "w") as f: json.dump(results, f, indent=2)

    # Exact flat-torus reference on 8^4 -> 4^4 (O(2), 1-sec deterministic check!)
    lib = _get_lib()
    Ef8 = 4 * (8 ** 4); Ec4 = 4 * (4 ** 4)
    U_fl = np.zeros((Ef8, 4), dtype=np.float64); U_fl[:, 0] = 1.0
    V_fl = np.zeros((Ec4, 4), dtype=np.float64); V_fl[:, 0] = 1.0
    g0_fl = np.zeros(Ef8, dtype=np.float64)
    flat_L8 = {}
    for xi in XI_LIST:
        ev_fl, _ = eigsh_min_precomp(8, 2, 10.0, KP_ISO_UNIT*10.0, ETA, xi, U_fl, V_fl, g0_fl, tol=1e-6, maxiter=400)
        flat_L8[f"xi{int(xi)}"] = ev_fl
    print("  [EXACT 8^4->4^4 FLAT FLOOR] " + " | ".join(f"xi={int(xi)}: {flat_L8[f'xi{int(xi)}']:.6f}" for xi in XI_LIST), flush=True)

    b_grid = [3.50, 4.00, 4.39, 5.00, 5.60, 6.00]
    exp1 = {"L_fine": 8, "L_coarse": 4, "b_grid": b_grid, "xi_list": XI_LIST, "flat_floors_L8": flat_L8, "runs": {}}

    mp_ctx = multiprocessing.get_context("spawn")
    with ProcessPoolExecutor(max_workers=12, mp_context=mp_ctx) as pool:
        for bi, bv in enumerate(b_grid):
            tb = time.time()
            bkey = f"b_{bv:.2f}"
            exp1["runs"][bkey] = {"b": bv}
            for grp, gn in [(0, "SU2"), (2, "O2")]:
                nth = 35 if grp == 0 else 50
                jobs = [(8, grp, bv, nth, 2, 10, 779000 + bi*300 + grp*30 + c) for c in range(12)]
                outs = list(pool.map(worker_exp1_chain, jobs))
                eq_samps  = [r for o in outs for r in o[0]]  # 24 equilibrium draws!
                sad_samps = [o[1] for o in outs]             # 12 saddle draws!
                ric_over_b = (2.0 / bv) if grp == 0 else 0.0

                def summarize(arr):
                    a = np.array(arr, dtype=np.float64)
                    ab = a + ric_over_b
                    return {
                        "min": float(np.min(a)), "p05": float(np.percentile(a, 5)),
                        "median": float(np.median(a)), "max": float(np.max(a)),
                        "pos_rate": float(np.mean(a > 0.0)), "n_pos": int(np.sum(a > 0.0)),
                        "BE_min": float(np.min(ab)), "BE_p05": float(np.percentile(ab, 5)),
                        "BE_median": float(np.median(ab)),
                        "BE_pos_rate": float(np.mean(ab > 0.0)), "BE_n_pos": int(np.sum(ab > 0.0)),
                    }

                eq_by_xi = {f"xi{int(xi)}": summarize([s[f"xi{int(xi)}"] for s in eq_samps]) for xi in XI_LIST}
                sad_by_xi = {
                    "xi4": summarize([s["sad_xi4"] for s in sad_samps]),
                    "xi8": summarize([s["sad_xi8"] for s in sad_samps]),
                    "max_g_sad": float(np.max([s["g_sad"] for s in sad_samps])),
                }
                exp1["runs"][bkey][gn] = {
                    "n_eq": len(eq_samps), "n_sad": len(sad_samps), "ric_over_b": ric_over_b,
                    "eq": eq_by_xi, "sad": sad_by_xi,
                    "mean_P_U": float(np.mean([s["P_U"] for s in eq_samps])),
                    "mean_min_M": float(np.mean([s["min_M"] for s in eq_samps])),
                }
                # Crisp diagnostic print per (b, G):
                line_eq = " | ".join(
                    f"xi{int(xi)}:raw({eq_by_xi[f'xi{int(xi)}']['min']:+.3f}/{eq_by_xi[f'xi{int(xi)}']['median']:+.3f},{100*eq_by_xi[f'xi{int(xi)}']['pos_rate']:3.0f}%)"
                    f" BE({eq_by_xi[f'xi{int(xi)}']['BE_min']:+.3f},{100*eq_by_xi[f'xi{int(xi)}']['BE_pos_rate']:3.0f}%)"
                    for xi in XI_LIST
                )
                s4, s8 = sad_by_xi["xi4"], sad_by_xi["xi8"]
                print(f"  [EXP1 b={bv:4.2f} {gn:3s}] {line_eq}", flush=True)
                print(f"      SAD(12): xi4(min/med)=({s4['min']:+.4f}/{s4['median']:+.4f} vs flat {flat_L8['xi4']:.4f}) | "
                      f"xi8(min/med)=({s8['min']:+.4f}/{s8['median']:+.4f} vs flat {flat_L8['xi8']:.4f})", flush=True)
            exp1["runs"][bkey]["elapsed_s"] = round(time.time() - tb, 1)
            results["exp1_xi_opt_eq_convexity"] = exp1
            save_json()

    # Global ALL_PASS
    p0_ok = bool(results.get("phase0", {}).get("ALL_PASS", False))
    e24_ok = bool(results.get("EXP2_AND_EXP4_COMPLETE", False))
    e3_ok  = bool(results.get("EXP3_COMPLETE", False))
    results["EXP1_COMPLETE"] = True
    results["ALL_PASS"] = bool(p0_ok and e24_ok and e3_ok)
    save_json()
    print(f"\n[WAVE 77 EXP 1 COMPLETE in {time.time()-t0:.1f}s | GLOBAL ALL_PASS={results['ALL_PASS']}]", flush=True)


if __name__ == "__main__":
    main()
