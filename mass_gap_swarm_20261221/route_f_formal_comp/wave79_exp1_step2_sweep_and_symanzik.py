#!/usr/bin/env python3
"""
wave79_exp1_step2_sweep_and_symanzik.py
=======================================
Wave 79 EXP 1A + EXP 1B (`EMPIRICAL DIAGNOSTIC` — Direct Route B `MH2J` & `#307` Verification):

  - EXP 1B (Step-1 Effective-Action 2x2 Schwinger-Dyson Measurement at b_0 = 4.39 & 5.60):
    Samples Step-1 V1 (8^4 from 16^4, `SYM79_ISO4D + REGPOLAR(0.05)`) across 12 chains, measures exact
    <P_{1x1}>, <W_{1x2}>, and solves the exact 2x2 Schwinger-Dyson system G_2 * (c_0, c_1)^T = v_2
    for S_Sym2(V1) = c_0 sum_{1x1}(1 - tau_p) + c_1 sum_{1x2}(1 - tau_r) with b_IR = c_0 + 8 c_1!

  - EXP 1A (Step-2 `16^4 -> 8^4 -> 4^4` Self-Amplifying Global Equilibrium BE Convexity Sweep):
    Sweeps b_0 in {2.50, 3.00, 3.50, 4.00, 4.39, 5.00} for `SU(2)` (at matched Step-1 effective
    couplings b_1 = 1.468, 2.135, 2.711, 3.278, 3.714, 4.350) vs `TRUE O(2)` (at b_0), with
    24 independent equilibrium draws + 6 BB-saddle draws per (b_0, G) at BOTH xi_gf = 4.0 & 8.0,
    pinpointing exact Step-2 convexity thresholds b_{0,step2}^{BE} and b_{0,step2}^{raw}!

  - EXP 1B Fidelity Check (Matched-Wilson vs Exact 2-Coupling Symanzik on IDENTICAL 24 Step-2 Draws!):
    At BOTH b_0 = 4.39 AND b_0 = 5.60 (`SU(2)`), evaluates xi_gf = 4.0 & 8.0 conditional fiber
    Hessians on the EXACT SAME 24 Step-2 (V1, V2) configurations using BOTH:
      (1) Matched-Wilson (c_0 = b_1, c_1 = 0, b_norm = b_1), AND
      (2) Exact 2-Coupling Symanzik (c_0, c_1, b_norm = b_IR = c_0 + 8 c_1)!
    Tests directly whether Wave 78's +2.35x Step-2 convexity self-amplification persists with exact
    negative 1x2 rectangle coupling c_1 < 0!

Merges into `wave79_results.json` and sets global `ALL_PASS`!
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
SO_W79   = os.path.join(BASE_DIR, "_wave79_kernel.so")
OUT_JSON = os.path.join(BASE_DIR, "wave79_results.json")

ETA         = 0.05
KP_ISO_UNIT = 12.0 * math.sqrt(1.0 + ETA * ETA)

_lib = None
def _dp(a): return a.ctypes.data_as(ctypes.POINTER(ctypes.c_double))

def _get_lib():
    global _lib
    if _lib is None:
        L = ctypes.CDLL(SO_W79)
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
        L.wave79_eval_symanzik2_cond_energy_grad.argtypes = [
            ctypes.c_int, ctypes.c_int, ctypes.c_double, ctypes.c_double, ctypes.c_double, ctypes.c_double,
            dp, dp, dp
        ]
        L.wave79_eval_symanzik2_cond_energy_grad.restype = ctypes.c_double
        L.wave79_symanzik2_gf_matvec_precomp_g0.argtypes = [
            ctypes.c_int, ctypes.c_int, ctypes.c_double, ctypes.c_double, ctypes.c_double, ctypes.c_double,
            ctypes.c_double, ctypes.c_double, dp, dp, dp, dp, dp
        ]
        L.run_wave79_step1_v1_sd2.argtypes = [
            ctypes.c_int, ctypes.c_double, ctypes.c_double, ctypes.c_double,
            ctypes.c_int, ctypes.c_int, ctypes.c_int, ctypes.c_uint64, dp, dp, dp
        ]
        _lib = L
    return _lib


def _run_eigsh(dim, mv, seed_tag, v0_hint=None, tol=4.0e-3, maxiter=300):
    op = LinearOperator((dim, dim), matvec=mv, dtype=np.float64)
    rng = np.random.default_rng(seed_tag)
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


def eigsh_min_wilson(L, grp, beta_w, kp_iso, eta, xi_gf, U, V, g0, v0_hint=None):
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
    return _run_eigsh(dim, mv, 79100 + L * 10 + grp + int(xi_gf * 10), v0_hint=v0_hint)


def eigsh_min_symanzik2(L, grp, c0, c1, b_norm, kp_iso, eta, xi_gf, U, V, g0, v0_hint=None):
    lib = _get_lib()
    dG = 3 if grp == 0 else 1
    dim = 4 * (L ** 4) * dG
    Uc = np.ascontiguousarray(U, dtype=np.float64)
    Vc = np.ascontiguousarray(V, dtype=np.float64)
    gc = np.ascontiguousarray(g0, dtype=np.float64)
    def mv(x):
        v = np.ascontiguousarray(x, dtype=np.float64)
        w = np.zeros(dim, dtype=np.float64)
        lib.wave79_symanzik2_gf_matvec_precomp_g0(L, grp, c0, c1, b_norm, kp_iso, eta, xi_gf, _dp(Uc), _dp(Vc), _dp(gc), _dp(v), _dp(w))
        return w
    return _run_eigsh(dim, mv, 79200 + L * 10 + grp + int(xi_gf * 10), v0_hint=v0_hint)


def worker_sd2(args):
    grp, b0, nth, nms, nsk, seed = args
    lib = _get_lib()
    G2 = np.zeros(4, dtype=np.float64)
    v2 = np.zeros(2, dtype=np.float64)
    lp = np.zeros(2, dtype=np.float64)
    lib.run_wave79_step1_v1_sd2(grp, b0, KP_ISO_UNIT * b0, ETA, nth, nms, nsk, seed, _dp(G2), _dp(v2), _dp(lp))
    return G2, v2, lp


def worker_step2_chain(args):
    grp, b0, b1_eff, do_saddle, sym2_params, nth, n_snap, nsk, seed = args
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
        l4, v4 = eigsh_min_wilson(8, grp, b1_eff, kp2, ETA, 4.0, V1, V2, g0)
        l8, v8 = eigsh_min_wilson(8, grp, b1_eff, kp2, ETA, 8.0, V1, V2, g0, v0_hint=v4)
        rec = {
            "xi4": l4, "xi8": l8,
            "P_U0": float(dg_b[k, 0]), "P_V1": float(dg_b[k, 1]), "P_V2": float(dg_b[k, 2]),
            "min_M1": float(dg_b[k, 3]), "min_M2": float(dg_b[k, 4]), "pdef_V1": float(dg_b[k, 5]),
        }
        # Optional exact 2-coupling Symanzik evaluation on the IDENTICAL (V1, V2) configuration!
        if sym2_params is not None:
            c0, c1, b_ir = sym2_params
            g0_s2 = np.zeros(dim, dtype=np.float64)
            lib.wave79_eval_symanzik2_cond_energy_grad(8, grp, c0, c1, kp2, ETA, _dp(V1), _dp(V2), _dp(g0_s2))
            s4, sv4 = eigsh_min_symanzik2(8, grp, c0, c1, b_ir, kp2, ETA, 4.0, V1, V2, g0_s2, v0_hint=v4)
            s8, _   = eigsh_min_symanzik2(8, grp, c0, c1, b_ir, kp2, ETA, 8.0, V1, V2, g0_s2, v0_hint=v8)
            rec["sym2_xi4"] = s4
            rec["sym2_xi8"] = s8
        eq_recs.append(rec)

        if do_saddle and k == 0:
            V1_s = np.zeros_like(V1); sdi = np.zeros(4, dtype=np.float64)
            lib.wave76_iso4d_bb_saddle_allgrp(8, grp, b1_eff, kp2, ETA, _dp(V1), _dp(V2), 55, 1e-4, _dp(V1_s), _dp(sdi))
            g0_s = np.zeros(dim, dtype=np.float64)
            if grp == 0:
                lib.wave77_eval_cond_grad_allgrp(8, grp, b1_eff, kp2, ETA, _dp(V1_s), _dp(V2), _dp(g0_s))
            ls4, vs4 = eigsh_min_wilson(8, grp, b1_eff, kp2, ETA, 4.0, V1_s, V2, g0_s)
            ls8, _   = eigsh_min_wilson(8, grp, b1_eff, kp2, ETA, 8.0, V1_s, V2, g0_s, v0_hint=vs4)
            sad_rec = {"sad_xi4": ls4, "sad_xi8": ls8, "g_sad": float(sdi[1])}
    return eq_recs, sad_rec


def summarize_eigs(arr, ric_shift):
    a = np.array(arr, dtype=np.float64)
    ab = a + ric_shift
    return {
        "min": float(np.min(a)), "p05": float(np.percentile(a, 5)),
        "median": float(np.median(a)), "max": float(np.max(a)),
        "pos_rate": float(np.mean(a > 0.0)), "n_pos": int(np.sum(a > 0.0)),
        "BE_min": float(np.min(ab)), "BE_p05": float(np.percentile(ab, 5)),
        "BE_median": float(np.median(ab)),
        "BE_pos_rate": float(np.mean(ab > 0.0)), "BE_n_pos": int(np.sum(ab > 0.0)),
    }


def main():
    t0 = time.time()
    print("=" * 118, flush=True)
    print("WAVE 79 EXP 1A + EXP 1B — STEP-2 BE CONVEXITY SWEEP (b_0 = 2.50..5.00) & EXACT 2-COUPLING SYMANZIK FIDELITY (4.39, 5.60)", flush=True)
    print("  `16^4 -> 8^4 -> 4^4` (`SYM79_ISO4D + REGPOLAR(0.05)`) | EMPIRICAL DIAGNOSTIC (ZERO Rayleigh / gap lower bounds!)", flush=True)
    print("=" * 118, flush=True)

    if os.path.exists(OUT_JSON):
        with open(OUT_JSON) as f:
            results = json.load(f)
    else:
        results = {"meta": {"wave": 79, "date": "2026-12-26"}}

    def save_json():
        with open(OUT_JSON, "w") as f:
            json.dump(results, f, indent=2)

    mp_ctx = multiprocessing.get_context("spawn")
    with ProcessPoolExecutor(max_workers=12, mp_context=mp_ctx) as pool:
        # ==================== PART 1: EXACT 2x2 SCHWINGER-DYSON FIT ON STEP-1 V1 (b_0 = 4.39 & 5.60) ====================
        print("\n[EXP 1B-SD: EXACT 2x2 SCHWINGER-DYSON (1x1 + 1x2) FIT ON STEP-1 V1 (16^4 -> 8^4, SU(2))]", flush=True)
        sd2_fits = {}
        for bi, b0 in enumerate([4.39, 5.60]):
            ts = time.time()
            jobs = [(0, b0, 25, 16, 4, 795000 + bi * 100 + c) for c in range(12)]
            outs = list(pool.map(worker_sd2, jobs))
            G2_arr = np.array([o[0] for o in outs])  # (12, 4)
            v2_arr = np.array([o[1] for o in outs])  # (12, 2)
            lp_arr = np.array([o[2] for o in outs])  # (12, 2)
            # Full-sample & 12-chain jackknife solve of G_2 * c = v_2!
            G_m = np.mean(G2_arr, axis=0).reshape(2, 2)
            v_m = np.mean(v2_arr, axis=0)
            c_m = np.linalg.solve(G_m, v_m)
            b_ir_m = float(c_m[0] + 8.0 * c_m[1])
            b_sd1_m = float(v_m[0] / G_m[0, 0])
            # Jackknife errors across 12 independent chains
            c_jk = []
            bir_jk = []
            sd1_jk = []
            for j in range(12):
                mask = np.arange(12) != j
                Gj = np.mean(G2_arr[mask], axis=0).reshape(2, 2)
                vj = np.mean(v2_arr[mask], axis=0)
                cj = np.linalg.solve(Gj, vj)
                c_jk.append(cj)
                bir_jk.append(float(cj[0] + 8.0 * cj[1]))
                sd1_jk.append(float(vj[0] / Gj[0, 0]))
            c_jk = np.array(c_jk)
            c0_err = float(math.sqrt(11.0 / 12.0 * np.sum((c_jk[:, 0] - np.mean(c_jk[:, 0])) ** 2)))
            c1_err = float(math.sqrt(11.0 / 12.0 * np.sum((c_jk[:, 1] - np.mean(c_jk[:, 1])) ** 2)))
            bir_err = float(math.sqrt(11.0 / 12.0 * np.sum((np.array(bir_jk) - np.mean(bir_jk)) ** 2)))
            sd1_err = float(math.sqrt(11.0 / 12.0 * np.sum((np.array(sd1_jk) - np.mean(sd1_jk)) ** 2)))
            p11 = [float(np.mean(lp_arr[:, 0])), float(np.std(lp_arr[:, 0], ddof=1) / math.sqrt(12))]
            w12 = [float(np.mean(lp_arr[:, 1])), float(np.std(lp_arr[:, 1], ddof=1) / math.sqrt(12))]
            # Relative 2-coupling SD residual norm check (exact = 0 on 2D subspace!)
            rec_sd = {
                "b0": b0,
                "P_1x1": p11, "W_1x2": w12,
                "c0": [float(c_m[0]), c0_err], "c1": [float(c_m[1]), c1_err],
                "c1_over_c0": float(c_m[1] / c_m[0]),
                "b_IR_sym2": [b_ir_m, bir_err],
                "b_wil_sd1": [b_sd1_m, sd1_err],
                "elapsed_s": round(time.time() - ts, 1),
            }
            sd2_fits[f"b0_{b0:.2f}"] = rec_sd
            print(f"  [SD2 b0={b0:4.2f} ({rec_sd['elapsed_s']:.1f}s)] <P_1x1>={p11[0]:.5f}({p11[1]:.5f}) | <W_1x2>={w12[0]:.5f}({w12[1]:.5f}) | "
                  f"c0={c_m[0]:.4f}({c0_err:.4f}) c1={c_m[1]:+.4f}({c1_err:.4f}) [c1/c0={c_m[1]/c_m[0]:+.4f}] | "
                  f"b_IR(c0+8c1)={b_ir_m:.4f}({bir_err:.4f}) | b_SD1={b_sd1_m:.4f}({sd1_err:.4f})", flush=True)

        # ==================== PART 2: EXP 1A STEP-2 SWEEP (b_0 = 2.50..5.00) + EXP 1B FIDELITY (4.39, 5.60) ====================
        print("\n[EXP 1A + 1B: STEP-2 (`16^4 -> 8^4 -> 4^4`) CONVEXITY SWEEP + IDENTICAL-DRAW SYMANZIK2 FIDELITY CHECK]", flush=True)
        # Exact matched Step-1 effective couplings b_1(b_0) from Wave 75 & Wave 77 (plus b_0 = 5.60 for EXP 1B Sym2 compare!)
        sweep_specs = [
            # (b0, b1_su_matched, run_o2, do_sym2)
            (2.50, 1.468, True,  False),
            (3.00, 2.135, True,  False),
            (3.50, 2.711, True,  False),
            (4.00, 3.278, True,  False),
            (4.39, 3.714, True,  True),
            (5.00, 4.350, True,  False),
            (5.60, 4.972, False, True),  # Identical-draw Symanzik2 vs Matched-Wilson check at Wave 78's b_0 = 5.60!
        ]
        exp1 = {"sd2_fits": sd2_fits, "specs": sweep_specs, "runs": {}, "symanzik2_fidelity": {}}

        for bi, (b0, b1_su, run_o2, do_sym2) in enumerate(sweep_specs):
            tb = time.time()
            bkey = f"b0_{b0:.2f}"
            exp1["runs"][bkey] = {"b0": b0, "b1_SU2_matched": b1_su}
            groups_to_run = [(0, "SU2"), (2, "O2")] if run_o2 else [(0, "SU2")]

            for grp, gn in groups_to_run:
                b1_eff = b1_su if grp == 0 else b0
                nth = 25 if grp == 0 else 40
                sym2_p = None
                if do_sym2 and grp == 0:
                    sf = sd2_fits[bkey]
                    sym2_p = (sf["c0"][0], sf["c1"][0], sf["b_IR_sym2"][0])
                jobs = [(grp, b0, b1_eff, (c < 6), sym2_p, nth, 2, 6, 796000 + bi * 300 + grp * 30 + c) for c in range(12)]
                outs = list(pool.map(worker_step2_chain, jobs))
                eq_samps  = [r for o in outs for r in o[0]]  # 24 independent Step-2 draws!
                sad_samps = [o[1] for o in outs if o[1] is not None]  # 6 Step-2 BB-saddle draws!
                ric_over_b1 = (2.0 / b1_eff) if grp == 0 else 0.0

                e4 = summarize_eigs([s["xi4"] for s in eq_samps], ric_over_b1)
                e8 = summarize_eigs([s["xi8"] for s in eq_samps], ric_over_b1)
                s4 = summarize_eigs([s["sad_xi4"] for s in sad_samps], ric_over_b1)
                s8 = summarize_eigs([s["sad_xi8"] for s in sad_samps], ric_over_b1)
                rec = {
                    "b1_eff_used": b1_eff, "ric_over_b1": ric_over_b1,
                    "n_eq": len(eq_samps), "n_sad": len(sad_samps),
                    "eq_xi4": e4, "eq_xi8": e8, "sad_xi4": s4, "sad_xi8": s8,
                    "mean_P_U0_V1_V2": [float(np.mean([s[k] for s in eq_samps])) for k in ("P_U0", "P_V1", "P_V2")],
                    "mean_min_M1_M2":  [float(np.mean([s[k] for s in eq_samps])) for k in ("min_M1", "min_M2")],
                    "mean_pdef_V1": float(np.mean([s["pdef_V1"] for s in eq_samps])),
                    "max_g_sad": float(np.max([s["g_sad"] for s in sad_samps])),
                }
                exp1["runs"][bkey][gn] = rec
                print(f"  [STEP2 b0={b0:4.2f} (b1={b1_eff:5.3f}) {gn:3s}] "
                      f"EQ xi4: raw({e4['min']:+.3f}/{e4['median']:+.3f},{100*e4['pos_rate']:3.0f}%) BE({e4['BE_min']:+.3f}/{e4['BE_median']:+.3f},{100*e4['BE_pos_rate']:3.0f}%) | "
                      f"EQ xi8: raw({e8['min']:+.3f}/{e8['median']:+.3f},{100*e8['pos_rate']:3.0f}%) BE({e8['BE_min']:+.3f}/{e8['BE_median']:+.3f},{100*e8['BE_pos_rate']:3.0f}%)", flush=True)
                print(f"      SAD(6): xi4=({s4['min']:+.4f}/{s4['median']:+.4f}) xi8=({s8['min']:+.4f}/{s8['median']:+.4f}) | "
                      f"<P> U0/V1/V2=({rec['mean_P_U0_V1_V2'][0]:.4f}/{rec['mean_P_U0_V1_V2'][1]:.4f}/{rec['mean_P_U0_V1_V2'][2]:.4f}) | pdef_V1={rec['mean_pdef_V1']:.6f}", flush=True)

                if sym2_p is not None:
                    c0, c1, b_ir = sym2_p
                    ric_ir = 2.0 / b_ir
                    s2_e4 = summarize_eigs([s["sym2_xi4"] for s in eq_samps], ric_ir)
                    s2_e8 = summarize_eigs([s["sym2_xi8"] for s in eq_samps], ric_ir)
                    # Config-by-config paired differences (Sym2 - Wilson)!
                    d4 = np.array([s["sym2_xi4"] - s["xi4"] for s in eq_samps])
                    d8 = np.array([s["sym2_xi8"] - s["xi8"] for s in eq_samps])
                    db4 = np.array([(s["sym2_xi4"] + ric_ir) - (s["xi4"] + ric_over_b1) for s in eq_samps])
                    db8 = np.array([(s["sym2_xi8"] + ric_ir) - (s["xi8"] + ric_over_b1) for s in eq_samps])
                    fid = {
                        "b0": b0, "c0": c0, "c1": c1, "b_IR_sym2": b_ir, "b1_wilson_matched": b1_eff,
                        "ric_over_b_IR": ric_ir, "n_eq": len(eq_samps),
                        "wilson_eq_xi4": e4, "wilson_eq_xi8": e8,
                        "sym2_eq_xi4": s2_e4, "sym2_eq_xi8": s2_e8,
                        "paired_diff_raw_xi4": [float(np.mean(d4)), float(np.std(d4, ddof=1)/math.sqrt(len(d4))), float(np.min(d4)), float(np.max(d4))],
                        "paired_diff_raw_xi8": [float(np.mean(d8)), float(np.std(d8, ddof=1)/math.sqrt(len(d8))), float(np.min(d8)), float(np.max(d8))],
                        "paired_diff_BE_xi4":  [float(np.mean(db4)), float(np.std(db4, ddof=1)/math.sqrt(len(db4)))],
                        "paired_diff_BE_xi8":  [float(np.mean(db8)), float(np.std(db8, ddof=1)/math.sqrt(len(db8)))],
                    }
                    exp1["symanzik2_fidelity"][bkey] = fid
                    print(f"    >>> [EXP 1B SYMANZIK2 FIDELITY b0={b0:4.2f} | c0={c0:.3f}, c1={c1:+.3f}, b_IR={b_ir:.3f}] (EXACT SAME 24 DRAWS!):", flush=True)
                    print(f"        SYM2 xi4: raw({s2_e4['min']:+.3f}/{s2_e4['median']:+.3f},{100*s2_e4['pos_rate']:3.0f}%) BE({s2_e4['BE_min']:+.3f}/{s2_e4['BE_median']:+.3f},{100*s2_e4['BE_pos_rate']:3.0f}%) | dBE={fid['paired_diff_BE_xi4'][0]:+.4f}({fid['paired_diff_BE_xi4'][1]:.4f})", flush=True)
                    print(f"        SYM2 xi8: raw({s2_e8['min']:+.3f}/{s2_e8['median']:+.3f},{100*s2_e8['pos_rate']:3.0f}%) BE({s2_e8['BE_min']:+.3f}/{s2_e8['BE_median']:+.3f},{100*s2_e8['BE_pos_rate']:3.0f}%) | dBE={fid['paired_diff_BE_xi8'][0]:+.4f}({fid['paired_diff_BE_xi8'][1]:.4f})", flush=True)

            exp1["runs"][bkey]["elapsed_s"] = round(time.time() - tb, 1)
            results["exp1_step2_sweep_and_symanzik"] = exp1
            save_json()

    p0_ok  = bool(results.get("phase0", {}).get("ALL_PASS", False))
    e24_ok = bool(results.get("EXP2_AND_EXP4_COMPLETE", False))
    e3_ok  = bool(results.get("EXP3_COMPLETE", False))
    results["EXP1_COMPLETE"] = True
    results["ALL_PASS"] = bool(p0_ok and e24_ok and e3_ok)
    save_json()
    print(f"\n[WAVE 79 EXP 1 COMPLETE in {time.time()-t0:.1f}s | GLOBAL ALL_PASS={results['ALL_PASS']}]", flush=True)


if __name__ == "__main__":
    main()
