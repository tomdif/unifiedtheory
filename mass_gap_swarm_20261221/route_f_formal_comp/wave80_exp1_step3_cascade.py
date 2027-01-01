#!/usr/bin/env python3
"""
wave80_exp1_step3_cascade.py
============================
Wave 80 EXP 1 (`EMPIRICAL DIAGNOSTIC` — Direct `MH2J` & `#307` Step-3 Cascade):
  Step-3 `SYM79_ISO4D + REGPOLAR(0.05)` Convexity Cascade (`16^4 -> 8^4 -> 4^4 -> 2^4`) & 3-Group Flow
  (`SU(2)` vs `KT-1` U(1) vs `KT-2` TRUE O(2)) across b_0 in {3.00, 3.50, 4.00, 4.39, 5.00, 5.60}:
    1. Exact 3-step RG flow (b_0 -> b_1 -> b_2 -> b_3) via 20x20 SD3 + exact 2x2 Symanzik (1x1 + 1x2)
       SD fits on BOTH Step-1 V1 (8^4) AND Step-2 V2 (4^4) across ALL THREE groups!
    2. 24 independent Step-3 (V2, V3) equilibrium draws + 12 Step-3 BB-saddle draws per (b_0, G):
       Evaluates Step-3 (4^4 -> 2^4) conditional fiber Hessian (`xi_gf in {4.0, 8.0}`, raw & BE +2/b)
       on the EXACT SAME 24 draws under BOTH:
         - Matched-Wilson b_2 (`wave77_iso4d_gf_matvec_precomp_g0`), AND
         - Exact 2-Coupling Symanzik `(c_0^{(2)}, c_1^{(2)}, b_IR^{(2)})` (`wave79_symanzik2_gf_matvec_precomp_g0`, SU(2))!

Merges cleanly into `wave80_results.json`.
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
SO_W80   = os.path.join(BASE_DIR, "_wave80_kernel.so")
OUT_JSON = os.path.join(BASE_DIR, "wave80_results.json")

ETA         = 0.05
KP_ISO_UNIT = 12.0 * math.sqrt(1.0 + ETA * ETA)
KAPPA_1LOOP = (11.0 / (3.0 * math.pi * math.pi)) * math.log(2.0)
C2_2LOOP    = (17.0 / (3.0 * (math.pi ** 4))) * math.log(2.0) * (12.0 / 11.0)

_lib = None
def _dp(a): return a.ctypes.data_as(ctypes.POINTER(ctypes.c_double))

def _get_lib():
    global _lib
    if _lib is None:
        L = ctypes.CDLL(SO_W80)
        dp = ctypes.POINTER(ctypes.c_double)
        L.run_wave77_3step_16_with_defects.argtypes = [
            ctypes.c_int, ctypes.c_double, ctypes.c_double, ctypes.c_double, ctypes.c_double, ctypes.c_double,
            ctypes.c_int, ctypes.c_int, ctypes.c_int, ctypes.c_uint64, dp, dp, dp, dp, dp, dp
        ]
        L.run_wave80_step12_sd2_allgrp.argtypes = [
            ctypes.c_int, ctypes.c_double, ctypes.c_double, ctypes.c_double, ctypes.c_double,
            ctypes.c_int, ctypes.c_int, ctypes.c_int, ctypes.c_uint64,
            dp, dp, dp, dp, dp, dp
        ]
        L.wave80_sample_step3_uv_allgrp.argtypes = [
            ctypes.c_int, ctypes.c_double, ctypes.c_double, ctypes.c_double, ctypes.c_double, ctypes.c_double,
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
        _lib = L
    return _lib


def solve_b4_sym3_sd(Gm, vm):
    W3 = np.zeros((20, 3), dtype=np.float64)
    W3[[0, 1], 0] = 1.0; W3[[2, 3, 14], 1] = 1.0; W3[[4, 5, 6], 2] = 1.0
    c3 = np.linalg.solve(W3.T @ Gm @ W3 + 1e-12 * np.eye(3), W3.T @ vm)
    oob3 = float(np.linalg.norm(Gm @ (W3 @ c3) - vm) / max(1e-18, np.linalg.norm(vm)))
    w_ray = np.zeros(20); w_ray[0] = 1.0; w_ray[1] = 1.0
    b_wil = float(w_ray @ vm) / max(1e-18, float(w_ray @ Gm @ w_ray))
    return float(c3[0]), oob3, b_wil


def worker_3step_flow(args):
    grp, b0, kp1, kp2, kp3, nth, nms, nsk, seed = args
    lib = _get_lib()
    G1 = np.zeros((20, 20)); v1 = np.zeros(20)
    G2 = np.zeros((20, 20)); v2 = np.zeros(20)
    G3v3 = np.zeros(2); dg = np.zeros(16)
    lib.run_wave77_3step_16_with_defects(grp, b0, kp1, kp2, kp3, ETA, nth, nms, nsk, seed,
                                         _dp(G1), _dp(v1), _dp(G2), _dp(v2), _dp(G3v3), _dp(dg))
    return G1, v1, G2, v2, G3v3, dg


def worker_sd2_12(args):
    grp, b0, kp1, kp2, nth, nms, nsk, seed = args
    lib = _get_lib()
    G2_1 = np.zeros(4); v2_1 = np.zeros(2); lp_1 = np.zeros(2)
    G2_2 = np.zeros(4); v2_2 = np.zeros(2); lp_2 = np.zeros(2)
    lib.run_wave80_step12_sd2_allgrp(grp, b0, kp1, kp2, ETA, nth, nms, nsk, seed,
                                     _dp(G2_1), _dp(v2_1), _dp(lp_1), _dp(G2_2), _dp(v2_2), _dp(lp_2))
    return G2_1, v2_1, lp_1, G2_2, v2_2, lp_2


def _run_eigsh(dim, mv, seed_tag, v0_hint=None, tol=3.5e-3, maxiter=350):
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
            ev_s, vec_s = eigsh(op_sh, k=1, which="LA", v0=v1, tol=6e-3, maxiter=350, ncv=28)
            return float(M - ev_s[0]), vec_s[:, 0]


def worker_step3_chain(args):
    grp, b0, b1_eff, b2_eff, sym2_params, nth, n_snap, nsk, seed = args
    lib = _get_lib()
    Ef4 = 4 * (4 ** 4); Ec2 = 4 * (2 ** 4)
    dG = 3 if grp == 0 else 1; dim = Ef4 * dG
    kp1 = KP_ISO_UNIT * b0
    kp2 = KP_ISO_UNIT * b1_eff
    kp3 = KP_ISO_UNIT * b2_eff
    V2_b = np.zeros((n_snap, Ef4, 4), dtype=np.float64)
    V3_b = np.zeros((n_snap, Ec2, 4), dtype=np.float64)
    dg_b = np.zeros((n_snap, 10), dtype=np.float64)
    lib.wave80_sample_step3_uv_allgrp(grp, b0, kp1, kp2, kp3, ETA, nth, n_snap, nsk, seed, _dp(V2_b), _dp(V3_b), _dp(dg_b))

    def eig_wil(xi, V2, V3, g0, hint=None):
        def mv(x):
            w = np.zeros(dim)
            lib.wave77_iso4d_gf_matvec_precomp_g0(4, grp, b2_eff, kp3, ETA, xi, _dp(V2), _dp(V3), _dp(g0), _dp(np.ascontiguousarray(x)), _dp(w))
            return w
        return _run_eigsh(dim, mv, seed + int(xi * 100), v0_hint=hint)

    def eig_sym2(c0, c1, b_ir, xi, V2, V3, g0s, hint=None):
        def mv(x):
            w = np.zeros(dim)
            lib.wave79_symanzik2_gf_matvec_precomp_g0(4, grp, c0, c1, b_ir, kp3, ETA, xi, _dp(V2), _dp(V3), _dp(g0s), _dp(np.ascontiguousarray(x)), _dp(w))
            return w
        return _run_eigsh(dim, mv, seed + 5000 + int(xi * 100), v0_hint=hint)

    eq_recs = []
    sad_rec = None
    for k in range(n_snap):
        V2 = np.ascontiguousarray(V2_b[k], dtype=np.float64)
        V3 = np.ascontiguousarray(V3_b[k], dtype=np.float64)
        g0 = np.zeros(dim, dtype=np.float64)
        if grp == 0:
            lib.wave77_eval_cond_grad_allgrp(4, grp, b2_eff, kp3, ETA, _dp(V2), _dp(V3), _dp(g0))
        l4, v4 = eig_wil(4.0, V2, V3, g0)
        l8, v8 = eig_wil(8.0, V2, V3, g0, hint=v4)
        rec = {
            "xi4": l4, "xi8": l8,
            "P0123": [float(dg_b[k, j]) for j in range(4)],
            "minM123": [float(dg_b[k, 4+j]) for j in range(3)],
            "pdef012": [float(dg_b[k, 7+j]) for j in range(3)],
        }
        if sym2_params is not None:
            c0, c1, b_ir = sym2_params
            g0s = np.zeros(dim, dtype=np.float64)
            lib.wave79_eval_symanzik2_cond_energy_grad(4, grp, c0, c1, kp3, ETA, _dp(V2), _dp(V3), _dp(g0s))
            s4, _ = eig_sym2(c0, c1, b_ir, 4.0, V2, V3, g0s, hint=v4)
            s8, _ = eig_sym2(c0, c1, b_ir, 8.0, V2, V3, g0s, hint=v8)
            rec["sym2_xi4"] = s4
            rec["sym2_xi8"] = s8
        eq_recs.append(rec)

        if k == 0:
            V2_s = np.zeros_like(V2); sdi = np.zeros(4, dtype=np.float64)
            lib.wave76_iso4d_bb_saddle_allgrp(4, grp, b2_eff, kp3, ETA, _dp(V2), _dp(V3), 55, 1e-4, _dp(V2_s), _dp(sdi))
            g0_s = np.zeros(dim, dtype=np.float64)
            if grp == 0:
                lib.wave77_eval_cond_grad_allgrp(4, grp, b2_eff, kp3, ETA, _dp(V2_s), _dp(V3), _dp(g0_s))
            ls4, vs4 = eig_wil(4.0, V2_s, V3, g0_s)
            ls8, _   = eig_wil(8.0, V2_s, V3, g0_s, hint=vs4)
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


def solve_sd2_jk(G_list, v_list, lp_list):
    Ga = np.array(G_list); va = np.array(v_list); la = np.array(lp_list)
    Gm = np.mean(Ga, axis=0).reshape(2, 2); vm = np.mean(va, axis=0)
    cm = np.linalg.solve(Gm, vm)
    bir = float(cm[0] + 8.0 * cm[1])
    sd1 = float(vm[0] / Gm[0, 0])
    cjk = np.array([np.linalg.solve(np.mean(Ga[np.arange(12) != j], axis=0).reshape(2, 2),
                                    np.mean(va[np.arange(12) != j], axis=0)) for j in range(12)])
    e0 = float(math.sqrt(11.0/12.0 * np.sum((cjk[:, 0] - np.mean(cjk[:, 0]))**2)))
    e1 = float(math.sqrt(11.0/12.0 * np.sum((cjk[:, 1] - np.mean(cjk[:, 1]))**2)))
    bir_jk = cjk[:, 0] + 8.0 * cjk[:, 1]
    ebir = float(math.sqrt(11.0/12.0 * np.sum((bir_jk - np.mean(bir_jk))**2)))
    return {
        "c0": [float(cm[0]), e0], "c1": [float(cm[1]), e1], "c1_over_c0": float(cm[1]/cm[0]),
        "b_IR": [bir, ebir], "b_SD1": sd1,
        "P_1x1": [float(np.mean(la[:, 0])), float(np.std(la[:, 0], ddof=1)/math.sqrt(12))],
        "W_1x2": [float(np.mean(la[:, 1])), float(np.std(la[:, 1], ddof=1)/math.sqrt(12))],
    }


def main():
    t0 = time.time()
    print("=" * 120, flush=True)
    print("WAVE 80 EXP 1 — STEP-3 `16^4 -> 8^4 -> 4^4 -> 2^4` CONVEXITY CASCADE & 3-GROUP RG FLOW (`SU2` vs `U1` vs `O2`)", flush=True)
    print("  b_0 in {3.00, 3.50, 4.00, 4.39, 5.00, 5.60} | 24 EQ + 12 SAD draws | BOTH Matched-Wilson AND Exact Symanzik2!", flush=True)
    print("  EMPIRICAL DIAGNOSTIC (ZERO #218 Rayleigh / gap lower-bound claims!)", flush=True)
    print("=" * 120, flush=True)

    if os.path.exists(OUT_JSON):
        with open(OUT_JSON) as f: results = json.load(f)
    else:
        results = {"meta": {"wave": 80, "date": "2026-12-27"}}
    def save_json():
        with open(OUT_JSON, "w") as f: json.dump(results, f, indent=2)

    # Initial self-consistent pin estimates for SU(2) (from Waves 75-79; updated directly by measured SD3 flow!)
    b0_specs = [
        # (b0, b1_est, b2_est)
        (3.00, 2.135, 1.771),
        (3.50, 2.711, 2.393),
        (4.00, 3.278, 2.967),
        (4.39, 3.714, 3.491),
        (5.00, 4.350, 4.080),
        (5.60, 4.972, 4.655),
    ]
    exp1 = {"b0_grid": [s[0] for s in b0_specs], "runs": {}}

    mp_ctx = multiprocessing.get_context("spawn")
    with ProcessPoolExecutor(max_workers=12, mp_context=mp_ctx) as pool:
        for bi, (b0, b1_e, b2_e) in enumerate(b0_specs):
            tb = time.time()
            bk = f"b0_{b0:.2f}"
            exp1["runs"][bk] = {"b0": b0, "flow": {}, "sd2_V1_V2": {}, "step3_hess": {}}
            print(f"\n  ==================== b_0 = {b0:.2f} (16^4 -> 8^4 -> 4^4 -> 2^4) ====================", flush=True)

            # 1. Exact 3-step SD3 RG flow & 2x2 Symanzik fits on V1 (8^4) and V2 (4^4) across SU2, U1, O2!
            raw_flow = {}
            for grp, gn in [(0, "SU2"), (1, "U1"), (2, "O2")]:
                kp1 = KP_ISO_UNIT * b0
                kp2 = KP_ISO_UNIT * (b1_e if grp == 0 else b0)
                kp3 = KP_ISO_UNIT * (b2_e if grp == 0 else b0)
                nth = 25 if grp < 2 else 40
                jobs_f = [(grp, b0, kp1, kp2, kp3, nth, 14, 2, 801000 + bi*500 + grp*40 + c) for c in range(12)]
                outs_f = list(pool.map(worker_3step_flow, jobs_f))

                def agg20(iG, iv):
                    Gs = [o[iG] for o in outs_f]; vs = [o[iv] for o in outs_f]
                    b3, oob, bw = solve_b4_sym3_sd(np.mean(Gs, axis=0), np.mean(vs, axis=0))
                    Gsum = np.sum(Gs, axis=0); vsum = np.sum(vs, axis=0)
                    j3, jw = [], []
                    for i in range(12):
                        b3i, _, bwi = solve_b4_sym3_sd((Gsum - Gs[i])/11.0, (vsum - vs[i])/11.0)
                        j3.append(b3i); jw.append(bwi)
                    se3 = math.sqrt(11.0/12.0 * float(np.sum((np.array(j3) - np.mean(j3))**2)))
                    sew = math.sqrt(11.0/12.0 * float(np.sum((np.array(jw) - np.mean(jw))**2)))
                    return {"b_sym3": [b3, se3], "b_wil": [bw, sew], "oob3": oob}

                s1 = agg20(0, 1); s2 = agg20(2, 3)
                g3s = np.array([o[4] for o in outs_f])
                bw3 = float(np.mean(g3s[:, 1]) / max(1e-18, np.mean(g3s[:, 0])))
                jk3 = [float((np.sum(g3s[:, 1]) - g3s[i, 1]) / max(1e-18, np.sum(g3s[:, 0]) - g3s[i, 0])) for i in range(12)]
                se3 = math.sqrt(11.0/12.0 * float(np.sum((np.array(jk3) - np.mean(jk3))**2)))
                dgs = np.array([o[5] for o in outs_f])
                raw_flow[gn] = {
                    "step1_8c4": s1, "step2_4c4": s2, "step3_2c4_b_wil": [bw3, se3],
                    "plaqs_k0123": [float(np.mean(0.5*(dgs[:, 2*k]+dgs[:, 2*k+1]))) for k in range(4)],
                    "pdef_pi2_k0123": [float(np.mean(dgs[:, 11+k])) for k in range(4)],
                }

                # Also exact 2x2 Symanzik (1x1 + 1x2) SD on V1 (8^4) and V2 (4^4)!
                jobs_s2 = [(grp, b0, kp1, kp2, nth, 14, 3, 801500 + bi*500 + grp*40 + c) for c in range(12)]
                outs_s2 = list(pool.map(worker_sd2_12, jobs_s2))
                sd2_v1 = solve_sd2_jk([o[0] for o in outs_s2], [o[1] for o in outs_s2], [o[2] for o in outs_s2])
                sd2_v2 = solve_sd2_jk([o[3] for o in outs_s2], [o[4] for o in outs_s2], [o[5] for o in outs_s2])
                exp1["runs"][bk]["sd2_V1_V2"][gn] = {"V1_8c4": sd2_v1, "V2_4c4": sd2_v2}

            # Compute canonical scheme-independent 3-step RG flow b_0 -> b_1 -> b_2 -> b_3 (normalized to U1 fixed point!)
            u1f = raw_flow["U1"]
            def rat_b(dg, du, key="b_sym3"):
                a, ea = dg[key]; c, ec = du[key]
                return [b0 * a / c, b0 * math.hypot(ea/c, a*ec/(c*c))]
            for gn in ("SU2", "O2", "U1"):
                rf = raw_flow[gn]
                if gn == "U1":
                    b_flow = [[b0, 0.0], [b0, 0.0], [b0, 0.0], [b0, 0.0]]
                else:
                    b_flow = [
                        [b0, 0.0],
                        rat_b(rf["step1_8c4"], u1f["step1_8c4"]),
                        rat_b(rf["step2_4c4"], u1f["step2_4c4"]),
                        rat_b(rf, u1f, key="step3_2c4_b_wil"),
                    ]
                rf["b_eff_k0123"] = b_flow
                exp1["runs"][bk]["flow"][gn] = rf
                sd2v2 = exp1["runs"][bk]["sd2_V1_V2"][gn]["V2_4c4"]
                print(f"    [FLOW {gn:3s}] b_eff=( {b_flow[0][0]:.3f} -> {b_flow[1][0]:.3f}({b_flow[1][1]:.3f}) -> {b_flow[2][0]:.3f}({b_flow[2][1]:.3f}) -> {b_flow[3][0]:.3f}({b_flow[3][1]:.3f}) ) | "
                      f"V2 SD2: c0={sd2v2['c0'][0]:.3f}, c1={sd2v2['c1'][0]:+.3f} ({100*sd2v2['c1_over_c0']:+.1f}%), b_IR={sd2v2['b_IR'][0]:.3f}", flush=True)

            # 2. Step-3 (4^4 -> 2^4) Equilibrium & Saddle Convexity across ALL 3 groups (BOTH Wilson b_2 AND Symanzik2 on SU2)!
            b1_su = exp1["runs"][bk]["flow"]["SU2"]["b_eff_k0123"][1][0]
            b2_su = exp1["runs"][bk]["flow"]["SU2"]["b_eff_k0123"][2][0]
            s2_su_v2 = exp1["runs"][bk]["sd2_V1_V2"]["SU2"]["V2_4c4"]
            sym2_p_su = (s2_su_v2["c0"][0], s2_su_v2["c1"][0], s2_su_v2["b_IR"][0])

            for grp, gn in [(0, "SU2"), (1, "U1"), (2, "O2")]:
                b1_u = b1_su if grp == 0 else b0
                b2_u = b2_su if grp == 0 else b0
                nth = 25 if grp < 2 else 40
                sp_u = sym2_p_su if grp == 0 else None
                jobs_h = [(grp, b0, b1_u, b2_u, sp_u, nth, 2, 6, 806000 + bi*400 + grp*40 + c) for c in range(12)]
                outs_h = list(pool.map(worker_step3_chain, jobs_h))
                eq_s  = [r for o in outs_h for r in o[0]]  # 24 Step-3 draws!
                sad_s = [o[1] for o in outs_h]             # 12 Step-3 BB-saddle draws!
                ric_b2 = (2.0 / b2_u) if grp == 0 else 0.0

                e4 = summarize_eigs([s["xi4"] for s in eq_s], ric_b2)
                e8 = summarize_eigs([s["xi8"] for s in eq_s], ric_b2)
                s4 = summarize_eigs([s["sad_xi4"] for s in sad_s], ric_b2)
                s8 = summarize_eigs([s["sad_xi8"] for s in sad_s], ric_b2)
                hrec = {
                    "b1_used": b1_u, "b2_used": b2_u, "ric_over_b2": ric_b2,
                    "n_eq": len(eq_s), "n_sad": len(sad_s),
                    "eq_xi4": e4, "eq_xi8": e8, "sad_xi4": s4, "sad_xi8": s8,
                    "mean_P0123": [float(np.mean([s["P0123"][j] for s in eq_s])) for j in range(4)],
                    "mean_pdef012": [float(np.mean([s["pdef012"][j] for s in eq_s])) for j in range(3)],
                }
                print(f"    [STEP3 {gn:3s} b2={b2_u:5.3f}] EQ xi4: raw({e4['min']:+.3f}/{e4['median']:+.3f},{100*e4['pos_rate']:3.0f}%) BE({e4['BE_min']:+.3f}/{e4['BE_median']:+.3f},{100*e4['BE_pos_rate']:3.0f}%) | "
                      f"xi8: raw({e8['min']:+.3f}/{e8['median']:+.3f},{100*e8['pos_rate']:3.0f}%) BE({e8['BE_min']:+.3f}/{e8['BE_median']:+.3f},{100*e8['BE_pos_rate']:3.0f}%) | "
                      f"SAD(12) xi8=({s8['min']:+.3f}/{s8['median']:+.3f}) | pdef_V2={hrec['mean_pdef012'][2]:.5f}", flush=True)

                if sp_u is not None:
                    c0, c1, b_ir = sp_u
                    ric_ir = 2.0 / b_ir
                    s2_e4 = summarize_eigs([s["sym2_xi4"] for s in eq_s], ric_ir)
                    s2_e8 = summarize_eigs([s["sym2_xi8"] for s in eq_s], ric_ir)
                    d8 = np.array([(s["sym2_xi8"] + ric_ir) - (s["xi8"] + ric_b2) for s in eq_s])
                    hrec["sym2"] = {
                        "c0": c0, "c1": c1, "b_IR": b_ir, "ric_over_bIR": ric_ir,
                        "eq_xi4": s2_e4, "eq_xi8": s2_e8,
                        "paired_dBE_xi8": [float(np.mean(d8)), float(np.std(d8, ddof=1)/math.sqrt(len(d8)))],
                    }
                    print(f"       >>> [STEP3 SYM2 SU2 c0={c0:.3f}, c1={c1:+.3f}, bIR={b_ir:.3f}] "
                          f"xi4: raw({s2_e4['min']:+.3f}/{s2_e4['median']:+.3f},{100*s2_e4['pos_rate']:3.0f}%) BE({s2_e4['BE_min']:+.3f}/{s2_e4['BE_median']:+.3f},{100*s2_e4['BE_pos_rate']:3.0f}%) | "
                          f"xi8: raw({s2_e8['min']:+.3f}/{s2_e8['median']:+.3f},{100*s2_e8['pos_rate']:3.0f}%) BE({s2_e8['BE_min']:+.3f}/{s2_e8['BE_median']:+.3f},{100*s2_e8['BE_pos_rate']:3.0f}%) | dBE8={hrec['sym2']['paired_dBE_xi8'][0]:+.4f}", flush=True)
                exp1["runs"][bk]["step3_hess"][gn] = hrec

            exp1["runs"][bk]["elapsed_s"] = round(time.time() - tb, 1)
            results["exp1_step3_cascade"] = exp1
            save_json()

    results["EXP1_COMPLETE"] = True
    save_json()
    print(f"\n[WAVE 80 EXP 1 COMPLETE in {time.time()-t0:.1f}s]", flush=True)


if __name__ == "__main__":
    main()
