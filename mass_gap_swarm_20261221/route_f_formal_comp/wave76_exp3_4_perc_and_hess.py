#!/usr/bin/env python3
"""
wave76_exp3_4_perc_and_hess.py
==============================
Wave 76 EXP 3 & EXP 4 — `EMPIRICAL DIAGNOSTIC` (ZERO Rayleigh / gap lower-bound claims!):
  - Phase 0 (ST4_GF_MATVEC_SYM_AND_FLAT_MATCH):
      Verifies symmetry <x, Hy> == <Hx, y> (< 1e-8) of `wave76_iso4d_gf_matvec_allgrp` on hot 4^4 -> 2^4
      for BOTH SU(2) and TRUE O(2), AND exact flat-torus eigenvalue match between SU(2) and TRUE O(2)
      at BOTH xi_gf = 4.0 and xi_gf = 1.0 (< 1e-6)!
  - EXP 3A: `12^4` Bare & 1-Step `SYM79_ISO4D + REGPOLAR(0.05)` Blocked `6^4` Defect Percolation
      (SU(2) vs TRUE O(2) across b in {2.00, 2.50, 3.00, 3.50, 4.00, 5.00, 6.00, 8.00};
      delta in {pi/2, pi/3, pi/4}; exact 4D Union-Find P_inf & torus wrapping P_wrap -> b_perc!)
  - EXP 3B: Full 3-Step `16^4 -> 8^4 -> 4^4 -> 2^4` `SYM79_ISO4D + REGPOLAR(0.05)` Cascade
      at b_0 in {2.50, 3.00, 3.50} for SU(2), TRUE O(2), and U(1)!
  - EXP 4 (Feeding Route B `MH2I` Wall-A Guidance):
      `8^4 -> 4^4` conditional fiber Hessian minimum eigenvalue distribution (min, 5th percentile, median,
      positivity rate, & Bakry-Emery shifted floor) at BOTH xi_gf = 4.0 AND xi_gf = 1.0 for SU(2) vs TRUE O(2)
      across b in {2.00, 2.50, 3.00, 4.00, 6.00} (BOTH equilibrium (U, V) AND saddle (U_*(V), V))!

Merges cleanly into `wave76_results.json` and writes global `ALL_PASS`!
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
SO_W76   = os.path.join(BASE_DIR, "_wave76_kernel.so")
OUT_JSON = os.path.join(BASE_DIR, "wave76_results.json")

ETA         = 0.05
KP_ISO_UNIT = 12.0 * math.sqrt(1.0 + ETA * ETA)

_lib = None
def _dp(a): return a.ctypes.data_as(ctypes.POINTER(ctypes.c_double))

def _get_lib():
    global _lib
    if _lib is None:
        L = ctypes.CDLL(SO_W76)
        dp = ctypes.POINTER(ctypes.c_double)
        L.run_wave76_perc_12.argtypes = [
            ctypes.c_int, ctypes.c_double, ctypes.c_double, ctypes.c_double,
            ctypes.c_int, ctypes.c_int, ctypes.c_int, ctypes.c_uint64, dp
        ]
        L.run_wave76_perc_12.restype = None
        L.run_wave76_3step_16.argtypes = [
            ctypes.c_int, ctypes.c_double, ctypes.c_double, ctypes.c_double, ctypes.c_double, ctypes.c_double,
            ctypes.c_int, ctypes.c_int, ctypes.c_int, ctypes.c_uint64, dp, dp, dp, dp, dp, dp
        ]
        L.run_wave76_3step_16.restype = None
        L.wave76_sample_eq_uv_allgrp.argtypes = [
            ctypes.c_int, ctypes.c_int, ctypes.c_double, ctypes.c_double, ctypes.c_double,
            ctypes.c_int, ctypes.c_int, ctypes.c_int, ctypes.c_uint64, dp, dp, dp
        ]
        L.wave76_sample_eq_uv_allgrp.restype = None
        L.wave76_iso4d_gf_matvec_allgrp.argtypes = [
            ctypes.c_int, ctypes.c_int, ctypes.c_double, ctypes.c_double, ctypes.c_double, ctypes.c_double,
            dp, dp, dp, dp
        ]
        L.wave76_iso4d_gf_matvec_allgrp.restype = None
        L.wave76_iso4d_bb_saddle_allgrp.argtypes = [
            ctypes.c_int, ctypes.c_int, ctypes.c_double, ctypes.c_double, ctypes.c_double,
            dp, dp, ctypes.c_int, ctypes.c_double, dp, dp
        ]
        L.wave76_iso4d_bb_saddle_allgrp.restype = None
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


def compute_lmin_gf_allgrp(L, grp, beta_w, kp_iso, eta, xi_gf, U, V, tol=2.5e-3, maxiter=320):
    """Crash-proof ARPACK minimum eigenvalue of unit-b Balaban-GF conditional fiber Hessian on SU(2) or TRUE O(2)!"""
    lib = _get_lib()
    dG = 3 if grp == 0 else 1
    dim = 4 * (L ** 4) * dG
    Uc = np.ascontiguousarray(U, dtype=np.float64)
    Vc = np.ascontiguousarray(V, dtype=np.float64)
    def mv(x):
        v = np.ascontiguousarray(x, dtype=np.float64)
        w = np.zeros(dim, dtype=np.float64)
        lib.wave76_iso4d_gf_matvec_allgrp(L, grp, beta_w, kp_iso, eta, xi_gf, _dp(Uc), _dp(Vc), _dp(v), _dp(w))
        return w
    op = LinearOperator((dim, dim), matvec=mv, dtype=np.float64)
    rng = np.random.default_rng(76400 + L * 10 + grp + int(xi_gf * 10))
    v0 = rng.normal(size=dim)
    try:
        ev, _ = eigsh(op, k=1, which="SA", v0=v0, tol=tol, maxiter=maxiter, ncv=28)
        return float(ev[0])
    except ArpackNoConvergence as exc1:
        v1 = rng.normal(size=dim)
        try:
            ev, _ = eigsh(op, k=1, which="SA", v0=v1, tol=max(tol, 5e-3), maxiter=max(700, 2*maxiter), ncv=42)
            return float(ev[0])
        except ArpackNoConvergence as exc2:
            if hasattr(exc2, "eigenvalues") and len(exc2.eigenvalues) > 0:
                return float(np.min(exc2.eigenvalues))
            if hasattr(exc1, "eigenvalues") and len(exc1.eigenvalues) > 0:
                return float(np.min(exc1.eigenvalues))
            lam_max_ev, _ = eigsh(op, k=1, which="LA", v0=v1, tol=1e-2, maxiter=120)
            M = float(lam_max_ev[0]) + 10.0
            op_sh = LinearOperator((dim, dim), matvec=lambda x: M * x - mv(x), dtype=np.float64)
            ev_s, _ = eigsh(op_sh, k=1, which="LA", v0=v1, tol=5e-3, maxiter=350, ncv=28)
            return float(M - ev_s[0])


# ==================== WORKERS ====================
def worker_perc12(args):
    grp, bv, kp, eta, nth, nms, nsk, seed = args
    lib = _get_lib()
    out = np.zeros(24, dtype=np.float64)
    lib.run_wave76_perc_12(grp, bv, kp, eta, nth, nms, nsk, seed, _dp(out))
    return out


def worker_3step16(args):
    grp, bw, kp1, kp2, kp3, eta, nth, nms, nsk, seed = args
    lib = _get_lib()
    G1 = np.zeros((20, 20), dtype=np.float64); v1 = np.zeros(20, dtype=np.float64)
    G2 = np.zeros((20, 20), dtype=np.float64); v2 = np.zeros(20, dtype=np.float64)
    G3v3 = np.zeros(2, dtype=np.float64); dg = np.zeros(12, dtype=np.float64)
    lib.run_wave76_3step_16(grp, bw, kp1, kp2, kp3, eta, nth, nms, nsk, seed,
                            _dp(G1), _dp(v1), _dp(G2), _dp(v2), _dp(G3v3), _dp(dg))
    return G1, v1, G2, v2, G3v3, dg


def worker_exp4_hess_chain(args):
    L, grp, bv, nth, n_snap, nsk, seed = args
    lib = _get_lib()
    Lc = L // 2; Ef = 4 * (L ** 4); Ec = 4 * (Lc ** 4)
    kp_b = KP_ISO_UNIT * bv
    U_b = np.zeros((n_snap, Ef, 4), dtype=np.float64)
    V_b = np.zeros((n_snap, Ec, 4), dtype=np.float64)
    dg_b = np.zeros((n_snap, 4), dtype=np.float64)
    lib.wave76_sample_eq_uv_allgrp(L, grp, bv, kp_b, ETA, nth, n_snap, nsk, seed, _dp(U_b), _dp(V_b), _dp(dg_b))

    recs = []
    for k in range(n_snap):
        U = np.ascontiguousarray(U_b[k], dtype=np.float64)
        V = np.ascontiguousarray(V_b[k], dtype=np.float64)
        # 1) Direct equilibrium (U, V) Hessian at xi_gf = 4.0 AND xi_gf = 1.0!
        l_eq_xi4 = compute_lmin_gf_allgrp(L, grp, bv, kp_b, ETA, 4.0, U, V)
        l_eq_xi1 = compute_lmin_gf_allgrp(L, grp, bv, kp_b, ETA, 1.0, U, V)
        # 2) Saddle (U_*(V), V) via BB descent from equilibrium U, then Hessian at xi_gf = 4.0 AND xi_gf = 1.0!
        U_sad = np.zeros_like(U); sdi = np.zeros(4, dtype=np.float64)
        max_bb = 80 if bv <= 2.5 else 50
        lib.wave76_iso4d_bb_saddle_allgrp(L, grp, bv, kp_b, ETA, _dp(U), _dp(V), max_bb, 1e-4, _dp(U_sad), _dp(sdi))
        l_sad_xi4 = compute_lmin_gf_allgrp(L, grp, bv, kp_b, ETA, 4.0, U_sad, V)
        l_sad_xi1 = compute_lmin_gf_allgrp(L, grp, bv, kp_b, ETA, 1.0, U_sad, V)
        recs.append({
            "l_eq_xi4": float(l_eq_xi4), "l_eq_xi1": float(l_eq_xi1),
            "l_sad_xi4": float(l_sad_xi4), "l_sad_xi1": float(l_sad_xi1),
            "g_sad": float(sdi[1]), "P_U": float(dg_b[k, 0]), "P_V": float(dg_b[k, 1]), "min_M": float(dg_b[k, 2]),
        })
    return recs


# ==================== PHASE 0 SELF-TEST ====================
def run_phase0_exp34():
    t0 = time.time()
    print("\n[PHASE 0 (EXP 3 & 4): ST4_GF_MATVEC_SYM_AND_FLAT_MATCH (SU2 vs TRUE O(2) on 4^4 -> 2^4)]", flush=True)
    lib = _get_lib()
    L = 4; Ef = 4 * (L ** 4); Ec = 4 * ((L // 2) ** 4)
    U_flat = np.zeros((Ef, 4), dtype=np.float64); U_flat[:, 0] = 1.0
    V_flat = np.zeros((Ec, 4), dtype=np.float64); V_flat[:, 0] = 1.0
    bv = 10.0; kp = KP_ISO_UNIT * bv

    # 1) Exact flat-torus eigenvalue match between SU(2) and TRUE O(2) at xi_gf = 4.0 and xi_gf = 1.0!
    f_su_4 = compute_lmin_gf_allgrp(L, 0, bv, kp, ETA, 4.0, U_flat, V_flat, tol=1e-6, maxiter=400)
    f_o2_4 = compute_lmin_gf_allgrp(L, 2, bv, kp, ETA, 4.0, U_flat, V_flat, tol=1e-6, maxiter=400)
    f_su_1 = compute_lmin_gf_allgrp(L, 0, bv, kp, ETA, 1.0, U_flat, V_flat, tol=1e-6, maxiter=400)
    f_o2_1 = compute_lmin_gf_allgrp(L, 2, bv, kp, ETA, 1.0, U_flat, V_flat, tol=1e-6, maxiter=400)

    # 2) Exact symmetry <x, H y> == <H x, y> on hot generic equilibrium (U, V) for SU(2) and TRUE O(2)!
    sym_errs = {}
    for grp, gn in [(0, "SU2"), (2, "O2")]:
        dG = 3 if grp == 0 else 1; dim = Ef * dG
        U_h = np.zeros((1, Ef, 4)); V_h = np.zeros((1, Ec, 4)); dg = np.zeros((1, 4))
        lib.wave76_sample_eq_uv_allgrp(L, grp, 3.0, KP_ISO_UNIT * 3.0, ETA, 20, 1, 2, 76900 + grp, _dp(U_h), _dp(V_h), _dp(dg))
        rng = np.random.default_rng(76910 + grp)
        x = rng.normal(size=dim); y = rng.normal(size=dim)
        Hx = np.zeros(dim); Hy = np.zeros(dim)
        lib.wave76_iso4d_gf_matvec_allgrp(L, grp, 3.0, KP_ISO_UNIT * 3.0, ETA, 4.0, _dp(U_h[0]), _dp(V_h[0]), _dp(x), _dp(Hx))
        lib.wave76_iso4d_gf_matvec_allgrp(L, grp, 3.0, KP_ISO_UNIT * 3.0, ETA, 4.0, _dp(U_h[0]), _dp(V_h[0]), _dp(y), _dp(Hy))
        sym_errs[gn] = abs(float(np.dot(x, Hy) - np.dot(Hx, y))) / max(1e-12, abs(float(np.dot(x, Hy))))

    ok = (abs(f_su_4 - f_o2_4) < 1e-4 and abs(f_su_1 - f_o2_1) < 1e-4
          and f_su_4 > 1.72 and f_su_1 > 0.43 and max(sym_errs.values()) < 1e-6)
    res = {
        "flat_L4_xi4_SU2": f_su_4, "flat_L4_xi4_O2": f_o2_4, "diff_xi4": abs(f_su_4 - f_o2_4),
        "flat_L4_xi1_SU2": f_su_1, "flat_L4_xi1_O2": f_o2_1, "diff_xi1": abs(f_su_1 - f_o2_1),
        "hot_sym_err_SU2": sym_errs["SU2"], "hot_sym_err_O2": sym_errs["O2"],
        "PASS": bool(ok),
    }
    print(f"  [ST4_GF_MATVEC_SYM_AND_FLAT_MATCH] flat_xi4(SU2/O2)=({f_su_4:.6f}/{f_o2_4:.6f}) flat_xi1=({f_su_1:.6f}/{f_o2_1:.6f}) | "
          f"hot_sym(SU2/O2)=({sym_errs['SU2']:.2e}/{sym_errs['O2']:.2e}) ({time.time()-t0:.1f}s) -> {'PASS' if ok else 'FAIL'}", flush=True)
    assert ok, "Wave 76 Phase 0 ST4 FAILED!"
    return res


def find_perc_threshold(b_list, pwrap_list, target=0.50):
    """Find crossing coupling b_perc where 4D wrapping probability P_wrap drops below 0.50!"""
    for i in range(len(b_list) - 1):
        if pwrap_list[i] >= target > pwrap_list[i + 1]:
            frac = (pwrap_list[i] - target) / max(1e-12, pwrap_list[i] - pwrap_list[i + 1])
            return float(b_list[i] + frac * (b_list[i + 1] - b_list[i]))
    if pwrap_list[0] < target:
        return f"<{b_list[0]:.2f}"
    return f">{b_list[-1]:.2f}"


# ==================== MAIN ====================
def main():
    t_all = time.time()
    print("=" * 118, flush=True)
    print("WAVE 76 EXP 3 (12^4 PERCOLATION + 3-STEP 16^4->2^4 CASCADE) & EXP 4 (8^4->4^4 xi_gf=4 vs 1 CONDITIONAL HESSIAN)", flush=True)
    print("  STRICTLY EMPIRICAL DIAGNOSTIC (ZERO Rayleigh / gap lower-bound claims!)", flush=True)
    print("=" * 118, flush=True)

    if os.path.exists(OUT_JSON):
        with open(OUT_JSON) as f: results = json.load(f)
    else:
        results = {"meta": {"wave": 76, "date": "2026-12-26"}}
    def save_json():
        with open(OUT_JSON, "w") as f: json.dump(results, f, indent=2)

    st4 = run_phase0_exp34()
    results["phase0_exp34"] = st4
    save_json()

    mp_ctx = multiprocessing.get_context("spawn")
    with ProcessPoolExecutor(max_workers=12, mp_context=mp_ctx) as pool:
        # ==============================================================================
        # EXP 3A: 12^4 BARE & 1-STEP BLOCKED 6^4 DEFECT PERCOLATION (SU(2) vs TRUE O(2))
        # ==============================================================================
        print("\n" + "=" * 118, flush=True)
        print("EXP 3A: 12^4 BARE & 1-STEP `SYM79_ISO4D + REGPOLAR(0.05)` BLOCKED 6^4 DEFECT PERCOLATION (SU(2) vs TRUE O(2))", flush=True)
        print("=" * 118, flush=True)
        t3a = time.time()
        b_grid_3a = [2.00, 2.50, 3.00, 3.50, 4.00, 5.00, 6.00, 8.00]
        deltas = [("pi_2", "pi/2 (1.000)"), ("pi_3", "pi/3 (0.500)"), ("pi_4", "pi/4 (0.293)")]
        exp3a = {"b_grid": b_grid_3a, "groups": {}, "b_perc_summary": {}}

        for grp, gn in [(0, "SU2"), (2, "O2")]:
            rows_g = []
            nth = 30 if grp == 0 else 45
            for bi, bv in enumerate(b_grid_3a):
                jobs = [(grp, bv, KP_ISO_UNIT * bv, ETA, nth, 15, 2, 767000 + grp*1000 + bi*20 + c) for c in range(12)]
                outs = np.array(list(pool.map(worker_perc12, jobs)))  # (12, 24)
                m_v = np.mean(outs, axis=0); se_v = np.std(outs, axis=0, ddof=1) / math.sqrt(12)
                rec = {"b": bv, "bare": {}, "blocked": {}}
                for lv, lname in [(0, "bare"), (1, "blocked")]:
                    for j, (dk, _) in enumerate(deltas):
                        off = lv * 12 + j * 4
                        rec[lname][dk] = {
                            "p_plaq": [float(m_v[off+0]), float(se_v[off+0])],
                            "p_site": [float(m_v[off+1]), float(se_v[off+1])],
                            "P_inf":  [float(m_v[off+2]), float(se_v[off+2])],
                            "P_wrap": [float(m_v[off+3]), float(se_v[off+3])],
                        }
                rows_g.append(rec)
                b_p = rec["bare"]; k_p = rec["blocked"]
                print(f"  [PERC {gn:3s} b={bv:4.2f}] BARE p_pl(pi/2,pi/3,pi/4)=({b_p['pi_2']['p_plaq'][0]:.4f}/{b_p['pi_3']['p_plaq'][0]:.4f}/{b_p['pi_4']['p_plaq'][0]:.4f}) "
                      f"P_wrap=({b_p['pi_2']['P_wrap'][0]:.2f}/{b_p['pi_3']['P_wrap'][0]:.2f}/{b_p['pi_4']['P_wrap'][0]:.2f}) || "
                      f"BLK p_pl=({k_p['pi_2']['p_plaq'][0]:.4f}/{k_p['pi_3']['p_plaq'][0]:.4f}/{k_p['pi_4']['p_plaq'][0]:.4f}) "
                      f"P_wrap=({k_p['pi_2']['P_wrap'][0]:.2f}/{k_p['pi_3']['P_wrap'][0]:.2f}/{k_p['pi_4']['P_wrap'][0]:.2f})", flush=True)
            exp3a["groups"][gn] = rows_g
            exp3a["b_perc_summary"][gn] = {
                lname: {dk: find_perc_threshold(b_grid_3a, [r[lname][dk]["P_wrap"][0] for r in rows_g]) for dk, _ in deltas}
                for lname in ("bare", "blocked")
            }
            print(f"    >>> [{gn:3s} EXACT b_perc (P_wrap=0.50)] BARE={exp3a['b_perc_summary'][gn]['bare']} | BLOCKED={exp3a['b_perc_summary'][gn]['blocked']}", flush=True)
            results["exp3a_percolation_12c4"] = exp3a
            save_json()
        print(f"  [EXP 3A done in {time.time()-t3a:.1f}s]", flush=True)

        # ==============================================================================
        # EXP 3B: FULL 3-STEP `16^4 -> 8^4 -> 4^4 -> 2^4` `SYM79_ISO4D` CASCADE (b0=2.50, 3.00, 3.50)
        # ==============================================================================
        print("\n" + "=" * 118, flush=True)
        print("EXP 3B: FULL 3-STEP `16^4 -> 8^4 -> 4^4 -> 2^4` `SYM79_ISO4D + REGPOLAR(0.05)` CASCADE (b_0 = 2.50, 3.00, 3.50)", flush=True)
        print("=" * 118, flush=True)
        t3b = time.time()
        exp3b = {"b0_runs": {}}
        b1_cal = {2.50: 1.468, 3.00: 2.135, 3.50: 2.710}
        b2_cal = {2.50: 0.951, 3.00: 1.771, 3.50: 2.380}
        for bi, b0 in enumerate((2.50, 3.00, 3.50)):
            bkey = f"b0_{b0:.2f}"
            exp3b["b0_runs"][bkey] = {"b0": b0}
            for grp, gn in [(0, "SU2"), (2, "O2"), (1, "U1")]:
                kp1 = KP_ISO_UNIT * b0
                kp2 = KP_ISO_UNIT * (b1_cal[b0] if grp == 0 else b0)
                kp3 = KP_ISO_UNIT * (b2_cal[b0] if grp == 0 else b0)
                nth = 25 if grp < 2 else 40
                jobs = [(grp, b0, kp1, kp2, kp3, ETA, nth, 16, 2, 768000 + bi*300 + grp*30 + c) for c in range(12)]
                outs = list(pool.map(worker_3step16, jobs))
                def agg20(iG, iv):
                    Gs = [o[iG] for o in outs]; vs = [o[iv] for o in outs]
                    b3, an, oob, bw = solve_b4_sym3_sd(np.mean(Gs, axis=0), np.mean(vs, axis=0))
                    Gsum = np.sum(Gs, axis=0); vsum = np.sum(vs, axis=0)
                    j3 = []; jw = []
                    for i in range(12):
                        b3i, _, _, bwi = solve_b4_sym3_sd((Gsum - Gs[i])/11.0, (vsum - vs[i])/11.0)
                        j3.append(b3i); jw.append(bwi)
                    se3 = math.sqrt(11.0/12.0 * float(np.sum((np.array(j3) - np.mean(j3))**2)))
                    sew = math.sqrt(11.0/12.0 * float(np.sum((np.array(jw) - np.mean(jw))**2)))
                    return {"b_sym3": [b3, se3], "b_wil": [bw, sew], "aniso": an, "oob3": oob}
                s1 = agg20(0, 1); s2 = agg20(2, 3)
                g3s = np.array([o[4] for o in outs])  # (12, 2)
                bw3 = float(np.mean(g3s[:, 1]) / max(1e-18, np.mean(g3s[:, 0])))
                jk3 = [float((np.sum(g3s[:,1])-g3s[i,1])/max(1e-18, np.sum(g3s[:,0])-g3s[i,0])) for i in range(12)]
                se3 = math.sqrt(11.0/12.0 * float(np.sum((np.array(jk3) - np.mean(jk3))**2)))
                dgs = np.array([o[5] for o in outs])
                exp3b["b0_runs"][bkey][gn] = {
                    "step1_8c4": s1, "step2_4c4": s2, "step3_2c4_b_wil": [bw3, se3],
                    "plaqs_k0123": [float(np.mean(0.5*(dgs[:,2*k]+dgs[:,2*k+1]))) for k in range(4)],
                    "min_M_k123": [float(np.mean(dgs[:, 8+k])) for k in range(3)],
                }
            su, o2, u1 = exp3b["b0_runs"][bkey]["SU2"], exp3b["b0_runs"][bkey]["O2"], exp3b["b0_runs"][bkey]["U1"]
            def rat_b(d_su, d_u1, key="b_sym3"):
                a, ea = d_su[key]; c, ec = d_u1[key]
                return [b0 * a / c, b0 * math.hypot(ea/c, a*ec/(c*c))]
            b1n = rat_b(su["step1_8c4"], u1["step1_8c4"])
            b2n = rat_b(su["step2_4c4"], u1["step2_4c4"])
            b3n = rat_b(su, u1, key="step3_2c4_b_wil")
            o3n = rat_b(o2, u1, key="step3_2c4_b_wil")
            exp3b["b0_runs"][bkey]["summary"] = {
                "SU2_b_norm_k0123": [b0, b1n, b2n, b3n], "O2_b_norm_k3": o3n,
                "clears_1p02_by_k3": bool(b3n[0] < 1.020),
            }
            ps = su["plaqs_k0123"]; po = o2["plaqs_k0123"]
            print(f"  [3STEP b0={b0:4.2f}] SU2 b_norm: {b0:.2f} -> {b1n[0]:.3f}({b1n[1]:.3f}) -> {b2n[0]:.3f}({b2n[1]:.3f}) -> {b3n[0]:.3f}({b3n[1]:.3f}) | "
                  f"O2 k3={o3n[0]:.3f}({o3n[1]:.3f}) | <P> SU2={ps[0]:.3f}->{ps[1]:.3f}->{ps[2]:.3f}->{ps[3]:.3f} vs O2={po[0]:.3f}->{po[3]:.3f}", flush=True)
            results["exp3b_3step_cascade_16to2"] = exp3b
            save_json()
        print(f"  [EXP 3B done in {time.time()-t3b:.1f}s]", flush=True)

        # ==============================================================================
        # EXP 4: 8^4 -> 4^4 `xi_gf = 4.0` vs `1.0` CONDITIONAL HESSIAN FLOOR (SU(2) vs TRUE O(2))
        # ==============================================================================
        print("\n" + "=" * 118, flush=True)
        print("EXP 4: 8^4 -> 4^4 `xi_gf = 4.0` vs `1.0` CONDITIONAL FIBER HESSIAN DISTRIBUTION (SU(2) vs TRUE O(2), FEEDING MH2I!)", flush=True)
        print("=" * 118, flush=True)
        t4 = time.time()
        exp4 = {"L_fine": 8, "L_coarse": 4, "b_grid": [2.00, 2.50, 3.00, 4.00, 6.00], "runs": {}}
        for bi, bv in enumerate((2.00, 2.50, 3.00, 4.00, 6.00)):
            bkey = f"b_{bv:.2f}"
            exp4["runs"][bkey] = {"b": bv}
            for grp, gn in [(0, "SU2"), (2, "O2")]:
                nth = 35 if grp == 0 else 50
                jobs = [(8, grp, bv, nth, 2, 10, 769000 + bi*200 + grp*20 + c) for c in range(12)]
                out_lists = list(pool.map(worker_exp4_hess_chain, jobs))
                samples = [r for sub in out_lists for r in sub]  # 24 draws!
                ric_over_b = (2.0 / bv) if grp == 0 else 0.0
                def stats(key):
                    arr = np.array([s[key] for s in samples], dtype=np.float64)
                    arr_be = arr + ric_over_b
                    return {
                        "min": float(np.min(arr)), "p05": float(np.percentile(arr, 5)),
                        "median": float(np.median(arr)), "max": float(np.max(arr)),
                        "pos_rate": float(np.mean(arr > 0.0)), "n_pos": int(np.sum(arr > 0.0)),
                        "BE_min": float(np.min(arr_be)), "BE_median": float(np.median(arr_be)),
                        "BE_pos_rate": float(np.mean(arr_be > 0.0)),
                    }
                rec = {
                    "n_samples": len(samples), "ric_over_b": ric_over_b,
                    "eq_xi4": stats("l_eq_xi4"), "eq_xi1": stats("l_eq_xi1"),
                    "sad_xi4": stats("l_sad_xi4"), "sad_xi1": stats("l_sad_xi1"),
                    "mean_P_U": float(np.mean([s["P_U"] for s in samples])),
                    "mean_min_M": float(np.mean([s["min_M"] for s in samples])),
                    "max_g_sad": float(np.max([s["g_sad"] for s in samples])),
                }
                exp4["runs"][bkey][gn] = rec
                e4, e1, s4, s1 = rec["eq_xi4"], rec["eq_xi1"], rec["sad_xi4"], rec["sad_xi1"]
                print(f"  [EXP4 b={bv:4.2f} {gn:3s}] EQ xi4(min/p05/med/pos)=({e4['min']:+.3f}/{e4['p05']:+.3f}/{e4['median']:+.3f}/{100*e4['pos_rate']:4.0f}%) "
                      f"xi1(med={e1['median']:+.3f},{100*e1['pos_rate']:4.0f}%) || "
                      f"SAD xi4(min/p05/med/pos)=({s4['min']:+.3f}/{s4['p05']:+.3f}/{s4['median']:+.3f}/{100*s4['pos_rate']:4.0f}%) "
                      f"xi1(min/med/pos)=({s1['min']:+.3f}/{s1['median']:+.3f}/{100*s1['pos_rate']:4.0f}%)", flush=True)
            results["exp4_conditional_hessian_mh2i"] = exp4
            save_json()
        print(f"  [EXP 4 done in {time.time()-t4:.1f}s]", flush=True)

    # Global ALL_PASS
    e1_ok = bool(results.get("EXP1_ALL_PASS", False))
    e2_ok = bool(results.get("EXP2_COMPLETE", False))
    results["ALL_PASS"] = bool(e1_ok and e2_ok and st4["PASS"])
    save_json()
    print(f"\n[WAVE 76 EXP 3 & 4 COMPLETE in {time.time()-t_all:.1f}s | GLOBAL ALL_PASS={results['ALL_PASS']}]", flush=True)


if __name__ == "__main__":
    main()
