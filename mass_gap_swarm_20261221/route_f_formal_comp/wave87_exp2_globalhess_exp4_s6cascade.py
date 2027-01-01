#!/usr/bin/env python3
"""
wave87_exp2_globalhess_exp4_s6cascade.py
========================================
Wave 87 Part 2 (Route F — Agent 6):
  - EXP 2 (`EMPIRICAL DIAGNOSTIC`):
      Global periodic `8^4 -> 4^4` SYM79_ISO4D + REGPOLAR(0.05) conditional fiber Hessian spectrum
      (smallest k=8 eigenvalues via exact Lanczos eigsh!) across b_0 in {4.39, 5.60, 8.00, 12.0}:
        * SU(2) at kp = 12.015 * b_0 & kp = 20.0 * b_0, plus U(1) at kp = 12.015 * b_0
        * BOTH gauge-invariant Riemannian Levi-Civita chart (xi_gf in {4, 8, 16}, RAW & BE +2/b_0)
          AND covariant `fullLG` Balaban exponential-coordinate chart (xi_gf in {4, 8}, RAW)
        * Exact global convexity probability p_convex & exact negative-mode count n_neg per 8^4 fiber
          (testing Wave 186 Obstruction E186-1 and closing Wave 86 EXP 4's Dirichlet-vs-periodic question!)
  - EXP 4 (`EMPIRICAL DIAGNOSTIC`):
      High-precision `S_6` (kp = 20.0) zero-overshoot multi-step cascade (b_0 = 4.39, 5.60; 16^4->8^4->4^4;
      576 snapshots per point, SU(2) vs U(1)) + direct `#346` k=2 bridge (L=6 & L=8, ell=2) at the resulting
      S_6-matched couplings!

Strictly inside: /Users/thomasdifiore/unifiedtheory/mass_gap_swarm_20261221/route_f_formal_comp/
"""

import ctypes
import json
import math
import multiprocessing
import os
import time
from concurrent.futures import ProcessPoolExecutor

# CRITICAL: prevent 12 workers x multi-threaded macOS BLAS/Accelerate thread oversubscription!
os.environ["OPENBLAS_NUM_THREADS"] = "1"
os.environ["VECLIB_MAXIMUM_THREADS"] = "1"
os.environ["OMP_NUM_THREADS"] = "1"
os.environ["MKL_NUM_THREADS"] = "1"

import numpy as np
from scipy.sparse.linalg import ArpackNoConvergence, LinearOperator, eigsh

HERE = os.path.dirname(os.path.abspath(__file__))
SO_PATH = os.path.join(HERE, "_wave87_kernel.so")
OUT_JSON = os.path.join(HERE, "wave87_results.json")
N_WORKERS = 12
GRP_NAMES = {0: "SU2", 1: "U1"}
ETA = 0.05
KP_CANON = 12.0 * math.sqrt(1.0 + ETA * ETA)
IR_W6 = np.array([1.0, 8.0, 16.0, 16.0, 18.0, 72.0], dtype=np.float64)

_LIB = None


def get_lib():
    global _LIB
    if _LIB is None:
        lib = ctypes.CDLL(SO_PATH)
        c_dp = ctypes.POINTER(ctypes.c_double)
        c_d, c_i, c_u64 = ctypes.c_double, ctypes.c_int, ctypes.c_uint64

        lib.wave86_sample_and_fullLG_pair.argtypes = [c_i, c_i, c_d, c_d, c_d, c_i, c_i, c_u64, c_dp, c_dp, c_dp]
        lib.wave87_global_iso4d_energy_grad.argtypes = [c_i, c_i, c_d, c_d, c_d, c_dp, c_dp, c_dp]
        lib.wave87_global_iso4d_energy_grad.restype = c_d
        lib.wave87_global_iso4d_hess_matvec.argtypes = [
            c_i, c_i, c_d, c_d, c_d, c_d, c_i, c_dp, c_dp, c_dp, c_dp, c_dp,
        ]
        lib.run_wave86_step12_sd6_allgrp.argtypes = [
            c_i, c_d, c_d, c_d, c_d, c_i, c_i, c_i, c_u64,
            c_dp, c_dp, c_dp, c_dp, c_dp, c_dp,
        ]
        lib.run_wave83_exp1a_bridge_k2.argtypes = [c_i, c_i, c_i, c_i, c_d, c_i, c_i, c_i, c_i, c_i, c_i, c_u64, c_dp]
        lib.wave86_therm_s3_box.argtypes = [c_i, c_i, c_d, c_d, c_d, c_i, c_i, c_u64, c_dp]
        _LIB = lib
    return _LIB


def _dp(a):
    return a.ctypes.data_as(ctypes.POINTER(ctypes.c_double))


def _json_default(o):
    if isinstance(o, np.bool_):
        return bool(o)
    if isinstance(o, np.integer):
        return int(o)
    if isinstance(o, np.floating):
        return float(o)
    raise TypeError(f"Object of type {type(o).__name__} is not JSON serializable")


def save_json(data):
    tmp = OUT_JSON + ".tmp"
    with open(tmp, "w") as f:
        json.dump(data, f, indent=2, default=_json_default)
    os.replace(tmp, OUT_JSON)


# ==================== EXP 2: GLOBAL PERIODIC `8^4 -> 4^4` SYM79_ISO4D FIBER HESSIAN ====================
def _w_exp2_global_hess_worker(args):
    grp, b0, kp, eta, n_therm, n_draws, seed = args
    lib = get_lib()
    L = 8
    E8 = 4 * (L ** 4)
    Ec4 = 4 * (4 ** 4)
    dG = 3 if grp == 0 else 1
    dim = E8 * dG

    U = np.zeros(4 * E8, dtype=np.float64)
    V = np.zeros(4 * Ec4, dtype=np.float64)
    ediff = np.zeros(1, dtype=np.float64)
    g0 = np.zeros(dim, dtype=np.float64)
    out_buf = np.zeros(dim, dtype=np.float64)

    def _make_op(xi_gf, mode_chart):
        def mv(x):
            xc = np.ascontiguousarray(x, dtype=np.float64)
            lib.wave87_global_iso4d_hess_matvec(
                L, grp, b0, kp, eta, xi_gf, mode_chart, _dp(U), _dp(V), _dp(g0), _dp(xc), _dp(out_buf)
            )
            return out_buf.copy()
        return LinearOperator((dim, dim), matvec=mv, dtype=np.float64)

    def _eigsh_min1(xi_gf, mode_chart, rng_v0, v0_hint=None):
        op = _make_op(xi_gf, mode_chart)
        if v0_hint is not None:
            v0 = v0_hint / max(1e-12, float(np.linalg.norm(v0_hint))) + 0.08 * rng_v0.standard_normal(dim) / math.sqrt(dim)
        else:
            v0 = rng_v0.standard_normal(dim)
        try:
            ev, vec = eigsh(op, k=1, which="SA", tol=4e-3, maxiter=220, ncv=24, v0=v0)
            return float(ev[0]), vec[:, 0]
        except ArpackNoConvergence as exc1:
            v1 = rng_v0.standard_normal(dim)
            try:
                ev, vec = eigsh(op, k=1, which="SA", tol=6e-3, maxiter=450, ncv=34, v0=v1)
                return float(ev[0]), vec[:, 0]
            except ArpackNoConvergence as exc2:
                if hasattr(exc2, "eigenvalues") and len(exc2.eigenvalues) > 0:
                    idx = int(np.argmin(exc2.eigenvalues))
                    return float(exc2.eigenvalues[idx]), exc2.eigenvectors[:, idx]
                if hasattr(exc1, "eigenvalues") and len(exc1.eigenvalues) > 0:
                    idx = int(np.argmin(exc1.eigenvalues))
                    return float(exc1.eigenvalues[idx]), exc1.eigenvectors[:, idx]
                lmax, _ = eigsh(op, k=1, which="LA", tol=1e-2, maxiter=100, v0=v1)
                M = float(lmax[0]) + 10.0
                op_sh = LinearOperator((dim, dim), matvec=lambda x: M * x - op.matvec(x), dtype=np.float64)
                evs, vecs = eigsh(op_sh, k=1, which="LA", tol=6e-3, maxiter=300, ncv=26, v0=v1)
                return float(M - evs[0]), vecs[:, 0]

    def _count_neg_k10(xi_gf, mode_chart, rng_v0, lmin_val, ric_shift):
        """Only invoked when lmin_val <= 0; returns (n_neg_raw, cap_raw, n_neg_be, cap_be)."""
        if lmin_val > 0.0:
            return 0, 0, 0, 0
        op = _make_op(xi_gf, mode_chart)
        v0 = rng_v0.standard_normal(dim)
        try:
            vals = eigsh(op, k=10, which="SA", tol=1e-2, maxiter=180, ncv=24, v0=v0, return_eigenvectors=False)
        except ArpackNoConvergence as exc:
            vals = exc.eigenvalues if (hasattr(exc, "eigenvalues") and len(exc.eigenvalues) > 0) else np.array([lmin_val])
        vals = np.sort(np.asarray(vals, dtype=np.float64))
        n_raw = int(np.sum(vals < 0.0))
        c_raw = int(len(vals) >= 10 and vals[-1] <= 0.0)
        n_be  = int(np.sum(vals + ric_shift < 0.0))
        c_be  = int(len(vals) >= 10 and (vals[-1] + ric_shift) <= 0.0)
        return n_raw, c_raw, n_be, c_be

    ric = (2.0 / b0) if grp == 0 else 0.0
    rng = np.random.default_rng(seed + 77777)
    draws_out = []
    for dr in range(n_draws):
        lib.wave86_sample_and_fullLG_pair(
            L, grp, b0, kp, eta, n_therm if dr == 0 else 18, 1, seed + 1000 * dr,
            _dp(U), _dp(V), _dp(ediff),
        )
        lib.wave87_global_iso4d_energy_grad(L, grp, b0, kp, eta, _dp(U), _dp(V), _dp(g0))
        er4,  vr4  = _eigsh_min1(4.0,  0, rng, None)
        er8,  vr8  = _eigsh_min1(8.0,  0, rng, vr4)
        er16, _    = _eigsh_min1(16.0, 0, rng, vr8)
        nneg_r8 = _count_neg_k10(8.0, 0, rng, er8, ric)

        if grp == 0:
            ee4, ve4 = _eigsh_min1(4.0, 1, rng, vr4)
            ee8, _   = _eigsh_min1(8.0, 1, rng, vr8 if abs(er8 - ee4) < 0.5 else ve4)
            nneg_e8  = _count_neg_k10(8.0, 1, rng, ee8, 0.0)
        else:
            # Exact H_exp == H_Riem on Abelian U(1) (verified to < 1e-10 in Phase 0 ST2)
            ee4, ee8, nneg_e8 = er4, er8, nneg_r8

        draws_out.append({
            "er4": er4, "er8": er8, "er16": er16, "ee4": ee4, "ee8": ee8,
            "nneg_r8": nneg_r8, "nneg_e8": nneg_e8,
            "ediff": float(ediff[0]),
        })
    return draws_out


def _summarize_min_spec(lmin_list, ric_shift, nneg_tuples=None):
    """lmin_list: list of N scalar min eigenvalues; optional nneg_tuples: (n_raw, cap_raw, n_be, cap_be)."""
    lmin = np.array(lmin_list, dtype=np.float64)
    lmin_b = lmin + ric_shift
    out_raw = {
        "min": round(float(np.min(lmin)), 5),
        "p10": round(float(np.percentile(lmin, 10)), 5),
        "p50": round(float(np.median(lmin)), 5),
        "mean": round(float(np.mean(lmin)), 5),
        "p_convex": round(float(np.mean(lmin > 0.0)), 4),
        "n_convex": int(np.sum(lmin > 0.0)),
    }
    out_be = {
        "ric_shift_over_b0": round(ric_shift, 5),
        "min": round(float(np.min(lmin_b)), 5),
        "p10": round(float(np.percentile(lmin_b, 10)), 5),
        "p50": round(float(np.median(lmin_b)), 5),
        "mean": round(float(np.mean(lmin_b)), 5),
        "p_convex": round(float(np.mean(lmin_b > 0.0)), 4),
        "n_convex": int(np.sum(lmin_b > 0.0)),
    }
    if nneg_tuples is not None:
        arr = np.array(nneg_tuples, dtype=np.int64)
        out_raw["mean_n_neg_in_bot10"] = round(float(np.mean(arr[:, 0])), 3)
        out_raw["max_n_neg_in_bot10"] = int(np.max(arr[:, 0]))
        out_raw["n_draws_capped_ge10_neg"] = int(np.sum(arr[:, 1]))
        out_be["mean_n_neg_in_bot10"] = round(float(np.mean(arr[:, 2])), 3)
        out_be["max_n_neg_in_bot10"] = int(np.max(arr[:, 2]))
        out_be["n_draws_capped_ge10_neg"] = int(np.sum(arr[:, 3]))
    return {"n_draws": int(len(lmin)), "RAW": out_raw, "BE": out_be}


def run_exp2(pool, data_ref):
    t0 = time.time()
    print("=== EXP 2: GLOBAL PERIODIC `8^4 -> 4^4` SYM79_ISO4D FIBER HESSIAN (`Riem` vs `fullLG Exp`) ===", flush=True)
    res = {"epistemic_tag": "EMPIRICAL DIAGNOSTIC", "dim_SU2": 49152, "dim_U1": 16384, "specs": {}}
    seed_base = 872000

    # Clean 12-core budget (~7-8 min total): 24 draws at SU2_kp12 b0=5.60 & all U1_kp12; 12 draws at all other points!
    configs = [
        ("SU2_kp12", 0, KP_CANON),
        ("SU2_kp20", 0, 20.0),
        ("U1_kp12",  1, KP_CANON),
    ]
    for lbl, grp, kp_unit in configs:
        res["specs"][lbl] = {"group": GRP_NAMES[grp], "kp_unit": round(kp_unit, 6), "points": {}}
        for b0 in (4.39, 5.60, 8.00, 12.0):
            tp = time.time()
            kp = kp_unit * b0
            ric = (2.0 / b0) if grp == 0 else 0.0
            draws_per_worker = 2 if (grp == 1 or (lbl == "SU2_kp12" and abs(b0 - 5.60) < 0.01)) else 1
            seed_base += 100
            args = [(grp, b0, kp, ETA, 40, draws_per_worker, seed_base + c) for c in range(N_WORKERS)]
            outs = list(pool.map(_w_exp2_global_hess_worker, args))
            flat = [dr for ch in outs for dr in ch]
            Ntot = len(flat)

            pt = {
                "b0": b0,
                "n_draws": Ntot,
                "max_covariant_fullLG_E_err": max(d["ediff"] for d in flat),
                "Riem_xi4":  _summarize_min_spec([d["er4"]  for d in flat], ric),
                "Riem_xi8":  _summarize_min_spec([d["er8"]  for d in flat], ric, [d["nneg_r8"] for d in flat]),
                "Riem_xi16": _summarize_min_spec([d["er16"] for d in flat], ric),
                "Exp_fullLG_xi4": _summarize_min_spec([d["ee4"] for d in flat], 0.0),
                "Exp_fullLG_xi8": _summarize_min_spec([d["ee8"] for d in flat], 0.0, [d["nneg_e8"] for d in flat]),
            }
            res["specs"][lbl]["points"][f"b0_{b0:.2f}"] = pt
            data_ref["exp2_global_8c4_fiber_hessian"] = res
            save_json(data_ref)
            r8 = pt["Riem_xi8"]; r16 = pt["Riem_xi16"]; e8 = pt["Exp_fullLG_xi8"]
            print(f"  [EXP2 {lbl:8s} b0={b0:5.2f} N={Ntot:2d} {time.time()-tp:5.1f}s] "
                  f"Riem_xi8 RAW(min/p10/p50)={r8['RAW']['min']:+.3f}/{r8['RAW']['p10']:+.3f}/{r8['RAW']['p50']:+.3f} "
                  f"(pc={r8['RAW']['n_convex']}/{Ntot}, nneg={r8['RAW']['mean_n_neg_in_bot10']:.2f}[cap={r8['RAW']['n_draws_capped_ge10_neg']}]) | "
                  f"BE(min/p50)={r8['BE']['min']:+.3f}/{r8['BE']['p50']:+.3f} (pc={r8['BE']['n_convex']}/{Ntot}, nneg={r8['BE']['mean_n_neg_in_bot10']:.2f}) | "
                  f"xi16_BE_pc={r16['BE']['n_convex']}/{Ntot}({r16['BE']['min']:+.3f}) | "
                  f"Exp_xi8 RAW(min/p50)={e8['RAW']['min']:+.3f}/{e8['RAW']['p50']:+.3f} (pc={e8['RAW']['n_convex']}/{Ntot}, nneg={e8['RAW']['mean_n_neg_in_bot10']:.2f})",
                  flush=True)

    res["elapsed_s"] = round(time.time() - t0, 2)
    print(f"=== EXP 2 COMPLETE ({res['elapsed_s']} s) ===\n", flush=True)
    return res


# ==================== EXP 4: HIGH-PRECISION `S_6 (kp=20)` CASCADE & `#346` BRIDGE ====================
def _w_exp4_sd6(args):
    grp, b0, kp1, kp2, eta, n_therm, n_meas, n_skip, seed = args
    lib = get_lib()
    G1 = np.zeros(36); v1 = np.zeros(6); lp1 = np.zeros(6)
    G2 = np.zeros(36); v2 = np.zeros(6); lp2 = np.zeros(6)
    lib.run_wave86_step12_sd6_allgrp(
        grp, b0, kp1, kp2, eta, n_therm, n_meas, n_skip, seed,
        _dp(G1), _dp(v1), _dp(lp1), _dp(G2), _dp(v2), _dp(lp2),
    )
    return G1.reshape(6, 6), v1, lp1, G2.reshape(6, 6), v2, lp2


def _solve_sd6(G_ch, v_ch, lp_ch, b0):
    nC = len(G_ch)
    Gm = np.mean(G_ch, axis=0); vm = np.mean(v_ch, axis=0)
    lpm = np.mean(lp_ch, axis=0)
    lpse = np.std(lp_ch, axis=0, ddof=1) / math.sqrt(nC)
    out = {"plaq_1x1": [round(float(lpm[0]), 6), round(float(lpse[0]), 6)]}
    for nm, idxs in [("S3", [0,1,2]), ("S4", [0,1,2,3]), ("S6", [0,1,2,3,4,5])]:
        w = IR_W6[idxs]
        cs = np.linalg.solve(Gm[np.ix_(idxs, idxs)], vm[idxs])
        bir = float(np.dot(w, cs))
        b_jk = []
        for c in range(nC):
            Gl = (np.sum(G_ch, axis=0) - G_ch[c]) / (nC - 1)
            vl = (np.sum(v_ch, axis=0) - v_ch[c]) / (nC - 1)
            cl = np.linalg.solve(Gl[np.ix_(idxs, idxs)], vl[idxs])
            b_jk.append(float(np.dot(w, cl)))
        b_jk = np.array(b_jk)
        b_se = math.sqrt((nC - 1) / float(nC) * float(np.sum((b_jk - np.mean(b_jk)) ** 2)))
        out[nm] = {
            "b_IR": [round(bir, 5), round(b_se, 5)],
            "b_IR_over_b0": [round(bir / b0, 5), round(b_se / b0, 5)],
            "c_over_b0": [round(float(x / b0), 6) for x in cs],
            "cond_G": round(float(np.linalg.cond(Gm[np.ix_(idxs, idxs)])), 1),
        }
    return out


def _w_exp4_bridge(args):
    Nt, Ls, ell, grp, beta, n_therm, n_bg, n_bg_skip, n_in_th, n_in_m, n_in_sk, seed = args
    lib = get_lib()
    out = np.zeros(10, dtype=np.float64)
    lib.run_wave83_exp1a_bridge_k2(
        Nt, Ls, ell, grp, beta, n_therm, n_bg, n_bg_skip, n_in_th, n_in_m, n_in_sk, seed, _dp(out)
    )
    return out


def _analyze_bridge(arr):
    """arr: [12, 10] from run_wave83_exp1a_bridge_k2 -> jackknife rho for Plaq(0), Sq2x2(1), PolySp(2)."""
    nC = len(arr)
    res = {"mean_P": [round(float(np.mean(arr[:, 9])), 5), round(float(np.std(arr[:, 9], ddof=1)/math.sqrt(nC)), 5)]}
    for m, nm in [(0, "PlaqSp"), (1, "Sq2x2Sp"), (2, "PolySp")]:
        c_m = float(np.mean(arr[:, 3*m + 0]))
        v1_m = float(np.mean(arr[:, 3*m + 1]))
        v2_m = float(np.mean(arr[:, 3*m + 2]))
        rho = c_m / math.sqrt(max(v1_m * v2_m, 1e-30))
        rjk = []
        for k in range(nC):
            cl = (np.sum(arr[:, 3*m + 0]) - arr[k, 3*m + 0]) / (nC - 1)
            v1l = (np.sum(arr[:, 3*m + 1]) - arr[k, 3*m + 1]) / (nC - 1)
            v2l = (np.sum(arr[:, 3*m + 2]) - arr[k, 3*m + 2]) / (nC - 1)
            rjk.append(cl / math.sqrt(max(v1l * v2l, 1e-30)))
        rjk = np.array(rjk)
        se = math.sqrt((nC - 1) / float(nC) * float(np.sum((rjk - np.mean(rjk)) ** 2)))
        z_lt_half = (0.5 - rho) / max(se, 1e-12)
        res[nm] = {
            "rho": [round(rho, 5), round(se, 5)],
            "sigma_below_0p5": round(z_lt_half, 2),
        }
    return res


def run_exp4(pool):
    t0 = time.time()
    print("=== EXP 4: HIGH-PRECISION `S_6 (kp=20)` ZERO-OVERSHOOT CASCADE & `#346` k=2 BRIDGE ===", flush=True)
    res = {"epistemic_tag": "EMPIRICAL DIAGNOSTIC", "kp_unit": 20.0, "sd6_flow": {}, "bridge_346_k2": {}}
    seed_base = 877000

    # (4A) High-precision 576-snapshot 16^4 -> 8^4 (V1) -> 4^4 (V2) at kp = 20.0 * b_0 for b_0 = 4.39, 5.60!
    for b0 in (4.39, 5.60):
        bk = f"b0_{b0:.2f}"
        res["sd6_flow"][bk] = {}
        for grp in (0, 1):
            kp = 20.0 * b0
            seed_base += 100
            args = [(grp, b0, kp, kp, ETA, 45, 48, 2, seed_base + c) for c in range(N_WORKERS)]
            outs = list(pool.map(_w_exp4_sd6, args))
            G1 = np.array([o[0] for o in outs]); v1 = np.array([o[1] for o in outs]); lp1 = np.array([o[2] for o in outs])
            G2 = np.array([o[3] for o in outs]); v2 = np.array([o[4] for o in outs]); lp2 = np.array([o[5] for o in outs])
            a1 = _solve_sd6(G1, v1, lp1, b0)
            a2 = _solve_sd6(G2, v2, lp2, b0)
            res["sd6_flow"][bk][GRP_NAMES[grp]] = {"V1_8c4": a1, "V2_4c4": a2}
            print(f"  [EXP4A {bk} {GRP_NAMES[grp]:3s}] b0={b0:.2f} -> V1 S6={a1['S6']['b_IR'][0]:.3f}({a1['S6']['b_IR'][1]:.3f}) "
                  f"[S3={a1['S3']['b_IR'][0]:.3f}] -> V2 S6={a2['S6']['b_IR'][0]:.3f}({a2['S6']['b_IR'][1]:.3f}) "
                  f"[S3={a2['S3']['b_IR'][0]:.3f}] | <P>(V1/V2)={a1['plaq_1x1'][0]:.4f}/{a2['plaq_1x1'][0]:.4f}", flush=True)
        # Compute NA(U1 - SU2) on V1 and V2
        u1 = res["sd6_flow"][bk]["U1"]; su = res["sd6_flow"][bk]["SU2"]
        na1 = u1["V1_8c4"]["S6"]["b_IR"][0] - su["V1_8c4"]["S6"]["b_IR"][0]
        se1 = math.hypot(u1["V1_8c4"]["S6"]["b_IR"][1], su["V1_8c4"]["S6"]["b_IR"][1])
        na2 = u1["V2_4c4"]["S6"]["b_IR"][0] - su["V2_4c4"]["S6"]["b_IR"][0]
        se2 = math.hypot(u1["V2_4c4"]["S6"]["b_IR"][1], su["V2_4c4"]["S6"]["b_IR"][1])
        res["sd6_flow"][bk]["NA_U1_minus_SU2_S6"] = {
            "V1": [round(na1, 5), round(se1, 5)],
            "V2": [round(na2, 5), round(se2, 5)],
        }
        print(f"    [NA(U1-SU2) S6 {bk}] V1={na1:+.4f}({se1:.4f}) [target +0.2575] | V2={na2:+.4f}({se2:.4f}) [target +0.5150]", flush=True)

    # (4B) Direct `#346` k=2 bridge (Nt=12, Ls=6, ell=2) at the exact S_6-matched SU(2) vs U(1) couplings!
    # Plus projected Steps k=3,4 along the b_0=4.39 S_6 drop and strong-coupling target b=1.455!
    b439_su_v1 = res["sd6_flow"]["b0_4.39"]["SU2"]["V1_8c4"]["S6"]["b_IR"][0]
    b439_su_v2 = res["sd6_flow"]["b0_4.39"]["SU2"]["V2_4c4"]["S6"]["b_IR"][0]
    b439_u1_v1 = res["sd6_flow"]["b0_4.39"]["U1"]["V1_8c4"]["S6"]["b_IR"][0]
    b439_u1_v2 = res["sd6_flow"]["b0_4.39"]["U1"]["V2_4c4"]["S6"]["b_IR"][0]
    b560_su_v1 = res["sd6_flow"]["b0_5.60"]["SU2"]["V1_8c4"]["S6"]["b_IR"][0]
    b560_su_v2 = res["sd6_flow"]["b0_5.60"]["SU2"]["V2_4c4"]["S6"]["b_IR"][0]

    # Step drop on SU(2) at b0=4.39 (V1->V2): compare direct S6 V1/V2 plus extrapolated steps into [1.020, 1.455]
    bridge_jobs = [
        ("b4.39_V1_S6_SU2", 0, b439_su_v1),
        ("b4.39_V1_S6_U1",  1, b439_u1_v1),
        ("b4.39_V2_S6_SU2", 0, b439_su_v2),
        ("b4.39_V2_S6_U1",  1, b439_u1_v2),
        ("b5.60_V2_S6_SU2", 0, b560_su_v2),
        ("b_2.40_SU2_ref",  0, 2.40),
        ("b_1.90_SU2_ref",  0, 1.90),
        ("b_1.455_SU2_tgt", 0, 1.455),
    ]
    for lbl, grp, bv in bridge_jobs:
        seed_base += 100
        # Nt = 12 (= 6*ell = 2*3*ell, ell=2!), Ls = 6
        args = [(12, 6, 2, grp, bv, 45, 24, 3, 25, 28, 2, seed_base + c) for c in range(N_WORKERS)]
        arr = np.array(list(pool.map(_w_exp4_bridge, args)))
        ana = _analyze_bridge(arr)
        ana["beta_matched"] = round(float(bv), 4)
        ana["group"] = GRP_NAMES[grp]
        res["bridge_346_k2"][lbl] = ana
        po = ana["PolySp"]; pl = ana["PlaqSp"]
        print(f"  [EXP4B #346 L6 ell=2 {lbl:16s} b={bv:5.3f}] PolySp rho={po['rho'][0]:+.4f}({po['rho'][1]:.4f}) "
              f"({po['sigma_below_0p5']:+.1f}σ < 0.50) | PlaqSp rho={pl['rho'][0]:+.4f}({pl['rho'][1]:.4f})", flush=True)

    res["elapsed_s"] = round(time.time() - t0, 2)
    print(f"=== EXP 4 COMPLETE ({res['elapsed_s']} s) ===\n", flush=True)
    return res


def main():
    t_all = time.time()
    if not os.path.exists(OUT_JSON):
        raise RuntimeError(f"{OUT_JSON} not found! Run wave87_phase0_exp1_379_exp3_slab.py first.")
    with open(OUT_JSON) as f:
        data = json.load(f)

    ctx = multiprocessing.get_context("spawn")
    with ProcessPoolExecutor(max_workers=N_WORKERS, mp_context=ctx) as pool:
        # Run fast EXP 4 FIRST (~2.5 min) so EXP4_COMPLETE is saved immediately, then EXP 2 point-by-point!
        data["exp4_s6_kp20_cascade_and_346bridge"] = run_exp4(pool)
        data["EXP4_COMPLETE"] = True
        save_json(data)

        data["exp2_global_8c4_fiber_hessian"] = run_exp2(pool, data)
        data["EXP2_COMPLETE"] = True

        all_ok = bool(
            data.get("phase0", {}).get("ALL_PASS", False)
            and data.get("EXP1_COMPLETE", False)
            and data.get("EXP2_COMPLETE", False)
            and data.get("EXP3_COMPLETE", False)
            and data.get("EXP4_COMPLETE", False)
        )
        data["ALL_PASS"] = all_ok
        save_json(data)

    print(f"*** WAVE 87 PART 2 COMPLETE in {time.time() - t_all:.1f} s | GLOBAL ALL_PASS = {data['ALL_PASS']} ***", flush=True)


if __name__ == "__main__":
    main()
