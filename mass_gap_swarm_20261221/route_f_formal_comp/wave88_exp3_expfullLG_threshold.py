#!/usr/bin/env python3
"""
wave88_exp3_expfullLG_threshold.py
==================================
Wave 88 Part 2 (Route F — Agent 6):
  - EXP 3 (`EMPIRICAL DIAGNOSTIC`):
      Pin down the EXACT global periodic `8^4 -> 4^4` (`dim = 49,152`) SYM79_ISO4D + REGPOLAR(0.05)
      convexity threshold between b_0 = 4.39 and b_0 = 5.60 across:
        b_0 in {4.60, 4.80, 5.00, 5.20, 5.40}  x  kp_unit in {12.015, 20.0}  (SU(2), N = 12 draws/pt)
      measuring ALL THREE chart Hessians at xi_gf in {4.0, 8.0}:
        (1) `Riem` (gauge-invariant Levi-Civita: RAW & BE +2/b_0)
        (2) `Exp_fullLG` RAW (Balaban covariant exponential-coordinate action Hessian d^2 S(Phi(A))/dA^2 / b_0)
        (3) `Exp_fullLG_Jac` (EXACT Balaban effective-potential Hessian adding (1/b_0) Hess_A(-2 log(sin|A|/|A|)) >= 2/(3 b_0) I!)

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
SO_PATH = os.path.join(HERE, "_wave88_kernel.so")
OUT_JSON = os.path.join(HERE, "wave88_results.json")
N_WORKERS = 12
ETA = 0.05
KP_CANON = 12.0 * math.sqrt(1.0 + ETA * ETA)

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
        lib.wave88_global_iso4d_hess_matvec.argtypes = [
            c_i, c_i, c_d, c_d, c_d, c_d, c_i, c_dp, c_dp, c_dp, c_dp, c_dp,
        ]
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


def _w_exp3_worker(args):
    b0, kp, eta, n_therm, seed = args
    lib = get_lib()
    L = 8; grp = 0; E8 = 4 * (L ** 4); Ec4 = 4 * (4 ** 4); dim = 3 * E8

    U = np.zeros(4 * E8, dtype=np.float64)
    V = np.zeros(4 * Ec4, dtype=np.float64)
    ediff = np.zeros(1, dtype=np.float64)
    g0 = np.zeros(dim, dtype=np.float64)
    out_buf = np.zeros(dim, dtype=np.float64)

    lib.wave86_sample_and_fullLG_pair(L, grp, b0, kp, eta, n_therm, 1, seed, _dp(U), _dp(V), _dp(ediff))
    lib.wave87_global_iso4d_energy_grad(L, grp, b0, kp, eta, _dp(U), _dp(V), _dp(g0))

    def _eigsh_min1(xi_gf, mode_chart, rng_v0, v0_hint=None):
        def mv(x):
            xc = np.ascontiguousarray(x, dtype=np.float64)
            lib.wave88_global_iso4d_hess_matvec(
                L, grp, b0, kp, eta, xi_gf, mode_chart, _dp(U), _dp(V), _dp(g0), _dp(xc), _dp(out_buf)
            )
            return out_buf.copy()
        op = LinearOperator((dim, dim), matvec=mv, dtype=np.float64)
        if v0_hint is not None:
            v0 = v0_hint / max(1e-12, float(np.linalg.norm(v0_hint))) + 0.06 * rng_v0.standard_normal(dim) / math.sqrt(dim)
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
                op_sh = LinearOperator((dim, dim), matvec=lambda x: M * x - mv(x), dtype=np.float64)
                evs, vecs = eigsh(op_sh, k=1, which="LA", tol=6e-3, maxiter=300, ncv=26, v0=v1)
                return float(M - evs[0]), vecs[:, 0]

    rng = np.random.default_rng(seed + 88333)
    r4, vr4 = _eigsh_min1(4.0, 0, rng, None)
    r8, vr8 = _eigsh_min1(8.0, 0, rng, vr4)
    e4, ve4 = _eigsh_min1(4.0, 1, rng, vr4)
    e8, ve8 = _eigsh_min1(8.0, 1, rng, vr8)
    j4, _   = _eigsh_min1(4.0, 2, rng, ve4)
    j8, _   = _eigsh_min1(8.0, 2, rng, ve8)

    return {
        "r4": r4, "r8": r8, "e4": e4, "e8": e8, "j4": j4, "j8": j8,
        "ediff": float(ediff[0]),
    }


def _summ(vals, ric=0.0):
    a = np.array(vals, dtype=np.float64)
    out = {
        "n_draws": int(len(a)),
        "min": round(float(np.min(a)), 5),
        "p10": round(float(np.percentile(a, 10)), 5),
        "p50": round(float(np.median(a)), 5),
        "mean": round(float(np.mean(a)), 5),
        "n_convex": int(np.sum(a > 0.0)),
        "p_convex": round(float(np.mean(a > 0.0)), 4),
    }
    if ric > 0.0:
        ab = a + ric
        out["BE"] = {
            "ric_shift_over_b0": round(ric, 5),
            "min": round(float(np.min(ab)), 5),
            "p10": round(float(np.percentile(ab, 10)), 5),
            "p50": round(float(np.median(ab)), 5),
            "n_convex": int(np.sum(ab > 0.0)),
            "p_convex": round(float(np.mean(ab > 0.0)), 4),
        }
    return out


def main():
    t0 = time.time()
    if not os.path.exists(OUT_JSON):
        raise RuntimeError(f"{OUT_JSON} not found! Run Part 1 first.")
    with open(OUT_JSON) as f:
        data = json.load(f)

    print("=== EXP 3: GLOBAL PERIODIC `8^4 -> 4^4` `Exp_fullLG` (+ EXACT HAAR JACOBIAN) THRESHOLD SCAN ===", flush=True)
    res = {"epistemic_tag": "EMPIRICAL DIAGNOSTIC", "dim_SU2": 49152, "scans": {}}
    seed_base = 883000

    ctx = multiprocessing.get_context("spawn")
    with ProcessPoolExecutor(max_workers=N_WORKERS, mp_context=ctx) as pool:
        for lbl, kp_u in [("SU2_kp12", KP_CANON), ("SU2_kp20", 20.0)]:
            res["scans"][lbl] = {"kp_unit": round(kp_u, 6), "points": {}}
            for b0 in (4.60, 4.80, 5.00, 5.20, 5.40):
                tp = time.time()
                kp = kp_u * b0
                ric = 2.0 / b0
                seed_base += 100
                args = [(b0, kp, ETA, 40, seed_base + c) for c in range(N_WORKERS)]
                draws = list(pool.map(_w_exp3_worker, args))
                N = len(draws)
                pt = {
                    "b0": b0,
                    "n_draws": N,
                    "max_covariant_fullLG_E_err": max(d["ediff"] for d in draws),
                    "Riem_xi4":        _summ([d["r4"] for d in draws], ric),
                    "Riem_xi8":        _summ([d["r8"] for d in draws], ric),
                    "Exp_fullLG_xi4":  _summ([d["e4"] for d in draws]),
                    "Exp_fullLG_xi8":  _summ([d["e8"] for d in draws]),
                    "Exp_HaarJac_xi4": _summ([d["j4"] for d in draws]),
                    "Exp_HaarJac_xi8": _summ([d["j8"] for d in draws]),
                    "mean_jac_boost_xi8": round(float(np.mean([d["j8"] - d["e8"] for d in draws])), 5),
                    "exact_floor_2_over_3b0": round(2.0 / (3.0 * b0), 5),
                }
                res["scans"][lbl]["points"][f"b0_{b0:.2f}"] = pt
                data["exp3_global_expfullLG_threshold"] = res
                save_json(data)
                r8 = pt["Riem_xi8"]; e8 = pt["Exp_fullLG_xi8"]; j8 = pt["Exp_HaarJac_xi8"]
                print(f"  [EXP3 {lbl} b0={b0:.2f} {time.time()-tp:5.1f}s] "
                      f"R8_RAW={r8['min']:+.3f}/{r8['p50']:+.3f}({r8['n_convex']}/{N}) "
                      f"R8_BE={r8['BE']['min']:+.3f}/{r8['BE']['p50']:+.3f}({r8['BE']['n_convex']}/{N}) | "
                      f"Exp8_RAW={e8['min']:+.3f}/{e8['p50']:+.3f}({e8['n_convex']}/{N}) | "
                      f"ExpJac8={j8['min']:+.3f}/{j8['p50']:+.3f}({j8['n_convex']}/{N}, +jac={pt['mean_jac_boost_xi8']:+.3f})",
                      flush=True)

    res["elapsed_s"] = round(time.time() - t0, 2)
    data["exp3_global_expfullLG_threshold"] = res
    data["EXP3_COMPLETE"] = True
    data["ALL_PASS"] = bool(
        data.get("phase0", {}).get("ALL_PASS", False)
        and data.get("EXP1_COMPLETE", False)
        and data.get("EXP2_COMPLETE", False)
        and data.get("EXP3_COMPLETE", False)
        and data.get("EXP4_COMPLETE", False)
    )
    save_json(data)
    print(f"\n*** WAVE 88 PART 2 (EXP 3) COMPLETE in {res['elapsed_s']} s | GLOBAL ALL_PASS = {data['ALL_PASS']} ***", flush=True)


if __name__ == "__main__":
    main()
