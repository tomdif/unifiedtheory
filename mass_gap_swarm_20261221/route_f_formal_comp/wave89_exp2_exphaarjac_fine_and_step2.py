#!/usr/bin/env python3
"""
wave89_exp2_exphaarjac_fine_and_step2.py
========================================
Wave 89 Part 2 (Route F — Agent 6):
  - EXP 2A (`EMPIRICAL DIAGNOSTIC`):
      Fine-scan b_0 in {4.70, 4.80, 4.85, 4.90} (N = 24 global periodic `8^4 -> 4^4` fibers each,
      kp = 12.015 * b_0, xi_gf = 8.0) measuring `Riem` (RAW & BE), `Exp_fullLG` (RAW), AND `Exp_HaarJac`
      to pin down the exact minimum b_0 where `Exp_HaarJac` hits 24/24 = 100.0% global periodic convexity!
  - EXP 2B (`EMPIRICAL DIAGNOSTIC`):
      Exact Step-2 (`16^4 -> 8^4 (V_1) -> 4^4 (V_2)`) global periodic `8^4 -> 4^4` fiber Hessian starting
      from `#307`'s b_0 = 4.39 (Wave 79 matched b_1 = 3.714, kp_1 = 12.015 * 4.39, kp_2 = 12.015 * 3.714,
      N = 24 fibers, xi_gf in {4.0, 8.0}), comparing `Riem` (RAW & BE), `Exp_fullLG` (RAW), & `Exp_HaarJac`!

Strictly inside: /Users/thomasdifiore/unifiedtheory/mass_gap_swarm_20261221/route_f_formal_comp/
"""

import ctypes
import json
import math
import multiprocessing
import os
import time
from concurrent.futures import ProcessPoolExecutor

os.environ["OPENBLAS_NUM_THREADS"] = "1"
os.environ["VECLIB_MAXIMUM_THREADS"] = "1"
os.environ["OMP_NUM_THREADS"] = "1"
os.environ["MKL_NUM_THREADS"] = "1"

import numpy as np
from scipy.sparse.linalg import ArpackNoConvergence, LinearOperator, eigsh

HERE = os.path.dirname(os.path.abspath(__file__))
SO_PATH = os.path.join(HERE, "_wave89_kernel.so")
OUT_JSON = os.path.join(HERE, "wave89_results.json")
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
        lib.wave89_sample_step2_fullLG_pair.argtypes = [
            c_i, c_d, c_d, c_d, c_d, c_d, c_i, c_u64, c_dp, c_dp, c_dp,
        ]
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


def _eigsh_min1_helper(lib, L, grp, b_eff, kp, eta, xi_gf, mode_chart, U, V, g0, out_buf, rng_v0, v0_hint=None):
    dim = len(g0)
    def mv(x):
        xc = np.ascontiguousarray(x, dtype=np.float64)
        lib.wave88_global_iso4d_hess_matvec(
            L, grp, b_eff, kp, eta, xi_gf, mode_chart, _dp(U), _dp(V), _dp(g0), _dp(xc), _dp(out_buf)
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


def _w_exp2a_fine(args):
    b0, kp, eta, n_therm, n_draws, seed = args
    lib = get_lib()
    L = 8; grp = 0; E8 = 4*(L**4); Ec4 = 4*(4**4); dim = 3*E8
    U = np.zeros(4*E8); V = np.zeros(4*Ec4); ed = np.zeros(1); g0 = np.zeros(dim); ob = np.zeros(dim)
    rng = np.random.default_rng(seed + 89222)
    out = []
    for dr in range(n_draws):
        lib.wave86_sample_and_fullLG_pair(L, grp, b0, kp, eta, n_therm if dr == 0 else 20, 1, seed + 1000*dr, _dp(U), _dp(V), _dp(ed))
        lib.wave87_global_iso4d_energy_grad(L, grp, b0, kp, eta, _dp(U), _dp(V), _dp(g0))
        r8, vr8 = _eigsh_min1_helper(lib, L, grp, b0, kp, eta, 8.0, 0, U, V, g0, ob, rng, None)
        e8, ve8 = _eigsh_min1_helper(lib, L, grp, b0, kp, eta, 8.0, 1, U, V, g0, ob, rng, vr8)
        j8, _   = _eigsh_min1_helper(lib, L, grp, b0, kp, eta, 8.0, 2, U, V, g0, ob, rng, ve8)
        out.append({"r8": r8, "e8": e8, "j8": j8, "ediff": float(ed[0])})
    return out


def _w_exp2b_step2(args):
    b0, b1_eff, kp1, kp2, eta, n_therm, n_draws, seed = args
    lib = get_lib()
    L = 8; grp = 0; E8 = 4*(L**4); Ec4 = 4*(4**4); dim = 3*E8
    V1 = np.zeros(4*E8); V2 = np.zeros(4*Ec4); ed = np.zeros(1); g0 = np.zeros(dim); ob = np.zeros(dim)
    rng = np.random.default_rng(seed + 89299)
    out = []
    for dr in range(n_draws):
        lib.wave89_sample_step2_fullLG_pair(grp, b0, b1_eff, kp1, kp2, eta, n_therm, seed + 1000*dr, _dp(V1), _dp(V2), _dp(ed))
        lib.wave87_global_iso4d_energy_grad(L, grp, b1_eff, kp2, eta, _dp(V1), _dp(V2), _dp(g0))
        r4, vr4 = _eigsh_min1_helper(lib, L, grp, b1_eff, kp2, eta, 4.0, 0, V1, V2, g0, ob, rng, None)
        r8, vr8 = _eigsh_min1_helper(lib, L, grp, b1_eff, kp2, eta, 8.0, 0, V1, V2, g0, ob, rng, vr4)
        e4, ve4 = _eigsh_min1_helper(lib, L, grp, b1_eff, kp2, eta, 4.0, 1, V1, V2, g0, ob, rng, vr4)
        e8, ve8 = _eigsh_min1_helper(lib, L, grp, b1_eff, kp2, eta, 8.0, 1, V1, V2, g0, ob, rng, vr8)
        j4, _   = _eigsh_min1_helper(lib, L, grp, b1_eff, kp2, eta, 4.0, 2, V1, V2, g0, ob, rng, ve4)
        j8, _   = _eigsh_min1_helper(lib, L, grp, b1_eff, kp2, eta, 8.0, 2, V1, V2, g0, ob, rng, ve8)
        out.append({"r4": r4, "r8": r8, "e4": e4, "e8": e8, "j4": j4, "j8": j8, "ediff": float(ed[0])})
    return out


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
            "ric_shift_over_b": round(ric, 5),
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

    print("=== EXP 2A: FINE-SCAN GLOBAL PERIODIC `8^4 -> 4^4` `Exp_HaarJac` THRESHOLD (N=24, kp=12.015) ===", flush=True)
    res = {"epistemic_tag": "EMPIRICAL DIAGNOSTIC", "dim_SU2": 49152, "exp2a_fine_scan": {}, "exp2b_step2_b0_4p39": {}}
    seed_base = 892000

    ctx = multiprocessing.get_context("spawn")
    with ProcessPoolExecutor(max_workers=N_WORKERS, mp_context=ctx) as pool:
        # EXP 2A: b_0 in {4.70, 4.80, 4.85, 4.90}, N = 24 draws each!
        for b0 in (4.70, 4.80, 4.85, 4.90):
            tp = time.time()
            kp = KP_CANON * b0
            ric = 2.0 / b0
            seed_base += 100
            args = [(b0, kp, ETA, 40, 2, seed_base + c) for c in range(N_WORKERS)]
            outs = list(pool.map(_w_exp2a_fine, args))
            flat = [dr for ch in outs for dr in ch]  # 24 draws!
            N = len(flat)
            pt = {
                "b0": b0, "n_draws": N,
                "max_covariant_fullLG_E_err": max(d["ediff"] for d in flat),
                "Riem_xi8":        _summ([d["r8"] for d in flat], ric),
                "Exp_fullLG_xi8":  _summ([d["e8"] for d in flat]),
                "Exp_HaarJac_xi8": _summ([d["j8"] for d in flat]),
                "mean_jac_boost_xi8": round(float(np.mean([d["j8"] - d["e8"] for d in flat])), 5),
                "exact_floor_2_over_3b0": round(2.0 / (3.0 * b0), 5),
            }
            res["exp2a_fine_scan"][f"b0_{b0:.2f}"] = pt
            data["exp2_exphaarjac_fine_and_step2"] = res
            save_json(data)
            r8 = pt["Riem_xi8"]; e8 = pt["Exp_fullLG_xi8"]; j8 = pt["Exp_HaarJac_xi8"]
            print(f"  [EXP2A b0={b0:.2f} N={N} {time.time()-tp:5.1f}s] "
                  f"R8_RAW={r8['min']:+.3f}/{r8['p50']:+.3f}({r8['n_convex']}/{N}) "
                  f"R8_BE={r8['BE']['min']:+.3f}/{r8['BE']['p50']:+.3f}({r8['BE']['n_convex']}/{N}) | "
                  f"Exp8_RAW={e8['min']:+.3f}/{e8['p50']:+.3f}({e8['n_convex']}/{N}) | "
                  f"ExpJac8={j8['min']:+.3f}/{j8['p50']:+.3f}({j8['n_convex']}/{N}, +jac={pt['mean_jac_boost_xi8']:+.3f})",
                  flush=True)

        # EXP 2B: Exact Step-2 (`16^4 -> 8^4 (V_1) -> 4^4 (V_2)`) at b_0 = 4.39 (Wave 79 matched b_1 = 3.714, N = 24)!
        print("\n=== EXP 2B: STEP-2 `16^4 -> 8^4 (V_1) -> 4^4 (V_2)` AT `#307` b_0 = 4.39 (b_1 = 3.714, N=24) ===", flush=True)
        tp = time.time()
        b0 = 4.39; b1_eff = 3.714; kp1 = KP_CANON * b0; kp2 = KP_CANON * b1_eff; ric1 = 2.0 / b1_eff
        seed_base += 500
        args = [(b0, b1_eff, kp1, kp2, ETA, 30, 2, seed_base + c) for c in range(N_WORKERS)]
        outs = list(pool.map(_w_exp2b_step2, args))
        flat = [dr for ch in outs for dr in ch]  # 24 draws!
        N = len(flat)
        pt2 = {
            "b0": b0, "b1_eff": b1_eff, "n_draws": N,
            "max_covariant_fullLG_E_err": max(d["ediff"] for d in flat),
            "Riem_xi4":        _summ([d["r4"] for d in flat], ric1),
            "Riem_xi8":        _summ([d["r8"] for d in flat], ric1),
            "Exp_fullLG_xi4":  _summ([d["e4"] for d in flat]),
            "Exp_fullLG_xi8":  _summ([d["e8"] for d in flat]),
            "Exp_HaarJac_xi4": _summ([d["j4"] for d in flat]),
            "Exp_HaarJac_xi8": _summ([d["j8"] for d in flat]),
            "mean_jac_boost_xi8": round(float(np.mean([d["j8"] - d["e8"] for d in flat])), 5),
            "exact_floor_2_over_3b1": round(2.0 / (3.0 * b1_eff), 5),
            "elapsed_s": round(time.time() - tp, 1),
        }
        res["exp2b_step2_b0_4p39"] = pt2
        r4, r8 = pt2["Riem_xi4"], pt2["Riem_xi8"]
        e4, e8 = pt2["Exp_fullLG_xi4"], pt2["Exp_fullLG_xi8"]
        j4, j8 = pt2["Exp_HaarJac_xi4"], pt2["Exp_HaarJac_xi8"]
        print(f"  [EXP2B Step-2 b0=4.39 (b1=3.714) N={N} {pt2['elapsed_s']:.1f}s]", flush=True)
        print(f"    xi=4: R_RAW={r4['min']:+.3f}/{r4['p50']:+.3f}({r4['n_convex']}/{N}) R_BE={r4['BE']['min']:+.3f}/{r4['BE']['p50']:+.3f}({r4['BE']['n_convex']}/{N}) | "
              f"Exp_RAW={e4['min']:+.3f}/{e4['p50']:+.3f}({e4['n_convex']}/{N}) | ExpJac={j4['min']:+.3f}/{j4['p50']:+.3f}({j4['n_convex']}/{N})", flush=True)
        print(f"    xi=8: R_RAW={r8['min']:+.3f}/{r8['p50']:+.3f}({r8['n_convex']}/{N}) R_BE={r8['BE']['min']:+.3f}/{r8['BE']['p50']:+.3f}({r8['BE']['n_convex']}/{N}) | "
              f"Exp_RAW={e8['min']:+.3f}/{e8['p50']:+.3f}({e8['n_convex']}/{N}) | ExpJac={j8['min']:+.3f}/{j8['p50']:+.3f}({j8['n_convex']}/{N}, +jac={pt2['mean_jac_boost_xi8']:+.3f})", flush=True)

    res["elapsed_s"] = round(time.time() - t0, 2)
    data["exp2_exphaarjac_fine_and_step2"] = res
    data["EXP2_COMPLETE"] = True
    data["ALL_PASS"] = bool(
        data.get("phase0", {}).get("ALL_PASS", False)
        and data.get("EXP1_COMPLETE", False)
        and data.get("EXP2_COMPLETE", False)
        and data.get("EXP3_COMPLETE", False)
        and data.get("EXP4_COMPLETE", False)
    )
    save_json(data)
    print(f"\n*** WAVE 89 PART 2 (EXP 2A + EXP 2B) COMPLETE in {res['elapsed_s']} s | GLOBAL ALL_PASS = {data['ALL_PASS']} ***", flush=True)


if __name__ == "__main__":
    main()
