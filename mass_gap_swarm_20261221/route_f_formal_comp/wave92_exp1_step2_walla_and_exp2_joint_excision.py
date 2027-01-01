#!/usr/bin/env python3
"""
Wave 92 Part 2 (Route F — Agent 6):
  - EXP 1 (FLAGSHIP, `EMPIRICAL DIAGNOSTIC`):
      Push Wave 91 EXP 4's Step-2 RG self-stabilization ALL THE WAY DOWN into Wall A!
      On actual blocked `16^4 -> 8^4 (V_1) -> 4^4 (V_2)` `SU(2)` fibers (`kp = 20.0`, `xi_gf = 8.0`,
      `N = 24`/pt) at `b_0 in {4.39, 3.50, 3.00, 2.50}`:
        (a) `Bare 8^4 Wilson(b_eff)` at matched `b_eff = b_IR(S_6)`,
        (b) `Step2 V_1 Wilson(b_eff)` (UV smoothing alone),
        (c) `Step2 V_1 Full S_3` (exact fitted 1-loop `(1x1, 1x2, L-bent)`, raw AND divided by `b_IR(S_3)`!).
      Pinpoints the exact empirical Step-2 `V_1 Full S_3` convexity floor `b_0^{Step2, S3}`!
  - EXP 2 (`EMPIRICAL DIAGNOSTIC` — Minimal Balaban Small-Field Excision Indicator at Bare `b_0 = 4.39, 4.60`):
      On `N = 24` equilibrated `8^4 -> 4^4` `SU(2)` fibers/pt (`kp = 12.015`, `xi_gf = 8.0`):
        (a) Zero-collar (`r_exc = 0`) plaquette sweep `delta_p in {1.40, 1.35, 1.30, 1.25, 1.20}` + matched random control,
        (b) Residual negative-mode X-ray after `(1.40, r=0)` (`N_eff`, `w_nb1`, `|psi_{e*}|`, `max_psi_nb1`, `theta_peak_nb1`, rank!),
        (c) Joint Balaban `(theta_p > delta_p OR |psi_e| > psi_cut)` excision: `(1.40, 0.70)`, `(1.40, 0.65)`,
            `(1.45, 0.65)`, `(pi/2, 0.65)`, `(1.40, 0.60)`, plus pure link-cap `(pi, 0.65)` — ALL with matched random controls!

Strictly inside: /Users/thomasdifiore/unifiedtheory/mass_gap_swarm_20261221/route_f_formal_comp/
"""

import os
for _v in ("OPENBLAS_NUM_THREADS", "VECLIB_MAXIMUM_THREADS", "OMP_NUM_THREADS", "MKL_NUM_THREADS"):
    os.environ[_v] = "1"

import ctypes
import json
import math
import multiprocessing as mp
import time
from concurrent.futures import ProcessPoolExecutor
import numpy as np
from scipy.sparse.linalg import ArpackNoConvergence, LinearOperator, eigsh

BASE = "/Users/thomasdifiore/unifiedtheory/mass_gap_swarm_20261221/route_f_formal_comp"
SO_PATH = os.path.join(BASE, "_wave92_kernel.so")
OUT_JSON = os.path.join(BASE, "wave92_results.json")

N_WORKERS = 12
KP_CANON = 12.015
KP_TIGHT = 20.0
ETA = 0.05
IR_W6 = np.array([1.0, 8.0, 16.0, 16.0, 18.0, 72.0], dtype=np.float64)
IR_W3 = np.array([1.0, 8.0, 16.0], dtype=np.float64)

_LIB = None


def _dp(a):
    return a.ctypes.data_as(ctypes.POINTER(ctypes.c_double))


def _ip(a):
    return a.ctypes.data_as(ctypes.POINTER(ctypes.c_int))


def get_lib():
    global _LIB
    if _LIB is None:
        lib = ctypes.CDLL(SO_PATH)
        c_i, c_d, c_u64 = ctypes.c_int, ctypes.c_double, ctypes.c_uint64
        p_d = ctypes.POINTER(ctypes.c_double)
        p_i = ctypes.POINTER(ctypes.c_int)

        lib.wave86_sample_and_fullLG_pair.argtypes = [c_i, c_i, c_d, c_d, c_d, c_i, c_i, c_u64, p_d, p_d, p_d]
        lib.wave89_sample_step2_fullLG_pair.argtypes = [c_i, c_d, c_d, c_d, c_d, c_d, c_i, c_u64, p_d, p_d, p_d]
        lib.wave87_global_iso4d_energy_grad.argtypes = [c_i, c_i, c_d, c_d, c_d, p_d, p_d, p_d]
        lib.wave87_global_iso4d_energy_grad.restype = c_d
        lib.wave81_eval_sym3_cond_energy_grad.argtypes = [c_i, c_i, c_d, c_d, c_d, c_d, c_d, p_d, p_d, p_d]
        lib.wave81_eval_sym3_cond_energy_grad.restype = c_d
        lib.wave88_global_iso4d_hess_matvec.argtypes = [c_i, c_i, c_d, c_d, c_d, c_d, c_i, p_d, p_d, p_d, p_d, p_d]
        lib.wave90_eval_link_angle_quantiles.argtypes = [c_i, c_i, c_i, p_d, p_d]
        lib.run_wave90_v1_sd6_dual_kp_chain.argtypes = [
            c_i, c_d, c_d, c_d, c_d, c_i, c_i, c_i, c_u64, p_d, p_d, p_d, p_d, p_d, p_d
        ]
        lib.wave91_masked_iso4d_hess_matvec.argtypes = [
            c_i, c_i, c_d, c_d, c_d, c_d, c_i, p_d, p_d, p_d, c_i, p_i, p_d, p_d
        ]
        lib.wave91_sym3_global_hess_matvec.argtypes = [
            c_i, c_i, c_d, c_d, c_d, c_d, c_d, c_d, c_d, c_i, p_d, p_d, p_d, p_d, p_d
        ]
        lib.wave92_build_joint_excision_mask.argtypes = [c_i, c_i, p_d, c_d, c_d, p_i, p_d]
        lib.wave92_analyze_masked_evec_peak.argtypes = [c_i, c_i, p_d, c_i, p_i, p_d, p_d]
        _LIB = lib
    return _LIB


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


def _eigsh_min1(mv, dim, rng_v0, v0_hint=None, tol=4e-3):
    op = LinearOperator((dim, dim), matvec=mv, dtype=np.float64)
    if v0_hint is not None and len(v0_hint) == dim:
        nrm = max(1e-12, float(np.linalg.norm(v0_hint)))
        v0 = v0_hint / nrm + 0.06 * rng_v0.standard_normal(dim) / math.sqrt(dim)
    else:
        v0 = rng_v0.standard_normal(dim)
    try:
        ev, vec = eigsh(op, k=1, which="SA", tol=tol, maxiter=240, ncv=24, v0=v0)
        return float(ev[0]), vec[:, 0]
    except ArpackNoConvergence as exc1:
        v1 = rng_v0.standard_normal(dim)
        try:
            ev, vec = eigsh(op, k=1, which="SA", tol=max(tol, 6e-3), maxiter=480, ncv=34, v0=v1)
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
        b = a + ric
        out["BE"] = {
            "ricci_shift": round(ric, 5),
            "min": round(float(np.min(b)), 5),
            "p10": round(float(np.percentile(b, 10)), 5),
            "p50": round(float(np.median(b)), 5),
            "n_convex": int(np.sum(b > 0.0)),
            "p_convex": round(float(np.mean(b > 0.0)), 4),
        }
    return out


# ==================== EXP 1: STEP-2 SELF-STABILIZATION DOWN INTO WALL A (b_0 = 4.39, 3.50, 3.00, 2.50) ====================

def _worker_sd6_fit_v1(args):
    b0, kp_unit, n_therm, n_snap, n_skip, seed = args
    lib = get_lib()
    G1 = np.zeros(36); v1 = np.zeros(6); lp1 = np.zeros(6)
    G2 = np.zeros(36); v2 = np.zeros(6); lp2 = np.zeros(6)
    lib.run_wave90_v1_sd6_dual_kp_chain(0, b0, kp_unit, 0.0, ETA, n_therm, n_snap, n_skip, seed, _dp(G1), _dp(v1), _dp(lp1), _dp(G2), _dp(v2), _dp(lp2))
    return G1.reshape(6, 6), v1, lp1


def _worker_exp1_step2(args):
    b0, b_eff, c0, c1, c2, kp1_u, kp2_u, n_therm, n_draws, seed = args
    lib = get_lib()
    L = 8; grp = 0; E8 = 4 * (L ** 4); Ec4 = 4 * (4 ** 4); dim = 3 * E8
    kp1 = kp1_u * b0; kp2 = kp2_u * b_eff
    V1 = np.zeros(4 * E8); V2 = np.zeros(4 * Ec4); ed = np.zeros(1)
    g0_w = np.zeros(dim); g0_s = np.zeros(dim); ob = np.zeros(dim); q_v1 = np.zeros(5)
    rng = np.random.default_rng(seed + 92144)

    out = []
    for dr in range(n_draws):
        lib.wave89_sample_step2_fullLG_pair(grp, b0, b_eff, kp1, kp2, ETA, n_therm, seed + 1000 * dr, _dp(V1), _dp(V2), _dp(ed))
        lib.wave90_eval_link_angle_quantiles(L, grp, 0, _dp(V1), _dp(q_v1))
        lib.wave87_global_iso4d_energy_grad(L, grp, b_eff, kp2, ETA, _dp(V1), _dp(V2), _dp(g0_w))
        lib.wave81_eval_sym3_cond_energy_grad(L, grp, c0, c1, c2, kp2, ETA, _dp(V1), _dp(V2), _dp(g0_s))

        def _mv_w(mc):
            def mv(x):
                xc = np.ascontiguousarray(x, dtype=np.float64)
                lib.wave88_global_iso4d_hess_matvec(L, grp, b_eff, kp2, ETA, 8.0, mc, _dp(V1), _dp(V2), _dp(g0_w), _dp(xc), _dp(ob))
                return ob.copy()
            return mv

        def _mv_s(mc):
            def mv(x):
                xc = np.ascontiguousarray(x, dtype=np.float64)
                lib.wave91_sym3_global_hess_matvec(L, grp, c0, c1, c2, b_eff, kp2, ETA, 8.0, mc, _dp(V1), _dp(V2), _dp(g0_s), _dp(xc), _dp(ob))
                return ob.copy()
            return mv

        rw, vrw = _eigsh_min1(_mv_w(0), dim, rng, None)
        ew, vew = _eigsh_min1(_mv_w(1), dim, rng, vrw)
        jw, _   = _eigsh_min1(_mv_w(2), dim, rng, vew)

        rs, vrs = _eigsh_min1(_mv_s(0), dim, rng, vrw)
        es, ves = _eigsh_min1(_mv_s(1), dim, rng, vrs)
        js, _   = _eigsh_min1(_mv_s(2), dim, rng, ves)

        out.append({"w_r": rw, "w_e": ew, "w_j": jw, "s_r": rs, "s_e": es, "s_j": js, "ang_v1": [float(x) for x in q_v1]})
    return out


def _worker_exp1_bare(args):
    b_eff, kp_u, n_therm, n_draws, seed = args
    lib = get_lib()
    L = 8; grp = 0; E8 = 4 * (L ** 4); Ec4 = 4 * (4 ** 4); dim = 3 * E8
    kp = kp_u * b_eff
    U = np.zeros(4 * E8); V = np.zeros(4 * Ec4); ed = np.zeros(1); g0 = np.zeros(dim); ob = np.zeros(dim); q_u = np.zeros(5)
    rng = np.random.default_rng(seed + 92188)
    out = []
    for dr in range(n_draws):
        lib.wave86_sample_and_fullLG_pair(L, grp, b_eff, kp, ETA, n_therm if dr == 0 else 20, 1, seed + 1000 * dr, _dp(U), _dp(V), _dp(ed))
        lib.wave90_eval_link_angle_quantiles(L, grp, 0, _dp(U), _dp(q_u))
        lib.wave87_global_iso4d_energy_grad(L, grp, b_eff, kp, ETA, _dp(U), _dp(V), _dp(g0))

        def _mv(mc):
            def mv(x):
                xc = np.ascontiguousarray(x, dtype=np.float64)
                lib.wave88_global_iso4d_hess_matvec(L, grp, b_eff, kp, ETA, 8.0, mc, _dp(U), _dp(V), _dp(g0), _dp(xc), _dp(ob))
                return ob.copy()
            return mv

        r, vr = _eigsh_min1(_mv(0), dim, rng, None)
        e, ve = _eigsh_min1(_mv(1), dim, rng, vr)
        j, _  = _eigsh_min1(_mv(2), dim, rng, ve)
        out.append({"r": r, "e": e, "j": j, "ang": [float(x) for x in q_u]})
    return out


def run_exp1_step2_walla(pool):
    t0 = time.time()
    print("=== EXP 1 (FLAGSHIP): STEP-2 RG SELF-STABILIZATION DOWN INTO WALL A (b_0 = 4.39, 3.50, 3.00, 2.50; kp=20, N=24/pt) ===", flush=True)
    res = {"epistemic_tag": "EMPIRICAL DIAGNOSTIC", "kp_unit": KP_TIGHT, "xi_gf": 8.0, "n_draws": 24, "points": {}}

    for bi, b0 in enumerate([4.39, 3.50, 3.00, 2.50]):
        tb = time.time()
        fit_args = [(b0, KP_TIGHT, 26, 32, 2, 921000 + 300 * bi + w) for w in range(N_WORKERS)]
        fits = list(pool.map(_worker_sd6_fit_v1, fit_args))
        G6 = np.mean([x[0] for x in fits], axis=0)
        v6 = np.mean([x[1] for x in fits], axis=0)
        lp6 = np.mean([x[2] for x in fits], axis=0)
        c6 = np.linalg.solve(G6, v6)
        b_eff_s6 = float(np.dot(IR_W6, c6))
        c3 = np.linalg.solve(G6[:3, :3], v6[:3])
        b_ir_s3 = float(np.dot(IR_W3, c3))
        c0, c1, c2 = float(c3[0]), float(c3[1]), float(c3[2])
        b_eff_use = max(0.50, b_eff_s6)
        print(
            f"  [EXP1 b0={b0:.2f} FIT V1 kp=20] b_eff(S6)={b_eff_s6:.4f} | "
            f"S_3=({c0:.4f}, {c1:+.4f}, {c2:+.4f}) [b_IR(S3)={b_ir_s3:.4f}] | <P_V1>={lp6[0]:.5f}",
            flush=True,
        )

        s2_args = [(b0, b_eff_use, c0, c1, c2, KP_TIGHT, KP_TIGHT, 26, 2, 921100 + 300 * bi + w) for w in range(N_WORKERS)]
        s2_flat = [x for ch in pool.map(_worker_exp1_step2, s2_args) for x in ch]

        br_args = [(b_eff_use, KP_TIGHT, 32, 2, 921200 + 300 * bi + w) for w in range(N_WORKERS)]
        br_flat = [x for ch in pool.map(_worker_exp1_bare, br_args) for x in ch]

        ric = 2.0 / b_eff_use
        ang_v1 = np.array([x["ang_v1"] for x in s2_flat])
        ang_br = np.array([x["ang"] for x in br_flat])

        sw_r = _summ([x["w_r"] for x in s2_flat], ric)
        sw_e = _summ([x["w_e"] for x in s2_flat], 0.0)
        sw_j = _summ([x["w_j"] for x in s2_flat], 0.0)

        ss_r = _summ([x["s_r"] for x in s2_flat], ric)
        ss_e = _summ([x["s_e"] for x in s2_flat], 0.0)
        ss_j = _summ([x["s_j"] for x in s2_flat], 0.0)
        sc = b_eff_use / max(1e-6, b_ir_s3)
        ss_j_irnorm = _summ([x["s_j"] * sc for x in s2_flat], 0.0)

        br_r = _summ([x["r"] for x in br_flat], ric)
        br_e = _summ([x["e"] for x in br_flat], 0.0)
        br_j = _summ([x["j"] for x in br_flat], 0.0)
        d_s3_w = np.array([x["s_j"] - x["w_j"] for x in s2_flat])

        res["points"][f"b0_{b0:.2f}"] = {
            "b0": b0,
            "b_eff_S6": round(b_eff_s6, 5),
            "S3_fitted_V1": {"c0": round(c0, 5), "c1": round(c1, 5), "c2": round(c2, 5), "b_IR_S3": round(b_ir_s3, 5)},
            "avg_plaq_V1": round(float(lp6[0]), 6),
            "Bare_8c4_Wilson_at_beff": {
                "Riem": br_r, "Exp_RAW": br_e, "Exp_HaarJac": br_j,
                "ang_p50_p99_max": [round(float(ang_br[:, 1].mean()), 4), round(float(ang_br[:, 3].mean()), 4), round(float(ang_br[:, 4].max()), 4)],
            },
            "Step2_Wilson_beff": {
                "Riem": sw_r, "Exp_RAW": sw_e, "Exp_HaarJac": sw_j,
                "ang_V1_p50_p99_max": [round(float(ang_v1[:, 1].mean()), 4), round(float(ang_v1[:, 3].mean()), 4), round(float(ang_v1[:, 4].max()), 4)],
            },
            "Step2_S3_matched": {
                "Riem": ss_r, "Exp_RAW": ss_e, "Exp_HaarJac": ss_j,
                "Exp_HaarJac_div_bIR_S3": ss_j_irnorm,
                "delta_S3_minus_Wilson_min_p50": [round(float(d_s3_w.min()), 5), round(float(np.median(d_s3_w)), 5)],
            },
            "elapsed_s": round(time.time() - tb, 1),
        }
        print(
            f"  [EXP1 b0={b0:.2f} -> b_eff={b_eff_s6:.3f} ({time.time()-tb:.1f}s)]\n"
            f"    Bare  8^4 Wilson(b_eff): E_RAW={br_e['min']:+.3f}/{br_e['p50']:+.3f}({br_e['n_convex']}/24) | "
            f"EJac={br_j['min']:+.3f}/{br_j['p50']:+.3f}({br_j['n_convex']}/24) | R_BE={br_r['BE']['min']:+.3f}({br_r['BE']['n_convex']}/24) | ang={ang_br[:,1].mean():.3f}/{ang_br[:,4].max():.3f}\n"
            f"    Step2 V_1 Wilson(b_eff): E_RAW={sw_e['min']:+.3f}/{sw_e['p50']:+.3f}({sw_e['n_convex']}/24) | "
            f"EJac={sw_j['min']:+.3f}/{sw_j['p50']:+.3f}({sw_j['n_convex']}/24) | R_BE={sw_r['BE']['min']:+.3f}({sw_r['BE']['n_convex']}/24) | ang={ang_v1[:,1].mean():.3f}/{ang_v1[:,4].max():.3f}\n"
            f"    Step2 V_1 Full S_3     : E_RAW={ss_e['min']:+.3f}/{ss_e['p50']:+.3f}({ss_e['n_convex']}/24) | "
            f"EJac={ss_j['min']:+.3f}/{ss_j['p50']:+.3f}({ss_j['n_convex']}/24) [div bIR_S3: {ss_j_irnorm['min']:+.3f}/{ss_j_irnorm['p50']:+.3f}] | "
            f"R_BE={ss_r['BE']['min']:+.3f}({ss_r['BE']['n_convex']}/24) | d(S3-W) p50={np.median(d_s3_w):+.3f}",
            flush=True,
        )

    res["elapsed_s"] = round(time.time() - t0, 2)
    print(f"  [EXP 1 DONE in {res['elapsed_s']:.1f} s]\n", flush=True)
    return res


# ==================== EXP 2: MINIMAL BALABAN SMALL-FIELD JOINT EXCISION AT BARE b_0 = 4.39, 4.60 ====================

EXC_SPECS_W92 = [
    # (name, delta_p, psi_cut, inspect_residual_peak)
    ("pl_140",       1.40,         math.pi + 1.0, True),
    ("pl_135",       1.35,         math.pi + 1.0, False),
    ("pl_130",       1.30,         math.pi + 1.0, False),
    ("pl_125",       1.25,         math.pi + 1.0, False),
    ("pl_120",       1.20,         math.pi + 1.0, False),
    ("jnt_140_070",  1.40,         0.70,          False),
    ("jnt_140_065",  1.40,         0.65,          True),
    ("jnt_145_065",  1.45,         0.65,          False),
    ("jnt_pi2_065",  math.pi/2.0,  0.65,          False),
    ("jnt_140_060",  1.40,         0.60,          False),
    ("link_065",     math.pi+1.0,  0.65,          False),
]


def _restrict_vec(v_full, keep_edges):
    idx = np.empty(3 * len(keep_edges), dtype=np.int64)
    idx[0::3] = 3 * keep_edges
    idx[1::3] = 3 * keep_edges + 1
    idx[2::3] = 3 * keep_edges + 2
    return v_full[idx]


def _worker_exp2_joint_exc(args):
    b0, n_therm, n_draws, seed = args
    lib = get_lib()
    L = 8; grp = 0; E8 = 4 * (L ** 4); Ec4 = 4 * (4 ** 4); dim = 3 * E8
    kp = KP_CANON * b0
    U = np.zeros(4 * E8); V = np.zeros(4 * Ec4); ed = np.zeros(1); g0 = np.zeros(dim); ob_f = np.zeros(dim)
    keep_mask = np.zeros(E8, dtype=np.int32)
    mstats = np.zeros(6, dtype=np.float64)
    pk_arr = np.zeros(14, dtype=np.float64)
    rng = np.random.default_rng(seed + 92200)

    out = []
    for dr in range(n_draws):
        lib.wave86_sample_and_fullLG_pair(
            L, grp, b0, kp, ETA, n_therm if dr == 0 else 20, 1, seed + 1000 * dr, _dp(U), _dp(V), _dp(ed)
        )
        lib.wave87_global_iso4d_energy_grad(L, grp, b0, kp, ETA, _dp(U), _dp(V), _dp(g0))

        def _mv_raw(mc):
            def mv(x):
                xc = np.ascontiguousarray(x, dtype=np.float64)
                lib.wave88_global_iso4d_hess_matvec(L, grp, b0, kp, ETA, 8.0, mc, _dp(U), _dp(V), _dp(g0), _dp(xc), _dp(ob_f))
                return ob_f.copy()
            return mv

        j_raw, vj_raw = _eigsh_min1(_mv_raw(2), dim, rng, None)
        rec = {"j_raw": j_raw, "exc": {}}

        for nm, dp_cut, psi_cut, do_xray in EXC_SPECS_W92:
            lib.wave92_build_joint_excision_mask(L, grp, _dp(U), dp_cut, psi_cut, _ip(keep_mask), _dp(mstats))
            n_exc = int(round(float(mstats[3])))
            f_exc = float(mstats[4])
            n_pl_e = int(round(float(mstats[1])))
            n_lk_e = int(round(float(mstats[2])))

            if n_exc == 0:
                rec["exc"][nm] = {
                    "n_exc": 0, "f_exc": 0.0, "n_pl_e": 0, "n_lk_e": 0,
                    "j_def": j_raw, "j_rnd": j_raw,
                }
                continue

            keep_def = np.where(keep_mask == 1)[0].astype(np.int32)
            n_keep = len(keep_def)
            perm = rng.permutation(E8)
            keep_rnd = np.sort(perm[n_exc:]).astype(np.int32)
            dim_k = 3 * n_keep
            ob_k = np.zeros(dim_k, dtype=np.float64)

            def _solve_m(k_arr):
                def mv(x):
                    xc = np.ascontiguousarray(x, dtype=np.float64)
                    lib.wave91_masked_iso4d_hess_matvec(
                        L, grp, b0, kp, ETA, 8.0, 2, _dp(U), _dp(V), _dp(g0),
                        n_keep, _ip(k_arr), _dp(xc), _dp(ob_k)
                    )
                    return ob_k.copy()
                vh = _restrict_vec(vj_raw, k_arr)
                return _eigsh_min1(mv, dim_k, rng, vh)

            j_def, v_def = _solve_m(keep_def)
            j_rnd, _     = _solve_m(keep_rnd)
            er = {
                "n_exc": n_exc, "f_exc": f_exc, "n_pl_e": n_pl_e, "n_lk_e": n_lk_e,
                "j_def": j_def, "j_rnd": j_rnd,
            }
            if do_xray and j_def < 0.05:
                lib.wave92_analyze_masked_evec_peak(L, grp, _dp(U), n_keep, _ip(keep_def), _dp(np.ascontiguousarray(v_def)), _dp(pk_arr))
                er["xray"] = {
                    "j_def": round(j_def, 5),
                    "N_eff": round(float(pk_arr[1]), 2),
                    "w_peak_nb1": round(float(pk_arr[4]), 4),
                    "theta_peak_e": round(float(pk_arr[5]), 4),
                    "theta_peak_nb1": round(float(pk_arr[6]), 4),
                    "rank_nb1": int(round(float(pk_arr[11]))),
                    "psi_peak_e": round(float(pk_arr[12]), 4),
                    "max_psi_nb1": round(float(pk_arr[13]), 4),
                }
            rec["exc"][nm] = er
        out.append(rec)
    return out


def run_exp2_joint_excision(pool):
    t0 = time.time()
    print("=== EXP 2: MINIMAL BALABAN SMALL-FIELD EXCISION INDICATOR (b_0 = 4.39, 4.60; N=24/pt) ===", flush=True)
    res = {"epistemic_tag": "EMPIRICAL DIAGNOSTIC", "L": 8, "E_links": 4 * (8 ** 4), "kp_unit": KP_CANON, "xi_gf": 8.0, "points": {}}

    for bi, b0 in enumerate([4.39, 4.60]):
        tb = time.time()
        args = [(b0, 32, 2, 922000 + 300 * bi + w) for w in range(N_WORKERS)]
        flat = [x for ch in pool.map(_worker_exp2_joint_exc, args) for x in ch]
        N = len(flat)
        pt = {"b0": b0, "n_draws": N, "raw_Exp_HaarJac": _summ([x["j_raw"] for x in flat], 0.0), "excisions": {}}
        print(
            f"  [EXP2 b0={b0:.2f} N={N} ({time.time()-tb:.1f}s)] RAW EJac="
            f"{pt['raw_Exp_HaarJac']['min']:+.3f}/{pt['raw_Exp_HaarJac']['p50']:+.3f} ({pt['raw_Exp_HaarJac']['n_convex']}/{N})",
            flush=True,
        )
        for nm, dp_cut, psi_cut, do_xray in EXC_SPECS_W92:
            subs = [x["exc"][nm] for x in flat]
            f_m = float(np.mean([s["f_exc"] for s in subs]))
            n_m = float(np.mean([s["n_exc"] for s in subs]))
            np_m = float(np.mean([s["n_pl_e"] for s in subs]))
            nl_m = float(np.mean([s["n_lk_e"] for s in subs]))
            jd = _summ([s["j_def"] for s in subs], 0.0)
            jr = _summ([s["j_rnd"] for s in subs], 0.0)
            xrays = sorted([s["xray"] for s in subs if "xray" in s and s["xray"]["j_def"] < 0.0], key=lambda r: r["j_def"])
            pt["excisions"][nm] = {
                "delta_p": round(dp_cut, 4), "psi_cut": round(psi_cut, 4),
                "mean_n_exc": round(n_m, 1), "mean_f_exc_pct": round(100.0 * f_m, 3),
                "mean_n_pl_links": round(np_m, 1), "mean_n_lk_links": round(nl_m, 1),
                "Exp_HaarJac_defect": jd, "Exp_HaarJac_random": jr,
                "residual_neg_xrays": xrays,
            }
            xr_s = ""
            if xrays:
                xr_s = f" | resid_neg({len(xrays)}): psi_pk={[r['psi_peak_e'] for r in xrays[:4]]}, th_nb1={[r['theta_peak_nb1'] for r in xrays[:4]]}"
            print(
                f"    {nm:11s} (f_exc={100*f_m:5.2f}%, pl/lk={np_m:5.0f}/{nl_m:5.0f}): "
                f"DEF={jd['min']:+.3f}/{jd['p10']:+.3f}/{jd['p50']:+.3f} ({jd['n_convex']:2d}/{N}) vs "
                f"RND={jr['min']:+.3f}/{jr['p50']:+.3f} ({jr['n_convex']:2d}/{N}){xr_s}",
                flush=True,
            )
        res["points"][f"b0_{b0:.2f}"] = pt

    res["elapsed_s"] = round(time.time() - t0, 2)
    print(f"  [EXP 2 DONE in {res['elapsed_s']:.1f} s]\n", flush=True)
    return res


def main():
    t0 = time.time()
    ctx = mp.get_context("spawn")
    with ProcessPoolExecutor(max_workers=N_WORKERS, mp_context=ctx) as pool:
        e1 = run_exp1_step2_walla(pool)
        e2 = run_exp2_joint_excision(pool)

    with open(OUT_JSON, "r") as f:
        data = json.load(f)
    data["exp1_step2_walla_selfstab"] = e1
    data["EXP1_COMPLETE"] = True
    data["exp2_minimal_balaban_excision"] = e2
    data["EXP2_COMPLETE"] = True
    data["meta"]["part2_elapsed_s"] = round(time.time() - t0, 2)
    data["ALL_PASS"] = bool(
        data.get("phase0", {}).get("ALL_PASS", False)
        and data.get("EXP1_COMPLETE", False)
        and data.get("EXP2_COMPLETE", False)
        and data.get("EXP3_COMPLETE", False)
        and data.get("EXP4_COMPLETE", False)
    )
    save_json(data)
    print(f"=== WAVE 92 PART 2 COMPLETE in {data['meta']['part2_elapsed_s']:.1f} s | GLOBAL ALL_PASS = {data['ALL_PASS']} ===", flush=True)


if __name__ == "__main__":
    main()
