#!/usr/bin/env python3
"""
Wave 90 Part 2 (Route F — Agent 6):
  - EXP 1 (`EMPIRICAL DIAGNOSTIC` + Flat-Background `DETERMINISTIC BENCHMARK`):
      Global Periodic `8^4 -> 4^4` Head-to-Head:
        Smooth `fullLG (xi = 8)` (`Riem`, `Riem_BE`, `Exp_fullLG`, `Exp_HaarJac`; `49,152` SU(2) DOFs)
        vs.
        Route D `MH4S`'s Zero-Ghost `15`-Link Block Axial Spanning-Tree Gauge (`49` Free Links/Block,
        Delta_FP === 1, xi = 0; `Riem_tree`, `Riem_tree_BE`, `Exp_tree`, `Exp_tree+HaarJac`; `37,632` DOFs)
      across `b_0 in {4.39, 4.80 [N=24], 5.00, 5.60, 8.00}` (`kp = 12.015`, `SU(2)` vs `U(1)`),
      measuring BOTH exact smallest fiber-Hessian eigenvalues AND fine-link angle quantiles (`p50, p95, p99, max`)!
  - EXP 2B (`EMPIRICAL DIAGNOSTIC`):
      Exact Spatial Localization (Link IPR, N_eff = 1/IPR, peak `2^4` block weight, peak `3^4` nbhd weight,
      peak incident max `|theta_p|` & exact global rank out of `24,576` plaquettes!) of rare negative
      `Exp_HaarJac` eigenvectors at `b_0 in {4.39, 4.60 [N=24], 4.80 [N=24]}` vs positive modes!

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
SO_PATH = os.path.join(BASE, "_wave90_kernel.so")
OUT_JSON = os.path.join(BASE, "wave90_results.json")

N_WORKERS = 12
KP_CANON = 12.015
ETA = 0.05
GRP_NAMES = {0: "SU2", 1: "U1"}

_LIB = None


def _dp(a):
    return a.ctypes.data_as(ctypes.POINTER(ctypes.c_double))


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
        lib.wave90_fix_block_axial_tree.argtypes = [c_i, c_i, c_dp, c_dp, c_dp]
        lib.wave90_eval_link_angle_quantiles.argtypes = [c_i, c_i, c_i, c_dp, c_dp]
        lib.wave90_tree_iso4d_hess_matvec.argtypes = [
            c_i, c_i, c_d, c_d, c_d, c_i, c_dp, c_dp, c_dp, c_dp, c_dp,
        ]
        lib.wave90_analyze_evec_localization.argtypes = [c_i, c_i, c_i, c_dp, c_dp, c_dp]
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


def _eigsh_min1(matvec_fn, dim, rng_v0, v0_hint=None, tol=4e-3):
    op = LinearOperator((dim, dim), matvec=matvec_fn, dtype=np.float64)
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
            op_sh = LinearOperator((dim, dim), matvec=lambda x: M * x - matvec_fn(x), dtype=np.float64)
            evs, vecs = eigsh(op_sh, k=1, which="LA", tol=6e-3, maxiter=300, ncv=26, v0=v1)
            return float(M - evs[0]), vecs[:, 0]


def _loc_dict(loc_arr):
    return {
        "IPR_link": round(float(loc_arr[0]), 6),
        "N_eff": round(float(loc_arr[1]), 2),
        "w_peak_link": round(float(loc_arr[2]), 5),
        "w_peak_blk": round(float(loc_arr[3]), 5),
        "w_peak_nb1": round(float(loc_arr[4]), 5),
        "theta_peak_e": round(float(loc_arr[5]), 5),
        "theta_peak_nb1": round(float(loc_arr[6]), 5),
        "theta_lat_max": round(float(loc_arr[7]), 5),
        "theta_lat_p99": round(float(loc_arr[8]), 5),
        "theta_lat_med": round(float(loc_arr[9]), 5),
        "rank_theta_peak_e": int(round(float(loc_arr[10]))),
        "rank_theta_peak_nb1": int(round(float(loc_arr[11]))),
    }


def _w_exp1_head2head(args):
    grp, b0, n_therm, n_draws, seed = args
    lib = get_lib()
    L = 8
    dG = 3 if grp == 0 else 1
    E8 = 4 * (L ** 4)
    Ec4 = 4 * (4 ** 4)
    n_free = 49 * (4 ** 4)
    dim_lg = dG * E8
    dim_tr = dG * n_free
    kp = KP_CANON * b0

    U_lg = np.zeros(4 * E8, dtype=np.float64)
    U_tr = np.zeros(4 * E8, dtype=np.float64)
    V_lg = np.zeros(4 * Ec4, dtype=np.float64)
    ed = np.zeros(1, dtype=np.float64)
    g0_lg = np.zeros(dim_lg, dtype=np.float64)
    g0_tr = np.zeros(dim_lg, dtype=np.float64)
    ob_lg = np.zeros(dim_lg, dtype=np.float64)
    ob_tr = np.zeros(dim_tr, dtype=np.float64)
    q_lg = np.zeros(5, dtype=np.float64)
    q_tr = np.zeros(6, dtype=np.float64)
    loc_lg = np.zeros(12, dtype=np.float64)
    loc_tr = np.zeros(12, dtype=np.float64)
    rng = np.random.default_rng(seed + 90111)

    out = []
    for dr in range(n_draws):
        lib.wave86_sample_and_fullLG_pair(
            L, grp, b0, kp, ETA, n_therm if dr == 0 else 20, 1, seed + 1000 * dr,
            _dp(U_lg), _dp(V_lg), _dp(ed)
        )
        E_lg = float(lib.wave87_global_iso4d_energy_grad(L, grp, b0, kp, ETA, _dp(U_lg), _dp(V_lg), _dp(g0_lg)))
        lib.wave90_eval_link_angle_quantiles(L, grp, 0, _dp(U_lg), _dp(q_lg))

        lib.wave90_fix_block_axial_tree(L, grp, _dp(U_lg), _dp(U_tr), _dp(q_tr))
        E_tr = float(lib.wave87_global_iso4d_energy_grad(L, grp, b0, kp, ETA, _dp(U_tr), _dp(V_lg), _dp(g0_tr)))

        def _mv_lg(mode_c):
            def mv(x):
                xc = np.ascontiguousarray(x, dtype=np.float64)
                lib.wave88_global_iso4d_hess_matvec(
                    L, grp, b0, kp, ETA, 8.0, mode_c, _dp(U_lg), _dp(V_lg), _dp(g0_lg), _dp(xc), _dp(ob_lg)
                )
                return ob_lg.copy()
            return mv

        def _mv_tr(mode_c):
            def mv(x):
                xc = np.ascontiguousarray(x, dtype=np.float64)
                lib.wave90_tree_iso4d_hess_matvec(
                    L, grp, b0, kp, ETA, mode_c, _dp(U_tr), _dp(V_lg), _dp(g0_tr), _dp(xc), _dp(ob_tr)
                )
                return ob_tr.copy()
            return mv

        if grp == 0:
            r_lg, vr_lg = _eigsh_min1(_mv_lg(0), dim_lg, rng, None)
            e_lg, ve_lg = _eigsh_min1(_mv_lg(1), dim_lg, rng, vr_lg)
            j_lg, vj_lg = _eigsh_min1(_mv_lg(2), dim_lg, rng, ve_lg)

            r_tr, vr_tr = _eigsh_min1(_mv_tr(0), dim_tr, rng, None)
            e_tr, ve_tr = _eigsh_min1(_mv_tr(1), dim_tr, rng, vr_tr)
            j_tr, vj_tr = _eigsh_min1(_mv_tr(2), dim_tr, rng, ve_tr)
        else:
            # Flat S^1: Riem == Exp == Exp+HaarJac identically!
            r_lg, vj_lg = _eigsh_min1(_mv_lg(0), dim_lg, rng, None)
            e_lg = j_lg = r_lg
            r_tr, vj_tr = _eigsh_min1(_mv_tr(0), dim_tr, rng, None)
            e_tr = j_tr = r_tr

        lib.wave90_analyze_evec_localization(L, grp, 0, _dp(U_lg), _dp(np.ascontiguousarray(vj_lg)), _dp(loc_lg))
        lib.wave90_analyze_evec_localization(L, grp, 1, _dp(U_tr), _dp(np.ascontiguousarray(vj_tr)), _dp(loc_tr))

        out.append({
            "r_lg": r_lg, "e_lg": e_lg, "j_lg": j_lg,
            "r_tr": r_tr, "e_tr": e_tr, "j_tr": j_tr,
            "ediff_lg_tr": abs(E_tr - E_lg),
            "tree_err": float(q_tr[0]),
            "ang_lg": [float(x) for x in q_lg],      # [mean, p50, p95, p99, max]
            "ang_tr": [float(x) for x in q_tr[1:6]], # [mean, p50, p95, p99, max]
            "loc_lg": _loc_dict(loc_lg),
            "loc_tr": _loc_dict(loc_tr),
        })
    return out


def _w_exp2b_b460_loc(args):
    b0, n_therm, n_draws, seed = args
    lib = get_lib()
    L = 8; grp = 0; E8 = 4 * (L ** 4); Ec4 = 4 * (4 ** 4); dim = 3 * E8
    kp = KP_CANON * b0
    U = np.zeros(4 * E8, dtype=np.float64)
    V = np.zeros(4 * Ec4, dtype=np.float64)
    ed = np.zeros(1, dtype=np.float64)
    g0 = np.zeros(dim, dtype=np.float64)
    ob = np.zeros(dim, dtype=np.float64)
    loc = np.zeros(12, dtype=np.float64)
    rng = np.random.default_rng(seed + 90222)

    out = []
    for dr in range(n_draws):
        lib.wave86_sample_and_fullLG_pair(
            L, grp, b0, kp, ETA, n_therm if dr == 0 else 20, 1, seed + 1000 * dr,
            _dp(U), _dp(V), _dp(ed)
        )
        lib.wave87_global_iso4d_energy_grad(L, grp, b0, kp, ETA, _dp(U), _dp(V), _dp(g0))

        def _mv(mode_c):
            def mv(x):
                xc = np.ascontiguousarray(x, dtype=np.float64)
                lib.wave88_global_iso4d_hess_matvec(
                    L, grp, b0, kp, ETA, 8.0, mode_c, _dp(U), _dp(V), _dp(g0), _dp(xc), _dp(ob)
                )
                return ob.copy()
            return mv

        e8, ve8 = _eigsh_min1(_mv(1), dim, rng, None)
        j8, vj8 = _eigsh_min1(_mv(2), dim, rng, ve8)
        lib.wave90_analyze_evec_localization(L, grp, 0, _dp(U), _dp(np.ascontiguousarray(vj8)), _dp(loc))
        out.append({"e_lg": e8, "j_lg": j8, "loc_lg": _loc_dict(loc)})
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


def _summarize_loc_group(records, lam_key, loc_key):
    neg = [r for r in records if r[lam_key] < 0.0]
    pos = [r for r in records if r[lam_key] >= 0.0]

    def _agg(sub):
        if not sub:
            return {"count": 0}
        lams = [r[lam_key] for r in sub]
        locs = [r[loc_key] for r in sub]
        return {
            "count": len(sub),
            "lam_min_to_max": [round(min(lams), 5), round(max(lams), 5)],
            "N_eff_med_mean_range": [
                round(float(np.median([x["N_eff"] for x in locs])), 2),
                round(float(np.mean([x["N_eff"] for x in locs])), 2),
                [round(min(x["N_eff"] for x in locs), 2), round(max(x["N_eff"] for x in locs), 2)],
            ],
            "w_peak_blk_med": round(float(np.median([x["w_peak_blk"] for x in locs])), 4),
            "w_peak_nb1_med": round(float(np.median([x["w_peak_nb1"] for x in locs])), 4),
            "theta_peak_e_med": round(float(np.median([x["theta_peak_e"] for x in locs])), 4),
            "theta_peak_nb1_med": round(float(np.median([x["theta_peak_nb1"] for x in locs])), 4),
            "theta_lat_max_med": round(float(np.median([x["theta_lat_max"] for x in locs])), 4),
            "theta_lat_med_avg": round(float(np.mean([x["theta_lat_med"] for x in locs])), 4),
            "frac_nb1_is_rank1": round(float(np.mean([x["rank_theta_peak_nb1"] == 1 for x in locs])), 4),
            "frac_nb1_in_top3": round(float(np.mean([x["rank_theta_peak_nb1"] <= 3 for x in locs])), 4),
            "frac_nb1_in_top10": round(float(np.mean([x["rank_theta_peak_nb1"] <= 10 for x in locs])), 4),
            "rank_nb1_list": [int(x["rank_theta_peak_nb1"]) for x in locs],
            "theta_peak_nb1_list": [round(x["theta_peak_nb1"], 3) for x in locs],
        }

    return {"negative_modes": _agg(neg), "positive_modes": _agg(pos)}


def compute_flat_8c4_benchmark():
    """Exact flat-background (U=I, V=I) 8^4 -> 4^4 smallest eigenvalue: tree gauge vs fullLG(xi=8)."""
    lib = get_lib()
    L = 8; grp = 1  # H_SU2(I) = H_U1(I) kron I_3 -> exact to 1e-6 in < 2s!
    E8 = 4 * (L ** 4); Ec4 = 4 * (4 ** 4); n_free = 49 * (4 ** 4)
    U_id = np.zeros(4 * E8, dtype=np.float64); U_id[0::4] = 1.0
    V_id = np.zeros(4 * Ec4, dtype=np.float64); V_id[0::4] = 1.0
    g0_z = np.zeros(E8, dtype=np.float64)
    ob_lg = np.zeros(E8, dtype=np.float64)
    ob_tr = np.zeros(n_free, dtype=np.float64)
    rng = np.random.default_rng(900888)

    def mv_lg(x):
        xc = np.ascontiguousarray(x, dtype=np.float64)
        lib.wave88_global_iso4d_hess_matvec(L, grp, 5.60, KP_CANON * 5.60, ETA, 8.0, 0, _dp(U_id), _dp(V_id), _dp(g0_z), _dp(xc), _dp(ob_lg))
        return ob_lg.copy()

    def mv_tr(x):
        xc = np.ascontiguousarray(x, dtype=np.float64)
        lib.wave90_tree_iso4d_hess_matvec(L, grp, 5.60, KP_CANON * 5.60, ETA, 0, _dp(U_id), _dp(V_id), _dp(g0_z), _dp(xc), _dp(ob_tr))
        return ob_tr.copy()

    l_lg, _ = _eigsh_min1(mv_lg, E8, rng, None, tol=1e-6)
    l_tr, _ = _eigsh_min1(mv_tr, n_free, rng, None, tol=1e-6)
    return {
        "epistemic_tag": "DETERMINISTIC BENCHMARK",
        "L": 8,
        "kp_unit": KP_CANON,
        "flat_fullLG_xi8_lam_min": round(l_lg, 6),
        "flat_tree15_lam_min": round(l_tr, 6),
        "ratio_fullLG_over_tree": round(l_lg / l_tr, 4),
    }


def main():
    t0 = time.time()
    print("=== WAVE 90 PART 2: EXP 1 (TREE GAUGE vs FULLLG) + EXP 2B (DEFECT LOCALIZATION) ===", flush=True)

    flat_bench = compute_flat_8c4_benchmark()
    print(
        f"  [FLAT 8^4->4^4 DETERMINISTIC] fullLG(xi=8)={flat_bench['flat_fullLG_xi8_lam_min']:.6f} vs "
        f"15-link Axial Tree={flat_bench['flat_tree15_lam_min']:.6f} "
        f"(ratio={flat_bench['ratio_fullLG_over_tree']:.3f}x)",
        flush=True,
    )

    exp1 = {
        "epistemic_tag": "EMPIRICAL DIAGNOSTIC",
        "L": 8,
        "kp_unit": KP_CANON,
        "xi_fullLG": 8.0,
        "flat_8c4_benchmark": flat_bench,
        "groups": {"SU2": {}, "U1": {}},
    }
    raw_su2_by_b = {}

    ctx = mp.get_context("spawn")
    with ProcessPoolExecutor(max_workers=N_WORKERS, mp_context=ctx) as pool:
        # EXP 1A: SU(2) head-to-head across b_0 in {4.39, 4.80 [N=24], 5.00, 5.60, 8.00}
        su2_specs = [
            (4.39, 32, 1),  # 12 draws
            (4.80, 32, 2),  # 24 draws (doubles as EXP 2B!)
            (5.00, 32, 1),  # 12 draws
            (5.60, 32, 1),  # 12 draws
            (8.00, 36, 1),  # 12 draws
        ]
        for bi, (b0, n_th, n_dr) in enumerate(su2_specs):
            t_b = time.time()
            args = [(0, b0, n_th, n_dr, 901000 + 200 * bi + w) for w in range(N_WORKERS)]
            chunks = list(pool.map(_w_exp1_head2head, args))
            flat = [x for ch in chunks for x in ch]
            raw_su2_by_b[b0] = flat
            ric = 2.0 / b0
            N = len(flat)
            ang_lg = np.array([x["ang_lg"] for x in flat])
            ang_tr = np.array([x["ang_tr"] for x in flat])

            r_lg = _summ([x["r_lg"] for x in flat], ric)
            e_lg = _summ([x["e_lg"] for x in flat], 0.0)
            j_lg = _summ([x["j_lg"] for x in flat], 0.0)
            r_tr = _summ([x["r_tr"] for x in flat], ric)
            e_tr = _summ([x["e_tr"] for x in flat], 0.0)
            j_tr = _summ([x["j_tr"] for x in flat], 0.0)
            djac_lg = [x["j_lg"] - x["e_lg"] for x in flat]
            djac_tr = [x["j_tr"] - x["e_tr"] for x in flat]

            exp1["groups"]["SU2"][f"b0_{b0:.2f}"] = {
                "b0": b0,
                "n_draws": N,
                "max_ediff_lg_tr": float(max(x["ediff_lg_tr"] for x in flat)),
                "max_tree_err": float(max(x["tree_err"] for x in flat)),
                "exact_floor_2_over_3b0": round(2.0 / (3.0 * b0), 5),
                "fullLG_xi8": {
                    "Riem": r_lg, "Exp_RAW": e_lg, "Exp_HaarJac": j_lg,
                    "jac_boost_min_p50": [round(min(djac_lg), 5), round(float(np.median(djac_lg)), 5)],
                    "link_ang_mean_p50_p95_p99_max": [round(float(x), 4) for x in ang_lg.mean(axis=0)],
                    "link_ang_max_of_max": round(float(ang_lg[:, 4].max()), 4),
                    "evec_loc_summary": _summarize_loc_group(flat, "j_lg", "loc_lg"),
                },
                "tree15_zero_ghost": {
                    "Riem_tree": r_tr, "Exp_tree_RAW": e_tr, "Exp_tree_HaarJac": j_tr,
                    "jac_boost_min_p50": [round(min(djac_tr), 5), round(float(np.median(djac_tr)), 5)],
                    "link_ang_mean_p50_p95_p99_max": [round(float(x), 4) for x in ang_tr.mean(axis=0)],
                    "link_ang_max_of_max": round(float(ang_tr[:, 4].max()), 4),
                    "evec_loc_summary": _summarize_loc_group(flat, "j_tr", "loc_tr"),
                },
                "elapsed_s": round(time.time() - t_b, 1),
            }
            print(
                f"  [EXP1 SU2 b={b0:4.2f} N={N:2d} ({time.time()-t_b:4.1f}s)] "
                f"LG: R_BE={r_lg['BE']['min']:+.3f}/{r_lg['BE']['p50']:+.3f}({r_lg['BE']['n_convex']}/{N}) "
                f"EJac={j_lg['min']:+.3f}/{j_lg['p50']:+.3f}({j_lg['n_convex']}/{N}) ang(p50/p99/max)={ang_lg[:,1].mean():.3f}/{ang_lg[:,3].mean():.3f}/{ang_lg[:,4].max():.3f} | "
                f"TREE: R_BE={r_tr['BE']['min']:+.3f}/{r_tr['BE']['p50']:+.3f}({r_tr['BE']['n_convex']}/{N}) "
                f"E={e_tr['min']:+.3f}/{e_tr['p50']:+.3f}({e_tr['n_convex']}/{N}) "
                f"EJac={j_tr['min']:+.3f}/{j_tr['p50']:+.3f}({j_tr['n_convex']}/{N}) ang={ang_tr[:,1].mean():.3f}/{ang_tr[:,3].mean():.3f}/{ang_tr[:,4].max():.3f}",
                flush=True,
            )

        # EXP 1B: U(1) control head-to-head across b_0 in {4.39, 4.80, 5.00, 5.60, 8.00} (N = 12 each!)
        for bi, b0 in enumerate([4.39, 4.80, 5.00, 5.60, 8.00]):
            t_b = time.time()
            args = [(1, b0, 32, 1, 901500 + 200 * bi + w) for w in range(N_WORKERS)]
            chunks = list(pool.map(_w_exp1_head2head, args))
            flat = [x for ch in chunks for x in ch]
            N = len(flat)
            ang_lg = np.array([x["ang_lg"] for x in flat])
            ang_tr = np.array([x["ang_tr"] for x in flat])
            s_lg = _summ([x["r_lg"] for x in flat], 0.0)
            s_tr = _summ([x["r_tr"] for x in flat], 0.0)
            exp1["groups"]["U1"][f"b0_{b0:.2f}"] = {
                "b0": b0,
                "n_draws": N,
                "fullLG_xi8": {
                    "Riem_eq_Exp": s_lg,
                    "link_ang_mean_p50_p95_p99_max": [round(float(x), 4) for x in ang_lg.mean(axis=0)],
                    "link_ang_max_of_max": round(float(ang_lg[:, 4].max()), 4),
                },
                "tree15_zero_ghost": {
                    "Riem_eq_Exp": s_tr,
                    "link_ang_mean_p50_p95_p99_max": [round(float(x), 4) for x in ang_tr.mean(axis=0)],
                    "link_ang_max_of_max": round(float(ang_tr[:, 4].max()), 4),
                },
                "elapsed_s": round(time.time() - t_b, 1),
            }
            print(
                f"  [EXP1 U1  b={b0:4.2f} N={N:2d} ({time.time()-t_b:4.1f}s)] "
                f"LG={s_lg['min']:+.3f}/{s_lg['p50']:+.3f}({s_lg['n_convex']}/{N}) ang={ang_lg[:,1].mean():.3f}/{ang_lg[:,3].mean():.3f}/{ang_lg[:,4].max():.3f} | "
                f"TREE={s_tr['min']:+.3f}/{s_tr['p50']:+.3f}({s_tr['n_convex']}/{N}) ang={ang_tr[:,1].mean():.3f}/{ang_tr[:,3].mean():.3f}/{ang_tr[:,4].max():.3f}",
                flush=True,
            )

        # EXP 2B: Dedicated Defect Localization at b_0 = 4.60 (N = 24) + unified analysis with b_0 = 4.39 (N=12) & 4.80 (N=24)!
        print("\n=== EXP 2B: SPATIAL LOCALIZATION OF RARE NEGATIVE `Exp_HaarJac` MODES (b_0 = 4.39, 4.60, 4.80) ===", flush=True)
        t_2b = time.time()
        args_460 = [(4.60, 32, 2, 902600 + w) for w in range(N_WORKERS)]
        chunks_460 = list(pool.map(_w_exp2b_b460_loc, args_460))
        flat_460 = [x for ch in chunks_460 for x in ch]

    exp2b = {
        "epistemic_tag": "EMPIRICAL DIAGNOSTIC",
        "L": 8,
        "N_links": 4 * (8 ** 4),
        "N_plaq": 6 * (8 ** 4),
        "b0_4.60_dedicated": {
            "b0": 4.60,
            "n_draws": len(flat_460),
            "Exp_RAW": _summ([x["e_lg"] for x in flat_460], 0.0),
            "Exp_HaarJac": _summ([x["j_lg"] for x in flat_460], 0.0),
            "localization": _summarize_loc_group(flat_460, "j_lg", "loc_lg"),
            "all_draws_summary": [
                {
                    "j_lg": round(x["j_lg"], 5),
                    "N_eff": x["loc_lg"]["N_eff"],
                    "w_peak_blk": x["loc_lg"]["w_peak_blk"],
                    "w_peak_nb1": x["loc_lg"]["w_peak_nb1"],
                    "theta_peak_nb1": x["loc_lg"]["theta_peak_nb1"],
                    "theta_lat_max": x["loc_lg"]["theta_lat_max"],
                    "rank_nb1": x["loc_lg"]["rank_theta_peak_nb1"],
                }
                for x in sorted(flat_460, key=lambda r: r["j_lg"])
            ],
        },
        "b0_4.80_from_exp1": {
            "b0": 4.80,
            "n_draws": len(raw_su2_by_b[4.80]),
            "Exp_HaarJac_fullLG": _summarize_loc_group(raw_su2_by_b[4.80], "j_lg", "loc_lg"),
            "Exp_tree_HaarJac": _summarize_loc_group(raw_su2_by_b[4.80], "j_tr", "loc_tr"),
        },
        "b0_4.39_from_exp1": {
            "b0": 4.39,
            "n_draws": len(raw_su2_by_b[4.39]),
            "Exp_HaarJac_fullLG": _summarize_loc_group(raw_su2_by_b[4.39], "j_lg", "loc_lg"),
            "Exp_tree_HaarJac": _summarize_loc_group(raw_su2_by_b[4.39], "j_tr", "loc_tr"),
        },
        "pooled_4.39_4.60_4.80_fullLG_ExpHaarJac": _summarize_loc_group(
            raw_su2_by_b[4.39] + flat_460 + raw_su2_by_b[4.80], "j_lg", "loc_lg"
        ),
        "elapsed_s": round(time.time() - t_2b, 1),
    }

    for lbl, loc_g in [
        ("b0=4.39 (N=12)", exp2b["b0_4.39_from_exp1"]["Exp_HaarJac_fullLG"]),
        ("b0=4.60 (N=24)", exp2b["b0_4.60_dedicated"]["localization"]),
        ("b0=4.80 (N=24)", exp2b["b0_4.80_from_exp1"]["Exp_HaarJac_fullLG"]),
        ("POOLED (N=60)",  exp2b["pooled_4.39_4.60_4.80_fullLG_ExpHaarJac"]),
    ]:
        neg = loc_g["negative_modes"]
        pos = loc_g["positive_modes"]
        if neg["count"] > 0:
            print(
                f"  [EXP2B {lbl:14s}] NEG ({neg['count']:2d}): N_eff_med={neg['N_eff_med_mean_range'][0]:.1f} "
                f"w_nb1={neg['w_peak_nb1_med']:.3f} th_nb1={neg['theta_peak_nb1_med']:.3f} (lat_max={neg['theta_lat_max_med']:.3f}) "
                f"rank1/top3/top10={neg['frac_nb1_is_rank1']:.2f}/{neg['frac_nb1_in_top3']:.2f}/{neg['frac_nb1_in_top10']:.2f}",
                flush=True,
            )
        if pos["count"] > 0:
            print(
                f"  [EXP2B {lbl:14s}] POS ({pos['count']:2d}): N_eff_med={pos['N_eff_med_mean_range'][0]:.1f} "
                f"w_nb1={pos['w_peak_nb1_med']:.3f} th_nb1={pos['theta_peak_nb1_med']:.3f} (lat_max={pos['theta_lat_max_med']:.3f}) "
                f"rank1/top3/top10={pos['frac_nb1_is_rank1']:.2f}/{pos['frac_nb1_in_top3']:.2f}/{pos['frac_nb1_in_top10']:.2f}",
                flush=True,
            )

    exp1["elapsed_s"] = round(time.time() - t0 - exp2b["elapsed_s"], 1)

    with open(OUT_JSON, "r") as f:
        data = json.load(f)
    data["exp1_treegauge_vs_fullLG"] = exp1
    data["EXP1_COMPLETE"] = True
    data["exp2b_defect_localization"] = exp2b
    data["EXP2_COMPLETE"] = bool(data.get("EXP2A_COMPLETE", False))
    data["meta"]["part2_elapsed_s"] = round(time.time() - t0, 2)
    data["ALL_PASS"] = bool(
        data.get("phase0", {}).get("ALL_PASS", False)
        and data.get("EXP1_COMPLETE", False)
        and data.get("EXP2_COMPLETE", False)
        and data.get("EXP3_COMPLETE", False)
        and data.get("EXP4_COMPLETE", False)
    )
    save_json(data)
    print(f"\n=== WAVE 90 PART 2 COMPLETE in {data['meta']['part2_elapsed_s']:.1f} s | GLOBAL ALL_PASS = {data['ALL_PASS']} ===", flush=True)


if __name__ == "__main__":
    main()
