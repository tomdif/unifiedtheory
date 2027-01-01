#!/usr/bin/env python3
"""
Wave 91 Part 2 (Route F — Agent 6):
  - EXP 1 (`EMPIRICAL DIAGNOSTIC` — Direct Peierls-Defect Excision Test of `Exp_HaarJac` & `Riem BE`
      Convexity at `b_0 in {4.39, 4.60, 4.80}`, `N = 24` global periodic `8^4 -> 4^4` fibers/pt):
      Compares raw unexcised vs Peierls-defect-excised complement (`delta_cut in {pi/2, 1.40, pi/3}`,
      `r_exc in {0, 1}`) vs MATCHED RANDOM-LINK EXCISION specificity control (exact same `N_exc` links)!
  - EXP 2B (`EMPIRICAL DIAGNOSTIC` — Optimal Balanced BFS Tree vs Lexicographic Tree vs `fullLG(xi)`):
      On equilibrated `8^4 -> 4^4` `SU(2)` fibers across `b_0 in {4.60, 4.80, 5.00, 5.60, 8.00, 12.00}`
      (`N = 12`/pt): tests `fullLG(xi in {2, 4, 8, 16})` (`4.60..12.00`) and `BAL_BFS_TREE` vs `LEX_TREE`
      (`5.00..12.00`) on fine-link angles & `Exp_HaarJac` convexity!
  - EXP 4 (`EMPIRICAL DIAGNOSTIC` — True Step-2 `16^4 -> 8^4 (V_1) -> 4^4 (V_2)` `Exp_HaarJac` Convexity
      at `b_0 = 5.60` (`#307`) & `b_0 = 8.00` [`kp = 20.0`, `N = 24`/pt]):
      First fits exact matched `S_3 = (c_0, c_1, c_2)` & `b_eff = b_IR(S_6)` on actual `kp = 20` blocked
      `V_1 (8^4)` configs, then directly compares on IDENTICAL `V_1` fibers:
        (i) `Step2_Wilson(b_eff)` vs (ii) `Step2_S3(c_0, c_1, c_2)` vs (iii) `Bare_8c4_Wilson(b_eff)`!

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
SO_PATH = os.path.join(BASE, "_wave91_kernel.so")
OUT_JSON = os.path.join(BASE, "wave91_results.json")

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

        lib.wave91_build_peierls_excision_mask.argtypes = [c_i, c_i, p_d, c_d, c_i, p_i, p_d]
        lib.wave91_masked_iso4d_hess_matvec.argtypes = [
            c_i, c_i, c_d, c_d, c_d, c_d, c_i, p_d, p_d, p_d, c_i, p_i, p_d, p_d
        ]
        lib.wave91_fix_general_block_tree.argtypes = [c_i, c_i, p_i, p_d, p_d, p_d]
        lib.wave91_general_tree_hess_matvec.argtypes = [
            c_i, c_i, c_d, c_d, c_d, c_i, p_i, p_d, p_d, p_d, p_d, p_d
        ]
        lib.wave91_sym3_global_hess_matvec.argtypes = [
            c_i, c_i, c_d, c_d, c_d, c_d, c_d, c_d, c_d, c_i, p_d, p_d, p_d, p_d, p_d
        ]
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


# ==================== TREE HELPERS (MATCHING PART 1) ====================

def _edge_mu(u, v):
    diff = u ^ v
    return 3 - (diff.bit_length() - 1)


def _topo_bfs_tree_spec(adj_edges):
    adj = {i: [] for i in range(16)}
    for u, v in adj_edges:
        adj[u].append(v); adj[v].append(u)
    vis = {0}; queue = [0]; spec = []
    while queue:
        p = queue.pop(0)
        for c in sorted(adj[p]):
            if c not in vis:
                vis.add(c); spec.extend([p, c, _edge_mu(p, c)]); queue.append(c)
    return np.array(spec, dtype=np.int32)


LEX_SPEC = _topo_bfs_tree_spec([
    (0, 8), (0, 4), (8, 12),
    (0, 2), (4, 6), (8, 10), (12, 14),
    (0, 1), (2, 3), (4, 5), (6, 7), (8, 9), (10, 11), (12, 13), (14, 15),
])

BAL_BFS_SPEC = _topo_bfs_tree_spec([
    (0, 8), (0, 4), (0, 2), (0, 1),
    (8, 12), (8, 10), (4, 6), (4, 5), (2, 3), (1, 9),
    (12, 14), (6, 7), (3, 11), (9, 13),
    (11, 15),
])


# ==================== EXP 1: PEIERLS-DEFECT EXCISION + MATCHED RANDOM CONTROL ====================

EXC_CFGS = [
    ("pi2_r0", math.pi / 2.0, 0, True),
    ("pi2_r1", math.pi / 2.0, 1, True),
    ("140_r0", 1.40,          0, False),
    ("140_r1", 1.40,          1, True),
    ("pi3_r0", math.pi / 3.0, 0, False),
    ("pi3_r1", math.pi / 3.0, 1, False),
]


def _restrict_vec(v_full, keep_edges):
    idx = np.empty(3 * len(keep_edges), dtype=np.int64)
    idx[0::3] = 3 * keep_edges
    idx[1::3] = 3 * keep_edges + 1
    idx[2::3] = 3 * keep_edges + 2
    return v_full[idx]


def _worker_exp1_excision(args):
    b0, n_therm, n_draws, seed = args
    lib = get_lib()
    L = 8; grp = 0; E8 = 4 * (L ** 4); Ec4 = 4 * (4 ** 4); dim = 3 * E8
    kp = KP_CANON * b0
    U = np.zeros(4 * E8); V = np.zeros(4 * Ec4); ed = np.zeros(1); g0 = np.zeros(dim); ob_f = np.zeros(dim)
    keep_mask = np.zeros(E8, dtype=np.int32)
    mstats = np.zeros(4, dtype=np.float64)
    rng = np.random.default_rng(seed + 91100)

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

        r_raw, vr_raw = _eigsh_min1(_mv_raw(0), dim, rng, None)
        j_raw, vj_raw = _eigsh_min1(_mv_raw(2), dim, rng, vr_raw)

        rec = {"r_raw": r_raw, "j_raw": j_raw, "exc": {}}
        for nm, dcut, rexc, do_riem in EXC_CFGS:
            lib.wave91_build_peierls_excision_mask(L, grp, _dp(U), dcut, rexc, _ip(keep_mask), _dp(mstats))
            n_exc = int(round(float(mstats[2])))
            f_exc = float(mstats[3])
            n_bad = int(round(float(mstats[0])))

            if n_exc == 0:
                er = {"n_bad": 0, "n_exc": 0, "f_exc": 0.0, "j_def": j_raw, "j_rnd": j_raw}
                if do_riem:
                    er["r_def"] = r_raw; er["r_rnd"] = r_raw
                rec["exc"][nm] = er
                continue

            keep_def = np.where(keep_mask == 1)[0].astype(np.int32)
            n_keep = len(keep_def)
            if n_keep < 64:
                rec["exc"][nm] = {"n_bad": n_bad, "n_exc": n_exc, "f_exc": f_exc, "skipped_too_large": True}
                continue

            # Matched random-link excision of EXACTLY n_exc links!
            perm = rng.permutation(E8)
            keep_rnd = np.sort(perm[n_exc:]).astype(np.int32)
            dim_k = 3 * n_keep
            ob_k = np.zeros(dim_k, dtype=np.float64)

            def _solve_masked(keep_arr, mc, v_hint_full):
                def mv(x):
                    xc = np.ascontiguousarray(x, dtype=np.float64)
                    lib.wave91_masked_iso4d_hess_matvec(
                        L, grp, b0, kp, ETA, 8.0, mc, _dp(U), _dp(V), _dp(g0),
                        n_keep, _ip(keep_arr), _dp(xc), _dp(ob_k)
                    )
                    return ob_k.copy()
                vh = _restrict_vec(v_hint_full, keep_arr) if v_hint_full is not None else None
                val, _ = _eigsh_min1(mv, dim_k, rng, vh)
                return val

            j_def = _solve_masked(keep_def, 2, vj_raw)
            j_rnd = _solve_masked(keep_rnd, 2, vj_raw)
            er = {"n_bad": n_bad, "n_exc": n_exc, "f_exc": f_exc, "j_def": j_def, "j_rnd": j_rnd}
            if do_riem:
                er["r_def"] = _solve_masked(keep_def, 0, vr_raw)
                er["r_rnd"] = _solve_masked(keep_rnd, 0, vr_raw)
            rec["exc"][nm] = er

        out.append(rec)
    return out


def run_exp1(pool):
    t0 = time.time()
    print("=== EXP 1: DIRECT PEIERLS-DEFECT EXCISION vs MATCHED RANDOM EXCISION (b_0 = 4.39, 4.60, 4.80; N=24/pt) ===", flush=True)
    res = {"epistemic_tag": "EMPIRICAL DIAGNOSTIC", "L": 8, "E_links": 4 * (8 ** 4), "kp_unit": KP_CANON, "xi_gf": 8.0, "points": {}}

    for bi, b0 in enumerate([4.39, 4.60, 4.80]):
        tb = time.time()
        args = [(b0, 32, 2, 911000 + 300 * bi + w) for w in range(N_WORKERS)]  # 12 x 2 = 24 draws!
        chunks = list(pool.map(_worker_exp1_excision, args))
        flat = [x for ch in chunks for x in ch]
        ric = 2.0 / b0
        N = len(flat)
        pt = {
            "b0": b0, "n_draws": N,
            "raw_Exp_HaarJac": _summ([x["j_raw"] for x in flat], 0.0),
            "raw_Riem": _summ([x["r_raw"] for x in flat], ric),
            "excisions": {},
        }
        print(
            f"  [EXP1 b0={b0:.2f} N={N} ({time.time()-tb:.1f}s)] RAW: "
            f"EJac={pt['raw_Exp_HaarJac']['min']:+.3f}/{pt['raw_Exp_HaarJac']['p50']:+.3f}({pt['raw_Exp_HaarJac']['n_convex']}/{N}) | "
            f"R_BE={pt['raw_Riem']['BE']['min']:+.3f}/{pt['raw_Riem']['BE']['p50']:+.3f}({pt['raw_Riem']['BE']['n_convex']}/{N})",
            flush=True,
        )
        for nm, dcut, rexc, do_riem in EXC_CFGS:
            subs = [x["exc"][nm] for x in flat if not x["exc"][nm].get("skipped_too_large", False)]
            if not subs:
                pt["excisions"][nm] = {"skipped": True}
                continue
            f_mean = float(np.mean([s["f_exc"] for s in subs]))
            n_mean = float(np.mean([s["n_exc"] for s in subs]))
            nb_mean = float(np.mean([s["n_bad"] for s in subs]))
            jd = _summ([s["j_def"] for s in subs], 0.0)
            jr = _summ([s["j_rnd"] for s in subs], 0.0)
            ex_d = {
                "delta_cut": round(dcut, 5), "r_exc": rexc, "n_valid": len(subs),
                "mean_n_bad_plaq": round(nb_mean, 2), "mean_n_exc_links": round(n_mean, 1),
                "mean_f_exc_pct": round(100.0 * f_mean, 3),
                "Exp_HaarJac_defect": jd, "Exp_HaarJac_random": jr,
            }
            riem_str = ""
            if do_riem:
                rd = _summ([s["r_def"] for s in subs], ric)
                rr = _summ([s["r_rnd"] for s in subs], ric)
                ex_d["Riem_defect"] = rd; ex_d["Riem_random"] = rr
                riem_str = f" | R_BE def={rd['BE']['min']:+.3f}({rd['BE']['n_convex']}/{len(subs)}) vs rnd={rr['BE']['min']:+.3f}({rr['BE']['n_convex']}/{len(subs)})"
            pt["excisions"][nm] = ex_d
            print(
                f"    {nm:6s} (f_exc={100*f_mean:5.2f}%, N_exc={n_mean:6.1f}): "
                f"EJac DEF={jd['min']:+.3f}/{jd['p10']:+.3f}/{jd['p50']:+.3f} ({jd['n_convex']:2d}/{len(subs)}) vs "
                f"RND={jr['min']:+.3f}/{jr['p50']:+.3f} ({jr['n_convex']:2d}/{len(subs)}){riem_str}",
                flush=True,
            )
        res["points"][f"b0_{b0:.2f}"] = pt

    res["elapsed_s"] = round(time.time() - t0, 2)
    print(f"  [EXP 1 DONE in {res['elapsed_s']:.1f} s]\n", flush=True)
    return res


# ==================== EXP 2B: BAL_BFS_TREE vs LEX_TREE vs fullLG(xi=2,4,8,16) ====================

def _worker_exp2b_tree_and_xi(args):
    b0, do_trees, n_therm, seed = args
    lib = get_lib()
    L = 8; grp = 0; E8 = 4 * (L ** 4); Ec4 = 4 * (4 ** 4); nf = 49 * (4 ** 4)
    dim_lg = 3 * E8; dim_tr = 3 * nf
    kp = KP_CANON * b0
    U_lg = np.zeros(4 * E8); V_lg = np.zeros(4 * Ec4); ed = np.zeros(1)
    g0_lg = np.zeros(dim_lg); ob_lg = np.zeros(dim_lg); q_lg = np.zeros(5)
    rng = np.random.default_rng(seed + 91255)

    lib.wave86_sample_and_fullLG_pair(L, grp, b0, kp, ETA, n_therm, 1, seed, _dp(U_lg), _dp(V_lg), _dp(ed))
    lib.wave87_global_iso4d_energy_grad(L, grp, b0, kp, ETA, _dp(U_lg), _dp(V_lg), _dp(g0_lg))
    lib.wave90_eval_link_angle_quantiles(L, grp, 0, _dp(U_lg), _dp(q_lg))

    def _mv_lg(xi, mc):
        def mv(x):
            xc = np.ascontiguousarray(x, dtype=np.float64)
            lib.wave88_global_iso4d_hess_matvec(L, grp, b0, kp, ETA, xi, mc, _dp(U_lg), _dp(V_lg), _dp(g0_lg), _dp(xc), _dp(ob_lg))
            return ob_lg.copy()
        return mv

    # Chain warm-starts across xi in [8, 16, 4, 2]
    j8, v8 = _eigsh_min1(_mv_lg(8.0, 2), dim_lg, rng, None)
    j16, _ = _eigsh_min1(_mv_lg(16.0, 2), dim_lg, rng, v8)
    j4, v4 = _eigsh_min1(_mv_lg(4.0, 2), dim_lg, rng, v8)
    j2, _  = _eigsh_min1(_mv_lg(2.0, 2), dim_lg, rng, v4)

    rec = {
        "fullLG_EJac": {"xi_2": j2, "xi_4": j4, "xi_8": j8, "xi_16": j16},
        "ang_lg": [float(x) for x in q_lg],
    }

    if do_trees:
        U_tr = np.zeros(4 * E8); g0_tr = np.zeros(dim_lg); ob_tr = np.zeros(dim_tr); q_tr = np.zeros(6)
        for tnm, tspec in [("LEX", LEX_SPEC), ("BAL_BFS", BAL_BFS_SPEC)]:
            lib.wave91_fix_general_block_tree(L, grp, _ip(tspec), _dp(U_lg), _dp(U_tr), _dp(q_tr))
            lib.wave87_global_iso4d_energy_grad(L, grp, b0, kp, ETA, _dp(U_tr), _dp(V_lg), _dp(g0_tr))

            def _mv_tr(mc):
                def mv(x):
                    xc = np.ascontiguousarray(x, dtype=np.float64)
                    lib.wave91_general_tree_hess_matvec(
                        L, grp, b0, kp, ETA, mc, _ip(tspec), _dp(U_tr), _dp(V_lg), _dp(g0_tr), _dp(xc), _dp(ob_tr)
                    )
                    return ob_tr.copy()
                return mv

            e_tr, ve_tr = _eigsh_min1(_mv_tr(1), dim_tr, rng, None)
            j_tr, _     = _eigsh_min1(_mv_tr(2), dim_tr, rng, ve_tr)
            rec[tnm] = {"e_raw": e_tr, "e_jac": j_tr, "ang": [float(x) for x in q_tr[1:6]], "tree_err": float(q_tr[0])}
    return rec


def run_exp2b(pool):
    t0 = time.time()
    print("=== EXP 2B: BAL_BFS_TREE vs LEX_TREE vs fullLG(xi = 2, 4, 8, 16) (b_0 = 4.60..12.00; N=12/pt) ===", flush=True)
    specs = [
        (4.60, False, 32),
        (4.80, False, 32),
        (5.00, True,  32),
        (5.60, True,  32),
        (8.00, True,  36),
        (12.00, True, 40),
    ]
    res = {"epistemic_tag": "EMPIRICAL DIAGNOSTIC", "L": 8, "kp_unit": KP_CANON, "n_draws": N_WORKERS, "points": {}}
    for bi, (b0, do_tr, n_th) in enumerate(specs):
        tb = time.time()
        args = [(b0, do_tr, n_th, 912600 + 200 * bi + w) for w in range(N_WORKERS)]
        recs = list(pool.map(_worker_exp2b_tree_and_xi, args))
        ang_lg = np.array([r["ang_lg"] for r in recs])
        pt = {
            "b0": b0,
            "fullLG_EJac_by_xi": {
                k: _summ([r["fullLG_EJac"][k] for r in recs], 0.0) for k in ["xi_2", "xi_4", "xi_8", "xi_16"]
            },
            "fullLG_ang_p50_p99_max": [round(float(ang_lg[:, 1].mean()), 4), round(float(ang_lg[:, 3].mean()), 4), round(float(ang_lg[:, 4].max()), 4)],
        }
        tr_str = ""
        if do_tr:
            for tnm in ["LEX", "BAL_BFS"]:
                ang_t = np.array([r[tnm]["ang"] for r in recs])
                pt[tnm] = {
                    "Exp_RAW": _summ([r[tnm]["e_raw"] for r in recs], 0.0),
                    "Exp_HaarJac": _summ([r[tnm]["e_jac"] for r in recs], 0.0),
                    "ang_p50_p99_max": [round(float(ang_t[:, 1].mean()), 4), round(float(ang_t[:, 3].mean()), 4), round(float(ang_t[:, 4].max()), 4)],
                }
            tr_str = (
                f" | LEX={pt['LEX']['Exp_HaarJac']['min']:+.3f}/{pt['LEX']['Exp_HaarJac']['p50']:+.3f}({pt['LEX']['Exp_HaarJac']['n_convex']}/12) "
                f"ang={pt['LEX']['ang_p50_p99_max'][0]:.3f}/{pt['LEX']['ang_p50_p99_max'][2]:.3f}"
                f" | BAL={pt['BAL_BFS']['Exp_HaarJac']['min']:+.3f}/{pt['BAL_BFS']['Exp_HaarJac']['p50']:+.3f}({pt['BAL_BFS']['Exp_HaarJac']['n_convex']}/12) "
                f"ang={pt['BAL_BFS']['ang_p50_p99_max'][0]:.3f}/{pt['BAL_BFS']['ang_p50_p99_max'][2]:.3f}"
            )
        res["points"][f"b0_{b0:.2f}"] = pt
        x = pt["fullLG_EJac_by_xi"]
        print(
            f"  [EXP2B b0={b0:5.2f} ({time.time()-tb:4.1f}s)] LG EJac xi=2/4/8/16 min(pc): "
            f"{x['xi_2']['min']:+.3f}({x['xi_2']['n_convex']}/12) / "
            f"{x['xi_4']['min']:+.3f}({x['xi_4']['n_convex']}/12) / "
            f"{x['xi_8']['min']:+.3f}({x['xi_8']['n_convex']}/12) / "
            f"{x['xi_16']['min']:+.3f}({x['xi_16']['n_convex']}/12){tr_str}",
            flush=True,
        )
    res["elapsed_s"] = round(time.time() - t0, 2)
    print(f"  [EXP 2B DONE in {res['elapsed_s']:.1f} s]\n", flush=True)
    return res


# ==================== EXP 4: TRUE STEP-2 (V_1 -> V_2) EXP_HAARJAC (WILSON vs MATCHED S_3 vs BARE) ====================

def _worker_sd6_fit_v1(args):
    b0, kp_unit, n_therm, n_snap, n_skip, seed = args
    lib = get_lib()
    G1 = np.zeros(36); v1 = np.zeros(6); lp1 = np.zeros(6)
    G2 = np.zeros(36); v2 = np.zeros(6); lp2 = np.zeros(6)
    lib.run_wave90_v1_sd6_dual_kp_chain(0, b0, kp_unit, 0.0, ETA, n_therm, n_snap, n_skip, seed, _dp(G1), _dp(v1), _dp(lp1), _dp(G2), _dp(v2), _dp(lp2))
    return G1.reshape(6, 6), v1, lp1


def _worker_exp4_step2_pair(args):
    b0, b_eff, c0, c1, c2, kp1_u, kp2_u, n_therm, n_draws, seed = args
    lib = get_lib()
    L = 8; grp = 0; E8 = 4 * (L ** 4); Ec4 = 4 * (4 ** 4); dim = 3 * E8
    kp1 = kp1_u * b0
    kp2 = kp2_u * b_eff
    V1 = np.zeros(4 * E8); V2 = np.zeros(4 * Ec4); ed = np.zeros(1)
    g0_w = np.zeros(dim); g0_s = np.zeros(dim); ob = np.zeros(dim); q_v1 = np.zeros(5)
    rng = np.random.default_rng(seed + 91444)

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
        jw, vjw = _eigsh_min1(_mv_w(2), dim, rng, vew)

        rs, vrs = _eigsh_min1(_mv_s(0), dim, rng, vrw)
        es, ves = _eigsh_min1(_mv_s(1), dim, rng, vrs)
        js, _   = _eigsh_min1(_mv_s(2), dim, rng, ves)

        out.append({
            "w_r": rw, "w_e": ew, "w_j": jw,
            "s_r": rs, "s_e": es, "s_j": js,
            "ang_v1": [float(x) for x in q_v1],
        })
    return out


def _worker_exp4_bare(args):
    b_eff, kp_u, n_therm, n_draws, seed = args
    lib = get_lib()
    L = 8; grp = 0; E8 = 4 * (L ** 4); Ec4 = 4 * (4 ** 4); dim = 3 * E8
    kp = kp_u * b_eff
    U = np.zeros(4 * E8); V = np.zeros(4 * Ec4); ed = np.zeros(1); g0 = np.zeros(dim); ob = np.zeros(dim); q_u = np.zeros(5)
    rng = np.random.default_rng(seed + 91488)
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


def run_exp4(pool):
    t0 = time.time()
    print("=== EXP 4: TRUE STEP-2 (V_1 -> V_2) Exp_HaarJac — MATCHED WILSON vs FULL S_3 vs BARE 8^4 (kp=20, N=24/pt) ===", flush=True)
    res = {"epistemic_tag": "EMPIRICAL DIAGNOSTIC", "kp_unit": KP_TIGHT, "xi_gf": 8.0, "n_draws": 24, "points": {}}

    for bi, b0 in enumerate([5.60, 8.00]):
        tb = time.time()
        # 4.0: Fit exact S_3 & S_6 on 16^4 -> 8^4 (V_1) at kp = 20.0 (384 snaps!)
        fit_args = [(b0, KP_TIGHT, 26, 32, 2, 914000 + 200 * bi + w) for w in range(N_WORKERS)]
        fits = list(pool.map(_worker_sd6_fit_v1, fit_args))
        G6 = np.mean([x[0] for x in fits], axis=0)
        v6 = np.mean([x[1] for x in fits], axis=0)
        lp6 = np.mean([x[2] for x in fits], axis=0)
        c6 = np.linalg.solve(G6, v6)
        b_eff_s6 = float(np.dot(IR_W6, c6))
        c3 = np.linalg.solve(G6[:3, :3], v6[:3])
        b_ir_s3 = float(np.dot(IR_W3, c3))
        # Also rescale S_3 to unit IR stiffness matching b_eff_s6: c3_norm = c3 * (b_eff_s6 / b_ir_s3) so total IR stiffness === b_eff_s6!
        # Wait: evaluate BOTH exact raw fitted S_3 (c0, c1, c2) AND IR-matched S_3? Even cleaner:
        # Raw fitted S_3 (c0, c1, c2) IS the exact 3-coupling SD action of V_1! Divide by b_eff_s6 AND also report / b_ir_s3!
        c0, c1, c2 = float(c3[0]), float(c3[1]), float(c3[2])
        print(
            f"  [EXP4 b0={b0:.2f} FIT V1 kp=20] b_eff(S6)={b_eff_s6:.4f} | "
            f"S_3=({c0:.4f}, {c1:+.4f}, {c2:+.4f}) [b_IR(S3)={b_ir_s3:.4f}] | <P_V1>={lp6[0]:.5f}",
            flush=True,
        )

        # 4.1: Actual blocked 16^4 -> 8^4 (V_1) -> 4^4 (V_2) fibers (N = 24!)
        s2_args = [(b0, b_eff_s6, c0, c1, c2, KP_TIGHT, KP_TIGHT, 26, 2, 914100 + 200 * bi + w) for w in range(N_WORKERS)]
        s2_flat = [x for ch in pool.map(_worker_exp4_step2_pair, s2_args) for x in ch]

        # 4.2: Bare 8^4 -> 4^4 Wilson at IDENTICAL matched b_eff_s6 & kp = 20.0 (N = 24!)
        br_args = [(b_eff_s6, KP_TIGHT, 32, 2, 914500 + 200 * bi + w) for w in range(N_WORKERS)]
        br_flat = [x for ch in pool.map(_worker_exp4_bare, br_args) for x in ch]

        ric = 2.0 / b_eff_s6
        ang_v1 = np.array([x["ang_v1"] for x in s2_flat])
        ang_br = np.array([x["ang"] for x in br_flat])

        sw_r = _summ([x["w_r"] for x in s2_flat], ric)
        sw_e = _summ([x["w_e"] for x in s2_flat], 0.0)
        sw_j = _summ([x["w_j"] for x in s2_flat], 0.0)

        ss_r = _summ([x["s_r"] for x in s2_flat], ric)
        ss_e = _summ([x["s_e"] for x in s2_flat], 0.0)
        ss_j = _summ([x["s_j"] for x in s2_flat], 0.0)
        # Also rescale S_3 eigenvalues by b_eff_s6 / b_ir_s3 for IR-stiffness-normalized comparison!
        sc = b_eff_s6 / b_ir_s3
        ss_j_irnorm = _summ([x["s_j"] * sc for x in s2_flat], 0.0)

        br_r = _summ([x["r"] for x in br_flat], ric)
        br_e = _summ([x["e"] for x in br_flat], 0.0)
        br_j = _summ([x["j"] for x in br_flat], 0.0)

        delta_s3_vs_w = np.array([x["s_j"] - x["w_j"] for x in s2_flat])

        res["points"][f"b0_{b0:.2f}"] = {
            "b0": b0,
            "b_eff_S6": round(b_eff_s6, 5),
            "S3_fitted_V1": {"c0": round(c0, 5), "c1": round(c1, 5), "c2": round(c2, 5), "b_IR_S3": round(b_ir_s3, 5)},
            "avg_plaq_V1": round(float(lp6[0]), 6),
            "Step2_Wilson_beff": {
                "Riem": sw_r, "Exp_RAW": sw_e, "Exp_HaarJac": sw_j,
                "ang_V1_p50_p99_max": [round(float(ang_v1[:, 1].mean()), 4), round(float(ang_v1[:, 3].mean()), 4), round(float(ang_v1[:, 4].max()), 4)],
            },
            "Step2_S3_matched": {
                "Riem": ss_r, "Exp_RAW": ss_e, "Exp_HaarJac": ss_j,
                "Exp_HaarJac_div_bIR_S3": ss_j_irnorm,
                "delta_S3_minus_Wilson_min_p50_mean": [
                    round(float(delta_s3_vs_w.min()), 5),
                    round(float(np.median(delta_s3_vs_w)), 5),
                    round(float(delta_s3_vs_w.mean()), 5),
                ],
            },
            "Bare_8c4_Wilson_at_beff": {
                "Riem": br_r, "Exp_RAW": br_e, "Exp_HaarJac": br_j,
                "ang_bare_p50_p99_max": [round(float(ang_br[:, 1].mean()), 4), round(float(ang_br[:, 3].mean()), 4), round(float(ang_br[:, 4].max()), 4)],
            },
            "elapsed_s": round(time.time() - tb, 1),
        }
        print(
            f"  [EXP4 b0={b0:.2f} -> b_eff={b_eff_s6:.3f} ({time.time()-tb:.1f}s)]\n"
            f"    Bare  8^4 Wilson(b_eff): E_RAW={br_e['min']:+.3f}/{br_e['p50']:+.3f}({br_e['n_convex']}/24) | "
            f"EJac={br_j['min']:+.3f}/{br_j['p50']:+.3f}({br_j['n_convex']}/24) | R_BE={br_r['BE']['min']:+.3f}({br_r['BE']['n_convex']}/24) | ang={ang_br[:,1].mean():.3f}/{ang_br[:,4].max():.3f}\n"
            f"    Step2 V_1 Wilson(b_eff): E_RAW={sw_e['min']:+.3f}/{sw_e['p50']:+.3f}({sw_e['n_convex']}/24) | "
            f"EJac={sw_j['min']:+.3f}/{sw_j['p50']:+.3f}({sw_j['n_convex']}/24) | R_BE={sw_r['BE']['min']:+.3f}({sw_r['BE']['n_convex']}/24) | ang={ang_v1[:,1].mean():.3f}/{ang_v1[:,4].max():.3f}\n"
            f"    Step2 V_1 Full S_3     : E_RAW={ss_e['min']:+.3f}/{ss_e['p50']:+.3f}({ss_e['n_convex']}/24) | "
            f"EJac={ss_j['min']:+.3f}/{ss_j['p50']:+.3f}({ss_j['n_convex']}/24) [div bIR_S3: {ss_j_irnorm['min']:+.3f}/{ss_j_irnorm['p50']:+.3f}] | "
            f"d(S3-W) p50={np.median(delta_s3_vs_w):+.3f}",
            flush=True,
        )

    res["elapsed_s"] = round(time.time() - t0, 2)
    print(f"  [EXP 4 DONE in {res['elapsed_s']:.1f} s]\n", flush=True)
    return res


def main():
    t0 = time.time()
    ctx = mp.get_context("spawn")
    with ProcessPoolExecutor(max_workers=N_WORKERS, mp_context=ctx) as pool:
        e1  = run_exp1(pool)
        e2b = run_exp2b(pool)
        e4  = run_exp4(pool)

    with open(OUT_JSON, "r") as f:
        data = json.load(f)
    data["exp1_peierls_excision"] = e1
    data["EXP1_COMPLETE"] = True
    data["exp2b_trees_and_xi_curved"] = e2b
    data["EXP2_COMPLETE"] = bool(data.get("EXP2A_COMPLETE", False))
    data["exp4_step2_v1_s3_vs_wilson"] = e4
    data["EXP4_COMPLETE"] = True
    data["meta"]["part2_elapsed_s"] = round(time.time() - t0, 2)
    data["ALL_PASS"] = bool(
        data.get("phase0", {}).get("ALL_PASS", False)
        and data.get("EXP1_COMPLETE", False)
        and data.get("EXP2_COMPLETE", False)
        and data.get("EXP3_COMPLETE", False)
        and data.get("EXP4_COMPLETE", False)
    )
    save_json(data)
    print(f"=== WAVE 91 PART 2 COMPLETE in {data['meta']['part2_elapsed_s']:.1f} s | GLOBAL ALL_PASS = {data['ALL_PASS']} ===", flush=True)


if __name__ == "__main__":
    main()
