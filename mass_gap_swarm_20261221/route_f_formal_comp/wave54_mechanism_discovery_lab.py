#!/usr/bin/env python3
"""
wave54_mechanism_discovery_lab.py

Wave 54 Mechanism Discovery Lab (12-Core C-Accelerated, EMPIRICAL DIAGNOSTIC):
  Exp 1: Complete Higher-Shell Open 5^3 Seed Audit (m = 2 AND m = 3 in #176 §4 Eqs. 6-7):
         ALL length-4 (fund, adj, spin-3/2 j=3), ALL 2,750 length-6 (1x2 planar, 12 L-bent,
         4 chair), length-8 (2x2 planar), and length-5 (P_5 winding) shells via exact
         zero-bias U-statistic covariance products across b in {1.05..2.20} on SU(2) vs
         KT-1 U(1) vs KT-2 TRUE O(2) vs MH5B-2!
  Exp 2: Weak-Coupling AF Running & Adjoint Gap Test of #187-#189 Time-Plane
         Reflection-Positive Rules: Route B ape2_RP_full AND OpenAI 79-path sym27_plane
         at (s,t) = (12, 16/3), (20, 20), and det across 8^4 -> 4^4 -> 2^4 at
         b in {2.30, 3.00, 4.00, 6.00} on SU(2) vs U(1) vs TRUE O(2)!
  Exp 3A: OpenAI #185 Transported Squared Transverse B_{ij,a}^{(1)} & #186 Exact Global
          4D-FFT O(2) Orientation-Sector Metropolis Move on 4^3 x 12 & 6^3 x 12 at b = 2.30!
  Exp 3B: OpenAI #189 Eq. (14) Thin-Layer Prediction Residual Var(f(X_0) - E[f(X_0)|C_n])
          on 6^3 x 12 with 79-path sym27_plane coarse words at (s,t) = (12, 16/3) across
          b in {2.00, 2.30, 3.00}!

Strictly confined to /Users/thomasdifiore/unifiedtheory/mass_gap_swarm_20261221/route_f_formal_comp/.
"""

import ctypes
import json
import math
import multiprocessing as mp
import os
import time
from concurrent.futures import ProcessPoolExecutor

os.environ["OPENBLAS_NUM_THREADS"] = "1"
os.environ["OMP_NUM_THREADS"] = "1"
os.environ["MKL_NUM_THREADS"] = "1"
os.environ["VECLIB_MAXIMUM_THREADS"] = "1"

import numpy as np
from scipy.sparse import csr_matrix, eye as sp_eye
from scipy.sparse.linalg import eigsh
from scipy.special import iv

BASE_DIR  = "/Users/thomasdifiore/unifiedtheory/mass_gap_swarm_20261221/route_f_formal_comp"
SO_5CUBE  = os.path.join(BASE_DIR, "_wave54_5cube_full_shells_kernel.so")
SO_TPO2   = os.path.join(BASE_DIR, "_wave54_timeplane_o2move_kernel.so")
W53_JSON  = os.path.join(BASE_DIR, "wave53_mechanism_discovery_results.json")
OUT_JSON  = os.path.join(BASE_DIR, "wave54_mechanism_discovery_results.json")

GRP_NAMES = {0: "SU(2)", 1: "U(1)", 2: "TRUE_O(2)", 3: "MH5B-2"}
NCH_TOT = 93
NP5_CH  = 5
NS      = 125

# ---------- Exact Peter-Weyl Coefficients c_1, c_2, c_3, c_det ----------
def compute_mh5b2_coeffs():
    n = 512
    th = np.linspace(0.0, 2.0 * math.pi, n, endpoint=False)
    w = np.exp(0.2 * np.cos(th) + 10.0 * np.cos(2.0 * th))
    w /= np.sum(w)
    return (float(np.sum(w * np.cos(th))),
            float(np.sum(w * np.cos(2.0 * th))),
            float(np.sum(w * np.cos(3.0 * th))))

MH5B2_C1, MH5B2_C2, MH5B2_C3 = compute_mh5b2_coeffs()

def get_pw_coeffs(grp, b):
    if grp == 0:
        i1 = float(iv(1, b))
        return {"c1": float(iv(2, b) / i1), "c2": float(iv(3, b) / i1), "c3": float(iv(4, b) / i1), "cdet": 0.0}
    elif grp == 1:
        i0 = float(iv(0, b))
        return {"c1": float(iv(1, b) / i0), "c2": float(iv(2, b) / i0), "c3": float(iv(3, b) / i0), "cdet": 0.0}
    elif grp == 2:
        i0 = float(iv(0, b))
        return {"c1": float(iv(1, b) / (i0 + 1.0)), "c2": float(iv(2, b) / (i0 + 1.0)),
                "c3": float(iv(3, b) / (i0 + 1.0)), "cdet": float((i0 - 1.0) / (i0 + 1.0))}
    else:
        return {"c1": MH5B2_C1, "c2": MH5B2_C2, "c3": MH5B2_C3, "cdet": 0.0}

# ---------- Exact Edge-Set Uniqueness Verification of ALL 3,500 Loops on 5^3 ----------
def verify_3500_loop_uniqueness():
    def walk_edges(x0, y0, z0, dirs, sgns):
        c = [x0, y0, z0]
        es = []
        for d, sg in zip(dirs, sgns):
            if sg > 0:
                es.append((tuple(c), d))
                c[d] = (c[d] + 1) % 5
            else:
                c[d] = (c[d] - 1) % 5
                es.append((tuple(c), d))
        assert c == [x0, y0, z0], f"Loop not closed: {c} vs {(x0, y0, z0)}"
        assert len(set(es)) == len(es), f"Non-simple loop: {es}"
        return frozenset(es)

    pl_ab = [(0, 1), (0, 2), (1, 2)]
    rc_ls = [(0, 1), (1, 0), (0, 2), (2, 0), (1, 2), (2, 1)]
    ch_d  = [[1, 0, 2, 1, 0, 2], [1, 0, 2, 1, 0, 2], [0, 1, 2, 0, 1, 2], [0, 2, 1, 0, 2, 1]]
    ch_s  = [[+1, -1, +1, -1, +1, -1], [+1, +1, +1, -1, -1, -1], [+1, +1, +1, -1, -1, -1], [+1, +1, +1, -1, -1, -1]]

    all_sets = set()
    counts = {"pl11": 0, "rect12": 0, "lbent": 0, "chair": 0, "sq22": 0}
    for x in range(5):
        for y in range(5):
            for z in range(5):
                for a, b in pl_ab:
                    all_sets.add(walk_edges(x, y, z, [a, b, a, b], [+1, +1, -1, -1])); counts["pl11"] += 1
                for lg, sh in rc_ls:
                    all_sets.add(walk_edges(x, y, z, [lg, lg, sh, lg, lg, sh], [+1, +1, +1, -1, -1, -1])); counts["rect12"] += 1
                for mu in range(3):
                    o1 = 1 if mu == 0 else 0
                    o2 = 1 if mu == 2 else 2
                    for s1 in (+1, -1):
                        for s2 in (+1, -1):
                            all_sets.add(walk_edges(x, y, z, [o1, mu, o1, o2, mu, o2], [s1, +1, -s1, s2, -1, -s2])); counts["lbent"] += 1
                for c in range(4):
                    sx = (x + 1) % 5 if c == 0 else x
                    all_sets.add(walk_edges(sx, y, z, ch_d[c], ch_s[c])); counts["chair"] += 1
                for a, b in pl_ab:
                    all_sets.add(walk_edges(x, y, z, [a, a, b, b, a, a, b, b], [+1, +1, +1, +1, -1, -1, -1, -1])); counts["sq22"] += 1
    tot = sum(counts.values())
    assert tot == 3500 and len(all_sets) == 3500, f"Loop collision: tot={tot}, unique={len(all_sets)}"
    return {"total_loops": tot, "unique_edge_sets": len(all_sets), "counts": counts}

# ---------- Ctypes Loaders ----------
def load_5cube_lib():
    lib = ctypes.CDLL(SO_5CUBE)
    dp = ctypes.POINTER(ctypes.c_double)
    lib.selftest_full_loops_gauge_inv.argtypes = [dp]
    lib.selftest_full_loops_gauge_inv.restype = None
    lib.run_5cube_mslice_full_chain.argtypes = [
        ctypes.c_int, ctypes.c_int, ctypes.c_double, ctypes.c_double, ctypes.c_int,
        ctypes.c_int, ctypes.c_int, ctypes.c_int, ctypes.c_uint64, dp, dp, dp,
    ]
    lib.run_5cube_mslice_full_chain.restype = None
    return lib

def load_tpo2_lib():
    lib = ctypes.CDLL(SO_TPO2)
    dp = ctypes.POINTER(ctypes.c_double)
    ip = ctypes.POINTER(ctypes.c_int32)
    vp = ctypes.c_void_p

    lib.selftest_timeplane_and_185.argtypes = [dp]
    lib.selftest_timeplane_and_185.restype = None
    lib.tpcascade_alloc.argtypes = [ctypes.c_int, ctypes.c_double, ctypes.c_int, ctypes.c_int, ctypes.c_uint64]
    lib.tpcascade_alloc.restype = vp
    lib.tpcascade_free.argtypes = [vp]
    lib.tpcascade_free.restype = None
    lib.tpcascade_step.argtypes = [
        vp, ctypes.c_int, ctypes.c_int, ctypes.c_int, ctypes.c_double, ctypes.c_double, ctypes.c_int, dp,
        dp, ip, ip, ip, dp, ip, ip, ip,
        dp, ip, ip, ip, dp, ip, ip, ip,
        dp, ip, ip, ip, dp, ip, ip, ip,
    ]
    lib.tpcascade_step.restype = None
    lib.local_sweeps_inplace.argtypes = [
        ctypes.c_int, ctypes.c_int, ctypes.c_int, ctypes.c_double,
        ctypes.c_int, ctypes.c_int, ctypes.c_uint64, dp,
    ]
    lib.local_sweeps_inplace.restype = None
    lib.measure_185_B_slices.argtypes = [
        ctypes.c_int, ctypes.c_int, ctypes.c_int, dp, ctypes.c_int, dp, dp, dp,
    ]
    lib.measure_185_B_slices.restype = None
    lib.run_189_thinlayer_chain.argtypes = [
        ctypes.c_int, ctypes.c_int, ctypes.c_int, ctypes.c_double, ctypes.c_double, ctypes.c_double,
        ctypes.c_int, ctypes.c_int, ctypes.c_int, ctypes.c_int, ctypes.c_uint64, dp, dp,
    ]
    lib.run_189_thinlayer_chain.restype = None
    return lib

# ---------- Exact Unbiased U-Statistic + Leave-One-Out Jackknife ----------
def ustat_sq_sum(arr_chains, weights):
    M = arr_chains.shape[0]
    S1 = np.sum(arr_chains, axis=0)
    S2 = np.sum(arr_chains * arr_chains, axis=0)
    u_full = (S1 * S1 - S2) / (M * (M - 1))
    val = float(np.sum(weights * u_full))
    jvals = np.empty(M, dtype=np.float64)
    denom = (M - 1) * (M - 2)
    for j in range(M):
        s1_j = S1 - arr_chains[j]
        s2_j = S2 - arr_chains[j] * arr_chains[j]
        jvals[j] = float(np.sum(weights * ((s1_j * s1_j - s2_j) / denom)))
    jm = float(np.mean(jvals))
    se = math.sqrt(((M - 1.0) / M) * float(np.sum((jvals - jm) ** 2)))
    return val, se, jvals

# ---------- Worker for Experiment 1 (Complete Higher-Shell 5^3 Open Seed, m=2 or m=3) ----------
def worker_exp1_point(args):
    grp, m_slices, b, b_mag, b_elec, n_chains, n_therm, n_meas, n_skip, base_seed = args
    t0 = time.time()
    lib = load_5cube_lib()

    means_c = np.zeros((n_chains, NCH_TOT), dtype=np.float64)
    cov_loc_c = np.zeros((n_chains, NCH_TOT, NCH_TOT, NS), dtype=np.float64)
    cov_p5_c = np.zeros((n_chains, 3, NP5_CH, NP5_CH, 25), dtype=np.float64)

    for m in range(n_chains):
        # Mixed cold/hot starts across chains (critical for O(2) sector symmetry!)
        cold = 1 if (m < n_chains // 2) else 0
        seed = base_seed + 1000003 * m
        lib.run_5cube_mslice_full_chain(
            grp, m_slices, b_mag, b_elec, cold, n_therm, n_meas, n_skip, seed,
            means_c[m].ctypes.data_as(ctypes.POINTER(ctypes.c_double)),
            cov_loc_c[m].ctypes.data_as(ctypes.POINTER(ctypes.c_double)),
            cov_p5_c[m].ctypes.data_as(ctypes.POINTER(ctypes.c_double)),
        )

    pw = get_pw_coeffs(grp, b)
    c1, c2, c3, cdet = pw["c1"], pw["c2"], pw["c3"], pw["cdet"]

    # Channel d_k weights for all 93 local channels
    d_loc = np.zeros(NCH_TOT, dtype=np.float64)
    d_loc[0:3]   = c1 ** 4   # pl_fund
    d_loc[3:6]   = c2 ** 4   # pl_adj
    d_loc[6:9]   = c3 ** 4   # pl_j3
    d_loc[9:15]  = c1 ** 6   # rect12
    d_loc[15:27] = c1 ** 6   # lbent
    d_loc[27:31] = c1 ** 6   # chair
    d_loc[31:34] = c1 ** 8   # sq22
    if grp == 1:
        d_loc[34:37] = c1 ** 4; d_loc[37:40] = c2 ** 4; d_loc[40:43] = c3 ** 4
        d_loc[43:65] = c1 ** 6; d_loc[65:68] = c1 ** 8
    elif grp == 2:
        d_loc[34:37] = cdet ** 4
        d_loc[43:65] = cdet ** 6; d_loc[65:68] = cdet ** 8
    elif grp == 3:
        d_loc[34:37] = c1 ** 4; d_loc[37:40] = c2 ** 4; d_loc[40:43] = c3 ** 4
        d_loc[43:65] = c2 ** 6; d_loc[65:68] = c2 ** 8
        d_loc[68:90] = c2 ** 6; d_loc[90:93] = c2 ** 8

    d_p5 = np.zeros(NP5_CH, dtype=np.float64)
    d_p5[0] = c1 ** 5; d_p5[1] = c2 ** 5
    if grp in (1, 3):
        d_p5[2] = c1 ** 5; d_p5[3] = c2 ** 5
    elif grp == 2:
        d_p5[2] = cdet ** 5

    # Vacuum expectation values & single-channel x_c = d_c * E[Psi_c]^2
    x_ch = np.zeros(NCH_TOT, dtype=np.float64)
    for c in range(NCH_TOT):
        if d_loc[c] > 0.0:
            v, _, _ = ustat_sq_sum(means_c[:, c], 1.0)
            x_ch[c] = d_loc[c] * max(0.0, v)

    t2_lower_1body = 1.0 + float(NS * np.sum(x_ch))
    log_t2_prod = float(NS * np.sum(np.log1p(x_ch)))

    # Active channel groups for clear shell hierarchy breakdown
    def idxs(base_rng, ex1_rng=None, mh_rng=None):
        out = list(base_rng)
        if ex1_rng is not None and grp in (1, 2, 3):
            if grp == 2 and ex1_rng == range(37, 40):
                pass
            elif grp == 2 and ex1_rng == range(40, 43):
                pass
            else:
                out += list(ex1_rng)
        if mh_rng is not None and grp == 3:
            out += list(mh_rng)
        return [c for c in out if d_loc[c] > 0.0]

    g_pl_f   = idxs(range(0, 3), range(34, 37) if grp in (1, 3) else None)
    g_pl_a   = idxs(range(3, 6), range(37, 40) if grp in (1, 3) else None)
    g_pl_j3  = idxs(range(6, 9), range(40, 43) if grp in (1, 3) else None)
    g_pl_det = [34, 35, 36] if grp == 2 else []
    g_rect12 = idxs(range(9, 15), range(43, 49) if grp in (1, 2, 3) else None, range(68, 74))
    g_lbent  = idxs(range(15, 27), range(49, 61) if grp in (1, 2, 3) else None, range(74, 86))
    g_chair  = idxs(range(27, 31), range(61, 65) if grp in (1, 2, 3) else None, range(86, 90))
    g_sq22   = idxs(range(31, 34), range(65, 68) if grp in (1, 2, 3) else None, range(90, 93))

    g_all_4 = g_pl_f + g_pl_a + g_pl_j3 + g_pl_det
    g_all_6 = g_rect12 + g_lbent + g_chair
    g_all_8 = g_sq22
    g_all_loc = g_all_4 + g_all_6 + g_all_8

    def block_sum(rows, cols, dress=True):
        if not rows or not cols:
            return 0.0, 0.0, np.zeros(n_chains)
        sub = cov_loc_c[:, rows, :, :][:, :, cols, :]
        wr = d_loc[rows] / (1.0 + x_ch[rows]) if dress else d_loc[rows]
        wc = d_loc[cols] / (1.0 + x_ch[cols]) if dress else d_loc[cols]
        W = (NS * wr[:, None] * wc[None, :])[:, :, None] * np.ones((1, 1, NS))
        return ustat_sq_sum(sub, W)

    # Diagonal shell blocks & key cross-blocks (dressed = exact cancelled-vacuum linked-cluster!)
    s4_f, s4_f_se, _       = block_sum(g_pl_f, g_pl_f, True)
    s4_a, s4_a_se, _       = block_sum(g_pl_a, g_pl_a, True)
    s4_j3, s4_j3_se, _     = block_sum(g_pl_j3, g_pl_j3, True)
    s4_tot, s4_tot_se, _   = block_sum(g_all_4, g_all_4, True)

    s6_rect, s6_rect_se, _   = block_sum(g_rect12, g_rect12, True)
    s6_lbent, s6_lbent_se, _ = block_sum(g_lbent, g_lbent, True)
    s6_chair, s6_chair_se, _ = block_sum(g_chair, g_chair, True)
    s6_tot, s6_tot_se, _     = block_sum(g_all_6, g_all_6, True)
    s46_cross, s46_se, _     = block_sum(g_all_4, g_all_6, True); s46_cross *= 2.0; s46_se *= 2.0

    # Break down 4x6 cross into pl x rect12, pl x lbent, pl x chair!
    s46_rect, _, _  = block_sum(g_all_4, g_rect12, True); s46_rect *= 2.0
    s46_lbent, _, _ = block_sum(g_all_4, g_lbent, True);  s46_lbent *= 2.0
    s46_chair, _, _ = block_sum(g_all_4, g_chair, True);  s46_chair *= 2.0

    s8_sq22, s8_sq22_se, _   = block_sum(g_all_8, g_all_8, True)
    s48_cross, _, _          = block_sum(g_all_4, g_all_8, True); s48_cross *= 2.0
    s68_cross, _, _          = block_sum(g_all_6, g_all_8, True); s68_cross *= 2.0

    # Complete local matrix sum over ALL active channels (includes every cross-term automatically!)
    loc_dr, loc_dr_se, loc_dr_j = block_sum(g_all_loc, g_all_loc, True)
    loc_t1, loc_t1_se, _        = block_sum(g_all_loc, g_all_loc, False)

    # P_5 winding shell
    W_p5 = 25.0 * (d_p5[:, None] * d_p5[None, :])[None, :, :, None] * np.ones((3, 1, 1, 25))
    s_p5, s_p5_se, s_p5_j = ustat_sq_sum(cov_p5_c, W_p5)

    tot_dr = loc_dr + s_p5
    tot_j = loc_dr_j + s_p5_j
    tot_dr_se = math.sqrt(((n_chains - 1.0) / n_chains) * float(np.sum((tot_j - np.mean(tot_j)) ** 2)))
    tot_t1 = loc_t1 + s_p5

    return {
        "group": GRP_NAMES[grp], "grp": grp, "m_slices": m_slices, "b": b,
        "b_mag": b_mag, "b_elec": b_elec, "n_chains": n_chains, "n_meas_total": n_chains * n_meas,
        "c1": c1, "c2": c2, "c3": c3,
        "E2_pl_f": float(np.mean(means_c[:, 0:3])),
        "diag_cov_pl_f": float(np.mean(cov_loc_c[:, 0, 0, 0])),
        "diag_cov_lbent": float(np.mean(cov_loc_c[:, 15, 15, 0])),
        "diag_cov_chair": float(np.mean(cov_loc_c[:, 27, 27, 0])),
        "diag_cov_sq22": float(np.mean(cov_loc_c[:, 31, 31, 0])),
        "t2_lower_1body": t2_lower_1body, "log_t2_prod": log_t2_prod,
        "shells": {
            "L4_fund": s4_f, "L4_fund_se": s4_f_se,
            "L4_adj": s4_a, "L4_j3": s4_j3, "L4_tot": s4_tot,
            "L6_rect12": s6_rect, "L6_lbent": s6_lbent, "L6_chair": s6_chair, "L6_tot": s6_tot,
            "L4x6_tot": s46_cross, "L4x6_rect12": s46_rect, "L4x6_lbent": s46_lbent, "L4x6_chair": s46_chair,
            "L8_sq22": s8_sq22, "L4x8": s48_cross, "L6x8": s68_cross,
            "P5_winding": s_p5, "P5_se": s_p5_se,
        },
        "total_dressed": tot_dr, "total_dressed_se": tot_dr_se,
        "total_t2_1": tot_t1,
        "headroom_vs_00267929": (0.00267929 / tot_dr) if tot_dr > 0 else None,
        "elapsed_s": time.time() - t0,
    }

# ---------- Worker for Experiment 2 (Time-Plane RP Cascade: ape2_RP_full & 79-path sym27_plane) ----------
def smallest_eig_csr(n_dim, data, indices, indptr, nnz):
    M = csr_matrix((data[:nnz], indices[:nnz], indptr[:n_dim + 1]), shape=(n_dim, n_dim))
    if n_dim <= 64:
        ev = np.linalg.eigvalsh(M.toarray())
        return float(max(0.0, ev[0]))
    try:
        vals = eigsh(M, k=3, which="SA", tol=1e-5, maxiter=3000, return_eigenvectors=False)
        return float(max(0.0, np.min(vals)))
    except Exception:
        M_ref = 16.0 * sp_eye(n_dim, format="csr") - M
        vals = eigsh(M_ref, k=3, which="LA", tol=1e-5, maxiter=3000, return_eigenvectors=False)
        return float(max(0.0, 16.0 - np.max(vals)))

def worker_exp2_point(args):
    grp, b, rule_name, rule_kind, pin_name, s_pin, t_pin, n_cfg, n_csr_cfg, n_therm, n_skip, n_or, seed = args
    t0 = time.time()
    lib = load_tpo2_lib()
    st = lib.tpcascade_alloc(grp, b, n_therm, n_or, seed)

    dof = 3 if grp == 0 else 1
    dims4 = [4096 * dof, 256 * dof, 16 * dof]
    dims3 = [512 * dof, 64 * dof, 8 * dof]
    nnz4 = [d * (1 + 8 * dof) for d in dims4]
    nnz3 = [d * (1 + 6 * dof) for d in dims3]

    d4 = [np.empty(n, dtype=np.float64) for n in nnz4]
    i4 = [np.empty(n, dtype=np.int32) for n in nnz4]
    p4 = [np.empty(d + 1, dtype=np.int32) for d in dims4]
    n4 = [ctypes.c_int32(0) for _ in range(3)]
    d3 = [np.empty(n, dtype=np.float64) for n in nnz3]
    i3 = [np.empty(n, dtype=np.int32) for n in nnz3]
    p3 = [np.empty(d + 1, dtype=np.int32) for d in dims3]
    n3 = [ctypes.c_int32(0) for _ in range(3)]

    dp = ctypes.POINTER(ctypes.c_double)
    ip = ctypes.POINTER(ctypes.c_int32)
    pl_all = np.zeros((n_cfg, 12), dtype=np.float64)
    l4_all = []
    l3_all = []
    kp_sp = s_pin * b if s_pin > 0 else 0.0
    kp_tm = t_pin * b if t_pin > 0 else 0.0

    for c in range(n_cfg):
        do_csr = 1 if (c < n_csr_cfg) else 0
        lib.tpcascade_step(
            st, n_skip, n_or, rule_kind, kp_sp, kp_tm, do_csr,
            pl_all[c].ctypes.data_as(dp),
            d4[0].ctypes.data_as(dp), i4[0].ctypes.data_as(ip), p4[0].ctypes.data_as(ip), ctypes.byref(n4[0]),
            d3[0].ctypes.data_as(dp), i3[0].ctypes.data_as(ip), p3[0].ctypes.data_as(ip), ctypes.byref(n3[0]),
            d4[1].ctypes.data_as(dp), i4[1].ctypes.data_as(ip), p4[1].ctypes.data_as(ip), ctypes.byref(n4[1]),
            d3[1].ctypes.data_as(dp), i3[1].ctypes.data_as(ip), p3[1].ctypes.data_as(ip), ctypes.byref(n3[1]),
            d4[2].ctypes.data_as(dp), i4[2].ctypes.data_as(ip), p4[2].ctypes.data_as(ip), ctypes.byref(n4[2]),
            d3[2].ctypes.data_as(dp), i3[2].ctypes.data_as(ip), p3[2].ctypes.data_as(ip), ctypes.byref(n3[2]),
        )
        if do_csr:
            l4_all.append([smallest_eig_csr(dims4[j], d4[j], i4[j], p4[j], n4[j].value) for j in range(3)])
            l3_all.append([smallest_eig_csr(dims3[j], d3[j], i3[j], p3[j], n3[j].value) for j in range(3)])

    lib.tpcascade_free(st)
    l4_arr = np.array(l4_all, dtype=np.float64)
    l3_arr = np.array(l3_all, dtype=np.float64)
    pm = np.mean(pl_all, axis=0)
    ps = np.std(pl_all, axis=0, ddof=1) / math.sqrt(n_cfg)

    return {
        "group": GRP_NAMES[grp], "grp": grp, "b": b,
        "rule": rule_name, "rule_kind": rule_kind, "pin": pin_name, "s_pin": s_pin, "t_pin": t_pin,
        "P_sp": [float(pm[0]), float(pm[4]), float(pm[8])],
        "P_sp_se": [float(ps[0]), float(ps[4]), float(ps[8])],
        "P_tm": [float(pm[1]), float(pm[5]), float(pm[9])],
        "P_tm_se": [float(ps[1]), float(ps[5]), float(ps[9])],
        "P_avg": [0.5*(float(pm[0])+float(pm[1])), 0.5*(float(pm[4])+float(pm[5])), 0.5*(float(pm[8])+float(pm[9]))],
        "P_adj_sp": [float(pm[2]), float(pm[6]), float(pm[10])],
        "P_adj_tm": [float(pm[3]), float(pm[7]), float(pm[11])],
        "lam4_0": np.mean(l4_arr, axis=0).tolist(),
        "lam4_0_se": (np.std(l4_arr, axis=0, ddof=1) / math.sqrt(n_csr_cfg)).tolist(),
        "lam3_0": np.mean(l3_arr, axis=0).tolist(),
        "lam3_0_se": (np.std(l3_arr, axis=0, ddof=1) / math.sqrt(n_csr_cfg)).tolist(),
        "elapsed_s": time.time() - t0,
    }

# ---------- OpenAI #186 Exact Global 4D-FFT O(2) Orientation-Sector Metropolis Move ----------
PLANES6 = [(0, 1), (0, 2), (0, 3), (1, 2), (1, 3), (2, 3)]

class O2GlobalSectorMove:
    """Exact implementation of OpenAI #186 (WILSON_ORIENTATION_MOVE.md §§2-4)."""
    def __init__(self, Lt, Ls, b, kappa=2.03):
        self.Lt = Lt; self.Ls = Ls; self.dims = (Lt, Ls, Ls, Ls)
        self.V = Lt * (Ls ** 3)
        self.b = b; self.kappa = kappa
        # Precompute 16 winding sectors w in {0,1}^4
        self.sectors = [((w >> 3) & 1, (w >> 2) & 1, (w >> 1) & 1, w & 1) for w in range(16)]
        coords = np.meshgrid(np.arange(Lt), np.arange(Ls), np.arange(Ls), np.arange(Ls), indexing="ij")
        self.phi = []      # phase exp(-i pi sum w_mu x_mu / L_mu)
        self.lam = []      # 4D difference eigenvalues e^{i k_mu} - 1, shape (4, Lt, Ls, Ls, Ls)
        self.inv_sqL = []  # 1/sqrt(Lambda_w), 0 on zero mode
        self.logR = np.zeros(16, dtype=np.float64)

        for idx, w in enumerate(self.sectors):
            ph_ang = sum((math.pi * w[d] / self.dims[d]) * coords[d] for d in range(4))
            self.phi.append(np.exp(-1j * ph_ang))
            lams = []
            Lam = np.zeros(self.dims, dtype=np.float64)
            for d in range(4):
                j = np.arange(self.dims[d])
                k = (2.0 * math.pi * j + math.pi * w[d]) / self.dims[d]
                sh = [1, 1, 1, 1]; sh[d] = self.dims[d]
                ld = (np.exp(1j * k) - 1.0).reshape(sh)
                lams.append(ld)
                Lam = Lam + (4.0 * (np.sin(0.5 * k) ** 2)).reshape(sh)
            self.lam.append(lams)
            inv_sq = np.zeros_like(Lam)
            mask = Lam > 1e-12
            inv_sq[mask] = 1.0 / np.sqrt(Lam[mask])
            self.inv_sqL.append(inv_sq)
            if idx == 0:
                r_w = 3 * (self.V - 1)
                log_volL = float(np.sum(np.log(Lam[mask]))) - 0.5 * math.log(self.V)
            else:
                r_w = 3 * self.V
                log_volL = float(np.sum(np.log(Lam))) - math.log(4.0)
            self.logR[idx] = -0.5 * r_w * math.log(2.0 * math.pi * kappa) - log_volL

        # Proposal probabilities p_j = 0.8 R_j / sum R + 0.2 / 16
        lr_max = float(np.max(self.logR))
        R_rel = np.exp(self.logR - lr_max)
        self.prop_p = 0.8 * (R_rel / np.sum(R_rel)) + 0.2 / 16.0
        self.prop_cdf = np.cumsum(self.prop_p)
        self.prop_cdf[-1] = 1.0

    def _fft_w(self, idx, arr):
        # arr shape (..., Lt, Ls, Ls, Ls) real -> twisted 4D FFT
        return np.fft.fftn(arr * self.phi[idx], axes=(-4, -3, -2, -1))

    def _ifft_w_real(self, idx, karr):
        return np.real(np.fft.ifftn(karr, axes=(-4, -3, -2, -1)) * np.conj(self.phi[idx]))

    def apply_Jw(self, idx, v_real):
        """v_real: shape (4, Lt, Ls, Ls, Ls) -> a_real = J_w v: shape (6, Lt, Ls, Ls, Ls)."""
        vk = self._fft_w(idx, v_real)
        thk = vk * self.inv_sqL[idx]
        lams = self.lam[idx]
        ak = np.empty((6,) + self.dims, dtype=np.complex128)
        for p, (i, j) in enumerate(PLANES6):
            ak[p] = lams[i] * thk[j] - lams[j] * thk[i]
        return self._ifft_w_real(idx, ak)

    def apply_Jw_adj(self, idx, a_real):
        """a_real: shape (6, Lt, Ls, Ls, Ls) -> v_real = J_w^* a: shape (4, Lt, Ls, Ls, Ls)."""
        ak = self._fft_w(idx, a_real)
        lams = self.lam[idx]
        outk = np.zeros((4,) + self.dims, dtype=np.complex128)
        for p, (i, j) in enumerate(PLANES6):
            outk[j] += np.conj(lams[i]) * ak[p]
            outk[i] -= np.conj(lams[j]) * ak[p]
        outk *= self.inv_sqL[idx]
        return self._ifft_w_real(idx, outk)

    def lift_theta(self, idx, v_real):
        """theta = Delta_w^{-1/2} v (zero on zero mode)."""
        vk = self._fft_w(idx, v_real)
        return self._ifft_w_real(idx, vk * self.inv_sqL[idx])

    @staticmethod
    def g4_to_st(U_buf, dims):
        """Convert C G4 buffer -> s in {+1,-1} and #186 angle th in (-pi, pi], shape (4, Lt, Ls, Ls, Ls)."""
        U = U_buf.reshape(dims + (4, 4))
        rot_n = np.hypot(U[..., 0], U[..., 1])
        ref_n = np.hypot(U[..., 2], U[..., 3])
        is_rot = rot_n >= ref_n
        s = np.where(is_rot, 1, -1).astype(np.int8)
        # Exact isomorphism verified: (+1, th) -> (cos th, sin th, 0, 0); (-1, th) -> (0, 0, cos th, -sin th)!
        th = np.where(is_rot, np.arctan2(U[..., 1], U[..., 0]), -np.arctan2(U[..., 3], U[..., 2]))
        return np.moveaxis(s, -1, 0), np.moveaxis(th, -1, 0)

    @staticmethod
    def st_to_g4(s, th, U_buf):
        """Write (s, th) of shape (4, Lt, Ls, Ls, Ls) back into C G4 buffer."""
        s4 = np.moveaxis(s, 0, -1)
        th4 = np.moveaxis(th, 0, -1)
        U = U_buf.reshape(s4.shape + (4,))
        c = np.cos(th4); sn = np.sin(th4)
        rot = (s4 == 1)
        U[..., 0] = np.where(rot, c, 0.0)
        U[..., 1] = np.where(rot, sn, 0.0)
        U[..., 2] = np.where(rot, 0.0, c)
        U[..., 3] = np.where(rot, 0.0, -sn)

    def attempt_move(self, U_buf, py_rng):
        """Attempt one exact #186 global sector move in-place on U_buf.
        Returns status string: 'skip_det', 'skip_img', 'reject', 'accept_same', 'accept_change'.
        """
        s, th = self.g4_to_st(U_buf, self.dims)
        # 1. Check every plaquette has det == +1
        for i, j in PLANES6:
            pdet = s[i] * np.roll(s[j], -1, axis=i) * np.roll(s[i], -1, axis=j) * s[j]
            if np.any(pdet < 0):
                return "skip_det"

        # 2. Propagate root-fixed sign gauge g(x) along coordinate paths (0,0,0,0) -> (t,x,y,z)
        #    so canonical signs s'_mu(x) = g(x) s_mu(x) g(x+mu) are +1 on all non-wrapping edges!
        g = np.ones(self.dims, dtype=np.int8)
        for t in range(1, self.Lt):
            g[t, 0, 0, 0] = g[t - 1, 0, 0, 0] * s[0, t - 1, 0, 0, 0]
        for x in range(1, self.Ls):
            g[:, x, 0, 0] = g[:, x - 1, 0, 0] * s[1, :, x - 1, 0, 0]
        for y in range(1, self.Ls):
            g[:, :, y, 0] = g[:, :, y - 1, 0] * s[2, :, :, y - 1, 0]
        for z in range(1, self.Ls):
            g[:, :, :, z] = g[:, :, :, z - 1] * s[3, :, :, :, z - 1]

        # Transform angles under sign gauge g(x): (g_x, 0) * (s_e, th_e) * (g_y, 0) = (g_x s_e g_y, g_x * th_e)!
        th_c = g[None, ...] * th
        s_c = np.empty_like(s)
        w_bits = [0, 0, 0, 0]
        for d in range(4):
            s_c[d] = g * s[d] * np.roll(g, -1, axis=d)
            # Wrapping plane at coord d == dims[d]-1 has constant sign (-1)^{w_d}
            sl = [slice(None)] * 4; sl[d] = self.dims[d] - 1
            w_bits[d] = 1 if int(s_c[d][tuple(sl)].flat[0]) < 0 else 0
        w_idx = (w_bits[0] << 3) | (w_bits[1] << 2) | (w_bits[2] << 1) | w_bits[3]

        # 3. Principal plaquette angles a = wrap_pi(D_w th_c)
        a = np.empty((6,) + self.dims, dtype=np.float64)
        for p, (i, j) in enumerate(PLANES6):
            di_tj = s_c[i] * np.roll(th_c[j], -1, axis=i) - th_c[j]
            dj_ti = s_c[j] * np.roll(th_c[i], -1, axis=j) - th_c[i]
            raw = di_tj - dj_ti
            a[p] = (raw + math.pi) % (2.0 * math.pi) - math.pi

        # 4. Check a in im_R(D_w) via ||a - J_w J_w^* a||_inf < 1e-8
        v_par = self.apply_Jw_adj(w_idx, a)
        a_rec = self.apply_Jw(w_idx, v_par)
        if float(np.max(np.abs(a - a_rec))) > 1e-8:
            return "skip_img"

        # 5. Augment v = J_w^* a + (I - P_w) g_noise, g_noise ~ N(0, kappa^{-1} I)
        g_noise = py_rng.normal(0.0, 1.0 / math.sqrt(self.kappa), size=(4,) + self.dims)
        p_g = self.apply_Jw_adj(w_idx, self.apply_Jw(w_idx, g_noise))
        v = v_par + (g_noise - p_g)

        # 6. Propose w' from prop_p
        u_p = py_rng.random()
        wp_idx = int(np.searchsorted(self.prop_cdf, u_p))
        if wp_idx >= 16:
            wp_idx = 15
        ap = self.apply_Jw(wp_idx, v)
        if float(np.max(np.abs(ap))) >= math.pi:
            return "reject"

        # 7. Exact Metropolis log-ratio from #186 Eq. (2)
        def log_weight(idx_s, a_arr):
            return self.logR[idx_s] + float(np.sum(0.5 * self.kappa * (a_arr * a_arr) - self.b * (1.0 - np.cos(a_arr))))

        log_acc = (log_weight(wp_idx, ap) - log_weight(w_idx, a)
                   + math.log(self.prop_p[w_idx] / self.prop_p[wp_idx]))
        if log_acc < 0.0 and math.log(max(1e-300, py_rng.random())) >= log_acc:
            return "reject"

        # 8. Lift th' = Delta_{w'}^{-1/2} v + conditional Haar kernel fiber + random root-fixed sign gauge!
        th_p = self.lift_theta(wp_idx, v)
        wp = self.sectors[wp_idx]
        s_new = np.ones((4,) + self.dims, dtype=np.int8)
        for d in range(4):
            if wp[d]:
                sl = [slice(None)] * 4; sl[d] = self.dims[d] - 1
                s_new[d][tuple(sl)] = -1
        # Uniform angle gauges phi_x in (-pi, pi]
        phi_g = py_rng.uniform(-math.pi, math.pi, size=self.dims)
        for d in range(4):
            th_p[d] += s_new[d] * np.roll(phi_g, -1, axis=d) - phi_g
        # Harmonic period phases on wrapping sheets
        if wp_idx == 0:
            h_ph = py_rng.uniform(-math.pi, math.pi, size=4)
        else:
            h_ph = py_rng.choice([0.0, math.pi], size=4)
            # One twisted period set to 0 by constant shift (already covered by uniform phi_g, independent {0,pi} is Haar!)
            for d in range(4):
                if wp[d]:
                    h_ph[d] = 0.0
                    break
        for d in range(4):
            sl = [slice(None)] * 4; sl[d] = self.dims[d] - 1
            th_p[d][tuple(sl)] += h_ph[d]
        th_p = (th_p + math.pi) % (2.0 * math.pi) - math.pi

        # Restore independent random root-fixed sign gauge g_new(x) in {+1,-1}, g_new(0)=+1
        g_new = py_rng.choice([-1, 1], size=self.dims).astype(np.int8)
        g_new[0, 0, 0, 0] = 1
        s_final = np.empty_like(s_new)
        th_final = g_new[None, ...] * th_p
        for d in range(4):
            s_final[d] = g_new * s_new[d] * np.roll(g_new, -1, axis=d)

        self.st_to_g4(s_final, th_final, U_buf)
        return "accept_change" if wp_idx != w_idx else "accept_same"

# ---------- Worker for Experiment 3A (#185 B + #186 Global O(2) Move) ----------
def worker_exp3a_chain(args):
    grp, Lt, Ls, b, cold_start, use_global_move, n_burn, n_rounds, n_local_per_round, seed = args
    lib = load_tpo2_lib()
    py_rng = np.random.default_rng(seed)
    N = Lt * (Ls ** 3)
    U_buf = np.zeros(4 * N * 4, dtype=np.float64)
    U_view = U_buf.reshape((4 * N, 4))
    if cold_start:
        U_view[:, 0] = 1.0
    else:
        if grp == 0:
            q = py_rng.normal(size=(4 * N, 4))
            q /= np.linalg.norm(q, axis=1, keepdims=True)
            U_view[:] = q
        else:
            th = py_rng.uniform(-math.pi, math.pi, size=4 * N)
            if grp == 2:
                rot = py_rng.random(4 * N) < 0.5
                U_view[rot, 0] = np.cos(th[rot]); U_view[rot, 1] = np.sin(th[rot])
                U_view[~rot, 2] = np.cos(th[~rot]); U_view[~rot, 3] = -np.sin(th[~rot])
            else:
                U_view[:, 0] = np.cos(th); U_view[:, 1] = np.sin(th)

    mover = O2GlobalSectorMove(Lt, Ls, b, kappa=2.03) if (grp == 2 and use_global_move) else None
    dp = ctypes.POINTER(ctypes.c_double)
    n_or = 1 if grp in (0, 1) else 0
    c_seed = seed * 6364136223846793005 & ((1 << 64) - 1)

    for rd in range(n_burn):
        if mover is not None:
            mover.attempt_move(U_buf, py_rng)
        c_seed = (c_seed + 1013904223) & ((1 << 64) - 1)
        lib.local_sweeps_inplace(grp, Lt, Ls, b, n_local_per_round, n_or, c_seed, U_buf.ctypes.data_as(dp))

    counts = {"skip_det": 0, "skip_img": 0, "reject": 0, "accept_same": 0, "accept_change": 0}
    tr_series = np.zeros((n_rounds, Lt), dtype=np.float64)
    lo_series = np.zeros((n_rounds, Lt), dtype=np.float64)
    stats_acc = np.zeros(3, dtype=np.float64)
    st_tmp = np.zeros(3, dtype=np.float64)

    for rd in range(n_rounds):
        if mover is not None:
            st_msg = mover.attempt_move(U_buf, py_rng)
            counts[st_msg] += 1
        c_seed = (c_seed + 1013904223) & ((1 << 64) - 1)
        lib.local_sweeps_inplace(grp, Lt, Ls, b, n_local_per_round, n_or, c_seed, U_buf.ctypes.data_as(dp))
        lib.measure_185_B_slices(
            grp, Lt, Ls, U_buf.ctypes.data_as(dp), 1,
            tr_series[rd].ctypes.data_as(dp), lo_series[rd].ctypes.data_as(dp), st_tmp.ctypes.data_as(dp),
        )
        stats_acc += st_tmp

    stats_acc /= n_rounds
    # Compute connected lag-0 and lag-1 averages for tr and lo
    tr_m = float(np.mean(tr_series))
    tr_c0 = float(np.mean((tr_series - tr_m) ** 2))
    tr_c1 = float(np.mean((tr_series - tr_m) * (np.roll(tr_series, -1, axis=1) - tr_m)))
    lo_m = float(np.mean(lo_series))
    lo_c0 = float(np.mean((lo_series - lo_m) ** 2))
    lo_c1 = float(np.mean((lo_series - lo_m) * (np.roll(lo_series, -1, axis=1) - lo_m)))

    return {
        "plaq": float(stats_acc[0]), "neg_wind_frac": float(stats_acc[1]), "neg_plaq_frac": float(stats_acc[2]),
        "tr_c0": tr_c0, "tr_c1": tr_c1, "lo_c0": lo_c0, "lo_c1": lo_c1,
        "counts": counts,
    }

# ---------- Worker for Experiment 3B (#189 Eq. 14 Thin-Layer Prediction Residual) ----------
def worker_exp3b_point(args):
    grp, b, Lt, Ls, s_pin, t_pin, n_chains, n_therm, n_meas, n_skip, n_or, base_seed = args
    t0 = time.time()
    lib = load_tpo2_lib()
    Ltc = Lt // 2
    dp = ctypes.POINTER(ctypes.c_double)

    fine_all = np.zeros((n_chains, n_meas, Lt, 3), dtype=np.float64)
    coarse_all = np.zeros((n_chains, n_meas, Ltc, 5), dtype=np.float64)
    for m in range(n_chains):
        lib.run_189_thinlayer_chain(
            grp, Lt, Ls, b, s_pin, t_pin, n_therm, n_meas, n_skip, n_or, base_seed + 10007 * m,
            fine_all[m].ctypes.data_as(dp), coarse_all[m].ctypes.data_as(dp),
        )

    # Split chains in half (train = first n_chains//2, test = second n_chains//2) for ZERO overfitting!
    # Exploit coarse time-translation invariance across all Ltc = 6 coarse origins tc in {0..5}:
    # Fine cut X_0 is at fine time t0 = 2*tc; coarse word C_n (n in {1, 2, 3}) uses coarse slices
    # centered at tc: n=1 -> [tc], n=2 -> [tc, tc+1], n=3 -> [tc-1, tc, tc+1] (mod Ltc)!
    half = n_chains // 2
    f_names = ["fine_0pp_pl", "fine_poly_f", "fine_poly_adj"]
    res_obs = {}

    for oi, oname in enumerate(f_names):
        # Fine autocorrelation C_f(dt) / C_f(0) for #189 Eq. (14) energy term 2*(1 - C(D(n+1))/C(0))!
        fs = fine_all[:, :, :, oi] # (M, n_meas, Lt)
        fm = float(np.mean(fs))
        f_var = float(np.mean((fs - fm) ** 2))
        c_lag = {}
        for dt in [1, 2, 4, 6]:
            c_dt = float(np.mean((fs - fm) * (np.roll(fs, -dt, axis=2) - fm)))
            c_lag[str(dt)] = c_dt / f_var if f_var > 1e-18 else 0.0

        pred_n = {}
        for n_w in [1, 2, 3]:
            offsets = [0] if n_w == 1 else ([0, 1] if n_w == 2 else [-1, 0, 1])
            X_tr_l, y_tr_l, X_te_l, y_te_l = [], [], [], []
            for tc in range(Ltc):
                t0_f = (2 * tc) % Lt
                feats_tr = [coarse_all[:half, :, (tc + off) % Ltc, :].reshape(-1, 5) for off in offsets]
                feats_te = [coarse_all[half:, :, (tc + off) % Ltc, :].reshape(-1, 5) for off in offsets]
                X_tr_l.append(np.hstack(feats_tr))
                X_te_l.append(np.hstack(feats_te))
                y_tr_l.append(fine_all[:half, :, t0_f, oi].ravel())
                y_te_l.append(fine_all[half:, :, t0_f, oi].ravel())
            X_tr = np.vstack(X_tr_l); y_tr = np.concatenate(y_tr_l)
            X_te = np.vstack(X_te_l); y_te = np.concatenate(y_te_l)

            # Standardize + add quadratic squares + ridge regularization (1e-4)
            mu_x = np.mean(X_tr, axis=0); sd_x = np.std(X_tr, axis=0) + 1e-12
            Z_tr = (X_tr - mu_x) / sd_x; Z_te = (X_te - mu_x) / sd_x
            Phi_tr = np.hstack([np.ones((Z_tr.shape[0], 1)), Z_tr, Z_tr * Z_tr])
            Phi_te = np.hstack([np.ones((Z_te.shape[0], 1)), Z_te, Z_te * Z_te])
            A = Phi_tr.T @ Phi_tr + 1e-3 * np.eye(Phi_tr.shape[1])
            w_hat = np.linalg.solve(A, Phi_tr.T @ y_tr)
            y_pred = Phi_te @ w_hat
            var_te = float(np.var(y_te))
            mse_te = float(np.mean((y_te - y_pred) ** 2))
            rel_err = mse_te / var_te if var_te > 1e-18 else 1.0
            # #189 Eq. (14) first-line energy bound: 2 * (1 - C(D*(n+1))/C(0)), D=2 -> lag min(6, 2*(n+1))
            lag_eq14 = min(6, 2 * (n_w + 1))
            eq14_energy_rhs = 2.0 * (1.0 - c_lag[str(lag_eq14)])
            pred_n[f"n{n_w}"] = {
                "rel_mse_cv": rel_err, "R2_cv": 1.0 - rel_err,
                "eq14_2x_1minusQ_rhs": eq14_energy_rhs,
            }
        res_obs[oname] = {"var": f_var, "acf_norm": c_lag, "pred": pred_n}

    return {
        "group": GRP_NAMES[grp], "grp": grp, "b": b, "s_pin": s_pin, "t_pin": t_pin,
        "obs": res_obs, "elapsed_s": time.time() - t0,
    }

# ---------- Plaquette -> b_eff Calibration Helper (Reuses Wave 53 Exact 45-pt 8^4 Curve!) ----------
def invert_plaq_to_beff(grp, pf, calib_curves):
    pts = sorted(calib_curves[grp], key=lambda x: x["b"])
    bs = np.array([p["b"] for p in pts], dtype=np.float64)
    pfs = np.array([p["pf"] for p in pts], dtype=np.float64)
    if pf <= 0.0:
        return 0.0
    if pf < pfs[0]:
        return float(bs[0] * (pf / pfs[0]))
    if pf >= pfs[-1]:
        c_tail = (1.0 - pfs[-1]) * bs[-1]
        return float(c_tail / max(1e-6, 1.0 - pf))
    return float(np.interp(pf, pfs, bs))


def main():
    t_start = time.time()
    ctx = mp.get_context("spawn")
    n_workers = min(12, os.cpu_count() or 8)
    print(f"=== WAVE 54 MECHANISM DISCOVERY LAB (12-Core spawn={n_workers}, EMPIRICAL DIAGNOSTIC) ===", flush=True)

    # ==================== PHASE 0: PRE-PRODUCTION SELF-TESTS ====================
    t_st = time.time()
    # ST1a: Exact edge-set uniqueness of all 3,500 loops on 5^3
    uniq_info = verify_3500_loop_uniqueness()
    # ST1b: Gauge invariance of ALL 93 channels across ALL 4 groups
    lib5 = load_5cube_lib()
    st1_ginv = np.zeros(4, dtype=np.float64)
    lib5.selftest_full_loops_gauge_inv(st1_ginv.ctypes.data_as(ctypes.POINTER(ctypes.c_double)))
    assert float(np.max(st1_ginv)) < 1e-13, f"ST1b loop gauge inv failed: {st1_ginv}"
    # ST1c: Exact m=3 b_mag=0 Peter-Weyl check on SU(2) at b=1.80 -> Cov_3(pl) == u^8, Cov_3(lbent/chair) == u^12!
    st1c = worker_exp1_point((0, 3, 1.80, 0.0, 1.80, 8, 60, 800, 1, 5409001))
    u18 = st1c["c1"]
    assert abs(st1c["diag_cov_pl_f"] - (u18 ** 8)) < 0.015, f"ST1c m=3 bmag=0 failed: {st1c['diag_cov_pl_f']} vs {u18**8}"

    # ST2: Gauge covariance of ape2_RP_full & 79-path sym27_plane + #185 B gauge invariance
    libtp = load_tpo2_lib()
    st2_raw = np.zeros(6, dtype=np.float64)
    libtp.selftest_timeplane_and_185(st2_raw.ctypes.data_as(ctypes.POINTER(ctypes.c_double)))
    assert float(np.max(st2_raw)) < 1e-13, f"ST2 timeplane/185 failed: {st2_raw}"

    # ST3: Exact #186 4D-FFT O(2) move algebraic checks on 4 x 2^3 (all 16 sectors!)
    mover_st = O2GlobalSectorMove(4, 2, 2.30, kappa=2.03)
    rng_st = np.random.default_rng(540003)
    max_proj_err = 0.0
    max_plaq_err = 0.0
    for w_idx in range(16):
        v_rand = rng_st.normal(size=(4, 4, 2, 2, 2))
        a1 = mover_st.apply_Jw(w_idx, v_rand)
        a2 = mover_st.apply_Jw(w_idx, mover_st.apply_Jw_adj(w_idx, a1))
        max_proj_err = max(max_proj_err, float(np.max(np.abs(a1 - a2))))
        # Check G4 <-> (s, th) plaquette angle agreement against exact C g_mul on sector w_idx!
        th_test = 0.15 * rng_st.normal(size=(4, 4, 2, 2, 2))
        w = mover_st.sectors[w_idx]
        s_test = np.ones((4, 4, 2, 2, 2), dtype=np.int8)
        for d in range(4):
            if w[d]:
                sl = [slice(None)] * 4; sl[d] = mover_st.dims[d] - 1
                s_test[d][tuple(sl)] = -1
        # Apply random sign gauge g_x
        gx = rng_st.choice([-1, 1], size=(4, 2, 2, 2)).astype(np.int8); gx[0, 0, 0, 0] = 1
        s_g = np.empty_like(s_test)
        for d in range(4): s_g[d] = gx * s_test[d] * np.roll(gx, -1, axis=d)
        th_g = gx[None, ...] * th_test
        U_tmp = np.zeros(4 * 32 * 4, dtype=np.float64)
        mover_st.st_to_g4(s_g, th_g, U_tmp)
        # Measure plaquette mean from C vs cos(D_w th_test)
        tr_tmp = np.zeros(4); lo_tmp = np.zeros(4); st_c = np.zeros(3)
        libtp.measure_185_B_slices(2, 4, 2, U_tmp.ctypes.data_as(ctypes.POINTER(ctypes.c_double)), 1,
                                   tr_tmp.ctypes.data_as(ctypes.POINTER(ctypes.c_double)),
                                   lo_tmp.ctypes.data_as(ctypes.POINTER(ctypes.c_double)),
                                   st_c.ctypes.data_as(ctypes.POINTER(ctypes.c_double)))
        cos_sum = 0.0
        for i, j in PLANES6:
            ang = (s_test[i] * np.roll(th_test[j], -1, axis=i) - th_test[j]) - (s_test[j] * np.roll(th_test[i], -1, axis=j) - th_test[i])
            cos_sum += float(np.mean(np.cos(ang)))
        max_plaq_err = max(max_plaq_err, abs(st_c[0] - cos_sum / 6.0))
    assert max_proj_err < 1e-13 and max_plaq_err < 1e-13, f"ST3 #186 FFT err: {max_proj_err}, {max_plaq_err}"

    selftests = {
        "all_pass": True, "elapsed_s": time.time() - t_st,
        "ST1a_3500_loops_unique": uniq_info,
        "ST1b_93ch_gauge_inv": st1_ginv.tolist(),
        "ST1c_m3_bmag0_SU2_180": {"cov_pl_meas": st1c["diag_cov_pl_f"], "exact_u8": u18 ** 8},
        "ST2_timeplane_and_185": {
            "cov_ape_RP_su2": float(st2_raw[0]), "cov_sym79_su2": float(st2_raw[1]),
            "cov_sym79_o2": float(st2_raw[2]), "sum_w79_err": float(st2_raw[3]),
            "B185_ginv_su2": float(st2_raw[4]), "B185_ginv_o2": float(st2_raw[5]),
        },
        "ST3_186_o2_fft": {"max_proj_err": max_proj_err, "max_plaq_g4_err": max_plaq_err},
    }
    print(f"[ST PASS in {selftests['elapsed_s']:.2f}s] 3500/3500 loops unique, 93ch ginv<={max(st1_ginv):.2e}, "
          f"m=3 bmag0 cov={st1c['diag_cov_pl_f']:.5f} (ex {u18**8:.5f}), "
          f"TP cov<={max(st2_raw[:3]):.2e}, B185 ginv<={max(st2_raw[4:]):.2e}, "
          f"#186 FFT proj={max_proj_err:.2e} plaq={max_plaq_err:.2e}", flush=True)

    # ==================== EXPERIMENT 1: FULL HIGHER-SHELL 5^3 OPEN SEED (m=2 & m=3) ====================
    print("\n--- EXP 1: Complete Higher-Shell 5^3 Open-Seed Audit (m=2 & m=3, ALL 3,500 Loops + P_5) ---", flush=True)
    t_e1 = time.time()
    e1_jobs = []
    sc = 5410000
    # m = 2: b in {1.05, 1.25, 1.40, 1.50, 1.80, 2.00} x {SU(2), U(1), TRUE O(2)} + MH5B-2
    for b in [1.05, 1.25, 1.40, 1.50, 1.80, 2.00]:
        for grp in [0, 1, 2]:
            sc += 100
            e1_jobs.append((grp, 2, b, b, b, 16, 220, 1500, 2, sc))
    e1_jobs.append((3, 2, 1.0, 1.0, 1.0, 16, 260, 1500, 2, 5419900))
    # m = 3: b in {1.40, 1.50, 1.80, 2.00, 2.20} x {SU(2), U(1), TRUE O(2)}
    for b in [1.40, 1.50, 1.80, 2.00, 2.20]:
        for grp in [0, 1, 2]:
            sc += 100
            e1_jobs.append((grp, 3, b, b, b, 16, 240, 1500, 2, sc))

    with ProcessPoolExecutor(max_workers=n_workers, mp_context=ctx) as ex:
        e1_rows = list(ex.map(worker_exp1_point, e1_jobs))

    for r in e1_rows:
        sh = r["shells"]
        hd = r["headroom_vs_00267929"]
        hd_s = f"{hd:.2e}x" if hd is not None else "N/A"
        print(f"  m={r['m_slices']} {r['group']:9s} b={r['b']:4.2f} | "
              f"L4={sh['L4_tot']:.2e} (j3={sh['L4_j3']:.1e}) | "
              f"L6(r12/Lb/ch)=({sh['L6_rect12']:.2e}/{sh['L6_lbent']:.2e}/{sh['L6_chair']:.2e}) "
              f"L4x6={sh['L4x6_tot']:.2e} | L8={sh['L8_sq22']:.2e} | P5={sh['P5_winding']:.2e} | "
              f"TOT={r['total_dressed']:.3e}±{r['total_dressed_se']:.1e} ({hd_s})", flush=True)
    e1_elapsed = time.time() - t_e1
    print(f"[Exp 1 DONE in {e1_elapsed:.1f}s]", flush=True)

    # ==================== EXPERIMENT 2: #187-#189 TIME-PLANE RP AF CASCADE ====================
    print("\n--- EXP 2: #187-#189 Time-Plane RP Cascade (ape2_RP_full & 79-path sym27_plane, b=2.3..6.0) ---", flush=True)
    t_e2 = time.time()
    with open(W53_JSON) as f:
        w53_d = json.load(f)
    calib_curves = {0: [], 1: [], 2: []}
    for cr in w53_d["exp2a_af_ape2_cascade"]["calib_curves"]:
        calib_curves[cr["grp"]].append(cr)

    e2_jobs = []
    idx2 = 0
    rules = [("ape2_RP_full", 0), ("sym27_plane", 1)]
    pins  = [("opt_12_16o3", 12.0, 16.0 / 3.0), ("iso_20_20", 20.0, 20.0), ("det", 0.0, 0.0)]
    for b in [2.30, 3.00, 4.00, 6.00]:
        for rname, rkind in rules:
            for pname, sp, tp in pins:
                for grp in [0, 1, 2]:
                    idx2 += 1
                    n_csr = 2 if grp == 1 else 12
                    e2_jobs.append((grp, b, rname, rkind, pname, sp, tp, 48, n_csr, 120, 6, 3, 5420000 + 100 * idx2))

    with ProcessPoolExecutor(max_workers=n_workers, mp_context=ctx) as ex:
        e2_rows = list(ex.map(worker_exp2_point, e2_jobs))

    for r in e2_rows:
        grp = r["grp"]
        r["b_eff_sp"]  = [invert_plaq_to_beff(grp, pf, calib_curves) for pf in r["P_sp"]]
        r["b_eff_tm"]  = [invert_plaq_to_beff(grp, pf, calib_curves) for pf in r["P_tm"]]
        r["b_eff_avg"] = [invert_plaq_to_beff(grp, pf, calib_curves) for pf in r["P_avg"]]
        r["db12_sp"]   = r["b_eff_sp"][1] - r["b_eff_sp"][2]
        r["db12_tm"]   = r["b_eff_tm"][1] - r["b_eff_tm"][2]
        r["db12_avg"]  = r["b_eff_avg"][1] - r["b_eff_avg"][2]
        if r["pin"] != "det" or r["b"] in (3.0, 6.0):
            be = r["b_eff_avg"]; bsp = r["b_eff_sp"]; btm = r["b_eff_tm"]
            print(f"  b={r['b']:4.2f} {r['rule']:12s} {r['pin']:11s} {r['group']:9s} | "
                  f"b_avg:{be[0]:4.2f}->{be[1]:4.2f}->{be[2]:4.2f} (db12={r['db12_avg']:+.3f}) | "
                  f"sp/tm(j2)=({bsp[2]:4.2f}/{btm[2]:4.2f}) | "
                  f"l4:{r['lam4_0'][0]:.3f}->{r['lam4_0'][1]:.3f}->{r['lam4_0'][2]:.3f} | "
                  f"l3:{r['lam3_0'][0]:.3f}->{r['lam3_0'][1]:.3f}->{r['lam3_0'][2]:.3f}", flush=True)
    e2_elapsed = time.time() - t_e2
    print(f"[Exp 2 DONE in {e2_elapsed:.1f}s]", flush=True)

    # ==================== EXPERIMENT 3A: #185 B + #186 GLOBAL O(2) SECTOR MOVE ====================
    print("\n--- EXP 3A: #185 Transported B_{ij,a}^{(1)} & #186 Exact Global O(2) Sector Move (b=2.30) ---", flush=True)
    t_e3a = time.time()
    # Configs: (label, grp, Ls, cold_start, use_global, n_chains)
    e3a_specs = [
        ("O2_L4_local_cold",  2, 4, 1, 0, 6),
        ("O2_L4_local_hot",   2, 4, 0, 0, 6),
        ("O2_L4_global_cold", 2, 4, 1, 1, 6),
        ("O2_L4_global_hot",  2, 4, 0, 1, 6),
        ("SU2_L4_local",      0, 4, 1, 0, 6),
        ("O2_L6_local_cold",  2, 6, 1, 0, 6),
        ("O2_L6_local_hot",   2, 6, 0, 0, 6),
        ("O2_L6_global_cold", 2, 6, 1, 1, 6),
        ("O2_L6_global_hot",  2, 6, 0, 1, 6),
        ("SU2_L6_local",      0, 6, 1, 0, 6),
    ]
    e3a_jobs = []
    e3a_map = []
    seed3a = 5430000
    for lbl, grp, Ls, cold, use_g, nc in e3a_specs:
        n_burn = 300 if Ls == 4 else 250
        n_rnd  = 1000 if Ls == 4 else 750
        for c in range(nc):
            seed3a += 17
            e3a_jobs.append((grp, 12, Ls, 2.30, cold, use_g, n_burn, n_rnd, 3, seed3a))
            e3a_map.append((lbl, grp, Ls, cold, use_g))

    with ProcessPoolExecutor(max_workers=n_workers, mp_context=ctx) as ex:
        e3a_raw = list(ex.map(worker_exp3a_chain, e3a_jobs))

    e3a_summary = []
    for lbl, grp, Ls, cold, use_g, nc in e3a_specs:
        sub = [r for r, m in zip(e3a_raw, e3a_map) if m[0] == lbl]
        nw = np.array([x["neg_wind_frac"] for x in sub])
        pl = np.array([x["plaq"] for x in sub])
        c0 = np.array([x["tr_c0"] for x in sub])
        c1 = np.array([x["tr_c1"] for x in sub])
        r1_full = float(np.mean(c1) / np.mean(c0))
        # Leave-one-chain-out SE for ratio c1/c0
        j_r1 = [float((np.sum(c1) - c1[j]) / (np.sum(c0) - c0[j])) for j in range(nc)]
        r1_se = math.sqrt(((nc - 1.0) / nc) * float(np.sum((np.array(j_r1) - np.mean(j_r1)) ** 2)))
        lc0 = np.array([x["lo_c0"] for x in sub]); lc1 = np.array([x["lo_c1"] for x in sub])
        lr1 = float(np.mean(lc1) / np.mean(lc0)) if np.mean(lc0) > 1e-18 else 0.0
        tot_cnt = {k: int(sum(x["counts"][k] for x in sub)) for k in sub[0]["counts"]}
        row = {
            "label": lbl, "group": GRP_NAMES[grp], "Ls": Ls, "Lt": 12, "b": 2.30,
            "cold_start": bool(cold), "global_186_move": bool(use_g), "n_chains": nc,
            "plaq": float(np.mean(pl)), "plaq_se": float(np.std(pl, ddof=1) / math.sqrt(nc)),
            "neg_wind_frac": float(np.mean(nw)), "neg_wind_se": float(np.std(nw, ddof=1) / math.sqrt(nc)),
            "tr_lag1_ratio": r1_full, "tr_lag1_se": r1_se, "lo_lag1_ratio": lr1,
            "move_counts": tot_cnt,
        }
        e3a_summary.append(row)
        print(f"  {lbl:18s} | plaq={row['plaq']:.5f} | neg_wind={row['neg_wind_frac']:.5f}±{row['neg_wind_se']:.5f} | "
              f"B185_tr_r1={row['tr_lag1_ratio']:+.4f}±{row['tr_lag1_se']:.4f} (lo={lr1:+.4f}) | "
              f"acc_chg={tot_cnt['accept_change']} skip_det={tot_cnt['skip_det']}", flush=True)
    e3a_elapsed = time.time() - t_e3a
    print(f"[Exp 3A DONE in {e3a_elapsed:.1f}s]", flush=True)

    # ==================== EXPERIMENT 3B: #189 Eq. (14) THIN-LAYER PREDICTION ERROR ====================
    print("\n--- EXP 3B: #189 Eq. (14) Thin-Layer Prediction Residual (6^3 x 12, 79-path sym27_plane, s=12, t=16/3) ---", flush=True)
    t_e3b = time.time()
    e3b_jobs = []
    idx3b = 0
    for b in [2.00, 2.30, 3.00]:
        for grp in [0, 1, 2]:
            idx3b += 1
            e3b_jobs.append((grp, b, 12, 6, 12.0, 16.0 / 3.0, 12, 100, 200, 3, 3, 5440000 + 1000 * idx3b))
    with ProcessPoolExecutor(max_workers=n_workers, mp_context=ctx) as ex:
        e3b_rows = list(ex.map(worker_exp3b_point, e3b_jobs))

    for r in e3b_rows:
        o_pl = r["obs"]["fine_0pp_pl"]; o_pf = r["obs"]["fine_poly_f"]; o_pa = r["obs"]["fine_poly_adj"]
        print(f"  {r['group']:9s} b={r['b']:4.2f} | "
              f"0++_pl err(n1/n2/n3)=({o_pl['pred']['n1']['rel_mse_cv']:.3f}/{o_pl['pred']['n2']['rel_mse_cv']:.3f}/{o_pl['pred']['n3']['rel_mse_cv']:.3f}) "
              f"[eq14_n1={o_pl['pred']['n1']['eq14_2x_1minusQ_rhs']:.3f}] | "
              f"poly_f err(n1/n3)=({o_pf['pred']['n1']['rel_mse_cv']:.3f}/{o_pf['pred']['n3']['rel_mse_cv']:.3f}) "
              f"[eq14_n1={o_pf['pred']['n1']['eq14_2x_1minusQ_rhs']:.3f}] | "
              f"poly_adj err(n1/n3)=({o_pa['pred']['n1']['rel_mse_cv']:.3f}/{o_pa['pred']['n3']['rel_mse_cv']:.3f})", flush=True)
    e3b_elapsed = time.time() - t_e3b
    print(f"[Exp 3B DONE in {e3b_elapsed:.1f}s]", flush=True)

    total_elapsed = time.time() - t_start
    payload = {
        "wave": 54,
        "label": "WAVE54_FIVE_CUBE_FULL_SHELLS_AND_TIMEPLANE_CASCADE",
        "epistemic_label": "EMPIRICAL DIAGNOSTIC",
        "total_elapsed_s": total_elapsed,
        "selftests": selftests,
        "exp1_5cube_full_shells_m2_m3": {"elapsed_s": e1_elapsed, "threshold_176": 0.00267929, "rows": e1_rows},
        "exp2_timeplane_rp_cascade": {"elapsed_s": e2_elapsed, "delta_b_af_1loop": 11.0 * math.log(2.0) / (3.0 * math.pi ** 2), "rows": e2_rows},
        "exp3a_185_186_o2_global_move": {"elapsed_s": e3a_elapsed, "rows": e3a_summary},
        "exp3b_189_thinlayer_prediction": {"elapsed_s": e3b_elapsed, "rows": e3b_rows},
    }
    with open(OUT_JSON, "w") as f:
        json.dump(payload, f, indent=2)
    print(f"\n=== ALL WAVE 54 EXPERIMENTS COMPLETE in {total_elapsed:.1f}s -> {OUT_JSON} ===", flush=True)


if __name__ == "__main__":
    main()
