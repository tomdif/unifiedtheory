#!/usr/bin/env python3
"""
wave48_seam_block_laplacian_and_midpoint_depth.py

Wave 48 Part 2 — 12-Core Pillar-4 Empirical Diagnostic Lab:
  Exp A: Direct Test of OpenAI #112/#113/#114 Block-Laplacian Spectral Marking,
         Subcritical Coarse-Block Percolation, & Normalized Inverse Spectral Moments
         on 8x6^3 and 8x8^3 (b = 2.30 [hom & g=0.94], 3.00, 4.00) across
         SU(2), KT-1 U(1), and KT-2 TRUE O(2).
  Exp B: Extended #107/#108 Midpoint-Cut Arc Depth Lab (R = 0, 1, 2, 3, 4)
         on 10x4^3 (L=5, h=2) and 18x4^3 (L=9, h=4) at b = 2.30 across
         SU(2), KT-1 U(1), and KT-2 TRUE O(2):
         - Exact zero-bias K=4 replica slab-restricted semigroup I_{B_R}(2T) (#107 Eq. 4)
         - Exact nested first-order explicit local-loop trials Loc_R0 .. Loc_R4 (#107 Eq. 1)
         - Direct empirical exponential depth-decay rate m_depth on SU(2) vs U(1)/O(2) plateau.

STRICT EPISTEMIC LABEL: EMPIRICAL DIAGNOSTIC (finite-volume 4D lattice MC).
Strictly confined to /Users/thomasdifiore/unifiedtheory/mass_gap_swarm_20261221/route_f_formal_comp/.
"""

import os
os.environ["OMP_NUM_THREADS"] = "1"
os.environ["OPENBLAS_NUM_THREADS"] = "1"
os.environ["MKL_NUM_THREADS"] = "1"
os.environ["VECLIB_MAXIMUM_THREADS"] = "1"

import ctypes
import json
import math
import time
from concurrent.futures import ProcessPoolExecutor
import numpy as np
from scipy.linalg import eigvalsh

DIR = os.path.dirname(os.path.abspath(__file__))
SO_A = os.path.join(DIR, "_wave48_block_laplacian_kernel.so")
SO_B = os.path.join(DIR, "_wave48_midpoint_depth_kernel.so")
OUT_JSON = os.path.join(DIR, "wave48_seam_block_laplacian_and_midpoint_depth_results.json")

GROUPS = [(0, "SU(2)"), (1, "U(1)"), (2, "TRUE_O(2)")]
EPS_GRID = [0.05, 0.10, 0.15, 0.25, 0.40, 0.60, 0.80, 1.00]
IDOS_GRID = [0.05, 0.10, 0.25, 0.50, 1.00]
S_GRID = [0.000, 0.114, 0.234, 0.410, 0.650, 1.000]
T_GRID = [1.0, 3.0, 6.0, 12.0, 20.0]  # 2T = [2, 6, 12, 24, 40]
K_REP = 4
N_BASIS = 24
ROW_DIM = 50


def load_lib_a():
    lib = ctypes.CDLL(SO_A)
    c_dp = ctypes.POINTER(ctypes.c_double)
    c_ip = ctypes.POINTER(ctypes.c_int)
    lib.run_4d_mc_init.argtypes = [
        c_dp, ctypes.c_int, ctypes.c_int, ctypes.c_int,
        ctypes.c_double, ctypes.c_double, ctypes.c_int, ctypes.c_uint64, c_dp,
    ]
    lib.run_4d_mc_step.argtypes = [
        c_dp, ctypes.c_int, ctypes.c_int, ctypes.c_int,
        ctypes.c_double, ctypes.c_double, ctypes.c_int, ctypes.c_uint64,
    ]
    lib.extract_seam_laplacian.argtypes = [
        c_dp, ctypes.c_int, ctypes.c_int, ctypes.c_int, ctypes.c_double,
        c_dp, c_dp, c_ip,
    ]
    lib.extract_seam_laplacian.restype = ctypes.c_int
    lib.extract_neumann_blocks.argtypes = [
        c_dp, ctypes.c_int, ctypes.c_int, ctypes.c_int, c_dp,
    ]
    lib.apply_random_gauge_4d.argtypes = [
        c_dp, ctypes.c_int, ctypes.c_int, ctypes.c_int, ctypes.c_uint64,
    ]
    return lib


def load_lib_b():
    lib = ctypes.CDLL(SO_B)
    c_dp = ctypes.POINTER(ctypes.c_double)
    c_ip = ctypes.POINTER(ctypes.c_int)
    lib.run_midpoint_depth_chain.argtypes = [
        ctypes.c_int, ctypes.c_int, ctypes.c_int, ctypes.c_double, ctypes.c_double,
        ctypes.c_int, ctypes.c_int, ctypes.c_int, ctypes.c_int,
        ctypes.c_int, c_dp, ctypes.c_uint64,
        c_dp, c_dp, c_dp,
    ]
    lib.run_wave48_st2.argtypes = [
        ctypes.c_int, ctypes.c_int, ctypes.c_int, ctypes.c_double, ctypes.c_double,
        ctypes.c_int, ctypes.c_int, ctypes.c_uint64,
        c_dp, c_dp, c_dp, c_ip,
    ]
    return lib


# ==============================================================================
# 3D Periodic Block-Torus Percolation & Wrapping Analysis
# ==============================================================================
def analyze_block_percolation(bad_3d):
    """Given boolean array bad_3d of shape (k, k, k) on periodic T_k^3:
    returns (p_bad, max_cluster_frac, wraps_int [0 or 1])."""
    k = bad_3d.shape[0]
    n_tot = k * k * k
    n_bad = int(bad_3d.sum())
    if n_bad == 0:
        return 0.0, 0.0, 0
    visited = np.zeros((k, k, k), dtype=bool)
    max_sz = 0
    wraps = 0
    dirs = [(1, 0, 0), (-1, 0, 0), (0, 1, 0), (0, -1, 0), (0, 0, 1), (0, 0, -1)]
    for x0 in range(k):
        for y0 in range(k):
            for z0 in range(k):
                if not bad_3d[x0, y0, z0] or visited[x0, y0, z0]:
                    continue
                visited[x0, y0, z0] = True
                # Track unwrapped displacement for exact periodic wrapping test!
                disp = {(x0, y0, z0): (0, 0, 0)}
                queue = [(x0, y0, z0)]
                head = 0
                while head < len(queue):
                    cx, cy, cz = queue[head]
                    head += 1
                    dx0, dy0, dz0 = disp[(cx, cy, cz)]
                    for ox, oy, oz in dirs:
                        nx = (cx + ox) % k
                        ny = (cy + oy) % k
                        nz = (cz + oz) % k
                        if not bad_3d[nx, ny, nz]:
                            continue
                        nd = (dx0 + ox, dy0 + oy, dz0 + oz)
                        if not visited[nx, ny, nz]:
                            visited[nx, ny, nz] = True
                            disp[(nx, ny, nz)] = nd
                            queue.append((nx, ny, nz))
                        else:
                            if disp[(nx, ny, nz)] != nd:
                                wraps = 1
                if len(queue) > max_sz:
                    max_sz = len(queue)
    return n_bad / float(n_tot), max_sz / float(n_tot), wraps


# ==============================================================================
# Mandatory Self-Tests ST1 (Exp A) and ST2 (Exp B)
# ==============================================================================
def run_selftests():
    t0 = time.time()
    lib_a = load_lib_a()
    lib_b = load_lib_b()
    st = {"ST1_block_laplacian": {}, "ST2_midpoint_depth": {}, "ALL_PASS": True}

    # --- ST1: 4x4^3 across SU(2), U(1), TRUE O(2) ---
    Nt, Ls = 4, 4
    V = Ls ** 3
    Nsites = Nt * V
    for grp, gname in GROUPS:
        d = 2 if grp == 1 else 4
        n_link_doubles = (1 if grp == 1 else 4) * Nsites * 4
        U = np.zeros(n_link_doubles, dtype=np.float64)
        stats = np.zeros(3, dtype=np.float64)
        O = np.zeros(V * 3 * d * d, dtype=np.float64)
        H = np.zeros((V * d, V * d), dtype=np.float64)
        marked = np.zeros(V, dtype=np.int32)

        # 1a. Flat identity check
        if grp == 0:
            U.reshape(-1, 4)[:, 0] = 1.0
        elif grp == 2:
            U.reshape(-1, 4)[:, 0] = 1.0
            U.reshape(-1, 4)[:, 3] = 1.0
        nm_flat = lib_a.extract_seam_laplacian(
            U.ctypes.data_as(ctypes.POINTER(ctypes.c_double)),
            Nt, Ls, grp, 0.30,
            O.ctypes.data_as(ctypes.POINTER(ctypes.c_double)),
            H.ctypes.data_as(ctypes.POINTER(ctypes.c_double)),
            marked.ctypes.data_as(ctypes.POINTER(ctypes.c_int)),
        )
        ev_flat = eigvalsh(H)
        flat_zero_err = float(np.max(np.abs(ev_flat[:d])))
        assert nm_flat == V and flat_zero_err < 1e-13, (gname, nm_flat, flat_zero_err)

        # 1b. Thermalized config + exact orthogonality + 4D gauge invariance + Neumann bracketing
        lib_a.run_4d_mc_init(
            U.ctypes.data_as(ctypes.POINTER(ctypes.c_double)),
            Nt, Ls, grp, 2.30, 2.30, 60, 1000 + grp,
            stats.ctypes.data_as(ctypes.POINTER(ctypes.c_double)),
        )
        nm0 = lib_a.extract_seam_laplacian(
            U.ctypes.data_as(ctypes.POINTER(ctypes.c_double)),
            Nt, Ls, grp, 0.30,
            O.ctypes.data_as(ctypes.POINTER(ctypes.c_double)),
            H.ctypes.data_as(ctypes.POINTER(ctypes.c_double)),
            marked.ctypes.data_as(ctypes.POINTER(ctypes.c_int)),
        )
        # Orthogonality O^T O = I_d
        Om = O.reshape(V * 3, d, d)
        ortho_err = float(np.max(np.abs(np.einsum("nji,njk->nik", Om, Om) - np.eye(d)[None, :, :])))
        sym_err = float(np.max(np.abs(H - H.T)))
        ev0 = eigvalsh(H)

        # Neumann blocks k = 2 (8 blocks of 2^3)
        k = 2
        Lb = Ls // k
        Nb = (Lb ** 3) * d
        Hb = np.zeros((k ** 3, Nb, Nb), dtype=np.float64)
        lib_a.extract_neumann_blocks(
            O.ctypes.data_as(ctypes.POINTER(ctypes.c_double)), Ls, d, k,
            Hb.ctypes.data_as(ctypes.POINTER(ctypes.c_double)),
        )
        blk_mins0 = np.array([eigvalsh(Hb[bi])[0] for bi in range(k ** 3)])
        neumann_gap = float(ev0[0] - np.min(blk_mins0))

        # Apply random 4D gauge transform and re-extract
        Ug = U.copy()
        lib_a.apply_random_gauge_4d(
            Ug.ctypes.data_as(ctypes.POINTER(ctypes.c_double)), Nt, Ls, grp, 2000 + grp
        )
        Og = np.zeros_like(O)
        Hg = np.zeros_like(H)
        marked_g = np.zeros_like(marked)
        nm1 = lib_a.extract_seam_laplacian(
            Ug.ctypes.data_as(ctypes.POINTER(ctypes.c_double)),
            Nt, Ls, grp, 0.30,
            Og.ctypes.data_as(ctypes.POINTER(ctypes.c_double)),
            Hg.ctypes.data_as(ctypes.POINTER(ctypes.c_double)),
            marked_g.ctypes.data_as(ctypes.POINTER(ctypes.c_int)),
        )
        ev1 = eigvalsh(Hg)
        Hbg = np.zeros_like(Hb)
        lib_a.extract_neumann_blocks(
            Og.ctypes.data_as(ctypes.POINTER(ctypes.c_double)), Ls, d, k,
            Hbg.ctypes.data_as(ctypes.POINTER(ctypes.c_double)),
        )
        blk_mins1 = np.array([eigvalsh(Hbg[bi])[0] for bi in range(k ** 3)])

        spec_ginv = float(np.max(np.abs(ev0 - ev1)))
        blk_ginv = float(np.max(np.abs(blk_mins0 - blk_mins1)))
        mark_diff = int(np.sum(np.abs(marked - marked_g)))

        assert ortho_err < 1e-13 and sym_err < 1e-14
        assert spec_ginv < 1e-11 and blk_ginv < 1e-11 and mark_diff == 0 and nm0 == nm1
        assert neumann_gap >= -1e-11
        st["ST1_block_laplacian"][gname] = {
            "flat_zero_err": flat_zero_err,
            "ortho_err": ortho_err,
            "sym_err": sym_err,
            "spec_4d_ginv_err": spec_ginv,
            "blk_4d_ginv_err": blk_ginv,
            "mark_4d_ginv_diff": mark_diff,
            "neumann_bracket_gap": neumann_gap,
        }

    # --- ST2: 10x4^3 (h=2) & 18x4^3 (h=4) across SU(2), U(1), TRUE O(2) ---
    for Nt, Ls, exp_slabs in [
        (10, 4, [128, 1152, 2176, 0, 0]),
        (18, 4, [128, 1152, 2176, 3200, 4224]),
    ]:
        for grp, gname in GROUPS:
            row0 = np.zeros(ROW_DIM, dtype=np.float64)
            row1 = np.zeros(ROW_DIM, dtype=np.float64)
            r0_mc = np.zeros(N_BASIS, dtype=np.float64)
            slabs = np.zeros(5, dtype=np.int32)
            lib_b.run_wave48_st2(
                Nt, Ls, grp, 2.30, 0.41, 30, 1200, 3000 + Nt * 10 + grp,
                row0.ctypes.data_as(ctypes.POINTER(ctypes.c_double)),
                row1.ctypes.data_as(ctypes.POINTER(ctypes.c_double)),
                r0_mc.ctypes.data_as(ctypes.POINTER(ctypes.c_double)),
                slabs.ctypes.data_as(ctypes.POINTER(ctypes.c_int)),
            )
            assert list(slabs) == exp_slabs, (Nt, gname, list(slabs), exp_slabs)
            denom = np.maximum(1.0, np.abs(row0))
            ginv_rel = float(np.max(np.abs(row0 - row1) / denom))
            r0_ex = row0[2:2 + N_BASIS]
            act = np.abs(r0_ex) > 1e-12
            corr = float(np.corrcoef(r0_ex[act], r0_mc[act])[0, 1])
            assert ginv_rel < 1e-12 and corr > 0.999, (Nt, gname, ginv_rel, corr)
            st["ST2_midpoint_depth"][f"{Nt}x{Ls}^3_{gname}"] = {
                "slab_counts": [int(x) for x in slabs],
                "ginv_max_rel": ginv_rel,
                "R0_vs_mc1200_corr": corr,
                "active_basis_fns": int(np.sum(act)),
            }

    st["elapsed_s"] = round(time.time() - t0, 3)
    return st


# ==============================================================================
# Exp A Worker: One Independent Markov Chain -> n_meas_per_chain Spectral Samples
# ==============================================================================
def worker_exp_a(args):
    Nt, Ls, grp, b, g_seam, k_list, delta, n_therm, n_meas, n_skip, seed = args
    lib = load_lib_a()
    V = Ls ** 3
    Nsites = Nt * V
    d = 2 if grp == 1 else 4
    n_dof = V * d
    n_link_doubles = (1 if grp == 1 else 4) * Nsites * 4

    U = np.zeros(n_link_doubles, dtype=np.float64)
    stats = np.zeros(3, dtype=np.float64)
    O = np.zeros(V * 3 * d * d, dtype=np.float64)
    H = np.zeros((n_dof, n_dof), dtype=np.float64)
    marked = np.zeros(V, dtype=np.int32)

    lib.run_4d_mc_init(
        U.ctypes.data_as(ctypes.POINTER(ctypes.c_double)),
        Nt, Ls, grp, b, g_seam, n_therm, seed,
        stats.ctypes.data_as(ctypes.POINTER(ctypes.c_double)),
    )

    recs = []
    for im in range(n_meas):
        if im > 0:
            lib.run_4d_mc_step(
                U.ctypes.data_as(ctypes.POINTER(ctypes.c_double)),
                Nt, Ls, grp, b, g_seam, n_skip, seed + 1000003 * im,
            )
        n_marked = lib.extract_seam_laplacian(
            U.ctypes.data_as(ctypes.POINTER(ctypes.c_double)),
            Nt, Ls, grp, delta,
            O.ctypes.data_as(ctypes.POINTER(ctypes.c_double)),
            H.ctypes.data_as(ctypes.POINTER(ctypes.c_double)),
            marked.ctypes.data_as(ctypes.POINTER(ctypes.c_int)),
        )
        ev = eigvalsh(H)
        lam_min = float(ev[0])
        lam_max = float(ev[-1])
        # Guard against exact numerical zero modes (if any)
        ev_pos = np.maximum(ev, 1e-12)
        m_neg1 = float(np.mean(1.0 / ev_pos))
        m_neg2 = float(np.mean(1.0 / (ev_pos ** 2)))
        idos = [float(np.mean(ev <= E)) for E in IDOS_GRID]

        # Dirichlet-restricted H_Omega on unmarked sites (marked == 0)
        unmarked_sites = np.where(marked == 0)[0]
        frac_unmarked = float(len(unmarked_sites)) / float(V)
        if len(unmarked_sites) > 0:
            idx = np.concatenate([np.arange(s * d, (s + 1) * d) for s in unmarked_sites])
            H_om = H[np.ix_(idx, idx)]
            ev_om = eigvalsh(H_om)
            om_lam_min = float(ev_om[0])
            ev_om_pos = np.maximum(ev_om, 1e-12)
            om_m1 = float(np.mean(1.0 / ev_om_pos))
            om_m2 = float(np.mean(1.0 / (ev_om_pos ** 2)))
        else:
            om_lam_min = float("nan")
            om_m1 = float("nan")
            om_m2 = float("nan")

        # Coarse-block Neumann spectral marking for each k in k_list
        blk_info = {}
        for k in k_list:
            Lb = Ls // k
            Nb = (Lb ** 3) * d
            Hb = np.zeros((k ** 3, Nb, Nb), dtype=np.float64)
            lib.extract_neumann_blocks(
                O.ctypes.data_as(ctypes.POINTER(ctypes.c_double)), Ls, d, k,
                Hb.ctypes.data_as(ctypes.POINTER(ctypes.c_double)),
            )
            bmins = np.array([eigvalsh(Hb[bi])[0] for bi in range(k ** 3)], dtype=np.float64)
            bracket_gap = float(lam_min - np.min(bmins))
            assert bracket_gap >= -1e-10, (Ls, grp, k, bracket_gap)
            b3d = bmins.reshape(k, k, k)
            perc = {}
            for eps in EPS_GRID:
                p_bad, smax_frac, wraps = analyze_block_percolation(b3d < eps)
                perc[f"{eps:.2f}"] = [p_bad, smax_frac, float(wraps)]
            blk_info[str(k)] = {
                "bmins": bmins.tolist(),
                "bracket_gap": bracket_gap,
                "perc": perc,
            }

        recs.append({
            "lam_min": lam_min,
            "lam_max": lam_max,
            "M_neg1": m_neg1,
            "M_neg2": m_neg2,
            "idos": idos,
            "frac_unmarked": frac_unmarked,
            "om_lam_min": om_lam_min,
            "om_M_neg1": om_m1,
            "om_M_neg2": om_m2,
            "blk": blk_info,
        })

    return {
        "bulk_plaq": float(stats[0]),
        "seam_plaq": float(stats[1]),
        "o2_neg_det_frac": float(stats[2]),
        "recs": recs,
    }


def mean_se(arr):
    a = np.asarray(arr, dtype=np.float64)
    a = a[np.isfinite(a)]
    if len(a) == 0:
        return None, None
    m = float(np.mean(a))
    se = float(np.std(a, ddof=1) / math.sqrt(len(a))) if len(a) > 1 else 0.0
    return m, se


def run_exp_a(pool):
    t0 = time.time()
    n_chains = 12
    n_meas_per_chain = 3  # 36 thermalized configs per point!
    n_therm = 250
    n_skip = 30
    delta = 0.30

    specs = [
        (8, 6, 2.30, 2.30, [2, 3]),
        (8, 6, 2.30, 0.94, [2, 3]),
        (8, 6, 3.00, 3.00, [2, 3]),
        (8, 6, 4.00, 4.00, [2, 3]),
        (8, 8, 2.30, 2.30, [2, 4]),
        (8, 8, 2.30, 0.94, [2, 4]),
        (8, 8, 3.00, 3.00, [2, 4]),
    ]

    rows = []
    for si, (Nt, Ls, b, g_seam, k_list) in enumerate(specs):
        for grp, gname in GROUPS:
            tp = time.time()
            tasks = [
                (Nt, Ls, grp, b, g_seam, k_list, delta, n_therm, n_meas_per_chain, n_skip,
                 480000 + si * 10000 + grp * 1000 + cid * 17)
                for cid in range(n_chains)
            ]
            ch_res = list(pool.map(worker_exp_a, tasks))

            # Chain-level averages for exact independent-chain SEs
            c_lam_min = [np.mean([r["lam_min"] for r in c["recs"]]) for c in ch_res]
            c_lam_max = [np.mean([r["lam_max"] for r in c["recs"]]) for c in ch_res]
            c_M1 = [np.mean([r["M_neg1"] for r in c["recs"]]) for c in ch_res]
            c_M2 = [np.mean([r["M_neg2"] for r in c["recs"]]) for c in ch_res]
            c_unm = [np.mean([r["frac_unmarked"] for r in c["recs"]]) for c in ch_res]

            c_om_lam = [np.nanmean([r["om_lam_min"] for r in c["recs"]])
                        for c in ch_res if any(np.isfinite(r["om_lam_min"]) for r in c["recs"])]
            c_om_M1 = [np.nanmean([r["om_M_neg1"] for r in c["recs"]])
                       for c in ch_res if any(np.isfinite(r["om_M_neg1"]) for r in c["recs"])]
            c_om_M2 = [np.nanmean([r["om_M_neg2"] for r in c["recs"]])
                       for c in ch_res if any(np.isfinite(r["om_M_neg2"]) for r in c["recs"])]

            idos_out = {}
            for ie, E in enumerate(IDOS_GRID):
                c_id = [np.mean([r["idos"][ie] for r in c["recs"]]) for c in ch_res]
                m, se = mean_se(c_id)
                idos_out[f"{E:.2f}"] = {"mean": m, "se": se}

            blocks_out = {}
            for k in k_list:
                ks = str(k)
                all_bmins = np.concatenate([
                    np.asarray(r["blk"][ks]["bmins"]) for c in ch_res for r in c["recs"]
                ])
                c_bmean = [np.mean([np.mean(r["blk"][ks]["bmins"]) for r in c["recs"]]) for c in ch_res]
                c_bmin = [np.mean([np.min(r["blk"][ks]["bmins"]) for r in c["recs"]]) for c in ch_res]
                bm_m, bm_se = mean_se(c_bmean)
                bmin_m, bmin_se = mean_se(c_bmin)
                perc_out = {}
                for eps in EPS_GRID:
                    ek = f"{eps:.2f}"
                    c_pb = [np.mean([r["blk"][ks]["perc"][ek][0] for r in c["recs"]]) for c in ch_res]
                    c_sm = [np.mean([r["blk"][ks]["perc"][ek][1] for r in c["recs"]]) for c in ch_res]
                    c_wr = [np.mean([r["blk"][ks]["perc"][ek][2] for r in c["recs"]]) for c in ch_res]
                    pb_m, pb_se = mean_se(c_pb)
                    sm_m, sm_se = mean_se(c_sm)
                    wr_m, wr_se = mean_se(c_wr)
                    perc_out[ek] = {
                        "p_bad": pb_m, "p_bad_se": pb_se,
                        "smax_frac": sm_m, "smax_frac_se": sm_se,
                        "p_wrap": wr_m, "p_wrap_se": wr_se,
                    }
                blocks_out[ks] = {
                    "k": k, "Lb": Ls // k, "n_blocks": k ** 3,
                    "lam_blk_mean": bm_m, "lam_blk_mean_se": bm_se,
                    "lam_blk_min_mean": bmin_m, "lam_blk_min_se": bmin_se,
                    "lam_blk_quantiles": {
                        "min": float(np.min(all_bmins)),
                        "q05": float(np.quantile(all_bmins, 0.05)),
                        "q10": float(np.quantile(all_bmins, 0.10)),
                        "q50": float(np.quantile(all_bmins, 0.50)),
                        "q90": float(np.quantile(all_bmins, 0.90)),
                    },
                    "min_bracket_gap": float(min(r["blk"][ks]["bracket_gap"]
                                                 for c in ch_res for r in c["recs"])),
                    "percolation": perc_out,
                }

            lm_m, lm_se = mean_se(c_lam_min)
            lx_m, lx_se = mean_se(c_lam_max)
            m1_m, m1_se = mean_se(c_M1)
            m2_m, m2_se = mean_se(c_M2)
            un_m, un_se = mean_se(c_unm)
            oml_m, oml_se = mean_se(c_om_lam)
            om1_m, om1_se = mean_se(c_om_M1)
            om2_m, om2_se = mean_se(c_om_M2)

            row = {
                "lattice": f"{Nt}x{Ls}^3", "Nt": Nt, "Ls": Ls,
                "b": b, "g_seam": g_seam, "group": gname, "grp_id": grp,
                "n_chains": n_chains, "n_configs": n_chains * n_meas_per_chain,
                "bulk_plaq": float(np.mean([c["bulk_plaq"] for c in ch_res])),
                "seam_plaq": float(np.mean([c["seam_plaq"] for c in ch_res])),
                "o2_neg_det_frac": float(np.mean([c["o2_neg_det_frac"] for c in ch_res])),
                "lam_min": lm_m, "lam_min_se": lm_se,
                "lam_max": lx_m, "lam_max_se": lx_se,
                "M_neg1": m1_m, "M_neg1_se": m1_se,
                "M_neg2": m2_m, "M_neg2_se": m2_se,
                "idos": idos_out,
                "delta_12plaq": delta,
                "frac_unmarked": un_m, "frac_unmarked_se": un_se,
                "om_lam_min": oml_m, "om_lam_min_se": oml_se,
                "om_M_neg1": om1_m, "om_M_neg1_se": om1_se,
                "om_M_neg2": om2_m, "om_M_neg2_se": om2_se,
                "blocks": blocks_out,
                "elapsed_s": round(time.time() - tp, 2),
            }
            rows.append(row)
            k_hi = str(k_list[-1])
            bhi = blocks_out[k_hi]
            p025 = bhi["percolation"]["0.25"]
            p060 = bhi["percolation"]["0.60"]
            print(
                f"[Exp A] {row['lattice']} b={b:.2f} g={g_seam:.2f} {gname:9s} | "
                f"lam_min={lm_m:.4f}±{lm_se:.4f} M-1={m1_m:.4f} M-2={m2_m:.4f} | "
                f"unm={un_m:.3f} | k={k_hi}(Lb={Ls//int(k_hi)}): med={bhi['lam_blk_quantiles']['q50']:.3f} "
                f"pbad(.25/.60)={p025['p_bad']:.3f}/{p060['p_bad']:.3f} "
                f"wrap(.25/.60)={p025['p_wrap']:.2f}/{p060['p_wrap']:.2f} ({row['elapsed_s']:.1f}s)",
                flush=True,
            )

    return {
        "elapsed_s": round(time.time() - t0, 2),
        "n_chains": n_chains,
        "n_meas_per_chain": n_meas_per_chain,
        "eps_grid": EPS_GRID,
        "idos_grid": IDOS_GRID,
        "rows": rows,
    }


# ==============================================================================
# Exp B Worker: Extended #107/#108 Midpoint-Cut Arc Depth R = 0..h
# ==============================================================================
def worker_exp_b(args):
    Nt, Ls, grp, b, s, n_therm, n_meas, n_skip, n_or, n_rep, seed = args
    lib = load_lib_b()
    L = Nt // 2
    h = (L - 1) // 2
    n_depths = h + 1
    rows = np.zeros((n_meas, ROW_DIM), dtype=np.float64)
    slab_rep = np.zeros((n_rep, n_depths, K_REP, len(T_GRID)), dtype=np.float64)
    aux = np.zeros(2, dtype=np.float64)
    t_arr = np.asarray(T_GRID, dtype=np.float64)

    lib.run_midpoint_depth_chain(
        Nt, Ls, grp, b, s, n_therm, n_meas, n_skip, n_or,
        n_rep, t_arr.ctypes.data_as(ctypes.POINTER(ctypes.c_double)),
        seed,
        rows.ctypes.data_as(ctypes.POINTER(ctypes.c_double)),
        slab_rep.ctypes.data_as(ctypes.POINTER(ctypes.c_double)),
        aux.ctypes.data_as(ctypes.POINTER(ctypes.c_double)),
    )
    return {
        "rows": rows,
        "slab_rep": slab_rep,
        "bulk_plaq": float(aux[0]),
        "seam_plaq": float(aux[1]),
    }


def depth_subspace_indices(h):
    """Return nested explicit local-loop basis index lists for R = 0..h."""
    subs = {
        "Loc_R0": [0],
        "Loc_R1": list(range(0, 8)) + list(range(20, 24)),
        "Loc_R2": list(range(0, 12)) + list(range(20, 24)),
    }
    if h >= 3:
        subs["Loc_R3"] = list(range(0, 16)) + list(range(20, 24))
    if h >= 4:
        subs["Loc_R4"] = list(range(0, 24))
    return subs


def fit_cv_midpoint_subspace(H0_ch, H1_ch, R0_ch, R1_ch, idx):
    """Leave-one-chain-out CV fit enforcing #107 symmetry (same coeff vector on Arc 0 and Arc 1),
    AND verifies #107 Eq. (1) ||X - R0 - R1||^2 = 4 C_s + ||(F - R0) - (G - R1)||^2 to machine precision!"""
    n_ch = len(H0_ch)
    k = len(idx)
    I_ch = np.zeros(n_ch, dtype=np.float64)
    worst_eq1 = 0.0

    # Pre-stack per chain
    X_list = [H0_ch[c] + H1_ch[c] for c in range(n_ch)]
    Rsum_list = [R0_ch[c][:, idx] + R1_ch[c][:, idx] for c in range(n_ch)]
    R0_list = [R0_ch[c][:, idx] for c in range(n_ch)]
    R1_list = [R1_ch[c][:, idx] for c in range(n_ch)]

    for c in range(n_ch):
        # Train on all chains != c
        Xt = np.concatenate([X_list[j] for j in range(n_ch) if j != c])
        Rt = np.concatenate([Rsum_list[j] for j in range(n_ch) if j != c], axis=0)
        Xt_c = Xt - np.mean(Xt)
        Rt_c = Rt - np.mean(Rt, axis=0)
        Gmat = Rt_c.T @ Rt_c + 1e-10 * np.eye(k)
        rhs = Rt_c.T @ Xt_c
        coef = np.linalg.solve(Gmat, rhs)

        # Evaluate on held-out chain c
        F = H0_ch[c] - np.mean(H0_ch[c])
        G = H1_ch[c] - np.mean(H1_ch[c])
        r0 = (R0_list[c] @ coef) - np.mean(R0_list[c] @ coef)
        r1 = (R1_list[c] @ coef) - np.mean(R1_list[c] @ coef)
        X = F + G
        lhs = float(np.mean((X - r0 - r1) ** 2))
        Cs_eff = float(np.mean((F - r0) * (G - r1)))
        rhs_eq1 = 4.0 * Cs_eff + float(np.mean(((F - r0) - (G - r1)) ** 2))
        err = abs(lhs - rhs_eq1) / max(1.0, abs(lhs))
        if err > worst_eq1:
            worst_eq1 = err
        I_ch[c] = lhs

    return I_ch, worst_eq1


def unbiased_slab_ib(slab_ch_list, R, ig):
    """Exact ZERO-BIAS U-statistic estimator of I_{B_R}(2T) = <X, e^{-2T H_{B_R}} X>_s
    from n_ch independent chains, each with (n_rep, n_depths, K_REP, N_TGRID) array.
    Returns (estimate, jackknife_se, per_chain_loo_contributions)."""
    n_ch = len(slab_ch_list)
    # Per chain: mean over (m, a<b) of Y_{m,a}*Y_{m,b}, AND chain mean bar_Y_c
    prod_c = np.zeros(n_ch, dtype=np.float64)
    mean_c = np.zeros(n_ch, dtype=np.float64)
    for c in range(n_ch):
        Y = slab_ch_list[c][:, R, :, ig]  # (n_rep, K_REP)
        # Sum_{a<b} Y_a Y_b = 0.5 * ((sum Y)^2 - sum Y^2)
        s1 = np.sum(Y, axis=1)
        s2 = np.sum(Y * Y, axis=1)
        pair_mean = (s1 * s1 - s2) / (K_REP * (K_REP - 1))
        prod_c[c] = float(np.mean(pair_mean))
        mean_c[c] = float(np.mean(Y))

    def eval_subset(mask):
        pc = prod_c[mask]
        mc = mean_c[mask]
        m = len(mc)
        s_mc = float(np.sum(mc))
        # Exact unbiased (E Y)^2 = (sum_{c != c'} mc[c] mc[c']) / (m*(m-1))
        ey2 = (s_mc * s_mc - float(np.sum(mc * mc))) / (m * (m - 1))
        return float(np.mean(pc)) - ey2

    full = eval_subset(np.ones(n_ch, dtype=bool))
    jk = np.zeros(n_ch, dtype=np.float64)
    for c in range(n_ch):
        mask = np.ones(n_ch, dtype=bool)
        mask[c] = False
        jk[c] = eval_subset(mask)
    jk_se = float(math.sqrt((n_ch - 1) / float(n_ch) * np.sum((jk - np.mean(jk)) ** 2)))
    # Pseudo-values for clean trapezoidal integration across s!
    pseudo = n_ch * full - (n_ch - 1) * jk
    return full, jk_se, pseudo


def trapz_weights(grid):
    w = np.zeros(len(grid), dtype=np.float64)
    for i in range(len(grid) - 1):
        ds = grid[i + 1] - grid[i]
        w[i] += 0.5 * ds
        w[i + 1] += 0.5 * ds
    return w


def run_exp_b(pool):
    t0 = time.time()
    n_chains = 12
    n_therm = 120
    n_meas = 400
    n_skip = 3
    n_or = 1
    n_rep = 100
    b = 2.30
    w_s = trapz_weights(S_GRID)

    lattices = [(10, 4), (18, 4)]  # L=5 (h=2: R=0..2) and L=9 (h=4: R=0..4)!
    rows = []
    summaries = {}
    worst_eq1_global = 0.0

    for Nt, Ls in lattices:
        L = Nt // 2
        h = (L - 1) // 2
        n_depths = h + 1
        subs = depth_subspace_indices(h)
        lat_name = f"{Nt}x{Ls}^3"

        for grp, gname in GROUPS:
            series_key = f"{lat_name}_b{b:.2f}_{gname}"
            # Chain-level accumulators for exact integrated SEs
            int_VarX_ch = np.zeros(n_chains, dtype=np.float64)
            int_4Cs_ch = np.zeros(n_chains, dtype=np.float64)
            int_loc_ch = {sn: np.zeros(n_chains, dtype=np.float64) for sn in subs}
            int_ib_pseudo = {
                R: {ig: np.zeros(n_chains, dtype=np.float64) for ig in range(len(T_GRID))}
                for R in range(n_depths)
            }
            E1Y = 0.0

            for is_idx, s in enumerate(S_GRID):
                tp = time.time()
                tasks = [
                    (Nt, Ls, grp, b, s, n_therm, n_meas, n_skip, n_or, n_rep,
                     580000 + Nt * 10000 + grp * 1000 + is_idx * 100 + cid * 7)
                    for cid in range(n_chains)
                ]
                ch_res = list(pool.map(worker_exp_b, tasks))

                H0_ch = [c["rows"][:, 0] for c in ch_res]
                H1_ch = [c["rows"][:, 1] for c in ch_res]
                R0_ch = [c["rows"][:, 2:2 + N_BASIS] for c in ch_res]
                R1_ch = [c["rows"][:, 2 + N_BASIS:ROW_DIM] for c in ch_res]
                slab_ch = [c["slab_rep"] for c in ch_res]

                Y_ch = [H0_ch[c] + H1_ch[c] for c in range(n_chains)]
                EY_c = np.array([float(np.mean(Y_ch[c])) for c in range(n_chains)])
                VarX_c = np.array([float(np.var(Y_ch[c], ddof=1)) for c in range(n_chains)])
                fourCs_c = np.array([
                    4.0 * float(np.cov(H0_ch[c], H1_ch[c], ddof=1)[0, 1])
                    for c in range(n_chains)
                ])

                int_VarX_ch += w_s[is_idx] * VarX_c
                int_4Cs_ch += w_s[is_idx] * fourCs_c
                if abs(s - 1.0) < 1e-9:
                    E1Y = float(np.mean(EY_c))

                VarX_m, VarX_se = mean_se(VarX_c)
                fCs_m, fCs_se = mean_se(fourCs_c)

                sub_out = {}
                pt_eq1 = 0.0
                for sn, idx in subs.items():
                    I_c, err_eq1 = fit_cv_midpoint_subspace(H0_ch, H1_ch, R0_ch, R1_ch, idx)
                    if err_eq1 > pt_eq1:
                        pt_eq1 = err_eq1
                    if err_eq1 > worst_eq1_global:
                        worst_eq1_global = err_eq1
                    int_loc_ch[sn] += w_s[is_idx] * I_c
                    im, ise = mean_se(I_c)
                    fm, fse = mean_se(I_c / VarX_c)
                    sub_out[sn] = {
                        "n_fns": len(idx),
                        "I_cv": im, "I_cv_se": ise,
                        "frac_rem": fm, "frac_rem_se": fse,
                    }

                ib_out = {}
                for R in range(n_depths):
                    r_dict = {}
                    for ig, Tval in enumerate(T_GRID):
                        val, se, pseudo = unbiased_slab_ib(slab_ch, R, ig)
                        int_ib_pseudo[R][ig] += w_s[is_idx] * pseudo
                        r_dict[f"2T={2*Tval:.0f}"] = {
                            "I_B": val, "I_B_se": se,
                            "frac": val / VarX_m, "frac_se": se / VarX_m,
                        }
                    ib_out[f"R={R}"] = r_dict

                row = {
                    "lattice": lat_name, "Nt": Nt, "Ls": Ls, "L": L, "h": h,
                    "group": gname, "grp_id": grp, "b": b, "s": s,
                    "EY": float(np.mean(EY_c)), "VarX": VarX_m, "VarX_se": VarX_se,
                    "four_Cs": fCs_m, "four_Cs_se": fCs_se,
                    "four_Cs_frac": fCs_m / VarX_m,
                    "bulk_plaq": float(np.mean([c["bulk_plaq"] for c in ch_res])),
                    "seam_plaq": float(np.mean([c["seam_plaq"] for c in ch_res])),
                    "eq1_worst_err": pt_eq1,
                    "local_trials": sub_out,
                    "slab_I_B": ib_out,
                    "elapsed_s": round(time.time() - tp, 2),
                }
                rows.append(row)

            # Series integrated summary over s in [0, 1]
            iv_m, iv_se = mean_se(int_VarX_ch)
            ic_m, ic_se = mean_se(int_4Cs_ch)
            icf_m, icf_se = mean_se(int_4Cs_ch / int_VarX_ch)

            loc_sum = {}
            for sn in subs:
                lm, lse = mean_se(int_loc_ch[sn])
                fm, fse = mean_se(int_loc_ch[sn] / int_VarX_ch)
                loc_sum[sn] = {
                    "int_I": lm, "int_I_se": lse,
                    "frac_of_intVarX": fm, "frac_of_intVarX_se": fse,
                }

            ib_sum = {}
            for R in range(n_depths):
                rd = {}
                for ig, Tval in enumerate(T_GRID):
                    p = int_ib_pseudo[R][ig]
                    bm, bse = mean_se(p)
                    fm, fse = mean_se(p / int_VarX_ch)
                    rd[f"2T={2*Tval:.0f}"] = {
                        "int_IB": bm, "int_IB_se": bse,
                        "frac_of_intVarX": fm, "frac_of_intVarX_se": fse,
                    }
                ib_sum[f"R={R}"] = rd

            # Empirical exponential decay fit in R at 2T=40 (on positive entries)
            r_vals = list(range(n_depths))
            f40 = [ib_sum[f"R={R}"]["2T=40"]["frac_of_intVarX"] for R in r_vals]
            f40_se = [ib_sum[f"R={R}"]["2T=40"]["frac_of_intVarX_se"] for R in r_vals]
            # Fit log(f40) = a - m_depth * R on points with f40 > 2*f40_se and f40 > 0
            fit_pts = [(R, f40[R], f40_se[R]) for R in r_vals if f40[R] > 2.0 * max(f40_se[R], 1e-6)]
            depth_fit = None
            if len(fit_pts) >= 2:
                xs = np.array([p[0] for p in fit_pts], dtype=np.float64)
                ys = np.array([math.log(p[1]) for p in fit_pts], dtype=np.float64)
                sigs = np.array([p[2] / p[1] for p in fit_pts], dtype=np.float64)
                ws = 1.0 / np.maximum(sigs ** 2, 1e-8)
                Xmat = np.column_stack([np.ones_like(xs), -xs])
                cov = np.linalg.inv(Xmat.T @ np.diag(ws) @ Xmat)
                beta = cov @ (Xmat.T @ (ws * ys))
                depth_fit = {
                    "R_used": [int(p[0]) for p in fit_pts],
                    "log_A": float(beta[0]),
                    "m_depth": float(beta[1]),
                    "m_depth_se": float(math.sqrt(cov[1, 1])),
                    "decay_factor_per_R": float(math.exp(-beta[1])),
                }

            summaries[series_key] = {
                "lattice": lat_name, "b": b, "group": gname, "L": L, "h": h,
                "E1Y": E1Y,
                "int_VarX": iv_m, "int_VarX_se": iv_se,
                "eq4_ratio": iv_m / E1Y,
                "int_4Cs": ic_m, "int_4Cs_se": ic_se,
                "int_4Cs_frac": icf_m, "int_4Cs_frac_se": icf_se,
                "local_trials": loc_sum,
                "slab_I_B": ib_sum,
                "depth_exp_fit_2T40": depth_fit,
            }
            loc_str = " ".join(f"{sn}={loc_sum[sn]['frac_of_intVarX']:.4f}" for sn in subs)
            ib_str = " ".join(
                f"R{R}={100*ib_sum[f'R={R}']['2T=40']['frac_of_intVarX']:+5.2f}±{100*ib_sum[f'R={R}']['2T=40']['frac_of_intVarX_se']:.2f}%"
                for R in range(n_depths)
            )
            mstr = (f"m_depth={depth_fit['m_depth']:.3f}±{depth_fit['m_depth_se']:.3f}"
                    if depth_fit else "m_depth=N/A")
            print(
                f"[Exp B] {series_key:22s} | intVar={iv_m:7.1f} int4Cs={ic_m:+7.2f}±{ic_se:5.2f} "
                f"({100*icf_m:+5.2f}%) | {loc_str} | IB(40): {ib_str} | {mstr}",
                flush=True,
            )

    return {
        "elapsed_s": round(time.time() - t0, 2),
        "n_chains": n_chains,
        "n_meas": n_meas,
        "n_rep": n_rep,
        "K_rep": K_REP,
        "s_grid": S_GRID,
        "t_grid": T_GRID,
        "eq1_worst_rel_err": worst_eq1_global,
        "series_summaries": summaries,
        "rows": rows,
    }


def main():
    t_all = time.time()
    print("=== Wave 48 Part 2: Running Mandatory Self-Tests ST1 + ST2 ===", flush=True)
    st = run_selftests()
    print(f"SELFTESTS ALL_PASS={st['ALL_PASS']} in {st['elapsed_s']:.2f}s", flush=True)
    for k, v in st["ST1_block_laplacian"].items():
        print(f"  ST1 {k:9s}: ortho={v['ortho_err']:.1e} 4d_ginv={v['spec_4d_ginv_err']:.1e} blk_ginv={v['blk_4d_ginv_err']:.1e} neu_gap={v['neumann_bracket_gap']:.4f}", flush=True)
    for k, v in st["ST2_midpoint_depth"].items():
        print(f"  ST2 {k:17s}: ginv={v['ginv_max_rel']:.1e} mc_corr={v['R0_vs_mc1200_corr']:.6f} slabs={v['slab_counts']}", flush=True)

    with ProcessPoolExecutor(max_workers=12) as pool:
        print("\n=== Wave 48 Exp A: #112/#113/#114 Block-Laplacian Spectral Marking & Inverse Moments ===", flush=True)
        ea = run_exp_a(pool)
        print(f"Exp A complete in {ea['elapsed_s']:.2f}s!", flush=True)

        print("\n=== Wave 48 Exp B: Extended #107/#108 Midpoint-Cut Arc Depth R = 0..4 ===", flush=True)
        eb = run_exp_b(pool)
        print(f"Exp B complete in {eb['elapsed_s']:.2f}s! (worst #107 Eq.1 err = {eb['eq1_worst_rel_err']:.2e})", flush=True)

    out = {
        "wave": 48,
        "status": "COMPLETE_EMPIRICAL_DIAGNOSTIC",
        "total_elapsed_s": round(time.time() - t_all, 2),
        "selftests": st,
        "exp_a_block_laplacian": ea,
        "exp_b_midpoint_depth": eb,
    }
    with open(OUT_JSON, "w") as f:
        json.dump(out, f, indent=2)
    print(f"\nALL DONE in {out['total_elapsed_s']:.1f}s -> {OUT_JSON}", flush=True)


if __name__ == "__main__":
    main()
