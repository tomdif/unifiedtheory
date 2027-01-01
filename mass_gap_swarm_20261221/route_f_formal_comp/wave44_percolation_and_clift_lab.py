#!/usr/bin/env python3
"""
Wave 44 Part 2 — 12-Core Pillar-4 Laboratory (EMPIRICAL DIAGNOSTIC):
  Part 0: Mandatory Self-Tests (ST1 & ST2):
    - ST1 (Exp A): Flat mu_O^2 = 0, exact pi-flux mu_pi^2 = 6 - 2*sqrt(3) & g_W50 = 1.000000,
                   exact bipartite lam_max + mu_O^2 = 12, full random 4D gauge invariance of
                   ALL eigenvalues of -Delta_O & frustration maps (< 1e-12) across SU(2), U(1),
                   mixed-s TRUE O(2), plus exact universal-cover BFS wrapping percolation tests!
    - ST2 (Exp B): Full FD gradient & coarse-score checks on BOTH _wave41_twisted_toron_fiber_kernel.so
                   and _wave40_score_cov_fiber_kernel.so (< 1e-6)!

  Exp A (~20s on 12 cores):
    - 3D Seam Covariant-Laplacian Frustration mu_O^2, g_W50(O) = sqrt(d(d-1))/(6 - mu_O^2),
      lowest-mode V*IPR, AND 3D Flat-Pocket Percolation (delta_0 in {0.15, 0.25, 0.35, 0.50})
      on thermalized 6x4^3 and 8x6^3 configs across b in {1.50, 2.30, 3.00, 4.00} for
      SU(2), U(1), TRUE O(2) (24 pts x 24 cfgs = 576 configs) + 1-step polar ape2(1/4)
      8x8^3 -> 4x4^3 blocking test at b in {3.00, 4.00} for SU(2) vs U(1)!

  Exp B (~4 min on 12 cores):
    - High-Precision Weak-Coupling 1/b Scaling of C_lift(V=I; b) vs 4.0000 across
      b in {2.30, 4.00, 8.00, 16.00} x kappa/b in {2.5, 5.0} for:
        * SU(2) polar ape2(1/4)
        * SU(2) str2
        * U(1) polar ape2(1/4) control
      (24 pts x 12 exact reversible MALA chains = 288 chains, acc_min >= 0.980!)
      fitting 4 - C_lift(I; b) = c_1 / b + c_2 / b^2 via exact WLS!

Strictly confined to mass_gap_swarm_20261221/route_f_formal_comp/.
Run with:
  OPENBLAS_NUM_THREADS=1 OMP_NUM_THREADS=1 VECLIB_MAXIMUM_THREADS=1 \
    python3 -u wave44_percolation_and_clift_lab.py
"""

from __future__ import annotations

import ctypes
import json
import math
import os
import time
from concurrent.futures import ProcessPoolExecutor, ThreadPoolExecutor
from pathlib import Path

import numpy as np
import scipy.linalg as sla

import wave40_sphaleron_and_score_lab as w40

HERE = Path(__file__).resolve().parent
SO_PERC = HERE / "_wave44_seam_percolation_kernel.so"
SO_TWIST = HERE / "_wave41_twisted_toron_fiber_kernel.so"
SO_SCO = HERE / "_wave40_score_cov_fiber_kernel.so"
OUT_JSON = HERE / "wave44_percolation_and_clift_results.json"

c_dbl_p = ctypes.POINTER(ctypes.c_double)

lib_p = ctypes.CDLL(str(SO_PERC))
lib_p.sample_aniso4d_configs.argtypes = [
    ctypes.c_int, ctypes.c_int, ctypes.c_int, ctypes.c_double,
    ctypes.c_int, ctypes.c_int, ctypes.c_int, ctypes.c_uint64, c_dbl_p, c_dbl_p,
]
lib_p.sample_aniso4d_configs.restype = None
lib_p.block_ape2_su2_c.argtypes = [ctypes.c_int, ctypes.c_int, c_dbl_p, c_dbl_p]
lib_p.block_ape2_su2_c.restype = None
lib_p.block_ape2_u1_c.argtypes = [ctypes.c_int, ctypes.c_int, c_dbl_p, c_dbl_p]
lib_p.block_ape2_u1_c.restype = None
lib_p.build_3d_seam_laplacian_and_frust.argtypes = [
    ctypes.c_int, ctypes.c_int, ctypes.c_int, c_dbl_p, c_dbl_p, c_dbl_p, c_dbl_p, c_dbl_p,
]
lib_p.build_3d_seam_laplacian_and_frust.restype = None
lib_p.analyze_3d_percolation.argtypes = [ctypes.c_int, c_dbl_p, ctypes.c_double, c_dbl_p]
lib_p.analyze_3d_percolation.restype = None

lib_tw = ctypes.CDLL(str(SO_TWIST))
lib_tw.wave41_twist_st1.argtypes = [c_dbl_p]
lib_tw.wave41_twist_st1.restype = None
lib_tw.wave41_twist_run_chain.argtypes = [
    ctypes.c_int, ctypes.c_int, ctypes.c_int, ctypes.c_int,
    ctypes.c_double, ctypes.c_double,
    ctypes.c_double, ctypes.c_int, ctypes.c_int, ctypes.c_int,
    ctypes.c_uint64, c_dbl_p, c_dbl_p, c_dbl_p, c_dbl_p, c_dbl_p,
]
lib_tw.wave41_twist_run_chain.restype = None

lib_sc = ctypes.CDLL(str(SO_SCO))
lib_sc.wave40_score_st1.argtypes = [c_dbl_p]
lib_sc.wave40_score_st1.restype = None
lib_sc.wave40_score_run_chain.argtypes = [
    ctypes.c_int, ctypes.c_int, ctypes.c_int,
    ctypes.c_double, ctypes.c_double,
    ctypes.c_double, ctypes.c_int, ctypes.c_int, ctypes.c_int,
    ctypes.c_uint64, ctypes.c_uint64,
    c_dbl_p, c_dbl_p, c_dbl_p, c_dbl_p, c_dbl_p,
]
lib_sc.wave40_score_run_chain.restype = None

GRP_NAMES = {0: "SU(2)", 1: "U(1)", 2: "TRUE_O(2)"}
DELTAS = [0.15, 0.25, 0.35, 0.50]


def log(msg: str) -> None:
    print(f"[{time.strftime('%H:%M:%S')}] {msg}", flush=True)


def save_ckpt(results: dict) -> None:
    tmp = OUT_JSON.with_suffix(".json.tmp")
    tmp.write_text(json.dumps(results, indent=2) + "\n")
    os.replace(tmp, OUT_JSON)


def mean_se(arr: np.ndarray) -> tuple[float, float]:
    n = len(arr)
    m = float(np.mean(arr))
    se = float(np.std(arr, ddof=1) / math.sqrt(n)) if n > 1 else 0.0
    return m, se


# ==================== EXP A HELPERS ====================

def eval_single_seam_config(grp: int, Nt: int, Ls: int, U_cfg: np.ndarray) -> dict:
    V3 = Ls ** 3
    d_mat = 2 if grp == 1 else 4
    d_phys = 4 if grp == 0 else 2
    N = d_mat * V3
    U_c = np.ascontiguousarray(U_cfg, dtype=np.float64)
    Lap = np.empty((N, N), dtype=np.float64)
    site_Hp = np.empty(V3, dtype=np.float64)
    site_P0 = np.empty(V3, dtype=np.float64)
    diamag = ctypes.c_double(0.0)
    lib_p.build_3d_seam_laplacian_and_frust(
        grp, Nt, Ls, U_c.ctypes.data_as(c_dbl_p),
        Lap.ctypes.data_as(c_dbl_p),
        site_Hp.ctypes.data_as(c_dbl_p),
        site_P0.ctypes.data_as(c_dbl_p),
        ctypes.byref(diamag),
    )
    evals, evecs = sla.eigh(Lap)
    mu2 = max(0.0, float(evals[0]))
    lam_max = float(evals[-1])
    bip_err = abs(lam_max + mu2 - 12.0)
    g_w50 = math.sqrt(d_phys * (d_phys - 1.0)) / max(6.0 - mu2, 1e-12)
    g_lsi = d_phys / max(2.0 * (6.0 - mu2), 1e-12)

    # Lowest-mode site-aggregated V * IPR
    psi0 = evecs[:, 0].reshape(V3, d_mat)
    w_site = np.sum(psi0 ** 2, axis=1)
    v_ipr = float(V3 * np.sum(w_site ** 2))

    # Flat-pocket percolation across DELTAS for both H_p (seam holonomy) and P_0 (slice-0 spatial)
    perc_Hp = {}
    perc_P0 = {}
    st = np.empty(4, dtype=np.float64)
    for d0 in DELTAS:
        lib_p.analyze_3d_percolation(Ls, site_Hp.ctypes.data_as(c_dbl_p), d0, st.ctypes.data_as(c_dbl_p))
        perc_Hp[f"{d0:.2f}"] = [float(st[0]), float(st[1]), float(st[2]), float(st[3])]
        lib_p.analyze_3d_percolation(Ls, site_P0.ctypes.data_as(c_dbl_p), d0, st.ctypes.data_as(c_dbl_p))
        perc_P0[f"{d0:.2f}"] = [float(st[0]), float(st[1]), float(st[2]), float(st[3])]

    return {
        "mu2": mu2,
        "lam_max": lam_max,
        "bip_err": bip_err,
        "diamag_lb": float(diamag.value),
        "g_w50": g_w50,
        "g_lsi": g_lsi,
        "V_IPR": v_ipr,
        "mean_site_max_Hp": float(np.mean(site_Hp)),
        "mean_site_max_P0": float(np.mean(site_P0)),
        "perc_Hp": perc_Hp,
        "perc_P0": perc_P0,
    }


def _exp_a_worker(args):
    grp, Nt, Ls, U_cfg = args
    return eval_single_seam_config(grp, Nt, Ls, U_cfg)


def su2_mul_np(a, b):
    return np.array([
        a[0]*b[0] - a[1]*b[1] - a[2]*b[2] - a[3]*b[3],
        a[0]*b[1] + a[1]*b[0] + a[2]*b[3] - a[3]*b[2],
        a[0]*b[2] - a[1]*b[3] + a[2]*b[0] + a[3]*b[1],
        a[0]*b[3] + a[1]*b[2] - a[2]*b[1] + a[3]*b[0],
    ], dtype=np.float64)


def o2_mul_py(s1, t1, s2, t2):
    return (s1 ^ s2, (-t1 if s2 else t1) + t2)


def o2_inv_py(s, t):
    return (s, t if s else -t)


# ==================== MANDATORY SELF-TESTS (ST1 & ST2) ====================

def run_self_tests() -> dict:
    log("=" * 78)
    log("RUNNING MANDATORY SELF-TESTS ST1 (EXP A) & ST2 (EXP B)...")
    log("=" * 78)
    rng = np.random.default_rng(440001)

    # --- ST1A: Flat & exact pi-flux spectrum on 6x4^3 SU(2) ---
    Nt, Ls = 6, 4
    V4 = Nt * (Ls ** 3)
    E4 = 4 * V4
    U_flat = np.zeros((E4, 4), dtype=np.float64)
    U_flat[:, 0] = 1.0
    r_flat = eval_single_seam_config(0, Nt, Ls, U_flat)
    assert r_flat["mu2"] < 1e-13 and abs(r_flat["g_w50"] - 1.0 / math.sqrt(3.0)) < 1e-12

    # Uniform pi-flux on slice t=0: O_x = I, O_y = (-1)^x I, O_z = (-1)^{x+y} I (t=1 is I)
    U_pi = U_flat.copy()
    for x in range(Ls):
        for y in range(Ls):
            for z in range(Ls):
                id0 = ((0 * Ls + x) * Ls + y) * Ls + z
                if x & 1:
                    U_pi[4 * id0 + 2, 0] = -1.0
                if (x + y) & 1:
                    U_pi[4 * id0 + 3, 0] = -1.0
    r_pi = eval_single_seam_config(0, Nt, Ls, U_pi)
    mu_pi_exact = 6.0 - 2.0 * math.sqrt(3.0)
    err_pi_mu = abs(r_pi["mu2"] - mu_pi_exact)
    err_pi_g = abs(r_pi["g_w50"] - 1.0)
    err_pi_dm = abs(r_pi["diamag_lb"] - 0.75)
    log(
        f"  ST1A 4^3 pi-flux exactness: mu_pi^2={r_pi['mu2']:.12f} (err={err_pi_mu:.2e}), "
        f"g_W50={r_pi['g_w50']:.12f} (err={err_pi_g:.2e}), diamag={r_pi['diamag_lb']:.6f} (err={err_pi_dm:.2e})"
    )
    assert err_pi_mu < 1e-12 and err_pi_g < 1e-12 and err_pi_dm < 1e-12

    # --- ST1B: Full 4D gauge invariance of -Delta_O spectrum & frustrations on SU(2), U(1), mixed-s O(2) ---
    dims = [Nt, Ls, Ls, Ls]
    def idx4(t, x, y, z):
        return ((((t % Nt) * Ls + (x % Ls)) * Ls + (y % Ls)) * Ls + (z % Ls))

    # SU(2)
    U_s = rng.normal(size=(E4, 4))
    U_s /= np.linalg.norm(U_s, axis=1, keepdims=True)
    g_s = rng.normal(size=(V4, 4))
    g_s /= np.linalg.norm(g_s, axis=1, keepdims=True)
    U_sg = np.empty_like(U_s)
    for t in range(Nt):
        for x in range(Ls):
            for y in range(Ls):
                for z in range(Ls):
                    id_v = idx4(t, x, y, z)
                    c = [t, x, y, z]
                    for mu in range(4):
                        cp = list(c); cp[mu] = (cp[mu] + 1) % dims[mu]
                        id_w = idx4(*cp)
                        gw_inv = np.array([g_s[id_w, 0], -g_s[id_w, 1], -g_s[id_w, 2], -g_s[id_w, 3]])
                        U_sg[4*id_v+mu] = su2_mul_np(su2_mul_np(g_s[id_v], U_s[4*id_v+mu]), gw_inv)

    def get_lap_and_frust(grp, U_arr):
        V3 = Ls ** 3; dm = 2 if grp == 1 else 4; N = dm * V3
        Lap = np.empty((N, N), dtype=np.float64)
        sHp = np.empty(V3); sP0 = np.empty(V3); dm_lb = ctypes.c_double(0.0)
        lib_p.build_3d_seam_laplacian_and_frust(
            grp, Nt, Ls, np.ascontiguousarray(U_arr, dtype=np.float64).ctypes.data_as(c_dbl_p),
            Lap.ctypes.data_as(c_dbl_p), sHp.ctypes.data_as(c_dbl_p), sP0.ctypes.data_as(c_dbl_p), ctypes.byref(dm_lb),
        )
        return sla.eigvalsh(Lap), sHp, sP0

    ev_s1, h_s1, p_s1 = get_lap_and_frust(0, U_s)
    ev_s2, h_s2, p_s2 = get_lap_and_frust(0, U_sg)
    ginv_su2 = max(float(np.max(np.abs(ev_s1 - ev_s2))), float(np.max(np.abs(h_s1 - h_s2))), float(np.max(np.abs(p_s1 - p_s2))))
    bip_su2 = abs(float(ev_s1[-1] + ev_s1[0]) - 12.0)

    # U(1)
    U_u = rng.uniform(-math.pi, math.pi, size=E4)
    g_u = rng.uniform(-math.pi, math.pi, size=V4)
    U_ug = np.empty_like(U_u)
    for t in range(Nt):
        for x in range(Ls):
            for y in range(Ls):
                for z in range(Ls):
                    id_v = idx4(t, x, y, z)
                    c = [t, x, y, z]
                    for mu in range(4):
                        cp = list(c); cp[mu] = (cp[mu] + 1) % dims[mu]
                        id_w = idx4(*cp)
                        U_ug[4*id_v+mu] = U_u[4*id_v+mu] + g_u[id_v] - g_u[id_w]
    ev_u1, h_u1, p_u1 = get_lap_and_frust(1, U_u)
    ev_u2, h_u2, p_u2 = get_lap_and_frust(1, U_ug)
    ginv_u1 = max(float(np.max(np.abs(ev_u1 - ev_u2))), float(np.max(np.abs(h_u1 - h_u2))), float(np.max(np.abs(p_u1 - p_u2))))
    bip_u1 = abs(float(ev_u1[-1] + ev_u1[0]) - 12.0)

    # TRUE O(2) with ARBITRARY mixed s_e in {0, 1} AND arbitrary O(2)^V4 gauge transform (s_g, th_g)!
    U_o = np.empty((E4, 2), dtype=np.float64)
    U_o[:, 0] = rng.integers(0, 2, size=E4).astype(np.float64)
    U_o[:, 1] = rng.uniform(-math.pi, math.pi, size=E4)
    gs_o = rng.integers(0, 2, size=V4)
    gt_o = rng.uniform(-math.pi, math.pi, size=V4)
    U_og = np.empty_like(U_o)
    for t in range(Nt):
        for x in range(Ls):
            for y in range(Ls):
                for z in range(Ls):
                    id_v = idx4(t, x, y, z)
                    c = [t, x, y, z]
                    for mu in range(4):
                        cp = list(c); cp[mu] = (cp[mu] + 1) % dims[mu]
                        id_w = idx4(*cp)
                        s_a, t_a = o2_mul_py(int(gs_o[id_v]), float(gt_o[id_v]), int(U_o[4*id_v+mu, 0]), float(U_o[4*id_v+mu, 1]))
                        s_i, t_i = o2_inv_py(int(gs_o[id_w]), float(gt_o[id_w]))
                        s_f, t_f = o2_mul_py(s_a, t_a, s_i, t_i)
                        U_og[4*id_v+mu, 0] = float(s_f)
                        U_og[4*id_v+mu, 1] = t_f
    ev_o1, h_o1, p_o1 = get_lap_and_frust(2, U_o)
    ev_o2, h_o2, p_o2 = get_lap_and_frust(2, U_og)
    ginv_o2 = max(float(np.max(np.abs(ev_o1 - ev_o2))), float(np.max(np.abs(h_o1 - h_o2))), float(np.max(np.abs(p_o1 - p_o2))))
    bip_o2 = abs(float(ev_o1[-1] + ev_o1[0]) - 12.0)
    log(
        f"  ST1B 4D gauge invariance & bipartite symmetry: "
        f"SU(2) ginv={ginv_su2:.2e} bip={bip_su2:.2e} | "
        f"U(1) ginv={ginv_u1:.2e} bip={bip_u1:.2e} | "
        f"O(2) ginv={ginv_o2:.2e} bip={bip_o2:.2e}"
    )
    assert max(ginv_su2, ginv_u1, ginv_o2, bip_su2, bip_u1, bip_o2) < 1e-11

    # --- ST1C: Universal-cover BFS percolation exactness ---
    f_cube = np.ones(64, dtype=np.float64)
    for x in range(2):
        for y in range(2):
            for z in range(2):
                f_cube[(x * 4 + y) * 4 + z] = 0.0
    st1 = np.empty(4, dtype=np.float64)
    lib_p.analyze_3d_percolation(4, f_cube.ctypes.data_as(c_dbl_p), 0.1, st1.ctypes.data_as(c_dbl_p))
    f_line = np.ones(64, dtype=np.float64)
    for x in range(4):
        f_line[(x * 4 + 0) * 4 + 0] = 0.0
    st2 = np.empty(4, dtype=np.float64)
    lib_p.analyze_3d_percolation(4, f_line.ctypes.data_as(c_dbl_p), 0.1, st2.ctypes.data_as(c_dbl_p))
    log(f"  ST1C Percolation BFS: 2x2x2 cube={st1.tolist()}, 1D wrap line={st2.tolist()}")
    assert st1[0] == 0.125 and st1[1] == 0.125 and st1[2] == 0.0 and st1[3] == 8.0
    assert st2[0] == 0.0625 and st2[1] == 0.0625 and st2[2] == 1.0 and st2[3] == 4.0

    # --- ST2: Exp B Fiber MALA FD self-tests ---
    out_tw = np.zeros(25, dtype=np.float64)
    lib_tw.wave41_twist_st1(out_tw.ctypes.data_as(c_dbl_p))
    max_tw_fd = float(np.max(out_tw[:7]))
    out_sc = np.zeros(12, dtype=np.float64)
    lib_sc.wave40_score_st1(out_sc.ctypes.data_as(c_dbl_p))
    max_sc_fd = float(np.max(out_sc[:8]))
    log(f"  ST2 Exp B Fiber MALA FD tests: wave41_twist_st1={max_tw_fd:.3e}, wave40_score_st1={max_sc_fd:.3e}")
    assert max_tw_fd < 1e-6 and max_sc_fd < 1e-6

    log("  ALL SELF-TESTS ST1 & ST2 PASSED 100%!")
    return {
        "ST1A_pi_flux_mu_err": err_pi_mu,
        "ST1A_pi_flux_gW50_err": err_pi_g,
        "ST1A_pi_flux_diamag_err": err_pi_dm,
        "ST1B_ginv_su2": ginv_su2,
        "ST1B_ginv_u1": ginv_u1,
        "ST1B_ginv_o2": ginv_o2,
        "ST1C_percolation_ok": True,
        "ST2_twist_fd_max": max_tw_fd,
        "ST2_score_fd_max": max_sc_fd,
        "passed": True,
    }


# ==================== EXP A RUNNER (3D SEAM FRUSTRATION & PERCOLATION) ====================

def aggregate_exp_a_point(label: str, grp: int, Nt: int, Ls: int, b: float, diag: np.ndarray, cfgs_res: list[dict], wall_s: float) -> dict:
    def agg(key):
        m, s = mean_se(np.array([r[key] for r in cfgs_res], dtype=np.float64))
        return round(m, 6), round(s, 6)

    perc_Hp_agg = {}
    perc_P0_agg = {}
    for d0 in DELTAS:
        dk = f"{d0:.2f}"
        aH = np.array([r["perc_Hp"][dk] for r in cfgs_res], dtype=np.float64)
        aP = np.array([r["perc_P0"][dk] for r in cfgs_res], dtype=np.float64)
        perc_Hp_agg[dk] = {
            "flat_frac": round(float(np.mean(aH[:, 0])), 5),
            "flat_frac_se": round(mean_se(aH[:, 0])[1], 5),
            "max_clust_frac": round(float(np.mean(aH[:, 1])), 5),
            "max_clust_frac_se": round(mean_se(aH[:, 1])[1], 5),
            "wrap_prob": round(float(np.mean(aH[:, 2])), 4),
            "mean_clust_sz": round(float(np.mean(aH[:, 3])), 3),
        }
        perc_P0_agg[dk] = {
            "flat_frac": round(float(np.mean(aP[:, 0])), 5),
            "flat_frac_se": round(mean_se(aP[:, 0])[1], 5),
            "max_clust_frac": round(float(np.mean(aP[:, 1])), 5),
            "max_clust_frac_se": round(mean_se(aP[:, 1])[1], 5),
            "wrap_prob": round(float(np.mean(aP[:, 2])), 4),
            "mean_clust_sz": round(float(np.mean(aP[:, 3])), 3),
        }

    row = {
        "label": label, "group": GRP_NAMES[grp], "Nt": Nt, "Ls": Ls, "b": b, "n_cfgs": len(cfgs_res),
        "plaq": round(float(diag[0]), 6),
        "triv_det_frac": round(float(diag[1]), 4),
        "alice_frac": round(float(diag[2]), 6),
        "mu2": agg("mu2")[0], "mu2_se": agg("mu2")[1],
        "diamag_lb": agg("diamag_lb")[0], "diamag_lb_se": agg("diamag_lb")[1],
        "g_w50": agg("g_w50")[0], "g_w50_se": agg("g_w50")[1],
        "g_lsi": agg("g_lsi")[0],
        "V_IPR": agg("V_IPR")[0], "V_IPR_se": agg("V_IPR")[1],
        "mean_site_max_Hp": agg("mean_site_max_Hp")[0],
        "mean_site_max_P0": agg("mean_site_max_P0")[0],
        "max_bip_err": float(max(r["bip_err"] for r in cfgs_res)),
        "perc_Hp": perc_Hp_agg,
        "perc_P0": perc_P0_agg,
        "wall_s": round(wall_s, 2),
    }
    p25 = perc_Hp_agg["0.25"]; p35 = perc_Hp_agg["0.35"]; p50 = perc_Hp_agg["0.50"]
    log(
        f"  ExpA {label:8s} {GRP_NAMES[grp]:9s} {Nt}x{Ls}^3 b={b:.2f} | pl={row['plaq']:.4f} "
        f"| mu2={row['mu2']:.4f}±{row['mu2_se']:.4f} gW50={row['g_w50']:.4f} VIPR={row['V_IPR']:.2f} "
        f"| d0=.25: f={p25['flat_frac']:.3f} mc={p25['max_clust_frac']:.3f} wr={p25['wrap_prob']:.2f} "
        f"| d0=.35: f={p35['flat_frac']:.3f} mc={p35['max_clust_frac']:.3f} wr={p35['wrap_prob']:.2f} "
        f"| d0=.50: f={p50['flat_frac']:.3f} wr={p50['wrap_prob']:.2f} [{wall_s:.1f}s]"
    )
    return row


def run_exp_a() -> dict:
    log("=" * 78)
    log("RUNNING EXP A: 3D SEAM FRUSTRATION mu_O^2 & FLAT-POCKET PERCOLATION (24 main + 4 blocked pts x 24 cfgs)")
    log("=" * 78)
    n_cfgs = 24
    n_therm = 400
    n_skip = 25
    main_rows = []
    blocked_rows = []

    with ProcessPoolExecutor(max_workers=12) as pool:
        idx = 0
        for Nt, Ls in [(6, 4), (8, 6)]:
            E4 = 4 * Nt * (Ls ** 3)
            for b in [1.50, 2.30, 3.00, 4.00]:
                for grp in (0, 1, 2):
                    idx += 1
                    t0 = time.time()
                    diag = np.zeros(3, dtype=np.float64)
                    seed = 4410000 + idx * 101
                    if grp == 0:
                        U_all = np.empty((n_cfgs, E4, 4), dtype=np.float64)
                    elif grp == 1:
                        U_all = np.empty((n_cfgs, E4), dtype=np.float64)
                    else:
                        U_all = np.empty((n_cfgs, E4, 2), dtype=np.float64)
                    lib_p.sample_aniso4d_configs(
                        grp, Nt, Ls, float(b), n_therm, n_cfgs, n_skip, seed,
                        U_all.ctypes.data_as(c_dbl_p), diag.ctypes.data_as(c_dbl_p),
                    )
                    tasks = [(grp, Nt, Ls, U_all[c]) for c in range(n_cfgs)]
                    res = list(pool.map(_exp_a_worker, tasks))
                    main_rows.append(aggregate_exp_a_point("BARE", grp, Nt, Ls, b, diag, res, time.time() - t0))

        # Bonus 1-step polar ape2(1/4) blocking test: 8x8^3 -> 4x4^3 at b in {3.00, 4.00} for SU(2) vs U(1)
        log("--- Bonus 1-Step polar ape2(1/4) Blocking Test: 8x8^3 -> 4x4^3 (b = 3.00, 4.00) ---")
        Nt_f, Ls_f = 8, 8
        Nt_c, Ls_c = 4, 4
        E_f = 4 * Nt_f * (Ls_f ** 3)
        E_c = 4 * Nt_c * (Ls_c ** 3)
        b_idx = 0
        for b in [3.00, 4.00]:
            for grp in (0, 1):
                b_idx += 1
                t0 = time.time()
                diag = np.zeros(3, dtype=np.float64)
                seed = 4420000 + b_idx * 103
                if grp == 0:
                    U_f = np.empty((n_cfgs, E_f, 4), dtype=np.float64)
                    U_c = np.empty((n_cfgs, E_c, 4), dtype=np.float64)
                else:
                    U_f = np.empty((n_cfgs, E_f), dtype=np.float64)
                    U_c = np.empty((n_cfgs, E_c), dtype=np.float64)
                lib_p.sample_aniso4d_configs(
                    grp, Nt_f, Ls_f, float(b), n_therm, n_cfgs, n_skip, seed,
                    U_f.ctypes.data_as(c_dbl_p), diag.ctypes.data_as(c_dbl_p),
                )
                for c in range(n_cfgs):
                    if grp == 0:
                        lib_p.block_ape2_su2_c(Nt_f, Ls_f, U_f[c].ctypes.data_as(c_dbl_p), U_c[c].ctypes.data_as(c_dbl_p))
                    else:
                        lib_p.block_ape2_u1_c(Nt_f, Ls_f, U_f[c].ctypes.data_as(c_dbl_p), U_c[c].ctypes.data_as(c_dbl_p))
                tasks = [(grp, Nt_c, Ls_c, U_c[c]) for c in range(n_cfgs)]
                res = list(pool.map(_exp_a_worker, tasks))
                blocked_rows.append(aggregate_exp_a_point("BLK_APE2", grp, Nt_c, Ls_c, b, diag, res, time.time() - t0))

    return {"main_rows": main_rows, "blocked_8to4_rows": blocked_rows}


# ==================== EXP B RUNNER (WEAK-COUPLING 1/b SCALING OF C_lift(I; b)) ====================

def fft_autocorr(series_1d: np.ndarray, mu: float, max_lag: int) -> np.ndarray:
    x = series_1d - mu
    n = len(x)
    nfft = 1 << (2 * n - 1).bit_length()
    fx = np.fft.rfft(x, n=nfft)
    ac = np.fft.irfft(fx * np.conj(fx), n=nfft)[: max_lag + 1]
    counts = np.arange(n, n - max_lag - 1, -1, dtype=np.float64)
    return ac / counts


def jackknife_se(vals: np.ndarray) -> float:
    m = len(vals)
    if m <= 1:
        return 0.0
    mu = float(np.mean(vals))
    return math.sqrt((m - 1.0) / m * float(np.sum((vals - mu) ** 2)))


def green_kubo_jk(series_list, dt: float, known_zero: bool = False):
    """Exact grand-mean Green-Kubo integral with Madras-Sokal 6*tau cutoff and jackknife SE."""
    arr = np.asarray(series_list, dtype=np.float64)
    n_s, T = arr.shape
    max_lag = min(T // 3, 400)
    mu = 0.0 if known_zero else float(np.mean(arr))
    acfs = np.stack([fft_autocorr(arr[i], mu, max_lag) for i in range(n_s)], axis=0)

    def _int(acf):
        c0 = float(acf[0])
        if c0 <= 1e-18:
            return 0.0, 0.0, 0.0
        run = 0.5 * c0
        best_I = dt * run
        neg = 0
        for k in range(1, max_lag + 1):
            ck = float(acf[k])
            if ck <= 0.0:
                neg += 1
                if neg >= 2 and k >= 3:
                    break
            else:
                neg = 0
            run += ck
            I_k = dt * (run - 0.5 * ck)
            best_I = max(I_k, 1e-18)
            tau_k = best_I / c0
            if k * dt >= 6.0 * tau_k and k >= 4:
                break
        return c0, best_I, (c0 / best_I if best_I > 1e-18 else 0.0)

    acf_mean = np.mean(acfs, axis=0)
    c0_all, I_all, lam_all = _int(acf_mean)
    sum_acfs = np.sum(acfs, axis=0)
    c0_loo = np.empty(n_s); I_loo = np.empty(n_s); lam_loo = np.empty(n_s)
    for i in range(n_s):
        a_i = (sum_acfs - acfs[i]) / (n_s - 1.0)
        c0_loo[i], I_loo[i], lam_loo[i] = _int(a_i)
    return (
        c0_all, jackknife_se(c0_loo),
        I_all, jackknife_se(I_loo),
        lam_all, jackknife_se(lam_loo),
    )


def run_exp_b_point(
    series_name: str, grp: int, block_mode: int, b: float, kap_ratio: float, pt_idx: int, total_pts: int
) -> dict:
    t0 = time.time()
    n_chains = 12
    kappa = kap_ratio * b
    scale = 2.30 / b

    # Step size inversely proportional to b and sqrt(kap_ratio) for rock-solid acc >= 0.985!
    if grp == 0:
        h_base = 0.00040 if kap_ratio < 3.5 else 0.00024
        if block_mode == 0:  # str2 slightly stiffer
            h_base *= 0.85
    else:
        h_base = 0.00075 if kap_ratio < 3.5 else 0.00042
    h = h_base * scale

    dt_target = (0.020 if kap_ratio < 3.5 else 0.015) * scale
    spm = max(1, int(round(dt_target / h)))
    dt = spm * h
    n_burn = max(800, int(round(6.0 * scale / h)))
    n_meas = 2200

    sdim = 192 if grp == 0 else 64
    vlen = 256 if grp == 0 else 64

    def _one_chain(c: int):
        seed = 44500000 + pt_idx * 1000 + c * 29
        V_out = np.empty(vlen, dtype=np.float64)
        score = np.empty((n_meas, sdim), dtype=np.float64)
        if grp == 0:
            obs = np.empty((n_meas, 4), dtype=np.float64)
            gn2 = np.empty((n_meas, 3), dtype=np.float64)
            meta = np.empty(4, dtype=np.float64)
            lib_tw.wave41_twist_run_chain(
                4, 2, block_mode, +1, float(b), float(kappa),
                float(h), n_burn, spm, n_meas, seed,
                V_out.ctypes.data_as(c_dbl_p),
                obs.ctypes.data_as(c_dbl_p),
                gn2.ctypes.data_as(c_dbl_p),
                score.ctypes.data_as(c_dbl_p),
                meta.ctypes.data_as(c_dbl_p),
            )
            acc = float(meta[0]); pin_al = float(meta[3])
        else:
            obs = np.empty((n_meas, 5), dtype=np.float64)
            gn2 = np.empty((n_meas, 5), dtype=np.float64)
            meta = np.empty(2, dtype=np.float64)
            lib_sc.wave40_score_run_chain(
                1, 0, 0, float(b), float(kappa),
                float(h), n_burn, spm, n_meas, 446000 + pt_idx, seed,
                V_out.ctypes.data_as(c_dbl_p),
                score.ctypes.data_as(c_dbl_p),
                obs.ctypes.data_as(c_dbl_p),
                gn2.ctypes.data_as(c_dbl_p),
                meta.ctypes.data_as(c_dbl_p),
            )
            acc = float(meta[0]); pin_al = float(meta[1])
        return V_out, score, acc, pin_al

    with ThreadPoolExecutor(max_workers=12) as ex:
        res_list = list(ex.map(_one_chain, range(n_chains)))

    V_flat = res_list[0][0]
    acc_min = float(min(r[2] for r in res_list))
    acc_mean = float(np.mean([r[2] for r in res_list]))
    pin_mean = float(np.mean([r[3] for r in res_list]))
    assert acc_min >= 0.980, f"Exp B acc_min too low ({acc_min:.4f}) for {series_name} b={b} kr={kap_ratio}!"

    # 1. Exact symmetry-degenerate k=0 flat-toron basis (ZERO eigenvector noise! 12 modes SU(2), 4 modes U(1))
    #    Group all n_tor modes per chain into chain-level ACFs so jackknife is strictly over 12 independent chains!
    B_tor = w40.build_k0_toron_basis(grp)
    n_tor = B_tor.shape[1]
    max_lag = min(n_meas // 3, 400)
    chain_tor_acfs = np.empty((n_chains, max_lag + 1), dtype=np.float64)
    for c in range(n_chains):
        proj = res_list[c][1] @ B_tor  # (n_meas, n_tor) — exact mean 0 by symmetry!
        ac_sum = np.zeros(max_lag + 1, dtype=np.float64)
        for j in range(n_tor):
            ac_sum += fft_autocorr(proj[:, j], 0.0, max_lag)
        chain_tor_acfs[c] = ac_sum / n_tor

    def _int_acf(acf):
        c0 = float(acf[0])
        if c0 <= 1e-18:
            return 0.0, 0.0, 0.0
        run = 0.5 * c0
        best_I = dt * run
        neg = 0
        for k in range(1, max_lag + 1):
            ck = float(acf[k])
            if ck <= 0.0:
                neg += 1
                if neg >= 2 and k >= 3:
                    break
            else:
                neg = 0
            run += ck
            I_k = dt * (run - 0.5 * ck)
            best_I = max(I_k, 1e-18)
            tau_k = best_I / c0
            if k * dt >= 6.0 * tau_k and k >= 4:
                break
        return c0, best_I, (c0 / best_I if best_I > 1e-18 else 0.0)

    acf_t_mean = np.mean(chain_tor_acfs, axis=0)
    c0_t, I_t, lam_t = _int_acf(acf_t_mean)
    sum_t = np.sum(chain_tor_acfs, axis=0)
    c0_t_loo = np.empty(n_chains); I_t_loo = np.empty(n_chains); lam_t_loo = np.empty(n_chains)
    for c in range(n_chains):
        c0_t_loo[c], I_t_loo[c], lam_t_loo[c] = _int_acf((sum_t - chain_tor_acfs[c]) / (n_chains - 1.0))

    C_tor = (kappa * kappa) * I_t
    C_tor_se = (kappa * kappa) * jackknife_se(I_t_loo)
    k2_cov_tor = (kappa * kappa) * c0_t
    k2_cov_tor_se = (kappa * kappa) * jackknife_se(c0_t_loo)
    lam_tor_se = jackknife_se(lam_t_loo)

    # 2. 12-fold leave-one-chain-out CV top horizontal score eigenvector (144D SU(2), 49D U(1))
    Q_H, _ = w40.build_coarse_horiz_basis(grp, V_flat)
    scores_H = [r[1] @ Q_H for r in res_list]
    sum_x = np.array([np.sum(s, axis=0) for s in scores_H])
    sum_xx = np.array([s.T @ s for s in scores_H])
    tot_x = np.sum(sum_x, axis=0)
    tot_xx = np.sum(sum_xx, axis=0)
    N_loo = (n_chains - 1) * n_meas

    cv_vars = []
    cv_series = []
    for c in range(n_chains):
        mu_loo = (tot_x - sum_x[c]) / N_loo
        S_loo = (tot_xx - sum_xx[c]) / N_loo - np.outer(mu_loo, mu_loo)
        S_loo = 0.5 * (S_loo + S_loo.T)
        _, evec = np.linalg.eigh(S_loo)
        u_top = evec[:, -1]
        proj_c = (scores_H[c] - mu_loo) @ u_top
        cv_vars.append(float(np.mean(proj_c * proj_c)))
        cv_series.append(proj_c)

    k2_cov_cv = (kappa * kappa) * float(np.mean(cv_vars))
    k2_cov_cv_se = (kappa * kappa) * float(np.std(cv_vars, ddof=1) / math.sqrt(n_chains))
    _, _, gk_cv, gk_cv_se, lam_cv, lam_cv_se = green_kubo_jk(cv_series, dt, known_zero=True)
    C_cv = (kappa * kappa) * gk_cv
    C_cv_se = (kappa * kappa) * gk_cv_se

    dt_wall = time.time() - t0
    delta4 = 4.0 - C_tor
    b_delta4 = b * delta4
    log(
        f"  [{pt_idx+1:2d}/{total_pts}] {series_name:16s} b={b:5.2f} kr={kap_ratio:.1f} | acc={acc_min:.4f} pin={pin_mean:.4f} | "
        f"C_tor={C_tor:.4f}±{C_tor_se:.4f} (4-C={delta4:+.4f}, b*(4-C)={b_delta4:+.3f}±{b*C_tor_se:.3f}) | "
        f"C_cv={C_cv:.4f}±{C_cv_se:.4f} | k2Cov_t/b={k2_cov_tor/b:.4f} lam_t/b={lam_t/b:.4f} [{dt_wall:.1f}s]"
    )
    return {
        "series": series_name, "group": GRP_NAMES[grp], "block_mode": block_mode,
        "b": b, "kap_ratio": kap_ratio, "kappa": kappa,
        "h": h, "dt": dt, "n_meas": n_meas, "acc_min": acc_min, "acc_mean": acc_mean, "pin_mean": pin_mean,
        "C_tor": round(C_tor, 5), "C_tor_se": round(C_tor_se, 5),
        "delta4_tor": round(delta4, 5), "b_times_delta4_tor": round(b_delta4, 4), "b_times_delta4_se": round(b * C_tor_se, 4),
        "k2_cov_tor_over_b": round(k2_cov_tor / b, 5), "k2_cov_tor_over_b_se": round(k2_cov_tor_se / b, 5),
        "lam_tor_over_b": round(lam_t / b, 5), "lam_tor_over_b_se": round(lam_tor_se / b, 5),
        "C_cv": round(C_cv, 5), "C_cv_se": round(C_cv_se, 5),
        "k2_cov_cv_over_b": round(k2_cov_cv / b, 5), "k2_cov_cv_over_b_se": round(k2_cov_cv_se / b, 5),
        "lam_cv_over_b": round(lam_cv / b, 5), "lam_cv_over_b_se": round(lam_cv_se / b, 5),
        "wall_s": round(dt_wall, 2),
    }


def fit_weak_coupling_series(rows: list[dict]) -> dict:
    """Exact weighted least squares fit of 4 - C_tor(b) = c1/b + c2/b^2 (all 4 b) and c1/b (b >= 4)."""
    bs = np.array([r["b"] for r in rows], dtype=np.float64)
    ys = np.array([4.0 - r["C_tor"] for r in rows], dtype=np.float64)
    sig = np.array([max(r["C_tor_se"], 1e-6) for r in rows], dtype=np.float64)
    w = 1.0 / (sig ** 2)

    # 2-param WLS: y = c1*(1/b) + c2*(1/b^2)
    X = np.column_stack([1.0 / bs, 1.0 / (bs ** 2)])
    XtWX = X.T @ (w[:, None] * X)
    cov2 = np.linalg.inv(XtWX)
    beta2 = cov2 @ (X.T @ (w * ys))
    res2 = ys - X @ beta2
    chi2_2 = float(np.sum(w * (res2 ** 2)))

    # 1-param WLS on weak coupling b >= 4.0: y = c1 / b
    mask = bs >= 3.9
    x1 = 1.0 / bs[mask]
    w1 = w[mask]; y1 = ys[mask]
    c1_wc = float(np.sum(w1 * x1 * y1) / np.sum(w1 * x1 * x1))
    c1_wc_se = float(1.0 / math.sqrt(np.sum(w1 * x1 * x1)))
    chi2_1 = float(np.sum(w1 * ((y1 - c1_wc * x1) ** 2)))

    return {
        "c1_2param": round(float(beta2[0]), 4),
        "c1_2param_se": round(float(math.sqrt(cov2[0, 0])), 4),
        "c1_2param_z": round(float(beta2[0] / math.sqrt(cov2[0, 0])), 2),
        "c2_2param": round(float(beta2[1]), 4),
        "c2_2param_se": round(float(math.sqrt(cov2[1, 1])), 4),
        "chi2_2param_dof2": round(chi2_2, 3),
        "c1_1param_bge4": round(c1_wc, 4),
        "c1_1param_bge4_se": round(c1_wc_se, 4),
        "c1_1param_bge4_z": round(c1_wc / c1_wc_se, 2),
        "chi2_1param_dof2": round(chi2_1, 3),
    }


def main():
    import sys
    exp_b_only = "--exp-b-only" in sys.argv
    t_start = time.time()
    if exp_b_only and OUT_JSON.exists():
        results = json.loads(OUT_JSON.read_text())
        results["exp_b_clift_scaling"] = {"rows": [], "fits": {}}
    else:
        results = {
            "wave": 44,
            "epistemic_label": "EMPIRICAL DIAGNOSTIC",
            "self_tests": run_self_tests(),
            "exp_a_seam_percolation": {},
            "exp_b_clift_scaling": {"rows": [], "fits": {}},
        }
        save_ckpt(results)
        results["exp_a_seam_percolation"] = run_exp_a()
        save_ckpt(results)

    # Run High-Precision Exp B (28 points x 12 chains = 336 exact reversible MALA chains, n_meas=2200!)
    log("=" * 78)
    log("RUNNING HIGH-PRECISION EXP B: WEAK-COUPLING 1/b SCALING OF C_lift(I; b) vs 4.0000 (28 pts x 12 chains, n_meas=2200)")
    log("=" * 78)
    series_defs = [
        ("SU2_polar_ape2", 0, 1, [2.30, 4.00, 8.00, 16.00, 32.00]),
        ("SU2_str2",       0, 0, [2.30, 4.00, 8.00, 16.00, 32.00]),
        ("U1_polar_ape2",  1, 1, [2.30, 4.00, 8.00, 16.00]),
    ]
    grid = []
    for sname, grp, bm, b_list in series_defs:
        for kr in [2.5, 5.0]:
            for b in b_list:
                grid.append((sname, grp, bm, b, kr))

    total_pts = len(grid)
    for idx, (sname, grp, bm, b, kr) in enumerate(grid):
        rec = run_exp_b_point(sname, grp, bm, b, kr, idx, total_pts)
        results["exp_b_clift_scaling"]["rows"].append(rec)
        if (idx + 1) % 4 == 0 or idx + 1 == total_pts:
            save_ckpt(results)

    # Fit 4 - C_tor(b) = c1/b + c2/b^2 for each (series, kr)
    log("=" * 78)
    log("EXP B WEIGHTED LEAST-SQUARES FITS: 4 - C_lift^{toron}(I; b) = c1 / b + c2 / b^2")
    log("=" * 78)
    for sname, _, _, _ in series_defs:
        for kr in [2.5, 5.0]:
            key = f"{sname}_kr{kr:.1f}"
            sub = [r for r in results["exp_b_clift_scaling"]["rows"] if r["series"] == sname and r["kap_ratio"] == kr]
            fit = fit_weak_coupling_series(sub)
            results["exp_b_clift_scaling"]["fits"][key] = fit
            log(
                f"  FIT {key:22s}: 2-param c1={fit['c1_2param']:+.4f}±{fit['c1_2param_se']:.4f} (z={fit['c1_2param_z']:+.1f}s), "
                f"c2={fit['c2_2param']:+.4f}±{fit['c2_2param_se']:.4f} (chi2={fit['chi2_2param_dof2']:.2f}) | "
                f"1-param(b>=4) c1={fit['c1_1param_bge4']:+.4f}±{fit['c1_1param_bge4_se']:.4f} "
                f"(z={fit['c1_1param_bge4_z']:+.1f}s, chi2={fit['chi2_1param_dof2']:.2f})"
            )

    results["total_wall_s"] = round(time.time() - t_start, 2)
    results["exp_b_min_acc_global"] = min(r["acc_min"] for r in results["exp_b_clift_scaling"]["rows"])
    save_ckpt(results)
    log(
        f"ALL WAVE 44 PART 2 EXPERIMENTS COMPLETE in {results['total_wall_s']:.1f}s! "
        f"Global Exp B min_acc = {results['exp_b_min_acc_global']:.5f}"
    )


if __name__ == "__main__":
    main()
