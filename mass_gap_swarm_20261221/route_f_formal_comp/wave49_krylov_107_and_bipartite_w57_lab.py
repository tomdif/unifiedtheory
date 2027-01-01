#!/usr/bin/env python3
"""
wave49_krylov_107_and_bipartite_w57_lab.py

Wave 49 Part 2 — 12-Core Pillar-4 Empirical Diagnostic Lab:
  Exp A: Explicit Constructive #107 Heat-Bath Krylov / Truncated-Resolvent Trials
         (K = 1, 2, 3, 4 Steps on Slabs R = 1, 2; M = 8 inner replicas; tau = 1.5)
         on 10x4^3 (L=5, h=2) and 18x4^3 (L=9, h=4) at b = 2.30 across
         SU(2), KT-1 U(1), and KT-2 TRUE O(2).
         Computes:
           - Plain telescoping #107 Eq. (4) (c_j = 1, zero-bias U-stat)
           - Krylov-optimized Chebyshev-accelerated trial (CV out-of-sample, zero-bias U-stat)
           - Realized explicit finite-M=8 constructive trial (strict upper bound, #107 Eq. 1 exact to ~1e-15!)
  Exp B: Real-4D Test of Route D Wave 57 Thm W57-1A (Bipartite Turning-Square Operator Norm
         N_p vs (1/2) eta_p vs #103's 1/2, and Actual White-Sublattice Dobrushin Row Sum
         rho_white on thermalized 4D 8x6^3 configs at b = 2.30 [g = 0.7305, 0.94, 1.20, 2.30]
         and b = 3.00 [g = 0.94, 3.00], b = 4.00 [g = 4.00] across SU(2), U(1), TRUE O(2)).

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
import multiprocessing
import time
from concurrent.futures import ProcessPoolExecutor
import numpy as np
from scipy.special import ive

DIR = os.path.dirname(os.path.abspath(__file__))
SO_A = os.path.join(DIR, "_wave49_krylov_107_kernel.so")
SO_B = os.path.join(DIR, "_wave49_bipartite_w57_kernel.so")
OUT_JSON = os.path.join(DIR, "wave49_krylov_107_and_bipartite_w57_results.json")

GROUPS = [(0, "SU(2)"), (1, "U(1)"), (2, "TRUE_O(2)")]
S_GRID = [0.000, 0.114, 0.234, 0.410, 0.650, 1.000]
N_RAD = 2
K_MAX = 4
M_REP = 8
TAU_STEP = 1.5


def load_lib_a():
    lib = ctypes.CDLL(SO_A)
    c_dp = ctypes.POINTER(ctypes.c_double)
    c_ip = ctypes.POINTER(ctypes.c_int)
    lib.run_krylov_107_chain.argtypes = [
        ctypes.c_int, ctypes.c_int, ctypes.c_int,
        ctypes.c_double, ctypes.c_double, ctypes.c_double,
        ctypes.c_int, ctypes.c_int, ctypes.c_int, ctypes.c_int,
        ctypes.c_uint64, c_dp, c_dp,
    ]
    lib.run_wave49_st1.argtypes = [
        ctypes.c_int, ctypes.c_int, ctypes.c_int,
        ctypes.c_double, ctypes.c_double, ctypes.c_double,
        ctypes.c_uint64, c_ip, c_dp, c_dp,
    ]
    return lib


def load_lib_b():
    lib = ctypes.CDLL(SO_B)
    c_dp = ctypes.POINTER(ctypes.c_double)
    lib.w57_mc_init.argtypes = [
        c_dp, ctypes.c_int, ctypes.c_int, ctypes.c_int,
        ctypes.c_double, ctypes.c_double, ctypes.c_int, ctypes.c_uint64,
    ]
    lib.w57_mc_step.argtypes = [
        c_dp, ctypes.c_int, ctypes.c_int, ctypes.c_int,
        ctypes.c_double, ctypes.c_double, ctypes.c_int, ctypes.c_uint64,
    ]
    lib.w57_extract_seam_data.argtypes = [
        c_dp, ctypes.c_int, ctypes.c_int, ctypes.c_int,
        c_dp, c_dp, c_dp, c_dp,
    ]
    lib.w57_apply_random_gauge_4d.argtypes = [
        c_dp, ctypes.c_int, ctypes.c_int, ctypes.c_int, ctypes.c_uint64,
    ]
    return lib


def mean_se(arr):
    a = np.asarray(arr, dtype=np.float64)
    a = a[np.isfinite(a)]
    if len(a) == 0:
        return None, None
    m = float(np.mean(a))
    se = float(np.std(a, ddof=1) / math.sqrt(len(a))) if len(a) > 1 else 0.0
    return m, se


def trapz_weights(grid):
    w = np.zeros(len(grid), dtype=np.float64)
    for i in range(len(grid) - 1):
        ds = grid[i + 1] - grid[i]
        w[i] += 0.5 * ds
        w[i + 1] += 0.5 * ds
    return w


# ==============================================================================
# Exact Single-Site Mean m(H) and Covariance C(H) = grad_H m(H) for SU(2), U(1), O(2)
# ==============================================================================
def p4_exact(r):
    if r < 1e-4:
        r2 = r * r
        return 0.25 - r2 / 96.0 + (r2 * r2) / 1536.0
    return float(ive(2, r) / (r * ive(1, r)))


def p2_exact(r):
    if r < 1e-4:
        r2 = r * r
        return 0.5 - r2 / 16.0 + (r2 * r2) / 96.0
    return float(ive(1, r) / (r * ive(0, r)))


def single_site_mean_and_cov(grp, H):
    """Exact conditional mean m(H) and covariance C(H) = grad_H m(H) on S^3 / S^1 / O(2)."""
    if grp == 0:
        r = float(np.linalg.norm(H))
        p = p4_exact(r)
        m = p * H
        if r < 1e-12:
            C = 0.25 * np.eye(4)
        else:
            hhat = H / r
            c_diff = 1.0 - 4.0 * p - (r * p) ** 2
            C = p * np.eye(4) + c_diff * np.outer(hhat, hhat)
        return m, C
    elif grp == 1:
        r = float(np.linalg.norm(H))
        p = p2_exact(r)
        m = p * H
        if r < 1e-12:
            C = 0.5 * np.eye(2)
        else:
            hhat = H / r
            c_diff = 1.0 - 2.0 * p - (r * p) ** 2
            C = p * np.eye(2) + c_diff * np.outer(hhat, hhat)
        return m, C
    else:
        # TRUE O(2) = disjoint S^1 (0,1) U S^1 (2,3) in R^4
        H0, H1 = H[:2], H[2:]
        r0, r1 = float(np.linalg.norm(H0)), float(np.linalg.norm(H1))
        rm = max(r0, r1)
        z0 = float(ive(0, r0)) * math.exp(r0 - rm)
        z1 = float(ive(0, r1)) * math.exp(r1 - rm)
        w0 = z0 / (z0 + z1)
        w1 = 1.0 - w0
        p0, p1 = p2_exact(r0), p2_exact(r1)
        m0, m1 = p0 * H0, p1 * H1
        m = np.concatenate([w0 * m0, w1 * m1])

        # E_s[u u^T] = p_s I_2 + (1 - 2 p_s) hhat_s hhat_s^T
        if r0 < 1e-12:
            E0 = 0.5 * np.eye(2)
        else:
            hh0 = H0 / r0
            E0 = p0 * np.eye(2) + (1.0 - 2.0 * p0) * np.outer(hh0, hh0)
        if r1 < 1e-12:
            E1 = 0.5 * np.eye(2)
        else:
            hh1 = H1 / r1
            E1 = p1 * np.eye(2) + (1.0 - 2.0 * p1) * np.outer(hh1, hh1)

        E_tot = np.zeros((4, 4), dtype=np.float64)
        E_tot[:2, :2] = w0 * E0
        E_tot[2:, 2:] = w1 * E1
        C = E_tot - np.outer(m, m)
        return m, C


def op_norm(M):
    return float(np.linalg.norm(M, ord=2))


# ==============================================================================
# Exp B Core Evaluator: Exact W57-1A Turning-Square Norms & White Dobrushin Row Sum
# ==============================================================================
def evaluate_bipartite_w57_config(O_flat, x_flat, chi0_flat, chi1_flat, Ls, grp, g_eval):
    V = Ls ** 3
    d = 2 if grp == 1 else 4
    O = O_flat.reshape(Ls, Ls, Ls, 3, d, d)
    x = x_flat.reshape(Ls, Ls, Ls, d)
    chi0 = chi0_flat.reshape(Ls, Ls, Ls, 3)
    chi1 = chi1_flat.reshape(Ls, Ls, Ls, 3)

    def get_O(p, mu, sgn):
        """Return O_{p, p + sgn*e_mu}."""
        px, py, pz = p
        if sgn > 0:
            return O[px, py, pz, mu]
        nx = (px - (mu == 0)) % Ls
        ny = (py - (mu == 1)) % Ls
        nz = (pz - (mu == 2)) % Ls
        return O[nx, ny, nz, mu].T

    def shift(p, mu, sgn):
        return (
            (p[0] + sgn * (mu == 0)) % Ls,
            (p[1] + sgn * (mu == 1)) % Ls,
            (p[2] + sgn * (mu == 2)) % Ls,
        )

    # 1. Precompute exact thermalized black-site fields H_j and covariances C(H_j)
    H_blk = np.zeros((Ls, Ls, Ls, d), dtype=np.float64)
    C_blk = np.zeros((Ls, Ls, Ls, d, d), dtype=np.float64)
    C_blk_norm = np.zeros((Ls, Ls, Ls), dtype=np.float64)

    for ix in range(Ls):
        for iy in range(Ls):
            for iz in range(Ls):
                if ((ix + iy + iz) & 1) != 1:
                    continue
                p = (ix, iy, iz)
                h = np.zeros(d, dtype=np.float64)
                for mu in range(3):
                    for sgn in (+1, -1):
                        nb = shift(p, mu, sgn)
                        h += g_eval * (get_O(p, mu, sgn) @ x[nb])
                H_blk[p] = h
                _, C = single_site_mean_and_cov(grp, h)
                C_blk[p] = C
                C_blk_norm[p] = op_norm(C)

    # 2. Check exact SU(2) quaternion identity eta_p = (1 + cos(|a0-a1|/2))/2 on all 3*V squares
    eta_id_err = 0.0
    if grp == 0:
        pdirs = [(0, 1), (0, 2), (1, 2)]
        I4 = np.eye(4)
        for ix in range(Ls):
            for iy in range(Ls):
                for iz in range(Ls):
                    p0 = (ix, iy, iz)
                    for pl, (d1, d2) in enumerate(pdirs):
                        p1 = shift(p0, d1, +1)
                        p2 = shift(p0, d2, +1)
                        Hp = (O[p0][d1] @ O[p1][d2] @ O[p2][d1].T @ O[p0][d2].T)
                        eta_mat = 0.5 * (1.0 + 0.5 * op_norm(I4 + Hp.T))
                        a0 = math.acos(max(-1.0, min(1.0, float(chi0[ix, iy, iz, pl]))))
                        a1 = math.acos(max(-1.0, min(1.0, float(chi1[ix, iy, iz, pl]))))
                        eta_ang = 0.5 * (1.0 + math.cos(0.5 * abs(a0 - a1)))
                        err = abs(eta_mat - eta_ang)
                        if err > eta_id_err:
                            eta_id_err = err

    # 3. Evaluate turning squares & exact white-sublattice Dobrushin row sums at all V/2 white sites
    Id = np.eye(d)
    eta_vals = []
    Np_vals = []
    Np_over_half_eta = []
    Np_over_nocancel = []
    w57_violations = 0

    rho_chord_sites = []
    rho_eff_sites = []
    rho_w57_sites = []
    eta_bar_sites = []
    h_blk_norms = []
    h_eff_norms = []

    D_star = 0.5 * (g_eval ** 2) * (1.0 + (g_eval ** 2) / 8.0)

    for ix in range(Ls):
        for iy in range(Ls):
            for iz in range(Ls):
                if ((ix + iy + iz) & 1) != 0:
                    continue
                i = (ix, iy, iz)
                # Compute #103 tangent field H_i^eff = g sum_{j~i} O_{ij} m(v_{j\i})
                H_eff = np.zeros(d, dtype=np.float64)
                for mu in range(3):
                    for sgn in (+1, -1):
                        j = shift(i, mu, sgn)
                        Oij = get_O(i, mu, sgn)
                        vj = H_blk[j] - g_eval * (Oij.T @ x[i])
                        mj, _ = single_site_mean_and_cov(grp, vj)
                        H_eff += g_eval * (Oij @ mj)
                _, C_i_eff = single_site_mean_and_cov(grp, H_eff)
                h_eff_norms.append(float(np.linalg.norm(H_eff)))

                row_chord = 0.0
                row_eff = 0.0
                eta_sum = 0.0

                # 6 straight neighbors: k = i + 2*sgn*e_mu
                for mu in range(3):
                    for sgn in (+1, -1):
                        j = shift(i, mu, sgn)
                        Oij = get_O(i, mu, sgn)
                        Ojk = get_O(j, mu, sgn)
                        Kik = (g_eval ** 2) * (Oij @ C_blk[j] @ Ojk)
                        row_chord += op_norm(Kik) / float(d)
                        row_eff += op_norm(C_i_eff @ Kik)
                        h_blk_norms.append(float(np.linalg.norm(H_blk[j])))

                # 12 turning neighbors: k = i + s1*e_{m1} + s2*e_{m2} (m1 < m2)
                for m1 in range(3):
                    for m2 in range(m1 + 1, 3):
                        for s1 in (+1, -1):
                            for s2 in (+1, -1):
                                j1 = shift(i, m1, s1)
                                j2 = shift(i, m2, s2)
                                O_ij1 = get_O(i, m1, s1)
                                O_j1k = get_O(j1, m2, s2)
                                O_ij2 = get_O(i, m2, s2)
                                O_j2k = get_O(j2, m1, s1)
                                Hp = O_ij1 @ O_j1k @ O_j2k.T @ O_ij2.T
                                eta_p = 0.5 * (1.0 + 0.5 * op_norm(Id + Hp.T))
                                M2 = (O_ij1 @ C_blk[j1] @ O_j1k) + (O_ij2 @ C_blk[j2] @ O_j2k)
                                Np = op_norm(M2)
                                Kik = (g_eval ** 2) * M2

                                eta_vals.append(eta_p)
                                Np_vals.append(Np)
                                noc = C_blk_norm[j1] + C_blk_norm[j2]
                                if noc > 1e-12:
                                    Np_over_nocancel.append(Np / noc)
                                if grp == 0:
                                    Np_over_half_eta.append(Np / (0.5 * eta_p))
                                    if Np > 0.5 * eta_p + 1e-12:
                                        w57_violations += 1
                                else:
                                    Np_over_half_eta.append(Np / ((2.0 / d) * eta_p))

                                row_chord += op_norm(Kik) / float(d)
                                row_eff += op_norm(C_i_eff @ Kik)
                                eta_sum += eta_p

                eta_bar = eta_sum / 12.0
                eta_bar_sites.append(eta_bar)
                rho_chord_sites.append(row_chord)
                rho_eff_sites.append(row_eff)
                if grp == 0 and D_star < 4.0:
                    r_w57 = (g_eval ** 2) * (6.0 + 24.0 * eta_bar) / (16.0 * (1.0 - 0.25 * D_star))
                else:
                    r_w57 = float("nan")
                rho_w57_sites.append(r_w57)

    return {
        "eta_id_err": eta_id_err,
        "w57_violations": w57_violations,
        "eta_mean": float(np.mean(eta_vals)),
        "eta_q10": float(np.quantile(eta_vals, 0.10)),
        "eta_q90": float(np.quantile(eta_vals, 0.90)),
        "Np_mean": float(np.mean(Np_vals)),
        "Np_max": float(np.max(Np_vals)),
        "Np_over_half_eta_mean": float(np.mean(Np_over_half_eta)),
        "Np_over_nocancel_mean": float(np.mean(Np_over_nocancel)),
        "H_blk_mean": float(np.mean(h_blk_norms)),
        "H_eff_mean": float(np.mean(h_eff_norms)),
        "rho_chord_mean": float(np.mean(rho_chord_sites)),
        "rho_chord_max": float(np.max(rho_chord_sites)),
        "rho_chord_frac_lt1": float(np.mean(np.asarray(rho_chord_sites) < 1.0)),
        "rho_eff_mean": float(np.mean(rho_eff_sites)),
        "rho_eff_max": float(np.max(rho_eff_sites)),
        "rho_eff_frac_lt1": float(np.mean(np.asarray(rho_eff_sites) < 1.0)),
        "rho_w57_mean": float(np.nanmean(rho_w57_sites)) if grp == 0 else None,
        "rho_w57_max": float(np.nanmax(rho_w57_sites)) if grp == 0 else None,
    }


# ==============================================================================
# Mandatory Self-Tests ST1 (Exp A) + ST2 (Exp B)
# ==============================================================================
def run_selftests():
    t0 = time.time()
    lib_a = load_lib_a()
    lib_b = load_lib_b()
    st = {"ST1_krylov_107": {}, "ST2_bipartite_w57": {}, "ALL_PASS": True}

    # --- ST1: Krylov-107 kernel counts, disjointness, incremental H_a tracking ---
    for Nt, Ls in [(10, 4), (18, 4)]:
        for grp, gname in GROUPS:
            cnts = np.zeros(4, dtype=np.int32)
            terr = ctypes.c_double(0.0)
            odiff = ctypes.c_double(0.0)
            lib_a.run_wave49_st1(
                Nt, Ls, grp, 2.30, 0.41, TAU_STEP, 49000 + Nt * 10 + grp,
                cnts.ctypes.data_as(ctypes.POINTER(ctypes.c_int)),
                ctypes.byref(terr), ctypes.byref(odiff),
            )
            assert list(cnts) == [576, 576, 1088, 1088], (Nt, gname, list(cnts))
            assert terr.value < 1e-11 and odiff.value == 0.0, (Nt, gname, terr.value, odiff.value)
            st["ST1_krylov_107"][f"{Nt}x{Ls}^3_{gname}"] = {
                "arc_slab_counts": [int(c) for c in cnts],
                "H_track_err": float(terr.value),
                "other_arc_untouched_err": float(odiff.value),
            }

    # --- ST2: Exact C(H) == grad_H m(H) FD check + 4D gauge invariance + quaternion eta_p ---
    rng = np.random.default_rng(4949)
    for grp, gname in GROUPS:
        d = 2 if grp == 1 else 4
        max_fd = 0.0
        for scale in [0.0, 0.05, 0.8, 3.5, 14.0]:
            H = scale * rng.normal(size=d)
            m0, C0 = single_site_mean_and_cov(grp, H)
            C_fd = np.zeros((d, d), dtype=np.float64)
            eps = 1e-6
            for j in range(d):
                ej = np.zeros(d); ej[j] = eps
                mp, _ = single_site_mean_and_cov(grp, H + ej)
                mm, _ = single_site_mean_and_cov(grp, H - ej)
                C_fd[:, j] = (mp - mm) / (2.0 * eps)
            err = float(np.max(np.abs(C0 - C_fd)))
            if err > max_fd:
                max_fd = err
        assert max_fd < 1e-8, (gname, max_fd)

        # 4D gauge invariance on 4x4^3 thermalized config
        Nt, Ls = 4, 4
        V = Ls ** 3
        n_link_doubles = (1 if grp == 1 else 4) * Nt * V * 4
        U = np.zeros(n_link_doubles, dtype=np.float64)
        lib_b.w57_mc_init(
            U.ctypes.data_as(ctypes.POINTER(ctypes.c_double)),
            Nt, Ls, grp, 2.30, 0.94, 40, 49100 + grp,
        )
        O0 = np.zeros(V * 3 * d * d, dtype=np.float64)
        x0 = np.zeros(V * d, dtype=np.float64)
        c0 = np.zeros(V * 3, dtype=np.float64)
        c1 = np.zeros(V * 3, dtype=np.float64)
        lib_b.w57_extract_seam_data(
            U.ctypes.data_as(ctypes.POINTER(ctypes.c_double)), Nt, Ls, grp,
            O0.ctypes.data_as(ctypes.POINTER(ctypes.c_double)),
            x0.ctypes.data_as(ctypes.POINTER(ctypes.c_double)),
            c0.ctypes.data_as(ctypes.POINTER(ctypes.c_double)),
            c1.ctypes.data_as(ctypes.POINTER(ctypes.c_double)),
        )
        r0 = evaluate_bipartite_w57_config(O0, x0, c0, c1, Ls, grp, 0.94)

        Ug = U.copy()
        lib_b.w57_apply_random_gauge_4d(
            Ug.ctypes.data_as(ctypes.POINTER(ctypes.c_double)), Nt, Ls, grp, 49200 + grp,
        )
        Og = np.zeros_like(O0); xg = np.zeros_like(x0); c0g = np.zeros_like(c0); c1g = np.zeros_like(c1)
        lib_b.w57_extract_seam_data(
            Ug.ctypes.data_as(ctypes.POINTER(ctypes.c_double)), Nt, Ls, grp,
            Og.ctypes.data_as(ctypes.POINTER(ctypes.c_double)),
            xg.ctypes.data_as(ctypes.POINTER(ctypes.c_double)),
            c0g.ctypes.data_as(ctypes.POINTER(ctypes.c_double)),
            c1g.ctypes.data_as(ctypes.POINTER(ctypes.c_double)),
        )
        rg = evaluate_bipartite_w57_config(Og, xg, c0g, c1g, Ls, grp, 0.94)

        ginv_err = max(
            abs(r0["eta_mean"] - rg["eta_mean"]),
            abs(r0["Np_mean"] - rg["Np_mean"]),
            abs(r0["rho_chord_mean"] - rg["rho_chord_mean"]),
            abs(r0["rho_eff_mean"] - rg["rho_eff_mean"]),
        )
        assert ginv_err < 1e-11 and r0["eta_id_err"] < 1e-13 and r0["w57_violations"] == 0
        st["ST2_bipartite_w57"][gname] = {
            "C_grad_fd_err": max_fd,
            "4d_ginv_err": ginv_err,
            "eta_quat_id_err": r0["eta_id_err"],
            "w57_violations": r0["w57_violations"],
        }

    st["elapsed_s"] = round(time.time() - t0, 3)
    return st


# ==============================================================================
# Exp A Worker & Cross-Validated Zero-Bias Krylov Analyzer
# ==============================================================================
def worker_exp_a(args):
    Nt, Ls, grp, b, s, tau, n_therm, n_meas, n_skip, n_or, seed = args
    lib = load_lib_a()
    H_arr = np.zeros((n_meas, 2), dtype=np.float64)
    delta_arr = np.zeros((n_meas, N_RAD, 2, M_REP, K_MAX), dtype=np.float64)
    lib.run_krylov_107_chain(
        Nt, Ls, grp, b, s, tau, n_therm, n_meas, n_skip, n_or, seed,
        H_arr.ctypes.data_as(ctypes.POINTER(ctypes.c_double)),
        delta_arr.ctypes.data_as(ctypes.POINTER(ctypes.c_double)),
    )
    return H_arr, delta_arr


def chain_krylov_stats(H_c, d_c_rad):
    """For one chain c and one slab radius R (d_c_rad shape: (n_meas, 2, M_REP, K_MAX)):
    Computes:
      - F, G, X centered (n_meas,)
      - d0_bar, d1_bar, d_bar centered (n_meas, K_MAX)
      - G_real (K_MAX, K_MAX) = Cov(d_bar)
      - G_unb  (K_MAX, K_MAX) = exact all-pairs U-statistic Gram matrix (MC variance subtracted!)
      - b_vec  (K_MAX,)       = Cov(X, d_bar)
      - VarX, fourCs
    """
    H0 = H_c[:, 0]
    H1 = H_c[:, 1]
    F = H0 - np.mean(H0)
    G = H1 - np.mean(H1)
    X = F + G
    n = len(X)
    VarX = float(np.mean(X * X))  # consistent with sample L^2 norm
    fourCs = 4.0 * float(np.mean(F * G))

    d0 = d_c_rad[:, 0, :, :]  # (n, M, K)
    d1 = d_c_rad[:, 1, :, :]  # (n, M, K)
    d0_bar = np.mean(d0, axis=1)  # (n, K)
    d1_bar = np.mean(d1, axis=1)  # (n, K)
    d0_c = d0_bar - np.mean(d0_bar, axis=0)
    d1_c = d1_bar - np.mean(d1_bar, axis=0)
    d_c = d0_c + d1_c

    G_real = (d_c.T @ d_c) / float(n)
    b_vec = (d_c.T @ X) / float(n)

    # Exact within-config sample covariance S^(a) averaged over configs:
    # Bias = (1/M) * (mean_im S^(0)_im + mean_im S^(1)_im)
    e0 = d0 - d0_bar[:, None, :]  # (n, M, K)
    e1 = d1 - d1_bar[:, None, :]
    S0 = np.einsum("nmi,nmj->ij", e0, e0) / float(n * (M_REP - 1))
    S1 = np.einsum("nmi,nmj->ij", e1, e1) / float(n * (M_REP - 1))
    bias = (S0 + S1) / float(M_REP)
    G_unb = 0.5 * ((G_real - bias) + (G_real - bias).T)
    return {
        "F": F, "G": G, "X": X, "d0_c": d0_c, "d1_c": d1_c,
        "VarX": VarX, "fourCs": fourCs,
        "G_real": G_real, "G_unb": G_unb, "b_vec": b_vec,
    }


def psd_project(A, floor_rel=1e-6):
    w, V = np.linalg.eigh(0.5 * (A + A.T))
    floor = max(1e-10, floor_rel * float(np.max(np.abs(w))))
    w_clip = np.maximum(w, floor)
    return (V * w_clip) @ V.T


def eval_cv_krylov(stats_list, K):
    """Leave-one-chain-out CV evaluation for Krylov order K in {1, 2, 3, 4}.
    Uses well-conditioned ridge/shrinkage weights so near-zero decayed higher Krylov
    modes on SU(2) never invert MC noise!
    Returns per-chain arrays: (I_tele_unb, I_kryl_unb, I_kryl_real_M8, worst_eq1_err)."""
    n_ch = len(stats_list)
    I_tele = np.zeros(n_ch, dtype=np.float64)
    I_unb = np.zeros(n_ch, dtype=np.float64)
    I_real = np.zeros(n_ch, dtype=np.float64)
    worst_eq1 = 0.0
    ones = np.ones(K, dtype=np.float64)

    for c in range(n_ch):
        # Train on chains != c
        Gr_tr = np.mean([stats_list[j]["G_real"][:K, :K] for j in range(n_ch) if j != c], axis=0)
        Gu_tr = np.mean([stats_list[j]["G_unb"][:K, :K] for j in range(n_ch) if j != c], axis=0)
        b_tr = np.mean([stats_list[j]["b_vec"][:K] for j in range(n_ch) if j != c], axis=0)

        # Well-conditioned constructive weights c_real (strictly minimizing realized M=8 residual!)
        reg_r = max(1e-10, 1e-4 * float(np.trace(Gr_tr)) / K)
        c_real = np.linalg.solve(Gr_tr + reg_r * np.eye(K), b_tr)

        # Optimal M -> inf Krylov weights with shrinkage toward telescoping 1_K:
        # Minimize c^T Gu_psd c - 2 b^T c + lam * ||c - 1_K||^2, where lam is selected
        # strictly by inner LOO-CV over the remaining (n_ch - 1) training chains!
        tr_idx = [j for j in range(n_ch) if j != c]
        tr_scale = max(1e-8, float(np.trace(Gr_tr)) / K)
        best_lam = 1.0
        best_val = float("inf")
        for lam_rel in [0.005, 0.02, 0.05, 0.15, 0.5, 2.0, 10.0, 1e4]:
            lam = lam_rel * tr_scale
            val_sum = 0.0
            for j_val in tr_idx:
                Gu_in = np.mean([stats_list[u]["G_unb"][:K, :K] for u in tr_idx if u != j_val], axis=0)
                b_in = np.mean([stats_list[u]["b_vec"][:K] for u in tr_idx if u != j_val], axis=0)
                A_in = psd_project(Gu_in, floor_rel=1e-3) + lam * np.eye(K)
                cj = np.linalg.solve(A_in, b_in + lam * ones)
                Gu_v = stats_list[j_val]["G_unb"][:K, :K]
                b_v = stats_list[j_val]["b_vec"][:K]
                val_sum += stats_list[j_val]["VarX"] - 2.0 * float(b_v @ cj) + float(cj @ Gu_v @ cj)
            if val_sum < best_val:
                best_val = val_sum
                best_lam = lam
        A_tr = psd_project(Gu_tr, floor_rel=1e-3) + best_lam * np.eye(K)
        c_unb = np.linalg.solve(A_tr, b_tr + best_lam * ones)

        # Evaluate on held-out chain c
        st_c = stats_list[c]
        Vx = st_c["VarX"]
        bc = st_c["b_vec"][:K]
        Guc = st_c["G_unb"][:K, :K]

        # 1. Plain telescoping (c = 1_K, exact zero-bias #107 Eq. 4 at 2T = 2*K*tau)
        I_tele[c] = Vx - 2.0 * float(bc @ ones) + float(ones @ Guc @ ones)
        # 2. Krylov-optimized exact zero-bias M -> inf (inner-CV shrinkage-stabilized!)
        I_unb[c] = Vx - 2.0 * float(bc @ c_unb) + float(c_unb @ Guc @ c_unb)
        # 3. Realized explicit finite-M=8 constructive trial (strict upper bound + exact #107 Eq. 1!)
        F = st_c["F"]; G = st_c["G"]; X = st_c["X"]
        r0 = st_c["d0_c"][:, :K] @ c_real
        r1 = st_c["d1_c"][:, :K] @ c_real
        lhs = float(np.mean((X - r0 - r1) ** 2))
        Cs_eff = float(np.mean((F - r0) * (G - r1)))
        rhs = 4.0 * Cs_eff + float(np.mean(((F - r0) - (G - r1)) ** 2))
        err = abs(lhs - rhs) / max(1.0, abs(lhs))
        if err > worst_eq1:
            worst_eq1 = err
        I_real[c] = lhs

    return I_tele, I_unb, I_real, worst_eq1


def run_exp_a(pool):
    t0 = time.time()
    n_chains = 12
    n_therm = 120
    n_meas = 220
    n_skip = 3
    n_or = 1
    b = 2.30
    w_s = trapz_weights(S_GRID)

    lattices = [(10, 4), (18, 4)]
    summaries = {}
    rows = []
    worst_eq1_global = 0.0

    for Nt, Ls in lattices:
        lat_name = f"{Nt}x{Ls}^3"
        for grp, gname in GROUPS:
            skey = f"{lat_name}_b{b:.2f}_{gname}"
            int_VarX = np.zeros(n_chains, dtype=np.float64)
            int_4Cs = np.zeros(n_chains, dtype=np.float64)
            int_tele = {(ir, K): np.zeros(n_chains) for ir in range(N_RAD) for K in range(1, K_MAX + 1)}
            int_unb  = {(ir, K): np.zeros(n_chains) for ir in range(N_RAD) for K in range(1, K_MAX + 1)}
            int_real = {(ir, K): np.zeros(n_chains) for ir in range(N_RAD) for K in range(1, K_MAX + 1)}
            E1Y = 0.0

            for is_idx, s in enumerate(S_GRID):
                tp = time.time()
                tasks = [
                    (Nt, Ls, grp, b, s, TAU_STEP, n_therm, n_meas, n_skip, n_or,
                     690000 + Nt * 10000 + grp * 1000 + is_idx * 100 + cid * 13)
                    for cid in range(n_chains)
                ]
                ch_out = list(pool.map(worker_exp_a, tasks))

                Y_means = [float(np.mean(h[:, 0] + h[:, 1])) for h, _ in ch_out]
                if abs(s - 1.0) < 1e-9:
                    E1Y = float(np.mean(Y_means))

                # Base stats (VarX, 4Cs) from ir=0 (identical H)
                st0 = [chain_krylov_stats(h, dl[:, 0]) for h, dl in ch_out]
                VarX_c = np.array([x["VarX"] for x in st0])
                fCs_c = np.array([x["fourCs"] for x in st0])
                int_VarX += w_s[is_idx] * VarX_c
                int_4Cs += w_s[is_idx] * fCs_c

                pt_rad = {}
                pt_eq1 = 0.0
                for ir in range(N_RAD):
                    R = ir + 1
                    st_r = st0 if ir == 0 else [chain_krylov_stats(h, dl[:, ir]) for h, dl in ch_out]
                    k_dict = {}
                    for K in range(1, K_MAX + 1):
                        it_c, iu_c, ir_c, eq1 = eval_cv_krylov(st_r, K)
                        if eq1 > pt_eq1: pt_eq1 = eq1
                        if eq1 > worst_eq1_global: worst_eq1_global = eq1
                        int_tele[(ir, K)] += w_s[is_idx] * it_c
                        int_unb[(ir, K)]  += w_s[is_idx] * iu_c
                        int_real[(ir, K)] += w_s[is_idx] * ir_c
                        tm, tse = mean_se(it_c / VarX_c)
                        um, use = mean_se(iu_c / VarX_c)
                        rm, rse = mean_se(ir_c / VarX_c)
                        k_dict[f"K={K}"] = {
                            "tele_frac": tm, "tele_frac_se": tse,
                            "kryl_unb_frac": um, "kryl_unb_frac_se": use,
                            "kryl_real_M8_frac": rm, "kryl_real_M8_frac_se": rse,
                        }
                    pt_rad[f"R={R}"] = k_dict

                vx_m, vx_se = mean_se(VarX_c)
                fc_m, fc_se = mean_se(fCs_c)
                rows.append({
                    "lattice": lat_name, "b": b, "group": gname, "s": s,
                    "VarX": vx_m, "VarX_se": vx_se,
                    "four_Cs": fc_m, "four_Cs_se": fc_se,
                    "four_Cs_frac": fc_m / vx_m,
                    "eq1_worst_err": pt_eq1,
                    "slabs": pt_rad,
                    "elapsed_s": round(time.time() - tp, 2),
                })

            iv_m, iv_se = mean_se(int_VarX)
            ic_m, ic_se = mean_se(int_4Cs)
            icf_m, icf_se = mean_se(int_4Cs / int_VarX)
            rad_sum = {}
            for ir in range(N_RAD):
                R = ir + 1
                kd = {}
                for K in range(1, K_MAX + 1):
                    tm, tse = mean_se(int_tele[(ir, K)] / int_VarX)
                    um, use = mean_se(int_unb[(ir, K)] / int_VarX)
                    rm, rse = mean_se(int_real[(ir, K)] / int_VarX)
                    kd[f"K={K}"] = {
                        "2T_tele": 2.0 * K * TAU_STEP,
                        "tele_unb_frac": tm, "tele_unb_frac_se": tse,
                        "kryl_unb_frac": um, "kryl_unb_frac_se": use,
                        "kryl_real_M8_frac": rm, "kryl_real_M8_frac_se": rse,
                    }
                rad_sum[f"R={R}"] = kd

            summaries[skey] = {
                "lattice": lat_name, "b": b, "group": gname, "E1Y": E1Y,
                "int_VarX": iv_m, "int_VarX_se": iv_se,
                "int_4Cs": ic_m, "int_4Cs_se": ic_se,
                "int_4Cs_frac": icf_m, "int_4Cs_frac_se": icf_se,
                "slabs": rad_sum,
            }
            for R in [1, 2]:
                dR = rad_sum[f"R={R}"]
                s_u = " -> ".join(f"{100*dR[f'K={K}']['kryl_unb_frac']:+5.2f}±{100*dR[f'K={K}']['kryl_unb_frac_se']:.2f}%" for K in range(1, 5))
                s_r = " -> ".join(f"{100*dR[f'K={K}']['kryl_real_M8_frac']:5.2f}%" for K in range(1, 5))
                s_t = " -> ".join(f"{100*dR[f'K={K}']['tele_unb_frac']:+5.2f}%" for K in range(1, 5))
                print(
                    f"[Exp A] {skey:22s} R={R} | 4Cs={100*icf_m:+5.2f}% | "
                    f"Tele(K1..4): {s_t} | Kryl_unb: {s_u} | Real_M8: {s_r}",
                    flush=True,
                )

    return {
        "elapsed_s": round(time.time() - t0, 2),
        "n_chains": n_chains, "n_meas": n_meas, "M_rep": M_REP, "tau": TAU_STEP,
        "s_grid": S_GRID, "eq1_worst_rel_err": worst_eq1_global,
        "series_summaries": summaries, "rows": rows,
    }


# ==============================================================================
# Exp B Worker & Runner: Real-4D Bipartite Thm W57-1A Lab
# ==============================================================================
def worker_exp_b(args):
    Nt, Ls, grp, b, g_seam, n_therm, n_meas, n_skip, seed = args
    lib = load_lib_b()
    V = Ls ** 3
    d = 2 if grp == 1 else 4
    n_link_doubles = (1 if grp == 1 else 4) * Nt * V * 4

    U = np.zeros(n_link_doubles, dtype=np.float64)
    O = np.zeros(V * 3 * d * d, dtype=np.float64)
    x = np.zeros(V * d, dtype=np.float64)
    chi0 = np.zeros(V * 3, dtype=np.float64)
    chi1 = np.zeros(V * 3, dtype=np.float64)

    lib.w57_mc_init(
        U.ctypes.data_as(ctypes.POINTER(ctypes.c_double)),
        Nt, Ls, grp, b, g_seam, n_therm, seed,
    )
    recs = []
    for im in range(n_meas):
        if im > 0:
            lib.w57_mc_step(
                U.ctypes.data_as(ctypes.POINTER(ctypes.c_double)),
                Nt, Ls, grp, b, g_seam, n_skip, seed + 77777 * im,
            )
        lib.w57_extract_seam_data(
            U.ctypes.data_as(ctypes.POINTER(ctypes.c_double)), Nt, Ls, grp,
            O.ctypes.data_as(ctypes.POINTER(ctypes.c_double)),
            x.ctypes.data_as(ctypes.POINTER(ctypes.c_double)),
            chi0.ctypes.data_as(ctypes.POINTER(ctypes.c_double)),
            chi1.ctypes.data_as(ctypes.POINTER(ctypes.c_double)),
        )
        recs.append(evaluate_bipartite_w57_config(O, x, chi0, chi1, Ls, grp, g_seam))
    return recs


def run_exp_b(pool):
    t0 = time.time()
    Nt, Ls = 8, 6
    n_chains = 12
    n_meas = 3  # 36 independent thermalized 4D configs per point!
    n_therm = 220
    n_skip = 30

    specs = [
        (2.30, 0.7305),
        (2.30, 0.9400),
        (2.30, 1.2000),
        (2.30, 2.3000),
        (3.00, 0.9400),
        (3.00, 3.0000),
        (4.00, 4.0000),
    ]
    rows = []
    total_w57_viol = 0
    worst_eta_id = 0.0

    for si, (b, g_seam) in enumerate(specs):
        for grp, gname in GROUPS:
            tp = time.time()
            tasks = [
                (Nt, Ls, grp, b, g_seam, n_therm, n_meas, n_skip,
                 790000 + si * 10000 + grp * 1000 + cid * 19)
                for cid in range(n_chains)
            ]
            ch_recs = list(pool.map(worker_exp_b, tasks))

            def agg(key):
                vals = [np.mean([r[key] for r in ch]) for ch in ch_recs if ch[0][key] is not None]
                return mean_se(vals)

            tot_v = sum(r["w57_violations"] for ch in ch_recs for r in ch)
            total_w57_viol += tot_v
            e_id = max(r["eta_id_err"] for ch in ch_recs for r in ch)
            if e_id > worst_eta_id:
                worst_eta_id = e_id

            eta_m, eta_se = agg("eta_mean")
            np_m, np_se = agg("Np_mean")
            npx_m, npx_se = agg("Np_max")
            npe_m, npe_se = agg("Np_over_half_eta_mean")
            npnc_m, npnc_se = agg("Np_over_nocancel_mean")
            hb_m, hb_se = agg("H_blk_mean")
            he_m, he_se = agg("H_eff_mean")
            rc_m, rc_se = agg("rho_chord_mean")
            rcx_m, rcx_se = agg("rho_chord_max")
            rcf_m, rcf_se = agg("rho_chord_frac_lt1")
            re_m, re_se = agg("rho_eff_mean")
            rex_m, rex_se = agg("rho_eff_max")
            ref_m, ref_se = agg("rho_eff_frac_lt1")
            rw_m, rw_se = agg("rho_w57_mean")
            rwx_m, rwx_se = agg("rho_w57_max")

            row = {
                "lattice": f"{Nt}x{Ls}^3", "b": b, "g_seam": g_seam,
                "group": gname, "grp_id": grp, "n_configs": n_chains * n_meas,
                "w57_violations": tot_v, "eta_quat_id_err": e_id,
                "eta_mean": eta_m, "eta_se": eta_se,
                "Np_mean": np_m, "Np_se": np_se, "Np_max": npx_m,
                "Np_over_bound_mean": npe_m, "Np_over_bound_se": npe_se,
                "Np_over_nocancel_mean": npnc_m, "Np_over_nocancel_se": npnc_se,
                "H_blk_mean": hb_m, "H_eff_mean": he_m,
                "rho_chord_mean": rc_m, "rho_chord_se": rc_se,
                "rho_chord_max": rcx_m, "rho_chord_max_se": rcx_se,
                "rho_chord_frac_lt1": rcf_m,
                "rho_eff_mean": re_m, "rho_eff_se": re_se,
                "rho_eff_max": rex_m, "rho_eff_max_se": rex_se,
                "rho_eff_frac_lt1": ref_m,
                "rho_w57_mean": rw_m, "rho_w57_max": rwx_m,
                "elapsed_s": round(time.time() - tp, 2),
            }
            rows.append(row)
            rw_str = f"{rw_m:.3f}" if rw_m is not None else "  N/A"
            print(
                f"[Exp B] 8x6^3 b={b:.2f} g={g_seam:6.4f} {gname:9s} | "
                f"eta={eta_m:.4f} Np={np_m:.4f} (Np/bd={npe_m:.3f}, canc={npnc_m:.3f}) | "
                f"rho_chord={rc_m:.3f} (max {rcx_m:.3f}, <1:{100*rcf_m:5.1f}%) | "
                f"rho_eff={re_m:.3f} (max {rex_m:.3f}, <1:{100*ref_m:5.1f}%) | "
                f"W57={rw_str} ({row['elapsed_s']:.1f}s)",
                flush=True,
            )

    return {
        "elapsed_s": round(time.time() - t0, 2),
        "n_chains": n_chains, "n_meas_per_chain": n_meas,
        "total_w57_violations": total_w57_viol,
        "worst_eta_quat_id_err": worst_eta_id,
        "rows": rows,
    }


def main():
    t_all = time.time()
    print("=== Wave 49 Part 2: Running Mandatory Self-Tests ST1 + ST2 ===", flush=True)
    st = run_selftests()
    print(f"SELFTESTS ALL_PASS={st['ALL_PASS']} in {st['elapsed_s']:.2f}s", flush=True)
    for k, v in st["ST1_krylov_107"].items():
        print(f"  ST1 {k:17s}: counts={v['arc_slab_counts']} track_err={v['H_track_err']:.1e} other_arc={v['other_arc_untouched_err']:.1e}", flush=True)
    for k, v in st["ST2_bipartite_w57"].items():
        print(f"  ST2 {k:9s}: C_fd={v['C_grad_fd_err']:.1e} 4d_ginv={v['4d_ginv_err']:.1e} eta_id={v['eta_quat_id_err']:.1e} viol={v['w57_violations']}", flush=True)

    ctx = multiprocessing.get_context("spawn")
    with ProcessPoolExecutor(max_workers=12, mp_context=ctx) as pool:
        print("\n=== Wave 49 Exp B: Real-4D Bipartite Thm W57-1A & White-Sublattice Dobrushin Lab ===", flush=True)
        eb = run_exp_b(pool)
        print(f"Exp B complete in {eb['elapsed_s']:.2f}s! (total W57 violations={eb['total_w57_violations']}, eta_id={eb['worst_eta_quat_id_err']:.2e})", flush=True)

        print("\n=== Wave 49 Exp A: Constructive #107 Heat-Bath Krylov Trials (K = 1..4, R = 1, 2) ===", flush=True)
        ea = run_exp_a(pool)
        print(f"Exp A complete in {ea['elapsed_s']:.2f}s! (worst #107 Eq.1 err={ea['eq1_worst_rel_err']:.2e})", flush=True)

    out = {
        "wave": 49,
        "status": "COMPLETE_EMPIRICAL_DIAGNOSTIC",
        "total_elapsed_s": round(time.time() - t_all, 2),
        "selftests": st,
        "exp_a_krylov_107": ea,
        "exp_b_bipartite_w57": eb,
    }
    with open(OUT_JSON, "w") as f:
        json.dump(out, f, indent=2)
    print(f"\nALL DONE in {out['total_elapsed_s']:.1f}s -> {OUT_JSON}", flush=True)


if __name__ == "__main__":
    main()
