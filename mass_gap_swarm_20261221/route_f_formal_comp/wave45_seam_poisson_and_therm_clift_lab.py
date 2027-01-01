#!/usr/bin/env python3
"""
wave45_seam_poisson_and_therm_clift_lab.py

Wave 45 Part 2 — Two Brand-New 12-Core Pillar-4 Empirical Diagnostic Labs:
  - Exp A: First-ever direct 4D numerical test of OpenAI #100 (WILSON_SEAM_POISSON.md)
           Local Trial-Function Variational Functional I(h) under BOTH:
             * Single-Link Heat-Bath Generator (J = 3)
             * Weighted Scalar Diffusion Generator (J = 3b)
           on 6x3^3 and 8x4^3 at b in {2.30, 4.00} across SU(2), KT-1 U(1),
           and KT-2 TRUE O(2), s in {0.0, 0.114, 0.20, 0.234, 0.41, 0.65, 1.00},
           nested local gauge-invariant Wilson-loop bases R = 0 (1 fn), R = 1 (4 fns),
           R = 2 (8 fns), exact 12-fold leave-one-chain-out CV (zero overfitting!),
           and exact #100 Eq. (5) verification (< 1e-12).
  - Exp B: Thermalized Weak-Coupling Scaling of C_lift(V_therm; b) vs 4.0000 on 4^4 -> 2^4
           (b in {2.30, 4.00, 8.00, 16.00}, kappa = 2.5*b) for BOTH polar ape2(1/4)
           and str2, SU(2) vs KT-1 U(1), using EXACT Nishimori soft-pinned marginal
           sampling V_therm ~ nu_{b,kappa} (8 independent V_therm x 6 parallel exact
           reversible MALA chains = 768 chains, min_acc >= 98.0%).

All results are strictly EMPIRICAL DIAGNOSTIC (clearly separated from PROVED Lean 4 theorems).
Strictly confined to /Users/thomasdifiore/unifiedtheory/mass_gap_swarm_20261221/route_f_formal_comp/.
"""

import ctypes
import json
import os
import sys
import time
from concurrent.futures import ThreadPoolExecutor

import numpy as np
from scipy.special import ive

os.environ.setdefault("OPENBLAS_NUM_THREADS", "1")
os.environ.setdefault("OMP_NUM_THREADS", "1")
os.environ.setdefault("VECLIB_MAXIMUM_THREADS", "1")

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
import wave40_sphaleron_and_score_lab as w40

c_dbl_p = ctypes.POINTER(ctypes.c_double)

# Load compiled C shared libraries
lib_sp = ctypes.CDLL(os.path.join(HERE, "_wave45_seam_poisson_kernel.so"))
lib_sp.test_bessel_ratios.argtypes = [ctypes.c_int, c_dbl_p, c_dbl_p, c_dbl_p]
lib_sp.run_selftest_st1.argtypes = [
    ctypes.c_int, ctypes.c_int, ctypes.c_int, ctypes.c_double, ctypes.c_double,
    ctypes.c_int, ctypes.c_int, ctypes.c_uint64,
    c_dbl_p, c_dbl_p, c_dbl_p, c_dbl_p,
]
lib_sp.run_seam_poisson_chain.argtypes = [
    ctypes.c_int, ctypes.c_int, ctypes.c_int, ctypes.c_double, ctypes.c_double,
    ctypes.c_int, ctypes.c_int, ctypes.c_int, ctypes.c_int, ctypes.c_uint64,
    c_dbl_p, c_dbl_p,
]

lib_cl = ctypes.CDLL(os.path.join(HERE, "_wave45_therm_clift_kernel.so"))
lib_cl.wave45_clift_st2.argtypes = [c_dbl_p]
lib_cl.wave45_clift_run_chain.argtypes = [
    ctypes.c_int, ctypes.c_int, ctypes.c_int,
    ctypes.c_double, ctypes.c_double,
    ctypes.c_double, ctypes.c_int, ctypes.c_int, ctypes.c_int,
    ctypes.c_uint64, ctypes.c_uint64,
    c_dbl_p, c_dbl_p, c_dbl_p,
]


def jackknife_se(vals: np.ndarray) -> float:
    n = len(vals)
    if n < 2:
        return 0.0
    m = float(np.mean(vals))
    return float(np.sqrt(((n - 1.0) / n) * np.sum((vals - m) ** 2)))


def mean_se(vals: np.ndarray):
    vals = np.asarray(vals, dtype=np.float64)
    m = float(np.mean(vals))
    se = float(np.std(vals, ddof=1) / np.sqrt(len(vals))) if len(vals) > 1 else 0.0
    return m, se


def fft_autocorr(x: np.ndarray, mean_val: float, max_lag: int) -> np.ndarray:
    n = len(x)
    xc = x - mean_val
    nfft = 1 << (2 * n - 1).bit_length()
    f = np.fft.rfft(xc, n=nfft)
    ac = np.fft.irfft(f * np.conj(f), n=nfft)[: max_lag + 1]
    ac /= np.arange(n, n - max_lag - 1, -1, dtype=np.float64)
    return ac


def integrate_acf(acf: np.ndarray, dt: float):
    c0 = float(acf[0])
    if c0 <= 1e-18:
        return 0.0, 0.0, 0.0
    max_lag = len(acf) - 1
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


# =============================================================================
# Mandatory Self-Tests ST1 (Exp A) and ST2 (Exp B)
# =============================================================================
def run_mandatory_selftests() -> dict:
    print("=" * 88)
    print("RUNNING MANDATORY SELF-TESTS ST1 (Exp A) & ST2 (Exp B)")
    print("=" * 88)
    t0 = time.time()

    # ST1A: Bessel ratios
    xs = np.array([0.0, 1e-8, 1e-4, 0.01, 0.5, 2.0, 3.99, 4.01, 8.0, 9.99, 10.01, 25.0, 60.0], dtype=np.float64)
    u0 = np.zeros_like(xs); u2 = np.zeros_like(xs)
    lib_sp.test_bessel_ratios(len(xs), xs.ctypes.data_as(c_dbl_p), u0.ctypes.data_as(c_dbl_p), u2.ctypes.data_as(c_dbl_p))
    ref_u0 = np.array([0.0 if x == 0 else ive(1, x) / ive(0, x) for x in xs])
    ref_u2 = np.array([0.0 if x == 0 else ive(2, x) / ive(1, x) for x in xs])
    bessel_u0_err = float(np.max(np.abs(u0 - ref_u0)))
    bessel_u2_err = float(np.max(np.abs(u2 - ref_u2)))
    assert bessel_u0_err < 1e-12 and bessel_u2_err < 1e-9

    # ST1B: Single-config 4D gauge invariance + brute-force full-lattice FD u_diff + MC HB reference
    st1_groups = {}
    for grp, gname in [(0, "SU(2)"), (1, "U(1)"), (2, "TRUE_O(2)")]:
        r0 = np.zeros(184); r1 = np.zeros(184); ud_bf = np.zeros(8); uh_mc = np.zeros(8)
        lib_sp.run_selftest_st1(
            6, 3, grp, 2.30, 0.41, 25, 40, 45001 + grp,
            r0.ctypes.data_as(c_dbl_p), r1.ctypes.data_as(c_dbl_p),
            ud_bf.ctypes.data_as(c_dbl_p), uh_mc.ctypes.data_as(c_dbl_p),
        )
        ginv_h = float(np.max(np.abs(r0[0:8] - r1[0:8]) / (1.0 + np.abs(r0[0:8]))))
        ginv_gd = float(np.max(np.abs(r0[8:16] - r1[8:16]) / (1.0 + np.abs(r0[8:16]))))
        ginv_ud = float(np.max(np.abs(r0[16:24] - r1[16:24]) / (1.0 + np.abs(r0[16:24]))))
        ginv_gh = float(np.max(np.abs(r0[96:104] - r1[96:104]) / (1.0 + np.abs(r0[96:104]))))
        ginv_uh = float(np.max(np.abs(r0[104:112] - r1[104:112]) / (1.0 + np.abs(r0[104:112]))))
        ud_vs_bf = float(np.max(np.abs(r0[16:24] - ud_bf) / (1.0 + np.abs(ud_bf))))
        uh_corr = float(np.corrcoef(r0[104:112], uh_mc)[0, 1])
        assert ginv_h < 1e-13 and ginv_gd < 1e-13 and ginv_gh < 1e-12
        assert ginv_ud < 1e-5 and ud_vs_bf < 5e-5
        assert ginv_uh < (5e-4 if grp == 0 else 1e-12)
        assert uh_corr > 0.99
        st1_groups[gname] = {
            "ginv_h": ginv_h, "ginv_g_diff": ginv_gd, "ginv_u_diff": ginv_ud,
            "ginv_g_hb": ginv_gh, "ginv_u_hb": ginv_uh,
            "u_diff_vs_bruteforce_fd": ud_vs_bf, "u_hb_vs_mc40_corr": uh_corr,
        }
        print(
            f"  ST1-{gname:9s}: ginv(h/gd/gh)={ginv_h:.1e}/{ginv_gd:.1e}/{ginv_gh:.1e} | "
            f"u_diff_FD={ud_vs_bf:.2e} | ginv(u_hb)={ginv_uh:.2e} | u_hb_MC_corr={uh_corr:.5f}"
        )

    # ST1C: Exact algebraic #100 Eq. (5) identity (< 1e-12) verified on real chain data
    buf = np.zeros((40, 184), dtype=np.float64)
    aux = np.zeros(4, dtype=np.float64)
    lib_sp.run_seam_poisson_chain(6, 3, 0, 2.30, 0.41, 30, 40, 2, 1, 45999,
                                  buf.ctypes.data_as(c_dbl_p), aux.ctypes.data_as(c_dbl_p))
    Y = 2.30 * buf[:, 0]
    X = Y - Y.mean()
    eq5_errs = {}
    for mode, gi, ui, ei, J in [("DIFF", 8, 16, 24, 3.0 * 2.30), ("HB", 96, 104, 112, 3.0)]:
        g = buf[:, gi:gi+8]; u = buf[:, ui:ui+8]
        E = buf[:, ei:ei+64].reshape(40, 8, 8).mean(axis=0)
        max_e = 0.0
        for eta in [1e-6 * J, 0.02 * J, 0.10 * J]:
            phi = u + 2.0 * eta * g
            v = (X[:, None] * phi).mean(axis=0)
            M = (phi.T @ phi) / 40.0 + (eta ** 2) * (g.T @ g) / 40.0 + 2.0 * (eta ** 3) * E
            t = np.linalg.solve(M + 1e-14 * np.eye(8), v)
            lhs = float(np.mean((X - phi @ t) ** 2) + (eta ** 2) * (np.mean((g @ t) ** 2) + 2.0 * eta * (t @ E @ t)))
            rhs = float(np.mean(X ** 2) - (2.0 * (t @ v) - t @ M @ t))
            max_e = max(max_e, abs(lhs - rhs) / float(np.mean(X ** 2)))
        assert max_e < 1e-12
        eq5_errs[mode] = max_e
    print(f"  ST1-Eq5 exact identity max rel err: DIFF={eq5_errs['DIFF']:.2e}, HB={eq5_errs['HB']:.2e}")

    # ST2: Exp B FD gradients & coarse scores for all 3 pin_modes (0, 1, 2) on SU(2) and U(1)
    st2_arr = np.zeros(12, dtype=np.float64)
    lib_cl.wave45_clift_st2(st2_arr.ctypes.data_as(c_dbl_p))
    st2_labels = [
        "SU2_F_pol", "SU2_F_lin", "SU2_F_str2", "SU2_sc_pol", "SU2_sc_lin", "SU2_sc_str2",
        "U1_F_pol",  "U1_F_lin",  "U1_F_str2",  "U1_sc_pol",  "U1_sc_lin",  "U1_sc_str2",
    ]
    st2_dict = {k: float(v) for k, v in zip(st2_labels, st2_arr)}
    assert float(np.max(st2_arr)) < 1e-6
    print(f"  ST2 max FD error across all 12 checks (SU2/U1 x pol/lin/str2 x F/score): {np.max(st2_arr):.3e}")
    print(f"ALL MANDATORY SELF-TESTS PASSED in {time.time() - t0:.2f}s!\n")

    return {
        "bessel_u0_err": bessel_u0_err,
        "bessel_u2_err": bessel_u2_err,
        "st1_groups": st1_groups,
        "st1_eq5_rel_err": eq5_errs,
        "st2_clift_fd": st2_dict,
        "st2_max_err": float(np.max(st2_arr)),
        "ALL_SELFTESTS_PASS": True,
    }


# =============================================================================
# EXP A: Direct 4D Numerical Test of OpenAI #100 (WILSON_SEAM_POISSON.md)
# =============================================================================
def analyze_exp_a_point(chain_bufs: list, aux_list: list, b: float) -> dict:
    """
    Given C = 12 independent chain buffers of shape (n_meas, 184), computes:
      - Mean Y, Var_s(Y), bulk/seam plaquettes, O(2) Alice frac
      - IBP self-adjointness check for BOTH Diffusion and Heat-Bath
      - Exact 12-fold leave-one-chain-out CV for I_loc^{(R)}(s; eta) and I_loc^{(R)}/Var_s(Y)
        for R in {0 (1 fn), 1 (4 fns), 2 (8 fns)} and eta/J in {1e-6, 0.02, 0.10}
      - Exact in-sample comparison + per-chain I_cv vectors (for exact s-integration SEs!)
    """
    C = len(chain_bufs)
    nm = chain_bufs[0].shape[0]
    Ys = [b * buf[:, 0] for buf in chain_bufs]
    chain_EY = np.array([float(np.mean(y)) for y in Ys])
    EY_all, EY_se = mean_se(chain_EY)

    # Unbiased per-chain Var_s(Y) using leave-one-chain-out global mean (matches CV!)
    chain_VarY = np.empty(C, dtype=np.float64)
    for c in range(C):
        ybar_tr = float(np.mean(np.delete(chain_EY, c)))
        chain_VarY[c] = float(np.mean((Ys[c] - ybar_tr) ** 2))
    VarY_mean, VarY_se = mean_se(chain_VarY)

    # Also plain sample variance per chain
    chain_VarY_in = np.array([float(np.var(y, ddof=1)) for y in Ys])
    VarY_in_mean, VarY_in_se = mean_se(chain_VarY_in)

    out = {
        "EY": EY_all, "EY_se": EY_se,
        "VarY": VarY_mean, "VarY_se": VarY_se,
        "VarY_sample": VarY_in_mean, "VarY_sample_se": VarY_in_se,
        "bulk_plaq": float(np.mean([a[0] for a in aux_list])),
        "seam_plaq": float(np.mean([a[1] for a in aux_list])),
        "alice_frac": float(np.mean([a[2] for a in aux_list])),
        "s1_link_frac": float(np.mean([a[3] for a in aux_list])),
        "chain_VarY": chain_VarY.tolist(),
        "chain_EY": chain_EY.tolist(),
    }

    eta_ratios = [("1e-6", 1e-6), ("0.02", 0.02), ("0.10", 0.10)]
    radii = [("R0", 1), ("R1", 4), ("R2", 8)]

    for mode, gi, ui, ei, eygi, J in [
        ("HB",   96, 104, 112, 176, 3.0),
        ("DIFF",  8,  16,  24,  88, 3.0 * b),
    ]:
        gs = [buf[:, gi:gi+8] for buf in chain_bufs]
        us = [buf[:, ui:ui+8] for buf in chain_bufs]
        Es = [buf[:, ei:ei+64].reshape(nm, 8, 8).mean(axis=0) for buf in chain_bufs]
        EYgs = np.array([buf[:, eygi:eygi+8].mean(axis=0) for buf in chain_bufs])

        # Precompute per-chain sufficient stats
        G_uu = np.array([(u.T @ u) / nm for u in us])
        G_ug = np.array([(u.T @ g) / nm for u, g in zip(us, gs)])
        G_gg = np.array([(g.T @ g) / nm for g in gs])
        G_E  = np.array(Es)

        # IBP diagnostic: E[X u_0] vs E[E_s(Y, g_0)] and E[X g_0] vs b * E[E_s(h_0, h_0)]
        xu0_c = np.array([float(np.mean((Ys[c] - EY_all) * us[c][:, 0])) for c in range(C)])
        xg0_c = np.array([float(np.mean((Ys[c] - EY_all) * gs[c][:, 0])) for c in range(C)])
        ibp_Xu0, ibp_Xu0_se = mean_se(xu0_c)
        ibp_EYg0, ibp_EYg0_se = mean_se(EYgs[:, 0])
        ibp_Xg0, ibp_Xg0_se = mean_se(xg0_c)
        ibp_bE00, ibp_bE00_se = mean_se(b * G_E[:, 0, 0])

        mode_res = {
            "J": J,
            "ibp_check": {
                "E_Xu0": ibp_Xu0, "E_Xu0_se": ibp_Xu0_se,
                "E_EYg0": ibp_EYg0, "E_EYg0_se": ibp_EYg0_se,
                "E_Xg0": ibp_Xg0, "E_Xg0_se": ibp_Xg0_se,
                "E_bE00": ibp_bE00, "E_bE00_se": ibp_bE00_se,
            },
            "eta_grid": {},
        }

        for elbl, er in eta_ratios:
            eta = er * J
            # Precompute chain-level M_c(eta) and phi_c(eta)
            phis = [us[c] + 2.0 * eta * gs[c] for c in range(C)]
            M_c = np.empty((C, 8, 8), dtype=np.float64)
            for c in range(C):
                M_c[c] = (
                    G_uu[c]
                    + 2.0 * eta * (G_ug[c] + G_ug[c].T)
                    + 5.0 * (eta ** 2) * G_gg[c]
                    + 2.0 * (eta ** 3) * G_E[c]
                )
            M_sum = np.sum(M_c, axis=0)

            eta_dict = {}
            for rlbl, k in radii:
                I_cv = np.empty(C, dtype=np.float64)
                frac_cv = np.empty(C, dtype=np.float64)
                eq5_max_err = 0.0
                for c in range(C):
                    # Training mean on C-1 chains
                    ybar_tr = float(np.mean(np.delete(chain_EY, c)))
                    M_tr = (M_sum - M_c[c])[:k, :k] / (C - 1.0)
                    v_tr = np.zeros(k, dtype=np.float64)
                    for j in range(C):
                        if j == c:
                            continue
                        v_tr += ((Ys[j] - ybar_tr)[:, None] * phis[j][:, :k]).mean(axis=0)
                    v_tr /= (C - 1.0)
                    # Solve regularized normal equations on training chains
                    reg = 1e-12 * max(float(np.trace(M_tr)) / k, 1e-12)
                    t_tr = np.linalg.solve(M_tr + reg * np.eye(k), v_tr)

                    # Held-out exact Eq. (5) evaluation on chain c (ZERO overfitting!)
                    Xc = Ys[c] - ybar_tr
                    res_c = Xc - phis[c][:, :k] @ t_tr
                    gt_c = gs[c][:, :k] @ t_tr
                    val_lhs = float(
                        np.mean(res_c ** 2)
                        + (eta ** 2) * (np.mean(gt_c ** 2) + 2.0 * eta * float(t_tr @ G_E[c][:k, :k] @ t_tr))
                    )
                    # Verify exact Eq. (5) identity on held-out chain c
                    vc = (Xc[:, None] * phis[c][:, :k]).mean(axis=0)
                    val_rhs = float(np.mean(Xc ** 2) - (2.0 * float(t_tr @ vc) - float(t_tr @ M_c[c][:k, :k] @ t_tr)))
                    if np.mean(Xc ** 2) > 1e-12:
                        eq5_max_err = max(eq5_max_err, abs(val_lhs - val_rhs) / float(np.mean(Xc ** 2)))
                    I_cv[c] = val_lhs
                    frac_cv[c] = val_lhs / chain_VarY[c] if chain_VarY[c] > 1e-12 else 0.0

                I_m, I_se = mean_se(I_cv)
                # Ratio-of-means with exact jackknife SE across 12 chains
                ratio_all = I_m / VarY_mean if VarY_mean > 1e-12 else 0.0
                ratio_loo = np.array([
                    float(np.mean(np.delete(I_cv, c))) / float(np.mean(np.delete(chain_VarY, c)))
                    for c in range(C)
                ])
                ratio_se = jackknife_se(ratio_loo)

                eta_dict[rlbl] = {
                    "I_cv": I_m, "I_cv_se": I_se,
                    "frac_rem": ratio_all, "frac_rem_se": ratio_se,
                    "frac_cancelled": 1.0 - ratio_all,
                    "eq5_max_err": eq5_max_err,
                    "chain_I_cv": I_cv.tolist(),
                }
            mode_res["eta_grid"][elbl] = eta_dict
        out[mode] = mode_res
    return out


def run_exp_a() -> dict:
    print("=" * 88)
    print("EXP A: DIRECT 4D TEST OF OPENAI #100 (WILSON_SEAM_POISSON.md) — HB (J=3) vs DIFF (J=3b)")
    print("=" * 88)
    t_all = time.time()

    s_grid = [0.0, 0.114, 0.20, 0.234, 0.41, 0.65, 1.00]
    lattices = [(6, 3, 100), (8, 4, 40)]  # (Nt, Ls, n_meas_per_chain across 12 chains)
    bs = [2.30, 4.00]
    groups = [(0, "SU(2)"), (1, "U(1)"), (2, "TRUE_O(2)")]
    n_chains = 12
    n_therm = 60
    n_skip = 3
    n_or = 2

    rows = []
    series_summaries = []
    total_pts = len(lattices) * len(bs) * len(groups) * len(s_grid)
    pt_idx = 0

    for Nt, Ls, nm in lattices:
        lat_lbl = f"{Nt}x{Ls}^3"
        for b in bs:
            for grp, gname in groups:
                s_rows = []
                for s in s_grid:
                    t0 = time.time()
                    def _one_chain(c: int):
                        buf = np.empty((nm, 184), dtype=np.float64)
                        aux = np.empty(4, dtype=np.float64)
                        seed = 45100000 + pt_idx * 1000 + c * 31
                        lib_sp.run_seam_poisson_chain(
                            Nt, Ls, grp, float(b), float(s),
                            n_therm, nm, n_skip, n_or, seed,
                            buf.ctypes.data_as(c_dbl_p), aux.ctypes.data_as(c_dbl_p),
                        )
                        return buf, aux

                    with ThreadPoolExecutor(max_workers=12) as ex:
                        res_list = list(ex.map(_one_chain, range(n_chains)))

                    bufs = [r[0] for r in res_list]
                    auxs = [r[1] for r in res_list]
                    stat = analyze_exp_a_point(bufs, auxs, b)
                    dt = time.time() - t0
                    pt_idx += 1

                    row = {
                        "lattice": lat_lbl, "Nt": Nt, "Ls": Ls,
                        "group": gname, "grp_id": grp, "b": b, "s": s,
                        "n_chains": n_chains, "n_meas_per_chain": nm, "elapsed_s": dt,
                    }
                    row.update(stat)
                    rows.append(row)
                    s_rows.append(row)

                    hb0 = stat["HB"]["eta_grid"]["1e-6"]["R0"]["frac_rem"]
                    hb2 = stat["HB"]["eta_grid"]["1e-6"]["R2"]["frac_rem"]
                    df0 = stat["DIFF"]["eta_grid"]["1e-6"]["R0"]["frac_rem"]
                    df2 = stat["DIFF"]["eta_grid"]["1e-6"]["R2"]["frac_rem"]
                    print(
                        f"  [{pt_idx:2d}/{total_pts}] {lat_lbl} {gname:9s} b={b:.2f} s={s:.3f} | "
                        f"VarY={stat['VarY']:7.1f} | "
                        f"HB(1e-6) R0={hb0:.3f} R2={hb2:.3f} | "
                        f"DIFF(1e-6) R0={df0:.3f} R2={df2:.3f} ({dt:.1f}s)"
                    )

                # Integrate over s in [0, 1] across the 12 independent chains (exact chain-level SE!)
                s_arr = np.array(s_grid, dtype=np.float64)
                EY1_c = np.array(s_rows[-1]["chain_EY"], dtype=np.float64)
                Var_mat = np.array([r["chain_VarY"] for r in s_rows], dtype=np.float64)  # (len(s), C)
                int_Var_c = np.trapz(Var_mat, s_arr, axis=0)
                int_Var_m, int_Var_se = mean_se(int_Var_c)
                EY1_m, EY1_se = mean_se(EY1_c)
                eq4_ratio = int_Var_m / EY1_m if EY1_m > 1e-12 else 0.0

                summ = {
                    "lattice": lat_lbl, "Nt": Nt, "Ls": Ls, "group": gname, "b": b,
                    "EY_s1": EY1_m, "EY_s1_se": EY1_se,
                    "int_VarY_ds": int_Var_m, "int_VarY_ds_se": int_Var_se,
                    "eq4_intVar_over_EY1": eq4_ratio,
                    "integrated": {},
                }
                for mode in ["HB", "DIFF"]:
                    summ["integrated"][mode] = {}
                    for elbl in ["1e-6", "0.02", "0.10"]:
                        summ["integrated"][mode][elbl] = {}
                        for rlbl in ["R0", "R1", "R2"]:
                            I_mat = np.array([r[mode]["eta_grid"][elbl][rlbl]["chain_I_cv"] for r in s_rows], dtype=np.float64)
                            int_I_c = np.trapz(I_mat, s_arr, axis=0)
                            int_I_m, int_I_se = mean_se(int_I_c)
                            # Normalized by int_VarY (exact quadrature-consistent ratio!) AND by EY1
                            frac_intVar = int_I_m / int_Var_m if int_Var_m > 1e-12 else 0.0
                            frac_intVar_loo = np.array([
                                float(np.mean(np.delete(int_I_c, c))) / float(np.mean(np.delete(int_Var_c, c)))
                                for c in range(n_chains)
                            ])
                            frac_EY1 = int_I_m / EY1_m if EY1_m > 1e-12 else 0.0
                            frac_EY1_loo = np.array([
                                float(np.mean(np.delete(int_I_c, c))) / float(np.mean(np.delete(EY1_c, c)))
                                for c in range(n_chains)
                            ])
                            summ["integrated"][mode][elbl][rlbl] = {
                                "int_I": int_I_m, "int_I_se": int_I_se,
                                "int_I_over_intVar": frac_intVar,
                                "int_I_over_intVar_se": jackknife_se(frac_intVar_loo),
                                "int_I_over_EY1": frac_EY1,
                                "int_I_over_EY1_se": jackknife_se(frac_EY1_loo),
                            }
                series_summaries.append(summ)
                hb_r0 = summ["integrated"]["HB"]["1e-6"]["R0"]["int_I_over_intVar"]
                hb_r2 = summ["integrated"]["HB"]["1e-6"]["R2"]["int_I_over_intVar"]
                df_r2 = summ["integrated"]["DIFF"]["1e-6"]["R2"]["int_I_over_intVar"]
                print(
                    f"  ==> SERIES {lat_lbl} {gname:9s} b={b:.2f}: EY1={EY1_m:7.1f}, intVar={int_Var_m:7.1f} "
                    f"(Eq4={eq4_ratio:.3f}) | int_I/intVar(1e-6): HB R0={hb_r0:.3f} -> R2={hb_r2:.3f}, DIFF R2={df_r2:.3f}"
                )

    # Strip per-chain raw vectors before JSON serialization to keep JSON clean & compact
    rows_clean = []
    for r in rows:
        rc = {k: v for k, v in r.items() if k not in ("chain_VarY", "chain_EY")}
        for mode in ("HB", "DIFF"):
            rc[mode] = {
                "J": r[mode]["J"],
                "ibp_check": r[mode]["ibp_check"],
                "eta_grid": {
                    elbl: {
                        rlbl: {kk: vv for kk, vv in d.items() if kk != "chain_I_cv"}
                        for rlbl, d in ed.items()
                    }
                    for elbl, ed in r[mode]["eta_grid"].items()
                },
            }
        rows_clean.append(rc)

    dt_all = time.time() - t_all
    print(f"EXP A COMPLETE in {dt_all:.1f}s ({len(rows_clean)} points, {len(rows_clean)*n_chains} chains)!\n")
    return {
        "s_grid": s_grid,
        "n_chains": n_chains,
        "elapsed_s": dt_all,
        "rows": rows_clean,
        "series_summaries": series_summaries,
    }


# =============================================================================
# EXP B: Thermalized Weak-Coupling Scaling of C_lift(V_therm; b) vs 4.0000
# =============================================================================
def analyze_one_V_therm(
    grp: int, V_therm: np.ndarray, score_list: list, kappa: float, dt: float
) -> dict:
    """
    Given n_c = 6 independent parallel MALA chains on ONE fixed thermalized V_therm:
      1. Builds exact coarse horizontal basis Q_H at V_therm (144D SU(2), 49D U(1)).
      2. Computes 6-fold leave-one-chain-out CV C_lift^{cov-CV}(V_therm) using top
         eigenvector of training zero-lag covariance Sigma_{-c}.
      3. Computes 6-fold leave-one-chain-out CV C_lift^{GK-CV}(V_therm) using top
         eigenvector of training Bartlett-windowed Green-Kubo matrix G_{-c} (K_w = 25).
      4. Projects the exact k=0 toron subspace B_tor onto H_{V_therm} via QR and
         computes C_lift^{toron}(V_therm) (mode-averaged GK integral, zero search bias!).
    """
    n_c = len(score_list)
    n_meas = score_list[0].shape[0]
    Q_H, _ = w40.build_coarse_horiz_basis(grp, V_therm)
    d_H = Q_H.shape[1]

    # Project all 6 chains onto exact horizontal space H_{V_therm}
    S_H = [sc @ Q_H for sc in score_list]  # each (n_meas, d_H)
    sum_x = np.array([np.sum(s, axis=0) for s in S_H])
    sum_xx = np.array([s.T @ s for s in S_H])
    tot_x = np.sum(sum_x, axis=0)
    tot_xx = np.sum(sum_xx, axis=0)
    mu_all = tot_x / (n_c * n_meas)

    # Precompute short-lag Bartlett-windowed GK matrices per chain (for GK-CV eigenvector)
    K_w = 25
    G_w = np.empty((n_c, d_H, d_H), dtype=np.float64)
    for c in range(n_c):
        xc = S_H[c] - mu_all[None, :]
        # Lag-0 + symmetric Bartlett-weighted lags 1..K_w
        mat = 0.5 * (xc.T @ xc) / n_meas
        for lag in range(1, K_w + 1):
            w = 1.0 - lag / (K_w + 1.0)
            C_lag = (xc[:-lag].T @ xc[lag:]) / (n_meas - lag)
            mat += w * 0.5 * (C_lag + C_lag.T)
        G_w[c] = dt * mat
    G_w_tot = np.sum(G_w, axis=0)

    max_lag = min(n_meas // 3, 400)

    # 1. 6-fold CV using top cov eigenvector & top GK-matrix eigenvector
    #    Uses EXACT ZERO-BIAS cross-chain ACF estimator:
    #      C_exact(k) = mean_c [ acf(x_c - mu_{-c})(k) - Var(bar_x_{-c}) / (n_c - 1) ]
    #    (Eliminates the -25%..-40% single-chain mean-subtraction bias on finite T!)
    chain_means_H = np.array([s.mean(axis=0) for s in S_H])  # (n_c, d_H)
    acfs_cov = np.empty((n_c, max_lag + 1), dtype=np.float64)
    acfs_gk  = np.empty((n_c, max_lag + 1), dtype=np.float64)
    for c in range(n_c):
        n_tr = (n_c - 1) * n_meas
        mu_tr = (tot_x - sum_x[c]) / n_tr
        Sig_tr = (tot_xx - sum_xx[c]) / n_tr - np.outer(mu_tr, mu_tr)
        Sig_tr = 0.5 * (Sig_tr + Sig_tr.T)
        _, evecs_s = np.linalg.eigh(Sig_tr)
        v_cov = evecs_s[:, -1]

        G_tr = (G_w_tot - G_w[c]) / (n_c - 1.0)
        G_tr = 0.5 * (G_tr + G_tr.T)
        _, evecs_g = np.linalg.eigh(G_tr)
        v_gk = evecs_g[:, -1]

        # Independent training chain means projected onto v_cov / v_gk (exact unbiased Var(bar_x))
        tr_means = np.delete(chain_means_H, c, axis=0)  # (n_c - 1, d_H)
        tr_m_cov = tr_means @ v_cov
        tr_m_gk  = tr_means @ v_gk
        mu_cov_tr = float(np.mean(tr_m_cov))
        mu_gk_tr  = float(np.mean(tr_m_gk))
        var_cov_tr = float(np.var(tr_m_cov, ddof=1))
        var_gk_tr  = float(np.var(tr_m_gk,  ddof=1))

        proj_cov = S_H[c] @ v_cov
        proj_gk  = S_H[c] @ v_gk
        acfs_cov[c] = fft_autocorr(proj_cov, mu_cov_tr, max_lag) - var_cov_tr / (n_c - 1.0)
        acfs_gk[c]  = fft_autocorr(proj_gk,  mu_gk_tr,  max_lag) - var_gk_tr  / (n_c - 1.0)

    c0_cov, I_cov, lam_cov = integrate_acf(np.mean(acfs_cov, axis=0), dt)
    c0_gk,  I_gk,  lam_gk  = integrate_acf(np.mean(acfs_gk,  axis=0), dt)

    # 2. Projected k=0 toron subspace inside H_{V_therm} (EXACT ZERO-BIAS cross-chain ACF!)
    B_tor = w40.build_k0_toron_basis(grp)  # (sdim, n_tor)
    M_tor = Q_H.T @ B_tor                  # (d_H, n_tor)
    Q_tor, R_tor = np.linalg.qr(M_tor, mode="reduced")
    keep = np.abs(np.diag(R_tor)) > 1e-6
    Q_tor = Q_tor[:, keep]
    n_tor = Q_tor.shape[1]

    projs_tor = [S_H[c] @ Q_tor for c in range(n_c)]  # each (n_meas, n_tor)
    means_tor = np.array([p.mean(axis=0) for p in projs_tor])  # (n_c, n_tor)
    tor_acfs = np.empty((n_c, max_lag + 1), dtype=np.float64)
    for c in range(n_c):
        other = np.delete(means_tor, c, axis=0)  # (n_c - 1, n_tor)
        mu_t_tr = other.mean(axis=0)
        var_t_tr = other.var(axis=0, ddof=1)
        ac_sum = np.zeros(max_lag + 1, dtype=np.float64)
        for j in range(n_tor):
            ac_sum += fft_autocorr(projs_tor[c][:, j], float(mu_t_tr[j]), max_lag) - float(var_t_tr[j]) / (n_c - 1.0)
        tor_acfs[c] = ac_sum / n_tor
    c0_tor, I_tor, lam_tor = integrate_acf(np.mean(tor_acfs, axis=0), dt)

    k2 = kappa * kappa
    return {
        "C_cov_cv": float(k2 * I_cov),
        "C_gk_cv": float(k2 * I_gk),
        "C_tor": float(k2 * I_tor),
        "k2_cov_max": float(k2 * c0_cov),
        "k2_cov_tor": float(k2 * c0_tor),
        "lam_cov": float(lam_cov),
        "lam_gk": float(lam_gk),
        "lam_tor": float(lam_tor),
        "n_tor_kept": int(n_tor),
    }


def run_exp_b() -> dict:
    print("=" * 88)
    print("EXP B: THERMALIZED WEAK-COUPLING SCALING OF C_lift(V_therm; b) vs 4.0000 (NISHIMORI)")
    print("=" * 88)
    t_all = time.time()

    series_defs = [
        ("SU2_polar_ape2", 0, 0),
        ("SU2_str2",       0, 2),
        ("U1_polar_ape2",  1, 0),
        ("U1_str2",        1, 2),
    ]
    bs = [2.30, 4.00, 8.00, 16.00]
    kap_ratio = 2.5
    n_V = 8
    n_c = 6
    n_meas = 2000

    rows = []
    total_pts = len(series_defs) * len(bs)
    pt_idx = 0
    global_min_acc = 1.0

    for sname, grp, pin_mode in series_defs:
        sdim = 192 if grp == 0 else 64
        vlen = 256 if grp == 0 else 64

        for b in bs:
            t0 = time.time()
            kappa = kap_ratio * b
            scale = 2.30 / b
            if grp == 0:
                h_base = 0.00040 if pin_mode == 0 else 0.00034
            else:
                h_base = 0.00060
            h = h_base * scale
            dt_target = 0.020 * scale
            spm = max(1, int(round(dt_target / h)))
            dt = spm * h
            n_burn = 400  # Nishimori starts IN exact equilibrium of pi(U | V_therm)!

            # Run all n_V * n_c = 48 chains across 12 threads
            tasks = [(iv, c) for iv in range(n_V) for c in range(n_c)]

            def _run_one(pair):
                iv, c = pair
                cseed = 45800000 + pt_idx * 1000 + iv * 37
                chseed = 45900000 + pt_idx * 10000 + iv * 100 + c * 17
                V_out = np.empty(vlen, dtype=np.float64)
                sc_out = np.empty((n_meas, sdim), dtype=np.float64)
                meta = np.empty(4, dtype=np.float64)
                lib_cl.wave45_clift_run_chain(
                    grp, 2, pin_mode, float(b), float(kappa),
                    float(h), n_burn, spm, n_meas, cseed, chseed,
                    V_out.ctypes.data_as(c_dbl_p),
                    sc_out.ctypes.data_as(c_dbl_p),
                    meta.ctypes.data_as(c_dbl_p),
                )
                return iv, c, V_out, sc_out, meta

            with ThreadPoolExecutor(max_workers=12) as ex:
                res_all = list(ex.map(_run_one, tasks))

            # Group by iv = 0 .. n_V - 1
            by_V = {iv: [] for iv in range(n_V)}
            for iv, c, V_out, sc_out, meta in res_all:
                by_V[iv].append((c, V_out, sc_out, meta))

            per_V = []
            for iv in range(n_V):
                items = sorted(by_V[iv], key=lambda t: t[0])
                V_therm = items[0][1]
                # Verify all 6 chains saw IDENTICAL V_therm!
                for k in range(1, n_c):
                    assert np.max(np.abs(items[k][1] - V_therm)) < 1e-14
                accs = [float(t[3][0]) for t in items]
                pins = [float(t[3][1]) for t in items]
                pc = float(items[0][3][2])
                pf = float(items[0][3][3])
                acc_min_v = min(accs)
                global_min_acc = min(global_min_acc, acc_min_v)
                assert acc_min_v >= 0.980, f"Exp B acc too low ({acc_min_v:.4f}) at {sname} b={b} iv={iv}"

                an = analyze_one_V_therm(grp, V_therm, [t[2] for t in items], kappa, dt)
                an.update({
                    "iv": iv, "P_coarse": pc, "roughness": 1.0 - pc, "P_fine0": pf,
                    "acc_min": acc_min_v, "acc_mean": float(np.mean(accs)),
                    "pin_mean": float(np.mean(pins)),
                })
                per_V.append(an)

            # Aggregate across the 8 independent thermalized V_therm configurations
            c_cov_arr = np.array([v["C_cov_cv"] for v in per_V])
            c_gk_arr  = np.array([v["C_gk_cv"]  for v in per_V])
            c_tor_arr = np.array([v["C_tor"]    for v in per_V])
            rough_arr = np.array([v["roughness"] for v in per_V])
            pc_arr    = np.array([v["P_coarse"] for v in per_V])

            c_cov_m, c_cov_se = mean_se(c_cov_arr)
            c_gk_m,  c_gk_se  = mean_se(c_gk_arr)
            c_tor_m, c_tor_se = mean_se(c_tor_arr)
            pc_m, pc_se = mean_se(pc_arr)
            r_cov_rough = float(np.corrcoef(c_cov_arr, rough_arr)[0, 1]) if np.std(rough_arr) > 1e-12 else 0.0
            r_gk_rough  = float(np.corrcoef(c_gk_arr,  rough_arr)[0, 1]) if np.std(rough_arr) > 1e-12 else 0.0
            r_tor_rough = float(np.corrcoef(c_tor_arr, rough_arr)[0, 1]) if np.std(rough_arr) > 1e-12 else 0.0

            elapsed = time.time() - t0
            pt_idx += 1

            row = {
                "series": sname, "grp": grp, "pin_mode": pin_mode, "b": b, "kappa": kappa,
                "n_V": n_V, "n_chains_per_V": n_c, "n_meas": n_meas, "h": h, "spm": spm, "dt": dt,
                "acc_min": float(min(v["acc_min"] for v in per_V)),
                "acc_mean": float(np.mean([v["acc_mean"] for v in per_V])),
                "pin_mean": float(np.mean([v["pin_mean"] for v in per_V])),
                "P_coarse_mean": pc_m, "P_coarse_se": pc_se,
                "roughness_mean": float(np.mean(rough_arr)),
                "C_cov_cv_mean": c_cov_m, "C_cov_cv_se": c_cov_se,
                "C_cov_cv_min": float(np.min(c_cov_arr)), "C_cov_cv_max": float(np.max(c_cov_arr)),
                "C_cov_cv_median": float(np.median(c_cov_arr)),
                "frac_cov_lt_4": float(np.mean(c_cov_arr < 4.0)),
                "C_gk_cv_mean": c_gk_m, "C_gk_cv_se": c_gk_se,
                "C_gk_cv_min": float(np.min(c_gk_arr)), "C_gk_cv_max": float(np.max(c_gk_arr)),
                "frac_gk_lt_4": float(np.mean(c_gk_arr < 4.0)),
                "C_tor_mean": c_tor_m, "C_tor_se": c_tor_se,
                "C_tor_min": float(np.min(c_tor_arr)), "C_tor_max": float(np.max(c_tor_arr)),
                "frac_tor_lt_4": float(np.mean(c_tor_arr < 4.0)),
                "corr_cov_roughness": r_cov_rough,
                "corr_gk_roughness": r_gk_rough,
                "corr_tor_roughness": r_tor_rough,
                "elapsed_s": elapsed,
                "per_V": per_V,
            }
            rows.append(row)
            print(
                f"  [{pt_idx:2d}/{total_pts}] {sname:15s} b={b:5.2f} | acc={row['acc_min']:.4f} "
                f"Pc={pc_m:.4f} | C_cov={c_cov_m:.3f}±{c_cov_se:.3f} [{row['C_cov_cv_min']:.2f},{row['C_cov_cv_max']:.2f}] | "
                f"C_gk={c_gk_m:.3f}±{c_gk_se:.3f} | C_tor={c_tor_m:.3f}±{c_tor_se:.3f} | r(tor,1-Pc)={r_tor_rough:+.2f} ({elapsed:.1f}s)"
            )

    dt_all = time.time() - t_all
    print(f"EXP B COMPLETE in {dt_all:.1f}s ({len(rows)} pts, {len(rows)*n_V*n_c} chains, global min_acc={global_min_acc:.5f})!\n")
    return {
        "n_V": n_V, "n_chains_per_V": n_c, "n_meas": n_meas,
        "kap_ratio": kap_ratio, "global_min_acc": global_min_acc,
        "elapsed_s": dt_all, "rows": rows,
    }


def main():
    t0 = time.time()
    out_path = os.path.join(HERE, "wave45_seam_poisson_and_therm_clift_results.json")
    if "--exp-b-only" in sys.argv and os.path.exists(out_path):
        with open(out_path, "r") as f:
            prev = json.load(f)
        st = prev["selftests"]
        exp_a = prev["exp_a_seam_poisson"]
        exp_b = run_exp_b()
        exp_b["acf_estimator"] = "exact_zero_bias_cross_chain_LOO"
        total_s = prev["exp_a_seam_poisson"]["elapsed_s"] + exp_b["elapsed_s"]
    else:
        st = run_mandatory_selftests()
        exp_a = run_exp_a()
        exp_b = run_exp_b()
        exp_b["acf_estimator"] = "exact_zero_bias_cross_chain_LOO"
        total_s = time.time() - t0

    out = {
        "wave": 45,
        "status": "EMPIRICAL DIAGNOSTIC",
        "selftests": st,
        "exp_a_seam_poisson": exp_a,
        "exp_b_therm_clift": exp_b,
        "total_elapsed_s": total_s,
    }
    with open(out_path, "w") as f:
        json.dump(out, f, indent=2)
    print(f"SAVED {out_path} ({os.path.getsize(out_path):,} bytes), total time = {out['total_elapsed_s']:.1f}s")


if __name__ == "__main__":
    main()
