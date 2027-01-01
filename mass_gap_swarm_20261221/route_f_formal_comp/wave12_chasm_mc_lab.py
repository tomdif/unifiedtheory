#!/usr/bin/env python3
"""
Wave 12 Chasm-Crossing 12-Core C-Accelerated 4D Monte Carlo Laboratory
Strictly inside route_f_formal_comp/ — 4D SU(2) vs. 4D U(1) vs. 4D O(2)

Runs THREE decisive chasm-crossing diagnostics across b in [0.4, 6.0]:
  (2A) Non-Abelian Exterior Test on WILSON_BUFFER_GAP:
       - Cubic open boxes (3d, L, L, L) with d=2, L in {6, 8}, beta in {2.0, 2.3, 2.6}
         comparing flat, U^*, and U(1)-embedded static Dirac-monopole exteriors (Q_m=+1, +2)
       - Wider slab (3d, 2d, 12, 12) = (6, 4, 12, 12) closer to OpenAI's (3, 2, 65, 65)
       - Uses the FIXED SU(2) channel grouping (flux=(5,6), line=(7,8,9,10))!
       - Zero-overfit 50/50 split-sample CCA + jackknife error bars!
  (2B) Direct 1-Step Exact 79-Path 4D `sym27` Polar RG Flow (8^4 -> 4^4):
       - Bare 4^4 calibration table (22 couplings) + exact Schwinger-Dyson self-check
       - 1-step `sym27` polar blocking on 8^4 across b in {1.0, 1.5, 2.0, 2.3, 2.6, 3.0, 4.0, 5.0, 6.0}
       - Extracts BOTH b_eff^SD and b_eff^plaq, Delta b = b - b_eff, <|B|>, <Re(P^-1 B)>!
  (2C) 't Hooft Z_2-Twist / Center-Vortex Free Energy (4^4 & 6^4, SU(2) vs. O(2) vs. U(1)):
       - Dense 13-point grid b in [0.4, 2.6] (+ exact b=0 -> Delta E=0)
       - Computes Delta E_twist = <S_per> - <S_tw> and thermodynamic integral Delta F_twist(L, b)!
"""
import ctypes
import json
import math
import os
import pathlib
import time
from concurrent.futures import ProcessPoolExecutor
import numpy as np

BASE_DIR = pathlib.Path(__file__).resolve().parent
LIB_PATH = BASE_DIR / "_wave12_chasm_lab_kernel.so"
OUT_JSON = BASE_DIR / "wave12_chasm_mc_results.json"

GROUP_NAMES = {0: "SU2", 1: "U1", 2: "O2"}
BC_NAMES = {0: "flat", 1: "ustar", 2: "monopole_Q1", 3: "monopole_Q2"}
N_CUT_FEATS = 11


def load_lib():
    lib = ctypes.CDLL(str(LIB_PATH))
    lib.check_monopole_boundary_flux.argtypes = [
        ctypes.c_int, ctypes.c_int, ctypes.c_int, ctypes.c_int,
    ]
    lib.check_monopole_boundary_flux.restype = ctypes.c_double

    lib.run_buffer_gap_rect.argtypes = [
        ctypes.c_int, ctypes.c_int, ctypes.c_int, ctypes.c_int, ctypes.c_int,
        ctypes.c_double, ctypes.c_int,
        ctypes.c_int, ctypes.c_int, ctypes.c_int, ctypes.c_int,
        ctypes.c_uint64,
        ctypes.POINTER(ctypes.c_double), ctypes.POINTER(ctypes.c_double),
    ]
    lib.run_buffer_gap_rect.restype = None

    lib.run_sym27_rg_flow.argtypes = [
        ctypes.c_int, ctypes.c_int, ctypes.c_double, ctypes.c_int,
        ctypes.c_int, ctypes.c_int, ctypes.c_int, ctypes.c_int, ctypes.c_int,
        ctypes.c_uint64, ctypes.POINTER(ctypes.c_double),
    ]
    lib.run_sym27_rg_flow.restype = None

    lib.run_thooft_twist_energy.argtypes = [
        ctypes.c_int, ctypes.c_int, ctypes.c_double, ctypes.c_int,
        ctypes.c_int, ctypes.c_int, ctypes.c_int, ctypes.c_int, ctypes.c_int,
        ctypes.c_uint64, ctypes.POINTER(ctypes.c_double),
    ]
    lib.run_thooft_twist_energy.restype = None
    return lib


def corr_with_jk(x, y, n_blocks=20):
    """Pearson correlation with blocked jackknife error bar."""
    n = len(x)
    bs = n // n_blocks
    n_use = bs * n_blocks
    x = x[:n_use]
    y = y[:n_use]
    mx, my = x.mean(), y.mean()
    dx, dy = x - mx, y - my
    sx, sy = np.sqrt(np.mean(dx * dx)), np.sqrt(np.mean(dy * dy))
    if sx < 1e-14 or sy < 1e-14:
        return 0.0, 0.0
    r_full = float(np.mean(dx * dy) / (sx * sy))
    # Block sums for fast exact jackknife
    xb = x.reshape(n_blocks, bs)
    yb = y.reshape(n_blocks, bs)
    s_x = xb.sum(axis=1)
    s_y = yb.sum(axis=1)
    s_xx = (xb * xb).sum(axis=1)
    s_yy = (yb * yb).sum(axis=1)
    s_xy = (xb * yb).sum(axis=1)
    tot_x, tot_y = s_x.sum(), s_y.sum()
    tot_xx, tot_yy, tot_xy = s_xx.sum(), s_yy.sum(), s_xy.sum()
    n_m = n_use - bs
    jks = []
    for b in range(n_blocks):
        jx = (tot_x - s_x[b]) / n_m
        jy = (tot_y - s_y[b]) / n_m
        jxx = (tot_xx - s_xx[b]) / n_m - jx * jx
        jyy = (tot_yy - s_yy[b]) / n_m - jy * jy
        jxy = (tot_xy - s_xy[b]) / n_m - jx * jy
        if jxx > 1e-24 and jyy > 1e-24:
            jks.append(jxy / math.sqrt(jxx * jyy))
        else:
            jks.append(0.0)
    jks = np.array(jks)
    jk_err = float(np.sqrt((n_blocks - 1.0) / n_blocks * np.sum((jks - jks.mean()) ** 2)))
    return r_full, jk_err


def split_sample_cca(X, Y, idxs=None, n_blocks=16):
    """Zero-overfit 50/50 split-sample canonical correlation (symmetrized A->B & B->A)."""
    if idxs is not None:
        X = X[:, idxs]
        Y = Y[:, idxs]
    n = X.shape[0]
    half = n // 2
    XA, YA = X[:half], Y[:half]
    XB, YB = X[half : 2 * half], Y[half : 2 * half]

    def fit_weights(Xtr, Ytr):
        Xc = Xtr - Xtr.mean(axis=0, keepdims=True)
        Yc = Ytr - Ytr.mean(axis=0, keepdims=True)
        sx = Xc.std(axis=0)
        sy = Yc.std(axis=0)
        keep_x = sx > 1e-12
        keep_y = sy > 1e-12
        if not np.any(keep_x) or not np.any(keep_y):
            return None, None
        Xn = Xc[:, keep_x] / sx[keep_x]
        Yn = Yc[:, keep_y] / sy[keep_y]
        reg = 1e-4
        Sxx = (Xn.T @ Xn) / len(Xn) + reg * np.eye(Xn.shape[1])
        Syy = (Yn.T @ Yn) / len(Yn) + reg * np.eye(Yn.shape[1])
        Sxy = (Xn.T @ Yn) / len(Xn)
        ex, Vx = np.linalg.eigh(Sxx)
        ey, Vy = np.linalg.eigh(Syy)
        Sxx_ih = Vx @ np.diag(1.0 / np.sqrt(np.maximum(ex, 1e-12))) @ Vx.T
        Syy_ih = Vy @ np.diag(1.0 / np.sqrt(np.maximum(ey, 1e-12))) @ Vy.T
        M = Sxx_ih @ Sxy @ Syy_ih
        U, _, Vt = np.linalg.svd(M, full_matrices=False)
        wx_sub = Sxx_ih @ U[:, 0]
        wy_sub = Syy_ih @ Vt[0, :]
        wx = np.zeros(X.shape[1])
        wy = np.zeros(Y.shape[1])
        wx[keep_x] = wx_sub / sx[keep_x]
        wy[keep_y] = wy_sub / sy[keep_y]
        return wx, wy

    vals, errs = [], []
    for (Xtr, Ytr, Xte, Yte) in [(XA, YA, XB, YB), (XB, YB, XA, YA)]:
        wx, wy = fit_weights(Xtr, Ytr)
        if wx is None:
            vals.append(0.0); errs.append(0.0)
        else:
            u = Xte @ wx
            v = Yte @ wy
            r, e = corr_with_jk(u, v, n_blocks=n_blocks)
            vals.append(abs(r)); errs.append(e)
    mean_r = 0.5 * (vals[0] + vals[1])
    comb_err = 0.5 * math.sqrt(errs[0] ** 2 + errs[1] ** 2 + (vals[0] - vals[1]) ** 2)
    return float(mean_r), float(comb_err)


def worker_exp2A(job):
    gid, geom_tag, d, L1, L2, L3, beta, bc_mode, n_therm, n_meas, n_skip, n_or, seed = job
    lib = load_lib()
    out_X = np.empty((n_meas, N_CUT_FEATS), dtype=np.float64)
    out_Y = np.empty((n_meas, N_CUT_FEATS), dtype=np.float64)
    t0 = time.time()
    lib.run_buffer_gap_rect(
        gid, d, L1, L2, L3, float(beta), bc_mode,
        n_therm, n_meas, n_skip, n_or, ctypes.c_uint64(seed),
        out_X.ctypes.data_as(ctypes.POINTER(ctypes.c_double)),
        out_Y.ctypes.data_as(ctypes.POINTER(ctypes.c_double)),
    )
    dt = time.time() - t0

    # FIXED SU(2) channel grouping (per WILSON_WAVE11_REVIEW.md §1!):
    #   SU(2): plaq=(0,1,2,3,4), flux=(5,6), line=(7,8,9,10)
    #   U(1)/O(2): plaq=(0,1,2,3,4), flux=(5,6,7), line=(8,9,10)
    plaq_idx = (0, 1, 2, 3, 4)
    flux_idx = (5, 6) if gid == 0 else (5, 6, 7)
    line_idx = (7, 8, 9, 10) if gid == 0 else (8, 9, 10)

    diag_corrs = []
    for k in range(N_CUT_FEATS):
        r, e = corr_with_jk(out_X[:, k], out_Y[:, k], n_blocks=20)
        diag_corrs.append((abs(r), e, r))

    def best_of(idxs):
        best = max(idxs, key=lambda k: diag_corrs[k][0])
        return diag_corrs[best][0], diag_corrs[best][1], int(best)

    r_plaq, e_plaq, k_plaq = best_of(plaq_idx)
    r_flux, e_flux, k_flux = best_of(flux_idx)
    r_line, e_line, k_line = best_of(line_idx)
    r_cca_all, e_cca_all = split_sample_cca(out_X, out_Y, idxs=None)
    r_cca_plaq, e_cca_plaq = split_sample_cca(out_X, out_Y, idxs=list(plaq_idx))
    r_cca_flux, e_cca_flux = split_sample_cca(out_X, out_Y, idxs=list(flux_idx))
    r_cca_line, e_cca_line = split_sample_cca(out_X, out_Y, idxs=list(line_idx))

    return {
        "group": GROUP_NAMES[gid], "gid": gid, "geom": geom_tag,
        "d": d, "L1": L1, "L2": L2, "L3": L3,
        "beta": beta, "bc": BC_NAMES[bc_mode], "bc_mode": bc_mode,
        "n_meas": n_meas, "dt_s": round(dt, 3),
        "rho_cca_all": r_cca_all, "err_cca_all": e_cca_all,
        "rho_cca_plaq": r_cca_plaq, "err_cca_plaq": e_cca_plaq,
        "rho_cca_flux": r_cca_flux, "err_cca_flux": e_cca_flux,
        "rho_cca_line": r_cca_line, "err_cca_line": e_cca_line,
        "rho_plaq_max": r_plaq, "err_plaq_max": e_plaq, "best_plaq_k": k_plaq,
        "rho_flux_max": r_flux, "err_flux_max": e_flux, "best_flux_k": k_flux,
        "rho_line_max": r_line, "err_line_max": e_line, "best_line_k": k_line,
        "diag_corrs": [round(c[2], 5) for c in diag_corrs],
    }


def worker_exp2B(job):
    tag, gid, L_fine, beta, do_block, n_therm, n_meas, n_skip, n_or, n_blocks, seed = job
    lib = load_lib()
    out = np.zeros(16, dtype=np.float64)
    t0 = time.time()
    lib.run_sym27_rg_flow(
        gid, L_fine, float(beta), do_block,
        n_therm, n_meas, n_skip, n_or, n_blocks,
        ctypes.c_uint64(seed),
        out.ctypes.data_as(ctypes.POINTER(ctypes.c_double)),
    )
    dt = time.time() - t0
    return {
        "tag": tag, "group": GROUP_NAMES[gid], "gid": gid,
        "L_fine": L_fine, "beta": beta, "do_block": do_block, "dt_s": round(dt, 3),
        "fine_plaq": float(out[0]), "fine_plaq_err": float(out[1]),
        "fine_b_sd": float(out[2]), "fine_b_sd_err": float(out[3]),
        "blk_plaq":  float(out[4]), "blk_plaq_err":  float(out[5]),
        "blk_rect":  float(out[6]), "blk_rect_err":  float(out[7]),
        "blk_b_sd":  float(out[8]), "blk_b_sd_err":  float(out[9]),
        "B_norm":    float(out[10]), "B_norm_err":   float(out[11]),
        "Re_PB":     float(out[12]), "Re_PB_err":    float(out[13]),
        "fine_rect": float(out[14]), "fine_rect_err": float(out[15]),
    }


def worker_exp2C(job):
    gid, L, beta, twist, n_therm, n_meas, n_skip, n_or, n_blocks, seed = job
    lib = load_lib()
    out = np.zeros(4, dtype=np.float64)
    t0 = time.time()
    lib.run_thooft_twist_energy(
        gid, L, float(beta), twist,
        n_therm, n_meas, n_skip, n_or, n_blocks,
        ctypes.c_uint64(seed),
        out.ctypes.data_as(ctypes.POINTER(ctypes.c_double)),
    )
    dt = time.time() - t0
    return {
        "group": GROUP_NAMES[gid], "gid": gid, "L": L, "beta": beta, "twist": twist,
        "S_mean": float(out[0]), "S_err": float(out[1]),
        "plaq_mean": float(out[2]), "plaq_err": float(out[3]),
        "dt_s": round(dt, 3),
    }


def invert_monotone_curve(bs, ps, p_val, p_err):
    """Piecewise-linear inversion of bare 4^4 calibration curve <Re U_p>(b) -> b_eff^plaq."""
    if p_val <= ps[0]:
        return bs[0] * (p_val / max(ps[0], 1e-12)), 0.0
    if p_val >= ps[-1]:
        return bs[-1], 0.0
    for i in range(len(bs) - 1):
        if ps[i] <= p_val <= ps[i + 1]:
            dp = ps[i + 1] - ps[i]
            db = bs[i + 1] - bs[i]
            slope = dp / db
            b_est = bs[i] + (p_val - ps[i]) / slope
            b_err = p_err / max(slope, 1e-12)
            return float(b_est), float(b_err)
    return float(bs[-1]), 0.0


def main():
    t_start = time.time()
    lib = load_lib()

    # =========================================================================
    # 0. EXACT SELF-TESTS
    # =========================================================================
    print("=== [0] SELF-TESTS: Wu-Yang Monopole Boundary Flux ===")
    flux_checks = {}
    for (L1, L2, L3) in [(6, 6, 6), (8, 8, 8), (4, 12, 12)]:
        for Qm in [1, 2]:
            fl = lib.check_monopole_boundary_flux(L1, L2, L3, Qm)
            err = abs(fl - float(Qm))
            print(f"  box=({L1},{L2},{L3}) Qm={Qm}: boundary_flux/(2pi) = {fl:.12f} (err={err:.2e})")
            assert err < 1e-9, f"Monopole flux mismatch: {fl} vs {Qm}"
            flux_checks[f"{L1}x{L2}x{L3}_Q{Qm}"] = fl

    # =========================================================================
    # Build all jobs across 2A, 2B, 2C and run on 12 cores!
    # =========================================================================
    jobs_2A = []
    seed = 202612220001
    # 2A-1: Cubic boxes d=2, L in {6, 8}, beta in {2.0, 2.3, 2.6}, all 4 BCs, all 3 groups
    for L in [6, 8]:
        n_therm = 400 if L == 6 else 350
        n_meas  = 8000 if L == 6 else 6000
        for beta in [2.0, 2.3, 2.6]:
            for bc_mode in [0, 1, 2, 3]:
                for gid in [0, 1, 2]:
                    jobs_2A.append((gid, f"cubic_d2_L{L}", 2, L, L, L, beta, bc_mode,
                                    n_therm, n_meas, 2, 2, seed))
                    seed += 1
    # 2A-2: Wider slab (3d, 2d, 12, 12) = (6, 4, 12, 12) at d=2, beta in {2.0, 2.3, 2.6}, flat/ustar/monopole_Q1
    for beta in [2.0, 2.3, 2.6]:
        for bc_mode in [0, 1, 2]:
            for gid in [0, 1, 2]:
                jobs_2A.append((gid, "slab_6x4x12x12", 2, 4, 12, 12, beta, bc_mode,
                                350, 6000, 2, 2, seed))
                seed += 1

    # 2B: Calibration 4^4 (do_block=0) + 1-step sym27 RG on 8^4 -> 4^4 (do_block=1)
    calib_betas = [0.2, 0.4, 0.6, 0.8, 1.0, 1.15, 1.3, 1.45, 1.55, 1.7, 1.85, 2.0,
                   2.15, 2.3, 2.5, 2.75, 3.0, 3.5, 4.0, 4.75, 5.5, 6.5]
    jobs_2B_cal = []
    for gid in [0, 1, 2]:
        for beta in calib_betas:
            jobs_2B_cal.append(("cal4", gid, 4, beta, 0, 350, 4000, 2, 2, 20, seed))
            seed += 1

    rg_betas = [1.0, 1.5, 2.0, 2.3, 2.6, 3.0, 4.0, 5.0, 6.0]
    jobs_2B_rg = []
    for gid in [0, 1, 2]:
        for beta in rg_betas:
            jobs_2B_rg.append(("rg8to4", gid, 8, beta, 1, 300, 1200, 3, 3, 20, seed))
            seed += 1

    # 2C: 't Hooft Z_2-twist free energy on 4^4 and 6^4 across b in [0.4, 2.6]
    tw_betas = [0.4, 0.6, 0.8, 1.0, 1.2, 1.4, 1.5, 1.6, 1.8, 2.0, 2.2, 2.4, 2.6]
    jobs_2C = []
    for L in [4, 6]:
        n_therm = 400 if L == 4 else 350
        n_meas  = 16000 if L == 4 else 6000
        for gid in [0, 2, 1]:  # SU(2), O(2), U(1)
            for beta in tw_betas:
                for twist in [0, 1]:
                    jobs_2C.append((gid, L, beta, twist, n_therm, n_meas, 2, 2, 20, seed))
                    seed += 1

    print(f"Dispatching jobs on 12 cores: 2A={len(jobs_2A)}, 2B_cal={len(jobs_2B_cal)}, "
          f"2B_rg={len(jobs_2B_rg)}, 2C={len(jobs_2C)} (TOTAL={len(jobs_2A)+len(jobs_2B_cal)+len(jobs_2B_rg)+len(jobs_2C)})")

    with ProcessPoolExecutor(max_workers=12) as ex:
        t1 = time.time()
        res_2B_cal = list(ex.map(worker_exp2B, jobs_2B_cal))
        print(f"  [2B-cal] {len(res_2B_cal)} bare 4^4 calibration runs done in {time.time()-t1:.1f}s")

        # Verify exact Schwinger-Dyson identity on bare 4^4 across all 3 groups!
        sd_zscores = []
        for r in res_2B_cal:
            if r["beta"] >= 0.6:
                z = abs(r["fine_b_sd"] - r["beta"]) / max(r["fine_b_sd_err"], 1e-6)
                sd_zscores.append((z, r["group"], r["beta"], r["fine_b_sd"], r["fine_b_sd_err"]))
        sd_zscores.sort(reverse=True)
        print(f"  [SD self-test] median z = {np.median([x[0] for x in sd_zscores]):.2f}, "
              f"max z = {sd_zscores[0][0]:.2f} ({sd_zscores[0][1]} b={sd_zscores[0][2]}: "
              f"b_SD={sd_zscores[0][3]:.4f}+-{sd_zscores[0][4]:.4f})")

        t2 = time.time()
        res_2B_rg = list(ex.map(worker_exp2B, jobs_2B_rg))
        print(f"  [2B-rg]  {len(res_2B_rg)} 8^4->4^4 sym27 RG runs done in {time.time()-t2:.1f}s")

        t3 = time.time()
        res_2C = list(ex.map(worker_exp2C, jobs_2C))
        print(f"  [2C]     {len(res_2C)} 't Hooft Z_2-twist runs done in {time.time()-t3:.1f}s")

        t4 = time.time()
        res_2A = list(ex.map(worker_exp2A, jobs_2A))
        print(f"  [2A]     {len(res_2A)} open-box exterior Buffer-Gap runs done in {time.time()-t4:.1f}s")

    # =========================================================================
    # Post-process 2B: plaquette-matched b_eff^plaq & Delta b
    # =========================================================================
    cal_by_group = {}
    for gname in ["SU2", "U1", "O2"]:
        rows = sorted([r for r in res_2B_cal if r["group"] == gname], key=lambda x: x["beta"])
        cal_by_group[gname] = ([0.0] + [r["beta"] for r in rows],
                               [0.0] + [r["fine_plaq"] for r in rows])

    for r in res_2B_rg:
        bs, ps = cal_by_group[r["group"]]
        b_plaq, b_plaq_err = invert_monotone_curve(bs, ps, r["blk_plaq"], r["blk_plaq_err"])
        r["b_eff_plaq"] = b_plaq
        r["b_eff_plaq_err"] = b_plaq_err
        r["delta_b_plaq"] = r["beta"] - b_plaq
        r["delta_b_sd"] = r["beta"] - r["blk_b_sd"]

    # =========================================================================
    # Post-process 2C: Delta E_twist & thermodynamic integral Delta F_twist
    # =========================================================================
    tw_map = {(r["group"], r["L"], r["beta"], r["twist"]): r for r in res_2C}
    tw_summary = []
    for L in [4, 6]:
        for gname in ["SU2", "O2", "U1"]:
            # Integrate from b=0 (exact Delta E = 0) using trapezoidal rule
            prev_b = 0.0
            prev_dE = 0.0
            prev_var = 0.0
            F_cum = 0.0
            F_var_terms = []  # store trapezoid weights on independent grid points
            dE_list = []
            for beta in tw_betas:
                rp = tw_map[(gname, L, beta, 0)]
                rt = tw_map[(gname, L, beta, 1)]
                dE = rp["S_mean"] - rt["S_mean"]
                dE_err = math.sqrt(rp["S_err"] ** 2 + rt["S_err"] ** 2)
                dE_list.append((beta, dE, dE_err, rp["plaq_mean"], rt["plaq_mean"]))
            # Exact trapezoidal integral & variance propagation on independent b_k nodes
            b_nodes = [0.0] + [x[0] for x in dE_list]
            y_nodes = [0.0] + [x[1] for x in dE_list]
            e_nodes = [0.0] + [x[2] for x in dE_list]
            for k in range(1, len(b_nodes)):
                # Integral up to b_nodes[k]: sum_{j=1}^k 0.5*(b_j - b_{j-1})*(y_{j-1} + y_j)
                F_val = 0.0
                w_node = [0.0] * (k + 1)
                for j in range(1, k + 1):
                    h = 0.5 * (b_nodes[j] - b_nodes[j - 1])
                    F_val += h * (y_nodes[j - 1] + y_nodes[j])
                    w_node[j - 1] += h
                    w_node[j] += h
                F_err = math.sqrt(sum((w_node[j] * e_nodes[j]) ** 2 for j in range(1, k + 1)))
                tw_summary.append({
                    "group": gname, "L": L, "beta": b_nodes[k],
                    "S_per": tw_map[(gname, L, b_nodes[k], 0)]["S_mean"],
                    "S_tw":  tw_map[(gname, L, b_nodes[k], 1)]["S_mean"],
                    "dE_twist": y_nodes[k], "dE_twist_err": e_nodes[k],
                    "dF_twist": F_val, "dF_twist_err": F_err,
                    "Z_ratio_est": math.exp(-max(F_val, -50.0)),
                })

    # =========================================================================
    # Save full JSON and print crisp summary tables!
    # =========================================================================
    payload = {
        "meta": {
            "wall_time_s": round(time.time() - t_start, 2),
            "n_workers": 12,
            "flux_checks": flux_checks,
            "sd_selftest_max_z": round(sd_zscores[0][0], 3),
            "sd_selftest_median_z": round(float(np.median([x[0] for x in sd_zscores])), 3),
        },
        "exp2A_buffer_gap": res_2A,
        "exp2B_calib_4": res_2B_cal,
        "exp2B_sym27_rg": res_2B_rg,
        "exp2C_thooft_twist": tw_summary,
    }
    OUT_JSON.write_text(json.dumps(payload, indent=2))
    print(f"\nSaved {OUT_JSON} (total wall time: {time.time()-t_start:.1f}s)\n")

    print("=== SUMMARY 2A: NON-ABELIAN EXTERIOR TEST (rho_cca_all +- err | rho_line | rho_flux) ===")
    for geom in ["cubic_d2_L6", "cubic_d2_L8", "slab_6x4x12x12"]:
        print(f"\n--- {geom} ---")
        for beta in [2.0, 2.3, 2.6]:
            for bc in ["flat", "ustar", "monopole_Q1", "monopole_Q2"]:
                sub = {r["group"]: r for r in res_2A if r["geom"] == geom and r["beta"] == beta and r["bc"] == bc}
                if not sub: continue
                line = f"  b={beta:.1f} {bc:11s} |"
                for g in ["SU2", "U1", "O2"]:
                    r = sub[g]
                    line += f" {g}: {r['rho_cca_all']:.3f}+-{r['err_cca_all']:.3f} (L={r['rho_line_max']:.3f},F={r['rho_flux_max']:.3f}) |"
                print(line)

    print("\n=== SUMMARY 2B: 1-STEP 4D sym27 POLAR RG FLOW (8^4 -> 4^4) ===")
    for g in ["SU2", "U1", "O2"]:
        print(f"\n--- {g} ---")
        for r in [x for x in res_2B_rg if x["group"] == g]:
            print(f"  b={r['beta']:4.1f} | <Re U_p>={r['fine_plaq']:.4f} -> <Re V_p>={r['blk_plaq']:.4f} "
                  f"| b_eff^plaq={r['b_eff_plaq']:.3f} (db={r['delta_b_plaq']:+.3f}) "
                  f"| b_eff^SD={r['blk_b_sd']:.3f}+-{r['blk_b_sd_err']:.3f} (db={r['delta_b_sd']:+.3f}) "
                  f"| <|B|>={r['B_norm']:.4f} <RePB>={r['Re_PB']:.4f}")

    print("\n=== SUMMARY 2C: 't HOOFT Z_2-TWIST FREE ENERGY Delta F_twist(L, b) ===")
    for L in [4, 6]:
        print(f"\n--- L={L} ({L}^4) ---")
        for beta in [0.8, 1.2, 1.5, 1.6, 1.8, 2.0, 2.2, 2.4, 2.6]:
            line = f"  b={beta:4.1f} |"
            for g in ["SU2", "O2", "U1"]:
                r = [x for x in tw_summary if x["L"] == L and x["group"] == g and abs(x["beta"] - beta) < 1e-9][0]
                line += f" {g}: dE={r['dE_twist']:+6.2f}+-{r['dE_twist_err']:.2f} dF={r['dF_twist']:6.2f}+-{r['dF_twist_err']:.2f} |"
            print(line)


if __name__ == "__main__":
    main()
