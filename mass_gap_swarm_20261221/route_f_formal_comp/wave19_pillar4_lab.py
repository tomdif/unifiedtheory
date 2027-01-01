#!/usr/bin/env python3
"""
wave19_pillar4_lab.py

Wave 19 12-Core C-Accelerated Pillar-4 Chasm Lab:
  - Part 0: 5 Mandatory Exact Analytic & Consistency Self-Tests (must ALL pass!)
  - Exp 1:  Direct Nonlinear 4D Measurement of Route D's Two-Level Soft-Pin
            Score-Hessian Coarse Dobrushin Ratio (SU(2) vs U(1) vs O(2)) across:
              * straight-2 on 4^4 -> 2^4 and 6^4 -> 3^4
              * polar-projected 79-path sym27 on 4^4 -> 2^4
              * b_0 in {0.82, 1.01, 1.50, 2.00, 2.30}, alpha in {2, 4, 8, 18}
              * Backgrounds: V = I (flat), V = Savvidy (uniform flux), V ~ rho_1 (exact eq)
              * Plus fine b_0 zoom around exact rho_coarse = 1 crossing for SU(2)!
  - Exp 2:  4D SU(2) Negative-Adjoint Bhanot-Creutz Corridor (b_A <= 0 vs b_A = +0.5)
            at matched weak-coupling b_eff = b_F + (8/3) b_A in {1.50, 2.00, 2.30}:
              * 6^4 thermodynamics (<P_F>, <P_A>, chi_P, <R_{1x2}>) & 0++ glueball mass
                m_{0++} (raw & 2-step spatial APE-smeared, periodic cosh inversion!)
              * 4^3 x 8 (s = 4) WILSON_SLICE_REVEAL Eq. (6) unbiased H_BR!

Strictly confined to /Users/thomasdifiore/unifiedtheory/mass_gap_swarm_20261221/route_f_formal_comp/.
"""

import ctypes
import json
import math
import os
import sys
import time
from concurrent.futures import ThreadPoolExecutor

import numpy as np

BASE_DIR = os.path.dirname(os.path.abspath(__file__))
LIB_SH = ctypes.CDLL(os.path.join(BASE_DIR, "_wave19_score_hessian_kernel.so"))
LIB_BC = ctypes.CDLL(os.path.join(BASE_DIR, "_wave19_bhanot_creutz_kernel.so"))

c_dbl_p = ctypes.POINTER(ctypes.c_double)

LIB_SH.run_score_hessian_chain.argtypes = [
    ctypes.c_int, ctypes.c_int, ctypes.c_int, ctypes.c_int,
    ctypes.c_double, ctypes.c_double,
    ctypes.c_int, ctypes.c_int, ctypes.c_int, ctypes.c_int,
    ctypes.c_uint64, ctypes.c_uint64,
    c_dbl_p, c_dbl_p, c_dbl_p, c_dbl_p,
]
LIB_SH.run_score_hessian_chain.restype = None

LIB_BC.run_bc_64_chain.argtypes = [
    ctypes.c_int, ctypes.c_double, ctypes.c_double,
    ctypes.c_int, ctypes.c_int, ctypes.c_int,
    ctypes.c_uint64, c_dbl_p,
]
LIB_BC.run_bc_64_chain.restype = None

LIB_BC.run_bc_slice_reveal_batch.argtypes = [
    ctypes.c_int, ctypes.c_int, ctypes.c_double, ctypes.c_double,
    ctypes.c_int, ctypes.c_int,
    ctypes.c_int, ctypes.c_int, ctypes.c_int, ctypes.c_int, ctypes.c_int,
    ctypes.c_int, c_dbl_p, ctypes.c_uint64, c_dbl_p, c_dbl_p,
]
LIB_BC.run_bc_slice_reveal_batch.restype = None

N_WORKERS = 12
GROUP_NAMES = {0: "SU(2)", 1: "O(2)", 2: "U(1)"}
GROUP_RIC = {0: 2.0, 1: 0.0, 2: 0.0}
GROUP_LSI_COMPACT = {0: 2.0, 1: 1.0, 2: 1.0}  # S^3 Ric = 2; S^1 compact Haar LSI = 1


def log(msg):
    print(msg, flush=True)


# ===================== Coarse-Lattice Geometry Helpers =====================
def build_coarse_plaq_neighbors(Lc):
    """For each coarse link e = 4*X + mu on Lc^4, return the set of distinct coarse links
    f != e that share at least one coarse plaquette with e (on Lc=2, wraparound merges pairs
    so count <= 18; on Lc >= 3, count == 18 exactly)."""
    V = Lc ** 4
    Nc = 4 * V

    def idx(x0, x1, x2, x3):
        return ((x0 * Lc + x1) * Lc + x2) * Lc + x3

    up = np.zeros((V, 4), dtype=int)
    dn = np.zeros((V, 4), dtype=int)
    for x0 in range(Lc):
        for x1 in range(Lc):
            for x2 in range(Lc):
                for x3 in range(Lc):
                    s = idx(x0, x1, x2, x3)
                    c = [x0, x1, x2, x3]
                    for mu in range(4):
                        cp = list(c); cp[mu] = (cp[mu] + 1) % Lc
                        cm = list(c); cm[mu] = (cm[mu] - 1) % Lc
                        up[s, mu] = idx(*cp)
                        dn[s, mu] = idx(*cm)

    nbrs = [set() for _ in range(Nc)]
    for x in range(V):
        for mu in range(4):
            e = 4 * x + mu
            xpm = up[x, mu]
            for nu in range(4):
                if nu == mu:
                    continue
                xpn = up[x, nu]
                # Forward plaquette: (x,mu), (x+mu,nu), (x+nu,mu), (x,nu)
                for f in (4 * xpm + nu, 4 * xpn + mu, 4 * x + nu):
                    if f != e:
                        nbrs[e].add(f)
                # Backward plaquette: (x,mu), (x+mu-nu,nu), (x-nu,mu), (x-nu,nu)
                xmn = dn[x, nu]
                xpmmn = dn[xpm, nu]
                for f in (4 * xpmmn + nu, 4 * xmn + mu, 4 * xmn + nu):
                    if f != e:
                        nbrs[e].add(f)
    return [sorted(s) for s in nbrs]


PLAQ_NBRS = {2: build_coarse_plaq_neighbors(2), 3: build_coarse_plaq_neighbors(3)}


def exact_u1_gaussian_schur_str2(Lf, b0, alpha):
    """Exact weak-coupling Gaussian U(1) Schur complement Q_eff = kappa I - kappa^2 P (b0 Q_fine + kappa P^T P)^+ P^T
    on Lf^4 -> (Lf/2)^4 straight-2 blocking (used for mandatory Self-Test 3!)."""
    Lc = Lf // 2
    Vf, Vc = Lf ** 4, Lc ** 4
    Nf, Nc = 4 * Vf, 4 * Vc
    kappa = alpha * b0

    def fidx(x0, x1, x2, x3):
        return ((x0 * Lf + x1) * Lf + x2) * Lf + x3

    def cidx(x0, x1, x2, x3):
        return ((x0 * Lc + x1) * Lc + x2) * Lc + x3

    up = np.zeros((Vf, 4), dtype=int)
    for x0 in range(Lf):
        for x1 in range(Lf):
            for x2 in range(Lf):
                for x3 in range(Lf):
                    s = fidx(x0, x1, x2, x3)
                    c = [x0, x1, x2, x3]
                    for mu in range(4):
                        cp = list(c); cp[mu] = (cp[mu] + 1) % Lf
                        up[s, mu] = fidx(*cp)

    # Fine Maxwell precision Q_fine = d^T d
    Qf = np.zeros((Nf, Nf), dtype=np.float64)
    for x in range(Vf):
        for mu in range(4):
            for nu in range(mu + 1, 4):
                xpm, xpn = up[x, mu], up[x, nu]
                e0 = 4 * x + mu
                e1 = 4 * xpm + nu
                e2 = 4 * xpn + mu
                e3 = 4 * x + nu
                idx_s = [(e0, 1.0), (e1, 1.0), (e2, -1.0), (e3, -1.0)]
                for i, si in idx_s:
                    for j, sj in idx_s:
                        Qf[i, j] += si * sj

    # Straight-2 blocking matrix P (Nc x Nf)
    P = np.zeros((Nc, Nf), dtype=np.float64)
    for x0 in range(Lc):
        for x1 in range(Lc):
            for x2 in range(Lc):
                for x3 in range(Lc):
                    X = cidx(x0, x1, x2, x3)
                    fx = fidx(2 * x0, 2 * x1, 2 * x2, 2 * x3)
                    for mu in range(4):
                        e = 4 * X + mu
                        fx1 = up[fx, mu]
                        P[e, 4 * fx + mu] = 1.0
                        P[e, 4 * fx1 + mu] = 1.0

    # Conditional Hessian H_cond = b0 * Qf + kappa * P^T P (invert via eigh dropping pure-gauge zero modes!)
    H = b0 * Qf + kappa * (P.T @ P)
    evals, evecs = np.linalg.eigh(H)
    # Pure fine gauge modes that vanish on coarse lattice have eigenvalue 0;
    # coarse-gauge modes lie in Im(P^T) so have nonzero eigenvalue (except constant modes).
    inv_evals = np.where(evals > 1e-8, 1.0 / evals, 0.0)
    Hinv = (evecs * inv_evals) @ evecs.T
    Sig = (kappa ** 2) * (P @ Hinv @ P.T)
    Qeff = kappa * np.eye(Nc) - Sig

    # Check gauge invariance of Qeff on a coarse vertex star!
    diag_val = float(Qeff[0, 0])
    sig_diag = float(Sig[0, 0])
    nbrs = PLAQ_NBRS[Lc][0]
    off_18 = float(sum(abs(Sig[0, f]) for f in nbrs))
    off_all = float(sum(abs(Sig[0, f]) for f in range(Nc) if f != 0))
    return {
        "lam_diag_bare": diag_val,
        "sigma_ee": sig_diag,
        "S_off_18": off_18,
        "S_off_all": off_all,
        "Qeff_row0_abs_sum": float(sum(abs(Qeff[0, f]) for f in range(Nc) if f != 0)),
        "min_nz_eval_H": float(evals[evals > 1e-8].min()),
    }


# ===================== Exp 1 Analysis & Multi-Thread Runner =====================
def op_norm_block(mat):
    """Exact spectral / operator norm of a d x d matrix (d = 1 or 3)."""
    if mat.shape[0] == 1:
        return float(abs(mat[0, 0]))
    return float(np.linalg.svd(mat, compute_uv=False)[0])


def split_sv_pair(matA, matB):
    """Unbiased cross-split singular-value estimator for ||Sigma_{ef}||_op:
    E[split_sv_pair] == 0 IDENTICALLY when true Sigma_{ef} == 0,
    and <= ||Sigma_{ef}||_op with O(1/N) tightness when nonzero!"""
    if matA.shape[0] == 1:
        a, b = float(matA[0, 0]), float(matB[0, 0])
        sa = 1.0 if a >= 0.0 else -1.0
        sb = 1.0 if b >= 0.0 else -1.0
        return 0.5 * (sa * b + sb * a)
    uA, _, vtA = np.linalg.svd(matA)
    uB, _, vtB = np.linalg.svd(matB)
    vA = vtA[0]
    vB = vtB[0]
    est1 = float(uA[:, 0] @ matB @ vA)
    est2 = float(uB[:, 0] @ matA @ vB)
    return 0.5 * (est1 + est2)


def analyze_score_hessian_chains(group_id, Lf, bg_mode, b0, alpha, n_probe, chain_results):
    """Aggregate n_chains independent conditional runs U | V into exact Bakry-Emery
    Score-Hessian stiffness lambda_diag and coarse Dobrushin row-sum ratios rho_coarse,
    with BOTH split-vector noise-debiased sums and jackknife standard errors!"""
    Lc = Lf // 2
    Nc = 4 * (Lc ** 4)
    d = 3 if group_id == 0 else 1
    kappa = alpha * b0
    k2 = kappa * kappa
    c_ric = GROUP_RIC[group_id]
    c_lsi = GROUP_LSI_COMPACT[group_id]
    n_ch = len(chain_results)
    half = n_ch // 2

    dots = np.array([r[0] for r in chain_results])  # (n_ch, Nc)
    covs = np.array([r[2] for r in chain_results])  # (n_ch, n_probe*d, Nc*d)
    metas = np.array([r[3] for r in chain_results])  # (n_ch, 6)

    # Full-average & two-half-averages
    mean_dot = dots.mean(axis=0)
    cov_all = covs.mean(axis=0) * k2
    cov_A = covs[:half].mean(axis=0) * k2
    cov_B = covs[half:].mean(axis=0) * k2

    nbrs_all = PLAQ_NBRS[Lc]

    # Compute per-probe-link observables
    lam_bare_list = []
    lam_ric_list = []
    lam_lsi_list = []
    lam_art2_list = []
    sig_ee_max_list = []
    s_off_18_raw = []
    s_off_18_split = []
    s_off_all_raw = []
    s_off_all_split = []
    dot_list = []

    for e in range(n_probe):
        sl_e = slice(e * d, (e + 1) * d)
        S_ee = cov_all[sl_e, sl_e]
        S_ee_sym = 0.5 * (S_ee + S_ee.T)
        lmax_ee = float(np.linalg.eigvalsh(S_ee_sym)[-1]) if d == 3 else float(S_ee_sym[0, 0])
        edot = float(mean_dot[e])
        lbare = kappa * edot - lmax_ee
        lric = c_ric + lbare
        llsi = c_lsi + lbare
        lart2 = 2.0 + lbare

        dot_list.append(edot)
        sig_ee_max_list.append(lmax_ee)
        lam_bare_list.append(lbare)
        lam_ric_list.append(lric)
        lam_lsi_list.append(llsi)
        lam_art2_list.append(lart2)

        nset = set(nbrs_all[e])
        r18, sp18, rall, spall = 0.0, 0.0, 0.0, 0.0
        for f in range(Nc):
            if f == e:
                continue
            sl_f = slice(f * d, (f + 1) * d)
            M = cov_all[sl_e, sl_f]
            MA = cov_A[sl_e, sl_f]
            MB = cov_B[sl_e, sl_f]
            val_raw = op_norm_block(M)
            val_sp = split_sv_pair(MA, MB)
            rall += val_raw
            spall += val_sp
            if f in nset:
                r18 += val_raw
                sp18 += val_sp
        s_off_18_raw.append(r18)
        s_off_18_split.append(sp18)
        s_off_all_raw.append(rall)
        s_off_all_split.append(spall)

    # For V = I (translation invariant), average over all probe links e for ultra-low variance;
    # for V = Savvidy or V ~ rho_1, take BOTH mean AND worst-case (max rho / min lambda_diag) over probe links!
    def safe_ratio(num, den):
        return float(num / den) if den > 1e-6 else float("inf")

    if bg_mode == 0:
        # Translation-invariant exact average!
        lam_bare = float(np.mean(lam_bare_list))
        lam_ric = float(np.mean(lam_ric_list))
        lam_lsi = float(np.mean(lam_lsi_list))
        lam_art2 = float(np.mean(lam_art2_list))
        S18_sp = float(np.mean(s_off_18_split))
        S18_raw = float(np.mean(s_off_18_raw))
        Sall_sp = float(np.mean(s_off_all_split))
        Sall_raw = float(np.mean(s_off_all_raw))
        rho_18_ric = safe_ratio(S18_sp, lam_ric)
        rho_all_ric = safe_ratio(Sall_sp, lam_ric)
        rho_all_raw_ric = safe_ratio(Sall_raw, lam_ric)
        rho_all_lsi = safe_ratio(Sall_sp, lam_lsi)
        rho_all_art2 = safe_ratio(Sall_sp, lam_art2)
    else:
        # Worst-case over probe links (exact Dobrushin max_e!) plus mean
        ratios_all_ric = [safe_ratio(s_off_all_split[i], lam_ric_list[i]) for i in range(n_probe)]
        ratios_18_ric = [safe_ratio(s_off_18_split[i], lam_ric_list[i]) for i in range(n_probe)]
        ratios_all_raw_ric = [safe_ratio(s_off_all_raw[i], lam_ric_list[i]) for i in range(n_probe)]
        ratios_all_lsi = [safe_ratio(s_off_all_split[i], lam_lsi_list[i]) for i in range(n_probe)]
        ratios_all_art2 = [safe_ratio(s_off_all_split[i], lam_art2_list[i]) for i in range(n_probe)]
        worst = int(np.argmax(ratios_all_ric))
        lam_bare = float(lam_bare_list[worst])
        lam_ric = float(lam_ric_list[worst])
        lam_lsi = float(lam_lsi_list[worst])
        lam_art2 = float(lam_art2_list[worst])
        S18_sp = float(s_off_18_split[worst])
        S18_raw = float(s_off_18_raw[worst])
        Sall_sp = float(s_off_all_split[worst])
        Sall_raw = float(s_off_all_raw[worst])
        rho_18_ric = float(ratios_18_ric[worst])
        rho_all_ric = float(ratios_all_ric[worst])
        rho_all_raw_ric = float(ratios_all_raw_ric[worst])
        rho_all_lsi = float(ratios_all_lsi[worst])
        rho_all_art2 = float(ratios_all_art2[worst])

    # Jackknife SE over chains for lam_bare, S18_raw, and rho_all_ric (using leave-one-chain-out!)
    jk_lam_bare = []
    jk_s18 = []
    jk_rho_ric = []
    for drop in range(n_ch):
        mask = np.ones(n_ch, dtype=bool); mask[drop] = False
        md_j = dots[mask].mean(axis=0)
        cv_j = covs[mask].mean(axis=0) * k2
        # Evaluate on probe 0 (or mean over probes for V=I)
        idxs = range(n_probe) if bg_mode == 0 else [worst]
        lbs, s18s, rhos = [], [], []
        for e in idxs:
            sl_e = slice(e * d, (e + 1) * d)
            Se = 0.5 * (cv_j[sl_e, sl_e] + cv_j[sl_e, sl_e].T)
            lme = float(np.linalg.eigvalsh(Se)[-1]) if d == 3 else float(Se[0, 0])
            lb = kappa * float(md_j[e]) - lme
            lr = c_ric + lb
            s18 = sum(op_norm_block(cv_j[sl_e, slice(f * d, (f + 1) * d)]) for f in nbrs_all[e])
            sall = sum(op_norm_block(cv_j[sl_e, slice(f * d, (f + 1) * d)]) for f in range(Nc) if f != e)
            lbs.append(lb)
            s18s.append(s18)
            rhos.append(sall / lr if lr > 1e-6 else float("inf"))
        jk_lam_bare.append(float(np.mean(lbs)))
        jk_s18.append(float(np.mean(s18s)))
        jk_rho_ric.append(float(np.mean(rhos)))

    def jk_se(vals):
        arr = np.array(vals, dtype=float)
        if not np.all(np.isfinite(arr)):
            return float("nan")
        n = len(arr)
        return float(math.sqrt((n - 1.0) / n * np.sum((arr - arr.mean()) ** 2)))

    return {
        "group": GROUP_NAMES[group_id],
        "Lf": Lf,
        "Lc": Lc,
        "b0": b0,
        "alpha": alpha,
        "kappa": kappa,
        "bg_mode": bg_mode,
        "mean_dot": float(np.mean(dot_list)),
        "sig_ee_max": float(np.mean(sig_ee_max_list)),
        "lam_diag_bare": lam_bare,
        "lam_diag_bare_se": jk_se(jk_lam_bare),
        "lam_diag_ric": lam_ric,
        "lam_diag_lsi": lam_lsi,
        "lam_diag_art2": lam_art2,
        "S_off_18_split": S18_sp,
        "S_off_18_raw": S18_raw,
        "S_off_18_se": jk_se(jk_s18),
        "S_off_all_split": Sall_sp,
        "S_off_all_raw": Sall_raw,
        "rho_18_ric": rho_18_ric,
        "rho_all_split_ric": rho_all_ric,
        "rho_all_raw_ric": rho_all_raw_ric,
        "rho_all_ric_se": jk_se(jk_rho_ric),
        "rho_all_split_lsi": rho_all_lsi,
        "rho_all_split_art2": rho_all_art2,
        "b_eff_cov18": S18_sp / max(1, len(nbrs_all[0])),
        "mean_lam_ric_probes": float(np.mean(lam_ric_list)),
        "mean_rho_split_ric_probes": float(np.mean([safe_ratio(s_off_all_split[i], lam_ric_list[i]) for i in range(n_probe)])),
        "plaq_fine": float(metas[:, 0].mean()),
        "norm_A": float(metas[:, 1].mean()),
        "acc_rate": float(metas[:, 2].mean()),
        "lag1_auto": float(metas[:, 3].mean()),
        "sav_err12": float(metas[:, 4].max()),
        "sav_erroth": float(metas[:, 5].max()),
    }


def run_score_hessian_point(pool, group_id, Lf, block_mode, bg_mode, b0, alpha,
                            n_chains, n_therm, n_meas, n_skip, n_probe, bg_seed, base_seed):
    Lc = Lf // 2
    Nc = 4 * (Lc ** 4)
    d = 3 if group_id == 0 else 1

    def worker(ci):
        md = np.zeros(Nc, dtype=np.float64)
        mt = np.zeros(Nc * d, dtype=np.float64)
        cv = np.zeros((n_probe * d, Nc * d), dtype=np.float64)
        meta = np.zeros(6, dtype=np.float64)
        cseed = (base_seed + 1000003 * (ci + 1)) & 0xFFFFFFFFFFFFFFFF
        LIB_SH.run_score_hessian_chain(
            group_id, Lf, block_mode, bg_mode,
            float(b0), float(alpha),
            n_therm, n_meas, n_skip, n_probe,
            ctypes.c_uint64(bg_seed), ctypes.c_uint64(cseed),
            md.ctypes.data_as(c_dbl_p),
            mt.ctypes.data_as(c_dbl_p),
            cv.ctypes.data_as(c_dbl_p),
            meta.ctypes.data_as(c_dbl_p),
        )
        return md, mt, cv, meta

    results = list(pool.map(worker, range(n_chains)))
    res = analyze_score_hessian_chains(group_id, Lf, bg_mode, b0, alpha, n_probe, results)
    res["block_mode"] = "sym27" if block_mode == 1 else "straight-2"
    return res


# ===================== Exp 2 Analysis & Multi-Thread Runners =====================
def invert_periodic_cosh_mass(r_val, L, t0):
    """Solve C(t0) / C(t0 + 1) = cosh(m*(L/2 - t0)) / cosh(m*(L/2 - t0 - 1)) for m > 0."""
    if not (np.isfinite(r_val) and r_val > 1.0):
        return float("nan")
    h0 = 0.5 * L - t0
    h1 = 0.5 * L - (t0 + 1)
    if h1 < 0.0:
        return float("nan")
    # Bisect m in [0, 10]
    lo, hi = 0.0, 10.0
    for _ in range(60):
        mid = 0.5 * (lo + hi)
        val = math.cosh(mid * h0) / math.cosh(mid * h1)
        if val < r_val:
            lo = mid
        else:
            hi = mid
    return 0.5 * (lo + hi)


def run_bc_64_point(pool, L, b_eff, bA, n_chains, n_therm, n_meas, n_skip, base_seed):
    bF = b_eff - (8.0 / 3.0) * bA

    def worker(ci):
        out = np.zeros(16, dtype=np.float64)
        cseed = (base_seed + 1000033 * (ci + 1)) & 0xFFFFFFFFFFFFFFFF
        LIB_BC.run_bc_64_chain(
            L, float(bF), float(bA), n_therm, n_meas, n_skip,
            ctypes.c_uint64(cseed), out.ctypes.data_as(c_dbl_p),
        )
        return out

    arr = np.array(list(pool.map(worker, range(n_chains))))  # (n_chains, 16)
    mean = arr.mean(axis=0)
    se = arr.std(axis=0, ddof=1) / math.sqrt(n_chains)

    # Jackknife effective masses on C_raw and C_ape!
    def jk_mass(c_idx, t0):
        c0 = mean[c_idx + t0]
        c1 = mean[c_idx + t0 + 1]
        m_full = invert_periodic_cosh_mass(c0 / c1, L, t0) if (c0 > 0 and c1 > 0) else float("nan")
        jks = []
        for drop in range(n_chains):
            sub = np.delete(arr, drop, axis=0).mean(axis=0)
            s0, s1 = sub[c_idx + t0], sub[c_idx + t0 + 1]
            if s0 > 0 and s1 > 0 and s0 > s1:
                jks.append(invert_periodic_cosh_mass(s0 / s1, L, t0))
        if len(jks) == n_chains and np.all(np.isfinite(jks)):
            jarr = np.array(jks)
            mse = float(math.sqrt((n_chains - 1.0) / n_chains * np.sum((jarr - jarr.mean()) ** 2)))
        else:
            mse = float("nan")
        return m_full, mse

    m_raw_01, m_raw_01_se = jk_mass(6, 0)
    m_ape_01, m_ape_01_se = jk_mass(10, 0)
    m_ape_12, m_ape_12_se = jk_mass(10, 1)

    return {
        "L": L,
        "b_eff": b_eff,
        "bF": bF,
        "bA": bA,
        "P_F": float(mean[0]), "P_F_se": float(se[0]),
        "P_A": float(mean[1]), "P_A_se": float(se[1]),
        "chi_P": float(mean[2]), "chi_P_se": float(se[2]),
        "R_1x2": float(mean[3]), "R_1x2_se": float(se[3]),
        "RP_gap_R_minus_P2": float(mean[3] - mean[0] ** 2),
        "acc_kp": float(mean[4]),
        "acc_mh": float(mean[5]),
        "C_raw": [float(mean[6 + k]) for k in range(4)],
        "C_raw_se": [float(se[6 + k]) for k in range(4)],
        "C_ape": [float(mean[10 + k]) for k in range(4)],
        "C_ape_se": [float(se[10 + k]) for k in range(4)],
        "m0pp_raw_01": m_raw_01, "m0pp_raw_01_se": m_raw_01_se,
        "m0pp_ape_01": m_ape_01, "m0pp_ape_01_se": m_ape_01_se,
        "m0pp_ape_12": m_ape_12, "m0pp_ape_12_se": m_ape_12_se,
    }


def run_bc_slice_reveal_point(pool, Ls, s, b_eff, bA, tree_fix, use_rb,
                              n_workers, n_outer_per_w, n_outer_therm, n_outer_skip,
                              n_inner_therm, n_inner_meas, t_grid, base_seed):
    bF = b_eff - (8.0 / 3.0) * bA
    tg = np.ascontiguousarray(t_grid, dtype=np.float64)
    nt = len(tg)

    def worker(wi):
        cu = np.zeros(nt, dtype=np.float64)
        cs = np.zeros(nt, dtype=np.float64)
        wseed = (base_seed + 1000037 * (wi + 1)) & 0xFFFFFFFFFFFFFFFF
        LIB_BC.run_bc_slice_reveal_batch(
            Ls, s, float(bF), float(bA),
            int(tree_fix), int(use_rb),
            n_outer_per_w, n_outer_therm, n_outer_skip,
            n_inner_therm, n_inner_meas,
            nt, tg.ctypes.data_as(c_dbl_p),
            ctypes.c_uint64(wseed),
            cu.ctypes.data_as(c_dbl_p),
            cs.ctypes.data_as(c_dbl_p),
        )
        return cu

    curves = np.array(list(pool.map(worker, range(n_workers))))  # (n_workers, nt)
    c_mean = curves.mean(axis=0)
    c_se = curves.std(axis=0, ddof=1) / math.sqrt(n_workers)

    # Trapezoidal integration H_BR = \int_0^{Tmax} C_unb(t) dt per worker -> exact SE!
    trapz_fn = getattr(np, "trapezoid", np.trapz)
    H_workers = np.array([
        float(trapz_fn(curves[w], tg)) + float(tg[-1] * max(0.0, curves[w, -1]))
        for w in range(n_workers)
    ])
    H_mean = float(H_workers.mean())
    H_se = float(H_workers.std(ddof=1) / math.sqrt(n_workers))

    return {
        "Ls": Ls, "s": s, "b_eff": b_eff, "bF": bF, "bA": bA,
        "tree_fix": tree_fix, "use_rb": use_rb,
        "n_outer_total": n_workers * n_outer_per_w,
        "H_BR": H_mean, "H_BR_se": H_se,
        "C_t0": float(c_mean[0]), "C_t0_se": float(c_se[0]),
        "C_tmax": float(c_mean[-1]), "C_tmax_se": float(c_se[-1]),
        "t_grid": [float(x) for x in tg],
        "C_curve": [float(x) for x in c_mean],
        "C_curve_se": [float(x) for x in c_se],
    }


def main():
    t0 = time.time()
    out_all = {"self_tests": {}, "exp1": {}, "exp2": {}}

    with ThreadPoolExecutor(max_workers=N_WORKERS) as pool:
        log("=" * 78)
        log("WAVE 19 PART 2 — MANDATORY EXACT SELF-TESTS (5/5 MUST PASS)")
        log("=" * 78)

        # ---- Self-Test 1: b0 = 0 Haar Zero-Curvature Identity (ALL 3 groups) ----
        st1 = {}
        # Analytical Bessel ratios at kappa = 4.0:
        # SU(2): I_2(4)/I_1(4), U(1)/O(2): I_1(4)/I_0(4)
        def bess(n, z):
            s = 0.0
            for k in range(50):
                s += ((0.5 * z) ** (2 * k + n)) / (math.factorial(k) * math.factorial(k + n))
            return s

        ex_su2 = bess(2, 4.0) / bess(1, 4.0)
        ex_u1 = bess(1, 4.0) / bess(0, 4.0)
        ex_o2 = bess(1, 4.0) / (bess(0, 4.0) + 1.0)  # Exact O(2) = S^1_+ \sqcup S^1_- (opposite branch has weight 1, trace 0!)
        for gid, ex_dot in [(0, ex_su2), (2, ex_u1), (1, ex_o2)]:
            r = run_score_hessian_point(
                pool, gid, 4, 0, 0, 1e-12, 4e12,
                n_chains=12, n_therm=100, n_meas=1200, n_skip=1, n_probe=16,
                bg_seed=101, base_seed=1000 + 100 * gid
            )
            err_dot = abs(r["mean_dot"] - ex_dot)
            err_lb = abs(r["lam_diag_bare"])
            err_off = abs(r["S_off_all_split"])
            ok = (err_dot < 0.005) and (err_lb < 0.06) and (err_off < 0.08)
            st1[GROUP_NAMES[gid]] = {
                "mean_dot": r["mean_dot"], "exact_dot": ex_dot, "err_dot": err_dot,
                "lam_diag_bare": r["lam_diag_bare"], "lam_diag_ric": r["lam_diag_ric"],
                "S_off_all_split": r["S_off_all_split"], "pass": ok,
            }
            log(f"  [ST1 {GROUP_NAMES[gid]:5s} b0=0,k=4] dot={r['mean_dot']:.5f} (ex {ex_dot:.5f}), "
                f"lam_bare={r['lam_diag_bare']:+.4f} (ex 0), lam_ric={r['lam_diag_ric']:.4f}, "
                f"S_off_sp={r['S_off_all_split']:+.4f} -> {'PASS' if ok else 'FAIL'}")
            assert ok, f"Self-Test 1 failed for {GROUP_NAMES[gid]}!"
        out_all["self_tests"]["st1_haar_zero_curvature"] = st1

        # ---- Self-Test 2: Exact Savvidy Periodic Flux (Lc=2 and Lc=3, ALL 3 groups) ----
        st2 = {}
        for Lf in (4, 6):
            for gid in (0, 1, 2):
                r = run_score_hessian_point(
                    pool, gid, Lf, 0, 1, 1.0, 4.0,
                    n_chains=2, n_therm=10, n_meas=20, n_skip=1, n_probe=2,
                    bg_seed=202, base_seed=2000 + 10 * Lf + gid
                )
                ok = (r["sav_err12"] < 1e-13) and (r["sav_erroth"] < 1e-13)
                key = f"{GROUP_NAMES[gid]}_L{Lf}"
                st2[key] = {"sav_err12": r["sav_err12"], "sav_erroth": r["sav_erroth"], "pass": ok}
                assert ok, f"Self-Test 2 failed for {key}!"
        log(f"  [ST2 Savvidy periodic flux Lc=2,3 ALL 3 groups] max_err = "
            f"{max(max(v['sav_err12'], v['sav_erroth']) for v in st2.values()):.2e} -> PASS")
        out_all["self_tests"]["st2_savvidy_flux"] = st2

        # ---- Self-Test 3: Exact Weak-Coupling U(1) Gaussian Schur Complement (b0=50, alpha=4) ----
        ex_g = exact_u1_gaussian_schur_str2(4, 50.0, 4.0)
        mc_g = run_score_hessian_point(
            pool, 2, 4, 0, 0, 50.0, 4.0,
            n_chains=12, n_therm=200, n_meas=1500, n_skip=1, n_probe=16,
            bg_seed=303, base_seed=3000
        )
        # Note: compact cos(dth) has O(1/b0) ~ 1-2% anharmonic shift relative to pure quadratic!
        rel_lb = abs(mc_g["lam_diag_bare"] - ex_g["lam_diag_bare"]) / ex_g["lam_diag_bare"]
        rel_s18 = abs(mc_g["S_off_18_split"] - ex_g["S_off_18"]) / ex_g["S_off_18"]
        ok_st3 = (rel_lb < 0.04) and (rel_s18 < 0.04)
        st3 = {
            "exact": ex_g,
            "mc_lam_bare": mc_g["lam_diag_bare"], "mc_S_off_18": mc_g["S_off_18_split"],
            "mc_S_off_all": mc_g["S_off_all_split"],
            "rel_err_lam_bare": rel_lb, "rel_err_S18": rel_s18, "pass": ok_st3,
        }
        log(f"  [ST3 U(1) b0=50,a=4 Schur] lam_bare MC={mc_g['lam_diag_bare']:.2f} vs Ex={ex_g['lam_diag_bare']:.2f} "
            f"({100*rel_lb:.2f}%), S18 MC={mc_g['S_off_18_split']:.2f} vs Ex={ex_g['S_off_18']:.2f} "
            f"({100*rel_s18:.2f}%) -> {'PASS' if ok_st3 else 'FAIL'}")
        assert ok_st3, "Self-Test 3 failed!"
        out_all["self_tests"]["st3_u1_gaussian_schur"] = st3

        # ---- Self-Test 4: Mixed Action b_A = 0 exact Wilson plaquette + RP check on 6^4 ----
        st4_w = run_bc_64_point(pool, 6, 2.30, 0.0, n_chains=12, n_therm=150, n_meas=500, n_skip=2, base_seed=4000)
        st4_m = run_bc_64_point(pool, 6, 2.30, -1.0, n_chains=4, n_therm=150, n_meas=200, n_skip=2, base_seed=4500)
        ok_st4 = (abs(st4_w["P_F"] - 0.6025) < 0.004) and (st4_w["acc_kp"] > 0.9999) and (st4_w["RP_gap_R_minus_P2"] > 0.01) and (0.25 < st4_m["acc_mh"] < 0.75)
        out_all["self_tests"]["st4_bc_64_wilson"] = {
            "P_F_230": st4_w["P_F"], "P_F_se": st4_w["P_F_se"],
            "RP_gap": st4_w["RP_gap_R_minus_P2"], "acc_kp_bA0": st4_w["acc_kp"],
            "acc_mh_bAm1": st4_m["acc_mh"], "pass": ok_st4,
        }
        log(f"  [ST4 BC 6^4 b=2.30,bA=0] <P_F>={st4_w['P_F']:.5f}±{st4_w['P_F_se']:.5f} (ex 0.6025), "
            f"R-P^2={st4_w['RP_gap_R_minus_P2']:+.4f}, acc_kp={st4_w['acc_kp']:.4f}, "
            f"acc_mh(bA=-1)={st4_m['acc_mh']:.3f} -> {'PASS' if ok_st4 else 'FAIL'}")
        assert ok_st4, "Self-Test 4 failed!"

        # ---- Self-Test 5: Slice-Reveal Eq. (6) at b_F=2.30, b_A=0 matches Wave 18 (1.614 ± 0.125) ----
        t_grid_sr = np.array([
            0.0, 0.05, 0.15, 0.35, 0.75, 1.5, 3.0, 6.0, 12.0, 24.0,
            45.0, 80.0, 140.0, 240.0
        ], dtype=np.float64)
        st5_rb = run_bc_slice_reveal_point(
            pool, 4, 4, 2.30, 0.0, tree_fix=1, use_rb=1,
            n_workers=12, n_outer_per_w=8, n_outer_therm=80, n_outer_skip=8,
            n_inner_therm=16, n_inner_meas=36, t_grid=t_grid_sr, base_seed=5000
        )
        st5_norb = run_bc_slice_reveal_point(
            pool, 4, 4, 2.30, 0.0, tree_fix=1, use_rb=0,
            n_workers=12, n_outer_per_w=8, n_outer_therm=80, n_outer_skip=8,
            n_inner_therm=16, n_inner_meas=36, t_grid=t_grid_sr, base_seed=5500
        )
        diff_rb = abs(st5_rb["H_BR"] - st5_norb["H_BR"]) / math.sqrt(st5_rb["H_BR_se"]**2 + st5_norb["H_BR_se"]**2 + 1e-12)
        z_w18 = abs(st5_rb["H_BR"] - 1.614) / math.sqrt(st5_rb["H_BR_se"]**2 + 0.125**2)
        ok_st5 = (0.9 < st5_rb["H_BR"] < 2.5) and (z_w18 < 3.0) and (diff_rb < 3.0)
        out_all["self_tests"]["st5_slice_reveal_bA0"] = {
            "H_BR_rb1": st5_rb["H_BR"], "se_rb1": st5_rb["H_BR_se"],
            "H_BR_rb0": st5_norb["H_BR"], "se_rb0": st5_norb["H_BR_se"],
            "z_rb_vs_norb": diff_rb, "z_vs_wave18": z_w18, "pass": ok_st5,
        }
        log(f"  [ST5 Slice-Reveal b=2.30,bA=0] H_BR(RB=1)={st5_rb['H_BR']:.3f}±{st5_rb['H_BR_se']:.3f} (z_W18={z_w18:.2f}), "
            f"H_BR(RB=0)={st5_norb['H_BR']:.3f}±{st5_norb['H_BR_se']:.3f} (z_RB={diff_rb:.2f}, Wave18=1.614±0.125) -> "
            f"{'PASS' if ok_st5 else 'FAIL'}")
        assert ok_st5, "Self-Test 5 failed!"
        log(f"ALL 5/5 MANDATORY SELF-TESTS PASSED in {time.time()-t0:.1f}s!\n")

        # =========================================================================
        # EXPERIMENT 1: TWO-LEVEL SCORE-HESSIAN COARSE DOBRUSHIN RATIO
        # =========================================================================
        t1 = time.time()
        log("=" * 78)
        log("EXPERIMENT 1A — straight-2 (4^4 -> 2^4) V = I ACROSS b0 & alpha (SU(2) vs U(1) vs O(2))")
        log("=" * 78)
        b0_list = [0.82, 1.01, 1.50, 2.00, 2.30]
        alpha_list = [2.0, 4.0, 8.0, 18.0]

        exp1_str2_4_flat = []
        seed_ctr = 10000
        for b0 in b0_list:
            for al in alpha_list:
                row_str = f"  b0={b0:4.2f} a={al:4.1f} |"
                for gid in (0, 2, 1):
                    seed_ctr += 100
                    r = run_score_hessian_point(
                        pool, gid, 4, 0, 0, b0, al,
                        n_chains=12, n_therm=140, n_meas=1200, n_skip=1, n_probe=16,
                        bg_seed=1, base_seed=seed_ctr
                    )
                    exp1_str2_4_flat.append(r)
                    row_str += (f" {GROUP_NAMES[gid]}:lam={r['lam_diag_ric']:5.2f},S={r['S_off_all_split']:5.2f},"
                                f"rho={r['rho_all_split_ric']:5.3f}(a2={r['rho_all_split_art2']:5.3f}) |")
                log(row_str)
        out_all["exp1"]["str2_4_flat"] = exp1_str2_4_flat

        log("\n" + "=" * 78)
        log("EXPERIMENT 1B — straight-2 (4^4 -> 2^4) V = SAVVIDY & V ~ rho_1 (alpha in {4, 18})")
        log("=" * 78)
        exp1_str2_4_sav = []
        exp1_str2_4_eq = []
        for b0 in b0_list:
            for al in (4.0, 18.0):
                # Savvidy: probe 8 links covering x1=0,1 x mu=0,1,2,3!
                # Note on Lc=2, sites 0=(0,0,0,0) and 4=(0,1,0,0), so n_probe=20 covers sites 0..4 (both x1=0 and x1=1)!
                s_row = f"  [SAV] b0={b0:4.2f} a={al:4.1f} |"
                for gid in (0, 2, 1):
                    seed_ctr += 100
                    r = run_score_hessian_point(
                        pool, gid, 4, 0, 1, b0, al,
                        n_chains=12, n_therm=140, n_meas=1200, n_skip=1, n_probe=20,
                        bg_seed=777, base_seed=seed_ctr
                    )
                    exp1_str2_4_sav.append(r)
                    s_row += f" {GROUP_NAMES[gid]}:rho_max={r['rho_all_split_ric']:5.3f}(mean={r['mean_rho_split_ric_probes']:5.3f},lam={r['lam_diag_ric']:5.2f}) |"
                log(s_row)

                # Equilibrium V ~ rho_1: average over 3 independent equilibrium draws V^(r)!
                e_row = f"  [EQ ] b0={b0:4.2f} a={al:4.1f} |"
                for gid in (0, 2, 1):
                    eq_draws = []
                    for dr in range(3):
                        seed_ctr += 100
                        r = run_score_hessian_point(
                            pool, gid, 4, 0, 2, b0, al,
                            n_chains=12, n_therm=140, n_meas=800, n_skip=1, n_probe=16,
                            bg_seed=90000 + 1000 * dr + 100 * gid + int(100 * b0) + int(al),
                            base_seed=seed_ctr
                        )
                        eq_draws.append(r)
                    # Summarize across 3 equilibrium draws
                    agg = dict(eq_draws[0])
                    agg["n_eq_draws"] = 3
                    agg["eq_rho_max_mean"] = float(np.mean([d["rho_all_split_ric"] for d in eq_draws]))
                    agg["eq_rho_max_worst"] = float(np.max([d["rho_all_split_ric"] for d in eq_draws]))
                    agg["eq_rho_mean_links"] = float(np.mean([d["mean_rho_split_ric_probes"] for d in eq_draws]))
                    agg["eq_lam_ric_min"] = float(np.min([d["lam_diag_ric"] for d in eq_draws]))
                    agg["eq_S_off_mean"] = float(np.mean([d["S_off_all_split"] for d in eq_draws]))
                    agg["eq_rho_art2_mean"] = float(np.mean([d["rho_all_split_art2"] for d in eq_draws]))
                    exp1_str2_4_eq.append(agg)
                    e_row += f" {GROUP_NAMES[gid]}:rho_eq={agg['eq_rho_max_mean']:5.3f}(meanL={agg['eq_rho_mean_links']:5.3f},lamMin={agg['eq_lam_ric_min']:5.2f}) |"
                log(e_row)
        out_all["exp1"]["str2_4_savvidy"] = exp1_str2_4_sav
        out_all["exp1"]["str2_4_eq"] = exp1_str2_4_eq

        # Fine zoom on SU(2) crossing rho_coarse = 1 for straight-2 (4^4 -> 2^4)
        log("\n  --- Fine b0 zoom for SU(2) straight-2 (4^4 -> 2^4, alpha = 4 & 18, V = I & Savvidy) ---")
        exp1_su2_zoom = []
        for al in (4.0, 18.0):
            for b0 in (1.10, 1.25, 1.40, 1.60, 1.75, 1.90, 2.15):
                seed_ctr += 100
                rf = run_score_hessian_point(
                    pool, 0, 4, 0, 0, b0, al,
                    n_chains=12, n_therm=140, n_meas=1200, n_skip=1, n_probe=16,
                    bg_seed=1, base_seed=seed_ctr
                )
                seed_ctr += 100
                rs = run_score_hessian_point(
                    pool, 0, 4, 0, 1, b0, al,
                    n_chains=12, n_therm=140, n_meas=1200, n_skip=1, n_probe=20,
                    bg_seed=777, base_seed=seed_ctr
                )
                exp1_su2_zoom.append({"alpha": al, "b0": b0, "flat": rf, "savvidy": rs})
                log(f"  [ZOOM SU(2)] a={al:4.1f} b0={b0:4.2f}: FLAT rho={rf['rho_all_split_ric']:.4f}±{rf['rho_all_ric_se']:.4f} "
                    f"(lam={rf['lam_diag_ric']:.3f}, S={rf['S_off_all_split']:.3f}) | "
                    f"SAV rho_max={rs['rho_all_split_ric']:.4f} (mean={rs['mean_rho_split_ric_probes']:.4f})")
        out_all["exp1"]["str2_4_su2_zoom"] = exp1_su2_zoom

        log("\n" + "=" * 78)
        log("EXPERIMENT 1C — straight-2 (6^4 -> 3^4) FINITE-VOLUME CHECK (SU(2) vs U(1) vs O(2))")
        log("=" * 78)
        exp1_str2_6_flat = []
        exp1_str2_6_sav = []
        for b0 in b0_list:
            for al in (4.0, 18.0):
                row_s = f"  [6^4 FLAT] b0={b0:4.2f} a={al:4.1f} |"
                for gid in (0, 2, 1):
                    seed_ctr += 100
                    r = run_score_hessian_point(
                        pool, gid, 6, 0, 0, b0, al,
                        n_chains=12, n_therm=120, n_meas=600, n_skip=1, n_probe=8,
                        bg_seed=1, base_seed=seed_ctr
                    )
                    exp1_str2_6_flat.append(r)
                    row_s += f" {GROUP_NAMES[gid]}:rho18={r['rho_18_ric']:5.3f},rhoAll={r['rho_all_split_ric']:5.3f}(a2={r['rho_all_split_art2']:5.3f},lam={r['lam_diag_ric']:5.2f}) |"
                log(row_s)
        for b0 in (1.01, 1.50, 2.00, 2.30):
            row_s = f"  [6^4 SAV ] b0={b0:4.2f} a=18.0 |"
            for gid in (0, 2, 1):
                seed_ctr += 100
                # On Lc=3, x1=0,1,2 sits at sites 0, 9, 18 (within first 24 sites); probe first 12 links?
                # Wait: site index = ((x0*3 + x1)*3 + x2)*3 + x3, so x1=0 is s=0, x1=1 is s=9, x1=2 is s=18 -> n_probe=76 covers all 3 x1?
                # Better: n_probe=16 covers x1=0 (s=0..3), and x1=1 (s=9..12)? Actually s=0..11 is 48 links -> fast! Let's use n_probe=24 (sites 0..5) or check s=0,9,18:
                # Wait: on Lc=3 Savvidy, ALL plaquettes in (1,2) have identical flux 4pi/9, so by magnetic translation symmetry,
                # ALL sites have IDENTICAL gauge-invariant local Hessian!! Let's use n_probe=12 (sites 0,1,2 x 4 dirs)!
                r = run_score_hessian_point(
                    pool, gid, 6, 0, 1, b0, 18.0,
                    n_chains=12, n_therm=120, n_meas=500, n_skip=1, n_probe=12,
                    bg_seed=777, base_seed=seed_ctr
                )
                exp1_str2_6_sav.append(r)
                row_s += f" {GROUP_NAMES[gid]}:rho18={r['rho_18_ric']:5.3f},rhoAll={r['rho_all_split_ric']:5.3f}(lam={r['lam_diag_ric']:5.2f}) |"
            log(row_s)
        out_all["exp1"]["str2_6_flat"] = exp1_str2_6_flat
        out_all["exp1"]["str2_6_savvidy"] = exp1_str2_6_sav

        log("\n" + "=" * 78)
        log("EXPERIMENT 1D — POLAR 79-PATH sym27 (4^4 -> 2^4) (SU(2) vs U(1) vs O(2))")
        log("=" * 78)
        exp1_sym27_4 = []
        for b0 in b0_list:
            for al in (4.0, 18.0):
                row_s = f"  [sym27 FLAT] b0={b0:4.2f} a={al:4.1f} |"
                for gid in (0, 2, 1):
                    seed_ctr += 100
                    r = run_score_hessian_point(
                        pool, gid, 4, 1, 0, b0, al,
                        n_chains=12, n_therm=50, n_meas=220, n_skip=2, n_probe=16,
                        bg_seed=1, base_seed=seed_ctr
                    )
                    exp1_sym27_4.append(r)
                    row_s += (f" {GROUP_NAMES[gid]}:lam={r['lam_diag_ric']:5.2f},S={r['S_off_all_split']:5.2f},"
                              f"rho={r['rho_all_split_ric']:5.3f}(a2={r['rho_all_split_art2']:5.3f},ar={r['acc_rate']:.2f}) |")
                log(row_s)
        exp1_sym27_4_sav_eq = []
        for b0 in (0.82, 1.50, 2.00, 2.30):
            for bgm, tag in [(1, "SAV"), (2, "EQ ")]:
                row_s = f"  [sym27 {tag}] b0={b0:4.2f} a=18.0 |"
                for gid in (0, 2, 1):
                    seed_ctr += 100
                    r = run_score_hessian_point(
                        pool, gid, 4, 1, bgm, b0, 18.0,
                        n_chains=12, n_therm=50, n_meas=200, n_skip=2, n_probe=16,
                        bg_seed=88000 + 100 * gid + int(100 * b0), base_seed=seed_ctr
                    )
                    exp1_sym27_4_sav_eq.append(r)
                    row_s += f" {GROUP_NAMES[gid]}:rho={r['rho_all_split_ric']:5.3f}(mean={r['mean_rho_split_ric_probes']:5.3f},lam={r['lam_diag_ric']:5.2f}) |"
                log(row_s)
        out_all["exp1"]["sym27_4_flat"] = exp1_sym27_4
        out_all["exp1"]["sym27_4_sav_eq"] = exp1_sym27_4_sav_eq
        log(f"Experiment 1 complete in {time.time() - t1:.1f}s!\n")

        # =========================================================================
        # EXPERIMENT 2: 4D SU(2) NEGATIVE-ADJOINT BHANOT-CREUTZ CORRIDOR
        # =========================================================================
        t2 = time.time()
        log("=" * 78)
        log("EXPERIMENT 2A — 6^4 4D SU(2) BHANOT-CREUTZ CORRIDOR (THERMODYNAMICS & 0++ MASS)")
        log("=" * 78)
        bc_beff_list = [1.50, 2.00, 2.30]
        bc_bA_list = [0.5, 0.0, -0.5, -1.0]
        exp2_64 = []
        for beff in bc_beff_list:
            for bA in bc_bA_list:
                seed_ctr += 100
                r = run_bc_64_point(
                    pool, 6, beff, bA,
                    n_chains=12, n_therm=250, n_meas=2000, n_skip=2,
                    base_seed=seed_ctr
                )
                exp2_64.append(r)
                log(f"  b_eff={beff:4.2f} bA={bA:+4.1f} (bF={r['bF']:6.3f}) | "
                    f"<P_F>={r['P_F']:.5f}±{r['P_F_se']:.5f} <P_A>={r['P_A']:.5f} "
                    f"chi_P={r['chi_P']:.4f}±{r['chi_P_se']:.4f} | "
                    f"m_ape(0->1)={r['m0pp_ape_01']:.3f}±{r['m0pp_ape_01_se']:.3f} "
                    f"m_ape(1->2)={r['m0pp_ape_12']:.3f}±{r['m0pp_ape_12_se']:.3f} "
                    f"[kp={r['acc_kp']:.2f},mh={r['acc_mh']:.2f}]")
        out_all["exp2"]["bc_64"] = exp2_64

        log("\n" + "=" * 78)
        log("EXPERIMENT 2B — 4^3 x 8 (s=4) WILSON_SLICE_REVEAL Eq. (6) H_BR ACROSS BHANOT-CREUTZ CORRIDOR")
        log("=" * 78)
        exp2_sr = []
        for beff in bc_beff_list:
            for bA in bc_bA_list:
                seed_ctr += 100
                use_rb = 1 if abs(bA) < 1e-12 else 0
                r = run_bc_slice_reveal_point(
                    pool, 4, 4, beff, bA, tree_fix=1, use_rb=use_rb,
                    n_workers=12, n_outer_per_w=8, n_outer_therm=100, n_outer_skip=8,
                    n_inner_therm=16, n_inner_meas=36, t_grid=t_grid_sr,
                    base_seed=seed_ctr
                )
                exp2_sr.append(r)
                log(f"  b_eff={beff:4.2f} bA={bA:+4.1f} (bF={r['bF']:6.3f}) | "
                    f"H_BR={r['H_BR']:.4f} ± {r['H_BR_se']:.4f} | "
                    f"C(0)={r['C_t0']:.4f}±{r['C_t0_se']:.4f}, C(240)={r['C_tmax']:.5f}")
        out_all["exp2"]["bc_slice_reveal"] = exp2_sr
        log(f"Experiment 2 complete in {time.time() - t2:.1f}s!")

    out_all["total_wall_sec"] = time.time() - t0
    out_path = os.path.join(BASE_DIR, "wave19_pillar4_results.json")
    with open(out_path, "w") as f:
        json.dump(out_all, f, indent=2)
    log(f"\nSAVED {out_path} — TOTAL WALL TIME: {out_all['total_wall_sec']:.1f}s")


if __name__ == "__main__":
    main()
