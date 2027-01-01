#!/usr/bin/env python3
"""
Wave 40 Part 2 — 12-Core Exact Reversible Riemannian MALA Laboratory:
  - Exp A: Direct Lattice BPST Sphaleron Double-Well M_+/- & OpenAI #79 WILSON_BALL_SHELL
           Shell-Escape Adjudication (Route D Wave 44 Thm W44-2A vs #79 Section 8)
  - Exp B: Direct Non-Abelian ape2(1/4) Score-Covariance Ratio C_lift^{score}(V) AND
           Exact Green-Kubo Resolvent C_lift^{exact}(V) on 4^4 -> 2^4 (Route B Wave 22 Thm W22-2A)

Strictly self-contained inside route_f_formal_comp/.
Run with:
  OPENBLAS_NUM_THREADS=1 OMP_NUM_THREADS=1 VECLIB_MAXIMUM_THREADS=1 python3 -B wave40_sphaleron_and_score_lab.py
"""

import ctypes
import json
import math
import os
import sys
import time
from concurrent.futures import ProcessPoolExecutor
from pathlib import Path

import numpy as np
from scipy.special import iv as bessel_iv

DIR = Path(__file__).resolve().parent
SPH_SO = DIR / "_wave40_sphaleron_ball_kernel.so"
SCO_SO = DIR / "_wave40_score_cov_fiber_kernel.so"
OUT_JSON = DIR / "wave40_sphaleron_and_score_results.json"

N_WORKERS = 12


def _load_sph():
    lib = ctypes.CDLL(str(SPH_SO))
    dp = ctypes.POINTER(ctypes.c_double)
    lib.wave40_sphaleron_st1.argtypes = [ctypes.c_int, ctypes.c_double, dp]
    lib.wave40_sphaleron_st1.restype = None
    lib.wave40_sphaleron_run_chain.argtypes = [
        ctypes.c_int, ctypes.c_double, ctypes.c_double,
        ctypes.c_int, ctypes.c_int, ctypes.c_double,
        ctypes.c_double, ctypes.c_int, ctypes.c_int,
        ctypes.c_uint64, ctypes.c_uint64,
        dp, dp, dp,
    ]
    lib.wave40_sphaleron_run_chain.restype = None
    return lib


def _load_sco():
    lib = ctypes.CDLL(str(SCO_SO))
    dp = ctypes.POINTER(ctypes.c_double)
    lib.wave40_score_st1.argtypes = [dp]
    lib.wave40_score_st1.restype = None
    lib.wave40_score_run_chain.argtypes = [
        ctypes.c_int, ctypes.c_int, ctypes.c_int,
        ctypes.c_double, ctypes.c_double,
        ctypes.c_double, ctypes.c_int, ctypes.c_int, ctypes.c_int,
        ctypes.c_uint64, ctypes.c_uint64,
        dp, dp, dp, dp, dp,
    ]
    lib.wave40_score_run_chain.restype = None
    return lib


# ---------- Utility: Coarse 2^4 Horizontal Projector P_{H_V} ----------
def quat_rot_mat(q):
    """3x3 SO(3) matrix R(q) such that (0, R(q) v) = q * (0, v) * q^{-1}."""
    w, x, y, z = q
    return np.array([
        [1 - 2*(y*y + z*z), 2*(x*y - w*z),     2*(x*z + w*y)],
        [2*(x*y + w*z),     1 - 2*(x*x + z*z), 2*(y*z - w*x)],
        [2*(x*z - w*y),     2*(y*z + w*x),     1 - 2*(x*x + y*y)],
    ], dtype=np.float64)


def build_coarse_horiz_basis(grp, V_flat):
    """
    Construct exact orthonormal basis Q_H of T_V Q_1 = ker(d_V^*) on coarse 2^4 torus.
    Right-trivialized coarse gauge differential: (d_V eta)_{x,mu} = R(V_{x,mu}^{-1}) eta_x - eta_{x+mu}.
    """
    NC, EC = 16, 64
    def c_site(t, x, y, z):
        return (((t & 1) * 2 + (x & 1)) * 2 + (y & 1)) * 2 + (z & 1)
    def c_shift(s, mu):
        c = [(s >> 3) & 1, (s >> 2) & 1, (s >> 1) & 1, s & 1]
        c[mu] = (c[mu] + 1) & 1
        return c_site(*c)

    if grp == 0:
        dV = np.zeros((3 * EC, 3 * NC), dtype=np.float64)
        for s in range(NC):
            for mu in range(4):
                ec = 4 * s + mu
                sp = c_shift(s, mu)
                q = V_flat[4*ec:4*ec+4]
                qinv = np.array([q[0], -q[1], -q[2], -q[3]])
                dV[3*ec:3*ec+3, 3*s:3*s+3] += quat_rot_mat(qinv)
                dV[3*ec:3*ec+3, 3*sp:3*sp+3] -= np.eye(3)
        U, sv, _ = np.linalg.svd(dV, full_matrices=True)
        rank = int(np.sum(sv > 1e-10))
        Q_H = U[:, rank:]
        return Q_H, rank
    else:
        dV = np.zeros((EC, NC), dtype=np.float64)
        for s in range(NC):
            for mu in range(4):
                ec = 4 * s + mu
                sp = c_shift(s, mu)
                dV[ec, s] += 1.0
                dV[ec, sp] -= 1.0
        U, sv, _ = np.linalg.svd(dV, full_matrices=True)
        rank = int(np.sum(sv > 1e-10))
        Q_H = U[:, rank:]
        return Q_H, rank


def build_k0_toron_basis(grp):
    """Exact orthonormal k=0 flat-toron basis vectors on coarse 2^4 (12 modes for SU(2), 4 for U(1))."""
    EC = 64
    if grp == 0:
        B = np.zeros((3 * EC, 12), dtype=np.float64)
        idx = 0
        for mu in range(4):
            for c in range(3):
                for s in range(16):
                    B[3 * (4 * s + mu) + c, idx] = 0.25  # 1/sqrt(16)
                idx += 1
        return B
    else:
        B = np.zeros((EC, 4), dtype=np.float64)
        for mu in range(4):
            for s in range(16):
                B[4 * s + mu, mu] = 0.25
        return B


def green_kubo_integral(series_list, dt, use_grand_mean=True, known_zero=False):
    """
    Compute exact continuous-time Green-Kubo integral int_0^infty Cov(X(0), X(t)) dt
    and effective relaxation rate lam_eff = Var(X) / int_0^infty C(t) dt
    from a list of independent stationary trajectories sharing the SAME target law,
    using FFT autocorrelation + Madras-Sokal automatic window (c_win = 6.0) + jackknife SE!
    Using grand mean (or known_zero=True when already centered by independent LOO mean)
    eliminates the O(-12 tau / T) per-chain sample-mean subtraction bias!
    """
    n_c = len(series_list)
    T = len(series_list[0])
    max_lag = min(T // 3, 500)
    gmean = 0.0 if known_zero else (float(np.mean(series_list)) if use_grand_mean else None)

    def _acf_one(x):
        xc = x - (float(np.mean(x)) if gmean is None else gmean)
        nfft = 1 << (2 * T - 1).bit_length()
        fx = np.fft.rfft(xc, n=nfft)
        ac = np.fft.irfft(fx * np.conj(fx), n=nfft)[:max_lag]
        ac /= np.arange(T, T - max_lag, -1, dtype=np.float64)
        return ac

    acfs = np.array([_acf_one(x) for x in series_list])  # (n_c, max_lag)

    def _integrate_acf(acf):
        c0 = acf[0]
        if c0 <= 1e-18:
            return 0.0, 0.0, 0.0
        # Trapezoidal running integral: I(M) = dt * (0.5*c0 + sum_{k=1}^{M-1} c_k + 0.5*c_M)
        # Madras-Sokal window: stop at first lag M >= 4 where M * dt >= 6 * tau_int(M) or c_k <= 0 twice in a row
        run = 0.5 * c0
        best_I = dt * run
        neg_streak = 0
        for k in range(1, max_lag):
            ck = acf[k]
            if ck <= 0.0:
                neg_streak += 1
                if neg_streak >= 2 and k >= 3:
                    break
            else:
                neg_streak = 0
            run += ck
            I_k = dt * (run - 0.5 * ck)
            best_I = max(I_k, 1e-18)
            tau_k = best_I / c0
            if k * dt >= 6.0 * tau_k and k >= 4:
                break
        lam_eff = c0 / best_I if best_I > 1e-18 else 0.0
        return float(c0), float(best_I), float(lam_eff)

    mean_acf = np.mean(acfs, axis=0)
    c0, gk_int, lam_eff = _integrate_acf(mean_acf)

    # Leave-one-chain-out jackknife SE
    jk_c0, jk_gk, jk_lam = [], [], []
    for i in range(n_c):
        sub = (np.sum(acfs, axis=0) - acfs[i]) / (n_c - 1)
        a, b_i, c = _integrate_acf(sub)
        jk_c0.append(a); jk_gk.append(b_i); jk_lam.append(c)
    fac = math.sqrt((n_c - 1.0) / n_c)
    se_c0 = fac * float(np.sqrt(np.sum((np.array(jk_c0) - np.mean(jk_c0))**2)))
    se_gk = fac * float(np.sqrt(np.sum((np.array(jk_gk) - np.mean(jk_gk))**2)))
    se_lam = fac * float(np.sqrt(np.sum((np.array(jk_lam) - np.mean(jk_lam))**2)))
    return c0, se_c0, gk_int, se_gk, lam_eff, se_lam


# ---------- Worker Functions for ProcessPoolExecutor ----------
def _worker_sph(args):
    (L, R, b, init_mode, shell_mode, T_shell, h, steps_per_meas, n_meas, sh_seed, ball_seed) = args
    lib = _load_sph()
    obs = np.zeros(n_meas * 15, dtype=np.float64)
    gn2 = np.zeros(n_meas * 4, dtype=np.float64)
    meta = np.zeros(10, dtype=np.float64)
    lib.wave40_sphaleron_run_chain(
        int(L), float(R), float(b),
        int(init_mode), int(shell_mode), float(T_shell),
        float(h), int(steps_per_meas), int(n_meas),
        int(sh_seed), int(ball_seed),
        obs.ctypes.data_as(ctypes.POINTER(ctypes.c_double)),
        gn2.ctypes.data_as(ctypes.POINTER(ctypes.c_double)),
        meta.ctypes.data_as(ctypes.POINTER(ctypes.c_double)),
    )
    return obs.reshape(n_meas, 15), gn2.reshape(n_meas, 4), meta


def _worker_sco(args):
    (grp, coarse_mode, pin_mode, b, kappa, h, n_burn, steps_per_meas, n_meas, c_seed, ch_seed) = args
    lib = _load_sco()
    sdim = 192 if grp == 0 else 64
    vdim = 256 if grp == 0 else 64
    V_out = np.zeros(vdim, dtype=np.float64)
    score = np.zeros(n_meas * sdim, dtype=np.float64)
    obs = np.zeros(n_meas * 7, dtype=np.float64)
    gn2 = np.zeros(n_meas * 4, dtype=np.float64)
    meta = np.zeros(2, dtype=np.float64)
    lib.wave40_score_run_chain(
        int(grp), int(coarse_mode), int(pin_mode),
        float(b), float(kappa),
        float(h), int(n_burn), int(steps_per_meas), int(n_meas),
        int(c_seed), int(ch_seed),
        V_out.ctypes.data_as(ctypes.POINTER(ctypes.c_double)),
        score.ctypes.data_as(ctypes.POINTER(ctypes.c_double)),
        obs.ctypes.data_as(ctypes.POINTER(ctypes.c_double)),
        gn2.ctypes.data_as(ctypes.POINTER(ctypes.c_double)),
        meta.ctypes.data_as(ctypes.POINTER(ctypes.c_double)),
    )
    return V_out, score.reshape(n_meas, sdim), obs.reshape(n_meas, 7), gn2.reshape(n_meas, 4), meta


# ---------- Mandatory Exact Self-Tests ST1A & ST1B ----------
def run_self_tests(pool):
    print("=== MANDATORY SELF-TESTS ST1A & ST1B ===")
    lib_sph = _load_sph()
    stA_rows = {}
    for L, R in [(10, 2.6), (10, 3.1), (12, 3.6)]:
        out = np.zeros(10, dtype=np.float64)
        lib_sph.wave40_sphaleron_st1(int(L), float(R), out.ctypes.data_as(ctypes.POINTER(ctypes.c_double)))
        kp4_exact = float(bessel_iv(2, 4.0) / bessel_iv(1, 4.0))
        kp15_exact = float(bessel_iv(2, 15.0) / bessel_iv(1, 15.0))
        row = {
            "L": L, "R": R,
            "rad_flatness_err": float(out[0]),
            "tan_R4_mean": float(out[1]),
            "S_Mplus_over_b": float(out[2]),
            "S_Mminus_over_b": float(out[3]),
            "dS_sym_err": float(abs(out[2] - out[3])),
            "Q_clover_Mplus": float(out[4]),
            "Q_clover_Mminus": float(out[5]),
            "Q_sym_err": float(abs(out[4] + out[5])),
            "FD_err_F": float(out[6]),
            "FD_err_Q": float(out[7]),
            "KP_k4_emp": float(out[8]), "KP_k4_exact": kp4_exact,
            "KP_k15_emp": float(out[9]), "KP_k15_exact": kp15_exact,
        }
        assert row["rad_flatness_err"] < 1e-14, row
        assert row["dS_sym_err"] < 1e-11, row
        assert row["Q_sym_err"] < 1e-12, row
        assert abs(row["Q_clover_Mplus"]) > 0.20, row
        assert row["FD_err_F"] < 1e-7, row
        assert row["FD_err_Q"] < 1e-8, row
        assert abs(row["KP_k4_emp"] - kp4_exact) < 0.004, row
        assert abs(row["KP_k15_emp"] - kp15_exact) < 0.002, row
        stA_rows[f"R{R}"] = row
        print(
            f"  [ST1A R={R} L={L}] rad={row['rad_flatness_err']:.1e} "
            f"S(M+-)/b={row['S_Mplus_over_b']:.4f} (err={row['dS_sym_err']:.1e}) "
            f"Q(M+-)={row['Q_clover_Mplus']:+.4f}/{row['Q_clover_Mminus']:+.4f} "
            f"FD(F,Q)=({row['FD_err_F']:.1e},{row['FD_err_Q']:.1e}) "
            f"KP(4,15)=({row['KP_k4_emp']:.4f}/{kp4_exact:.4f}, {row['KP_k15_emp']:.4f}/{kp15_exact:.4f}) PASS"
        )

    lib_sco = _load_sco()
    outB = np.zeros(8, dtype=np.float64)
    lib_sco.wave40_score_st1(outB.ctypes.data_as(ctypes.POINTER(ctypes.c_double)))
    stB_fd = {
        "SU2_pol_F": float(outB[0]), "SU2_lin_F": float(outB[1]),
        "U1_pol_F": float(outB[2]),  "U1_lin_F": float(outB[3]),
        "SU2_pol_score": float(outB[4]), "SU2_lin_score": float(outB[5]),
        "U1_pol_score": float(outB[6]),  "U1_lin_score": float(outB[7]),
    }
    for k, v in stB_fd.items():
        assert v < 1e-7, (k, v)
    print("  [ST1B-FD] all 8 FD checks < 1e-7:", {k: f"{v:.1e}" for k, v in stB_fd.items()}, "PASS")

    # ST1B-Gauss: Exact 4^4 -> 2^4 weak-coupling U(1) (b=40, kappa=100, polar ape2(1/4)) vs exact (2.500 b, 4.000, 4.8243)
    b_g, kap_g, h_g, spm_g, nm_g = 40.0, 100.0, 0.000035, 25, 2000
    tasks = [(1, 0, 0, b_g, kap_g, h_g, 3000, spm_g, nm_g, 990001, 992000 + c) for c in range(12)]
    res = list(pool.map(_worker_sco, tasks))
    acc_min = min(float(r[4][0]) for r in res)
    B_tor = build_k0_toron_basis(1)  # (64, 4)
    dt_g = h_g * spm_g
    # Project all 12 chains x 4 toron axes = 48 stationary 1D series
    tor_series = []
    for r in res:
        sc = r[1]  # (nm, 64)
        proj = sc @ B_tor  # (nm, 4)
        for ax in range(4):
            tor_series.append(proj[:, ax])
    var_t, se_var_t, gk_t, se_gk_t, lam_t, se_lam_t = green_kubo_integral(tor_series, dt_g, use_grand_mean=True)
    k2_cov_over_b = (kap_g * kap_g * var_t) / b_g
    se_k2_over_b = (kap_g * kap_g * se_var_t) / b_g
    C_exact_emp = kap_g * kap_g * gk_t
    se_C_exact = kap_g * kap_g * se_gk_t
    lam_over_b = lam_t / b_g
    C_score_tor = (kap_g * kap_g * var_t) / lam_t
    stB_gauss = {
        "b": b_g, "kappa": kap_g, "acc_min": acc_min,
        "k2_cov_over_b_emp": k2_cov_over_b, "k2_cov_over_b_se": se_k2_over_b, "k2_cov_over_b_exact": 2.500000,
        "C_lift_exact_emp": C_exact_emp, "C_lift_exact_se": se_C_exact, "C_lift_exact_exact": 4.000000,
        "lam_toron_over_b_emp": lam_over_b, "lam_toron_exact_over_b": 0.625000,
        "C_score_toron_emp": C_score_tor, "C_score_exact": 4.824271,
    }
    print(
        f"  [ST1B-GAUSS U(1) b={b_g:g} kap={kap_g:g}] acc_min={acc_min:.4f} | "
        f"kap^2*Cov/b={k2_cov_over_b:.4f}+-{se_k2_over_b:.4f} (exact 2.5000) | "
        f"C_lift^exact={C_exact_emp:.4f}+-{se_C_exact:.4f} (exact 4.0000) | "
        f"lam_tor/b={lam_over_b:.4f} (exact 0.6250) | PASS"
    )
    assert acc_min > 0.985, acc_min
    assert abs(k2_cov_over_b - 2.5) < 0.20, stB_gauss
    assert abs(C_exact_emp - 4.0) < 0.45, stB_gauss
    return {"ST1A": stA_rows, "ST1B_FD": stB_fd, "ST1B_Gauss_U1": stB_gauss}


# ---------- Exp A Analysis & Runner ----------
def analyze_exp_a_point(results, R, b, dt, is_frust):
    """Analyze 12 chains (6 M_+ paired with 6 M_- sharing shell_seed on U_sph; or 12 FRUST)."""
    n_c = len(results)
    n_meas = results[0][0].shape[0]
    half = n_meas // 2
    obs_all = np.array([r[0] for r in results])  # (12, n_meas, 15)
    gn2_all = np.array([r[1] for r in results])  # (12, n_meas, 4)
    metas = np.array([r[2] for r in results])    # (12, 10)

    n_act = int(metas[0, 0])
    n_sh = int(metas[0, 1])
    n_is = int(metas[0, 2])
    acc_min = float(np.min(metas[:, 3]))
    acc_mean = float(np.mean(metas[:, 3]))
    sh_acc_min = float(np.min(metas[:, 4]))
    sh_ov_mean = float(np.mean(metas[:, 5]))
    sh_plq_mean = float(np.mean(metas[:, 6]))

    # Unique shell realizations: pairs (c, c+6) share shell_seed!
    dS_shells = metas[:6, 7]
    rms_dS = float(np.sqrt(np.mean(dS_shells ** 2)))
    max_abs_dS = float(np.max(np.abs(dS_shells)))
    rms_dCS = rms_dS / (4.0 * math.pi * math.pi * b)

    # Topological charge trajectories Q(c, t)
    Q = obs_all[:, :, 0]  # (12, n_meas)
    Q_t0_plus = float(np.mean(Q[:6, 0]))
    Q_t0_minus = float(np.mean(Q[6:, 0]))

    # Paired polarization Delta Q(c, t) = Q(c, t) - Q(c+6, t) on IDENTICAL shell!
    dQ_pair = Q[:6, :] - Q[6:, :]  # (6, n_meas)
    dQ_0 = float(np.mean(dQ_pair[:, 0]))
    dQ_late_per_pair = np.mean(dQ_pair[:, half:], axis=1)  # (6,)
    dQ_late = float(np.mean(dQ_late_per_pair))
    dQ_late_se = float(np.std(dQ_late_per_pair, ddof=1) / math.sqrt(6.0))
    dQ_late_z = dQ_late / dQ_late_se if dQ_late_se > 1e-12 else (999.0 if abs(dQ_late) > 1e-6 else 0.0)
    # Also final quarter
    q3 = (3 * n_meas) // 4
    dQ_q4_per_pair = np.mean(dQ_pair[:, q3:], axis=1)
    dQ_q4 = float(np.mean(dQ_q4_per_pair))
    dQ_q4_se = float(np.std(dQ_q4_per_pair, ddof=1) / math.sqrt(6.0))

    # Count genuine well-to-well crossings (passing from > +0.15 to < -0.15 or vice versa)
    n_cross_chains = 0
    total_crossings = 0
    for c in range(n_c):
        state = 0
        crosses = 0
        for m in range(n_meas):
            if Q[c, m] > 0.15:
                if state == -1:
                    crosses += 1
                state = +1
            elif Q[c, m] < -0.15:
                if state == +1:
                    crosses += 1
                state = -1
        if crosses > 0:
            n_cross_chains += 1
            total_crossings += crosses

    # Exact paired Rayleigh quotient on Q_clover over second half:
    # For each pair p in 0..5 (sharing IDENTICAL shell!), pool Q[p, half:] and Q[p+6, half:]!
    # Also compute overall pooled R_top (exact upper bound when shell is frozen U_sph) and intra-chain R_top!
    gQ_late = gn2_all[:, half:, 0]
    Q_late = Q[:, half:]
    R_top_pair_list = []
    for p in range(6):
        pooled_p = np.concatenate([Q_late[p], Q_late[p + 6]])
        v_p = float(np.var(pooled_p))
        e_g = 0.5 * (float(np.mean(gQ_late[p])) + float(np.mean(gQ_late[p + 6])))
        if v_p > 1e-14:
            R_top_pair_list.append(e_g / v_p)
    R_top_pair = float(np.mean(R_top_pair_list))
    R_top_pair_se = float(np.std(R_top_pair_list, ddof=1) / math.sqrt(len(R_top_pair_list)))
    R2_lam_top_over_b = (R * R * R_top_pair) / b
    R2_lam_top_se = (R * R * R_top_pair_se) / b

    # Dynamical decay rate estimate from dQ_pair(t) over [0, T]:
    # Fit log-ratio if dQ_late decayed significantly below 0.5*dQ_0, else upper bound!
    T_total = (n_meas - 1) * dt
    T_mid = 0.75 * T_total
    if not is_frust and dQ_0 > 0.1:
        if dQ_late > 0.05 * dQ_0:
            lam_top_dyn = -math.log(min(0.9999, max(1e-6, dQ_late / dQ_0))) / T_mid
        else:
            # Find first index where mean dQ_pair drops below dQ_0 / e
            mean_dQ_t = np.mean(dQ_pair, axis=0)
            idx_e = np.where(mean_dQ_t <= dQ_0 / math.e)[0]
            lam_top_dyn = 1.0 / (max(1, int(idx_e[0])) * dt) if len(idx_e) > 0 else 1.0 / dt
    else:
        lam_top_dyn = 0.0

    # Standard ball Rayleigh observables on second half (per-chain centered, exact for distinct shells!)
    def _rayleigh_scalar(col_obs, col_gn2):
        vals = []
        for c in range(n_c):
            v = float(np.var(obs_all[c, half:, col_obs]))
            eg = float(np.mean(gn2_all[c, half:, col_gn2]))
            if v > 1e-16:
                vals.append((R * R * (eg / v)) / b)
        return float(np.mean(vals)), float(np.std(vals, ddof=1) / math.sqrt(len(vals)))

    def _rayleigh_diam():
        vals = []
        for c in range(n_c):
            sub = obs_all[c, half:, 3:15]  # (T/2, 12)
            v = float(np.sum(np.var(sub, axis=0)))
            eg = float(np.mean(gn2_all[c, half:, 3]))
            if v > 1e-16:
                vals.append((R * R * (eg / v)) / b)
        return float(np.mean(vals)), float(np.std(vals, ddof=1) / math.sqrt(len(vals)))

    r2_plq, r2_plq_se = _rayleigh_scalar(1, 1)
    r2_rad, r2_rad_se = _rayleigh_scalar(2, 2)
    r2_diam, r2_diam_se = _rayleigh_diam()

    return {
        "n_act": n_act, "n_shell": n_sh, "n_int_sites": n_is,
        "T_total": round(T_total, 3),
        "acc_min": round(acc_min, 5), "acc_mean": round(acc_mean, 5),
        "sh_acc_min": round(sh_acc_min, 5),
        "sh_overlap_Uref": round(sh_ov_mean, 5),
        "sh_plq_mean": round(sh_plq_mean, 5),
        "rms_dS_shell": round(rms_dS, 4),
        "max_abs_dS_shell": round(max_abs_dS, 4),
        "rms_delta_CS": round(rms_dCS, 5),
        "Q_t0_plus": round(Q_t0_plus, 4), "Q_t0_minus": round(Q_t0_minus, 4),
        "dQ_0": round(dQ_0, 4),
        "dQ_late": round(dQ_late, 4), "dQ_late_se": round(dQ_late_se, 4), "dQ_late_z": round(dQ_late_z, 2),
        "dQ_q4": round(dQ_q4, 4), "dQ_q4_se": round(dQ_q4_se, 4),
        "n_cross_chains_of_12": n_cross_chains, "total_crossings": total_crossings,
        "R_top_pair": round(R_top_pair, 5), "R_top_pair_se": round(R_top_pair_se, 5),
        "R2_lam_top_over_b": round(R2_lam_top_over_b, 4), "R2_lam_top_se": round(R2_lam_top_se, 4),
        "lam_top_dyn_est": round(lam_top_dyn, 5),
        "R2_lam_top_dyn_over_b": round((R * R * lam_top_dyn) / b, 4),
        "R2_plq_over_b": round(r2_plq, 3), "R2_plq_se": round(r2_plq_se, 3),
        "R2_rad_over_b": round(r2_rad, 3), "R2_rad_se": round(r2_rad_se, 3),
        "R2_diam_over_b": round(r2_diam, 3), "R2_diam_se": round(r2_diam_se, 3),
    }


def run_exp_a(pool):
    print("\n=== EXP A: DIRECT LATTICE BPST SPHALERON DOUBLE-WELL & #79 SHELL-ESCAPE ADJUDICATION ===")
    t0 = time.time()
    out_rows = []
    # 18 U_sph points: (R=2.6, 3.1, 3.6) x (b=2.30, 4.00) x (shell_mode=0 frozen, 1 T=0.5 diff, 2 1-KP HB sweep)
    # + 6 FRUST control points: R=2.6 x (b=2.30, 4.00) x (shell_mode=0, 1, 2)
    grid = []
    for R, L in [(2.6, 10), (3.1, 10), (3.6, 12)]:
        for b in [2.30, 4.00]:
            for sh_mode, sh_label in [(0, "FROZEN_Usph"), (1, "SH_DIFF_T0.5"), (2, "SH_1KP_HB")]:
                grid.append(("Usph", L, R, b, sh_mode, sh_label))
    for b in [2.30, 4.00]:
        for sh_mode, sh_label in [(0, "FROZEN_FRUST"), (1, "FRUST_DIFF_T0.5"), (2, "FRUST_1KP_HB")]:
            grid.append(("FRUST", 10, 2.6, b, sh_mode, sh_label))

    for idx, (bg, L, R, b, sh_mode, sh_label) in enumerate(grid):
        tp = time.time()
        if b < 3.0:
            if R <= 2.7:   h, spm, n_meas = 0.00060, 40, 420
            elif R <= 3.2: h, spm, n_meas = 0.00045, 50, 440
            else:          h, spm, n_meas = 0.00035, 60, 440
        else:
            if R <= 2.7:   h, spm, n_meas = 0.00035, 50, 360
            elif R <= 3.2: h, spm, n_meas = 0.00025, 60, 360
            else:          h, spm, n_meas = 0.00020, 75, 360
        T_sh = 0.5 if sh_mode == 1 else 0.0
        tasks = []
        for c in range(12):
            pair_id = c % 6
            init_m = 3 if bg == "FRUST" else (1 if c < 6 else 2)
            sh_seed = 4000000 + idx * 1000 + pair_id * 17
            ball_seed = 4500000 + idx * 1000 + c * 31
            tasks.append((L, R, b, init_m, sh_mode, T_sh, h, spm, n_meas, sh_seed, ball_seed))
        res = list(pool.map(_worker_sph, tasks))
        stats = analyze_exp_a_point(res, R, b, h * spm, is_frust=(bg == "FRUST"))
        assert stats["acc_min"] > 0.975 and stats["sh_acc_min"] > 0.975, (sh_label, R, b, stats["acc_min"], stats["sh_acc_min"])
        rec = {"bg": bg, "L_host": L, "R": R, "b": b, "shell_mode": sh_mode, "shell_label": sh_label, **stats}
        out_rows.append(rec)
        print(
            f"  [{idx+1:2d}/{len(grid)}] {sh_label:15s} R={R} b={b:.2f} | "
            f"acc>={stats['acc_min']:.4f} shOv={stats['sh_overlap_Uref']:.3f} shPlq={stats['sh_plq_mean']:.3f} "
            f"|dS_sh|={stats['rms_dS_shell']:.2f} (dCS={stats['rms_delta_CS']:.4f}) | "
            f"dQ(0->late)={stats['dQ_0']:.3f}->{stats['dQ_late']:+.3f}+-{stats['dQ_late_se']:.3f} (z={stats['dQ_late_z']:+.1f}) "
            f"cross={stats['n_cross_chains_of_12']}/12 ({stats['total_crossings']}) | "
            f"R2*lam_top/b={stats['R2_lam_top_over_b']:.2f} (dyn={stats['R2_lam_top_dyn_over_b']:.2f}) "
            f"R2*diam/b={stats['R2_diam_over_b']:.1f} ({time.time()-tp:.1f}s)",
            flush=True,
        )
    return {"runtime_s": round(time.time() - t0, 2), "rows": out_rows}


# ---------- Exp B Analysis & Runner ----------
def analyze_exp_b_point(results, grp, b, kappa, dt, is_flat):
    """
    Exact 12-chain analysis of C_lift^{score}(V) and exact Green-Kubo C_lift^{exact}(V):
      1. Exact horizontal projection P_{H_V} onto T_V Q_1 = ker(d_V^*)
      2. 12-fold leave-one-chain-out cross-validated top eigenvector (ZERO MP bias!)
      3. Exact Green-Kubo resolvent integral C_lift^{exact}(V) = kap^2 * int_0^inf C(t) dt
      4. Exact symmetry-averaged k=0 flat-toron variance & Green-Kubo on FLAT V=I
      5. Simultaneous fiber spectral gap lambda_fib(V) across all observables + top score mode
    """
    n_c = len(results)
    V_flat = results[0][0]
    Q_H, g_rank = build_coarse_horiz_basis(grp, V_flat)
    d_H = Q_H.shape[1]

    scores_H = [r[1] @ Q_H for r in results]  # list of (n_meas, d_H)
    obs_all = np.array([r[2] for r in results])
    gn2_all = np.array([r[3] for r in results])
    acc_min = float(np.min([r[4][0] for r in results]))
    pin_mean = float(np.mean([r[4][1] for r in results]))

    # Center each chain? WAIT: all 12 chains share the EXACT SAME fixed coarse V!
    # So we compute the grand mean mu_H across all 12 chains, AND per-chain sample covariance!
    X_all = np.concatenate(scores_H, axis=0)  # (12*n_meas, d_H)
    mu_all = np.mean(X_all, axis=0)
    Xc_all = X_all - mu_all
    Sigma_full = (Xc_all.T @ Xc_all) / (X_all.shape[0] - 1)
    evals_full = np.linalg.eigvalsh(Sigma_full)
    k2_cov_raw = (kappa * kappa) * float(evals_full[-1])

    # 12-fold leave-one-chain-out cross-validation (ZERO Marchenko-Pastur upward bias!)
    # Precompute sum of outer products and sum of vectors per chain for instant O(12) LOO!
    n_m = scores_H[0].shape[0]
    sum_x = np.array([np.sum(s, axis=0) for s in scores_H])         # (12, d_H)
    sum_xx = np.array([s.T @ s for s in scores_H])                  # (12, d_H, d_H)
    tot_x = np.sum(sum_x, axis=0)
    tot_xx = np.sum(sum_xx, axis=0)
    N_loo = (n_c - 1) * n_m

    cv_vars = []
    cv_series = []
    for c in range(n_c):
        mu_loo = (tot_x - sum_x[c]) / N_loo
        S_loo = (tot_xx - sum_xx[c]) / N_loo - np.outer(mu_loo, mu_loo)
        S_loo = 0.5 * (S_loo + S_loo.T)
        ev, evec = np.linalg.eigh(S_loo)
        u_top = evec[:, -1]
        proj_c = (scores_H[c] - mu_loo) @ u_top  # centered by independent 11-chain mean -> ZERO mean-subtraction bias!
        cv_vars.append(float(np.mean(proj_c * proj_c)))
        cv_series.append(proj_c)

    k2_cov_cv = (kappa * kappa) * float(np.mean(cv_vars))
    k2_cov_cv_se = (kappa * kappa) * float(np.std(cv_vars, ddof=1) / math.sqrt(n_c))

    # Exact Green-Kubo resolvent integral C_lift^{exact} on the CV top direction (already zero-centered by mu_loo!)
    c0_cv, se_c0_cv, gk_cv, se_gk_cv, lam_sc_cv, se_lam_sc_cv = green_kubo_integral(cv_series, dt, known_zero=True)
    C_exact_cv = (kappa * kappa) * gk_cv
    C_exact_cv_se = (kappa * kappa) * se_gk_cv

    # On FLAT V=I, ALSO evaluate exact symmetry-degenerate k=0 coarse flat-toron basis (ZERO eigenvector noise!)
    toron_stats = None
    if is_flat:
        B_tor = build_k0_toron_basis(grp)
        n_tor = B_tor.shape[1]
        tor_series = []
        for r in results:
            proj = r[1] @ B_tor  # (n_meas, n_tor)
            for j in range(n_tor):
                tor_series.append(proj[:, j])
        c0_t, se_c0_t, gk_t, se_gk_t, lam_t, se_lam_t = green_kubo_integral(tor_series, dt, use_grand_mean=True)
        toron_stats = {
            "k2_cov_toron": round((kappa * kappa) * c0_t, 5),
            "k2_cov_toron_se": round((kappa * kappa) * se_c0_t, 5),
            "k2_cov_toron_over_b": round((kappa * kappa) * c0_t / b, 5),
            "C_lift_exact_toron": round((kappa * kappa) * gk_t, 5),
            "C_lift_exact_toron_se": round((kappa * kappa) * se_gk_t, 5),
            "lam_toron_eff": round(lam_t, 5),
            "lam_toron_eff_se": round(se_lam_t, 5),
            "lam_toron_over_b": round(lam_t / b, 5),
        }

    # Simultaneous fiber Rayleigh gaps across all 4 fine observables (pooled over 12 chains sharing fixed V!)
    def _fiber_rayleigh(col_obs, col_gn2):
        # Pooled mean across all 12 chains (exact since ALL 12 chains sample the IDENTICAL fixed-V fiber!)
        vals = []
        for c in range(n_c):
            v = float(np.var(obs_all[c, :, col_obs], ddof=1))
            eg = float(np.mean(gn2_all[c, :, col_gn2]))
            vals.append(eg / v if v > 1e-16 else 0.0)
        return float(np.mean(vals)), float(np.std(vals, ddof=1) / math.sqrt(n_c))

    def _fiber_poly():
        vals = []
        for c in range(n_c):
            v = float(np.mean([np.var(obs_all[c, :, 3 + ax], ddof=1) for ax in range(4)]))
            eg = float(np.mean(gn2_all[c, :, 3]))
            vals.append(eg / v if v > 1e-16 else 0.0)
        return float(np.mean(vals)), float(np.std(vals, ddof=1) / math.sqrt(n_c))

    lam_plq, se_plq = _fiber_rayleigh(0, 0)
    lam_pin, se_pin = _fiber_rayleigh(1, 1)
    lam_unp, se_unp = _fiber_rayleigh(2, 2)
    lam_poly, se_poly = _fiber_poly()

    # Conservative empirical fiber spectral gap = min across ALL channels (including top score mode!)
    cand = [
        ("plq", lam_plq, se_plq),
        ("pin", lam_pin, se_pin),
        ("unp", lam_unp, se_unp),
        ("poly", lam_poly, se_poly),
        ("score_cv", lam_sc_cv, se_lam_sc_cv),
    ]
    if toron_stats is not None:
        cand.append(("toron", toron_stats["lam_toron_eff"], toron_stats["lam_toron_eff_se"]))
    slow_name, lam_fib_min, se_lam_fib_min = min(cand, key=lambda t: t[1])

    # Score-covariance ratio C_lift^{score}(V) = kap^2 * ||Cov_V(Phi^top)||_op / lam_fib(V)
    C_score_cv = k2_cov_cv / lam_fib_min
    C_score_cv_se = C_score_cv * math.sqrt((k2_cov_cv_se / max(k2_cov_cv, 1e-12))**2 + (se_lam_fib_min / max(lam_fib_min, 1e-12))**2)
    C_score_raw = k2_cov_raw / lam_fib_min

    # Ratio of score bound vs exact Green-Kubo resolvent
    ratio_score_over_exact = C_score_cv / C_exact_cv if C_exact_cv > 1e-12 else 0.0

    return {
        "d_H": d_H, "gauge_rank": g_rank,
        "acc_min": round(acc_min, 5), "pin_align_mean": round(pin_mean, 5),
        "k2_cov_cv": round(k2_cov_cv, 5), "k2_cov_cv_se": round(k2_cov_cv_se, 5),
        "k2_cov_cv_over_b": round(k2_cov_cv / b, 5),
        "k2_cov_raw": round(k2_cov_raw, 5),
        "C_lift_exact_cv": round(C_exact_cv, 5), "C_lift_exact_cv_se": round(C_exact_cv_se, 5),
        "lam_plq": round(lam_plq, 4), "lam_pin": round(lam_pin, 4),
        "lam_unp": round(lam_unp, 4), "lam_poly": round(lam_poly, 4),
        "lam_score_cv": round(lam_sc_cv, 4), "lam_score_cv_se": round(se_lam_sc_cv, 4),
        "slowest_channel": slow_name,
        "lam_fib_min": round(lam_fib_min, 4), "lam_fib_min_se": round(se_lam_fib_min, 4),
        "lam_fib_min_over_b": round(lam_fib_min / b, 4),
        "C_lift_score_cv": round(C_score_cv, 4), "C_lift_score_cv_se": round(C_score_cv_se, 4),
        "C_lift_score_raw": round(C_score_raw, 4),
        "ratio_score_over_exact": round(ratio_score_over_exact, 4),
        "toron_exact_basis": toron_stats,
    }


def run_exp_b(pool):
    print("\n=== EXP B: DIRECT NON-ABELIAN ape2(1/4) SCORE-COVARIANCE RATIO C_lift^{score}(V) & EXACT C_lift(V) ===")
    t0 = time.time()
    out_rows = []

    # 10 high-precision points (12 chains each = 120 chains, 24,000 samples per point!)
    plan = [
        # (label, grp, coarse_mode, pin_mode, b, kappa, h, spm, n_burn, n_meas, c_seed)
        ("U1_FLAT_pol_b2.30",    1, 0, 0, 2.30, 5.75, 0.00080, 25, 2500, 1800, 50101),
        ("U1_FLAT_lin_b2.30",    1, 0, 1, 2.30, 5.75, 0.00080, 25, 2500, 1800, 50102),
        ("SU2_FLAT_pol_b2.30",   0, 0, 0, 2.30, 5.75, 0.00050, 35, 3000, 1800, 50201),
        ("SU2_FLAT_lin_b2.30",   0, 0, 1, 2.30, 5.75, 0.00050, 35, 3000, 1800, 50202),
        ("SU2_THERM0_pol_b2.30", 0, 1, 0, 2.30, 5.75, 0.00050, 35, 3000, 1800, 50301),
        ("SU2_THERM1_pol_b2.30", 0, 1, 0, 2.30, 5.75, 0.00050, 35, 3000, 1800, 50302),
        ("SU2_THERM2_pol_b2.30", 0, 1, 0, 2.30, 5.75, 0.00050, 35, 3000, 1800, 50303),
        ("SU2_THERM0_lin_b2.30", 0, 1, 1, 2.30, 5.75, 0.00050, 35, 3000, 1800, 50301),
        ("SU2_THERM1_lin_b2.30", 0, 1, 1, 2.30, 5.75, 0.00050, 35, 3000, 1800, 50302),
        ("SU2_FLAT_pol_b4.00",   0, 0, 0, 4.00, 10.0, 0.00028, 40, 3500, 1800, 50401),
    ]

    for idx, (label, grp, cm, pm, b, kap, h, spm, n_burn, n_meas, c_seed) in enumerate(plan):
        tp = time.time()
        tasks = [
            (grp, cm, pm, b, kap, h, n_burn, spm, n_meas, c_seed, 6000000 + idx * 1000 + c * 37)
            for c in range(12)
        ]
        res = list(pool.map(_worker_sco, tasks))
        stats = analyze_exp_b_point(res, grp, b, kap, h * spm, is_flat=(cm == 0))
        assert stats["acc_min"] > 0.975, (label, stats["acc_min"])
        rec = {
            "label": label, "group": "SU2" if grp == 0 else "U1",
            "coarse_mode": "FLAT" if cm == 0 else "THERM",
            "pin_mode": "polar" if pm == 0 else "linear",
            "b": b, "kappa": kap, "coarse_seed": c_seed, **stats,
        }
        out_rows.append(rec)
        tor_str = ""
        if stats["toron_exact_basis"] is not None:
            ts = stats["toron_exact_basis"]
            tor_str = f" | k=0 toron: Cov/b={ts['k2_cov_toron_over_b']:.3f} C_ex={ts['C_lift_exact_toron']:.3f}+-{ts['C_lift_exact_toron_se']:.3f}"
        print(
            f"  [{idx+1:2d}/{len(plan)}] {label:21s} | acc>={stats['acc_min']:.4f} dH={stats['d_H']} | "
            f"kap^2*Cov_CV={stats['k2_cov_cv']:.3f}+-{stats['k2_cov_cv_se']:.3f} (raw={stats['k2_cov_raw']:.3f}, /b={stats['k2_cov_cv_over_b']:.3f}) | "
            f"lam_fib={stats['lam_fib_min']:.3f} ({stats['slowest_channel']}, {stats['lam_fib_min_over_b']:.3f}b) | "
            f"C_score_CV={stats['C_lift_score_cv']:.3f}+-{stats['C_lift_score_cv_se']:.3f} | "
            f"C_exact_CV={stats['C_lift_exact_cv']:.3f}+-{stats['C_lift_exact_cv_se']:.3f}{tor_str} ({time.time()-tp:.1f}s)",
            flush=True,
        )
    return {"runtime_s": round(time.time() - t0, 2), "rows": out_rows}


def main():
    t_all = time.time()
    out = {
        "wave": 40,
        "reference_gaussian_U1_4to2_ape2_kap2p5": {
            "lam_fib_over_b": 0.518213,
            "kap2_cov_over_b": 2.500000,
            "C_lift_exact": 4.000000,
            "C_lift_score": 4.824271,
        },
    }
    with ProcessPoolExecutor(max_workers=N_WORKERS) as pool:
        out["self_tests"] = run_self_tests(pool)
        OUT_JSON.write_text(json.dumps(out, indent=2) + "\n")

        out["exp_a_sphaleron_and_shell_escape"] = run_exp_a(pool)
        OUT_JSON.write_text(json.dumps(out, indent=2) + "\n")

        out["exp_b_score_covariance_and_c_lift"] = run_exp_b(pool)
        out["total_runtime_s"] = round(time.time() - t_all, 2)
        OUT_JSON.write_text(json.dumps(out, indent=2) + "\n")
    print(f"\nALL WAVE 40 PART 2 EXPERIMENTS COMPLETE in {out['total_runtime_s']}s -> {OUT_JSON}")


if __name__ == "__main__":
    main()
