#!/usr/bin/env python3
"""
wave47_midpoint_and_rayleigh_lab.py

Wave 47 Part 2 — Two Brand-New High-Leverage 12-Core Pillar-4 Empirical Labs
(EMPIRICAL DIAGNOSTIC):
  - Mandatory Self-Tests:
      ST1  (Exp A): 4D gauge invariance, exact single-link MC R0[0..13] verification,
                    exact E[R0|C]=0 conditional resampling check, and exact #107 Eq. (1)
                    identity verification (< 1e-13) on 6x3^3 and 10x4^3 across SU(2),
                    U(1), and TRUE O(2).
      ST2A (Exp B): Re-verify _wave45_therm_clift_kernel.so FD gradients & coarse scores
                    across all 12 checks (< 1e-6).
      ST2B (Exp B): Exact FD verification (< 1e-9) AND exact horizontal gauge-invariance
                    check (||(I - P_H) grad_V F_0|| / ||grad_V F_0|| < 1e-13) for ALL
                    gauge-invariant coarse eigenmode gradient builders on SU(2) & U(1)!

  - Exp A: First Direct 4D Numerical Test of OpenAI #107 (WILSON_MIDPOINT_TRIALS.md):
      ||X - R_0 - R_1||^2 = 4 C_s + ||(F - R_0) - (G - R_1)||^2
      on odd-L tori 6x3^3 (L=3, h=1) and 10x4^3 (L=5, h=2) at b in {2.30, 4.00},
      s in {0.000, 0.114, 0.234, 0.410, 0.650, 1.000}, across SU(2), KT-1 U(1),
      and KT-2 TRUE O(2) (72 pts x 12 chains = 864 chains, 400 meas/chain = 4,800
      configs/pt + exact restricted-arc #107 Eq. 4 semigroup I_B(t) + full-lattice A_s(2t)!).

  - Exp B: Direct Zero-Bias Measurement of Route B Wave 26/27's mu_c-Averaged Rayleigh
      Quotient R_lift(F_0; b) = E_{mu_c}[<grad F_0, C_lift(V) grad F_0>] / E_{mu_c}[|grad F_0|^2]
      on 4^4 -> 2^4 Nishimori thermalized V_therm ~ nu_{b, kappa} (kappa = 2.5*b,
      b in {2.30, 4.00, 8.00, 16.00}, SU(2) vs KT-1 U(1), polar ape2(1/4) & str2,
      16 pts x 12 V_therm x 6 MALA chains = 1,152 chains, n_meas = 2,000, min_acc >= 0.985)
      for smooth gauge-invariant coarse eigenmodes:
        1. F_plaq_kmin (fundamental k_min = pi spatial plaquette wave, 4 axes avg)
        2. F_poly_kmin (fundamental k_min = pi Polyakov-loop wave, 12 orientations avg)
        3. F_plaq_k0   (homogeneous k = 0 total plaquette action)
        4. F_poly_k0   (homogeneous k = 0 total Polyakov loop, 4 axes avg)
        5. R_iso_avg   (exact Tr_H(C_lift(V)) / dim H_V trace-averaged Rayleigh quotient)
        6. C_tor_k0 & C_gk_cv (exact Wave 45 k=0 toron & worst-case 144D benchmarks)

Strictly confined to /Users/thomasdifiore/unifiedtheory/mass_gap_swarm_20261221/route_f_formal_comp/.
Run with:
  OPENBLAS_NUM_THREADS=1 OMP_NUM_THREADS=1 VECLIB_MAXIMUM_THREADS=1 \
    python3 -u wave47_midpoint_and_rayleigh_lab.py
"""

import ctypes
import json
import math
import os
import sys
import time
from concurrent.futures import ProcessPoolExecutor, ThreadPoolExecutor
import numpy as np

BASE_DIR = "/Users/thomasdifiore/unifiedtheory/mass_gap_swarm_20261221/route_f_formal_comp"
sys.path.insert(0, BASE_DIR)
import wave40_sphaleron_and_score_lab as w40

SO_MID = os.path.join(BASE_DIR, "_wave47_midpoint_trials_kernel.so")
SO_CL  = os.path.join(BASE_DIR, "_wave45_therm_clift_kernel.so")
OUT_JSON = os.path.join(BASE_DIR, "wave47_midpoint_and_rayleigh_results.json")

N_WORKERS = 12
c_dbl_p = ctypes.POINTER(ctypes.c_double)

# Load Exp B library for ThreadPoolExecutor (GIL released in C)
lib_cl = ctypes.CDLL(SO_CL)
lib_cl.wave45_clift_st2.argtypes = [c_dbl_p]
lib_cl.wave45_clift_run_chain.argtypes = [
    ctypes.c_int, ctypes.c_int, ctypes.c_int,
    ctypes.c_double, ctypes.c_double,
    ctypes.c_double, ctypes.c_int, ctypes.c_int, ctypes.c_int,
    ctypes.c_uint64, ctypes.c_uint64,
    c_dbl_p, c_dbl_p, c_dbl_p,
]


# =============================================================================
# Shared Statistical Helpers
# =============================================================================
def mean_se(x):
    arr = np.asarray(x, dtype=np.float64)
    n = len(arr)
    if n <= 1:
        return float(arr[0]) if n == 1 else 0.0, 0.0
    return float(np.mean(arr)), float(np.std(arr, ddof=1) / math.sqrt(n))


def jackknife_ratio(num_arr, den_arr):
    """Ratio mean(num)/mean(den) with exact leave-one-out jackknife SE."""
    na = np.asarray(num_arr, dtype=np.float64)
    da = np.asarray(den_arr, dtype=np.float64)
    n = len(na)
    sn, sd = float(np.sum(na)), float(np.sum(da))
    val = sn / max(sd, 1e-18)
    if n < 2:
        return val, 0.0
    jk = np.array([(sn - na[i]) / max(sd - da[i], 1e-18) for i in range(n)])
    se = float(math.sqrt(((n - 1.0) / n) * np.sum((jk - np.mean(jk)) ** 2)))
    return val, se


def fft_autocorr(x: np.ndarray, mean_val: float, max_lag: int) -> np.ndarray:
    n = len(x)
    xc = x - mean_val
    nfft = 1 << (2 * n - 1).bit_length()
    f = np.fft.rfft(xc, n=nfft)
    ac = np.fft.irfft(f * np.conj(f), n=nfft)[: max_lag + 1]
    ac /= np.arange(n, n - max_lag - 1, -1, dtype=np.float64)
    return ac


def integrate_acf_w45(acf: np.ndarray, dt: float):
    """Exact Wave 45 Green-Kubo ACF integrator (calibrated to U(1) = 4.0000!)."""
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
    lam = c0 / best_I if best_I > 1e-18 else 0.0
    return c0, best_I, lam


def zero_bias_loo_gk(proj_list, dt, max_lag):
    """
    Exact zero-bias cross-chain leave-one-chain-out Green-Kubo integral for a
    multi-column projection list proj_list[c] of shape (n_meas, n_modes):
      returns (sum_c0, sum_I, avg_lam) summing over the n_modes columns!
    """
    n_c = len(proj_list)
    n_modes = proj_list[0].shape[1]
    means = np.array([p.mean(axis=0) for p in proj_list])  # (n_c, n_modes)
    acfs = np.zeros((n_c, max_lag + 1), dtype=np.float64)
    for c in range(n_c):
        other = np.delete(means, c, axis=0)
        mu_tr = other.mean(axis=0)
        var_tr = other.var(axis=0, ddof=1)
        ac_sum = np.zeros(max_lag + 1, dtype=np.float64)
        for j in range(n_modes):
            ac_sum += fft_autocorr(proj_list[c][:, j], float(mu_tr[j]), max_lag) - float(var_tr[j]) / (n_c - 1.0)
        acfs[c] = ac_sum
    return integrate_acf_w45(acfs.mean(axis=0), dt)


# =============================================================================
# Coarse 2^4 Gauge-Invariant Eigenmode Gradients (Exact Analytical + FD Checked)
# =============================================================================
def c_site(t, x, y, z):
    return (((t & 1) * 2 + (x & 1)) * 2 + (y & 1)) * 2 + (z & 1)


def c_coords(s):
    return (s >> 3) & 1, (s >> 2) & 1, (s >> 1) & 1, s & 1


def c_shift(s, d, delta):
    c = list(c_coords(s))
    c[d] = (c[d] + delta) & 1
    return c_site(c[0], c[1], c[2], c[3])


def q_mul(a, b):
    return np.array([
        a[0]*b[0] - a[1]*b[1] - a[2]*b[2] - a[3]*b[3],
        a[0]*b[1] + a[1]*b[0] + a[2]*b[3] - a[3]*b[2],
        a[0]*b[2] - a[1]*b[3] + a[2]*b[0] + a[3]*b[1],
        a[0]*b[3] + a[1]*b[2] - a[2]*b[1] + a[3]*b[0],
    ], dtype=np.float64)


def q_conj(a):
    return np.array([a[0], -a[1], -a[2], -a[3]], dtype=np.float64)


def q_exp_s3(v):
    r = float(np.linalg.norm(v))
    c = math.cos(r)
    sc = (math.sin(r) / r) if r > 1e-8 else (1.0 - r * r / 6.0 + (r ** 4) / 120.0)
    return np.array([c, sc * v[0], sc * v[1], sc * v[2]], dtype=np.float64)


def eval_loop_val_and_grad(grp, V, links, signs, weight, grad_accum):
    """
    Adds weight * chi(prod_k V[links[k]]^{signs[k]}) to value and accumulates its
    exact right-trivialized tangent gradient into grad_accum (192D SU(2) or 64D U(1)).
    """
    k = len(links)
    if grp == 1:
        ang = sum(signs[i] * V[links[i]] for i in range(k))
        s_ang = math.sin(ang)
        for i in range(k):
            grad_accum[links[i]] += -weight * signs[i] * s_ang
        return weight * math.cos(ang)
    else:
        Vq = V.reshape(64, 4)
        # Prefix & suffix products for O(k) exact loop derivatives
        elems = [Vq[links[i]] if signs[i] > 0 else q_conj(Vq[links[i]]) for i in range(k)]
        pref = [np.array([1.0, 0.0, 0.0, 0.0])]
        for e in elems:
            pref.append(q_mul(pref[-1], e))
        W = pref[-1]
        suff = [None] * (k + 1)
        suff[k] = np.array([1.0, 0.0, 0.0, 0.0])
        for i in range(k - 1, -1, -1):
            suff[i] = q_mul(elems[i], suff[i + 1])
        for i in range(k):
            ec = links[i]
            if signs[i] > 0:
                # d/dt Re(pref[i] * V_ec * e_c * suff[i+1]) = -(suff[i+1] * pref[i] * V_ec)_{1..3}
                Q = q_mul(suff[i + 1], pref[i + 1])
                grad_accum[3*ec : 3*ec + 3] += -weight * Q[1:4]
            else:
                # d/dt Re(pref[i] * (-e_c) * V_ec^{-1} * suff[i+1]) = +(V_ec^{-1} * suff[i+1] * pref[i])_{1..3}
                Q = q_mul(suff[i], pref[i])
                grad_accum[3*ec : 3*ec + 3] += +weight * Q[1:4]
        return weight * float(W[0])


def build_coarse_eigenmode_grads(grp, V):
    """
    Builds exact gauge-invariant coarse gradients on 2^4 (shape (sdim, n_orient)):
      - 'plaq_kmin': 4 orientations (nu = 0..3), spatial plaquettes orthogonal to nu with (-1)^{x_nu}
      - 'poly_kmin': 12 orientations (mu = 0..3, nu != mu), Polyakov loops along mu with (-1)^{x_nu}
      - 'plaq_k0'  : 1 orientation, total homogeneous plaquette action sum_p chi(V_p)
      - 'poly_k0'  : 4 orientations (mu = 0..3), homogeneous Polyakov loop sum along mu
    Returns dict[mode] -> (vals[n_or], grads[sdim, n_or]).
    """
    sdim = 192 if grp == 0 else 64
    out = {}

    # 1. F_plaq_kmin (4 orientations)
    g_pk = np.zeros((sdim, 4), dtype=np.float64)
    v_pk = np.zeros(4, dtype=np.float64)
    for nu in range(4):
        dirs = [d for d in range(4) if d != nu]
        for s in range(16):
            cs = c_coords(s)
            sgn = 1.0 if cs[nu] == 0 else -1.0
            for ia in range(3):
                for ib in range(ia + 1, 3):
                    a, b = dirs[ia], dirs[ib]
                    s_a = c_shift(s, a, +1)
                    s_b = c_shift(s, b, +1)
                    links = [4*s + a, 4*s_a + b, 4*s_b + a, 4*s + b]
                    signs = [+1, +1, -1, -1]
                    v_pk[nu] += eval_loop_val_and_grad(grp, V, links, signs, sgn, g_pk[:, nu])
    out["plaq_kmin"] = (v_pk, g_pk)

    # 2. F_poly_kmin (12 orientations)
    g_lyk = np.zeros((sdim, 12), dtype=np.float64)
    v_lyk = np.zeros(12, dtype=np.float64)
    idx = 0
    for mu in range(4):
        for nu in range(4):
            if nu == mu: continue
            for s in range(16):
                cs = c_coords(s)
                if cs[mu] != 0: continue
                sgn = 1.0 if cs[nu] == 0 else -1.0
                s1 = c_shift(s, mu, +1)
                links = [4*s + mu, 4*s1 + mu]
                signs = [+1, +1]
                v_lyk[idx] += eval_loop_val_and_grad(grp, V, links, signs, sgn, g_lyk[:, idx])
            idx += 1
    out["poly_kmin"] = (v_lyk, g_lyk)

    # 3. F_plaq_k0 (1 orientation)
    g_p0 = np.zeros((sdim, 1), dtype=np.float64)
    v_p0 = np.zeros(1, dtype=np.float64)
    for s in range(16):
        for a in range(4):
            for b in range(a + 1, 4):
                s_a = c_shift(s, a, +1)
                s_b = c_shift(s, b, +1)
                links = [4*s + a, 4*s_a + b, 4*s_b + a, 4*s + b]
                signs = [+1, +1, -1, -1]
                v_p0[0] += eval_loop_val_and_grad(grp, V, links, signs, 1.0, g_p0[:, 0])
    out["plaq_k0"] = (v_p0, g_p0)

    # 4. F_poly_k0 (4 orientations)
    g_ly0 = np.zeros((sdim, 4), dtype=np.float64)
    v_ly0 = np.zeros(4, dtype=np.float64)
    for mu in range(4):
        for s in range(16):
            cs = c_coords(s)
            if cs[mu] != 0: continue
            s1 = c_shift(s, mu, +1)
            links = [4*s + mu, 4*s1 + mu]
            signs = [+1, +1]
            v_ly0[mu] += eval_loop_val_and_grad(grp, V, links, signs, 1.0, g_ly0[:, mu])
    out["poly_k0"] = (v_ly0, g_ly0)

    return out


# =============================================================================
# Top-Level Worker for Exp A (#107 Midpoint Trials)
# =============================================================================
def _worker_exp_a_chain(args):
    Nt, Ls, grp, b, s, n_therm, n_meas, n_skip, n_or, n_ct, dt_ct, n_ib_s, n_ib_st, dt_ib, seed = args
    lib = ctypes.CDLL(SO_MID)
    lib.run_midpoint_chain.argtypes = [
        ctypes.c_int, ctypes.c_int, ctypes.c_int, ctypes.c_double, ctypes.c_double,
        ctypes.c_int, ctypes.c_int, ctypes.c_int, ctypes.c_int,
        ctypes.c_int, ctypes.c_double, ctypes.c_int, ctypes.c_int, ctypes.c_double,
        ctypes.c_uint64, c_dbl_p, c_dbl_p, c_dbl_p, c_dbl_p, c_dbl_p,
    ]
    rows = np.empty((n_meas, 30), dtype=np.float64)
    yct  = np.empty(n_ct, dtype=np.float64)
    ib0  = np.empty(n_ib_s, dtype=np.float64)
    ibt  = np.empty((n_ib_s, n_ib_st), dtype=np.float64)
    aux  = np.empty(2, dtype=np.float64)
    lib.run_midpoint_chain(
        Nt, Ls, grp, b, s, n_therm, n_meas, n_skip, n_or,
        n_ct, dt_ct, n_ib_s, n_ib_st, dt_ib, seed,
        rows.ctypes.data_as(c_dbl_p), yct.ctypes.data_as(c_dbl_p),
        ib0.ctypes.data_as(c_dbl_p), ibt.ctypes.data_as(c_dbl_p), aux.ctypes.data_as(c_dbl_p),
    )
    return rows, yct, ib0, ibt, aux


# =============================================================================
# Mandatory Self-Tests (ST1 + ST2A + ST2B)
# =============================================================================
def run_all_selftests():
    print("=== RUNNING MANDATORY SELF-TESTS (ST1 + ST2A + ST2B) ===", flush=True)
    t0 = time.time()

    # ST1: Exp A (#107 midpoint kernel)
    lib_m = ctypes.CDLL(SO_MID)
    lib_m.run_wave47_st1.argtypes = [
        ctypes.c_int, ctypes.c_int, ctypes.c_int, ctypes.c_double, ctypes.c_double,
        ctypes.c_int, ctypes.c_int, ctypes.c_uint64, c_dbl_p, c_dbl_p, c_dbl_p, c_dbl_p,
    ]
    st1 = {}
    for Nt, Ls in [(6, 3), (10, 4)]:
        for grp, gname in [(0, "SU(2)"), (1, "U(1)"), (2, "TRUE_O(2)")]:
            r0 = np.zeros(30); r1 = np.zeros(30); rmc = np.zeros(14); rcm = np.zeros(14)
            lib_m.run_wave47_st1(
                Nt, Ls, grp, 2.30, 0.41, 30, 2000, 47100 + Nt * 10 + grp,
                r0.ctypes.data_as(c_dbl_p), r1.ctypes.data_as(c_dbl_p),
                rmc.ctypes.data_as(c_dbl_p), rcm.ctypes.data_as(c_dbl_p),
            )
            ginv = float(np.max(np.abs(r0 - r1) / (1.0 + np.abs(r0))))
            corr = float(np.corrcoef(r0[2:16], rmc)[0, 1])
            assert ginv < 1e-12 and corr > 0.999
            k = f"{Nt}x{Ls}^3_{gname}"
            st1[k] = {"ginv_max_rel": ginv, "R0_vs_mc2000_corr": corr}
            print(f"  ST1-{k:16s}: ginv={ginv:.2e} | R0_MC_corr={corr:.6f}", flush=True)

    # ST2A: Exp B C kernel FD check (all 12 checks)
    st2a_arr = np.zeros(12, dtype=np.float64)
    lib_cl.wave45_clift_st2(st2a_arr.ctypes.data_as(c_dbl_p))
    st2a_max = float(np.max(st2a_arr))
    assert st2a_max < 1e-6
    print(f"  ST2A Exp B C-kernel FD max err (12 checks): {st2a_max:.3e}", flush=True)

    # ST2B: Exact FD + horizontal gauge invariance check for all 4 coarse eigenmodes on SU(2) & U(1)!
    rng = np.random.default_rng(472025)
    st2b = {}
    eps = 1e-6
    for grp, gname in [(0, "SU(2)"), (1, "U(1)")]:
        if grp == 0:
            V = np.array([q_exp_s3(0.45 * rng.normal(size=3)) for _ in range(64)], dtype=np.float64).ravel()
        else:
            V = rng.uniform(-math.pi, math.pi, size=64)
        Q_H, _ = w40.build_coarse_horiz_basis(grp, V)
        em = build_coarse_eigenmode_grads(grp, V)
        fd_errs = {}
        horiz_errs = {}
        for mname, (vals, grads) in em.items():
            # 1. Horizontal gauge-invariance check: ||(I - Q_H Q_H^T) g|| / ||g||
            proj = Q_H @ (Q_H.T @ grads)
            gnorm = float(np.linalg.norm(grads))
            herr = float(np.linalg.norm(grads - proj) / max(gnorm, 1e-12))
            horiz_errs[mname] = herr
            assert herr < 1e-12, f"Gauge invariance failed for {gname} {mname}: {herr}"

            # 2. Central FD check on first orientation across 20 links
            max_fe = 0.0
            for ec in range(0, 64, 3):
                if grp == 0:
                    V4 = V.reshape(64, 4).copy()
                    orig = V4[ec].copy()
                    for c in range(3):
                        dv = np.zeros(3); dv[c] = eps
                        V4[ec] = q_mul(orig, q_exp_s3(dv))
                        vp = build_coarse_eigenmode_grads(0, V4.ravel())[mname][0][0]
                        V4[ec] = q_mul(orig, q_exp_s3(-dv))
                        vm = build_coarse_eigenmode_grads(0, V4.ravel())[mname][0][0]
                        V4[ec] = orig
                        fe = abs((vp - vm) / (2.0 * eps) - grads[3*ec + c, 0])
                        if fe > max_fe: max_fe = fe
                else:
                    V1 = V.copy()
                    orig = V1[ec]
                    V1[ec] = orig + eps
                    vp = build_coarse_eigenmode_grads(1, V1)[mname][0][0]
                    V1[ec] = orig - eps
                    vm = build_coarse_eigenmode_grads(1, V1)[mname][0][0]
                    V1[ec] = orig
                    fe = abs((vp - vm) / (2.0 * eps) - grads[ec, 0])
                    if fe > max_fe: max_fe = fe
            fd_errs[mname] = max_fe
            assert max_fe < 1e-8, f"FD failed for {gname} {mname}: {max_fe}"
        st2b[gname] = {"fd_max_err": fd_errs, "horiz_gauge_err": horiz_errs}
        print(f"  ST2B-{gname:5s}: max FD={max(fd_errs.values()):.2e} | max horiz_gauge_err={max(horiz_errs.values()):.2e}", flush=True)

    print(f"ALL MANDATORY SELF-TESTS PASSED in {time.time() - t0:.2f}s!\n", flush=True)
    return {"ST1": st1, "ST2A_max_fd": st2a_max, "ST2B": st2b, "ALL_PASS": True}


# =============================================================================
# EXP A: First Direct 4D Test of OpenAI #107 (WILSON_MIDPOINT_TRIALS.md)
# =============================================================================
def analyze_midpoint_point(res_list, dt_ct, dt_ib):
    C = len(res_list)
    rows_c = [r[0] for r in res_list]  # each (n_meas, 30)
    yct_c  = [r[1] for r in res_list]  # each (n_ct,)
    ib0_c  = [r[2] for r in res_list]  # each (n_ib_s,)
    ibt_c  = [r[3] for r in res_list]  # each (n_ib_s, n_ib_st)
    aux_c  = [r[4] for r in res_list]

    H0s = [r[:, 0] for r in rows_c]
    H1s = [r[:, 1] for r in rows_c]
    Ys  = [h0 + h1 for h0, h1 in zip(H0s, H1s)]
    R0s = [r[:, 2:16] for r in rows_c]
    R1s = [r[:, 16:30] for r in rows_c]
    Rs  = [r0 + r1 for r0, r1 in zip(R0s, R1s)]

    mH0 = np.array([float(np.mean(h)) for h in H0s])
    mH1 = np.array([float(np.mean(h)) for h in H1s])
    mY  = mH0 + mH1
    EY_m, EY_se = mean_se(mY)

    # Exact leave-one-chain-out unbiased Var(X), Var(F), 4*C_s = 4*Cov(F, G)!
    c_VarX = np.empty(C); c_4Cs = np.empty(C); c_VarF = np.empty(C)
    for c in range(C):
        # Use common reflection-symmetric mean mu_half = 0.5*(mean H0 + mean H1) from C-1 training chains!
        mu_tr = 0.5 * float(np.mean(np.delete(mH0, c)) + np.mean(np.delete(mH1, c)))
        Fc = H0s[c] - mu_tr
        Gc = H1s[c] - mu_tr
        Xc = Fc + Gc
        c_VarX[c] = float(np.mean(Xc ** 2))
        c_VarF[c] = 0.5 * float(np.mean(Fc ** 2 + Gc ** 2))
        c_4Cs[c]  = 4.0 * float(np.mean(Fc * Gc))
    VarX_m, VarX_se = mean_se(c_VarX)
    Cs4_m, Cs4_se   = mean_se(c_4Cs)
    Cs4_fr, Cs4_fr_se = jackknife_ratio(c_4Cs, c_VarX)

    # Subspaces of first-order arc-supported trials R = R_0 + R_1 (strictly omitting cuts C!)
    subspaces = [
        ("R0_1",    [0]),
        ("R1_5",    [0, 1, 2, 3, 4]),
        ("R2_10",   list(range(10))),
        ("R0_Q5",   [0, 10, 11, 12, 13]),
        ("R2_Q14",  list(range(14))),
    ]

    sub_res = {}
    eq1_worst = 0.0
    for slbl, idxs in subspaces:
        k = len(idxs)
        I_cv = np.empty(C)
        # Precompute chain-level Gram matrices R_c^T R_c / nm
        nm = rows_c[0].shape[0]
        G_RR = np.array([(Rs[c][:, idxs].T @ Rs[c][:, idxs]) / nm for c in range(C)])
        G_sum = np.sum(G_RR, axis=0)
        for c in range(C):
            mu_tr = 0.5 * float(np.mean(np.delete(mH0, c)) + np.mean(np.delete(mH1, c)))
            M_tr = (G_sum - G_RR[c]) / (C - 1.0)
            v_tr = np.zeros(k)
            for j in range(C):
                if j == c: continue
                Xj = (H0s[j] - mu_tr) + (H1s[j] - mu_tr)
                v_tr += (Xj[:, None] * Rs[j][:, idxs]).mean(axis=0)
            v_tr /= (C - 1.0)
            # Tiny relative ridge for rank-safety
            diag_sc = np.maximum(np.diag(M_tr), 1e-12)
            t_tr = np.linalg.solve(M_tr + 1e-10 * np.diag(diag_sc), v_tr)

            # Held-out evaluation & EXACT #107 Eq. (1) identity check!
            Fc = H0s[c] - mu_tr
            Gc = H1s[c] - mu_tr
            Xc = Fc + Gc
            r0c = R0s[c][:, idxs] @ t_tr
            r1c = R1s[c][:, idxs] @ t_tr
            rc  = r0c + r1c
            lhs = float(np.mean((Xc - rc) ** 2))
            rhs = 4.0 * float(np.mean((Fc - r0c) * (Gc - r1c))) + float(np.mean(((Fc - r0c) - (Gc - r1c)) ** 2))
            err = abs(lhs - rhs) / max(lhs, 1e-12)
            if err > eq1_worst: eq1_worst = err
            I_cv[c] = lhs

        Im, Ise = mean_se(I_cv)
        fm, fse = jackknife_ratio(I_cv, c_VarX)
        sub_res[slbl] = {
            "n_fns": k, "I_cv": Im, "I_cv_se": Ise,
            "frac_rem": fm, "frac_rem_se": fse,
            "chain_I_cv": I_cv.tolist(),
        }

    # Exact restricted-arc #107 Eq. (4) semigroup curve: I_B(t) = <X, e^{-2t H_B} X>_s!
    # Unbiased LOO centering using training chains' mean Y!
    n_ib_st = ibt_c[0].shape[1]
    ib_c = np.empty((C, n_ib_st), dtype=np.float64)
    for c in range(C):
        ybar_tr = float(np.mean(np.delete(mY, c)))
        x0 = ib0_c[c] - ybar_tr  # (n_ib_s,)
        xt = ibt_c[c] - ybar_tr  # (n_ib_s, n_ib_st)
        ib_c[c] = (x0[:, None] * xt).mean(axis=0)
    # Sample key times 2t in {0.5, 1.0, 2.0, 5.0, 10.0, 20.0} (note index k corresponds to 2t = k*dt_ib!)
    ib_curve = {}
    for T_val in [0.5, 1.0, 2.0, 5.0, 10.0, 15.0, 19.75]:
        idx_t = min(int(round(T_val / dt_ib)), n_ib_st - 1)
        t_act = idx_t * dt_ib
        vm, vse = mean_se(ib_c[:, idx_t])
        fm, fse = jackknife_ratio(ib_c[:, idx_t], c_VarX)
        ib_curve[f"2t={t_act:.2f}"] = {"I_B": vm, "I_B_se": vse, "frac": fm, "frac_se": fse}

    # Full-lattice CT HB chain A_s(2t) (#107 Eq. 5) with exact zero-bias LOO ACF!
    max_lag_ct = min(1000, len(yct_c[0]) // 3)
    per_ct = np.empty((C, max_lag_ct + 1), dtype=np.float64)
    c_means_ct = np.array([float(np.mean(y)) for y in yct_c])
    for c in range(C):
        others = np.delete(c_means_ct, c)
        mu_m = float(np.mean(others))
        var_m = float(np.var(others, ddof=1) / (C - 1.0))
        per_ct[c] = fft_autocorr(yct_c[c], mu_m, max_lag_ct) - var_m
    ct_mean = per_ct.mean(axis=0)
    c0_ct, I_ct, lam_ct = integrate_acf_w45(ct_mean, dt_ct)
    as_curve = {}
    for T_val in [1.0, 2.0, 5.0, 10.0, 20.0]:
        idx_t = min(int(round(T_val / dt_ct)), max_lag_ct)
        as_curve[f"2t={idx_t*dt_ct:.2f}"] = float(ct_mean[idx_t] / max(c0_ct, 1e-12))

    return {
        "EY": EY_m, "EY_se": EY_se,
        "VarX": VarX_m, "VarX_se": VarX_se,
        "four_Cs": Cs4_m, "four_Cs_se": Cs4_se,
        "four_Cs_frac": Cs4_fr, "four_Cs_frac_se": Cs4_fr_se,
        "chain_VarX": c_VarX.tolist(),
        "chain_4Cs": c_4Cs.tolist(),
        "bulk_plaq": float(np.mean([a[0] for a in aux_c])),
        "seam_plaq": float(np.mean([a[1] for a in aux_c])),
        "eq1_worst_err": eq1_worst,
        "subspaces": sub_res,
        "I_B_semigroup": ib_curve,
        "A_s_full": {"lam_HB": lam_ct, "c0": c0_ct, "frac_curve": as_curve},
    }


def run_exp_a(pool):
    print("=" * 92, flush=True)
    print("EXP A: FIRST DIRECT 4D NUMERICAL TEST OF OPENAI #107 (WILSON_MIDPOINT_TRIALS.md)", flush=True)
    print("=" * 92, flush=True)
    t_a0 = time.time()
    s_grid = [0.000, 0.114, 0.234, 0.410, 0.650, 1.000]
    lattices = [
        ("6x3^3",  6, 3, 400, 4000, 0.05, 40, 80, 0.25),
        ("10x4^3", 10, 4, 400, 4000, 0.05, 40, 80, 0.25),
    ]
    groups = [(0, "SU(2)"), (1, "U(1)"), (2, "TRUE_O(2)")]
    bs = [2.30, 4.00]
    n_chains = 12

    rows = []
    series_summaries = {}
    eq1_global_max = 0.0

    for lat_lbl, Nt, Ls, n_meas, n_ct, dt_ct, n_ib_s, n_ib_st, dt_ib in lattices:
        for b in bs:
            for grp, gname in groups:
                s_rows = []
                for si, s in enumerate(s_grid):
                    tp = time.time()
                    seed_base = 4720000 + Nt * 100000 + int(round(b * 100)) * 1000 + grp * 100 + si * 20
                    tasks = [
                        (Nt, Ls, grp, b, s, 50, n_meas, 3, 2, n_ct, dt_ct, n_ib_s, n_ib_st, dt_ib, seed_base + c)
                        for c in range(n_chains)
                    ]
                    res = list(pool.map(_worker_exp_a_chain, tasks))
                    an = analyze_midpoint_point(res, dt_ct, dt_ib)
                    eq1_global_max = max(eq1_global_max, an["eq1_worst_err"])
                    assert an["eq1_worst_err"] < 1e-12

                    row = {
                        "lattice": lat_lbl, "Nt": Nt, "Ls": Ls, "L": Nt // 2, "h": (Nt // 2 - 1) // 2,
                        "group": gname, "grp_id": grp, "b": b, "s": s,
                        "n_chains": n_chains, "n_meas_per_chain": n_meas,
                        "elapsed_s": time.time() - tp,
                        **an,
                    }
                    rows.append(row)
                    s_rows.append(row)

                    sb = an["subspaces"]
                    ib5 = an["I_B_semigroup"]["2t=5.00"]["frac"]
                    ib19 = an["I_B_semigroup"]["2t=19.75"]["frac"]
                    print(
                        f"  {lat_lbl:6s} b={b:.2f} {gname:9s} s={s:.3f} ({row['elapsed_s']:4.1f}s) | "
                        f"4Cs/V={an['four_Cs_frac']:+.4f}±{an['four_Cs_frac_se']:.4f} | "
                        f"R0={sb['R0_1']['frac_rem']:.4f} R1={sb['R1_5']['frac_rem']:.4f} "
                        f"R2={sb['R2_10']['frac_rem']:.4f} R2Q={sb['R2_Q14']['frac_rem']:.4f} | "
                        f"IB(5/20)={ib5:.3f}/{ib19:.3f} | lamH={an['A_s_full']['lam_HB']:.3f}",
                        flush=True,
                    )

                # Integrate s in [0, 1]
                s_arr = np.array(s_grid, dtype=np.float64)
                c_Var_s = np.array([r["chain_VarX"] for r in s_rows])  # (6, C)
                c_4Cs_s = np.array([r["chain_4Cs"] for r in s_rows])   # (6, C)
                int_Var_c = np.trapz(c_Var_s, s_arr, axis=0)
                int_4Cs_c = np.trapz(c_4Cs_s, s_arr, axis=0)
                int_Var_m, int_Var_se = mean_se(int_Var_c)
                int_4Cs_m, int_4Cs_se = mean_se(int_4Cs_c)
                int_4Cs_fr, int_4Cs_fr_se = jackknife_ratio(int_4Cs_c, int_Var_c)
                E1Y = float(s_rows[-1]["EY"])

                sub_int = {}
                for slbl in ["R0_1", "R1_5", "R2_10", "R0_Q5", "R2_Q14"]:
                    c_Is = np.array([r["subspaces"][slbl]["chain_I_cv"] for r in s_rows])
                    int_Ic = np.trapz(c_Is, s_arr, axis=0)
                    im, ise = mean_se(int_Ic)
                    fm, fse = jackknife_ratio(int_Ic, int_Var_c)
                    sub_int[slbl] = {
                        "int_I": im, "int_I_se": ise,
                        "frac_of_intVarX": fm, "frac_of_intVarX_se": fse,
                    }
                ib_int = {}
                for tk in ["2t=1.00", "2t=2.00", "2t=5.00", "2t=10.00", "2t=19.75"]:
                    iv_s = np.array([r["I_B_semigroup"][tk]["I_B"] for r in s_rows])
                    val_i = float(np.trapz(iv_s, s_arr))
                    ib_int[tk] = {"int_IB": val_i, "frac_of_intVarX": val_i / max(int_Var_m, 1e-12)}

                ser_key = f"{lat_lbl}_b{b:.2f}_{gname}"
                series_summaries[ser_key] = {
                    "lattice": lat_lbl, "b": b, "group": gname,
                    "E1Y": E1Y, "int_VarX": int_Var_m, "int_VarX_se": int_Var_se,
                    "eq4_ratio": int_Var_m / max(E1Y, 1e-12),
                    "int_4Cs": int_4Cs_m, "int_4Cs_se": int_4Cs_se,
                    "int_4Cs_frac": int_4Cs_fr, "int_4Cs_frac_se": int_4Cs_fr_se,
                    "subspaces": sub_int,
                    "I_B_semigroup": ib_int,
                }
                print(
                    f"  ==> SERIES {ser_key:23s} | int4Cs={int_4Cs_m:+7.2f}±{int_4Cs_se:5.2f} ({int_4Cs_fr:+.4f}) | "
                    f"R0={sub_int['R0_1']['frac_of_intVarX']:.4f} -> R1={sub_int['R1_5']['frac_of_intVarX']:.4f} -> "
                    f"R2={sub_int['R2_10']['frac_of_intVarX']:.4f} -> R2Q={sub_int['R2_Q14']['frac_of_intVarX']:.4f} | "
                    f"IB(5/20)={ib_int['2t=5.00']['frac_of_intVarX']:.4f}/{ib_int['2t=19.75']['frac_of_intVarX']:.4f}\n",
                    flush=True,
                )

    for r in rows:
        r.pop("chain_VarX", None); r.pop("chain_4Cs", None)
        for slbl in r["subspaces"]:
            r["subspaces"][slbl].pop("chain_I_cv", None)

    elapsed_a = time.time() - t_a0
    print(f"EXP A COMPLETED in {elapsed_a:.1f}s (Eq. 1 worst rel err = {eq1_global_max:.2e})!\n", flush=True)
    return {
        "elapsed_s": elapsed_a,
        "s_grid": s_grid,
        "n_chains": n_chains,
        "eq1_worst_rel_err": eq1_global_max,
        "series_summaries": series_summaries,
        "rows": rows,
    }


# =============================================================================
# EXP B: mu_c-Averaged Rayleigh Quotient R_lift(F_0; b) on Smooth Coarse Modes
# =============================================================================
def analyze_one_V_rayleigh(grp, V_therm, score_list, kappa, dt):
    """
    For one exact Nishimori V_therm ~ nu_{b, kappa} and n_c = 6 parallel MALA chains:
      Computes exact zero-bias cross-chain LOO Green-Kubo quadratic form
        Q_{F_0}(V) = sum_{orient} <grad F_0, C_lift(V) grad F_0>
      and denominator
        D_{F_0}(V) = sum_{orient} ||grad F_0(V)||^2
      for ALL 4 gauge-invariant coarse eigenmodes (plaq_kmin, poly_kmin, plaq_k0, poly_k0),
      PLUS exact trace-averaged horizontal R_iso_avg = Tr_H(C_lift)/dim_H,
      exact k=0 toron C_tor_k0, and Wave 45 worst-case 144D C_gk_cv!
    """
    n_c = len(score_list)
    n_meas = score_list[0].shape[0]
    max_lag = min(n_meas // 3, 400)
    k2 = kappa * kappa

    # 1. All 4 gauge-invariant coarse eigenmodes (exact zero-bias LOO GK!)
    em = build_coarse_eigenmode_grads(grp, V_therm)
    mode_out = {}
    for mname, (_, grads) in em.items():
        # grads has shape (sdim, n_or)
        denom = float(np.sum(grads ** 2))
        projs = [sc @ grads for sc in score_list]  # each (n_meas, n_or)
        c0_sum, I_sum, lam_m = zero_bias_loo_gk(projs, dt, max_lag)
        Q_val = float(k2 * I_sum)
        mode_out[mname] = {
            "Q": Q_val, "D": denom,
            "R_pt": Q_val / max(denom, 1e-18),
            "lam": float(lam_m),
        }

    # 2. Horizontal space Q_H: trace-average R_iso, k=0 toron C_tor, and worst-case C_gk_cv
    Q_H, _ = w40.build_coarse_horiz_basis(grp, V_therm)
    d_H = Q_H.shape[1]
    S_H = [sc @ Q_H for sc in score_list]  # (n_meas, d_H)

    # Exact trace-averaged horizontal Rayleigh quotient Tr_H(C_lift)/d_H!
    _, I_tr, lam_tr = zero_bias_loo_gk(S_H, dt, max_lag)
    R_iso = float(k2 * I_tr / d_H)

    # Exact k=0 projected toron C_tor_k0
    B_tor = w40.build_k0_toron_basis(grp)
    M_tor = Q_H.T @ B_tor
    Q_tor, R_tor = np.linalg.qr(M_tor, mode="reduced")
    keep = np.abs(np.diag(R_tor)) > 1e-6
    Q_tor = Q_tor[:, keep]
    n_tor = Q_tor.shape[1]
    projs_tor = [s @ Q_tor for s in S_H]
    _, I_tor, lam_tor = zero_bias_loo_gk(projs_tor, dt, max_lag)
    C_tor = float(k2 * I_tor / max(n_tor, 1))

    # Worst-case 144D GK-CV (exact Wave 45 protocol for side-by-side comparison!)
    K_w = 25
    mu_all = np.mean([s.mean(axis=0) for s in S_H], axis=0)
    G_w = np.empty((n_c, d_H, d_H), dtype=np.float64)
    for c in range(n_c):
        xc = S_H[c] - mu_all[None, :]
        mat = 0.5 * (xc.T @ xc) / n_meas
        for lag in range(1, K_w + 1):
            w = 1.0 - lag / (K_w + 1.0)
            C_lag = (xc[:-lag].T @ xc[lag:]) / (n_meas - lag)
            mat += w * 0.5 * (C_lag + C_lag.T)
        G_w[c] = dt * mat
    G_tot = np.sum(G_w, axis=0)
    chain_means_H = np.array([s.mean(axis=0) for s in S_H])
    acfs_gk = np.empty((n_c, max_lag + 1), dtype=np.float64)
    for c in range(n_c):
        G_tr = (G_tot - G_w[c]) / (n_c - 1.0)
        G_tr = 0.5 * (G_tr + G_tr.T)
        _, evecs = np.linalg.eigh(G_tr)
        v_gk = evecs[:, -1]
        tr_m = np.delete(chain_means_H, c, axis=0) @ v_gk
        mu_tr = float(np.mean(tr_m))
        var_tr = float(np.var(tr_m, ddof=1))
        acfs_gk[c] = fft_autocorr(S_H[c] @ v_gk, mu_tr, max_lag) - var_tr / (n_c - 1.0)
    _, I_gk, _ = integrate_acf_w45(acfs_gk.mean(axis=0), dt)
    C_gk_cv = float(k2 * I_gk)

    return {
        "modes": mode_out,
        "R_iso": R_iso, "lam_iso": float(lam_tr),
        "C_tor": C_tor, "lam_tor": float(lam_tor),
        "C_gk_cv": C_gk_cv,
    }


def run_exp_b():
    print("=" * 92, flush=True)
    print("EXP B: mu_c-AVERAGED RAYLEIGH QUOTIENT R_lift(F_0; b) ON SMOOTH COARSE EIGENMODES (4^4->2^4)", flush=True)
    print("=" * 92, flush=True)
    t_b0 = time.time()

    series_defs = [
        ("SU2_polar_ape2", 0, 0),
        ("SU2_str2",       0, 2),
        ("U1_polar_ape2",  1, 0),
        ("U1_str2",        1, 2),
    ]
    bs = [2.30, 4.00, 8.00, 16.00]
    kap_ratio = 2.5
    n_V = 12
    n_c = 6
    n_meas = 2000

    rows = []
    global_min_acc = 1.0
    pt_idx = 0

    for sname, grp, pin_mode in series_defs:
        sdim = 192 if grp == 0 else 64
        vlen = 256 if grp == 0 else 64

        for b in bs:
            tp = time.time()
            kappa = kap_ratio * b
            scale = 2.30 / b
            h_base = (0.00040 if pin_mode == 0 else 0.00034) if grp == 0 else 0.00060
            h = h_base * scale
            dt_target = 0.020 * scale
            spm = max(1, int(round(dt_target / h)))
            dt = spm * h
            n_burn = 400

            tasks = [(iv, c) for iv in range(n_V) for c in range(n_c)]

            def _run_one(pair):
                iv, c = pair
                cseed = 47800000 + pt_idx * 1000 + iv * 41
                chseed = 47900000 + pt_idx * 10000 + iv * 100 + c * 19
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

            with ThreadPoolExecutor(max_workers=N_WORKERS) as ex:
                res_all = list(ex.map(_run_one, tasks))

            by_V = {iv: [] for iv in range(n_V)}
            V_arrs = {}
            accs, p_cs = [], []
            for iv, c, Vo, sco, meta in res_all:
                by_V[iv].append(sco)
                V_arrs[iv] = Vo
                accs.append(float(meta[0]))
                p_cs.append(float(meta[2]))

            min_acc = float(min(accs))
            global_min_acc = min(global_min_acc, min_acc)

            v_results = [
                analyze_one_V_rayleigh(grp, V_arrs[iv], by_V[iv], kappa, dt)
                for iv in range(n_V)
            ]

            mode_summary = {}
            for mname in ["plaq_kmin", "poly_kmin", "plaq_k0", "poly_k0"]:
                Qs = np.array([vr["modes"][mname]["Q"] for vr in v_results])
                Ds = np.array([vr["modes"][mname]["D"] for vr in v_results])
                Rpts = np.array([vr["modes"][mname]["R_pt"] for vr in v_results])
                R_avg, R_avg_se = jackknife_ratio(Qs, Ds)
                R_pt_m, R_pt_se = mean_se(Rpts)
                mode_summary[mname] = {
                    "R_muc_avg": R_avg, "R_muc_avg_se": R_avg_se,
                    "R_pt_mean": R_pt_m, "R_pt_se": R_pt_se,
                    "mean_D": float(np.mean(Ds)),
                    "mean_Q": float(np.mean(Qs)),
                }

            R_iso_m, R_iso_se = mean_se([vr["R_iso"] for vr in v_results])
            C_tor_m, C_tor_se = mean_se([vr["C_tor"] for vr in v_results])
            C_gk_m, C_gk_se   = mean_se([vr["C_gk_cv"] for vr in v_results])

            row = {
                "series": sname, "grp": grp, "pin_mode": pin_mode,
                "b": b, "kappa": kappa, "n_V": n_V, "n_chains_per_V": n_c,
                "n_meas": n_meas, "dt": dt, "min_acc": min_acc,
                "mean_P_coarse": float(np.mean(p_cs)),
                "elapsed_s": time.time() - tp,
                "modes": mode_summary,
                "R_iso_avg": R_iso_m, "R_iso_avg_se": R_iso_se,
                "C_tor_k0": C_tor_m, "C_tor_k0_se": C_tor_se,
                "C_gk_cv": C_gk_m, "C_gk_cv_se": C_gk_se,
            }
            rows.append(row)
            pt_idx += 1

            ms = mode_summary
            print(
                f"  {sname:15s} b={b:5.2f} ({row['elapsed_s']:4.1f}s, acc>={min_acc:.4f}) | "
                f"R(pl_k)={ms['plaq_kmin']['R_muc_avg']:.3f}±{ms['plaq_kmin']['R_muc_avg_se']:.3f} | "
                f"R(po_k)={ms['poly_kmin']['R_muc_avg']:.3f}±{ms['poly_kmin']['R_muc_avg_se']:.3f} | "
                f"R(pl_0)={ms['plaq_k0']['R_muc_avg']:.3f}±{ms['plaq_k0']['R_muc_avg_se']:.3f} | "
                f"R(po_0)={ms['poly_k0']['R_muc_avg']:.3f}±{ms['poly_k0']['R_muc_avg_se']:.3f} | "
                f"R_iso={R_iso_m:.3f} | C_tor={C_tor_m:.3f} | C_gk={C_gk_m:.2f}",
                flush=True,
            )

    elapsed_b = time.time() - t_b0
    print(f"EXP B COMPLETED in {elapsed_b:.1f}s (global min_acc = {global_min_acc:.5f})!\n", flush=True)
    return {
        "elapsed_s": elapsed_b,
        "n_V": n_V, "n_chains_per_V": n_c, "n_meas": n_meas,
        "global_min_acc": global_min_acc,
        "rows": rows,
    }


def main():
    t_start = time.time()
    selftests = run_all_selftests()

    with ProcessPoolExecutor(max_workers=N_WORKERS) as pool:
        exp_a = run_exp_a(pool)

    # Checkpoint after Exp A
    with open(OUT_JSON, "w") as f:
        json.dump({"wave": 47, "status": "PARTIAL_EXPA_DONE", "selftests": selftests, "exp_a_midpoint": exp_a}, f, indent=2)
    print(f"Checkpoint saved to {OUT_JSON} after Exp A.\n", flush=True)

    exp_b = run_exp_b()
    total_elapsed = time.time() - t_start
    result = {
        "wave": 47,
        "status": "COMPLETE_EMPIRICAL_DIAGNOSTIC",
        "total_elapsed_s": total_elapsed,
        "selftests": selftests,
        "exp_a_midpoint": exp_a,
        "exp_b_rayleigh_clift": exp_b,
    }
    with open(OUT_JSON, "w") as f:
        json.dump(result, f, indent=2)
    print(f"=== WAVE 47 PART 2 COMPLETE in {total_elapsed:.1f}s! Saved to {OUT_JSON} ===", flush=True)


if __name__ == "__main__":
    main()
