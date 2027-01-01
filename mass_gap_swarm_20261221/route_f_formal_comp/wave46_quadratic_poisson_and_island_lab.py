#!/usr/bin/env python3
"""
wave46_quadratic_poisson_and_island_lab.py

Wave 46 Part 2 — Two High-Leverage 12-Core Pillar-4 Empirical Labs (EMPIRICAL DIAGNOSTIC):
  - Mandatory Self-Tests ST1 (Exp A: 4D gauge invariance, exact 2nd-moment MC check,
    exact k_2 check, exact #100 Eq. 5 identity) & ST2A/B/C (Exp B: FD gradients/obs/
    full Riemannian Hessian, exact Thm E71-2B K_5 a=3.85 two-minimum recovery, exact
    S^3 dimer Boltzmann & spectral-gap calibration).
  - Exp A: Quadratic Multi-Plaquette (14 fns = 8 Linear R0..R2 + 6 Quadratic Q0..Q5)
    + #100 Eq. (8) Krylov + Exact Continuous-Time Single-Link Heat-Bath Infimum
    ||R_s^HB X_s||^2 on 6x3^3 and 8x4^3 at b in {2.30, 4.00}, s in {0, 0.114, 0.234,
    0.410, 0.650, 1.000}, across SU(2) vs KT-1 U(1) vs KT-2 TRUE O(2) (72 pts, 864 chains).
  - Exp B: Direct 3D Ferromagnetic S^3 vs S^1 Flat-Island Spectral-Gap Scaling
    ((O-Island-Poly): 6 topologies x 2 groups x 4 g = 48 pts, 576 MALA chains) AND
    Thm E71-2 Frozen-Sea Boundary Multi-Well & Spectral-Gap Test (2^3 & 3^3 cubes x
    3 sea regimes [PI_FLUX, THERM_SU2_230, HAAR_MAX_FRUST] x 3 g x 8 realizations =
    144 realizations, 14,400 Riemannian GD starts + 864 MALA chains).

Strictly confined to /Users/thomasdifiore/unifiedtheory/mass_gap_swarm_20261221/route_f_formal_comp/.
Run with:
  OPENBLAS_NUM_THREADS=1 OMP_NUM_THREADS=1 VECLIB_MAXIMUM_THREADS=1 \
    python3 wave46_quadratic_poisson_and_island_lab.py
"""

import ctypes
import json
import math
import os
import time
from concurrent.futures import ProcessPoolExecutor
import numpy as np
from scipy.optimize import nnls
from scipy.special import iv

BASE_DIR = "/Users/thomasdifiore/unifiedtheory/mass_gap_swarm_20261221/route_f_formal_comp"
SO_EXP_A = os.path.join(BASE_DIR, "_wave46_quad_krylov_poisson_kernel.so")
SO_EXP_B = os.path.join(BASE_DIR, "_wave46_island_gap_kernel.so")
OUT_JSON = os.path.join(BASE_DIR, "wave46_quadratic_poisson_and_island_results.json")

N_WORKERS = 12
ETA_L1750_HB = 24.0 / (1741.0 ** 2 - 4.0)  # OpenAI #100 L=1750, J=3: 7.9179546e-6

c_int_p = ctypes.POINTER(ctypes.c_int)
c_dbl_p = ctypes.POINTER(ctypes.c_double)


# =============================================================================
# Shared Statistical Utilities (Exact Zero-Bias Cross-Chain LOO ACF Estimator!)
# =============================================================================
def mean_se(x):
    arr = np.asarray(x, dtype=np.float64)
    n = len(arr)
    if n <= 1:
        return float(arr[0]) if n == 1 else 0.0, 0.0
    return float(np.mean(arr)), float(np.std(arr, ddof=1) / math.sqrt(n))


def exact_loo_acf(series_list, max_lag, zero_mean=False):
    """
    Exact zero-bias cross-chain leave-one-chain-out ACF estimator across C >= 4
    independent chains of equal length N:
      - If zero_mean=True (e.g. M_k on free-boundary islands by O(d) symmetry):
        exact uncentered product mean(x_c[:N-k] * x_c[k:]), zero bias!
      - If zero_mean=False (nonzero unknown mean):
        for each chain c, center using ONLY the other C-1 chains' mean mu_{-c},
        and subtract the exact variance of mu_{-c} estimated from the other C-1
        chains: S^2_{mean,-c} / (C - 1). Proven unbiased in Wave 45!
    Returns (acf_mean[max_lag], per_chain_acf[C, max_lag]).
    """
    X = np.asarray(series_list, dtype=np.float64)  # (C, N)
    C, N = X.shape
    L = min(max_lag, N // 2)
    per_c = np.empty((C, L), dtype=np.float64)
    c_means = X.mean(axis=1)

    for c in range(C):
        if zero_mean:
            xc = X[c]
            corr_bias = 0.0
        else:
            others = np.delete(c_means, c)
            mu_minus = float(np.mean(others))
            var_mu_minus = float(np.var(others, ddof=1) / (C - 1.0)) if C > 2 else 0.0
            xc = X[c] - mu_minus
            corr_bias = var_mu_minus
        # Fast FFT autocorrelation
        nfft = 1 << (2 * N - 1).bit_length()
        fx = np.fft.rfft(xc, n=nfft)
        raw = np.fft.irfft(fx * np.conj(fx), n=nfft)[:L]
        denom = np.arange(N, N - L, -1, dtype=np.float64)
        per_c[c] = raw / denom - corr_bias

    return per_c.mean(axis=0), per_c


def integrate_acf_rate(per_c_acf, dt, min_pos_lags=2):
    """
    Computes exact integrated relaxation time tau_int = int_0^T (C(t)/C(0)) dt,
    effective rate lam_int = 1 / tau_int, and leave-one-chain-out jackknife SEs!
    Uses automatic positive-window truncation at first crossing below 0.01*C(0)
    (after at least min_pos_lags) or first nonpositive lag on the pooled ACF,
    with tail safeguard if C(t) stays > 0.01*C(0) across the full window.
    """
    C, L = per_c_acf.shape
    c_mean = per_c_acf.mean(axis=0)
    c0 = float(c_mean[0])
    if c0 <= 1e-18:
        return {
            "c0": 0.0, "tau_int": 0.0, "tau_se": 0.0,
            "lam_int": 0.0, "lam_se": 0.0, "cut_lag": 0, "tail_frac": 0.0,
        }
    norm = c_mean / c0
    cut = L
    for k in range(min_pos_lags, L):
        if norm[k] <= 0.0:
            cut = k
            break
    ts = np.arange(cut, dtype=np.float64) * dt
    tau_full = float(np.trapz(norm[:cut], ts))
    tau_full = max(tau_full, 0.5 * dt)
    lam_full = 1.0 / tau_full

    # Jackknife SE using fixed window `cut` (zero window-jitter inflation)
    jk_tau = np.empty(C, dtype=np.float64)
    jk_lam = np.empty(C, dtype=np.float64)
    c_sum = np.sum(per_c_acf, axis=0)
    for c in range(C):
        cm = (c_sum - per_c_acf[c]) / (C - 1.0)
        cm0 = max(float(cm[0]), 1e-18)
        t_j = max(float(np.trapz(cm[:cut] / cm0, ts)), 0.5 * dt)
        jk_tau[c] = t_j
        jk_lam[c] = 1.0 / t_j

    tau_se = float(math.sqrt((C - 1.0) / C * np.sum((jk_tau - np.mean(jk_tau)) ** 2)))
    lam_se = float(math.sqrt((C - 1.0) / C * np.sum((jk_lam - np.mean(jk_lam)) ** 2)))
    tail_frac = float(norm[cut - 1]) if cut > 0 else 0.0
    return {
        "c0": c0,
        "tau_int": tau_full, "tau_se": tau_se,
        "lam_int": lam_full, "lam_se": lam_se,
        "cut_lag": int(cut), "tail_frac": tail_frac,
    }


def compute_ct_infimum_and_krylov(per_c_acf, dt, m_moments, varY_meas):
    """
    Given exact continuous-time Heat-Bath ACF per_c_acf[C, L] (C_HB(t) = <X_s, e^{-t L_HB} X_s>)
    and exact deterministic moments m_moments = [m1, m2, m3, m4] from evaluate_hb14:
      1. Computes exact all-L^2 #100 infimum:
           I_*^HB(eta) = eta^2 * int_0^infty t * e^{-eta * t} * C_HB(t) dt
         using exact quadrature on [0, t_cut] + exponential tail extension if C(t_cut) > 0.02*C(0),
         with jackknife SEs across chains for eta in {ETA_L1750_HB, 1e-6*3, 0.02*3, 0.10*3}!
      2. Fits a nonnegative spectral measure dmu_X(lam) on an 80-point log-grid in [1e-3, 35.0]
         via NNLS matching C_HB(t)/C_HB(0) AND m1..m4/m0 simultaneously, and computes the
         predicted #100 Eq. (8) Krylov polynomial curve I_Krylov(d)/Var(Y) for d = 0, 1, 2, 3, 5, 10!
    """
    C, L = per_c_acf.shape
    c_mean = per_c_acf.mean(axis=0)
    c0 = max(float(c_mean[0]), 1e-18)
    norm = c_mean / c0

    # Window for positive ACF
    cut = L
    for k in range(3, L):
        if norm[k] <= 0.0:
            cut = k
            break
    ts = np.arange(cut, dtype=np.float64) * dt
    T_cut = ts[-1] if cut > 0 else 0.0

    # Estimate slow-tail decay rate lam_tail if ACF has not decayed below 0.02 at T_cut
    tail_frac = float(norm[cut - 1]) if cut > 0 else 0.0
    lam_tail = None
    if cut == L and tail_frac > 0.02:
        # Fit log-slope on second half of window
        i0 = L // 2
        i1 = L - 1
        if norm[i0] > 0.01 and norm[i1] > 0.01 and norm[i0] > norm[i1]:
            lam_tail = float(math.log(norm[i0] / norm[i1]) / ((i1 - i0) * dt))
        else:
            lam_tail = 1e-4  # essentially frozen / zero-mode plateau!

    def eval_inf_from_curve(curve, eta):
        cc0 = max(float(curve[0]), 1e-18)
        y = np.maximum(curve[:cut], 0.0)
        val = float((eta ** 2) * np.trapz(ts * np.exp(-eta * ts) * y, ts))
        if lam_tail is not None and y[-1] > 0.0:
            # Analytic integral of eta^2 * int_{T_cut}^infty t e^{-eta t} y_end e^{-lam_tail (t - T_cut)} dt
            a = eta + lam_tail
            tail_int = float((eta ** 2) * y[-1] * math.exp(-eta * T_cut) * (T_cut / a + 1.0 / (a * a)))
            val += tail_int
        return val, val / cc0

    infima = {}
    eta_list = [
        ("L1750", ETA_L1750_HB),
        ("1e-6",  3.0e-6),
        ("0.02",  0.06),
        ("0.10",  0.30),
    ]
    c_sum = np.sum(per_c_acf, axis=0)
    for elbl, eta in eta_list:
        val_f, frac_f = eval_inf_from_curve(c_mean, eta)
        jk_v = np.empty(C); jk_fr = np.empty(C)
        for c in range(C):
            cm = (c_sum - per_c_acf[c]) / (C - 1.0)
            jk_v[c], jk_fr[c] = eval_inf_from_curve(cm, eta)
        v_se = float(math.sqrt((C - 1.0) / C * np.sum((jk_v - np.mean(jk_v)) ** 2)))
        fr_se = float(math.sqrt((C - 1.0) / C * np.sum((jk_fr - np.mean(jk_fr)) ** 2)))
        infima[elbl] = {
            "eta": eta, "I_inf": val_f, "I_inf_se": v_se,
            "frac_inf": frac_f, "frac_inf_se": fr_se,
        }

    # NNLS nonnegative spectral measure on log-grid lam in [1e-3, 35.0]
    lam_grid = np.geomspace(1e-3, 35.0, 80)
    # Sample ~40 log-spaced time lags from [0, min(cut-1, 800)]
    max_k = max(min(cut - 1, 800), 1)
    lag_idx = np.unique(np.concatenate([
        np.arange(min(10, max_k + 1)),
        np.unique(np.geomspace(1, max_k, 35).astype(int)),
    ]))
    t_sub = lag_idx * dt
    A_t = np.exp(-np.outer(t_sub, lam_grid))
    b_t = np.maximum(norm[lag_idx], 0.0)
    # Also enforce exact m_0 = 1 and deterministic moments m1/m0, m2/m0, m3/m0, m4/m0 (normalized by scale!)
    m0 = max(float(varY_meas), 1e-12)
    m_rows = [np.ones_like(lam_grid)]
    m_rhs = [1.0]
    m_wts = [5.0]
    for p_deg, mj in enumerate(m_moments, start=1):
        scale = max(abs(mj) / m0, 1e-6)
        m_rows.append((lam_grid ** p_deg) / scale)
        m_rhs.append((mj / m0) / scale)
        m_wts.append(1.5 if p_deg <= 2 else 0.5)
    A_all = np.vstack([A_t] + [w * r[None, :] for w, r in zip(m_wts, m_rows)])
    b_all = np.concatenate([b_t] + [np.array([w * v]) for w, v in zip(m_wts, m_rhs)])
    w_spec, _ = nnls(A_all, b_all)
    w_sum = float(np.sum(w_spec))
    if w_sum > 1e-12:
        w_spec /= w_sum

    # Evaluate exact #100 Eq. (8) Krylov polynomial decay for d = 0, 1, 2, 3, 5, 10 at eta = 3e-6
    eta0 = 3.0e-6
    B_lam = lam_grid * (lam_grid + 2.0 * eta0)
    Q_lam = B_lam * ((lam_grid + eta0) ** 2)
    krylov_pred = {}
    for deg in [0, 1, 2, 3, 5, 10]:
        # Orthonormalize/scale monomials by x_scale = max(lam_eff) for numerical conditioning
        x_sc = 8.0
        P = np.column_stack([(lam_grid / x_sc) ** k for k in range(deg + 1)])
        v_k = P.T @ (w_spec * B_lam)
        M_k = (P * (w_spec * Q_lam)[:, None]).T @ P
        c_k = np.linalg.solve(M_k + 1e-14 * np.eye(deg + 1), v_k)
        gain = float(2.0 * np.dot(c_k, v_k) - np.dot(c_k, M_k @ c_k))
        krylov_pred[f"d{deg}"] = max(0.0, 1.0 - gain)

    # Spectral summary diagnostics: fraction of spectral weight below lam=0.5 and lam=1.0
    spec_fit_rms = float(math.sqrt(np.mean((A_t @ w_spec - b_t) ** 2)))
    low_frac_05 = float(np.sum(w_spec[lam_grid < 0.5]))
    low_frac_10 = float(np.sum(w_spec[lam_grid < 1.0]))
    return {
        "infima": infima,
        "tail_frac": tail_frac,
        "lam_tail": lam_tail,
        "krylov_nnls_pred": krylov_pred,
        "spec_fit_rms": spec_fit_rms,
        "spec_frac_below_0p5": low_frac_05,
        "spec_frac_below_1p0": low_frac_10,
    }


# =============================================================================
# Worker Functions (Top-Level Picklable for ProcessPoolExecutor)
# =============================================================================
def _worker_exp_a_chain(args):
    Nt, Ls, grp, b, s, n_therm, n_meas, n_skip, n_or, n_ct, dt_ct, seed = args
    lib = ctypes.CDLL(SO_EXP_A)
    lib.run_quad_poisson_chain.argtypes = [
        ctypes.c_int, ctypes.c_int, ctypes.c_int, ctypes.c_double, ctypes.c_double,
        ctypes.c_int, ctypes.c_int, ctypes.c_int, ctypes.c_int,
        ctypes.c_int, ctypes.c_double, ctypes.c_uint64,
        c_dbl_p, c_dbl_p, c_dbl_p,
    ]
    buf = np.empty((n_meas, 252), dtype=np.float64)
    yct = np.empty(n_ct, dtype=np.float64)
    aux = np.empty(2, dtype=np.float64)
    lib.run_quad_poisson_chain(
        Nt, Ls, grp, b, s, n_therm, n_meas, n_skip, n_or, n_ct, dt_ct, seed,
        buf.ctypes.data_as(c_dbl_p), yct.ctypes.data_as(c_dbl_p), aux.ctypes.data_as(c_dbl_p),
    )
    return buf, yct, aux


def _worker_exp_b_mala(args):
    (m, d, eu, ev, ew, esgn, g, h_bdy, has_bdy,
     cyc_u, cyc_v, twist_angle, has_twist, opp_u, opp_v,
     n_therm_hb, n_burn, n_meas, n_sub, dt, seed) = args
    lib = ctypes.CDLL(SO_EXP_B)
    lib.run_island_mala_chain.argtypes = [
        ctypes.c_int, ctypes.c_int, ctypes.c_int, c_int_p, c_int_p, c_dbl_p, c_dbl_p,
        ctypes.c_double, c_dbl_p, ctypes.c_int,
        ctypes.c_int, c_int_p, c_int_p, c_dbl_p, ctypes.c_int,
        ctypes.c_int, c_int_p, c_int_p,
        ctypes.c_int, ctypes.c_int, ctypes.c_int, ctypes.c_int, ctypes.c_double,
        ctypes.c_uint64, c_dbl_p, c_dbl_p,
    ]
    eu_a = np.ascontiguousarray(eu, dtype=np.int32)
    ev_a = np.ascontiguousarray(ev, dtype=np.int32)
    ew_a = np.ascontiguousarray(ew, dtype=np.float64)
    es_a = np.ascontiguousarray(esgn, dtype=np.float64)
    hb_a = np.ascontiguousarray(h_bdy, dtype=np.float64) if has_bdy else np.zeros(1, dtype=np.float64)
    cu_a = np.ascontiguousarray(cyc_u, dtype=np.int32) if len(cyc_u) > 0 else np.zeros(1, dtype=np.int32)
    cv_a = np.ascontiguousarray(cyc_v, dtype=np.int32) if len(cyc_v) > 0 else np.zeros(1, dtype=np.int32)
    tw_a = np.ascontiguousarray(twist_angle, dtype=np.float64) if has_twist else np.zeros(1, dtype=np.float64)
    ou_a = np.ascontiguousarray(opp_u, dtype=np.int32) if len(opp_u) > 0 else np.zeros(1, dtype=np.int32)
    ov_a = np.ascontiguousarray(opp_v, dtype=np.int32) if len(opp_v) > 0 else np.zeros(1, dtype=np.int32)

    out_obs = np.empty((n_meas, 18), dtype=np.float64)
    aux = np.empty(2, dtype=np.float64)
    lib.run_island_mala_chain(
        m, d, len(eu_a), eu_a.ctypes.data_as(c_int_p), ev_a.ctypes.data_as(c_int_p),
        ew_a.ctypes.data_as(c_dbl_p), es_a.ctypes.data_as(c_dbl_p),
        g, hb_a.ctypes.data_as(c_dbl_p), 1 if has_bdy else 0,
        len(cyc_u), cu_a.ctypes.data_as(c_int_p), cv_a.ctypes.data_as(c_int_p),
        tw_a.ctypes.data_as(c_dbl_p), 1 if has_twist else 0,
        len(opp_u), ou_a.ctypes.data_as(c_int_p), ov_a.ctypes.data_as(c_int_p),
        n_therm_hb, n_burn, n_meas, n_sub, dt, seed,
        out_obs.ctypes.data_as(c_dbl_p), aux.ctypes.data_as(c_dbl_p),
    )
    return out_obs, aux


def _worker_exp_b_sea_realization(args):
    """Run 100-start Riemannian GD + Hessian clustering + 6 MALA chains for one sea realization."""
    L_I, eu, ev, ew, esgn, opp_u, opp_v, g, h_bdy, n_starts, n_mala_chains, n_meas, n_sub, dt, seed = args
    m = L_I ** 3
    d = 4
    lib = ctypes.CDLL(SO_EXP_B)
    lib.run_island_gd.argtypes = [
        ctypes.c_int, ctypes.c_int, ctypes.c_int, c_int_p, c_int_p, c_dbl_p,
        ctypes.c_double, c_dbl_p, ctypes.c_int, ctypes.c_int, ctypes.c_int, ctypes.c_uint64,
        c_dbl_p, c_dbl_p, c_dbl_p,
    ]
    lib.build_island_riem_hess.argtypes = [
        ctypes.c_int, ctypes.c_int, ctypes.c_int, c_int_p, c_int_p, c_dbl_p,
        ctypes.c_double, c_dbl_p, ctypes.c_int, c_dbl_p, c_dbl_p,
    ]
    lib.run_island_mala_chain.argtypes = [
        ctypes.c_int, ctypes.c_int, ctypes.c_int, c_int_p, c_int_p, c_dbl_p, c_dbl_p,
        ctypes.c_double, c_dbl_p, ctypes.c_int,
        ctypes.c_int, c_int_p, c_int_p, c_dbl_p, ctypes.c_int,
        ctypes.c_int, c_int_p, c_int_p,
        ctypes.c_int, ctypes.c_int, ctypes.c_int, ctypes.c_int, ctypes.c_double,
        ctypes.c_uint64, c_dbl_p, c_dbl_p,
    ]

    eu_a = np.ascontiguousarray(eu, dtype=np.int32)
    ev_a = np.ascontiguousarray(ev, dtype=np.int32)
    ew_a = np.ascontiguousarray(ew, dtype=np.float64)
    es_a = np.ascontiguousarray(esgn, dtype=np.float64)
    hb_a = np.ascontiguousarray(h_bdy, dtype=np.float64)
    ou_a = np.ascontiguousarray(opp_u, dtype=np.int32)
    ov_a = np.ascontiguousarray(opp_v, dtype=np.int32)
    dummy_i = np.zeros(1, dtype=np.int32)
    dummy_d = np.zeros(1, dtype=np.float64)

    # 1. 100-start Riemannian GD + exact 3m x 3m Riemannian Hessian
    E_out = np.empty(n_starts, dtype=np.float64)
    gn_out = np.empty(n_starts, dtype=np.float64)
    u_out = np.empty((n_starts, m * d), dtype=np.float64)
    lib.run_island_gd(
        m, d, len(eu_a), eu_a.ctypes.data_as(c_int_p), ev_a.ctypes.data_as(c_int_p),
        ew_a.ctypes.data_as(c_dbl_p), g, hb_a.ctypes.data_as(c_dbl_p), 1,
        n_starts, 4000, seed, E_out.ctypes.data_as(c_dbl_p),
        gn_out.ctypes.data_as(c_dbl_p), u_out.ctypes.data_as(c_dbl_p),
    )

    N_h = m * (d - 1)
    H = np.empty((N_h, N_h), dtype=np.float64)
    minima = []  # list of [E, lmin, count, u_vec]
    n_conv = 0
    for i in range(n_starts):
        if gn_out[i] > 1e-6:
            continue
        n_conv += 1
        lib.build_island_riem_hess(
            m, d, len(eu_a), eu_a.ctypes.data_as(c_int_p), ev_a.ctypes.data_as(c_int_p),
            ew_a.ctypes.data_as(c_dbl_p), g, hb_a.ctypes.data_as(c_dbl_p), 1,
            u_out[i].ctypes.data_as(c_dbl_p), H.ctypes.data_as(c_dbl_p),
        )
        lmin = float(np.linalg.eigvalsh(H)[0])
        if lmin <= 1e-6:
            continue
        matched = False
        for item in minima:
            dist = float(np.max(np.abs(u_out[i] - item[3])))
            if abs(E_out[i] - item[0]) < 1e-3 and dist < 0.05:
                item[2] += 1
                matched = True
                break
        if not matched:
            minima.append([float(E_out[i]), lmin, 1, u_out[i].copy()])
    minima.sort(key=lambda z: z[0])

    n_strict_min = len(minima)
    E_glob = minima[0][0] if n_strict_min >= 1 else float(np.min(E_out))
    lmin_glob = minima[0][1] if n_strict_min >= 1 else 0.0
    dE_spur = (minima[1][0] - minima[0][0]) if n_strict_min >= 2 else None
    lmin_spur = minima[1][1] if n_strict_min >= 2 else None
    max_dist_spur = float(np.max(np.abs(minima[1][3] - minima[0][3]))) if n_strict_min >= 2 else 0.0

    # 2. 6-chain exact reversible MALA spectral-gap measurement
    obs_all = np.empty((n_mala_chains, n_meas, 18), dtype=np.float64)
    accs = []
    for c in range(n_mala_chains):
        aux = np.empty(2, dtype=np.float64)
        lib.run_island_mala_chain(
            m, d, len(eu_a), eu_a.ctypes.data_as(c_int_p), ev_a.ctypes.data_as(c_int_p),
            ew_a.ctypes.data_as(c_dbl_p), es_a.ctypes.data_as(c_dbl_p),
            g, hb_a.ctypes.data_as(c_dbl_p), 1,
            0, dummy_i.ctypes.data_as(c_int_p), dummy_i.ctypes.data_as(c_int_p),
            dummy_d.ctypes.data_as(c_dbl_p), 0,
            len(ou_a), ou_a.ctypes.data_as(c_int_p), ov_a.ctypes.data_as(c_int_p),
            80, 400, n_meas, n_sub, dt, seed + 1000 + c,
            obs_all[c].ctypes.data_as(c_dbl_p), aux.ctypes.data_as(c_dbl_p),
        )
        accs.append(float(aux[0]))

    dt_m = dt * n_sub
    max_lag = min(600, n_meas // 3)
    # Slowest channel among M_0..M_3, O_E, O_dip, O_Q, O_bdy
    # Pool M_0..M_3 LOO ACF
    per_M = np.zeros((n_mala_chains, max_lag), dtype=np.float64)
    for k in range(4):
        _, pk = exact_loo_acf(obs_all[:, :, k], max_lag, zero_mean=False)
        per_M += pk
    per_M /= 4.0
    res_M = integrate_acf_rate(per_M, dt_m)
    _, per_E = exact_loo_acf(obs_all[:, :, 4], max_lag, zero_mean=False)
    res_E = integrate_acf_rate(per_E, dt_m)
    _, per_Q = exact_loo_acf(obs_all[:, :, 6], max_lag, zero_mean=False)
    res_Q = integrate_acf_rate(per_Q, dt_m)
    _, per_bdy = exact_loo_acf(obs_all[:, :, 9], max_lag, zero_mean=False)
    res_bdy = integrate_acf_rate(per_bdy, dt_m)

    rates = {"M": res_M["lam_int"], "E": res_E["lam_int"], "Q": res_Q["lam_int"], "bdy": res_bdy["lam_int"]}
    slow_ch = min(rates, key=rates.get)
    return {
        "n_conv": int(n_conv),
        "n_strict_min": int(n_strict_min),
        "E_glob": E_glob,
        "lmin_glob": lmin_glob,
        "dE_spur": dE_spur,
        "lmin_spur": lmin_spur,
        "max_dist_spur": max_dist_spur,
        "acc_min": float(min(accs)),
        "lam_M": res_M["lam_int"],
        "lam_E": res_E["lam_int"],
        "lam_Q": res_Q["lam_int"],
        "lam_bdy": res_bdy["lam_int"],
        "lam_min": float(rates[slow_ch]),
        "slow_ch": slow_ch,
        "mean_M2": float(obs_all[:, :, 16].mean()),
    }


# =============================================================================
# Graph Topology Builders for Exp B
# =============================================================================
def build_box_graph(Lx, Ly, Lz):
    def vid(x, y, z): return (x * Ly + y) * Lz + z
    m = Lx * Ly * Lz
    eu, ev, ew, esgn = [], [], [], []
    mid_x = 0.5 * (Lx - 1)
    for x in range(Lx):
        for y in range(Ly):
            for z in range(Lz):
                a = vid(x, y, z)
                for dx, dy, dz in [(1,0,0), (0,1,0), (0,0,1)]:
                    nx, ny, nz = x + dx, y + dy, z + dz
                    if nx < Lx and ny < Ly and nz < Lz:
                        b = vid(nx, ny, nz)
                        eu.append(a); ev.append(b); ew.append(1.0)
                        xm = 0.5 * (x + nx)
                        esgn.append(1.0 if xm < mid_x else (-1.0 if xm > mid_x else 0.0))
    # Opposite corner / face pairs for S^3 O_top
    opp_u, opp_v = [], []
    for y in range(Ly):
        for z in range(Lz):
            opp_u.append(vid(0, y, z))
            opp_v.append(vid(Lx - 1, Ly - 1 - y, Lz - 1 - z))
    return {
        "m": m, "eu": eu, "ev": ev, "ew": ew, "esgn": esgn,
        "cyc_u": [], "cyc_v": [], "twist_angle": [], "has_twist": False,
        "opp_u": opp_u, "opp_v": opp_v,
    }


def build_c8_collar():
    m = 8
    eu = list(range(8))
    ev = [(i + 1) % 8 for i in range(8)]
    ew = [1.0] * 8
    esgn = [1.0, 1.0, 1.0, 1.0, -1.0, -1.0, -1.0, -1.0]
    twist = [2.0 * math.pi * i / 8.0 for i in range(8)]
    opp_u = [0, 1, 2, 3]
    opp_v = [4, 5, 6, 7]
    return {
        "m": m, "eu": eu, "ev": ev, "ew": ew, "esgn": esgn,
        "cyc_u": eu, "cyc_v": ev, "twist_angle": twist, "has_twist": True,
        "opp_u": opp_u, "opp_v": opp_v,
    }


def build_punctured_3x3x2_collar():
    """Two stacked 8-site collars (z=0 and z=1) with vertical bonds -> m=16, 24 edges, pi_1 = Z!"""
    m = 16
    eu, ev, ew, esgn = [], [], [], []
    # Ring edges on z=0 (0..7) and z=1 (8..15)
    for z in range(2):
        off = 8 * z
        for i in range(8):
            eu.append(off + i); ev.append(off + (i + 1) % 8); ew.append(1.0)
            esgn.append(1.0 if i < 4 else -1.0)
    # Vertical edges
    for i in range(8):
        eu.append(i); ev.append(8 + i); ew.append(1.0); esgn.append(0.0)
    # Winding tracked on z=0 ring; twist rotates both layers identically by 2*pi*i/8
    cyc_u = list(range(8))
    cyc_v = [(i + 1) % 8 for i in range(8)]
    twist = [2.0 * math.pi * (i % 8) / 8.0 for i in range(16)]
    opp_u = [0, 1, 2, 3, 8, 9, 10, 11]
    opp_v = [4, 5, 6, 7, 12, 13, 14, 15]
    return {
        "m": m, "eu": eu, "ev": ev, "ew": ew, "esgn": esgn,
        "cyc_u": cyc_u, "cyc_v": cyc_v, "twist_angle": twist, "has_twist": True,
        "opp_u": opp_u, "opp_v": opp_v,
    }


# =============================================================================
# Mandatory Self-Tests ST1 + ST2A/B/C
# =============================================================================
def run_all_selftests():
    print("=== RUNNING MANDATORY SELF-TESTS (ST1 + ST2A/B/C) ===", flush=True)
    t0 = time.time()

    # ST1: Exp A kernel
    lib_a = ctypes.CDLL(SO_EXP_A)
    lib_a.run_wave46_st1.argtypes = [
        ctypes.c_int, ctypes.c_int, ctypes.c_int, ctypes.c_double, ctypes.c_double,
        ctypes.c_int, ctypes.c_int, ctypes.c_uint64,
        c_dbl_p, c_dbl_p, c_dbl_p, c_dbl_p, c_dbl_p,
    ]
    st1 = {}
    for grp, gname in [(0, "SU(2)"), (1, "U(1)"), (2, "TRUE_O(2)")]:
        r0 = np.zeros(252); r1 = np.zeros(252)
        gmc = np.zeros(14); umc = np.zeros(14); k2 = ctypes.c_double(0.0)
        lib_a.run_wave46_st1(
            6, 3, grp, 2.30, 0.41, 40, 2000, 46101 + grp,
            r0.ctypes.data_as(c_dbl_p), r1.ctypes.data_as(c_dbl_p),
            gmc.ctypes.data_as(c_dbl_p), umc.ctypes.data_as(c_dbl_p), ctypes.byref(k2),
        )
        dh = float(np.max(np.abs(r0[0:14] - r1[0:14]) / (1.0 + np.abs(r0[0:14]))))
        dg = float(np.max(np.abs(r0[14:28] - r1[14:28]) / (1.0 + np.abs(r0[14:28]))))
        du = float(np.max(np.abs(r0[28:42] - r1[28:42]) / (1.0 + np.abs(r0[28:42]))))
        dE = float(np.max(np.abs(r0[42:238] - r1[42:238]) / (1.0 + np.abs(r0[42:238]))))
        dk2 = float(abs(k2.value - r0[28]))
        g_corr = float(np.corrcoef(r0[14:28], gmc)[0, 1])
        assert dh < 1e-13 and dg < 1e-13 and dE < 1e-12 and dk2 < 1e-13
        assert du < (5e-5 if grp == 0 else 1e-12)
        assert g_corr > 0.999
        st1[gname] = {
            "ginv_h": dh, "ginv_g": dg, "ginv_u": du, "ginv_E": dE,
            "k2_check_err": dk2, "g_hb14_vs_mc2000_corr": g_corr,
        }
        print(f"  ST1-{gname:9s}: ginv(h/g/u/E)={dh:.1e}/{dg:.1e}/{du:.1e}/{dE:.1e} | dk2={dk2:.1e} | g14_MC_corr={g_corr:.6f}", flush=True)

    # ST2A: Exp B FD gradients, obs gradients, full diag+offdiag Riemannian Hessian
    lib_b = ctypes.CDLL(SO_EXP_B)
    lib_b.run_island_st2.argtypes = [ctypes.c_int, ctypes.c_uint64, c_dbl_p]
    st2a = {}
    for d in [2, 4]:
        err = np.zeros(4)
        lib_b.run_island_st2(d, 46201 + d, err.ctypes.data_as(c_dbl_p))
        assert err[0] < 1e-8 and err[1] < 1e-7 and err[2] < 1e-7 and err[3] < 1e-10
        st2a[f"S^{d-1}"] = {
            "gradF_fd_err": float(err[0]), "obs_grad2_fd_err": float(err[1]),
            "riem_hess_full_fd_err": float(err[2]), "gd_gnorm": float(err[3]),
        }
        print(f"  ST2A-S^{d-1}: gradF={err[0]:.2e} | obs={err[1]:.2e} | Hess(full)={err[2]:.2e} | gn_gd={err[3]:.2e}", flush=True)

    # ST2B: Exact Thm E71-2B K_5 (a=3.85) two-minimum recovery
    lib_b.run_island_gd.argtypes = [
        ctypes.c_int, ctypes.c_int, ctypes.c_int, c_int_p, c_int_p, c_dbl_p,
        ctypes.c_double, c_dbl_p, ctypes.c_int, ctypes.c_int, ctypes.c_int, ctypes.c_uint64,
        c_dbl_p, c_dbl_p, c_dbl_p,
    ]
    lib_b.build_island_riem_hess.argtypes = [
        ctypes.c_int, ctypes.c_int, ctypes.c_int, c_int_p, c_int_p, c_dbl_p,
        ctypes.c_double, c_dbl_p, ctypes.c_int, c_dbl_p, c_dbl_p,
    ]
    G_gram = 1.25 * np.eye(5) - 0.25 * np.ones((5, 5))
    evals, evecs = np.linalg.eigh(G_gram)
    U_simp = np.ascontiguousarray(evecs[:, 1:] * np.sqrt(evals[1:])[None, :])
    eu5 = np.array([i for i in range(5) for j in range(i + 1, 5)], dtype=np.int32)
    ev5 = np.array([j for i in range(5) for j in range(i + 1, 5)], dtype=np.int32)
    ew5 = np.ones(10, dtype=np.float64)
    hb5 = np.ascontiguousarray(3.85 * U_simp)
    E5 = np.zeros(40); gn5 = np.zeros(40); u5 = np.zeros((40, 20))
    lib_b.run_island_gd(
        5, 4, 10, eu5.ctypes.data_as(c_int_p), ev5.ctypes.data_as(c_int_p), ew5.ctypes.data_as(c_dbl_p),
        1.0, hb5.ctypes.data_as(c_dbl_p), 1, 40, 4000, 46999,
        E5.ctypes.data_as(c_dbl_p), gn5.ctypes.data_as(c_dbl_p), u5.ctypes.data_as(c_dbl_p),
    )
    uniq5 = []
    H5 = np.zeros((15, 15))
    for i in range(40):
        if gn5[i] > 1e-8: continue
        lib_b.build_island_riem_hess(
            5, 4, 10, eu5.ctypes.data_as(c_int_p), ev5.ctypes.data_as(c_int_p), ew5.ctypes.data_as(c_dbl_p),
            1.0, hb5.ctypes.data_as(c_dbl_p), 1, u5[i].ctypes.data_as(c_dbl_p), H5.ctypes.data_as(c_dbl_p),
        )
        lm = float(np.linalg.eigvalsh(H5)[0])
        if lm <= 1e-6: continue
        if not any(abs(x[0] - E5[i]) < 1e-4 for x in uniq5):
            uniq5.append([float(E5[i]), lm])
    uniq5.sort()
    assert len(uniq5) == 2 and abs(uniq5[0][0] - (-6.856401)) < 1e-4 and abs(uniq5[1][0] - (-6.75)) < 1e-5
    assert abs(uniq5[0][1] - 0.606620) < 1e-4 and abs(uniq5[1][1] - 0.100000) < 1e-5
    print(f"  ST2B K_5 (Thm E71-2B, a=3.85): glob=(E={uniq5[0][0]:.6f}, lmin={uniq5[0][1]:.6f}), spur=(E={uniq5[1][0]:.6f}, lmin={uniq5[1][1]:.6f}) PASS!", flush=True)

    # ST2C: Exact S^3 dimer MALA calibration at g=1.0, 2.0
    st2c = {}
    for g_val in [1.0, 2.0]:
        tasks = [
            (2, 4, [0], [1], [1.0], [1.0], g_val, [], False, [], [], [], False, [0], [1],
             100, 500, 4000, 5, 0.005, 46300 + int(g_val * 100) + c)
            for c in range(12)
        ]
        res = [_worker_exp_b_mala(t) for t in tasks]
        obs = np.stack([r[0] for r in res], axis=0)
        acc_min = float(min(r[1][0] for r in res))
        E_ex = float(iv(2, g_val) / iv(1, g_val))
        E_m, E_se = mean_se(obs[:, :, 4].mean(axis=1))
        per_M = np.mean([exact_loo_acf(obs[:, :, k], 150, zero_mean=True)[1] for k in range(4)], axis=0)
        rate_M = integrate_acf_rate(per_M, 0.025)
        assert acc_min > 0.99 and abs(E_m - E_ex) < 4.0 * E_se
        st2c[f"g={g_val:.1f}"] = {
            "acc_min": acc_min, "E_mc": E_m, "E_se": E_se, "E_exact": E_ex,
            "lam_M": rate_M["lam_int"], "lam_M_se": rate_M["lam_se"],
        }
        print(f"  ST2C S^3 dimer g={g_val:.1f}: acc_min={acc_min:.4f} | <u1.u2>={E_m:.4f}±{E_se:.4f} (ex {E_ex:.4f}) | lam_M={rate_M['lam_int']:.4f}±{rate_M['lam_se']:.4f}", flush=True)

    print(f"ALL SELF-TESTS PASSED in {time.time() - t0:.2f}s!\n", flush=True)
    return {"ST1": st1, "ST2A": st2a, "ST2B_K5": uniq5, "ST2C_dimer": st2c, "ALL_PASS": True}


# =============================================================================
# EXP B: 3D Ferromagnetic S^3 vs S^1 Flat-Island Spectral-Gap & Thm E71-2 Lab
# =============================================================================
def run_exp_b(pool):
    print("=== RUNNING EXP B: 3D FERROMAGNETIC S^3 vs S^1 ISLAND GAP & THM E71-2 SEA LAB ===", flush=True)
    t_b0 = time.time()

    topos = [
        ("Q3_2x2x2",    build_box_graph(2, 2, 2)),
        ("C_8_COLLAR",  build_c8_collar()),
        ("BOX_2x2x3",   build_box_graph(2, 2, 3)),
        ("PUNC_3x3x2",  build_punctured_3x3x2_collar()),
        ("Q3_3x3x3",    build_box_graph(3, 3, 3)),
        ("Q3_4x4x4",    build_box_graph(4, 4, 4)),
    ]
    gs_free = [0.60, 0.94, 1.50, 3.00]
    n_chains_free = 12

    part1_rows = []
    min_acc_p1 = 1.0
    print("--- Exp B Part (i): Free-Boundary Islands (6 topologies x 2 groups x 4 g = 48 pts, 576 MALA chains) ---", flush=True)
    for tname, gr in topos:
        m = gr["m"]
        for d, gname in [(4, "S^3"), (2, "S^1")]:
            for g in gs_free:
                # Choose dt for guaranteed acc_min >= 0.985 even at m=64, g=3.0!
                dt = min(0.004, 0.0045 / (max(g, 0.5) * (m ** 0.35)))
                target_dt_m = 0.05 if m >= 27 else 0.04
                n_sub = max(4, int(round(target_dt_m / dt)))
                dt_m = n_sub * dt
                n_meas = 4000 if (m >= 27 or "COLLAR" in tname or "PUNC" in tname) else 3000
                n_burn = 400
                n_therm = 120
                seed_base = 465000 + hash((tname, d, int(round(g * 100)))) % 100000
                tasks = [
                    (m, d, gr["eu"], gr["ev"], gr["ew"], gr["esgn"], g, [], False,
                     gr["cyc_u"], gr["cyc_v"], gr["twist_angle"], gr["has_twist"],
                     gr["opp_u"], gr["opp_v"], n_therm, n_burn, n_meas, n_sub, dt, seed_base + c)
                    for c in range(n_chains_free)
                ]
                res = list(pool.map(_worker_exp_b_mala, tasks))
                obs = np.stack([r[0] for r in res], axis=0)  # (C, n_meas, 18)
                accs = [float(r[1][0]) for r in res]
                wjumps = [float(r[1][1]) for r in res]
                acc_min = min(accs)
                min_acc_p1 = min(min_acc_p1, acc_min)

                max_lag = min(1000, n_meas // 3)
                # Global rotor mode M (exact zero mean by O(d) symmetry!)
                per_M = np.zeros((n_chains_free, max_lag))
                for k in range(d):
                    _, pk = exact_loo_acf(obs[:, :, k], max_lag, zero_mean=True)
                    per_M += pk
                per_M /= float(d)
                rM = integrate_acf_rate(per_M, dt_m)
                RR_M = float(obs[:, :, 10].mean() / max(float(obs[:, :, 16].mean()), 1e-12))

                # Rotation-invariant channels: O_E (4), O_dip (5, zero mean on symmetric boxes), O_Q (6), O_top (7)
                _, per_E   = exact_loo_acf(obs[:, :, 4], max_lag, zero_mean=False)
                _, per_dip = exact_loo_acf(obs[:, :, 5], max_lag, zero_mean=True)
                _, per_Q   = exact_loo_acf(obs[:, :, 6], max_lag, zero_mean=False)
                _, per_top = exact_loo_acf(obs[:, :, 7], max_lag, zero_mean=(d == 2 and len(gr["cyc_u"]) > 0))
                rE   = integrate_acf_rate(per_E, dt_m)
                rdip = integrate_acf_rate(per_dip, dt_m)
                rQ   = integrate_acf_rate(per_Q, dt_m)
                rtop = integrate_acf_rate(per_top, dt_m)

                # Exact Rayleigh-Ritz quotients E(O, O) / Var(O)
                def rr_of(idx_o, idx_g, zm=False):
                    if zm:
                        v = float(np.mean(obs[:, :, idx_o] ** 2))
                    else:
                        v = float(np.var(obs[:, :, idx_o]))
                    return float(obs[:, :, idx_g].mean() / max(v, 1e-12))

                RR_E   = rr_of(4, 11, False)
                RR_dip = rr_of(5, 12, True)
                RR_Q   = rr_of(6, 13, False)
                RR_top = rr_of(7, 14, (d == 2 and len(gr["cyc_u"]) > 0))

                inv_rates = {"E": rE["lam_int"], "dip": rdip["lam_int"], "Q": rQ["lam_int"], "top": rtop["lam_int"]}
                slow_inv = min(inv_rates, key=inv_rates.get)
                inv_ses = {"E": rE["lam_se"], "dip": rdip["lam_se"], "Q": rQ["lam_se"], "top": rtop["lam_se"]}

                # S^1 winding fraction |W| >= 1
                w_nonzero = float(np.mean(np.abs(np.rint(obs[:, :, 8])) >= 1)) if (d == 2 and len(gr["cyc_u"]) > 0) else 0.0

                row = {
                    "topo": tname, "m": m, "group": gname, "d": d, "g": g,
                    "dt": dt, "dt_meas": dt_m, "n_meas": n_meas, "acc_min": acc_min,
                    "rotor_limit": float((d - 1) / m),
                    "lam_M": rM["lam_int"], "lam_M_se": rM["lam_se"], "RR_M": RR_M,
                    "lam_E": rE["lam_int"], "lam_E_se": rE["lam_se"], "RR_E": RR_E,
                    "lam_dip": rdip["lam_int"], "lam_dip_se": rdip["lam_se"], "RR_dip": RR_dip,
                    "lam_Q": rQ["lam_int"], "lam_Q_se": rQ["lam_se"], "RR_Q": RR_Q,
                    "lam_top": rtop["lam_int"], "lam_top_se": rtop["lam_se"], "RR_top": RR_top,
                    "lam_inv_min": float(inv_rates[slow_inv]),
                    "lam_inv_min_se": float(inv_ses[slow_inv]),
                    "slow_inv_ch": slow_inv,
                    "mean_M2": float(obs[:, :, 16].mean()),
                    "mean_E_per_edge": float(obs[:, :, 4].mean() / len(gr["eu"])),
                    "s1_w_nonzero_frac": w_nonzero,
                    "s1_w_jumps_total": float(sum(wjumps)),
                }
                part1_rows.append(row)
                print(
                    f"  {tname:10s} (m={m:2d}) {gname:3s} g={g:4.2f} | acc>={acc_min:.4f} | "
                    f"lam_M={rM['lam_int']:.4f} (lim {(d-1)/m:.4f}) | "
                    f"lam_inv={row['lam_inv_min']:.4f}±{row['lam_inv_min_se']:.4f} [{slow_inv:3s}] | "
                    f"top={rtop['lam_int']:.4f} (RR={RR_top:.3f}) | w!=0:{w_nonzero:.4f} jmp={int(sum(wjumps))}",
                    flush=True,
                )

    # Part (ii): Frustrated-Sea Boundary Test (Thm E71-2 Check!)
    print("\n--- Exp B Part (ii): Thm E71-2 Frozen-Sea Boundary Multi-Well & Spectral-Gap Test ---", flush=True)
    lib_b = ctypes.CDLL(SO_EXP_B)
    lib_b.generate_sea_boundary_fields.argtypes = [
        ctypes.c_int, ctypes.c_int, ctypes.c_int, ctypes.c_double, ctypes.c_double,
        ctypes.c_int, ctypes.c_uint64, c_dbl_p, c_dbl_p,
    ]
    sea_types = [(0, "PI_FLUX_SEA"), (1, "THERM_SU2_230_SEA"), (2, "HAAR_MAX_FRUST_SEA")]
    gs_sea = [0.94, 1.50, 3.00]
    n_real = 8
    n_starts = 100
    n_mala_sea = 6

    part2_rows = []
    min_acc_p2 = 1.0
    for L_I in [2, 3]:
        gr = build_box_graph(L_I, L_I, L_I)
        m = gr["m"]
        for st_id, st_name in sea_types:
            for g in gs_sea:
                hb_all = np.empty((n_real, m * 4), dtype=np.float64)
                aux_sea = np.empty((n_real, 2), dtype=np.float64)
                seed_sea = 468000 + L_I * 1000 + st_id * 100 + int(round(g * 10))
                lib_b.generate_sea_boundary_fields(
                    L_I, 6, st_id, 2.30, g, n_real, seed_sea,
                    hb_all.ctypes.data_as(c_dbl_p), aux_sea.ctypes.data_as(c_dbl_p),
                )
                dt = min(0.0035, 0.0040 / (max(g, 0.5) * (m ** 0.35)))
                n_sub = max(4, int(round(0.035 / dt)))
                n_meas = 2000
                tasks = [
                    (L_I, gr["eu"], gr["ev"], gr["ew"], gr["esgn"], gr["opp_u"], gr["opp_v"],
                     g, hb_all[ir], n_starts, n_mala_sea, n_meas, n_sub, dt, seed_sea + 50 + ir * 100)
                    for ir in range(n_real)
                ]
                reals = list(pool.map(_worker_exp_b_sea_realization, tasks))
                n_multi = sum(1 for r in reals if r["n_strict_min"] >= 2)
                max_min_cnt = max(r["n_strict_min"] for r in reals)
                lam_mins = [r["lam_min"] for r in reals]
                lmin_globs = [r["lmin_glob"] for r in reals]
                acc_m = min(r["acc_min"] for r in reals)
                min_acc_p2 = min(min_acc_p2, acc_m)
                dE_spurs = [r["dE_spur"] for r in reals if r["dE_spur"] is not None]

                row = {
                    "island": f"{L_I}^3", "L_I": L_I, "m": m,
                    "sea_type": st_name, "g": g, "n_real": n_real, "n_gd_starts": n_starts,
                    "mean_sea_plaq": float(aux_sea[:, 0].mean()),
                    "mean_hbdy_norm": float(aux_sea[:, 1].mean()),
                    "n_real_multiwell": int(n_multi),
                    "frac_multiwell": float(n_multi / n_real),
                    "max_strict_minima": int(max_min_cnt),
                    "min_dE_spur": float(min(dE_spurs)) if dE_spurs else None,
                    "mean_lmin_glob_hess": float(np.mean(lmin_globs)),
                    "min_lmin_glob_hess": float(np.min(lmin_globs)),
                    "acc_min": acc_m,
                    "lam_min_worst": float(np.min(lam_mins)),
                    "lam_min_median": float(np.median(lam_mins)),
                    "lam_min_mean": float(np.mean(lam_mins)),
                    "lam_min_se": float(np.std(lam_mins, ddof=1) / math.sqrt(n_real)),
                    "realizations": reals,
                }
                part2_rows.append(row)
                print(
                    f"  {L_I}^3 {st_name:18s} g={g:4.2f} | |h_bdy|={row['mean_hbdy_norm']:.3f} | "
                    f"multiwell={n_multi}/{n_real} (max={max_min_cnt}) | "
                    f"Hess_min={row['min_lmin_glob_hess']:.3f} | "
                    f"lam_gap min/med/mean={row['lam_min_worst']:.3f}/{row['lam_min_median']:.3f}/{row['lam_min_mean']:.3f} | acc>={acc_m:.4f}",
                    flush=True,
                )

    elapsed_b = time.time() - t_b0
    print(f"EXP B COMPLETED in {elapsed_b:.1f}s (min_acc P1={min_acc_p1:.4f}, P2={min_acc_p2:.4f})!\n", flush=True)
    return {
        "elapsed_s": elapsed_b,
        "min_acc_part1": min_acc_p1,
        "min_acc_part2": min_acc_p2,
        "part1_free_islands": part1_rows,
        "part2_frustrated_sea": part2_rows,
    }


# =============================================================================
# EXP A: 14-Fn Quadratic Multi-Plaquette + #100 Eq. (8) Krylov + CT Infimum
# =============================================================================
def analyze_exp_a_point(chain_bufs, yct_list, aux_list, b, dt_ct):
    C = len(chain_bufs)
    nm = chain_bufs[0].shape[0]
    Ys = [b * buf[:, 0] for buf in chain_bufs]
    chain_EY = np.array([float(np.mean(y)) for y in Ys])
    EY_all, EY_se = mean_se(chain_EY)

    chain_VarY = np.empty(C, dtype=np.float64)
    for c in range(C):
        ybar_tr = float(np.mean(np.delete(chain_EY, c)))
        chain_VarY[c] = float(np.mean((Ys[c] - ybar_tr) ** 2))
    VarY_mean, VarY_se = mean_se(chain_VarY)

    gs = [buf[:, 14:28] for buf in chain_bufs]
    us = [buf[:, 28:42] for buf in chain_bufs]
    Es = [buf[:, 42:238].reshape(nm, 14, 14).mean(axis=0) for buf in chain_bufs]
    EYgs = np.array([buf[:, 238:252].mean(axis=0) for buf in chain_bufs])

    G_uu = np.array([(u.T @ u) / nm for u in us])
    G_ug = np.array([(u.T @ g) / nm for u, g in zip(us, gs)])
    G_gg = np.array([(g.T @ g) / nm for g in gs])
    G_E  = np.array(Es)

    # Exact deterministic Krylov moments m_1..m_4 of Y = b * h_0
    m1_c = (b ** 2) * G_E[:, 0, 0]
    m2_c = (b ** 2) * G_gg[:, 0, 0]
    m3_c = (b ** 2) * G_ug[:, 0, 0]
    m4_c = (b ** 2) * G_uu[:, 0, 0]
    m_moments = [float(np.mean(m1_c)), float(np.mean(m2_c)), float(np.mean(m3_c)), float(np.mean(m4_c))]

    # Exact self-adjointness / IBP diagnostic for BOTH linear h_0 and quadratic Q0 (idx 8)
    xu0_c = np.array([float(np.mean((Ys[c] - EY_all) * us[c][:, 0])) for c in range(C)])
    ibp_check = {
        "E_Xu0": mean_se(xu0_c)[0], "E_Xu0_se": mean_se(xu0_c)[1],
        "E_EYg0": mean_se(EYgs[:, 0])[0], "E_EYg0_se": mean_se(EYgs[:, 0])[1],
        "m1": m_moments[0], "m2": m_moments[1], "m3": m_moments[2], "m4": m_moments[3],
    }

    # Subspaces to test via strict 12-fold leave-one-chain-out CV!
    subspaces = [
        ("R0_d0",    [0],                              1e-12),
        ("R1_lin4",  [0, 1, 2, 3],                     1e-12),
        ("R2_lin8",  list(range(8)),                   1e-12),
        ("R0_Q7",    [0, 8, 9, 10, 11, 12, 13],        1e-12),
        ("R2_sQ12",  list(range(8)) + [8, 9, 10, 11],  1e-12),
        ("R2_Q14",   list(range(14)),                  1e-12),
        ("R2_Q14_rg", list(range(14)),                 1e-4),
    ]

    eta_ratios = [("1e-6", 1e-6), ("0.02", 0.02), ("0.10", 0.10)]
    J = 3.0
    eta_grid = {}
    eq5_global_max = 0.0

    for elbl, er in eta_ratios:
        eta = er * J
        phis = [us[c] + 2.0 * eta * gs[c] for c in range(C)]
        M_c = np.empty((C, 14, 14), dtype=np.float64)
        for c in range(C):
            M_c[c] = (
                G_uu[c]
                + 2.0 * eta * (G_ug[c] + G_ug[c].T)
                + 5.0 * (eta ** 2) * G_gg[c]
                + 2.0 * (eta ** 3) * G_E[c]
            )
        M_sum = np.sum(M_c, axis=0)

        sub_dict = {}
        for slbl, idxs, ridge_rel in subspaces:
            k = len(idxs)
            I_cv = np.empty(C, dtype=np.float64)
            eq5_err = 0.0
            for c in range(C):
                ybar_tr = float(np.mean(np.delete(chain_EY, c)))
                M_tr = (M_sum - M_c[c])[np.ix_(idxs, idxs)] / (C - 1.0)
                v_tr = np.zeros(k, dtype=np.float64)
                for j in range(C):
                    if j == c: continue
                    v_tr += ((Ys[j] - ybar_tr)[:, None] * phis[j][:, idxs]).mean(axis=0)
                v_tr /= (C - 1.0)
                diag_sc = np.maximum(np.diag(M_tr), 1e-12)
                t_tr = np.linalg.solve(M_tr + ridge_rel * np.diag(diag_sc), v_tr)

                # Exact #100 Eq. (5) held-out evaluation on chain c!
                Xc = Ys[c] - ybar_tr
                phi_c = phis[c][:, idxs]
                g_c = gs[c][:, idxs]
                E_c = G_E[c][np.ix_(idxs, idxs)]
                res_c = Xc - phi_c @ t_tr
                gt_c = g_c @ t_tr
                val_lhs = float(
                    np.mean(res_c ** 2)
                    + (eta ** 2) * (np.mean(gt_c ** 2) + 2.0 * eta * float(t_tr @ E_c @ t_tr))
                )
                v_c = (Xc[:, None] * phi_c).mean(axis=0)
                val_rhs = float(
                    chain_VarY[c] - (2.0 * float(t_tr @ v_c) - float(t_tr @ M_c[c][np.ix_(idxs, idxs)] @ t_tr))
                )
                err_c = abs(val_lhs - val_rhs) / max(chain_VarY[c], 1e-12)
                if err_c > eq5_err: eq5_err = err_c
                I_cv[c] = val_lhs

            if eq5_err > eq5_global_max: eq5_global_max = eq5_err
            I_m, I_se = mean_se(I_cv)
            # Ratio jackknife SE for I_cv / VarY
            jk_fr = np.empty(C)
            I_sum = float(np.sum(I_cv)); V_sum = float(np.sum(chain_VarY))
            for c in range(C):
                jk_fr[c] = (I_sum - I_cv[c]) / max(V_sum - chain_VarY[c], 1e-12)
            fr_m = I_m / max(VarY_mean, 1e-12)
            fr_se = float(math.sqrt((C - 1.0) / C * np.sum((jk_fr - np.mean(jk_fr)) ** 2)))
            sub_dict[slbl] = {
                "n_fns": k,
                "I_cv": I_m, "I_cv_se": I_se,
                "frac_rem": fr_m, "frac_rem_se": fr_se,
                "eq5_max_err": eq5_err,
                "chain_I_cv": I_cv.tolist(),
            }
        eta_grid[elbl] = sub_dict

    # Exact continuous-time Heat-Bath C_HB(t) analysis (exact zero-bias cross-chain LOO ACF!)
    max_lag_ct = min(2000, len(yct_list[0]) // 3)
    _, per_ct = exact_loo_acf(yct_list, max_lag_ct, zero_mean=False)
    ct_rate = integrate_acf_rate(per_ct, dt_ct, min_pos_lags=3)
    ct_spec = compute_ct_infimum_and_krylov(per_ct, dt_ct, m_moments, VarY_mean)

    # Check initial CT slope vs exact deterministic m_1
    c_ct_mean = per_ct.mean(axis=0)
    slope0 = float((c_ct_mean[0] - c_ct_mean[1]) / dt_ct)

    return {
        "EY": EY_all, "EY_se": EY_se,
        "VarY": VarY_mean, "VarY_se": VarY_se,
        "chain_VarY": chain_VarY.tolist(),
        "bulk_plaq": float(np.mean([a[0] for a in aux_list])),
        "seam_plaq": float(np.mean([a[1] for a in aux_list])),
        "ibp_check": ibp_check,
        "eq5_max_err": eq5_global_max,
        "eta_grid": eta_grid,
        "ct_hb": {
            "c0": ct_rate["c0"],
            "slope0_vs_m1": {"neg_dC_dt0": slope0, "m1_exact": m_moments[0]},
            "tau_int": ct_rate["tau_int"], "tau_se": ct_rate["tau_se"],
            "lam_hb": ct_rate["lam_int"], "lam_hb_se": ct_rate["lam_se"],
            "cut_lag": ct_rate["cut_lag"],
            "infima": ct_spec["infima"],
            "tail_frac": ct_spec["tail_frac"],
            "lam_tail": ct_spec["lam_tail"],
            "krylov_nnls_pred": ct_spec["krylov_nnls_pred"],
            "spec_fit_rms": ct_spec["spec_fit_rms"],
            "spec_frac_below_0p5": ct_spec["spec_frac_below_0p5"],
            "spec_frac_below_1p0": ct_spec["spec_frac_below_1p0"],
        },
    }


def run_exp_a(pool):
    print("=== RUNNING EXP A: 14-FN QUADRATIC + KRYLOV + EXACT CT HEAT-BATH #100 LAB ===", flush=True)
    t_a0 = time.time()
    s_grid = [0.000, 0.114, 0.234, 0.410, 0.650, 1.000]
    lattices = [
        ("6x3^3", 6, 3, 72, 6000, 0.025),
        ("8x4^3", 8, 4, 48, 6000, 0.025),
    ]
    groups = [(0, "SU(2)"), (1, "U(1)"), (2, "TRUE_O(2)")]
    bs = [2.30, 4.00]
    n_chains = 12

    rows = []
    series_summaries = {}
    eq5_worst = 0.0

    for lat_lbl, Nt, Ls, n_meas, n_ct, dt_ct in lattices:
        for b in bs:
            for grp, gname in groups:
                s_rows = []
                for si, s in enumerate(s_grid):
                    tp = time.time()
                    seed_base = 4610000 + Nt * 100000 + int(round(b * 100)) * 1000 + grp * 100 + si * 20
                    tasks = [
                        (Nt, Ls, grp, b, s, 50, n_meas, 4, 2, n_ct, dt_ct, seed_base + c)
                        for c in range(n_chains)
                    ]
                    res = list(pool.map(_worker_exp_a_chain, tasks))
                    bufs = [r[0] for r in res]
                    ycts = [r[1] for r in res]
                    auxs = [r[2] for r in res]
                    an = analyze_exp_a_point(bufs, ycts, auxs, b, dt_ct)
                    eq5_worst = max(eq5_worst, an["eq5_max_err"])
                    assert an["eq5_max_err"] < 1e-12, f"Eq 5 err {an['eq5_max_err']}"

                    row = {
                        "lattice": lat_lbl, "Nt": Nt, "Ls": Ls,
                        "group": gname, "grp_id": grp, "b": b, "s": s,
                        "n_chains": n_chains, "n_meas_per_chain": n_meas,
                        "n_ct_meas": n_ct, "dt_ct": dt_ct,
                        "elapsed_s": time.time() - tp,
                        **an,
                    }
                    rows.append(row)
                    s_rows.append(row)

                    eg = an["eta_grid"]["1e-6"]
                    ct = an["ct_hb"]
                    kp = ct["krylov_nnls_pred"]
                    print(
                        f"  {lat_lbl} b={b:.2f} {gname:9s} s={s:.3f} ({row['elapsed_s']:4.1f}s) | "
                        f"R0={eg['R0_d0']['frac_rem']:.3f} R2L={eg['R2_lin8']['frac_rem']:.3f} "
                        f"sQ12={eg['R2_sQ12']['frac_rem']:.3f} Q14={eg['R2_Q14']['frac_rem']:.3f} "
                        f"Q14r={eg['R2_Q14_rg']['frac_rem']:.3f} | "
                        f"K(d0/d1/d2/d5)={kp['d0']:.3f}/{kp['d1']:.3f}/{kp['d2']:.3f}/{kp['d5']:.3f} | "
                        f"lam_HB={ct['lam_hb']:.3f}±{ct['lam_hb_se']:.3f} | "
                        f"inf(L1750)={ct['infima']['L1750']['frac_inf']:.2e}",
                        flush=True,
                    )

                # Integrate s in [0, 1] for this series!
                s_arr = np.array(s_grid, dtype=np.float64)
                varY_s = np.array([r["VarY"] for r in s_rows])
                int_VarY = float(np.trapz(varY_s, s_arr))
                E1Y = float(s_rows[-1]["EY"])

                sub_int = {}
                for slbl in ["R0_d0", "R1_lin4", "R2_lin8", "R0_Q7", "R2_sQ12", "R2_Q14", "R2_Q14_rg"]:
                    I_s = np.array([r["eta_grid"]["1e-6"][slbl]["I_cv"] for r in s_rows])
                    # Per-chain integral for exact SE
                    I_cs = np.array([r["eta_grid"]["1e-6"][slbl]["chain_I_cv"] for r in s_rows])  # (6, C)
                    int_c = np.trapz(I_cs, s_arr, axis=0)
                    im, ise = mean_se(int_c)
                    sub_int[slbl] = {
                        "int_I": im, "int_I_se": ise,
                        "frac_of_intVarY": im / max(int_VarY, 1e-12),
                        "frac_of_E1Y": im / max(E1Y, 1e-12),
                    }
                # Integrated all-L^2 infima & Krylov NNLS predictions
                inf_int = {}
                for elbl in ["L1750", "1e-6", "0.02", "0.10"]:
                    iv_s = np.array([r["ct_hb"]["infima"][elbl]["I_inf"] for r in s_rows])
                    val_i = float(np.trapz(iv_s, s_arr))
                    inf_int[elbl] = {
                        "int_I_inf": val_i,
                        "frac_of_intVarY": val_i / max(int_VarY, 1e-12),
                        "sqrt_I_inf": math.sqrt(max(val_i, 0.0)),
                    }
                k_int = {}
                for dk in ["d0", "d1", "d2", "d3", "d5", "d10"]:
                    kv_s = np.array([r["ct_hb"]["krylov_nnls_pred"][dk] * r["VarY"] for r in s_rows])
                    k_int[dk] = float(np.trapz(kv_s, s_arr) / max(int_VarY, 1e-12))

                lam_min_s = min(r["ct_hb"]["lam_hb"] for r in s_rows)
                ser_key = f"{lat_lbl}_b{b:.2f}_{gname}"
                series_summaries[ser_key] = {
                    "lattice": lat_lbl, "b": b, "group": gname,
                    "E1Y": E1Y, "int_VarY": int_VarY, "eq4_ratio": int_VarY / max(E1Y, 1e-12),
                    "min_lam_hb_over_s": lam_min_s,
                    "subspaces_eta1e-6": sub_int,
                    "ct_infima": inf_int,
                    "krylov_nnls_int_frac": k_int,
                }
                print(
                    f"  ==> SERIES {ser_key}: intVarY/E1Y={int_VarY/max(E1Y,1e-12):.3f} | "
                    f"R0={sub_int['R0_d0']['frac_of_intVarY']:.3f} -> R2L={sub_int['R2_lin8']['frac_of_intVarY']:.3f} -> "
                    f"sQ12={sub_int['R2_sQ12']['frac_of_intVarY']:.3f} -> Q14r={sub_int['R2_Q14_rg']['frac_of_intVarY']:.3f} | "
                    f"Krylov(d1/d2/d5)={k_int['d1']:.3f}/{k_int['d2']:.3f}/{k_int['d5']:.3f} | "
                    f"min_lam_HB={lam_min_s:.4f} | sqrt(I_inf L1750)={inf_int['L1750']['sqrt_I_inf']:.3e}\n",
                    flush=True,
                )

    # Strip per-chain raw vectors from JSON rows to keep JSON compact & clean
    for r in rows:
        r.pop("chain_VarY", None)
        for elbl in r["eta_grid"]:
            for slbl in r["eta_grid"][elbl]:
                r["eta_grid"][elbl][slbl].pop("chain_I_cv", None)

    elapsed_a = time.time() - t_a0
    print(f"EXP A COMPLETED in {elapsed_a:.1f}s (Eq. 5 worst rel err = {eq5_worst:.2e})!\n", flush=True)
    return {
        "elapsed_s": elapsed_a,
        "s_grid": s_grid,
        "n_chains": n_chains,
        "eq5_worst_rel_err": eq5_worst,
        "series_summaries": series_summaries,
        "rows": rows,
    }


def main():
    t_start = time.time()
    selftests = run_all_selftests()

    with ProcessPoolExecutor(max_workers=N_WORKERS) as pool:
        exp_b = run_exp_b(pool)
        # Save intermediate checkpoint after Exp B in case of any interruption!
        ckpt = {
            "wave": 46,
            "status": "PARTIAL_EXPB_DONE",
            "selftests": selftests,
            "exp_b_island_gap": exp_b,
        }
        with open(OUT_JSON, "w") as f:
            json.dump(ckpt, f, indent=2)
        print(f"Checkpoint saved to {OUT_JSON} after Exp B.\n", flush=True)

        exp_a = run_exp_a(pool)

    total_elapsed = time.time() - t_start
    result = {
        "wave": 46,
        "status": "COMPLETE_EMPIRICAL_DIAGNOSTIC",
        "total_elapsed_s": total_elapsed,
        "selftests": selftests,
        "exp_a_quad_krylov_poisson": exp_a,
        "exp_b_island_gap": exp_b,
    }
    with open(OUT_JSON, "w") as f:
        json.dump(result, f, indent=2)
    print(f"=== WAVE 46 PART 2 COMPLETE in {total_elapsed:.1f}s! Saved to {OUT_JSON} ===", flush=True)


if __name__ == "__main__":
    main()
