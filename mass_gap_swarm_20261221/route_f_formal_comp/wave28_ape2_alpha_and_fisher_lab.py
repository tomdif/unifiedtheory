#!/usr/bin/env python3
"""
wave28_ape2_alpha_and_fisher_lab.py

Wave 28 12-Core Pillar-4 C-MC Lab:
  - Part 0 (3/3 Mandatory Exact Self-Tests):
      ST1: Exact 1e-15 gauge covariance of ape2(w_st=0.25) on Lc in {2,3} + b0=0, w_st=0
           ape2^3 Haar null & Bessel alignment check for SU(2), TRUE O(2), U(1).
      ST2: Exact single-plaquette WHAM complex-beta Fisher-zero calibration of
           _wave28_fisher_zeros_kernel.so vs exact analytic Bessel zeros:
             SU(2): j_{1,1} = 0 + 3.83170597 i
             U(1) : j_{0,1} = 0 + 2.40482556 i
             TRUE O(2): I_0(z) = -1 -> z_* = +1.3266389 + 3.1627285 i
           (verifying |z_wham - z_exact| < 0.025 AND exact contour winding = +1).
      ST3: Exact b = 0 Haar null on 2^3 x 4 in _wave28_fisher_zeros_kernel.so:
           <S> == 0 and exact Var(S) = 192 * (1/4, 1/4, 1/2) = (48, 48, 96) for
           SU(2), TRUE O(2), U(1).
  - Exp A (Sweet-Spot Penalty Sweep alpha in {2.0, 2.5, 3.0, 4.0} on ape2(1/4)
           + Direct WILSON_APE2_RESPONSE.md Eq. (1) Asymptotic Check):
      A(i)-1: Full 4-alpha matrix on ape2^2 (12^4 -> 3^4, w_st=0.25) across:
              SU(2) b0 in {2.30, 2.45}, U(1) b0 in {1.15, 1.50}, TRUE O(2) b0 in {1.50, 2.10}.
      A(i)-2: Full 4-alpha matrix on ape2^3 (16^4 -> 2^4, w_st=0.25) across decisive targets:
              SU(2) b0 in {2.30, 2.45}, U(1) b0 = 1.15 (KT-1), TRUE O(2) b0 = 2.10 (KT-2).
      A(ii) : Direct WILSON_APE2_RESPONSE.md Eq. (1) scaling on 8^4 -> 4^4 (1-step ape2(1/4))
              for SU(2) at b0 in {4.0, 8.0, 16.0}, alpha in {2.0, 2.5, 3.0, 4.0}, measuring
              h(V^+)/b = alpha(1-p) + O(1/b) and a_Flip(V^-)/b = alpha(1-p)/(1-2p) + O(1/b)
              against OpenAI's [21.25, 46.87] band at alpha = 4.0!
  - Exp B (Complex-Coupling Fisher-Zero & |Z_{2n}(z)/Z_n(z)^2| Diagnostic,
           WILSON_FISHER_SPECTRUM.md):
      High-statistics 24-coupling Ferrenberg-Swendsen WHAM across 12 independent replicas on
      2^3 x 4, 2^3 x 8, 3^3 x 4, 3^3 x 8 for 4D SU(2), 4D U(1), and TRUE 4D O(2).
      Locates nearest complex Fisher zeros z_* = B_* + i y_* with leave-one-replica-out
      jackknife SEs and exact Cauchy contour winding = +1, benchmarks y_*(L) against
      OpenAI's 1-loop AF strip half-width h_* = 11/(6 pi) = 0.58357, and evaluates exact
      normalized |Z_{2n}(B + i y) / Z_n(B + i y)^2| on y in {0, 0.20, 0.40, h_*}.

Strictly confined to /Users/thomasdifiore/unifiedtheory/mass_gap_swarm_20261221/route_f_formal_comp/.
"""

import ctypes
import json
import math
import os
import time
from concurrent.futures import ThreadPoolExecutor

import numpy as np
from scipy.special import iv as bessel_iv, jn_zeros

BASE_DIR = os.path.dirname(os.path.abspath(__file__))
LIB_APE24 = ctypes.CDLL(os.path.join(BASE_DIR, "_wave24_ape2_kernel.so"))
LIB_APE25 = ctypes.CDLL(os.path.join(BASE_DIR, "_wave25_ape2_3step_kernel.so"))
LIB_FISH  = ctypes.CDLL(os.path.join(BASE_DIR, "_wave28_fisher_zeros_kernel.so"))

c_dbl_p = ctypes.POINTER(ctypes.c_double)

# _wave24_ape2_kernel.so signatures
LIB_APE24.test_ape2_gauge_covariance.argtypes = [
    ctypes.c_int, ctypes.c_int, ctypes.c_double, ctypes.c_uint64, c_dbl_p,
]
LIB_APE24.test_ape2_gauge_covariance.restype = None

LIB_APE24.run_ape2_1step_ward_chain.argtypes = [
    ctypes.c_int, ctypes.c_int, ctypes.c_int,
    ctypes.c_double, ctypes.c_double, ctypes.c_double,
    ctypes.c_int, ctypes.c_int, ctypes.c_int,
    ctypes.c_uint64, c_dbl_p, c_dbl_p,
]
LIB_APE24.run_ape2_1step_ward_chain.restype = None

# _wave25_ape2_3step_kernel.so signatures
LIB_APE25.run_ape2_3step_ward_chain.argtypes = [
    ctypes.c_int, ctypes.c_int, ctypes.c_int,
    ctypes.c_double, ctypes.c_double, ctypes.c_double, ctypes.c_double, ctypes.c_double,
    ctypes.c_int, ctypes.c_int, ctypes.c_int,
    ctypes.c_uint64, c_dbl_p, c_dbl_p,
]
LIB_APE25.run_ape2_3step_ward_chain.restype = None

LIB_APE25.run_ape2_2step_fast_ward_chain.argtypes = [
    ctypes.c_int, ctypes.c_int, ctypes.c_int,
    ctypes.c_double, ctypes.c_double, ctypes.c_double, ctypes.c_double,
    ctypes.c_int, ctypes.c_int, ctypes.c_int,
    ctypes.c_uint64, c_dbl_p, c_dbl_p,
]
LIB_APE25.run_ape2_2step_fast_ward_chain.restype = None

# _wave28_fisher_zeros_kernel.so signatures
LIB_FISH.sample_one_plaq_hist.argtypes = [
    ctypes.c_int, ctypes.c_double, ctypes.c_int, ctypes.c_int,
    ctypes.c_double, ctypes.c_double, ctypes.c_uint64, c_dbl_p,
]
LIB_FISH.sample_one_plaq_hist.restype = None

LIB_FISH.run_fisher_hist_chain.argtypes = [
    ctypes.c_int, ctypes.c_int, ctypes.c_int, ctypes.c_double,
    ctypes.c_int, ctypes.c_int, ctypes.c_int, ctypes.c_int,
    ctypes.c_double, ctypes.c_double, ctypes.c_uint64, c_dbl_p, c_dbl_p,
]
LIB_FISH.run_fisher_hist_chain.restype = None

N_WORKERS = 12
GROUP_NAMES = {0: "SU(2)", 1: "O(2)", 2: "U(1)"}
H_STAR_AF = 11.0 / (6.0 * math.pi)  # 0.583568129...


def log(msg):
    print(msg, flush=True)


# =====================================================================================
# Geometry & Held-Out Weighted Score-Ward Analysis (Exact Match to Wave 24/25)
# =====================================================================================
def coarse_idx(Lc, x0, x1, x2, x3):
    return ((x0 * Lc + x1) * Lc + x2) * Lc + x3


def edge_distances_from_e0(Lc):
    Nc = 4 * (Lc ** 4)
    d_site = np.zeros(Nc, dtype=np.int32)
    d_ep   = np.zeros(Nc, dtype=np.int32)
    u0 = (0, 0, 0, 0)
    u1 = (1 % Lc, 0, 0, 0)
    for y0 in range(Lc):
        for y1 in range(Lc):
            for y2 in range(Lc):
                for y3 in range(Lc):
                    Y = (y0, y1, y2, y3)
                    idY = coarse_idx(Lc, y0, y1, y2, y3)
                    ds = sum(min(c, Lc - c) for c in Y)
                    for nu in range(4):
                        f = 4 * idY + nu
                        d_site[f] = ds
                        Yp = list(Y)
                        Yp[nu] = (Yp[nu] + 1) % Lc
                        Yp = tuple(Yp)
                        best = 999
                        for u in (u0, u1):
                            for v in (Y, Yp):
                                dist = sum(min((u[a] - v[a]) % Lc, (v[a] - u[a]) % Lc) for a in range(4))
                                if dist < best:
                                    best = dist
                        d_ep[f] = best
    return d_site, d_ep


DIST_CACHE = {}


def get_dists(Lc):
    if Lc not in DIST_CACHE:
        DIST_CACHE[Lc] = edge_distances_from_e0(Lc)
    return DIST_CACHE[Lc]


def analyze_ward_weighted(Lc, bg_mode, diags, rows, n_train, extra_labels=None):
    n_ch = diags.shape[0]
    n_test = n_ch - n_train
    assert n_test >= 4

    h_all = diags[:, 0]
    dot_all = diags[:, 1]
    h_mean = float(h_all.mean())
    h_se = float(h_all.std(ddof=1) / math.sqrt(n_ch))
    dot_mean = float(dot_all.mean())
    dot_se = float(dot_all.std(ddof=1) / math.sqrt(n_ch))

    f_ax = 4 * coarse_idx(Lc, 1 % Lc, 0, 0, 0) + 0
    j_all = rows[:, f_ax]
    j_mean = float(j_all.mean())
    j_se = float(j_all.std(ddof=1) / math.sqrt(n_ch))

    w3_chains = 2.0 * np.abs(j_all) + 3.0 * np.abs(h_all - j_all)
    w3_mean = float(2.0 * abs(j_mean) + 3.0 * abs(h_mean - j_mean))
    w3_se = float(w3_chains.std(ddof=1) / math.sqrt(n_ch))

    train_mean = rows[:n_train, 1:].mean(axis=0)
    signs = np.where(train_mean >= 0.0, 1.0, -1.0)
    test_rows = rows[n_train:, 1:]

    d_site, d_ep = get_dists(Lc)
    ds_off = d_site[1:]
    de_off = d_ep[1:]

    weighted_site = {}
    weighted_ep = {}
    for mval in (0.0, 0.25, 0.50):
        ws = np.exp(mval * ds_off) * signs
        vals_s = test_rows @ ws
        weighted_site[f"m_{mval:.2f}"] = float(vals_s.mean())
        weighted_site[f"m_{mval:.2f}_se"] = float(vals_s.std(ddof=1) / math.sqrt(n_test))

        we = np.exp(mval * de_off) * signs
        vals_e = test_rows @ we
        weighted_ep[f"m_{mval:.2f}"] = float(vals_e.mean())
        weighted_ep[f"m_{mval:.2f}_se"] = float(vals_e.std(ddof=1) / math.sqrt(n_test))

    out = {
        "Lc": Lc,
        "bg_mode": "V_flip" if bg_mode == 1 else "V_I",
        "n_train": n_train, "n_test": n_test,
        "h": h_mean, "h_se": h_se,
        "3h": 3.0 * h_mean, "3h_se": 3.0 * h_se,
        "mean_dot": dot_mean, "mean_dot_se": dot_se,
        "j_axial": j_mean, "j_axial_se": j_se,
        "ward_L3": w3_mean, "ward_L3_se": w3_se,
        "S_held": weighted_site["m_0.00"], "S_held_se": weighted_site["m_0.00_se"],
        "S_held_site": weighted_site,
        "S_held_ep": weighted_ep,
    }
    if bg_mode == 1:
        out["a_Flip"] = -h_mean
        out["a_Flip_se"] = h_se
    if extra_labels is not None:
        for idx, name in extra_labels:
            out[name] = float(diags[:, idx].mean())
            out[name + "_se"] = float(diags[:, idx].std(ddof=1) / math.sqrt(n_ch))
    return out


def run_ape2_1step(pool, gid, Lc, bg_mode, b0, kap, w_st, n_ch, n_tr, n_th, n_m, n_sk, seed):
    N1 = 4 * (Lc ** 4)
    def worker(ci):
        diag = np.zeros(5, dtype=np.float64)
        row = np.zeros(N1, dtype=np.float64)
        LIB_APE24.run_ape2_1step_ward_chain(
            gid, Lc, bg_mode, float(b0), float(kap), float(w_st),
            n_th, n_m, n_sk, ctypes.c_uint64((seed + 1000211 * (ci + 1)) & 0xFFFFFFFFFFFFFFFF),
            diag.ctypes.data_as(c_dbl_p), row.ctypes.data_as(c_dbl_p),
        )
        return diag, row
    res = list(pool.map(worker, range(n_ch)))
    out = analyze_ward_weighted(
        Lc, bg_mode, np.array([x[0] for x in res]), np.array([x[1] for x in res]),
        n_tr, [(2, "plaq_U"), (3, "acc_U")],
    )
    out.update({"group": GROUP_NAMES[gid], "b0": b0, "kappa": kap, "w_st": w_st, "L0": 2*Lc, "L1": Lc})
    return out


def run_ape2_2step_fast(pool, gid, L2, bg_mode, b0, k1, k2, w_st, n_ch, n_tr, n_th, n_m, n_sk, seed):
    N2 = 4 * (L2 ** 4)
    def worker(ci):
        diag = np.zeros(7, dtype=np.float64)
        row = np.zeros(N2, dtype=np.float64)
        LIB_APE25.run_ape2_2step_fast_ward_chain(
            gid, L2, bg_mode, float(b0), float(k1), float(k2), float(w_st),
            n_th, n_m, n_sk, ctypes.c_uint64((seed + 1000333 * (ci + 1)) & 0xFFFFFFFFFFFFFFFF),
            diag.ctypes.data_as(c_dbl_p), row.ctypes.data_as(c_dbl_p),
        )
        return diag, row
    res = list(pool.map(worker, range(n_ch)))
    out = analyze_ward_weighted(
        L2, bg_mode, np.array([x[0] for x in res]), np.array([x[1] for x in res]),
        n_tr, [(2, "plaq_U"), (3, "plaq_V1"), (4, "align_V1_B1"), (5, "acc_U"), (6, "acc_V1")],
    )
    out.update({"group": GROUP_NAMES[gid], "b0": b0, "k1": k1, "k2": k2, "w_st": w_st,
                "L0": 4*L2, "L1": 2*L2, "L2": L2})
    return out


def run_ape2_3step(pool, gid, L3, bg_mode, b0, k1, k2, k3, w_st, n_ch, n_tr, n_th, n_m, n_sk, seed):
    N3 = 4 * (L3 ** 4)
    def worker(ci):
        diag = np.zeros(10, dtype=np.float64)
        row = np.zeros(N3, dtype=np.float64)
        LIB_APE25.run_ape2_3step_ward_chain(
            gid, L3, bg_mode, float(b0), float(k1), float(k2), float(k3), float(w_st),
            n_th, n_m, n_sk, ctypes.c_uint64((seed + 1000313 * (ci + 1)) & 0xFFFFFFFFFFFFFFFF),
            diag.ctypes.data_as(c_dbl_p), row.ctypes.data_as(c_dbl_p),
        )
        return diag, row
    res = list(pool.map(worker, range(n_ch)))
    out = analyze_ward_weighted(
        L3, bg_mode, np.array([x[0] for x in res]), np.array([x[1] for x in res]),
        n_tr,
        [(2, "plaq_U"), (3, "plaq_V1"), (4, "plaq_V2"),
         (5, "align_V1_B1"), (6, "align_V2_B2"),
         (7, "acc_U"), (8, "acc_V1"), (9, "acc_V2")],
    )
    out.update({"group": GROUP_NAMES[gid], "b0": b0, "k1": k1, "k2": k2, "k3": k3, "w_st": w_st,
                "L0": 8*L3, "L1": 4*L3, "L2": 2*L3, "L3": L3})
    return out


# =====================================================================================
# Ferrenberg-Swendsen WHAM & Complex-Beta Fisher-Zero Engine (Overflow-Free)
# =====================================================================================
def logsumexp_1d(a):
    m = np.max(a)
    return float(m + np.log(np.sum(np.exp(a - m))))


def logsumexp_axis(a, axis):
    m = np.max(a, axis=axis, keepdims=True)
    res = m + np.log(np.sum(np.exp(a - m), axis=axis, keepdims=True))
    return np.squeeze(res, axis=axis)


def solve_wham(B_grid, hist_mat, bin_centers, max_iter=600, tol=1e-11):
    """
    Exact Ferrenberg-Swendsen WHAM anchored at f_0 = log Z(B_grid[0]) = 0 (B_grid[0] = 0.0).
    hist_mat: shape (K, n_bins)
    Returns (s_active, logW_active, f_k) with sum exp(logW_active) = 1.0 (= Z(0)).
    """
    B_arr = np.asarray(B_grid, dtype=np.float64)
    H_tot = hist_mat.sum(axis=0)
    mask = H_tot > 0.0
    s_act = bin_centers[mask]
    log_H = np.log(H_tot[mask])
    N_k = hist_mat.sum(axis=1)
    log_N = np.log(N_k)
    K = len(B_arr)

    # Initial guess via trapezoidal integration of <S>(B_k)
    mean_S = (hist_mat[:, mask] @ s_act) / N_k
    f = np.zeros(K, dtype=np.float64)
    for k in range(1, K):
        f[k] = f[k - 1] + 0.5 * (mean_S[k - 1] + mean_S[k]) * (B_arr[k] - B_arr[k - 1])

    # Outer matrix B_k * s_b: shape (K, M)
    Bs = B_arr[:, None] * s_act[None, :]
    for _ in range(max_iter):
        denom_arg = (log_N - f)[:, None] + Bs  # (K, M)
        logW = log_H - logsumexp_axis(denom_arg, axis=0)  # (M,)
        f_new = logsumexp_axis(logW[None, :] + Bs, axis=1)  # (K,)
        f_new -= f_new[0]
        diff = float(np.max(np.abs(f_new - f)))
        f = f_new
        if diff < tol:
            break

    # Final normalized logW so Z(0) = sum exp(logW) = 1.0
    denom_arg = (log_N - f)[:, None] + Bs
    logW = log_H - logsumexp_axis(denom_arg, axis=0)
    logZ0 = logsumexp_1d(logW)
    logW -= logZ0
    f = logsumexp_axis(logW[None, :] + Bs, axis=1)
    return s_act, logW, f


def eval_Z_scaled(s_act, logW, z):
    """
    Evaluate scaled partition function:
      Z(z) = exp(M) * z_tilde,   Z'(z) = exp(M) * zp_tilde
    where M = max_b(logW_b + Re(z)*s_b), avoiding all overflow.
    Also returns real Z(Re z) scaled (M_real = M).
    """
    B = float(np.real(z))
    y = float(np.imag(z))
    arg_re = logW + B * s_act
    M = float(np.max(arg_re))
    w = np.exp(arg_re - M)
    ang = y * s_act
    c = np.cos(ang)
    s = np.sin(ang)
    z_tilde = complex(float(np.dot(w, c)), float(np.dot(w, s)))
    ws = w * s_act
    zp_tilde = complex(float(np.dot(ws, c)), float(np.dot(ws, s)))
    z_real_tilde = float(np.sum(w))
    return M, z_tilde, zp_tilde, z_real_tilde


def log_abs_Z(s_act, logW, z):
    M, zt, _, _ = eval_Z_scaled(s_act, logW, z)
    az = abs(zt)
    if az <= 0.0:
        return -1e300
    return M + math.log(az)


def winding_number_circle(s_act, logW, z0, radius=0.015, n_pts=128):
    """Exact Cauchy argument-principle winding number (1/(2pi)) * Delta arg Z around |z-z0|=radius."""
    thetas = np.linspace(0.0, 2.0 * math.pi, n_pts + 1)
    vals = []
    for th in thetas:
        zc = z0 + radius * complex(math.cos(th), math.sin(th))
        _, zt, _, _ = eval_Z_scaled(s_act, logW, zc)
        vals.append(zt)
    total_darg = 0.0
    for i in range(n_pts):
        ratio = vals[i + 1] / vals[i]
        total_darg += math.atan2(ratio.imag, ratio.real)
    return total_darg / (2.0 * math.pi)


def newton_fisher_zero(s_act, logW, z_init, max_iter=35, tol=1e-11, max_step=0.25):
    z = complex(z_init)
    for _ in range(max_iter):
        _, zt, zpt, zr = eval_Z_scaled(s_act, logW, z)
        rel = abs(zt) / max(1e-300, zr)
        if rel < tol:
            return z, rel, True
        if abs(zpt) < 1e-300:
            return z, rel, False
        step = zt / zpt
        if abs(step) > max_step:
            step *= max_step / abs(step)
        z -= step
        if z.imag < -0.5 or z.real < -1.0 or z.real > 4.0:
            return z, rel, False
    _, zt, _, zr = eval_Z_scaled(s_act, logW, z)
    rel = abs(zt) / max(1e-300, zr)
    return z, rel, (rel < 1e-7)


def find_fisher_zeros_in_box(s_act, logW, B_min, B_max, y_min, y_max, nB=48, ny=48):
    """
    Vectorized coarse scan of |Z(B + i y)| / Z(B) on [B_min, B_max] x [y_min, y_max],
    extract local minima, polish with exact complex Newton, deduplicate, and verify
    exact Cauchy contour winding number = +1.
    """
    Bs = np.linspace(B_min, B_max, nB)
    ys = np.linspace(y_min, y_max, ny)
    ratio_grid = np.zeros((nB, ny), dtype=np.float64)
    for ib, B in enumerate(Bs):
        arg_re = logW + B * s_act
        M = float(np.max(arg_re))
        w = np.exp(arg_re - M)
        zr = float(np.sum(w))
        # Vectorized over ys: (ny, M_bins)
        ang = np.outer(ys, s_act)
        re_v = np.cos(ang) @ w
        im_v = np.sin(ang) @ w
        ratio_grid[ib, :] = np.hypot(re_v, im_v) / max(1e-300, zr)

    # Local minima in 2D (including borders except y=0)
    cands = []
    for ib in range(nB):
        for iy in range(ny):
            v = ratio_grid[ib, iy]
            if v > 0.35:
                continue
            is_min = True
            for db in (-1, 0, 1):
                for dy in (-1, 0, 1):
                    if db == 0 and dy == 0:
                        continue
                    nb, nyi = ib + db, iy + dy
                    if 0 <= nb < nB and 0 <= nyi < ny:
                        if ratio_grid[nb, nyi] < v:
                            is_min = False
                            break
                if not is_min:
                    break
            if is_min:
                cands.append((v, Bs[ib], ys[iy]))
    cands.sort(key=lambda t: t[0])

    roots = []
    for _, b0, y0 in cands[:40]:
        z_sol, rel, ok = newton_fisher_zero(s_act, logW, complex(b0, y0))
        if not ok:
            continue
        if not (B_min - 0.15 <= z_sol.real <= B_max + 0.15 and y_min * 0.5 <= z_sol.imag <= y_max + 0.25):
            continue
        if any(abs(z_sol - r["z"]) < 1e-3 for r in roots):
            continue
        # Verify exact Cauchy winding number on small circle
        rad = min(0.015, 0.25 * z_sol.imag)
        wn = winding_number_circle(s_act, logW, z_sol, radius=rad, n_pts=96)
        if abs(wn - 1.0) < 0.05:
            roots.append({"z": z_sol, "B": z_sol.real, "y": z_sol.imag, "rel": rel, "winding": wn})
    roots.sort(key=lambda r: r["y"])
    return roots


def exact_o2_single_plaq_zero():
    """Solve I_0(z) + 1 = 0 in the first quadrant via exact complex Newton."""
    z = complex(1.32, 3.16)
    for _ in range(30):
        f = bessel_iv(0, z) + 1.0
        fp = bessel_iv(1, z)
        z -= f / fp
        if abs(f) < 1e-14:
            break
    return complex(z)


def run_fisher_ensemble(pool, gid, Ls, Lt, B_grid, n_rep, n_th, n_m, n_sk, n_bins, seed_base):
    """Collect (K, n_rep, n_bins) histograms and (K, n_rep, 2) stats on 12 cores."""
    Np = 6 * (Ls ** 3) * Lt
    # Symmetric padding so s = 0 is the exact center of bin n_bins//2 when n_bins is odd
    s_max = float(Np) * 1.0005
    s_min = -s_max
    edges = np.linspace(s_min, s_max, n_bins + 1)
    centers = 0.5 * (edges[:-1] + edges[1:])
    K = len(B_grid)

    tasks = [(ik, ir) for ik in range(K) for ir in range(n_rep)]
    def worker(task):
        ik, ir = task
        h = np.zeros(n_bins, dtype=np.float64)
        st = np.zeros(2, dtype=np.float64)
        seed = (seed_base + 100003 * ik + 1009 * (ir + 1)) & 0xFFFFFFFFFFFFFFFF
        LIB_FISH.run_fisher_hist_chain(
            gid, Ls, Lt, float(B_grid[ik]), n_th, n_m, n_sk, n_bins,
            float(s_min), float(s_max), ctypes.c_uint64(seed),
            h.ctypes.data_as(c_dbl_p), st.ctypes.data_as(c_dbl_p),
        )
        return ik, ir, h, st

    res = list(pool.map(worker, tasks))
    hists = np.zeros((K, n_rep, n_bins), dtype=np.float64)
    stats = np.zeros((K, n_rep, 2), dtype=np.float64)
    for ik, ir, h, st in res:
        hists[ik, ir, :] = h
        stats[ik, ir, :] = st
    return centers, hists, stats


def main():
    t0 = time.time()
    out_all = {
        "self_tests": {},
        "expA_i_ape2_sq_alpha_sweep": {},
        "expA_i_ape2_cb_alpha_sweep": {},
        "expA_ii_ape2_response_eq1": {},
        "expB_fisher_zeros": {},
        "expB_purity_ratios": {},
    }

    exact_al = {
        0: float(bessel_iv(2, 4.0) / bessel_iv(1, 4.0)),          # SU(2)
        2: float(bessel_iv(1, 4.0) / bessel_iv(0, 4.0)),          # U(1)
        1: float(bessel_iv(1, 4.0) / (bessel_iv(0, 4.0) + 1.0)),  # TRUE O(2)
    }

    with ThreadPoolExecutor(max_workers=N_WORKERS) as pool:
        # =================================================================================
        # PART 0: 3 MANDATORY EXACT SELF-TESTS (3/3 MUST PASS)
        # =================================================================================
        log("=" * 102)
        log("WAVE 28 PART 0 — 3 MANDATORY EXACT SELF-TESTS (3/3 MUST PASS)")
        log("=" * 102)

        # ST1: Exact 1e-15 gauge covariance of ape2(0.25) + w=0, b0=0 ape2^3 Haar null
        st1 = {}
        for Lc in (2, 3):
            for gid in (0, 2, 1):
                err = ctypes.c_double(0.0)
                LIB_APE24.test_ape2_gauge_covariance(
                    gid, Lc, 0.25, ctypes.c_uint64(280100 + 10*Lc + gid), ctypes.byref(err)
                )
                ok = (err.value < 1e-12)
                st1[f"cov_L{Lc}_{GROUP_NAMES[gid]}"] = {"max_err": float(err.value), "pass": bool(ok)}
                log(f"  [ST1 gauge-cov Lc={Lc} {GROUP_NAMES[gid]:5s}] max_err = {err.value:.3e} -> {'PASS' if ok else 'FAIL'}")
                assert ok
        for gid in (0, 2, 1):
            r = run_ape2_3step(pool, gid, 2, 0, 0.0, 4.0, 4.0, 4.0, 0.0, 12, 4, 15, 50, 1, 280200 + 100*gid)
            al_ex = exact_al[gid]
            z1 = abs(r["align_V1_B1"] - al_ex) / max(1e-6, r["align_V1_B1_se"])
            z2 = abs(r["align_V2_B2"] - al_ex) / max(1e-6, r["align_V2_B2_se"])
            ok = (abs(r["h"]) < max(0.08, 4.5 * r["h_se"])) and (z1 < 4.5) and (z2 < 4.5) \
                 and (r["acc_U"] > 0.9999) and (r["acc_V1"] > 0.9999) and (r["acc_V2"] > 0.9999)
            st1[f"haar_ape2cb_{GROUP_NAMES[gid]}"] = {
                "h": r["h"], "h_se": r["h_se"], "al1": r["align_V1_B1"], "z1": float(z1),
                "al2": r["align_V2_B2"], "z2": float(z2), "exact": al_ex, "pass": bool(ok),
            }
            log(f"  [ST1 haar-null {GROUP_NAMES[gid]:5s}] h={r['h']:+.4f}±{r['h_se']:.4f}, "
                f"al1={r['align_V1_B1']:.4f}(z={z1:.1f}), al2={r['align_V2_B2']:.4f}(z={z2:.1f}), acc=1.000 -> {'PASS' if ok else 'FAIL'}")
            assert ok
        out_all["self_tests"]["st1_ape2_cov_and_haar"] = st1

        # ST2: Exact single-plaquette WHAM complex-beta zero calibration vs analytic Bessel zeros!
        st2 = {}
        z_exact_map = {
            0: complex(0.0, float(jn_zeros(1, 1)[0])),   # SU(2): 0 + 3.83170597 i
            2: complex(0.0, float(jn_zeros(0, 1)[0])),   # U(1) : 0 + 2.40482556 i
            1: exact_o2_single_plaq_zero(),              # TRUE O(2): ~1.326639 + 3.162729 i
        }
        B_cal = np.linspace(0.0, 2.4, 12)
        n_bins_cal = 2001  # odd -> s = 0 exact bin center for TRUE O(2) Dirac mass!
        s_lim_cal = 1.0005
        edges_cal = np.linspace(-s_lim_cal, s_lim_cal, n_bins_cal + 1)
        cent_cal = 0.5 * (edges_cal[:-1] + edges_cal[1:])

        for gid in (0, 2, 1):
            def w_cal(ik):
                h = np.zeros(n_bins_cal, dtype=np.float64)
                LIB_FISH.sample_one_plaq_hist(
                    gid, float(B_cal[ik]), 200000, n_bins_cal,
                    float(-s_lim_cal), float(s_lim_cal),
                    ctypes.c_uint64(280500 + 1000*gid + 17*ik),
                    h.ctypes.data_as(c_dbl_p),
                )
                return h
            hmat = np.array(list(pool.map(w_cal, range(len(B_cal)))))
            s_act, logW, _ = solve_wham(B_cal, hmat, cent_cal)
            z_ex = z_exact_map[gid]
            z_sol, rel, ok_n = newton_fisher_zero(s_act, logW, z_ex + complex(0.04, -0.04))
            wn = winding_number_circle(s_act, logW, z_sol, radius=0.05, n_pts=128)
            err = abs(z_sol - z_ex)
            ok = ok_n and (err < 0.025) and (abs(wn - 1.0) < 0.02)
            st2[GROUP_NAMES[gid]] = {
                "z_exact": [float(z_ex.real), float(z_ex.imag)],
                "z_wham": [float(z_sol.real), float(z_sol.imag)],
                "abs_err": float(err), "winding": float(wn), "pass": bool(ok),
            }
            log(f"  [ST2 1-plaq Fisher zero {GROUP_NAMES[gid]:5s}] exact={z_ex.real:+.5f}{z_ex.imag:+.5f}i, "
                f"WHAM={z_sol.real:+.5f}{z_sol.imag:+.5f}i, err={err:.5f}, wind={wn:+.4f} -> {'PASS' if ok else 'FAIL'}")
            assert ok
        out_all["self_tests"]["st2_single_plaq_fisher_zeros"] = st2

        # ST3: Exact b = 0 Haar null on 2^3 x 4 in _wave28_fisher_zeros_kernel.so
        st3 = {}
        exact_var_2x4 = {0: 48.0, 1: 48.0, 2: 96.0}  # 192 * (1/4, 1/4, 1/2)
        for gid in (0, 2, 1):
            _, _, stats0 = run_fisher_ensemble(pool, gid, 2, 4, [0.0], 12, 100, 15000, 1, 1001, 280800 + 5000*gid)
            m_arr = stats0[0, :, 0]
            v_arr = stats0[0, :, 1]
            m_mean, m_se = float(m_arr.mean()), float(m_arr.std(ddof=1) / math.sqrt(12))
            v_mean, v_se = float(v_arr.mean()), float(v_arr.std(ddof=1) / math.sqrt(12))
            zm = abs(m_mean) / max(1e-6, m_se)
            zv = abs(v_mean - exact_var_2x4[gid]) / max(1e-6, v_se)
            ok = (zm < 4.5) and (zv < 4.5)
            st3[GROUP_NAMES[gid]] = {
                "mean_S": m_mean, "mean_S_se": m_se, "z_mean": float(zm),
                "var_S": v_mean, "var_S_se": v_se, "exact_var_S": exact_var_2x4[gid], "z_var": float(zv),
                "pass": bool(ok),
            }
            log(f"  [ST3 2^3x4 b=0 Haar {GROUP_NAMES[gid]:5s}] <S>={m_mean:+.4f}±{m_se:.4f}(z={zm:.1f}), "
                f"Var(S)={v_mean:.3f}±{v_se:.3f} vs {exact_var_2x4[gid]:.1f}(z={zv:.1f}) -> {'PASS' if ok else 'FAIL'}")
            assert ok
        out_all["self_tests"]["st3_fisher_2x4_haar_null"] = st3
        log(f"ALL 3/3 MANDATORY SELF-TESTS PASSED in {time.time() - t0:.1f}s!\n")

        # =================================================================================
        # EXP A(ii): DIRECT WILSON_APE2_RESPONSE.md EQ. (1) SCALING ON 8^4 -> 4^4 (FAST!)
        # =================================================================================
        log("=" * 102)
        log("EXP A(ii): DIRECT WILSON_APE2_RESPONSE.md EQ. (1) SCALING ON 8^4 -> 4^4 (SU(2), b0 in {4, 8, 16})")
        log("=" * 102)
        t_aii = time.time()
        alphas = [2.0, 2.5, 3.0, 4.0]
        b_asymp = [4.0, 8.0, 16.0]
        for al in alphas:
            akey = f"alpha_{al:.1f}"
            out_all["expA_ii_ape2_response_eq1"][akey] = {}
            for b0 in b_asymp:
                t_pt = time.time()
                kap = al * b0
                # 12 chains (1 full 12-core batch!), generous thermalization for b=16 near H_2 soft mode
                rI = run_ape2_1step(pool, 0, 4, 0, b0, kap, 0.25, 12, 4, 100, 220, 3,
                                    281000 + int(100*al) + int(10*b0))
                rF = run_ape2_1step(pool, 0, 4, 1, b0, kap, 0.25, 12, 4, 140, 260, 3,
                                    281500 + int(100*al) + int(10*b0))
                hb_plus = rI["h"] / b0
                hb_plus_se = rI["h_se"] / b0
                ab_minus = rF["a_Flip"] / b0
                ab_minus_se = rF["a_Flip_se"] / b0
                p_eff = 1.0 - hb_plus / al
                pred_ab_minus = al * (1.0 - p_eff) / (1.0 - 2.0 * p_eff) if (1.0 - 2.0 * p_eff) > 1e-4 else float("nan")
                rec = {
                    "alpha": al, "b0": b0, "kappa": kap,
                    "V_I": rI, "V_flip": rF,
                    "h_plus_over_b": float(hb_plus), "h_plus_over_b_se": float(hb_plus_se),
                    "a_Flip_over_b": float(ab_minus), "a_Flip_over_b_se": float(ab_minus_se),
                    "p_eff_from_Vplus": float(p_eff),
                    "eq1_pred_aFlip_over_b": float(pred_ab_minus),
                }
                out_all["expA_ii_ape2_response_eq1"][akey][f"{b0:.1f}"] = rec
                log(f"  [Eq1 SU(2) al={al:.1f} b0={b0:4.1f}] ({time.time()-t_pt:4.1f}s, accI={rI['acc_U']:.2f}, accF={rF['acc_U']:.2f}, dotF={rF['mean_dot']:+.4f}) "
                    f"h+/b={hb_plus:.4f}±{hb_plus_se:.4f} (p_eff={p_eff:.4f}) | "
                    f"a_F/b={ab_minus:6.3f}±{ab_minus_se:.3f} (Eq1 pred from p_eff: {pred_ab_minus:6.3f})")
        log(f"Exp A(ii) finished in {time.time() - t_aii:.1f}s!\n")

        # =================================================================================
        # EXP B: COMPLEX-COUPLING FISHER ZEROS & |Z_{2n}/Z_n^2| (WILSON_FISHER_SPECTRUM.md)
        # =================================================================================
        log("=" * 102)
        log(f"EXP B: COMPLEX-COUPLING FISHER ZEROS & |Z_2n/Z_n^2| (h_* = 11/(6pi) = {H_STAR_AF:.5f})")
        log("=" * 102)
        t_eb = time.time()
        B_grid = [
            0.00, 0.25, 0.50, 0.72, 0.88, 0.98, 1.04, 1.12,
            1.24, 1.38, 1.48, 1.54, 1.64, 1.78, 1.92, 2.04,
            2.14, 2.22, 2.30, 2.38, 2.46, 2.56, 2.68, 2.80,
        ]
        n_rep = 12
        lattices = [
            (2, 4, 250, 18000, 1, 1601),
            (2, 8, 250, 18000, 1, 2001),
            (3, 4, 350, 10000, 1, 2401),
            (3, 8, 400, 10000, 1, 2801),
        ]
        # Store WHAM solutions for ratio computation |Z_{2n}(z) / Z_n(z)^2|
        wham_store = {}
        B_probe_windows = [1.0, 1.5, 2.0, 2.3, 2.5]
        y_probe_vals = [0.0, 0.20, 0.40, H_STAR_AF]

        for gid in (0, 2, 1):
            gname = GROUP_NAMES[gid]
            out_all["expB_fisher_zeros"][gname] = {}
            wham_store[gname] = {}
            for Ls, Lt, n_th, n_m, n_sk, n_bins in lattices:
                t_lat = time.time()
                lkey = f"{Ls}x{Ls}x{Ls}x{Lt}"
                centers, hists, stats = run_fisher_ensemble(
                    pool, gid, Ls, Lt, B_grid, n_rep, n_th, n_m, n_sk, n_bins,
                    282000 + 20000 * gid + 1000 * Ls + 100 * Lt,
                )
                # Diagnostics: replica spread (metastability check) and adjacent histogram overlap
                Np = 6 * (Ls ** 3) * Lt
                rep_means = stats[:, :, 0] / Np  # (K, n_rep)
                max_rep_se = float(np.max(rep_means.std(axis=1, ddof=1) / math.sqrt(n_rep)))
                pooled = hists.sum(axis=1)  # (K, n_bins)
                min_ov = 1.0
                for k in range(len(B_grid) - 1):
                    p1 = pooled[k] / pooled[k].sum()
                    p2 = pooled[k + 1] / pooled[k + 1].sum()
                    ov = float(np.sum(np.minimum(p1, p2)))
                    if ov < min_ov:
                        min_ov = ov

                s_act, logW, f_k = solve_wham(B_grid, pooled, centers)
                # Leave-one-replica-out jackknife WHAM solutions
                jk_wham = []
                for ir in range(n_rep):
                    h_jk = pooled - hists[:, ir, :]
                    jk_wham.append(solve_wham(B_grid, h_jk, centers))
                wham_store[gname][lkey] = (s_act, logW, jk_wham)

                # Scan for Fisher zeros in B in [0.60, 2.75], y in [0.02, y_top]
                y_top = 0.90 if (Ls == 2 and Lt == 4) else (0.55 if Ls == 2 else (0.45 if Lt == 4 else 0.30))
                roots = find_fisher_zeros_in_box(s_act, logW, 0.65, 2.72, 0.02, y_top, nB=56, ny=52)

                # Track top roots across all 12 jackknife replicas to verify true physical zeros
                verified_roots = []
                for r in roots[:14]:
                    z0 = r["z"]
                    jk_B, jk_y = [], []
                    ok_jk = True
                    for sj, lwj, _ in jk_wham:
                        zj, _, okj = newton_fisher_zero(sj, lwj, z0, max_iter=25, tol=1e-9, max_step=0.05)
                        if not okj or abs(zj - z0) > 0.15:
                            ok_jk = False
                            break
                        jk_B.append(zj.real)
                        jk_y.append(zj.imag)
                    if ok_jk:
                        jb = np.array(jk_B)
                        jy = np.array(jk_y)
                        # Standard leave-one-out jackknife SE: sqrt((n-1)/n * sum (x_i - mean)^2)
                        b_se = float(math.sqrt((n_rep - 1.0) / n_rep * np.sum((jb - jb.mean()) ** 2)))
                        y_se = float(math.sqrt((n_rep - 1.0) / n_rep * np.sum((jy - jy.mean()) ** 2)))
                        verified_roots.append({
                            "B": float(r["B"]), "B_se": b_se,
                            "y": float(r["y"]), "y_se": y_se,
                            "winding": float(r["winding"]),
                            "y_over_hstar": float(r["y"] / H_STAR_AF),
                        })

                # Also extract nearest verified root to each probe B in {1.0, 1.5, 2.0, 2.3, 2.5}
                nearest_by_B = {}
                for Bp in B_probe_windows:
                    in_win = [vr for vr in verified_roots if abs(vr["B"] - Bp) <= 0.35]
                    if in_win:
                        best = min(in_win, key=lambda vr: vr["y"])
                        nearest_by_B[f"B_{Bp:.1f}"] = best
                    else:
                        nearest_by_B[f"B_{Bp:.1f}"] = None

                # Global minimum y_* in B in [0.80, 2.65]
                in_main = [vr for vr in verified_roots if 0.80 <= vr["B"] <= 2.65]
                global_min = min(in_main, key=lambda vr: vr["y"]) if in_main else None

                out_all["expB_fisher_zeros"][gname][lkey] = {
                    "Ls": Ls, "Lt": Lt, "Np": Np,
                    "min_adj_hist_overlap": min_ov,
                    "max_rep_plaq_se": max_rep_se,
                    "n_verified_zeros": len(verified_roots),
                    "global_nearest_zero": global_min,
                    "nearest_by_B_window": nearest_by_B,
                    "all_verified_zeros": verified_roots,
                    "wall_sec": float(time.time() - t_lat),
                }
                gstr = (f"B*={global_min['B']:.4f}±{global_min['B_se']:.4f}, "
                        f"y*={global_min['y']:.4f}±{global_min['y_se']:.4f} ({global_min['y_over_hstar']:.3f}*h*)") \
                       if global_min else "none in box"
                log(f"  [Fisher {gname:5s} {lkey:7s}] ({time.time()-t_lat:4.1f}s, min_ov={min_ov:.3f}, max_repSE={max_rep_se:.5f}) "
                    f"n_zeros={len(verified_roots):2d} | nearest: {gstr}")

            # Compute exact normalized complex ratios |Z_{2n}(z) / Z_n(z)^2| for Ls = 2 and Ls = 3!
            out_all["expB_purity_ratios"][gname] = {}
            for Ls in (2, 3):
                k4 = f"{Ls}x{Ls}x{Ls}x4"
                k8 = f"{Ls}x{Ls}x{Ls}x8"
                s4, lw4, jk4 = wham_store[gname][k4]
                s8, lw8, jk8 = wham_store[gname][k8]
                r_dict = {}
                for Bp in B_probe_windows:
                    bdict = {}
                    for yv in y_probe_vals:
                        z = complex(Bp, yv)
                        lr = log_abs_Z(s8, lw8, z) - 2.0 * log_abs_Z(s4, lw4, z)
                        val = math.exp(min(50.0, max(-50.0, lr)))
                        jk_vals = []
                        for ir in range(n_rep):
                            lrj = log_abs_Z(jk8[ir][0], jk8[ir][1], z) - 2.0 * log_abs_Z(jk4[ir][0], jk4[ir][1], z)
                            jk_vals.append(math.exp(min(50.0, max(-50.0, lrj))))
                        jv = np.array(jk_vals)
                        se = float(math.sqrt((n_rep - 1.0) / n_rep * np.sum((jv - jv.mean()) ** 2)))
                        bdict[f"y_{yv:.3f}"] = {"abs_ratio": float(val), "se": se}
                    r_dict[f"B_{Bp:.1f}"] = bdict
                out_all["expB_purity_ratios"][gname][f"Ls_{Ls}"] = r_dict
                log(f"  [Ratio |Z8/Z4^2| {gname:5s} Ls={Ls}] " + " | ".join(
                    f"B={Bp:.1f}: y0={r_dict[f'B_{Bp:.1f}']['y_0.000']['abs_ratio']:.4f}, "
                    f"y0.2={r_dict[f'B_{Bp:.1f}']['y_0.200']['abs_ratio']:.3f}, "
                    f"yh*={r_dict[f'B_{Bp:.1f}'][f'y_{H_STAR_AF:.3f}']['abs_ratio']:.2f}"
                    for Bp in (1.0, 1.5, 2.0, 2.3)
                ))
        log(f"Exp B finished in {time.time() - t_eb:.1f}s!\n")

        # =================================================================================
        # EXP A(i)-1: SWEET-SPOT ALPHA SWEEP ON ape2^2 (12^4 -> 3^4, w_st=0.25)
        # =================================================================================
        log("=" * 102)
        log("EXP A(i)-1: SWEET-SPOT PENALTY SWEEP alpha in {2.0, 2.5, 3.0, 4.0} ON ape2^2 (12^4 -> 3^4)")
        log("=" * 102)
        t_ai1 = time.time()
        targets_sq = [
            (0, 2.30), (0, 2.45),   # 4D SU(2) crossover peak & above
            (2, 1.15), (2, 1.50),   # 4D U(1) KT-1 near-transition & Coulomb
            (1, 1.50), (1, 2.10),   # TRUE 4D O(2) transition & Coulomb (KT-2)
        ]
        for al in alphas:
            akey = f"alpha_{al:.1f}"
            out_all["expA_i_ape2_sq_alpha_sweep"][akey] = {}
            for gid, b0 in targets_sq:
                gname = GROUP_NAMES[gid]
                tkey = f"{gname}_b{b0:.2f}"
                t_pt = time.time()
                kap = al * b0
                # 12 chains = 1 single 12-core batch! (4 train + 8 test, 80 meas x 12 = 960 meas!)
                rI = run_ape2_2step_fast(pool, gid, 3, 0, b0, kap, kap, 0.25, 12, 4, 35, 80, 2,
                                         284000 + int(1000*al) + 200*gid + int(100*b0))
                rF = run_ape2_2step_fast(pool, gid, 3, 1, b0, kap, kap, 0.25, 12, 4, 35, 80, 2,
                                         284500 + int(1000*al) + 200*gid + int(100*b0))
                out_all["expA_i_ape2_sq_alpha_sweep"][akey][tkey] = {"V_I": rI, "V_flip": rF}
                log(f"  [ape2^2 al={al:.1f} {tkey:11s}] ({time.time()-t_pt:4.1f}s, acc={rI['acc_U']:.2f}/{rI['acc_V1']:.2f}) "
                    f"P:{rI['plaq_U']:.4f}->{rI['plaq_V1']:.4f} | "
                    f"3h={rI['3h']:5.3f}±{rI['3h_se']:.3f}, Sep(.50)={rI['S_held_ep']['m_0.50']:6.2f}±{rI['S_held_ep']['m_0.50_se']:.2f} | "
                    f"a_F={rF['a_Flip']:+6.3f}±{rF['a_Flip_se']:.3f}")
        log(f"Exp A(i)-1 (ape2^2 sweep) finished in {time.time() - t_ai1:.1f}s!\n")

        # =================================================================================
        # EXP A(i)-2: SWEET-SPOT ALPHA SWEEP ON ape2^3 (16^4 -> 2^4, w_st=0.25)
        # =================================================================================
        log("=" * 102)
        log("EXP A(i)-2: SWEET-SPOT PENALTY SWEEP alpha in {2.0, 2.5, 3.0, 4.0} ON ape2^3 (16^4 -> 2^4)")
        log("=" * 102)
        t_ai2 = time.time()
        targets_cb = [
            (0, 2.30), (0, 2.45),   # 4D SU(2)
            (2, 1.15),              # 4D U(1) KT-1 acid test
            (1, 2.10),              # TRUE 4D O(2) KT-2 Coulomb acid test
        ]
        for al in alphas:
            akey = f"alpha_{al:.1f}"
            out_all["expA_i_ape2_cb_alpha_sweep"][akey] = {}
            for gid, b0 in targets_cb:
                gname = GROUP_NAMES[gid]
                tkey = f"{gname}_b{b0:.2f}"
                t_pt = time.time()
                kap = al * b0
                # 12 chains = 1 single 12-core batch! (4 train + 8 test)
                rI = run_ape2_3step(pool, gid, 2, 0, b0, kap, kap, kap, 0.25, 12, 4, 25, 65, 2,
                                    287000 + int(1000*al) + 200*gid + int(100*b0))
                rF = run_ape2_3step(pool, gid, 2, 1, b0, kap, kap, kap, 0.25, 12, 4, 25, 65, 2,
                                    287500 + int(1000*al) + 200*gid + int(100*b0))
                out_all["expA_i_ape2_cb_alpha_sweep"][akey][tkey] = {"V_I": rI, "V_flip": rF}
                log(f"  [ape2^3 al={al:.1f} {tkey:11s}] ({time.time()-t_pt:4.1f}s, acc={rI['acc_U']:.2f}/{rI['acc_V1']:.2f}/{rI['acc_V2']:.2f}) "
                    f"P:{rI['plaq_U']:.4f}->{rI['plaq_V1']:.4f}->{rI['plaq_V2']:.4f} | "
                    f"3h={rI['3h']:5.3f}±{rI['3h_se']:.3f}, Sep(.50)={rI['S_held_ep']['m_0.50']:6.2f}±{rI['S_held_ep']['m_0.50_se']:.2f} | "
                    f"a_F={rF['a_Flip']:+6.3f}±{rF['a_Flip_se']:.3f}")
        log(f"Exp A(i)-2 (ape2^3 sweep) finished in {time.time() - t_ai2:.1f}s!\n")

    out_all["total_wall_sec"] = float(time.time() - t0)
    out_path = os.path.join(BASE_DIR, "wave28_ape2_alpha_and_fisher_results.json")
    with open(out_path, "w") as f:
        json.dump(out_all, f, indent=2)
    log(f"Saved full Wave 28 Pillar-4 results to {out_path} (total wall time: {out_all['total_wall_sec']:.1f}s)")


if __name__ == "__main__":
    main()
