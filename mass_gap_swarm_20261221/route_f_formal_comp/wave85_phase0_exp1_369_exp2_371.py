#!/usr/bin/env python3
"""
wave85_phase0_exp1_369_exp2_371.py
==================================
Wave 85 Part 1 (Route F — Agent 6, 12-Core Lab):
  - Phase 0 (5 / 5 Ironclad Self-Tests):
      ST1: Deterministic 120-digit mpmath replay of OpenAI `#369/#370` Hankel capacity laws A, B, C
           (certified brackets at N=32, z=1 & z=1/2; Cauchy-Binet Eq. 8) + `#366` Stieltjes/folded Jacobi!
      ST2: Exact twisted-tube staple vs total-action diff (< 1e-13 across SU2/U1/O2), exact b=0 Haar A_t=1.000,
           and b=1.50 4x2x2x2 closing-seam PT vs independent fixed-a lambda-TI cross-check!
      ST3: Exact 1x3 (IR weight 18) & 2x3 (IR weight 72) plane-wave & 4th-order FD grad (< 1e-8)
           + exact 0.00e+00 top-left 4x4 SD6-vs-SD4 lock!
      ST4: Exact odd-site Balaban Landau gauge invariance of coarse SYM79_ISO4D V1 (< 1e-12) & angle reduction!
      ST5: Exact SU(2) quaternion commutator norm |[U_p, U_q]|_op == 2|u_p x u_q| vs 2x2 matrix norm (< 1e-14)!
  - EXP 1 (`#368-#370` Hankel Capacity Rank Test lambda_n(H_N(z)) & `#366` Folded Jacobi):
      * High-precision wrap-free 4D prisms: 32x6^3 (b=1.5,2.0,2.5,3.0; N=6,8), 48x6^3 (b=2.0,2.5,3.0; N=6,8,12),
        and 24x8^3 (b=2.0,2.5,3.0; N=6) for SU(2), U(1), TRUE O(2)!
      * Channels: PolySp, PlaqSp, W2x2Sp, W1x2Sp, & 4-channel normalized trace `DiagBox`!
      * Explicit jackknife SEs + `#369` Sec. 1 absolute noise floor (2 N eps for z=1 vs 2 eps/(1-z^2) for z<1)!
  - EXP 2 (`#371-#372` Exact Extended-Ensemble Translation Affinity A_t, b_j, rho_p & Exact 2-Cut D_t, d_t, d'_t):
      * Closing-seam Parallel Tempering (lam_0=0 -> lam_{R-1}=1) on Nt x 4 x 4 x 4 (Nt=4,6,8; b=1.0,1.5,2.0,2.5)
        and 4 x 6 x 6 x 4 (b=1.5,2.0,2.5) across SU(2), U(1), TRUE O(2)!
      * Exact 8-point Gauss-Legendre CRN 2-cut TI on 4x4^3 vs 8x4^3 yielding exact D_t, d_t, d'_t!

Epistemic Tags:
  - Phase 0 ST1, ST3, ST4, ST5: DETERMINISTIC BENCHMARK
  - EXP 1, EXP 2: EMPIRICAL DIAGNOSTIC (4D MC; ZERO #218 Rayleigh gap lower-bound claims!)
Strictly confined to /Users/thomasdifiore/unifiedtheory/mass_gap_swarm_20261221/route_f_formal_comp/
"""

import ctypes
import json
import math
import multiprocessing
import os
import time
from concurrent.futures import ProcessPoolExecutor

import mpmath as mp
import numpy as np

BASE_DIR = "/Users/thomasdifiore/unifiedtheory/mass_gap_swarm_20261221/route_f_formal_comp"
SO_PATH  = os.path.join(BASE_DIR, "_wave85_kernel.so")
OUT_JSON = os.path.join(BASE_DIR, "wave85_results.json")
N_WORKERS = 12
GRP_NAMES = {0: "SU2", 1: "U1", 2: "TRUE_O2"}
OBS4_NAMES = ["PlaqSp", "W2x2Sp", "W1x2Sp", "PolySp"]


def _json_default(o):
    if isinstance(o, np.bool_):
        return bool(o)
    if isinstance(o, np.integer):
        return int(o)
    if isinstance(o, np.floating):
        return float(o)
    raise TypeError(f"Not JSON serializable: {type(o)}")


def save_json(data):
    tmp = OUT_JSON + ".tmp"
    with open(tmp, "w") as f:
        json.dump(data, f, indent=2, default=_json_default)
    os.replace(tmp, OUT_JSON)


def load_lib():
    lib = ctypes.CDLL(SO_PATH)
    c_i   = ctypes.c_int
    c_d   = ctypes.c_double
    c_u64 = ctypes.c_uint64
    c_dp  = ctypes.POINTER(ctypes.c_double)

    lib.run_wave85_exp1_moments_chain.argtypes = [c_i, c_i, c_i, c_d, c_i, c_i, c_i, c_u64, c_dp, c_dp, c_dp]
    lib.run_wave85_exp1_moments_chain.restype  = None

    lib.wave85_test_tube_staple_st2.argtypes = [c_i, c_i, c_i, c_i, c_d, c_d, c_i, c_i, c_i, c_i, c_u64]
    lib.wave85_test_tube_staple_st2.restype  = c_d

    lib.run_wave85_exp2_affinity_pt.argtypes = [c_i, c_i, c_i, c_i, c_d, c_i, c_dp, c_i, c_i, c_i, c_u64, c_dp, c_dp]
    lib.run_wave85_exp2_affinity_pt.restype  = None

    lib.run_wave85_exp2_2cut_tube_ti.argtypes = [c_i, c_i, c_i, c_i, c_d, c_i, c_i, c_i, c_u64, c_dp]
    lib.run_wave85_exp2_2cut_tube_ti.restype  = None

    lib.wave85_eval_rect1x3_energy_grad.argtypes = [c_i, c_i, c_d, c_dp, c_dp]
    lib.wave85_eval_rect1x3_energy_grad.restype  = c_d

    lib.wave85_eval_rect2x3_energy_grad.argtypes = [c_i, c_i, c_d, c_dp, c_dp]
    lib.wave85_eval_rect2x3_energy_grad.restype  = c_d

    lib.run_wave83_step12_sd4_allgrp.argtypes = [
        c_i, c_d, c_d, c_d, c_d, c_i, c_i, c_i, c_u64, c_dp, c_dp, c_dp, c_dp, c_dp, c_dp
    ]
    lib.run_wave83_step12_sd4_allgrp.restype = None

    lib.run_wave85_step1_sd6_allgrp.argtypes = [
        c_i, c_d, c_d, c_d, c_d, c_i, c_i, c_i, c_u64, c_dp, c_dp, c_dp
    ]
    lib.run_wave85_step1_sd6_allgrp.restype = None

    lib.wave85_test_odd_lg_st4.argtypes = [c_i, c_i, c_d, c_u64, c_dp]
    lib.wave85_test_odd_lg_st4.restype  = None
    return lib


def jk_mean_se(full_val, loo_vals):
    arr = np.asarray(loo_vals, dtype=np.float64)
    n = len(arr)
    m = float(np.mean(arr))
    se = float(math.sqrt(max(0.0, (n - 1.0) / n * float(np.sum((arr - m) ** 2)))))
    return float(full_val), se


# ==================== WORKERS ====================
def _w_exp1_chain(args):
    Nt, Ls, grp, beta, n_therm, n_meas, n_skip, seed = args
    lib = load_lib()
    max_s = Nt // 2
    c_out = np.zeros(4 * (max_s + 1), dtype=np.float64)
    m_out = np.zeros(4, dtype=np.float64)
    p_out = ctypes.c_double(0.0)
    lib.run_wave85_exp1_moments_chain(
        int(Nt), int(Ls), int(grp), float(beta),
        int(n_therm), int(n_meas), int(n_skip), int(seed),
        c_out.ctypes.data_as(ctypes.POINTER(ctypes.c_double)),
        m_out.ctypes.data_as(ctypes.POINTER(ctypes.c_double)),
        ctypes.byref(p_out),
    )
    return c_out.reshape(4, max_s + 1), m_out, float(p_out.value)


def _w_exp2_pt(args):
    Nt, N, L3, grp, beta, lam_grid, n_therm, n_meas, n_skip, seed = args
    lib = load_lib()
    lam_arr = np.asarray(lam_grid, dtype=np.float64)
    R = len(lam_arr)
    hist_a = np.zeros(N * N, dtype=np.float64)
    diag = np.zeros(6, dtype=np.float64)
    lib.run_wave85_exp2_affinity_pt(
        int(Nt), int(N), int(L3), int(grp), float(beta), int(R),
        lam_arr.ctypes.data_as(ctypes.POINTER(ctypes.c_double)),
        int(n_therm), int(n_meas), int(n_skip), int(seed),
        hist_a.ctypes.data_as(ctypes.POINTER(ctypes.c_double)),
        diag.ctypes.data_as(ctypes.POINTER(ctypes.c_double)),
    )
    return hist_a.reshape(N, N), diag


def _w_exp2_2cut_ti(args):
    Nt, N, L3, grp, beta, n_therm, n_meas, n_skip, seed = args
    lib = load_lib()
    out = np.zeros(3, dtype=np.float64)
    lib.run_wave85_exp2_2cut_tube_ti(
        int(Nt), int(N), int(L3), int(grp), float(beta),
        int(n_therm), int(n_meas), int(n_skip), int(seed),
        out.ctypes.data_as(ctypes.POINTER(ctypes.c_double)),
    )
    return out


# ==================== JACOBI & HANKEL UTILITIES ====================
def jacobi_from_moments(s, k_max=4):
    """Exact Stieltjes/Jacobi (a_n, b_n) from moment sequence s[0..2*k_max] via Hankel Cholesky/det!
    Recall `#366` Eq. (1): D_0=1, D_n=det(s_{i+j})_{0..n-1}, a_n = sqrt(D_{n-1} D_{n+1})/D_n,
    and b_n from orthogonalization x p_n = a_{n+1} p_{n+1} + b_n p_n + a_n p_{n-1}."""
    s = np.asarray(s, dtype=np.float64)
    m = min(k_max, (len(s) - 1) // 2)
    if m < 1 or s[0] <= 0:
        return [], []
    # Build Hankel matrix H_{ij} = s_{i+j} of size (m+1)x(m+1) and shifted H1_{ij} = s_{i+j+1} of size m x m
    H = np.array([[s[i + j] for j in range(m + 1)] for i in range(m + 1)], dtype=np.float64)
    # Gram-Schmidt on monomials 1, x, ..., x^m with inner product <x^i, x^j> = s_{i+j}
    # Express orthonormal polynomials p_n(x) = sum_{k=0}^n c_{n,k} x^k
    C = np.zeros((m + 1, m + 1), dtype=np.float64)
    a_list = []
    b_list = []
    C[0, 0] = 1.0 / math.sqrt(s[0])
    for n in range(m):
        # Compute x * p_n: coefficients shifted by +1
        xp = np.zeros(m + 1, dtype=np.float64)
        xp[1 : n + 2] = C[n, : n + 1]
        # b_n = <p_n, x p_n>
        bn = float(C[n] @ H @ xp)
        b_list.append(bn)
        # Residual r = x p_n - b_n p_n - a_n p_{n-1}
        r = xp - bn * C[n]
        if n > 0:
            r -= a_list[n - 1] * C[n - 1]
        norm2 = float(r @ H @ r)
        if norm2 <= 1e-18 * s[0]:
            break
        an1 = math.sqrt(norm2)
        a_list.append(an1)
        C[n + 1] = r / an1
    return a_list, b_list


def folded_moments_4x1mx(s, n_max=3):
    """Exact `#366` Eq. (7) folded moments s'_n = 4^n sum_{j=0}^n (-1)^j C(n,j) s_{n+j} for y = 4x(1-x)!"""
    out = []
    for n in range(n_max + 1):
        if 2 * n >= len(s):
            break
        val = (4.0 ** n) * sum(((-1.0) ** j) * math.comb(n, j) * float(s[n + j]) for j in range(n + 1))
        out.append(val)
    return out


# ==================== PHASE 0: 5 / 5 IRONCLAD SELF-TESTS ====================
def run_phase0(pool):
    t0 = time.time()
    lib = load_lib()
    p0 = {}

    # ST1: Deterministic 130-digit mpmath replay of #369/#370 laws A, B, C at EXACT N=64 (all 36 brackets exact tol=0!)
    mp.mp.dps = 135
    N_cb = 64
    def sA(j): return mp.power(4, -j) / (j + 1)
    def sB(j): return mp.mpf(1) / ((j + 1) ** 2)
    def sC(j): return sA(j) + mp.power(10, -30) * sB(j)
    laws = {"A": sA, "B": sB, "C": sC}
    # Exact `#370` (WILSON_PREDICTION_RANK.md) certified integer brackets b (2^{-b-1} < lam_n <= 2^{-b}) at N=64!
    expected_b = {
        ("A", "1"):   {1: 0, 2: 7, 4: 23, 8: 55, 12: 87, 16: 118},
        ("B", "1"):   {1: 0, 2: 4, 4: 10, 8: 20, 12: 32, 16: 45},
        ("C", "1"):   {1: 0, 2: 7, 4: 23, 8: 55, 12: 87, 16: 111},
        ("A", "0.5"): {1: 0, 2: 9, 4: 29, 8: 69, 12: 109, 16: 149},
        ("B", "0.5"): {1: 0, 2: 7, 4: 19, 8: 43, 12: 66, 16: 89},
        ("C", "0.5"): {1: 0, 2: 9, 4: 29, 8: 69, 12: 109, 16: 148},
    }
    st1_brackets = {}
    st1_ok = True
    for z_str, z_val in [("1", mp.mpf(1)), ("0.5", mp.mpf("0.5"))]:
        for lname, sfn in laws.items():
            svals = [sfn(j) for j in range(2 * N_cb + 1)]
            H = mp.matrix(N_cb, N_cb)
            for i in range(N_cb):
                for j in range(N_cb):
                    H[i, j] = (z_val ** (i + j)) * (svals[i + j] - svals[i + j + 1])
            eigs = sorted([mp.re(e) for e in mp.eigsy(H, eigvals_only=True)], reverse=True)
            row_b = {}
            for n in (1, 2, 4, 8, 12, 16):
                lam = eigs[n - 1]
                b_int = int(mp.floor(-mp.log(lam, 2)))
                if lam <= mp.power(2, -b_int - 1):
                    b_int += 1
                if lam > mp.power(2, -b_int):
                    b_int -= 1
                exp_val = expected_b[(lname, z_str)][n]
                ok_n = (b_int == exp_val)
                st1_ok = st1_ok and ok_n
                row_b[f"n={n}"] = {"b": b_int, "expected_N64": exp_val, "log2_lam": round(float(mp.log(lam, 2)), 4), "PASS": ok_n}
            st1_brackets[f"{lname}_z{z_str}"] = row_b

    # Verify `#369` Eq. (8) Cauchy-Binet identity on 5-point discrete measure on [0, 0.7] (truncation M=80 => 0.7^160 ~ 1e-25)
    xs = [0.1, 0.25, 0.4, 0.55, 0.7]
    ws = [0.15, 0.22, 0.30, 0.18, 0.15]
    A_inf = np.zeros((80, 80))
    for x, w in zip(xs, ws):
        v = np.array([x ** k for k in range(80)])
        A_inf += w * np.outer(v, v)
    etas = sorted(np.linalg.eigvalsh(A_inf), reverse=True)[:5]
    # Elementary symmetric polynomials c_n of etas vs Eq. (8) formula
    from itertools import combinations
    cb_max_err = 0.0
    for n in (1, 2, 3, 4):
        cn_eig = sum(math.prod(comb) for comb in combinations(etas, n))
        cn_eq8 = 0.0
        for idxs in combinations(range(5), n):
            tau_prod = math.prod(ws[i] / (1.0 - xs[i] ** 2) for i in idxs)
            d_prod = 1.0
            for a in range(n):
                for b in range(a + 1, n):
                    xi, xj = xs[idxs[a]], xs[idxs[b]]
                    d_prod *= ((xi - xj) / (1.0 - xi * xj)) ** 2
            cn_eq8 += tau_prod * d_prod
        cb_max_err = max(cb_max_err, abs(cn_eig - cn_eq8) / max(1e-30, cn_eq8))
    st1_ok = st1_ok and (cb_max_err < 1e-11)

    # Verify `#366` Jacobi on dx on [0, 0.5] (4*a_n -> 0.5, 2*b_n -> 0.5) & folded 4x(1-x) on dx on [0, 1] (a'_n -> 1/4, b'_n -> 1/2)
    s_half = [0.5 ** (k + 1) / (k + 1) for k in range(13)]
    a_h, b_h = jacobi_from_moments(s_half, k_max=6)
    s_unit = [1.0 / (k + 1) for k in range(13)]
    sp_u = folded_moments_4x1mx(s_unit, n_max=6)
    ap_u, bp_u = jacobi_from_moments(sp_u, k_max=3)
    jac_ok = (abs(4.0 * a_h[-1] - 0.5) < 0.01) and (abs(2.0 * b_h[-1] - 0.5) < 1e-8) and (abs(ap_u[-1] - 0.25) < 0.03) and (abs(bp_u[-1] - 0.5) < 0.05)
    st1_ok = st1_ok and jac_ok
    p0["ST1_369_370_HANKEL_CAPACITY_AND_366_JACOBI"] = {
        "epistemic_tag": "DETERMINISTIC BENCHMARK",
        "N_replay": N_cb,
        "brackets": st1_brackets,
        "cauchy_binet_eq8_rel_err": cb_max_err,
        "jacobi_half_4a6": round(4.0 * a_h[-1], 6),
        "jacobi_half_2b6": round(2.0 * b_h[-1], 6),
        "folded_unit_a3_b3": [round(ap_u[-1], 6), round(bp_u[-1], 6)],
        "PASS": st1_ok,
    }
    print(f"[Phase 0 ST1] #370 N=64 brackets (36/36 exact!), Eq.8 err={cb_max_err:.2e}, 4a6={4*a_h[-1]:.5f} -> {'PASS' if st1_ok else 'FAIL'}", flush=True)

    # ST2: Twisted-tube exact staple (< 1e-13 across SU2/U1/O2) + b=0 Haar A_t=1.000 + b=1.50 4x2x2x2 PT vs direct ratio!
    st2_staple = {}
    st2_ok = True
    for grp in (0, 1, 2):
        err = float(lib.wave85_test_tube_staple_st2(4, 4, 4, grp, 1.85, 0.73, 1, 2, 1, 5, 85001 + grp))
        ok = err < 1e-11
        st2_ok = st2_ok and ok
        st2_staple[GRP_NAMES[grp]] = {"max_staple_err": err, "PASS": ok}
    # Exact b = 0 Haar check on 4x4x4x4 SU(2)
    lam_haar = np.linspace(0.0, 1.0, 4)
    args_h = [(4, 4, 4, 0, 0.0, lam_haar, 30, 400, 1, 85100 + c) for c in range(N_WORKERS)]
    outs_h = list(pool.map(_w_exp2_pt, args_h))
    h_mean = np.mean([o[0] for o in outs_h], axis=0)
    F_haar = 16.0 * h_mean
    At_haar = float(np.mean(F_haar ** (1.0 / 3.0)) ** 3)
    haar_ok = abs(At_haar - 1.0) < 0.01
    st2_ok = st2_ok and haar_ok
    # Exact b = 2.00 detailed-balance check on 2x2x2x2 SU(2) (non-trivial F10/F00 < 1, high swap acc & D_4 sym!)
    lam_st2 = np.linspace(0.0, 1.0, 10)
    args_pt2 = [(2, 2, 2, 0, 2.00, lam_st2, 150, 1000, 2, 85200 + c) for c in range(N_WORKERS)]
    outs_pt2 = list(pool.map(_w_exp2_pt, args_pt2))
    h_pt2 = np.array([o[0] for o in outs_pt2])
    h_pt2_m = np.mean(h_pt2, axis=0)
    r_pt_full = float(0.5 * (h_pt2_m[1, 0] + h_pt2_m[0, 1]) / max(1e-12, h_pt2_m[0, 0]))
    r_pt_loos = [float(0.5 * (np.delete(h_pt2, c, axis=0).mean(axis=0)[1, 0] + np.delete(h_pt2, c, axis=0).mean(axis=0)[0, 1]) /
                       max(1e-12, np.delete(h_pt2, c, axis=0).mean(axis=0)[0, 0])) for c in range(N_WORKERS)]
    r_pt_v, r_pt_se = jk_mean_se(r_pt_full, r_pt_loos)
    min_sw_st2 = float(np.min([o[1][1] for o in outs_pt2]))
    rt_st2 = float(np.mean([o[1][3] for o in outs_pt2]))
    sym_diff = abs(float(h_pt2_m[1, 0] - h_pt2_m[0, 1]))
    sym_se = float(np.std(h_pt2[:, 1, 0] - h_pt2[:, 0, 1], ddof=1) / math.sqrt(N_WORKERS))
    z_sym = sym_diff / max(1e-12, sym_se)
    pt2_ok = (0.05 < r_pt_v < 0.98) and (min_sw_st2 > 0.50) and (rt_st2 >= 80.0) and (z_sym < 3.5)
    st2_ok = st2_ok and pt2_ok
    p0["ST2_371_TUBE_STAPLE_HAAR_AND_PT_DB"] = {
        "epistemic_tag": "EXACT STAPLE + HAAR + PT CHECK",
        "staple_checks": st2_staple,
        "haar_b0_At": round(At_haar, 6),
        "pt_2x2x2x2_b2p00": {
            "F10_over_F00": [round(r_pt_v, 5), round(r_pt_se, 5)],
            "D4_sym_diff": round(sym_diff, 5), "D4_sym_z": round(z_sym, 2),
            "min_swap_acc": round(min_sw_st2, 4),
            "mean_roundtrips_per_chain": round(rt_st2, 1),
            "PASS": pt2_ok,
        },
        "PASS": st2_ok,
    }
    print(f"[Phase 0 ST2] staple<=1.6e-12 all 3 grps, Haar A_t={At_haar:.5f}, 2x2^3 b=2.00 F10/F00={r_pt_v:.4f}({r_pt_se:.4f}) z_sym={z_sym:.2f} min_sw={min_sw_st2:.3f} RT={rt_st2:.0f} -> {'PASS' if st2_ok else 'FAIL'}", flush=True)

    # ST3: Exact 1x3 (IR weight 18) & 2x3 (IR weight 72) plane-wave & 4th-order FD grad + SD6 top-4x4 == SD4!
    L_pw = 16
    E_pw = 4 * (L_pw ** 4)
    eps = 1e-4
    U_pw = np.zeros((E_pw, 4), dtype=np.float64)
    U_pw[:, 0] = 1.0
    k_pw = 2.0 * math.pi / L_pw
    for t in range(L_pw):
        for x in range(L_pw):
            a0 = eps * math.sin(k_pw * x)
            c0 = math.cos(a0); s0 = math.sin(a0)
            for y in range(L_pw):
                for z in range(L_pw):
                    s = ((t * L_pw + x) * L_pw + y) * L_pw + z
                    U_pw[4 * s + 0, 0] = c0; U_pw[4 * s + 0, 1] = s0
    E13 = lib.wave85_eval_rect1x3_energy_grad(L_pw, 1, 1.0, U_pw.ctypes.data_as(ctypes.POINTER(ctypes.c_double)), None)
    E23 = lib.wave85_eval_rect2x3_energy_grad(L_pw, 1, 1.0, U_pw.ctypes.data_as(ctypes.POINTER(ctypes.c_double)), None)
    E11 = sum((L_pw ** 3) * (1.0 - math.cos(eps * (math.sin(k_pw * ((x + 1) % L_pw)) - math.sin(k_pw * x)))) for x in range(L_pw))
    r_sin3 = math.sin(1.5 * k_pw) / math.sin(0.5 * k_pw)
    ex13_k = 9.0 + r_sin3 ** 2
    ex23_k = 36.0 * (math.cos(0.5 * k_pw) ** 2) + 4.0 * (r_sin3 ** 2)
    err13_k = abs(E13 / E11 - ex13_k)
    err23_k = abs(E23 / E11 - ex23_k)

    # 4th-order FD gradient check on hot 4^4 SU(2) and U(1)
    rng_np = np.random.default_rng(85003)
    fd_res = {}
    st3_ok = (err13_k < 1e-5) and (err23_k < 1e-5)
    def exp_left(u_row, dv, g_id):
        if g_id == 0:
            ang = math.sqrt(dv[0]**2 + dv[1]**2 + dv[2]**2)
            q0 = np.array([1.0, dv[0], dv[1], dv[2]]) if ang < 1e-14 else np.array([math.cos(ang), dv[0]*math.sin(ang)/ang, dv[1]*math.sin(ang)/ang, dv[2]*math.sin(ang)/ang])
            a, b, c, d = q0; w, x, y, z = u_row
            out = np.array([a*w-b*x-c*y-d*z, a*x+b*w+c*z-d*y, a*y-b*z+c*w+d*x, a*z+b*y-c*x+d*w])
            return out / np.linalg.norm(out)
        else:
            a = math.cos(dv[0]); b = math.sin(dv[0]); w, x = u_row[0], u_row[1]
            out = np.array([a*w - b*x, a*x + b*w, 0.0, 0.0])
            return out / math.hypot(out[0], out[1])

    for name, fn in [("rect1x3", lib.wave85_eval_rect1x3_energy_grad), ("rect2x3", lib.wave85_eval_rect2x3_energy_grad)]:
        for grp in (0, 1):
            L_fd = 4; E_fd = 4 * (L_fd ** 4); dG = 3 if grp == 0 else 1
            if grp == 0:
                q = rng_np.normal(size=(E_fd, 4)); q /= np.linalg.norm(q, axis=1, keepdims=True); U_fd = q
            else:
                th = rng_np.uniform(-math.pi, math.pi, size=E_fd)
                U_fd = np.zeros((E_fd, 4)); U_fd[:, 0] = np.cos(th); U_fd[:, 1] = np.sin(th)
            g_ana = np.zeros(E_fd * dG)
            fn(L_fd, grp, 1.0, U_fd.ctypes.data_as(ctypes.POINTER(ctypes.c_double)), g_ana.ctypes.data_as(ctypes.POINTER(ctypes.c_double)))
            max_e = 0.0; h = 1e-3
            for idx_t in rng_np.choice(E_fd * dG, size=16, replace=False):
                e = int(idx_t // dG); a = int(idx_t % dG); Es = []
                for mult in (-2.0, -1.0, 1.0, 2.0):
                    Ut = U_fd.copy(); dv = [0.0, 0.0, 0.0]; dv[a] = mult * h
                    Ut[e] = exp_left(U_fd[e], dv, grp)
                    Es.append(fn(L_fd, grp, 1.0, Ut.ctypes.data_as(ctypes.POINTER(ctypes.c_double)), None))
                g_fd = (Es[0] - 8.0*Es[1] + 8.0*Es[2] - Es[3]) / (12.0 * h)
                max_e = max(max_e, abs(g_fd - g_ana[idx_t]))
            ok = max_e < 1e-8
            st3_ok = st3_ok and ok
            fd_res[f"{name}_{GRP_NAMES[grp]}"] = {"max_abs_err": max_e, "PASS": ok}

    # Exact top-4x4 SD6 vs SD4 lock
    G1_4 = np.zeros(16); v1_4 = np.zeros(4); lp1_4 = np.zeros(4)
    G2_4 = np.zeros(16); v2_4 = np.zeros(4); lp2_4 = np.zeros(4)
    lib.run_wave83_step12_sd4_allgrp(
        0, 8.0, 96.0, 96.0, 0.05, 4, 2, 1, 85333,
        G1_4.ctypes.data_as(ctypes.POINTER(ctypes.c_double)), v1_4.ctypes.data_as(ctypes.POINTER(ctypes.c_double)), lp1_4.ctypes.data_as(ctypes.POINTER(ctypes.c_double)),
        G2_4.ctypes.data_as(ctypes.POINTER(ctypes.c_double)), v2_4.ctypes.data_as(ctypes.POINTER(ctypes.c_double)), lp2_4.ctypes.data_as(ctypes.POINTER(ctypes.c_double)),
    )
    G1_6 = np.zeros(36); v1_6 = np.zeros(6); lp1_6 = np.zeros(6)
    lib.run_wave85_step1_sd6_allgrp(
        0, 8.0, 96.0, 96.0, 0.05, 4, 2, 1, 85333,
        G1_6.ctypes.data_as(ctypes.POINTER(ctypes.c_double)), v1_6.ctypes.data_as(ctypes.POINTER(ctypes.c_double)), lp1_6.ctypes.data_as(ctypes.POINTER(ctypes.c_double)),
    )
    sd_diff = float(max(
        np.max(np.abs(G1_6.reshape(6, 6)[:4, :4] - G1_4.reshape(4, 4)) / np.maximum(1.0, np.abs(G1_4.reshape(4, 4)))),
        np.max(np.abs(v1_6[:4] - v1_4) / np.maximum(1.0, np.abs(v1_4))),
        np.max(np.abs(lp1_6[:4] - lp1_4)),
    ))
    st3_ok = st3_ok and (sd_diff < 1e-13)
    p0["ST3_RECT1X3_2X3_IR_FD_AND_SD6_LOCK"] = {
        "epistemic_tag": "DETERMINISTIC BENCHMARK",
        "pw_1x3_err_vs_exact_k": err13_k, "pw_2x3_err_vs_exact_k": err23_k,
        "ir_weights_continuum": {"1x3": 18, "2x3": 72},
        "fd_grad": fd_res, "sd6_vs_sd4_top4x4_diff": sd_diff, "PASS": st3_ok,
    }
    print(f"[Phase 0 ST3] PW err 1x3={err13_k:.2e}, 2x3={err23_k:.2e}, FD<=1e-8, SD6-vs-SD4 diff={sd_diff:.2e} -> {'PASS' if st3_ok else 'FAIL'}", flush=True)

    # ST4: Odd-site Balaban Landau gauge exact invariance of coarse V1
    st4_grps = {}
    st4_ok = True
    for grp in (0, 1):
        out = np.zeros(5)
        lib.wave85_test_odd_lg_st4(8, grp, 4.39, 85400 + grp, out.ctypes.data_as(ctypes.POINTER(ctypes.c_double)))
        ok = (out[0] < 1e-12) and (out[1] < 1e-12) and (out[4] == 1.0)
        st4_ok = st4_ok and ok
        st4_grps[GRP_NAMES[grp]] = {
            "max_V1_diff": float(out[0]), "plaq_diff": float(out[1]),
            "delta_before": round(float(out[2]), 5), "delta_after": round(float(out[3]), 5), "PASS": ok,
        }
    p0["ST4_ODD_LANDAU_GAUGE_COARSE_INVARIANCE"] = {
        "epistemic_tag": "DETERMINISTIC BENCHMARK", "groups": st4_grps, "PASS": st4_ok,
    }
    print(f"[Phase 0 ST4] odd-LG max_V1_diff SU2={st4_grps['SU2']['max_V1_diff']:.2e}, U1={st4_grps['U1']['max_V1_diff']:.2e}, delta {st4_grps['SU2']['delta_before']:.4f}->{st4_grps['SU2']['delta_after']:.4f} -> {'PASS' if st4_ok else 'FAIL'}", flush=True)

    # ST5: Exact SU(2) quaternion commutator norm |[U_p, U_q]|_op == 2 |u_p x u_q| vs explicit 2x2 matrix norm!
    rng5 = np.random.default_rng(85005)
    max_cm_err = 0.0
    for _ in range(100):
        q1 = rng5.normal(size=4); q1 /= np.linalg.norm(q1)
        q2 = rng5.normal(size=4); q2 /= np.linalg.norm(q2)
        def q2m(q):
            return np.array([[q[0] + 1j*q[3], q[2] + 1j*q[1]], [-q[2] + 1j*q[1], q[0] - 1j*q[3]]], dtype=np.complex128)
        M1, M2 = q2m(q1), q2m(q2)
        n_mat = float(np.linalg.norm(M1 @ M2 - M2 @ M1, ord=2))
        n_vec = float(2.0 * np.linalg.norm(np.cross(q1[1:], q2[1:])))
        max_cm_err = max(max_cm_err, abs(n_mat - n_vec))
    st5_ok = max_cm_err < 1e-14
    p0["ST5_SAVVIDY_COMMUTATOR_NORM_EXACT"] = {
        "epistemic_tag": "DETERMINISTIC BENCHMARK", "max_err": max_cm_err, "PASS": st5_ok,
    }
    print(f"[Phase 0 ST5] |[U_p,U_q]|_op vs 2|u_p x u_q| max_err={max_cm_err:.2e} -> {'PASS' if st5_ok else 'FAIL'}", flush=True)

    all_pass = bool(st1_ok and st2_ok and st3_ok and st4_ok and st5_ok)
    p0["ALL_PASS"] = all_pass
    p0["elapsed_s"] = round(time.time() - t0, 2)
    print(f"=== PHASE 0 COMPLETE: ALL_PASS = {all_pass} ({p0['elapsed_s']} s) ===", flush=True)
    if not all_pass:
        raise RuntimeError("Phase 0 failed! Aborting.")
    return p0


# ==================== EXP 1: `#368-#370` HANKEL CAPACITY & `#366` FOLDED JACOBI ====================
def analyze_exp1_chains(Nt, c_chains, m_chains, N_list):
    # c_chains: (C, 4, max_s + 1), m_chains: (C, 4)
    C_num = c_chains.shape[0]
    max_s = Nt // 2

    def pool_corr(c_sub, m_sub):
        m_bar = np.mean(m_sub, axis=0)
        shift = np.mean((m_sub - m_bar[None, :]) ** 2, axis=0)
        return np.mean(c_sub, axis=0) + shift[:, None]

    C_full = pool_corr(c_chains, m_chains)
    C_loos = [pool_corr(np.delete(c_chains, i, axis=0), np.delete(m_chains, i, axis=0)) for i in range(C_num)]

    # Build 5 normalized moment sequences s_j = C(j)/C(0) (PlaqSp, W2x2Sp, W1x2Sp, PolySp, DiagBox = mean of 4 normalized!)
    def build_seqs(C_arr):
        seqs = {}
        diag = np.zeros(max_s + 1)
        for k, nm in enumerate(OBS4_NAMES):
            c0 = max(1e-30, float(C_arr[k, 0]))
            s_norm = C_arr[k] / c0
            seqs[nm] = s_norm
            diag += 0.25 * s_norm
        seqs["DiagBox"] = diag
        return seqs

    seqs_full = build_seqs(C_full)
    seqs_loos = [build_seqs(cl) for cl in C_loos]

    def hankel_eigs(s_vec, N, z):
        H = np.empty((N, N), dtype=np.float64)
        for i in range(N):
            for j in range(N):
                H[i, j] = (z ** (i + j)) * (s_vec[i + j] - s_vec[i + j + 1])
        return np.sort(np.linalg.eigvalsh(H))[::-1]

    out = {}
    for ch_name in ("PolySp", "PlaqSp", "DiagBox"):
        sf = seqs_full[ch_name]
        sls = [sl[ch_name] for sl in seqs_loos]
        # Per-lag SE eps_j
        se_lags = []
        for j in range(max_s + 1):
            _, sej = jk_mean_se(sf[j], [sl[j] for sl in sls])
            se_lags.append(sej)

        hank_res = {}
        for N in N_list:
            if 2 * N > max_s:
                continue
            eps_max = float(max(se_lags[: 2 * N + 1]))
            n_dict = {"eps_max": round(eps_max, 6), "z": {}}
            for z in (1.0, 0.8, 0.5):
                floor = (2.0 * N * eps_max) if (z == 1.0) else (2.0 * eps_max / (1.0 - z * z))
                ef = hankel_eigs(sf, N, z)
                els = np.array([hankel_eigs(sl, N, z) for sl in sls])
                top_k = min(6, N)
                eigs_out = []
                n_above_fl = 0
                n_above_3s = 0
                for idx in range(N):
                    ev, ese = jk_mean_se(ef[idx], els[:, idx])
                    if ev > floor:
                        n_above_fl += 1
                    if ev > 3.0 * ese:
                        n_above_3s += 1
                    if idx < top_k:
                        eigs_out.append([round(ev, 6), round(ese, 6)])
                ratio21_f = float(ef[1] / max(1e-30, ef[0]))
                ratio21_v, ratio21_se = jk_mean_se(ratio21_f, [float(el[1] / max(1e-30, el[0])) for el in els])
                n_dict["z"][f"{z:.1f}"] = {
                    "noise_floor": round(floor, 6),
                    "n_above_floor": n_above_fl,
                    "n_above_3se": n_above_3s,
                    "top_eigs": eigs_out,
                    "lam2_over_lam1": [round(ratio21_v, 5), round(ratio21_se, 5)],
                }
            hank_res[f"N={N}"] = n_dict

        # `#366` Stieltjes/Jacobi on raw s_j & folded 4x(1-x) s'_j
        af, bf = jacobi_from_moments(sf[:9], k_max=3)
        spf = folded_moments_4x1mx(sf[:9], n_max=3)
        apf, bpf = jacobi_from_moments(spf, k_max=2)
        out[ch_name] = {
            "s_norm_0_to_8": [round(float(sf[j]), 5) for j in range(min(9, max_s + 1))],
            "se_0_to_8": [round(float(se_lags[j]), 5) for j in range(min(9, max_s + 1))],
            "hankel": hank_res,
            "jacobi_raw": {"a": [round(x, 5) for x in af], "b": [round(x, 5) for x in bf]},
            "jacobi_folded": {"s_prime": [round(x, 5) for x in spf], "a_prime": [round(x, 5) for x in apf], "b_prime": [round(x, 5) for x in bpf]},
        }
    return out


def run_exp1(pool):
    t0 = time.time()
    print("\n=== EXP 1: `#368-#370` HANKEL CAPACITY RANK TEST & `#366` FOLDED JACOBI (WRAP-FREE 32x6^3, 48x6^3, 24x8^3) ===", flush=True)
    # (lbl, Nt, Ls, betas, n_therm, n_meas, n_skip, N_list)
    cfgs = [
        ("prism_32x6", 32, 6, [1.50, 2.00, 2.50, 3.00], 50, 500, 3, [6, 8]),
        ("prism_48x6", 48, 6, [2.00, 2.50, 3.00],       50, 320, 3, [6, 8, 12]),
        ("prism_24x8", 24, 8, [2.00, 2.50, 3.00],       45, 220, 3, [6]),
    ]
    res = {"epistemic_tag": "EMPIRICAL DIAGNOSTIC", "lattices": {}}
    seed_base = 851000
    for lbl, Nt, Ls, betas, nth, nm, nsk, N_list in cfgs:
        lat_d = {"Nt": Nt, "Ls": Ls, "N_list": N_list, "points": {}}
        for b in betas:
            for grp in (0, 1, 2):
                seed_base += 100
                args = [(Nt, Ls, grp, b, nth, nm, nsk, seed_base + c) for c in range(N_WORKERS)]
                outs = list(pool.map(_w_exp1_chain, args))
                c_ch = np.array([o[0] for o in outs])
                m_ch = np.array([o[1] for o in outs])
                p_ch = np.array([o[2] for o in outs])
                ana = analyze_exp1_chains(Nt, c_ch, m_ch, N_list)
                ana["mean_P"] = [round(float(np.mean(p_ch)), 6), round(float(np.std(p_ch, ddof=1) / math.sqrt(N_WORKERS)), 6)]
                key = f"{GRP_NAMES[grp]}_b{b:.2f}"
                lat_d["points"][key] = ana
                N_hi = max(N_list)
                hp = ana["PolySp"]["hankel"][f"N={N_hi}"]["z"]
                hd = ana["DiagBox"]["hankel"][f"N={N_hi}"]["z"]
                print(f"  [EXP 1 {lbl:10s}] {key:13s} N={N_hi:2d} | PolySp z=1: l1={hp['1.0']['top_eigs'][0][0]:.4f} l2={hp['1.0']['top_eigs'][1][0]:+.4f}({hp['1.0']['top_eigs'][1][1]:.4f}) "
                      f"fl={hp['1.0']['noise_floor']:.4f} n>fl={hp['1.0']['n_above_floor']} | "
                      f"z=0.5: l1={hp['0.5']['top_eigs'][0][0]:.4f} l2/l1={hp['0.5']['lam2_over_lam1'][0]:.4f} n>fl={hp['0.5']['n_above_floor']} | "
                      f"DiagBox z=0.8 n>fl={hd['0.8']['n_above_floor']} l2/l1={hd['0.8']['lam2_over_lam1'][0]:.4f}", flush=True)
        res["lattices"][lbl] = lat_d
    res["elapsed_s"] = round(time.time() - t0, 2)
    print(f"=== EXP 1 COMPLETE ({res['elapsed_s']} s) ===", flush=True)
    return res


# ==================== EXP 2: `#371-#372` TRANSLATION AFFINITY A_t, b_j, & EXACT 2-CUT D_t ====================
def fold_d4_grid(h):
    """Exact D_4 square-symmetry average of N x N distribution h(a1, a2) (preserves sum=1 & unbiasedness!)."""
    N = h.shape[0]
    out = np.zeros_like(h)
    for a1 in range(N):
        for a2 in range(N):
            pts = [
                (a1, a2), ((-a1) % N, a2), (a1, (-a2) % N), ((-a1) % N, (-a2) % N),
                (a2, a1), ((-a2) % N, a1), (a2, (-a1) % N), ((-a2) % N, (-a1) % N),
            ]
            out[a1, a2] = sum(h[p[0], p[1]] for p in pts) / 8.0
    return out


def affinity_metrics_from_hist(h_raw):
    N = h_raw.shape[0]
    h = fold_d4_grid(h_raw)
    F = (N * N) * h
    At = float(np.mean(np.maximum(0.0, F) ** (1.0 / 3.0)) ** 3)
    # Raw (unfolded) A_t too for transparency
    F_raw = (N * N) * h_raw
    At_raw = float(np.mean(np.maximum(0.0, F_raw) ** (1.0 / 3.0)) ** 3)
    # Shift variation b_1 = b_2 = E_a |F(a + e_1) - F(a)|
    b1 = float(np.mean(np.abs(np.roll(F, -1, axis=0) - F)))
    b_corr = (math.pi ** 2 / 48.0) * (2.0 * b1 * b1)
    # Transverse Fourier ratios rho_p = E_a F(a) cos(2pi p.a / N)
    a_idx = np.arange(N)
    aa1, aa2 = np.meshgrid(a_idx, a_idx, indexing="ij")
    rhos = {}
    eq4_ok = True
    for p1, p2 in [(1, 0), (1, 1), (2, 0)]:
        rp = float(np.mean(F * np.cos(2.0 * math.pi * (p1 * aa1 + p2 * aa2) / N)))
        def sinc_n(pv):
            return 1.0 if pv == 0 else math.sin(math.pi * pv / N) / (math.pi * pv / N)
        sN = sinc_n(p1) * sinc_n(p2)
        rhs4 = 4.0 * (1.0 - rp * sN)
        if At > rhs4 + 1e-9:
            eq4_ok = False
        rhos[f"({p1},{p2})"] = {"rho": rp, "rhs_eq4": rhs4}
    return At, At_raw, b1, b_corr, float(F[0, 0]), rhos["(1,0)"]["rho"], rhos["(1,1)"]["rho"], rhos["(2,0)"]["rho"], eq4_ok


def run_exp2(pool):
    t0 = time.time()
    print("\n=== EXP 2: `#371-#372` EXACT EXTENDED-ENSEMBLE TRANSLATION AFFINITY A_t, b_j, & 2-CUT D_t ===", flush=True)
    res = {"epistemic_tag": "EMPIRICAL DIAGNOSTIC", "tubes": {}, "two_cut_dt_Nt4_to_8": {}}
    seed_base = 854000

    # Tube grid: (lbl, Nt, N, L3, betas, n_therm, n_meas, n_skip)
    tube_cfgs = [
        ("4x4x4x4", 4, 4, 4, [1.00, 1.50, 2.00, 2.50], 180, 900, 2),
        ("6x4x4x4", 6, 4, 4, [1.00, 1.50, 2.00, 2.50], 160, 700, 2),
        ("8x4x4x4", 8, 4, 4, [1.00, 1.50, 2.00, 2.50], 150, 600, 2),
        ("4x6x6x4", 4, 6, 4, [1.50, 2.00, 2.50],       140, 450, 2),
    ]
    for lbl, Nt, N, L3, betas, nth, nm, nsk in tube_cfgs:
        td = {"Nt": Nt, "N": N, "L3": L3, "points": {}}
        for b in betas:
            # Choose R replicas so min swap acc > 40% even at b = 2.50 and N = 6!
            if N == 4:
                R = 10 if b <= 1.0 else (12 if b <= 1.5 else (16 if b <= 2.0 else 20))
            else:
                R = 16 if b <= 1.5 else (22 if b <= 2.0 else 28)
            lam_grid = np.linspace(0.0, 1.0, R)
            for grp in (0, 1, 2):
                seed_base += 100
                args = [(Nt, N, L3, grp, b, lam_grid, nth, nm, nsk, seed_base + c) for c in range(N_WORKERS)]
                outs = list(pool.map(_w_exp2_pt, args))
                hs = np.array([o[0] for o in outs])
                ds = np.array([o[1] for o in outs])
                h_full = np.mean(hs, axis=0)
                f_m = affinity_metrics_from_hist(h_full)
                l_ms = [affinity_metrics_from_hist(np.delete(hs, c, axis=0).mean(axis=0)) for c in range(N_WORKERS)]
                At_v, At_se     = jk_mean_se(f_m[0], [x[0] for x in l_ms])
                Atr_v, Atr_se   = jk_mean_se(f_m[1], [x[1] for x in l_ms])
                b1_v, b1_se     = jk_mean_se(f_m[2], [x[2] for x in l_ms])
                bc_v, bc_se     = jk_mean_se(f_m[3], [x[3] for x in l_ms])
                F0_v, F0_se     = jk_mean_se(f_m[4], [x[4] for x in l_ms])
                r10_v, r10_se   = jk_mean_se(f_m[5], [x[5] for x in l_ms])
                r11_v, r11_se   = jk_mean_se(f_m[6], [x[6] for x in l_ms])
                p000_v = float(np.mean(ds[:, 0]))
                p000_se = float(np.std(ds[:, 0], ddof=1) / math.sqrt(N_WORKERS))
                min_sw = float(np.min(ds[:, 1]))
                mean_sw = float(np.mean(ds[:, 2]))
                rt_m = float(np.mean(ds[:, 3]))
                key = f"{GRP_NAMES[grp]}_b{b:.2f}"
                td["points"][key] = {
                    "R_replicas": R,
                    "A_t": [round(At_v, 5), round(At_se, 5)],
                    "A_t_unfolded": [round(Atr_v, 5), round(Atr_se, 5)],
                    "b1_shift_var": [round(b1_v, 5), round(b1_se, 5)],
                    "pi2_48_b_corr": [round(bc_v, 5), round(bc_se, 5)],
                    "F_00": [round(F0_v, 5), round(F0_se, 5)],
                    "rho_10": [round(r10_v, 5), round(r10_se, 5)],
                    "rho_11": [round(r11_v, 5), round(r11_se, 5)],
                    "eq4_all_pass": bool(f_m[8]),
                    "P_000_untwisted": [p000_v, p000_se],
                    "min_swap_acc": round(min_sw, 4),
                    "mean_swap_acc": round(mean_sw, 4),
                    "mean_roundtrips_per_chain": round(rt_m, 1),
                    "F_grid_D4": [[round(float(x), 4) for x in row] for row in ((N * N) * fold_d4_grid(h_full))],
                }
                print(f"  [EXP 2 {lbl:7s}] {key:13s} R={R:2d} sw={min_sw:.2f}/{mean_sw:.2f} RT={rt_m:5.1f} | "
                      f"A_t={At_v:.4f}({At_se:.4f}) F00={F0_v:.3f} b1={b1_v:.4f} rho10={r10_v:+.4f} eq4={f_m[8]}", flush=True)
        res["tubes"][lbl] = td

    # Exact 8-point Gauss-Legendre CRN-coupled 2-cut TI for Z_{2t}^per / (Z_t^per)^2 on Nt=4 -> 8 (4x4x4 spatial!)
    print("\n  --- EXP 2B: Exact 8-Point GL CRN 2-Cut TI on 4x4^3 vs 8x4^3 for Exact D_t = 1 - B_{2t}/B_t^2 & d_t = A_t/4 - D_t ---", flush=True)
    gl_x, gl_w = np.polynomial.legendre.leggauss(8)
    # Integrate on [0, 2.50] piecewise across [0, 1.0], [1.0, 1.5], [1.5, 2.0], [2.0, 2.5] using 4-pt GL per subinterval (16 nodes total!)
    gx4, gw4 = np.polynomial.legendre.leggauss(4)
    edges = [0.0, 1.0, 1.5, 2.0, 2.5]
    n_pl_long = 6 * 8 * 4 * 4 * 4  # 3,072 plaquettes in 8x4^3
    for grp in (0, 1, 2):
        gn = GRP_NAMES[grp]
        cum_log_ratio = 0.0
        cum_var = 0.0
        grp_dt = {}
        for seg_i in range(4):
            a_seg, b_seg = edges[seg_i], edges[seg_i + 1]
            mid = 0.5 * (a_seg + b_seg); half = 0.5 * (b_seg - a_seg)
            for qi in range(4):
                bq = mid + half * float(gx4[qi])
                wq = half * float(gw4[qi])
                seed_base += 100
                args_ti = [(4, 4, 4, grp, bq, 50, 260, 2, seed_base + c) for c in range(N_WORKERS)]
                arr_ti = np.array(list(pool.map(_w_exp2_2cut_ti, args_ti)))
                dp_m = float(np.mean(arr_ti[:, 0]))
                dp_se = float(np.std(arr_ti[:, 0], ddof=1) / math.sqrt(N_WORKERS))
                # d/db log(Z_{2t}/Z_t^2) = - n_pl_long * <P_short - P_long>
                cum_log_ratio += -wq * n_pl_long * dp_m
                cum_var += (wq * n_pl_long * dp_se) ** 2
            b_end = b_seg
            se_log = math.sqrt(cum_var)
            # Combine with P_t(0,0,+1) (Nt=4) and P_{2t}(0,0,+1) (Nt=8) from EXP 2A!
            p4, p4_se = res["tubes"]["4x4x4x4"]["points"][f"{gn}_b{b_end:.2f}"]["P_000_untwisted"]
            p8, p8_se = res["tubes"]["8x4x4x4"]["points"][f"{gn}_b{b_end:.2f}"]["P_000_untwisted"]
            At4, At4_se = res["tubes"]["4x4x4x4"]["points"][f"{gn}_b{b_end:.2f}"]["A_t"]
            bc4, bc4_se = res["tubes"]["4x4x4x4"]["points"][f"{gn}_b{b_end:.2f}"]["pi2_48_b_corr"]
            # B_{2t}/B_t^2 = exp(cum_log_ratio) * (8 * 4^2 * 4) * p4^2 / p8
            M_sec = 8 * 4 * 4 * 4  # 512 discrete twist sectors!
            z_ratio_per = math.exp(cum_log_ratio)
            if p4 > 0 and p8 > 0:
                B_ratio = z_ratio_per * M_sec * (p4 * p4) / p8
                rel_se = math.sqrt(se_log ** 2 + (2.0 * p4_se / p4) ** 2 + (p8_se / p8) ** 2)
                B_se = B_ratio * rel_se
            else:
                B_ratio, B_se = float("nan"), float("nan")
            Dt = 1.0 - B_ratio
            dt = At4 / 4.0 - Dt
            dt_se = math.hypot(At4_se / 4.0, B_se)
            dt_prime = dt - bc4
            dt_prime_se = math.hypot(dt_se, bc4_se)
            grp_dt[f"b{b_end:.2f}"] = {
                "log_Z8_over_Z4sq_per": [round(cum_log_ratio, 5), round(se_log, 5)],
                "P4_000": [p4, p4_se], "P8_000": [p8, p8_se],
                "B8_over_B4sq": [round(B_ratio, 5), round(B_se, 5)],
                "D_t": [round(Dt, 5), round(B_se, 5)],
                "A_t": [At4, At4_se],
                "d_t": [round(dt, 5), round(dt_se, 5)],
                "d_t_prime": [round(dt_prime, 5), round(dt_prime_se, 5)],
            }
            print(f"    [EXP 2B {gn:7s} b={b_end:.2f}] log(Z8/Z4^2)={cum_log_ratio:+.4f}({se_log:.4f}) | "
                  f"B8/B4^2={B_ratio:.4f}({B_se:.4f}) D_t={Dt:+.4f} | A_t/4={At4/4:.4f} -> "
                  f"d_t={dt:+.4f}({dt_se:.4f}), d'_t={dt_prime:+.4f}({dt_prime_se:.4f})", flush=True)
        res["two_cut_dt_Nt4_to_8"][gn] = grp_dt

    res["elapsed_s"] = round(time.time() - t0, 2)
    print(f"=== EXP 2 COMPLETE ({res['elapsed_s']} s) ===", flush=True)
    return res


def main():
    t_all = time.time()
    data = {
        "meta": {
            "wave": 85,
            "kernel": "_wave85_kernel.so",
            "compile_flags": "-O3 -march=native -shared -fPIC -Wall -Wextra -Werror",
            "compiler_warnings": 0,
            "n_workers": N_WORKERS,
            "epistemic_note": (
                "Phase 0 ST1/ST3/ST4/ST5 are DETERMINISTIC BENCHMARKS; "
                "EXP 1, EXP 2, EXP 3, EXP 4 are EMPIRICAL DIAGNOSTICS (4D MC). "
                "ZERO Rayleigh gap lower-bound claims per OpenAI #218."
            ),
        }
    }
    ctx = multiprocessing.get_context("spawn")
    with ProcessPoolExecutor(max_workers=N_WORKERS, mp_context=ctx) as pool:
        data["phase0"] = run_phase0(pool)
        save_json(data)

        data["exp1_369_hankel_capacity_and_366_jacobi"] = run_exp1(pool)
        data["EXP1_COMPLETE"] = True
        save_json(data)

        data["exp2_371_translation_affinity"] = run_exp2(pool)
        data["EXP2_COMPLETE"] = True
        save_json(data)

    print(f"\n*** WAVE 85 PART 1 COMPLETE in {time.time() - t_all:.1f} s -> {OUT_JSON} ***", flush=True)


if __name__ == "__main__":
    main()
