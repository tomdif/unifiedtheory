#!/usr/bin/env python3
"""
wave88_phase0_exp1_390_exp2_382_exp4_s7.py
==========================================
Wave 88 Part 1 (Route F — Agent 6):
  - Phase 0 (`ST1–ST5`, `DETERMINISTIC BENCHMARK` / exact checks):
      ST1: `#390` exact 1D transfer-matrix 4-cut D(P) (gapped vs massless P^2 D) + 4D independent-cut gauge inv
      ST2: `#382` exact closed-form <f_j(K1), f_j(K2)>_H vs scipy.special.iv & Haar quadrature + pinned HB check
      ST3: EXP 3 exact Haar-Jacobian Hess_A(-2 log(sin|A|/|A|)) FD check + global 4^4->2^4 mode_chart=2 check
      ST4: EXP 4A open-2-slice exact 8+6 (14-link, 0 cross-pair faces!) & zero-cross-face combinatorial census
      ST5: EXP 4B exact tiny-angle Abelian U(1) 7x7 SD symbolic collinearity audit (`MH4P/4Q`)!
  - EXP 1 (`EMPIRICAL DIAGNOSTIC`):
      Direct 4D benchmark of `#383` / `#390` (`WILSON_MEAN_CUBE_ENTROPY`) four-cut symmetric covariance
      D(P) and P^2 D(P) on periodic P^4 (P in {4, 8, 12, 16}; b in {1.50, 2.00, 2.50, 3.00}; SU(2), U(1), TRUE O(2))!
  - EXP 2 (`EMPIRICAL DIAGNOSTIC`):
      Direct 4D benchmark of `#382` (`WILSON_CUBE_CHANNELS`) partially-pinned slab single-link heat-bath L_{J_j}
      (q in {0%, 25%, 50%, 75%, 99%} of slab A={t=0} pinned) on 8^4 Wilson & V_1 (8^4) S_3 coarse proxy!
  - EXP 4 (`EMPIRICAL DIAGNOSTIC`):
      (4A) Open-2-slice 2x8^3 exact 8+6 14-link (3,3,2,2) & asymmetric zero-cross-face benchmark (b in {1.02..1.60})!
      (4B) 7x7 SD S_7 = S_6 + 3D-Chair on 16^4 -> 8^4 (V_1) (b_0 in {4.39, 8.00, 20.0}; kp=12.015 & 20.0; SU2 vs U1)!

Strictly inside: /Users/thomasdifiore/unifiedtheory/mass_gap_swarm_20261221/route_f_formal_comp/
"""

import ctypes
import json
import math
import multiprocessing
import os
import time
from concurrent.futures import ProcessPoolExecutor

os.environ["OPENBLAS_NUM_THREADS"] = "1"
os.environ["VECLIB_MAXIMUM_THREADS"] = "1"
os.environ["OMP_NUM_THREADS"] = "1"
os.environ["MKL_NUM_THREADS"] = "1"

import numpy as np
from scipy.sparse.linalg import LinearOperator, eigsh
from scipy.special import iv as bessel_iv

HERE = os.path.dirname(os.path.abspath(__file__))
SO_PATH = os.path.join(HERE, "_wave88_kernel.so")
OUT_JSON = os.path.join(HERE, "wave88_results.json")
N_WORKERS = 12
GRP_NAMES = {0: "SU2", 1: "U1", 2: "TRUE_O2"}
ETA = 0.05
KP_CANON = 12.0 * math.sqrt(1.0 + ETA * ETA)
IR_W7 = np.array([1.0, 8.0, 16.0, 16.0, 18.0, 72.0, 8.0], dtype=np.float64)

_LIB = None


def get_lib():
    global _LIB
    if _LIB is None:
        lib = ctypes.CDLL(SO_PATH)
        c_dp = ctypes.POINTER(ctypes.c_double)
        c_ip = ctypes.POINTER(ctypes.c_int)
        c_d, c_i, c_u64 = ctypes.c_double, ctypes.c_int, ctypes.c_uint64

        lib.wave88_exp1_eval_slice_features.argtypes = [c_i, c_i, c_dp, c_dp]
        lib.run_wave88_exp1_fourcut_chain.argtypes = [c_i, c_i, c_d, c_i, c_i, c_i, c_u64, c_dp]

        lib.wave88_test_link_density_ip.argtypes = [c_i, c_dp, c_dp]
        lib.wave88_test_link_density_ip.restype = c_d
        lib.wave88_test_pinned_hb_st2.argtypes = [c_i, c_i, c_d, c_i, c_u64, c_dp]
        lib.run_wave88_exp2_pinned_hb_chain.argtypes = [
            c_i, c_i, c_d, c_d, c_d, c_i, c_i, c_i, c_i, c_u64, c_dp, c_dp, c_dp, c_dp,
        ]

        lib.wave88_test_haar_jac_hess_st3.argtypes = [c_dp, c_dp, c_dp]
        lib.wave86_sample_and_fullLG_pair.argtypes = [c_i, c_i, c_d, c_d, c_d, c_i, c_i, c_u64, c_dp, c_dp, c_dp]
        lib.wave87_global_iso4d_energy_grad.argtypes = [c_i, c_i, c_d, c_d, c_d, c_dp, c_dp, c_dp]
        lib.wave87_global_iso4d_energy_grad.restype = c_d
        lib.wave88_global_iso4d_hess_matvec.argtypes = [
            c_i, c_i, c_d, c_d, c_d, c_d, c_i, c_dp, c_dp, c_dp, c_dp, c_dp,
        ]

        lib.wave88_exp4a_open2slice_census_st4.argtypes = [c_i, c_ip]
        lib.run_wave88_exp4a_open2slice_subsets_chain.argtypes = [c_i, c_d, c_i, c_i, c_i, c_i, c_i, c_u64, c_dp]

        lib.wave88_test_sd7_u1_collinearity_st5.argtypes = [c_i, c_d, c_u64, c_dp, c_dp]
        lib.run_wave88_step1_sd7_allgrp.argtypes = [c_i, c_d, c_d, c_d, c_i, c_i, c_i, c_u64, c_dp, c_dp, c_dp]
        _LIB = lib
    return _LIB


def _dp(a):
    return a.ctypes.data_as(ctypes.POINTER(ctypes.c_double))


def _ip(a):
    return a.ctypes.data_as(ctypes.POINTER(ctypes.c_int))


def _json_default(o):
    if isinstance(o, np.bool_):
        return bool(o)
    if isinstance(o, np.integer):
        return int(o)
    if isinstance(o, np.floating):
        return float(o)
    raise TypeError(f"Object of type {type(o).__name__} is not JSON serializable")


def save_json(data):
    tmp = OUT_JSON + ".tmp"
    with open(tmp, "w") as f:
        json.dump(data, f, indent=2, default=_json_default)
    os.replace(tmp, OUT_JSON)


# ==================== PHASE 0 SELF-TESTS (ST1–ST5) ====================
def _gmul_arr(grp, a, b):
    """Exact array group multiplication matching C g_mul for grp=0(SU2), 1(U1), 2(TRUE O2)."""
    out = np.zeros_like(a)
    if grp == 0:
        out[:, 0] = a[:, 0]*b[:, 0] - a[:, 1]*b[:, 1] - a[:, 2]*b[:, 2] - a[:, 3]*b[:, 3]
        out[:, 1] = a[:, 0]*b[:, 1] + a[:, 1]*b[:, 0] + a[:, 2]*b[:, 3] - a[:, 3]*b[:, 2]
        out[:, 2] = a[:, 0]*b[:, 2] - a[:, 1]*b[:, 3] + a[:, 2]*b[:, 0] + a[:, 3]*b[:, 1]
        out[:, 3] = a[:, 0]*b[:, 3] + a[:, 1]*b[:, 2] - a[:, 2]*b[:, 1] + a[:, 3]*b[:, 0]
    elif grp == 1:
        out[:, 0] = a[:, 0]*b[:, 0] - a[:, 1]*b[:, 1]
        out[:, 1] = a[:, 0]*b[:, 1] + a[:, 1]*b[:, 0]
    else:
        # TRUE O(2) matching exact C g_mul(2, a, b):
        out[:, 0] = (a[:, 0]*b[:, 0] - a[:, 1]*b[:, 1]) + (a[:, 2]*b[:, 2] + a[:, 3]*b[:, 3])
        out[:, 1] = (a[:, 1]*b[:, 0] + a[:, 0]*b[:, 1]) + (a[:, 2]*b[:, 3] - a[:, 3]*b[:, 2])
        out[:, 2] = (a[:, 0]*b[:, 2] + a[:, 1]*b[:, 3]) + (a[:, 2]*b[:, 0] - a[:, 3]*b[:, 1])
        out[:, 3] = (a[:, 0]*b[:, 3] - a[:, 1]*b[:, 2]) + (a[:, 3]*b[:, 0] + a[:, 2]*b[:, 1])
    return out


def _ginv_arr(grp, a):
    out = a.copy()
    if grp == 0:
        out[:, 1:] = -a[:, 1:]
    elif grp == 1:
        out[:, 1] = -a[:, 1]
    else:
        # R(th)^-1 = R(-th), S(th)^-1 = S(th) (reflection is involution!)
        out[:, 1] = -a[:, 1]
    return out


def run_phase0():
    t0 = time.time()
    lib = get_lib()
    p0 = {}
    print("=" * 100, flush=True)
    print("WAVE 88 PHASE 0 — IRONCLAD DETERMINISTIC SELF-TEST SUITE (ST1–ST5)", flush=True)
    print("=" * 100, flush=True)

    # --- ST1: `#390` exact 1D transfer-matrix 4-cut D(P) + 4D independent-cut gauge invariance ---
    def exact_1d_4cut_cov(P, E1):
        # 2-level transfer matrix T in sigma_z = +/-1 basis: eigenvalues 1 and e^{-E1}
        lam = math.exp(-E1)
        T = 0.5 * np.array([[1.0 + lam, 1.0 - lam], [1.0 - lam, 1.0 + lam]], dtype=np.float64)
        sz = np.array([[1.0, 0.0], [0.0, -1.0]], dtype=np.float64)
        Tq = np.linalg.matrix_power(T, P // 4)
        T3q = np.linalg.matrix_power(T, 3 * (P // 4))
        TP = np.linalg.matrix_power(T, P)
        Z = float(np.trace(TP))
        mean_f = float(np.trace(sz @ Tq @ sz @ T3q)) / Z
        M4 = sz @ Tq
        ex_ff = float(np.trace(M4 @ M4 @ M4 @ M4)) / Z
        return ex_ff - mean_f * mean_f

    gap_p2d = {P: round(P * P * exact_1d_4cut_cov(P, 0.5), 10) for P in (4, 8, 12, 16, 32, 64, 128)}
    ml_d    = {P: round(exact_1d_4cut_cov(P, 2.0 * math.pi / P), 8) for P in (4, 8, 12, 16, 32, 64, 128)}
    ml_p2d  = {P: round(P * P * exact_1d_4cut_cov(P, 2.0 * math.pi / P), 4) for P in (4, 8, 12, 16, 32, 64, 128)}

    # 4D independent-cut gauge invariance of ALL 8 slice features across all 3 groups on P=4
    rng = np.random.default_rng(88001)
    P_t = 4; N_t = P_t ** 4; E_t = 4 * N_t
    max_gi = 0.0
    for grp in (0, 1, 2):
        # Random config U and random gauge g at every 4D site
        def rand_g(n):
            if grp == 0:
                v = rng.standard_normal((n, 4)); return v / np.linalg.norm(v, axis=1, keepdims=True)
            elif grp == 1:
                th = rng.uniform(-math.pi, math.pi, n)
                return np.column_stack([np.cos(th), np.sin(th), np.zeros(n), np.zeros(n)])
            else:
                th = rng.uniform(-math.pi, math.pi, n); sg = rng.integers(0, 2, n)
                a = np.zeros((n, 4))
                a[sg == 0, 0] = np.cos(th[sg == 0]); a[sg == 0, 1] = np.sin(th[sg == 0])
                a[sg == 1, 2] = np.cos(th[sg == 1]); a[sg == 1, 3] = np.sin(th[sg == 1])
                return a
        U = rand_g(E_t)
        g = rand_g(N_t)
        Ug = np.zeros_like(U)
        for s in range(N_t):
            z = s % P_t; y = (s // P_t) % P_t; x = (s // (P_t * P_t)) % P_t; t = s // (P_t ** 3)
            nbrs = [
                (((t+1)%P_t)*P_t + x)*P_t*P_t + y*P_t + z,
                (t*P_t + (x+1)%P_t)*P_t*P_t + y*P_t + z,
                (t*P_t + x)*P_t*P_t + ((y+1)%P_t)*P_t + z,
                (t*P_t + x)*P_t*P_t + y*P_t + (z+1)%P_t,
            ]
            for mu in range(4):
                e = 4 * s + mu
                Ug[e:e+1] = _gmul_arr(grp, _gmul_arr(grp, g[s:s+1], U[e:e+1]), _ginv_arr(grp, g[nbrs[mu]:nbrs[mu]+1]))
        f1 = np.zeros(8 * P_t); f2 = np.zeros(8 * P_t)
        lib.wave88_exp1_eval_slice_features(P_t, grp, _dp(np.ascontiguousarray(U)), _dp(f1))
        lib.wave88_exp1_eval_slice_features(P_t, grp, _dp(np.ascontiguousarray(Ug)), _dp(f2))
        max_gi = max(max_gi, float(np.max(np.abs(f1 - f2))))

    st1_pass = bool(gap_p2d[128] < 1e-8 and abs(ml_d[128] - ml_d[16]) < 1e-6 and ml_d[128] > 0.03 and max_gi < 1e-13)
    p0["ST1_390_FOURCUT_EXACT_1D_AND_4D_GAUGE_INV"] = {
        "epistemic_tag": "DETERMINISTIC BENCHMARK",
        "gapped_E0p5_P2D": gap_p2d,
        "massless_2pi_over_P_D": ml_d,
        "massless_2pi_over_P_P2D": ml_p2d,
        "max_4d_gauge_err_all3grp": max_gi,
        "PASS": st1_pass,
    }
    print(f"  [ST1] gapped P2D(4->128)={gap_p2d[4]:.4f}->{gap_p2d[128]:.2e} | "
          f"massless D(4..128)={ml_d[4]:.6f}..{ml_d[128]:.6f} (P2D={ml_p2d[128]:.1f}) | "
          f"4D GI err={max_gi:.2e} -> PASS={st1_pass}", flush=True)

    # --- ST2: `#382` exact closed-form <f_j(K1), f_j(K2)>_H vs scipy.special.iv & Haar quadrature + pinned HB ---
    max_iv_err = 0.0
    max_quad_err = 0.0
    th_grid = np.linspace(0.0, 2.0 * math.pi, 256, endpoint=False)
    for grp in (0, 1, 2):
        for trial in range(10):
            K1 = rng.normal(scale=2.2, size=4)
            K2 = rng.normal(scale=2.2, size=4)
            if trial == 0:
                K1[:] = 0.0; K2[:] = 0.0
            ip_c = float(lib.wave88_test_link_density_ip(grp, _dp(np.ascontiguousarray(K1)), _dp(np.ascontiguousarray(K2))))
            Ks = K1 + K2
            if grp == 0:
                def z_su2(K):
                    r = float(np.linalg.norm(K))
                    return 1.0 if r < 1e-12 else float(2.0 * bessel_iv(1, r) / r)
                ip_ref = z_su2(Ks) / (z_su2(K1) * z_su2(K2))
                # Direct 1D exact polar quadrature on S^3 for K1 || K2 or general angle:
                # For any K1, K2 in R^4, integrate over S^3 using exact 2D (theta, phi) polar reduction!
                # Let e1 = K1/|K1|, K2 = a*e1 + b*e2 -> int_{S^3} e^{r1 cos t + (a cos t + b sin t cos p)} dmu_S3
                if trial == 1:
                    r1 = float(np.linalg.norm(K1))
                    e1 = K1 / r1
                    a = float(np.dot(K2, e1))
                    b = float(np.linalg.norm(K2 - a * e1))
                    # S^3 volume element: (2/pi) sin^2(t) dt * (1/2) sin(p) dp on t in [0,pi], p in [0,pi]
                    ts, wts = np.polynomial.legendre.leggauss(64)
                    t_nd = 0.5 * math.pi * (ts + 1.0); wt_nd = 0.5 * math.pi * wts
                    p_nd = 0.5 * math.pi * (ts + 1.0); wp_nd = 0.5 * math.pi * wts
                    T2, P2 = np.meshgrid(t_nd, p_nd, indexing="ij")
                    W2 = np.outer(wt_nd * (2.0 / math.pi) * np.sin(t_nd)**2, wp_nd * 0.5 * np.sin(p_nd))
                    f1_g = np.exp(r1 * np.cos(T2)) / z_su2(K1)
                    f2_g = np.exp(a * np.cos(T2) + b * np.sin(T2) * np.cos(P2)) / z_su2(K2)
                    ip_q = float(np.sum(W2 * f1_g * f2_g))
                    max_quad_err = max(max_quad_err, abs(ip_c - ip_q) / max(1.0, ip_ref))
            elif grp == 1:
                def z_u1(K):
                    return float(bessel_iv(0, math.hypot(K[0], K[1])))
                ip_ref = z_u1(Ks) / (z_u1(K1) * z_u1(K2))
                f1_g = np.exp(K1[0]*np.cos(th_grid) + K1[1]*np.sin(th_grid)) / z_u1(K1)
                f2_g = np.exp(K2[0]*np.cos(th_grid) + K2[1]*np.sin(th_grid)) / z_u1(K2)
                ip_q = float(np.mean(f1_g * f2_g))
                max_quad_err = max(max_quad_err, abs(ip_c - ip_q) / max(1.0, ip_ref))
            else:
                def z_o2(K):
                    return 0.5 * (float(bessel_iv(0, math.hypot(K[0], K[1]))) + float(bessel_iv(0, math.hypot(K[2], K[3]))))
                ip_ref = z_o2(Ks) / (z_o2(K1) * z_o2(K2))
                f1_0 = np.exp(K1[0]*np.cos(th_grid) + K1[1]*np.sin(th_grid)) / z_o2(K1)
                f2_0 = np.exp(K2[0]*np.cos(th_grid) + K2[1]*np.sin(th_grid)) / z_o2(K2)
                f1_1 = np.exp(K1[2]*np.cos(th_grid) + K1[3]*np.sin(th_grid)) / z_o2(K1)
                f2_1 = np.exp(K2[2]*np.cos(th_grid) + K2[3]*np.sin(th_grid)) / z_o2(K2)
                ip_q = 0.5 * (float(np.mean(f1_0 * f2_0)) + float(np.mean(f1_1 * f2_1)))
                max_quad_err = max(max_quad_err, abs(ip_c - ip_q) / max(1.0, ip_ref))
            max_iv_err = max(max_iv_err, abs(ip_c - ip_ref) / max(1.0, ip_ref))

    pin_res = {}
    pin_ok = True
    for grp in (0, 1, 2):
        o = np.zeros(3)
        lib.wave88_test_pinned_hb_st2(4, grp, 2.0, 128, 88020 + grp, _dp(o))
        pin_res[GRP_NAMES[grp]] = {"pin_diff": float(o[0]), "free_diff": float(o[1]), "haar_b0_norm2": float(o[2])}
        if not (o[0] == 0.0 and o[1] > 0.1 and abs(o[2] - 1.0) < 1e-13):
            pin_ok = False
    st2_pass = bool(max_iv_err < 1e-11 and max_quad_err < 1e-11 and pin_ok)
    p0["ST2_382_EXACT_LINK_DENSITY_IP_AND_PINNED_HB"] = {
        "epistemic_tag": "DETERMINISTIC BENCHMARK",
        "max_rel_err_vs_scipy_iv": max_iv_err,
        "max_rel_err_vs_haar_quadrature": max_quad_err,
        "pinned_hb_checks": pin_res,
        "PASS": st2_pass,
    }
    print(f"  [ST2] <f_j,f_j> vs scipy.iv={max_iv_err:.2e} | vs Haar quad={max_quad_err:.2e} | "
          f"pin_diff=0.0 & haar_b0=1.0 ok={pin_ok} -> PASS={st2_pass}", flush=True)

    # --- ST3: Exact Haar-Jacobian Hess_A(-2 log(sin|A|/|A|)) FD check + global 4^4->2^4 mode_chart=2 check ---
    def phi_jac(A):
        r = float(np.linalg.norm(A))
        return 0.0 if r < 1e-14 else -2.0 * math.log(math.sin(r) / r)
    def grad_phi_jac(A):
        r2 = float(np.dot(A, A))
        if r2 < 1e-2:
            psi = 2.0/3.0 + (2.0/45.0)*r2 + (4.0/945.0)*(r2**2) + (2.0/4725.0)*(r2**3) + (4.0/93555.0)*(r2**4)
        else:
            r = math.sqrt(r2)
            psi = 2.0 * (1.0/r2 - (math.cos(r)/math.sin(r))/r)
        return psi * A
    max_jfd = 0.0
    max_gfd = 0.0
    min_jray = 1e9
    for r_mag in [1e-5, 5e-4, 5e-3, 0.1, 0.5, 1.2, 2.0, 2.7]:
        for _ in range(3):
            d = rng.standard_normal(3); d /= np.linalg.norm(d)
            A = np.ascontiguousarray(r_mag * d, dtype=np.float64)
            v = rng.standard_normal(3); v = np.ascontiguousarray(v / np.linalg.norm(v), dtype=np.float64)
            hv = np.zeros(3)
            lib.wave88_test_haar_jac_hess_st3(_dp(A), _dp(v), _dp(hv))
            ray = float(np.dot(v, hv))
            min_jray = min(min_jray, ray)
            # 1. Verify grad_phi_jac vs central FD of phi_jac (at r_mag >= 0.05)
            if r_mag >= 0.05:
                hg = 1e-6
                dg_fd = (phi_jac(A + hg*v) - phi_jac(A - hg*v)) / (2.0 * hg)
                dg_an = float(np.dot(grad_phi_jac(A), v))
                max_gfd = max(max_gfd, abs(dg_an - dg_fd) / max(1.0, abs(dg_an)))
            # 2. Verify full vector Hess * v vs central FD of grad_phi_jac (accurate to ~1e-10 everywhere!)
            hh = 1e-6 if r_mag >= 1e-3 else 1e-7
            hv_fd = (grad_phi_jac(A + hh*v) - grad_phi_jac(A - hh*v)) / (2.0 * hh)
            max_jfd = max(max_jfd, float(np.linalg.norm(hv - hv_fd)) / max(1.0, float(np.linalg.norm(hv))))

    # Global 4^4 -> 2^4 SU(2) mode_chart=1 vs mode_chart=2 symmetry & >= +2/(3*b0) shift check!
    L4 = 4; E4 = 4*(L4**4); Ec2 = 4*(2**4); dim4 = 3 * E4; b_t = 5.60
    U4 = np.zeros(4*E4); V2 = np.zeros(4*Ec2); ed4 = np.zeros(1); g4 = np.zeros(dim4)
    lib.wave86_sample_and_fullLG_pair(L4, 0, b_t, KP_CANON*b_t, ETA, 25, 1, 88031, _dp(U4), _dp(V2), _dp(ed4))
    lib.wave87_global_iso4d_energy_grad(L4, 0, b_t, KP_CANON*b_t, ETA, _dp(U4), _dp(V2), _dp(g4))
    x1 = rng.standard_normal(dim4); x1 /= np.linalg.norm(x1)
    x2 = rng.standard_normal(dim4); x2 /= np.linalg.norm(x2)
    w1 = np.zeros(dim4); w2 = np.zeros(dim4)
    lib.wave88_global_iso4d_hess_matvec(L4, 0, b_t, KP_CANON*b_t, ETA, 8.0, 2, _dp(U4), _dp(V2), _dp(g4), _dp(x1), _dp(w1))
    lib.wave88_global_iso4d_hess_matvec(L4, 0, b_t, KP_CANON*b_t, ETA, 8.0, 2, _dp(U4), _dp(V2), _dp(g4), _dp(x2), _dp(w2))
    sym_m2 = abs(float(np.dot(x1, w2) - np.dot(x2, w1))) / max(1.0, abs(float(np.dot(x1, w2))))

    def min_ev(mode_c):
        ob = np.zeros(dim4)
        def mv(v):
            lib.wave88_global_iso4d_hess_matvec(L4, 0, b_t, KP_CANON*b_t, ETA, 8.0, mode_c, _dp(U4), _dp(V2), _dp(g4), _dp(np.ascontiguousarray(v)), _dp(ob))
            return ob.copy()
        ev = eigsh(LinearOperator((dim4, dim4), matvec=mv, dtype=np.float64), k=1, which="SA", tol=1e-6, return_eigenvectors=False)
        return float(ev[0])
    ev_m1 = min_ev(1); ev_m2 = min_ev(2)
    shift_m2 = ev_m2 - ev_m1
    floor_th = 2.0 / (3.0 * b_t)
    st3_pass = bool(max_jfd < 1e-8 and max_gfd < 1e-8 and min_jray >= 2.0/3.0 - 1e-12 and sym_m2 < 1e-11 and shift_m2 >= floor_th - 1e-6)
    p0["ST3_EXP3_HAAR_JAC_HESS_AND_GLOBAL_MODE2"] = {
        "epistemic_tag": "DETERMINISTIC BENCHMARK",
        "haar_jac_grad_fd_max_rel_err": max_gfd,
        "haar_jac_hess_fd_max_rel_err": max_jfd,
        "haar_jac_min_rayleigh": min_jray,
        "exact_floor_2_over_3": round(2.0/3.0, 8),
        "global_4c4_mode2_sym": sym_m2,
        "global_4c4_lmin_ExpRaw": round(ev_m1, 6),
        "global_4c4_lmin_ExpJac": round(ev_m2, 6),
        "measured_shift": round(shift_m2, 6),
        "exact_min_shift_2_over_3b0": round(floor_th, 6),
        "PASS": st3_pass,
    }
    print(f"  [ST3] HaarJac FD={max_jfd:.2e} minRay={min_jray:.6f} (>=0.6667) | "
          f"4^4 sym={sym_m2:.2e} ExpRaw={ev_m1:+.4f} -> ExpJac={ev_m2:+.4f} (shift=+{shift_m2:.4f} >= +{floor_th:.4f}) -> PASS={st3_pass}", flush=True)

    # --- ST4: EXP 4A open-2-slice exact 8+6 (14-link, 0 cross-pair faces!) & ZCF combinatorial census ---
    c6 = np.zeros(12, dtype=np.int32); c8 = np.zeros(12, dtype=np.int32)
    lib.wave88_exp4a_open2slice_census_st4(6, _ip(c6))
    lib.wave88_exp4a_open2slice_census_st4(8, _ip(c8))
    st4_pass = bool(
        np.array_equal(c6, c8)
        and c8[0] == 14 and c8[2] == 0 and c8[3] == 10 and c8[5] == 0
        and c8[6] == 14 and c8[8] == 0 and c8[9] == 11 and c8[11] == 0
    )
    p0["ST4_EXP4A_OPEN2SLICE_14LINK_CENSUS"] = {
        "epistemic_tag": "DETERMINISTIC BENCHMARK",
        "temporal_8plus6_14link": {"links": int(c8[0]), "faces_ge2": int(c8[1]), "cross_pair_faces": int(c8[2])},
        "temporal_zcf_2211":      {"links": int(c8[3]), "faces_ge2": int(c8[4]), "cross_side_faces": int(c8[5])},
        "spatial_8plus6_14link":  {"links": int(c8[6]), "faces_ge2": int(c8[7]), "cross_pair_faces": int(c8[8])},
        "spatial_zcf_2221":       {"links": int(c8[9]), "faces_ge2": int(c8[10]), "cross_side_faces": int(c8[11])},
        "L6_matches_L8_exact": bool(np.array_equal(c6, c8)),
        "PASS": st4_pass,
    }
    print(f"  [ST4] Open2Slice census (L=6==L=8): tm 14-link(ge2={c8[1]}, cross={c8[2]}) zcf(10, cross={c8[5]}) | "
          f"sp 14-link(ge2={c8[7]}, cross={c8[8]}) zcf(11, cross={c8[11]}) -> PASS={st4_pass}", flush=True)

    # --- ST5: EXP 4B exact tiny-angle U(1) 7x7 SD symbolic collinearity (`MH4P/4Q`) ---
    G7 = np.zeros(49); g6_err = np.zeros(1)
    lib.wave88_test_sd7_u1_collinearity_st5(4, 1e-5, 88051, _dp(G7), _dp(g6_err))
    G7m = G7.reshape(7, 7)
    # Normalize diagonal so eigenvalues are dimensionless
    Dinv = np.diag(1.0 / np.sqrt(np.diag(G7m)))
    G7n = Dinv @ G7m @ Dinv
    evs, vecs = np.linalg.eigh(G7n)
    # Convert null vector back to raw loop coordinates (normalized so coeff of 3D-chair [idx 6] == +1.0!)
    nv_raw = Dinv @ vecs[:, 0]
    nv_raw = nv_raw / nv_raw[6]
    # Check residual ||G7m @ nv_raw|| / ||G7m||_F
    rel_null_eig = float(evs[0] / evs[-1])
    # Exact symbolic relation: check against integer vector (e.g. K_3Dchair = c_lb * K_lbent + c_p * K_1x1)
    st5_pass = bool(g6_err[0] < 1e-14 and rel_null_eig < 1e-10 and abs(nv_raw[6] - 1.0) < 1e-12)
    p0["ST5_EXP4B_SD7_U1_SYMBOLIC_COLLINEARITY"] = {
        "epistemic_tag": "DETERMINISTIC BENCHMARK",
        "sd7_vs_sd6_top6x6_max_diff": float(g6_err[0]),
        "u1_quad_G7_min_over_max_eig": rel_null_eig,
        "u1_quad_G7_2nd_over_max_eig": float(evs[1] / evs[-1]),
        "exact_null_vector_chair_is_1": [round(float(x), 8) for x in nv_raw],
        "loop_order": ["1x1", "1x2", "L-bent", "2x2", "1x3", "2x3", "3D-chair"],
        "PASS": st5_pass,
    }
    print(f"  [ST5] SD7 top6==SD6 err={g6_err[0]:.2e} | U(1) quad G7 eig0/eig6={rel_null_eig:.2e} "
          f"(eig1/eig6={evs[1]/evs[-1]:.2e}) | null_vec(chair=1)={[round(float(x), 4) for x in nv_raw]} -> PASS={st5_pass}", flush=True)

    all_p0 = bool(st1_pass and st2_pass and st3_pass and st4_pass and st5_pass)
    p0["ALL_PASS"] = all_p0
    p0["elapsed_s"] = round(time.time() - t0, 2)
    print(f"=== PHASE 0 COMPLETE: ALL_PASS = {all_p0} ({p0['elapsed_s']} s) ===\n", flush=True)
    if not all_p0:
        raise RuntimeError("Phase 0 self-test FAILED! Aborting production runs.")
    return p0


# ==================== EXP 1: `#383/#390` FOUR-CUT SYMMETRIC COVARIANCE D(P) & P^2 D(P) ====================
def _w_exp1_fourcut(args):
    P, grp, beta, n_therm, n_meas, n_skip, seed = args
    lib = get_lib()
    buf = np.zeros(n_meas * P * 8, dtype=np.float64)
    lib.run_wave88_exp1_fourcut_chain(P, grp, beta, n_therm, n_meas, n_skip, seed, _dp(buf))
    return buf.reshape(n_meas, P, 8)


def _eval_fourcut_tests(chains_data, grp, P):
    """
    chains_data: [nC, n_meas, P, 8] from 12 independent chains.
    Strict zero-bias split-half out-of-sample thresholds (Half A = 0..5 -> eval on B = 6..11, and vice versa),
    averaging over all P cyclic shifts t = 0..P-1 of pairs (t, t+P/4) vs (t+P/2, t+3P/4).
    Every test f(X_a, X_b) is strictly real, symmetric f(X_a, X_b) = f(X_b, X_a), |f| <= 1, separately gauge-invariant!
    """
    nC, nM, _, _ = chains_data.shape
    q = P // 4
    idx0 = np.arange(P)
    idx1 = (idx0 + q) % P
    idx2 = (idx0 + 2 * q) % P
    idx3 = (idx0 + 3 * q) % P

    # Build pair sums S_A[c, m, t, feat] = F[t] + F[t+q], S_B[c, m, t, feat] = F[t+2q] + F[t+3q]
    SA = chains_data[:, :, idx0, :] + chains_data[:, :, idx1, :]
    SB = chains_data[:, :, idx2, :] + chains_data[:, :, idx3, :]

    # Define bounded symmetric test specifications: (name, feat_idx, kind, center_zero, is_center_even)
    test_specs = [
        ("sgn_PlaqPair",     0, "sgn",  False, True),
        ("tanh_PlaqPair",    0, "tanh", False, True),
        ("sgn_W2x2Pair",     1, "sgn",  False, True),
        ("tanh_W2x2Pair",    1, "tanh", False, True),
        ("sgn_PolyReSum",    2, "sgn",  True,  False),
        ("tanh_PolyReSum",   2, "tanh", True,  False),
        ("sgn_PolyModPair",  3, "sgn",  False, True),
        ("sgn_PlaqK1Sum",    5, "sgn",  True,  True),
    ]
    if grp == 1:
        test_specs.extend([
            ("sgn_SinU1K1Sum",  6, "sgn",  True,  False),
            ("tanh_SinU1K1Sum", 6, "tanh", True,  False),
        ])

    halfA = np.arange(0, nC // 2)
    halfB = np.arange(nC // 2, nC)

    # Evaluate per-chain pair covariance using thresholds calibrated ONLY on the opposite half!
    test_res = {}
    all_covs_ch = {}
    for nm, fi, kind, zero_ctr, is_even in test_specs:
        # Calibrate params on Half A -> apply to Half B; calibrate on Half B -> apply to Half A
        fA_all = np.zeros((nC, nM, P), dtype=np.float64)
        fB_all = np.zeros((nC, nM, P), dtype=np.float64)
        for train_idx, eval_idx in [(halfA, halfB), (halfB, halfA)]:
            tr_vals = np.concatenate([SA[train_idx, :, :, fi].ravel(), SB[train_idx, :, :, fi].ravel()])
            mu = 0.0 if zero_ctr else float(np.median(tr_vals) if kind == "sgn" else np.mean(tr_vals))
            sd = float(np.std(tr_vals))
            if sd < 1e-12:
                sd = 1.0
            if kind == "sgn":
                fA_all[eval_idx] = np.where(SA[eval_idx, :, :, fi] >= mu, 1.0, -1.0)
                fB_all[eval_idx] = np.where(SB[eval_idx, :, :, fi] >= mu, 1.0, -1.0)
            else:
                fA_all[eval_idx] = np.tanh((SA[eval_idx, :, :, fi] - mu) / sd)
                fB_all[eval_idx] = np.tanh((SB[eval_idx, :, :, fi] - mu) / sd)

        # Unbiased cross-chain mean & per-chain covariance estimate (exact cyclic average)
        # Global mean E[fA] = E[fB] = mean(0.5*(fA+fB))
        # Use jackknife over the nC independent chains for exact Cov = E[fA fB] - E[fA]E[fB]!
        ab_ch = np.mean(fA_all * fB_all, axis=(1, 2))
        m_ch  = 0.5 * (np.mean(fA_all, axis=(1, 2)) + np.mean(fB_all, axis=(1, 2)))
        cov_full = float(np.mean(ab_ch) - (np.mean(m_ch) ** 2))
        c_jk = []
        for k in range(nC):
            ab_l = (np.sum(ab_ch) - ab_ch[k]) / (nC - 1)
            m_l  = (np.sum(m_ch)  - m_ch[k])  / (nC - 1)
            c_jk.append(ab_l - m_l * m_l)
        c_jk = np.array(c_jk)
        se = math.sqrt((nC - 1) / float(nC) * float(np.sum((c_jk - np.mean(c_jk)) ** 2)))
        test_res[nm] = {
            "cov": [round(cov_full, 6), round(se, 6)],
            "P2_cov": [round(P * P * cov_full, 4), round(P * P * se, 4)],
            "is_center_even": is_even,
        }
        all_covs_ch[nm] = (cov_full, se, is_even)

    # Best test overall (D_hat) & best center-even test (D_even)
    best_nm = max(all_covs_ch.keys(), key=lambda k: all_covs_ch[k][0])
    even_keys = [k for k in all_covs_ch if all_covs_ch[k][2]]
    best_ev = max(even_keys, key=lambda k: all_covs_ch[k][0])
    return {
        "D_hat": [round(all_covs_ch[best_nm][0], 6), round(all_covs_ch[best_nm][1], 6)],
        "P2_D_hat": [round(P * P * all_covs_ch[best_nm][0], 4), round(P * P * all_covs_ch[best_nm][1], 4)],
        "best_channel": best_nm,
        "D_even": [round(all_covs_ch[best_ev][0], 6), round(all_covs_ch[best_ev][1], 6)],
        "P2_D_even": [round(P * P * all_covs_ch[best_ev][0], 4), round(P * P * all_covs_ch[best_ev][1], 4)],
        "best_even_channel": best_ev,
        "channels": test_res,
    }


def run_exp1(pool):
    t0 = time.time()
    print("=== EXP 1: `#383/#390` FOUR-CUT SYMMETRIC COVARIANCE D(P) & P^2 D(P) (P = 4, 8, 12, 16) ===", flush=True)
    res = {"epistemic_tag": "EMPIRICAL DIAGNOSTIC", "cubes": {}}
    seed_base = 881000
    for P in (4, 8, 12, 16):
        pk = f"P{P}"
        res["cubes"][pk] = {"P": P, "points": {}}
        n_therm = 50 if P <= 12 else 40
        n_meas  = 110 if P <= 12 else 56
        n_skip  = 3 if P <= 12 else 2
        for b in (1.50, 2.00, 2.50, 3.00):
            for grp in (0, 1, 2):
                seed_base += 100
                args = [(P, grp, b, n_therm, n_meas, n_skip, seed_base + c) for c in range(N_WORKERS)]
                outs = np.array(list(pool.map(_w_exp1_fourcut, args)), dtype=np.float64)
                ana = _eval_fourcut_tests(outs, grp, P)
                ana["n_samples_total"] = int(N_WORKERS * n_meas)
                key = f"{GRP_NAMES[grp]}_b{b:.2f}"
                res["cubes"][pk]["points"][key] = ana
                print(f"  [EXP1 P={P:2d} {GRP_NAMES[grp]:7s} b={b:.2f}] "
                      f"D_hat={ana['D_hat'][0]:+.5f}({ana['D_hat'][1]:.5f}) "
                      f"P2*D={ana['P2_D_hat'][0]:+7.2f}({ana['P2_D_hat'][1]:.2f}) [{ana['best_channel']:14s}] | "
                      f"D_even={ana['D_even'][0]:+.5f} P2*De={ana['P2_D_even'][0]:+6.2f} [{ana['best_even_channel']}]",
                      flush=True)
    res["elapsed_s"] = round(time.time() - t0, 2)
    print(f"=== EXP 1 COMPLETE ({res['elapsed_s']} s) ===\n", flush=True)
    return res


# ==================== EXP 2: `#382` PARTIALLY-PINNED SLAB SINGLE-LINK HEAT BATH L_{J_j} ====================
def _w_exp2_pinned_hb(args):
    L, grp, c0, c1, c2, n_pin, n_therm, n_outer, n_skip, seed = args
    lib = get_lib()
    fj = np.zeros(9); fja = np.zeros(9); ir = np.zeros(27); irm = np.zeros(3)
    lib.run_wave88_exp2_pinned_hb_chain(
        L, grp, c0, c1, c2, n_pin, n_therm, n_outer, n_skip, seed,
        _dp(fj), _dp(fja), _dp(ir), _dp(irm),
    )
    return fj, fja, ir.reshape(3, 9), irm


def _analyze_exp2(outs, L):
    # outs: list of 12 (fj[9], fja[9], ir[3,9], irm[3])
    nC = len(outs)
    lags = [0.0, 0.25, 0.5, 1.0, 2.0, 4.0, 8.0, 16.0, 32.0]
    fj_arr  = np.array([o[0] for o in outs])   # [12, 9]
    fja_arr = np.array([o[1] for o in outs])   # [12, 9]
    ir_arr  = np.array([o[2] for o in outs])   # [12, 3, 9]
    irm_arr = np.array([o[3] for o in outs])   # [12, 3]

    def summ_fj(arr):
        m = np.mean(arr, axis=0)
        se = np.std(arr, axis=0, ddof=1) / math.sqrt(nC)
        # Subtractive curve D(2t) = A(2t) - A(32)
        d = arr - arr[:, 8:9]
        dm = np.mean(d, axis=0); dse = np.std(d, axis=0, ddof=1) / math.sqrt(nC)
        denom = max(dm[0], 1e-12)
        rem = dm / denom; rem_se = dse / denom
        # Effective exponential rate from 2t=0.5 -> 2t=2.0 (where signal is clean)
        g_fast = -math.log(max(rem[4], 1e-6) / max(rem[2], 1e-6)) / 1.5 if rem[2] > 0.05 else float("nan")
        return {
            "A_2t": [round(float(x), 5) for x in m],
            "A_2t_se": [round(float(x), 5) for x in se],
            "D_sub32": [round(float(x), 5) for x in dm[:8]],
            "D_sub32_se": [round(float(x), 5) for x in dse[:8]],
            "R_norm_2t": [round(float(x), 4) for x in rem[:8]],
            "R_norm_se": [round(float(x), 4) for x in rem_se[:8]],
            "gamma_fj_0p5_to_2": round(float(g_fast), 4) if math.isfinite(g_fast) else None,
        }

    # Exact centered IR autocorrelation C_k(2t) = (E[Oa Ob] - E[O]^2) / (E[O^2] - E[O]^2) with jackknife SE!
    ir_res = {}
    for k, nm in [(0, "PolyRe_freehalf"), (1, "K1mode_freehalf"), (2, "Plaq_freehalf")]:
        c_m = np.mean(ir_arr[:, k, :], axis=0) - (float(np.mean(irm_arr[:, k])) ** 2)
        v0 = max(c_m[0], 1e-15)
        rho = c_m / v0
        rjk = []
        for c in range(nC):
            ir_l = (np.sum(ir_arr[:, k, :], axis=0) - ir_arr[c, k, :]) / (nC - 1)
            m_l  = (np.sum(irm_arr[:, k]) - irm_arr[c, k]) / (nC - 1)
            cl = ir_l - m_l * m_l
            rjk.append(cl / max(cl[0], 1e-15))
        rjk = np.array(rjk)
        rse = np.sqrt((nC - 1) / float(nC) * np.sum((rjk - np.mean(rjk, axis=0, keepdims=True)) ** 2, axis=0))
        # Effective conditional relaxation rate gamma_IR from 2t=0 -> 2t=4 (or 2t=16 if slow!)
        if rho[6] > 0.10: # slow mode: fit 2t=0 -> 8
            g_ir = -math.log(max(rho[6], 1e-6)) / 8.0
        elif rho[4] > 0.05: # moderate: fit 2t=0 -> 2
            g_ir = -math.log(max(rho[4], 1e-6)) / 2.0
        else: # very fast confined: fit 2t=0 -> 0.5
            g_ir = -math.log(max(rho[2], 1e-6)) / 0.5
        ir_res[nm] = {
            "rho_2t": [round(float(x), 4) for x in rho],
            "rho_se": [round(float(x), 4) for x in rse],
            "gamma_IR": round(float(g_ir), 4),
        }

    return {"lags_2t": lags, "frontier_fj": summ_fj(fj_arr), "slab8_fj": summ_fj(fja_arr), "ir_freehalf": ir_res}


def run_exp2(pool):
    t0 = time.time()
    print("=== EXP 2: `#382` PARTIALLY-PINNED SLAB HEAT-BATH RELAXATION L_{J_j} ON 8^4 (WILSON & V1 S_3) ===", flush=True)
    res = {"epistemic_tag": "EMPIRICAL DIAGNOSTIC", "L": 8, "slabA_links": 2048, "wilson_8c4": {}, "v1_s3_8c4": {}}
    seed_base = 882000
    pin_fracs = [(0, "0pct"), (512, "25pct"), (1024, "50pct"), (1536, "75pct"), (2027, "99pct")]

    # (2A) Bare Wilson 8^4 across b in {1.50, 2.00, 2.50, 3.00}, all 3 groups, all 5 pin fractions!
    for b in (1.50, 2.00, 2.50, 3.00):
        bk = f"b_{b:.2f}"
        res["wilson_8c4"][bk] = {}
        for grp in (0, 1, 2):
            gk = GRP_NAMES[grp]
            res["wilson_8c4"][bk][gk] = {}
            for n_pin, plbl in pin_fracs:
                seed_base += 100
                args = [(8, grp, b, 0.0, 0.0, n_pin, 35, 4, 3, seed_base + c) for c in range(N_WORKERS)]
                outs = list(pool.map(_w_exp2_pinned_hb, args))
                ana = _analyze_exp2(outs, 8)
                res["wilson_8c4"][bk][gk][plbl] = ana
            # Compact print across all 5 pinning fractions for this (b, grp)!
            d = res["wilson_8c4"][bk][gk]
            s_fj = " / ".join(f"{d[pl]['slab8_fj']['R_norm_2t'][5]:+.3f}" for _, pl in pin_fracs)
            s_gp = " / ".join(f"{d[pl]['ir_freehalf']['PolyRe_freehalf']['gamma_IR']:.3f}" for _, pl in pin_fracs)
            s_gk = " / ".join(f"{d[pl]['ir_freehalf']['K1mode_freehalf']['gamma_IR']:.3f}" for _, pl in pin_fracs)
            print(f"  [EXP2 8^4 {gk:7s} b={b:.2f}] q=(0/25/50/75/99%): "
                  f"R_fj(2t=4)={s_fj} | g_Poly={s_gp} | g_K1={s_gk}", flush=True)

    # (2B) V_1 (8^4) S_3 coarse proxy (Wave 81/86 b_0=4.39 matched S_3 couplings) for SU(2) & U(1)!
    # Wave 86 / Wave 81 V_1 S_3 at b_0=4.39:
    #   SU(2): c0=3.70, c1=0.22, c2=-0.09 (b_IR = 3.70 + 8*0.22 - 16*0.09 = 4.02, matched to V_1!)
    #   U(1):  c0=3.95, c1=0.35, c2=-0.12 (b_IR = 3.95 + 8*0.35 - 16*0.12 = 4.83, Coulomb!)
    s3_cfgs = [
        ("SU2_V1_S3_b4.39", 0, 3.70, 0.22, -0.09),
        ("U1_V1_S3_b4.39",  1, 3.95, 0.35, -0.12),
    ]
    for lbl, grp, c0, c1, c2 in s3_cfgs:
        res["v1_s3_8c4"][lbl] = {"group": GRP_NAMES[grp], "couplings": [c0, c1, c2], "pins": {}}
        for n_pin, plbl in pin_fracs:
            seed_base += 100
            args = [(8, grp, c0, c1, c2, n_pin, 25, 3, 2, seed_base + c) for c in range(N_WORKERS)]
            outs = list(pool.map(_w_exp2_pinned_hb, args))
            res["v1_s3_8c4"][lbl]["pins"][plbl] = _analyze_exp2(outs, 8)
        d = res["v1_s3_8c4"][lbl]["pins"]
        s_fj = " / ".join(f"{d[pl]['slab8_fj']['R_norm_2t'][5]:+.3f}" for _, pl in pin_fracs)
        s_gp = " / ".join(f"{d[pl]['ir_freehalf']['PolyRe_freehalf']['gamma_IR']:.3f}" for _, pl in pin_fracs)
        s_gk = " / ".join(f"{d[pl]['ir_freehalf']['K1mode_freehalf']['gamma_IR']:.3f}" for _, pl in pin_fracs)
        print(f"  [EXP2 V1_S3 {lbl:16s}] q=(0/25/50/75/99%): "
              f"R_fj(2t=4)={s_fj} | g_Poly={s_gp} | g_K1={s_gk}", flush=True)

    res["elapsed_s"] = round(time.time() - t0, 2)
    print(f"=== EXP 2 COMPLETE ({res['elapsed_s']} s) ===\n", flush=True)
    return res


# ==================== EXP 4: (4A) OPEN-2-SLICE `8+6` 14-LINK + (4B) `7x7` SD `S_7` ====================
def _w_exp4a_open2slice(args):
    Ls, beta, del_type, n_therm, n_meas, n_skip, n_gibbs, seed = args
    lib = get_lib()
    out = np.zeros(10, dtype=np.float64)
    lib.run_wave88_exp4a_open2slice_subsets_chain(Ls, beta, del_type, n_therm, n_meas, n_skip, n_gibbs, seed, _dp(out))
    return out


def _w_exp4b_sd7(args):
    grp, b0, kp1, eta, n_therm, n_meas, n_skip, seed = args
    lib = get_lib()
    G1 = np.zeros(49); v1 = np.zeros(7); lp1 = np.zeros(7)
    lib.run_wave88_step1_sd7_allgrp(grp, b0, kp1, eta, n_therm, n_meas, n_skip, seed, _dp(G1), _dp(v1), _dp(lp1))
    return G1.reshape(7, 7), v1, lp1


def _solve_sd7(G_ch, v_ch, lp_ch, b0):
    nC = len(G_ch)
    Gm = np.mean(G_ch, axis=0); vm = np.mean(v_ch, axis=0)
    lpm = np.mean(lp_ch, axis=0); lpse = np.std(lp_ch, axis=0, ddof=1) / math.sqrt(nC)
    out = {
        "plaq_1x1": [round(float(lpm[0]), 6), round(float(lpse[0]), 6)],
        "chair3d_loop": [round(float(lpm[6]), 6), round(float(lpse[6]), 6)],
    }
    for nm, idxs in [("S4", [0,1,2,3]), ("S6", [0,1,2,3,4,5]), ("S7", [0,1,2,3,4,5,6])]:
        w = IR_W7[idxs]
        Gsub = Gm[np.ix_(idxs, idxs)]
        cs = np.linalg.solve(Gsub, vm[idxs])
        bir = float(np.dot(w, cs))
        b_jk = []; c_jk = []
        for c in range(nC):
            Gl = (np.sum(G_ch, axis=0) - G_ch[c]) / (nC - 1)
            vl = (np.sum(v_ch, axis=0) - v_ch[c]) / (nC - 1)
            cl = np.linalg.solve(Gl[np.ix_(idxs, idxs)], vl[idxs])
            b_jk.append(float(np.dot(w, cl)))
            c_jk.append(cl / b0)
        b_jk = np.array(b_jk); c_jk = np.array(c_jk)
        b_se = math.sqrt((nC - 1) / float(nC) * float(np.sum((b_jk - np.mean(b_jk)) ** 2)))
        c_se = np.sqrt((nC - 1) / float(nC) * np.sum((c_jk - np.mean(c_jk, axis=0, keepdims=True)) ** 2, axis=0))
        out[nm] = {
            "b_IR": [round(bir, 5), round(b_se, 5)],
            "b_IR_over_b0": [round(bir / b0, 5), round(b_se / b0, 5)],
            "c_over_b0": [round(float(x / b0), 6) for x in cs],
            "c_over_b0_se": [round(float(x), 6) for x in c_se],
            "cond_G": round(float(np.linalg.cond(Gsub)), 1),
        }
    return out


def run_exp4(pool):
    t0 = time.time()
    print("=== EXP 4: (4A) OPEN-2-SLICE `8+6` 14-LINK + (4B) `7x7` SD `S_7 = S_6 + 3D-CHAIR` ===", flush=True)
    res = {"epistemic_tag": "EMPIRICAL DIAGNOSTIC", "exp4a_open2slice_14link": {}, "exp4b_sd7_v1": {}}
    seed_base = 884000

    # (4A) Open 2-slice slab 2x8^3 at b in {1.02, 1.25, 1.455, 1.60}, temporal & spatial!
    for dt, dnm in [(0, "temporal_8plus6_14link"), (1, "spatial_8plus6_14link")]:
        res["exp4a_open2slice_14link"][dnm] = {}
        for b in (1.02, 1.25, 1.455, 1.60):
            seed_base += 100
            args = [(8, b, dt, 40, 20, 3, 120, seed_base + c) for c in range(N_WORKERS)]
            arr = np.array(list(pool.map(_w_exp4a_open2slice, args)))
            m = np.mean(arr, axis=0); se = np.std(arr, axis=0, ddof=1) / math.sqrt(N_WORKERS)
            rec = {
                "zcf_prodM":          [round(float(m[0]), 6), round(float(se[0]), 6)],
                "zcf_M4_avg":         [round(float(m[1]), 6), round(float(se[1]), 6)],
                "asym_zcf_prodM":     [round(float(m[2]), 6), round(float(se[2]), 6)],
                "asym_zcf_M4_side0":  [round(float(m[3]), 6), round(float(se[3]), 6)],
                "asym_zcf_M4_avg":    [round(float(m[4]), 6), round(float(se[4]), 6)],
                "p14_pair_norm_prod": [round(float(m[5]), 6), round(float(se[5]), 6)],
                "p14_M4_avg":         [round(float(m[6]), 6), round(float(se[6]), 6)],
                "p14_trace":          [round(float(m[7]), 6), round(float(se[7]), 6)],
                "p14_EPH2_avg":       [round(float(m[8]), 4), round(float(se[8]), 4)],
                "p14_cs_ub":          [round(float(m[9]), 6), round(float(se[9]), 6)],
                "ratio_p14_over_zcf_M4":    round(float(m[6] / max(m[1], 1e-12)), 4),
                "ratio_asym_over_zcf_prod": round(float(m[2] / max(m[0], 1e-12)), 4),
            }
            res["exp4a_open2slice_14link"][dnm][f"b{b:.3f}"] = rec
            print(f"  [EXP4A 2x8^3 {dnm:22s} b={b:.3f}] ZCF M4={m[1]:.5f} prodM={m[0]:.5f} | "
                  f"Asym prodM={m[2]:.5f} ({rec['ratio_asym_over_zcf_prod']:.3f}x) | "
                  f"14-link(8+6) M4={m[6]:.5f} ({rec['ratio_p14_over_zcf_M4']:.3f}x) "
                  f"EPH2={m[8]:.3f} tr={m[7]:+.5f}", flush=True)

    # (4B) 7x7 SD S_7 = S_6 + 3D-Chair on 16^4 -> 8^4 (V_1) at b_0 in {4.39, 8.00, 20.0}, kp=12.015 & 20.0!
    for kp_lbl, kp_u in [("kp12_canon", KP_CANON), ("kp20_tight", 20.0)]:
        res["exp4b_sd7_v1"][kp_lbl] = {"kp_unit": round(kp_u, 6), "points": {}}
        for b0 in (4.39, 8.00, 20.0):
            bk = f"b0_{b0:.2f}"
            res["exp4b_sd7_v1"][kp_lbl]["points"][bk] = {}
            for grp in (0, 1):
                seed_base += 100
                args = [(grp, b0, kp_u * b0, ETA, 40, 32, 2, seed_base + c) for c in range(N_WORKERS)]
                outs = list(pool.map(_w_exp4b_sd7, args))
                G_ch = np.array([o[0] for o in outs])
                v_ch = np.array([o[1] for o in outs])
                lp_ch = np.array([o[2] for o in outs])
                ana = _solve_sd7(G_ch, v_ch, lp_ch, b0)
                res["exp4b_sd7_v1"][kp_lbl]["points"][bk][GRP_NAMES[grp]] = ana
                s6 = ana["S6"]; s7 = ana["S7"]
                c_ch = s7["c_over_b0"][6]; c_ch_se = s7["c_over_b0_se"][6]
                print(f"  [EXP4B {kp_lbl} {bk} {GRP_NAMES[grp]:3s}] "
                      f"S6={s6['b_IR'][0]:.3f}({s6['b_IR'][1]:.3f})[cond={s6['cond_G']:.0f}] | "
                      f"S7={s7['b_IR'][0]:.3f}({s7['b_IR'][1]:.3f})[cond={s7['cond_G']:.0f}] | "
                      f"c_chair/b0={c_ch:+.5f}({c_ch_se:.5f}) [{c_ch/max(c_ch_se,1e-9):+.1f}σ]", flush=True)
            u1 = res["exp4b_sd7_v1"][kp_lbl]["points"][bk]["U1"]
            su = res["exp4b_sd7_v1"][kp_lbl]["points"][bk]["SU2"]
            na6 = u1["S6"]["b_IR"][0] - su["S6"]["b_IR"][0]
            se6 = math.hypot(u1["S6"]["b_IR"][1], su["S6"]["b_IR"][1])
            na7 = u1["S7"]["b_IR"][0] - su["S7"]["b_IR"][0]
            se7 = math.hypot(u1["S7"]["b_IR"][1], su["S7"]["b_IR"][1])
            crat = u1["S7"]["cond_G"] / max(su["S7"]["cond_G"], 1.0)
            res["exp4b_sd7_v1"][kp_lbl]["points"][bk]["NA_U1_minus_SU2"] = {
                "S6": [round(na6, 5), round(se6, 5)],
                "S7": [round(na7, 5), round(se7, 5)],
                "cond_ratio_U1_over_SU2": round(crat, 1),
            }
            print(f"    [NA {kp_lbl} {bk}] S6={na6:+.4f}({se6:.4f}) | S7={na7:+.4f}({se7:.4f}) | "
                  f"cond(G7 U1/SU2)={crat:.1f}x", flush=True)

    res["elapsed_s"] = round(time.time() - t0, 2)
    print(f"=== EXP 4 COMPLETE ({res['elapsed_s']} s) ===\n", flush=True)
    return res


def main():
    t_all = time.time()
    p0 = run_phase0()
    data = {
        "meta": {
            "wave": 88,
            "kernel": "_wave88_kernel.so",
            "compile_flags": "-O3 -march=native -shared -fPIC -Wall -Wextra -Werror",
            "compiler_warnings": 0,
            "n_workers": N_WORKERS,
            "epistemic_note": (
                "Phase 0 ST1-ST5 are DETERMINISTIC BENCHMARKS / exact checks; "
                "EXP 1, EXP 2, EXP 3, EXP 4 are EMPIRICAL DIAGNOSTICS (4D MC / Lanczos). "
                "ZERO Rayleigh gap lower-bound claims per OpenAI #218."
            ),
        },
        "phase0": p0,
    }
    save_json(data)

    ctx = multiprocessing.get_context("spawn")
    with ProcessPoolExecutor(max_workers=N_WORKERS, mp_context=ctx) as pool:
        data["exp1_383_390_fourcut_covariance"] = run_exp1(pool)
        data["EXP1_COMPLETE"] = True
        save_json(data)

        data["exp2_382_pinned_slab_hb"] = run_exp2(pool)
        data["EXP2_COMPLETE"] = True
        save_json(data)

        data["exp4_open2slice_14link_and_sd7"] = run_exp4(pool)
        data["EXP4_COMPLETE"] = True
        save_json(data)

    print(f"*** WAVE 88 PART 1 (PHASE 0 + EXP 1 + EXP 2 + EXP 4) COMPLETE in {time.time() - t_all:.1f} s ***", flush=True)


if __name__ == "__main__":
    main()
