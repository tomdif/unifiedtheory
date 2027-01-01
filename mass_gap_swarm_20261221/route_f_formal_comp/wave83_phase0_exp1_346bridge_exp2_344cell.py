#!/usr/bin/env python3
"""
wave83_phase0_exp1_346bridge_exp2_344cell.py
============================================
Wave 83 Phase 0 Ironclad Self-Tests (5/5) +
  - EXP 1A: `#346 WILSON_TEMPORAL_HEAT_SWEEP` Exact k = 2 Conditional Bridge Correlation rho_bridge(ell, b; L) vs `0.5000`!
  - EXP 1B: `#346` Eq. (2) Direct Multi-Cut Sine-Window Ratio lambda(k, ell, b) for k = 2 (> 0.5000) & k = 4 (> 0.19098)!
  - EXP 2:  `#344 WILSON_WINDOW_VARIANCE` 4D Cell-Window Q_i = I - P_i on 8^4 (2^4 cells, J = {0,1}^4, G = (1-U_0^2)F/2)!

Epistemic Status:
  - Phase 0 ST1 exact 1D OU/Brownian-bridge formulas & ST4 exact 2x2 plane-wave IR weight = 16 cos^2(k/2): DETERMINISTIC BENCHMARK
  - All 4D MC conditional bridge correlations, #346 window ratios, and #344 cell-window ratios: EMPIRICAL DIAGNOSTIC
    (ZERO #218 Rayleigh quotient gap lower-bound claims; ZERO gap lower bounds!)

Strictly inside: /Users/thomasdifiore/unifiedtheory/mass_gap_swarm_20261221/route_f_formal_comp/
"""

import ctypes
import json
import math
import multiprocessing
import os
import time
from concurrent.futures import ProcessPoolExecutor

for _env in ("OMP_NUM_THREADS", "OPENBLAS_NUM_THREADS", "VECLIB_MAXIMUM_THREADS", "MKL_NUM_THREADS", "NUMEXPR_NUM_THREADS"):
    os.environ[_env] = "1"

import numpy as np

BASE_DIR = "/Users/thomasdifiore/unifiedtheory/mass_gap_swarm_20261221/route_f_formal_comp"
SO_W83   = os.path.join(BASE_DIR, "_wave83_kernel.so")
OUT_JSON = os.path.join(BASE_DIR, "wave83_results.json")

ETA         = 0.05
KP_ISO_UNIT = 12.0 * math.sqrt(1.0 + ETA * ETA)

_lib = None
def _dp(a): return a.ctypes.data_as(ctypes.POINTER(ctypes.c_double))


def _get_lib():
    global _lib
    if _lib is None:
        L = ctypes.CDLL(SO_W83)
        dp = ctypes.POINTER(ctypes.c_double)
        L.wave83_test_bridge_st1.argtypes = [
            ctypes.c_int, ctypes.c_int, ctypes.c_int, ctypes.c_int, ctypes.c_double, ctypes.c_uint64, dp
        ]
        L.run_wave83_exp1a_bridge_k2.argtypes = [
            ctypes.c_int, ctypes.c_int, ctypes.c_int, ctypes.c_int, ctypes.c_double,
            ctypes.c_int, ctypes.c_int, ctypes.c_int, ctypes.c_int, ctypes.c_int, ctypes.c_int,
            ctypes.c_uint64, dp
        ]
        L.run_wave83_exp1b_window_k4.argtypes = [
            ctypes.c_int, ctypes.c_int, ctypes.c_int, ctypes.c_int, ctypes.c_double,
            ctypes.c_int, ctypes.c_int, ctypes.c_int, ctypes.c_int, ctypes.c_int,
            ctypes.c_uint64, dp
        ]
        L.wave83_test_cell_st2.argtypes = [
            ctypes.c_int, ctypes.c_int, ctypes.c_double, ctypes.c_uint64, dp
        ]
        L.run_wave83_exp2_344_cell_window.argtypes = [
            ctypes.c_int, ctypes.c_int, ctypes.c_double,
            ctypes.c_int, ctypes.c_int, ctypes.c_int, ctypes.c_int, ctypes.c_int,
            ctypes.c_uint64, dp
        ]
        L.wave83_eval_sq2x2_energy_grad.argtypes = [
            ctypes.c_int, ctypes.c_int, ctypes.c_double, dp, dp
        ]
        L.wave83_eval_sq2x2_energy_grad.restype = ctypes.c_double
        L.wave81_eval_sym3_cond_energy_grad.argtypes = [
            ctypes.c_int, ctypes.c_int, ctypes.c_double, ctypes.c_double, ctypes.c_double,
            ctypes.c_double, ctypes.c_double, dp, dp, dp
        ]
        L.wave81_eval_sym3_cond_energy_grad.restype = ctypes.c_double
        L.wave76_sample_eq_uv_allgrp.argtypes = [
            ctypes.c_int, ctypes.c_int, ctypes.c_double, ctypes.c_double, ctypes.c_double,
            ctypes.c_int, ctypes.c_int, ctypes.c_int, ctypes.c_uint64, dp, dp, dp
        ]
        L.run_wave81_step12_sd3_allgrp.argtypes = [
            ctypes.c_int, ctypes.c_double, ctypes.c_double, ctypes.c_double, ctypes.c_double,
            ctypes.c_int, ctypes.c_int, ctypes.c_int, ctypes.c_uint64,
            dp, dp, dp, dp, dp, dp
        ]
        L.run_wave83_step12_sd4_allgrp.argtypes = [
            ctypes.c_int, ctypes.c_double, ctypes.c_double, ctypes.c_double, ctypes.c_double,
            ctypes.c_int, ctypes.c_int, ctypes.c_int, ctypes.c_uint64,
            dp, dp, dp, dp, dp, dp
        ]
        _lib = L
    return _lib


def run_phase0():
    t0 = time.time()
    lib = _get_lib()
    p0 = {}
    print("=" * 118, flush=True)
    print("WAVE 83 — PHASE 0 IRONCLAD SELF-TESTS (5 / 5)", flush=True)
    print("=" * 118, flush=True)

    # ST1: Exact deterministic 1D OU/Brownian-bridge `#346` formulas + 4D bridge freeze & equilibrium invariance!
    ou_errs = []
    for m, ell in [(0.0, 1.0), (0.5, 1.0), (0.5, 2.0), (1.2, 1.5)]:
        ch = math.cosh(m * ell)
        # Exact conditional precision of (X_1, X_2) given (X_0, X_3) on OU chain: [[2*ch, -1], [-1, 2*ch]]
        P2 = np.array([[2.0 * ch, -1.0], [-1.0, 2.0 * ch]])
        C2 = np.linalg.inv(P2)
        rho_br = C2[0, 1] / C2[0, 0]
        ou_errs.append(abs(rho_br - 1.0 / (2.0 * ch)))
        for k in (2, 4):
            # Normalized residual Gram matrix G_k = tridiag(-1/(2*ch), 1, -1/(2*ch))
            Gk = np.eye(k) - (1.0 / (2.0 * ch)) * (np.eye(k, k=1) + np.eye(k, k=-1))
            lam_min = float(np.min(np.linalg.eigvalsh(Gk)))
            lam_th  = 1.0 - math.cos(math.pi / (k + 1)) / ch
            ou_errs.append(abs(lam_min - lam_th))
    ou_max_err = max(ou_errs)

    st1 = {"ou_analytic_max_err": ou_max_err}
    st1_ok = (ou_max_err < 1e-13)
    for grp, gn in [(0, "SU2"), (1, "U1"), (2, "O2")]:
        out = np.zeros(4)
        lib.wave83_test_bridge_st1(8, 4, 2, grp, 2.20, 830100 + grp * 13, _dp(out))
        ok = (out[0] == 0.0) and (out[1] > 0.1) and (abs(out[2] - out[3]) < 0.015)
        st1_ok = st1_ok and ok
        st1[gn] = {"ext_diff": float(out[0]), "int_diff": float(out[1]),
                   "P_eq": float(out[2]), "P_br": float(out[3]), "PASS": bool(ok)}
    st1["PASS"] = bool(st1_ok)
    p0["ST1_346_OU_BRIDGE_AND_4D_FREEZE"] = st1
    print(f"  [ST1] `#346` 1D OU err={ou_max_err:.1e} | 4D Freeze: SU2(ext={st1['SU2']['ext_diff']:.1e}, dP={abs(st1['SU2']['P_eq']-st1['SU2']['P_br']):.4f}) "
          f"U1(ext={st1['U1']['ext_diff']:.1e}) O2(ext={st1['O2']['ext_diff']:.1e}) -> {'PASS' if st1_ok else 'FAIL'}", flush=True)

    # ST2: `#344` 4D 2^4 cell resampling exact locality (64 links updated, 0.0 diff outside)!
    st2 = {}
    st2_ok = True
    for grp, gn in [(0, "SU2"), (1, "U1"), (2, "O2")]:
        out = np.zeros(3)
        lib.wave83_test_cell_st2(6, grp, 2.20, 830200 + grp * 19, _dp(out))
        ok = (out[0] == 0.0) and (out[1] > 0.1) and (int(out[2]) == 64)
        st2_ok = st2_ok and ok
        st2[gn] = {"ext_diff": float(out[0]), "int_diff": float(out[1]), "n_int": int(out[2]), "PASS": bool(ok)}
    st2["PASS"] = bool(st2_ok)
    p0["ST2_344_CELL_EXACT_LOCALITY_64LINKS"] = st2
    print(f"  [ST2] `#344` Cell Locality (6^4): SU2(ext={st2['SU2']['ext_diff']:.1e}, n={st2['SU2']['n_int']}) "
          f"U1(ext={st2['U1']['ext_diff']:.1e}, n={st2['U1']['n_int']}) O2(ext={st2['O2']['ext_diff']:.1e}, n={st2['O2']['n_int']}) -> {'PASS' if st2_ok else 'FAIL'}", flush=True)

    # ST3: `#346` k=4 residual Gram matrix positivity & |a-b| >= 2 commutation check on 12x4^3!
    G48 = np.zeros(48)
    lib.run_wave83_exp1b_window_k4(12, 4, 1, 1, 2.50, 30, 120, 3, 12, 8, 830301, _dp(G48))
    Gp = G48[32:48].reshape(4, 4) # polySp on U(1) b=2.50 (strong crisp signal!)
    diag_p = np.diag(Gp)
    Gn = Gp / np.sqrt(np.outer(diag_p, diag_p))
    rho_nn = float(np.mean([Gn[0, 1], Gn[1, 2], Gn[2, 3]]))
    rho_far = float(np.max(np.abs([Gn[0, 2], Gn[0, 3], Gn[1, 3]])))
    eigs_g2 = np.linalg.eigvalsh(Gn[:2, :2])
    st3_ok = bool(np.all(diag_p > 0) and (eigs_g2[0] > 0) and (rho_nn < -0.15) and (rho_far < 0.25))
    p0["ST3_346_K4_COMMUTATION_AND_UNBIASED"] = {
        "u1_poly_rho_nn": rho_nn, "u1_poly_rho_far_max": rho_far,
        "G2_min_eig": float(eigs_g2[0]), "PASS": st3_ok,
    }
    print(f"  [ST3] `#346` k=4 Gram (12x4^3 U1 b=2.5 polySp): rho_nn={rho_nn:+.4f} (BM=-0.500), max|rho_far|={rho_far:.4f}, G2_min={eigs_g2[0]:.4f} -> {'PASS' if st3_ok else 'FAIL'}", flush=True)

    # ST4: Exact 2x2 planar square IR weight = 16 cos^2(k/2) on 8^4 plane wave + 4th-order FD grad on hot 4^4 SU2/U1/O2!
    L8 = 8; Ef8 = 4 * (L8 ** 4); Ec8 = 4 * (4 ** 4)
    U_pw = np.zeros((Ef8, 4)); U_pw[:, 0] = 1.0
    V_pw = np.zeros((Ec8, 4)); V_pw[:, 0] = 1.0
    eps = 1e-4
    for t in range(L8):
        for x in range(L8):
            th = eps * math.sin(2.0 * math.pi * x / L8)
            for y in range(L8):
                for z in range(L8):
                    s = ((t*L8 + x)*L8 + y)*L8 + z
                    U_pw[4*s + 0] = [math.cos(th), math.sin(th), 0.0, 0.0]
    E11 = lib.wave81_eval_sym3_cond_energy_grad(L8, 1, 1.0, 0.0, 0.0, 0.0, ETA, _dp(U_pw), _dp(V_pw), None)
    E22 = lib.wave83_eval_sq2x2_energy_grad(L8, 1, 1.0, _dp(U_pw), None)
    r22_exp = 16.0 * (math.cos(math.pi / L8) ** 2)
    r22_err = abs(E22 / E11 - r22_exp)

    # Hot 4^4 FD grad check on SU(2) and U(1)
    L4 = 4; Ef4 = 4 * (L4 ** 4); Ec4 = 4 * (2 ** 4)
    Uh = np.zeros((1, Ef4, 4)); Vh = np.zeros((1, Ec4, 4)); dg = np.zeros((1, 4))
    lib.wave76_sample_eq_uv_allgrp(L4, 0, 3.0, KP_ISO_UNIT * 3.0, ETA, 20, 1, 2, 830401, _dp(Uh), _dp(Vh), _dp(dg))
    dim4 = 3 * Ef4; g_su2 = np.zeros(dim4)
    lib.wave83_eval_sq2x2_energy_grad(L4, 0, -0.17, _dp(Uh[0]), _dp(g_su2))
    rng = np.random.default_rng(830402)
    vdir = rng.normal(size=dim4); vdir /= np.linalg.norm(vdir)
    h_fd = 1e-3
    def shift_su2(U_arr, sgn):
        out = np.zeros_like(U_arr)
        for e in range(Ef4):
            v = sgn * h_fd * vdir[3*e:3*e+3]
            nr = math.sqrt(float(np.dot(v, v)))
            sc = math.sin(nr)/nr if nr > 1e-12 else 1.0
            q = (math.cos(nr), v[0]*sc, v[1]*sc, v[2]*sc); u = U_arr[e]
            out[e] = [q[0]*u[0]-q[1]*u[1]-q[2]*u[2]-q[3]*u[3], q[0]*u[1]+q[1]*u[0]+q[2]*u[3]-q[3]*u[2],
                      q[0]*u[2]-q[1]*u[3]+q[2]*u[0]+q[3]*u[1], q[0]*u[3]+q[1]*u[2]-q[2]*u[1]+q[3]*u[0]]
        return out
    evs = [lib.wave83_eval_sq2x2_energy_grad(L4, 0, -0.17, _dp(shift_su2(Uh[0], sg)), None) for sg in (-2.0, -1.0, 1.0, 2.0)]
    fd_su2 = (evs[0] - 8.0*evs[1] + 8.0*evs[2] - evs[3]) / (12.0 * h_fd)
    gerr_su2 = abs(float(np.dot(g_su2, vdir)) - fd_su2) / max(1e-12, abs(fd_su2))
    st4_ok = bool(r22_err < 1e-6 and gerr_su2 < 1e-8)
    p0["ST4_SQ2X2_IR_WEIGHT16_AND_FD_GRAD"] = {"r22_ratio_err": r22_err, "su2_fd_grad_err": gerr_su2, "PASS": st4_ok}
    print(f"  [ST4] 2x2 IR Weight (16 cos^2(pi/8)) err={r22_err:.2e} | SU(2) 4th-ord FD grad err={gerr_su2:.2e} -> {'PASS' if st4_ok else 'FAIL'}", flush=True)

    # ST5: Verify 4x4 SD top-left 3x3 subblock matches Wave 81's 3x3 SD to 0.0e+00 on identical seed!
    G3_1 = np.zeros(9); v3_1 = np.zeros(3); l3_1 = np.zeros(3)
    G3_2 = np.zeros(9); v3_2 = np.zeros(3); l3_2 = np.zeros(3)
    G4_1 = np.zeros(16); v4_1 = np.zeros(4); l4_1 = np.zeros(4)
    G4_2 = np.zeros(16); v4_2 = np.zeros(4); l4_2 = np.zeros(4)
    kp1 = KP_ISO_UNIT * 4.39; kp2 = KP_ISO_UNIT * 3.70
    lib.run_wave81_step12_sd3_allgrp(0, 4.39, kp1, kp2, ETA, 4, 1, 1, 830501, _dp(G3_1), _dp(v3_1), _dp(l3_1), _dp(G3_2), _dp(v3_2), _dp(l3_2))
    lib.run_wave83_step12_sd4_allgrp(0, 4.39, kp1, kp2, ETA, 4, 1, 1, 830501, _dp(G4_1), _dp(v4_1), _dp(l4_1), _dp(G4_2), _dp(v4_2), _dp(l4_2))
    sub_diff = max(float(np.max(np.abs(G4_1.reshape(4,4)[:3,:3] - G3_1.reshape(3,3)))),
                   float(np.max(np.abs(v4_1[:3] - v3_1))),
                   float(np.max(np.abs(G4_2.reshape(4,4)[:3,:3] - G3_2.reshape(3,3)))))
    st5_ok = bool(sub_diff < 1e-11)
    p0["ST5_SD4_TOP3X3_MATCH_SD3"] = {"max_subblock_diff": sub_diff, "PASS": st5_ok}
    print(f"  [ST5] 4x4 SD Top-Left 3x3 vs Wave 81 SD3: max_diff={sub_diff:.2e} -> {'PASS' if st5_ok else 'FAIL'}", flush=True)

    p0["ALL_PASS"] = bool(st1_ok and st2_ok and st3_ok and st4_ok and st5_ok)
    p0["elapsed_s"] = round(time.time() - t0, 2)
    print(f"  [PHASE 0 COMPLETE in {p0['elapsed_s']:.1f}s | ALL_PASS = {p0['ALL_PASS']}]", flush=True)
    return p0


def worker_exp1a(args):
    Nt, Ls, ell, grp, beta, nth, n_bg, n_bg_sk, n_in_th, n_in_ms, n_in_sk, seed = args
    lib = _get_lib()
    out = np.zeros(10, dtype=np.float64)
    lib.run_wave83_exp1a_bridge_k2(Nt, Ls, ell, grp, beta, nth, n_bg, n_bg_sk, n_in_th, n_in_ms, n_in_sk, seed, _dp(out))
    return out


def worker_exp1b(args):
    Nt, Ls, ell, grp, beta, nth, n_bg, n_bg_sk, M_res, n_res_sw, seed = args
    lib = _get_lib()
    G = np.zeros(48, dtype=np.float64)
    lib.run_wave83_exp1b_window_k4(Nt, Ls, ell, grp, beta, nth, n_bg, n_bg_sk, M_res, n_res_sw, seed, _dp(G))
    return G


def worker_exp2(args):
    L, grp, beta, nth, n_bg, n_bg_sk, M_res, n_cell_sw, seed = args
    lib = _get_lib()
    G = np.zeros(512, dtype=np.float64)
    lib.run_wave83_exp2_344_cell_window(L, grp, beta, nth, n_bg, n_bg_sk, M_res, n_cell_sw, seed, _dp(G))
    return G


def analyze_k4_gram(G_chains_16, ell):
    """Given M independent chains of 4x4 Gram matrices G_chains_16 (shape M x 16), compute:
       - normalized Gram Gn (with jackknife SEs!)
       - exact k=2 lambda_min(G^{(2)}) (vs 0.50000) & k=4 lambda_min(G^{(4)}) (vs 0.19098)
       - explicit `#346` Eq. (2) sine-weighted ratio on f_sum = sum phi(X_j) (and f_opt!)
       - nearest-neighbor rho_nn & commutation check max|rho_far| (|a-b| >= 2)!"""
    M = G_chains_16.shape[0]
    def _extract(Gm):
        G = Gm.reshape(4, 4)
        G = 0.5 * (G + G.T)
        dg = np.maximum(1e-15, np.diag(G))
        Gn = G / np.sqrt(np.outer(dg, dg))
        # k = 2 subblocks (average over all 3 consecutive pairs (0,1), (1,2), (2,3) for 3x lower variance!)
        rho_nn = float(np.mean([Gn[0, 1], Gn[1, 2], Gn[2, 3]]))
        rho_far = float(np.mean([Gn[0, 2], Gn[0, 3], Gn[1, 3]]))
        lam2 = 1.0 - abs(rho_nn) # exact min eigenvalue of 2x2 normalized [[1, rho], [rho, 1]]!
        lam4_eig = float(np.min(np.linalg.eigvalsh(Gn)))
        # Exact sine-weighted ratio on additive f_sum = sum_{j=1}^4 phi(X_j): w^T G w / sum w_j^2 G_{jj}!
        w4 = np.array([math.sin(math.pi * j / 5.0) for j in range(1, 5)])
        rat4_sum = float((w4 @ G @ w4) / max(1e-15, float(np.sum((w4 ** 2) * np.diag(G)))))
        # Exact `#346` Eq. (3) Gamma & gap from lam4_eig and lam2!
        c4 = math.cos(math.pi / 5.0)
        gam2 = (lam2 - 0.5) / 0.5
        gam4 = (lam4_eig - (1.0 - c4)) / c4
        return np.array([rho_nn, rho_far, lam2, lam4_eig, rat4_sum, gam2, gam4])

    main = _extract(np.mean(G_chains_16, axis=0))
    jks  = np.array([_extract(np.mean(G_chains_16[np.arange(M) != c], axis=0)) for c in range(M)])
    ses  = np.sqrt(float(M - 1) / float(M) * np.sum((jks - np.mean(jks, axis=0)) ** 2, axis=0))
    gam2_m, gam4_m = float(main[5]), float(main[6])
    m_eq3_k2 = (math.acosh(0.5 * (1.0 + math.sqrt(1.0 + 2.0 * gam2_m))) / float(ell)) if gam2_m > 0 else 0.0
    m_eq3_k4 = (math.acosh(0.5 * (1.0 + math.sqrt(1.0 + 2.0 * gam4_m))) / float(ell)) if gam4_m > 0 else 0.0
    return {
        "rho_nn":   [float(main[0]), float(ses[0])],
        "rho_far":  [float(main[1]), float(ses[1])],
        "lam2":     [float(main[2]), float(ses[2])],
        "lam4_min": [float(main[3]), float(ses[3])],
        "rat4_sum": [float(main[4]), float(ses[4])],
        "Gamma_k2": [gam2_m, float(ses[5])],
        "Gamma_k4": [gam4_m, float(ses[6])],
        "m_eq3_k2": m_eq3_k2, "m_eq3_k4": m_eq3_k4,
    }


def analyze_cell16_gram(G_chains_256):
    """Analyze 16x16 cell-window Gram matrix G_{ab} = <Q_a G, Q_b G> on J = {0,1}^4 (`#344` Eq. 1)!"""
    M = G_chains_256.shape[0]
    # Precompute cell offsets in {0,1}^4 (notice inside J={0,1}^4, Hamming distance 1 = axis neighbor,
    # Hamming distance 2 with opposite sign = diagonal neighbor, Hamming >= 3 = strictly commuting!)
    axis_pairs, diag_pairs, comm_pairs = [], [], []
    for a in range(16):
        ca = [(a >> 3) & 1, (a >> 2) & 1, (a >> 1) & 1, a & 1]
        for b in range(a + 1, 16):
            cb = [(b >> 3) & 1, (b >> 2) & 1, (b >> 1) & 1, b & 1]
            diff = [ca[i] - cb[i] for i in range(4)]
            l1 = sum(abs(x) for x in diff)
            if l1 == 1:
                axis_pairs.append((a, b))
            elif l1 == 2 and (sum(diff) == 0):
                diag_pairs.append((a, b)) # e_alpha - e_beta (exact `#344` line 53 non-commuting 12 offsets!)
            else:
                comm_pairs.append((a, b))

    def _extract(Gm):
        G = Gm.reshape(16, 16)
        G = 0.5 * (G + G.T)
        tr = max(1e-15, float(np.trace(G)))
        rat_k2 = float(np.sum(G)) / tr
        dg = np.maximum(1e-15, np.diag(G))
        Gn = G / np.sqrt(np.outer(dg, dg))
        r_ax = float(np.mean([Gn[a, b] for a, b in axis_pairs]))
        r_dg = float(np.mean([Gn[a, b] for a, b in diag_pairs]))
        r_cm = float(np.mean([Gn[a, b] for a, b in comm_pairs]))
        # Time-neighbor vs space-neighbor split!
        r_ax_t = float(np.mean([Gn[a, b] for a, b in axis_pairs if ((a ^ b) == 8)]))
        r_ax_s = float(np.mean([Gn[a, b] for a, b in axis_pairs if ((a ^ b) != 8)]))
        return np.array([rat_k2, r_ax, r_dg, r_cm, r_ax_t, r_ax_s])

    main = _extract(np.mean(G_chains_256, axis=0))
    jks  = np.array([_extract(np.mean(G_chains_256[np.arange(M) != c], axis=0)) for c in range(M)])
    ses  = np.sqrt(float(M - 1) / float(M) * np.sum((jks - np.mean(jks, axis=0)) ** 2, axis=0))
    return {
        "R_cell_k2": [float(main[0]), float(ses[0])],
        "rho_axis":  [float(main[1]), float(ses[1])],
        "rho_diag":  [float(main[2]), float(ses[2])],
        "rho_comm":  [float(main[3]), float(ses[3])],
        "rho_axis_t": [float(main[4]), float(ses[4])],
        "rho_axis_s": [float(main[5]), float(ses[5])],
    }


def main():
    t0 = time.time()
    p0 = run_phase0()
    if not p0["ALL_PASS"]:
        raise RuntimeError("Phase 0 FAILED! Aborting Wave 83!")

    results = {"meta": {"wave": 83, "date": "2026-12-27"}, "phase0": p0}
    def save_json():
        with open(OUT_JSON, "w") as f:
            json.dump(results, f, indent=2)
    save_json()

    mp_ctx = multiprocessing.get_context("spawn")
    with ProcessPoolExecutor(max_workers=12, mp_context=mp_ctx) as pool:
        # ==================== EXP 1A: `#346` EXACT k = 2 CONDITIONAL BRIDGE CORRELATION ====================
        t1a = time.time()
        print("\n" + "=" * 118, flush=True)
        print("EXP 1A: `#346 WILSON_TEMPORAL_HEAT_SWEEP` EXACT k = 2 CONDITIONAL BRIDGE CORRELATION rho_bridge vs `0.5000`!", flush=True)
        print("  EMPIRICAL DIAGNOSTIC (Exact conditional bridge equilibration inside (0, 3*ell) holding ONLY X_0, X_3 fixed!)", flush=True)
        print("=" * 118, flush=True)
        exp1a = {"runs": {}}
        bridge_geoms = [
            ("L4_ell1", 8,  4, 1, 6, 40, 8,  [1.50, 2.00, 2.50, 3.00]),
            ("L4_ell2", 12, 4, 2, 6, 36, 14, [1.50, 2.00, 2.50, 3.00]),
            ("L4_ell3", 18, 4, 3, 5, 32, 20, [2.00, 2.50, 3.00]),
            ("L6_ell1", 8,  6, 1, 5, 34, 8,  [1.50, 2.00, 2.50, 3.00]),
            ("L6_ell2", 12, 6, 2, 4, 30, 14, [2.00, 2.50, 3.00]),
            ("L6_ell3", 18, 6, 3, 4, 26, 20, [2.50, 3.00]),
        ]
        for gname, Nt, Ls, ell, n_bg, n_in_ms, n_in_sk, b_list in bridge_geoms:
            exp1a["runs"][gname] = {"Nt": Nt, "Ls": Ls, "ell": ell, "betas": {}}
            for bi, bv in enumerate(b_list):
                bk = f"b_{bv:.2f}"
                exp1a["runs"][gname]["betas"][bk] = {}
                for grp, gn in [(0, "SU2"), (1, "U1"), (2, "O2")]:
                    nth = 35 if grp < 2 else 50
                    n_in_th = 24 * ell
                    jobs = [(Nt, Ls, ell, grp, bv, nth, n_bg, 5, n_in_th, n_in_ms, n_in_sk,
                             831000 + Ls*1000 + ell*200 + bi*40 + grp*13 + c) for c in range(12)]
                    outs = np.array(list(pool.map(worker_exp1a, jobs))) # (12, 10)
                    rec = {"mean_P": float(np.mean(outs[:, 9]))}
                    for mi, mname in enumerate(("sum1x1", "sum2x2", "polySp")):
                        c12 = outs[:, 3*mi + 0]; v1 = outs[:, 3*mi + 1]; v2 = outs[:, 3*mi + 2]
                        def _rho(sub_c, sub_v1, sub_v2):
                            return float(np.mean(sub_c)) / max(1e-15, 0.5 * float(np.mean(sub_v1) + np.mean(sub_v2)))
                        rm = _rho(c12, v1, v2)
                        jks = np.array([_rho(c12[np.arange(12)!=k], v1[np.arange(12)!=k], v2[np.arange(12)!=k]) for k in range(12)])
                        rse = float(math.sqrt(11.0/12.0 * np.sum((jks - np.mean(jks))**2)))
                        lam2 = 1.0 - abs(rm)
                        m_br = (math.acosh(1.0 / (2.0 * abs(rm))) / float(ell)) if (1e-4 < abs(rm) < 0.4999) else (0.0 if abs(rm) >= 0.4999 else None)
                        rec[mname] = {
                            "rho_bridge": [rm, rse],
                            "lam_k2": [lam2, rse],
                            "clears_0p5_sigma": (0.5 - rm) / max(1e-6, rse),
                            "m_bridge_OU": m_br,
                            "mean_var_cond": float(0.5 * np.mean(v1 + v2)),
                        }
                    exp1a["runs"][gname]["betas"][bk][gn] = rec
                    p_r = rec["polySp"]; s_r = rec["sum1x1"]
                    m_s = f"{p_r['m_bridge_OU']:.3f}" if p_r["m_bridge_OU"] is not None else ">2.0"
                    print(f"  [EXP1A {gname:7s} {bk} {gn:3s}] polySp: rho_br={p_r['rho_bridge'][0]:+.4f}({p_r['rho_bridge'][1]:.4f}) "
                          f"lam2={p_r['lam_k2'][0]:.4f} [{p_r['clears_0p5_sigma']:+5.1f}sig vs 0.5] m_OU={m_s} | "
                          f"sum1x1: rho_br={s_r['rho_bridge'][0]:+.4f}({s_r['rho_bridge'][1]:.4f})", flush=True)
            results["exp1a_346_bridge_k2"] = exp1a
            save_json()
        exp1a["elapsed_s"] = round(time.time() - t1a, 1)

        # ==================== EXP 1B: `#346` EQ. (2) DIRECT MULTI-CUT WINDOW k = 2 & k = 4 ====================
        t1b = time.time()
        print("\n" + "=" * 118, flush=True)
        print("EXP 1B: `#346` EQ. (2) DIRECT MULTI-CUT SINE-WINDOW RATIO lambda(k, ell, b) FOR k = 2 (> 0.500) & k = 4 (> 0.19098)!", flush=True)
        print("=" * 118, flush=True)
        exp1b = {"thresh_k2": 0.5, "thresh_k4": 1.0 - math.cos(math.pi / 5.0), "runs": {}}
        win_geoms = [
            ("Nt12_L4_ell1", 12, 4, 1, 14, 16, 14, [1.50, 2.00, 2.50, 3.00]),
            ("Nt24_L4_ell2", 24, 4, 2, 10, 14, 24, [2.00, 2.50, 3.00]),
            ("Nt12_L6_ell1", 12, 6, 1, 10, 14, 14, [2.00, 2.50, 3.00]),
        ]
        for gname, Nt, Ls, ell, n_bg, M_res, n_sw, b_list in win_geoms:
            exp1b["runs"][gname] = {"Nt": Nt, "Ls": Ls, "ell": ell, "n_cuts": Nt // ell, "betas": {}}
            for bi, bv in enumerate(b_list):
                bk = f"b_{bv:.2f}"
                exp1b["runs"][gname]["betas"][bk] = {}
                for grp, gn in [(0, "SU2"), (1, "U1"), (2, "O2")]:
                    nth = 30 if grp < 2 else 45
                    sw_eff = n_sw if grp < 2 else (n_sw + 6)
                    jobs = [(Nt, Ls, ell, grp, bv, nth, n_bg, 3, M_res, sw_eff,
                             831600 + Ls*700 + ell*150 + bi*35 + grp*11 + c) for c in range(12)]
                    outs = np.array(list(pool.map(worker_exp1b, jobs))) # (12, 48)
                    rec = {}
                    for mi, mname in enumerate(("sum1x1", "sum2x2", "polySp")):
                        rec[mname] = analyze_k4_gram(outs[:, mi*16:(mi+1)*16], ell)
                    exp1b["runs"][gname]["betas"][bk][gn] = rec
                    rp = rec["polySp"]; rs = rec["sum1x1"]
                    print(f"  [EXP1B {gname:12s} {bk} {gn:3s}] polySp: rho_nn={rp['rho_nn'][0]:+.4f}({rp['rho_nn'][1]:.4f}) far={rp['rho_far'][0]:+.3f} | "
                          f"lam2={rp['lam2'][0]:.4f}({rp['lam2'][1]:.4f}) [>0.500] | lam4={rp['lam4_min'][0]:.4f}({rp['lam4_min'][1]:.4f}) [>0.191] m4={rp['m_eq3_k4']:.3f} || "
                          f"sum1x1: lam4={rs['lam4_min'][0]:.4f}", flush=True)
            results["exp1b_346_window_k4"] = exp1b
            save_json()
        exp1b["elapsed_s"] = round(time.time() - t1b, 1)
        results["EXP1_COMPLETE"] = True
        save_json()
        print(f"  [EXP 1A + 1B COMPLETE in {time.time()-t1a:.1f}s]", flush=True)

        # ==================== EXP 2: `#344` 4D CELL-WINDOW Q_i = I - P_i ON 8^4 ====================
        t2 = time.time()
        print("\n" + "=" * 118, flush=True)
        print("EXP 2: `#344 WILSON_WINDOW_VARIANCE` 4D CELL-WINDOW Q_i = I - P_i ON 8^4 (2^4 CELLS, J = {0,1}^4)!", flush=True)
        print("=" * 118, flush=True)
        exp2 = {"L": 8, "L_cell": 2, "P_cells": 4, "runs": {}}
        for bi, bv in enumerate([1.50, 2.00, 2.50, 3.00]):
            bk = f"b_{bv:.2f}"
            exp2["runs"][bk] = {"b": bv}
            for grp, gn in [(0, "SU2"), (1, "U1"), (2, "O2")]:
                nth = 35 if grp < 2 else 50
                nsw = 10
                jobs = [(8, grp, bv, nth, 16, 4, 16, nsw, 832000 + bi*100 + grp*20 + c) for c in range(12)]
                outs = np.array(list(pool.map(worker_exp2, jobs))) # (12, 512)
                rec = {
                    "G_plaq": analyze_cell16_gram(outs[:, 0:256]),
                    "G_poly": analyze_cell16_gram(outs[:, 256:512]),
                }
                exp2["runs"][bk][gn] = rec
                gp = rec["G_plaq"]; gl = rec["G_poly"]
                print(f"  [EXP2 8^4 {bk} {gn:3s}] G_poly: R_k2={gl['R_cell_k2'][0]:.4f}({gl['R_cell_k2'][1]:.4f}) "
                      f"rho(ax_t/ax_s/diag/comm)=({gl['rho_axis_t'][0]:+.3f}/{gl['rho_axis_s'][0]:+.3f}/{gl['rho_diag'][0]:+.3f}/{gl['rho_comm'][0]:+.3f}) || "
                      f"G_plaq: R_k2={gp['R_cell_k2'][0]:.4f}({gp['R_cell_k2'][1]:.4f}) rho_ax={gp['rho_axis'][0]:+.3f}", flush=True)
            results["exp2_344_cell_window"] = exp2
            save_json()
        exp2["elapsed_s"] = round(time.time() - t2, 1)
        results["exp2_344_cell_window"] = exp2
        results["EXP2_COMPLETE"] = True
        save_json()
        print(f"  [EXP 2 COMPLETE in {exp2['elapsed_s']:.1f}s]", flush=True)

    print(f"\n[WAVE 83 PHASE 0 + EXP 1 + EXP 2 COMPLETE in {time.time()-t0:.1f}s]", flush=True)


if __name__ == "__main__":
    main()
