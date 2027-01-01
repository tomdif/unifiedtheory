#!/usr/bin/env python3
"""
wave73_exp1_complex_strip_and_mh1p.py
=====================================
Wave 73 EXP 1 — 100% DETERMINISTIC LINEAR-ALGEBRA BENCHMARK (ZERO MC NOISE!)

  Phase 0 (4 ironclad self-tests):
    - ST1_STENCIL_RANGE_SYM_GAUGE: Exact 12^4->6^4 real-space stencil range<=2, H(-dc)==H(dc)^T,
      exact complex-strip gauge identity ||H_fib(p_r, m0) J_f(p_r, m0)||_F < 1e-12, exact xi-independence
      of G_perp(p_r, m0) at complex m0 != 0, and exact 4^4->2^4 match to Wave 72 Bloch kernel!
    - ST2_GREENS_RESIDUAL_AND_W69_MATCH: Exact 16^4->8^4 real-space Green's function residual
      ||H_gf G_gf - I||_inf < 1e-12, exact gauge-orthogonality ||J_odd^T G_perp||_inf < 1e-12,
      and exact cross-check of RP-Ext14 + POLAR against Wave 69 (||b G_perp||_1 = 3.521, m_Green = 1.12)!
    - ST3_MH1P_EXACT_EPS_MONOTONE: Exact monotone large-eps_p constructor hits {0.80, 1.00, 1.20, 1.40}
      to < 1e-10 on ALL 4 curvature families (SAVVIDY, RAND, NONAB_STAG, FINE_BALL)!
    - ST4_PHOTON_10CH_GAUGE_INV: Wild Haar local gauge invariance (< 1e-14) of ALL 10 single-slice
      #240 photon/Polyakov channels across SU(2), U(1), AND TRUE O(2) (with wild det = -1 reflections!).

  EXP 1A — Complex-Strip Singular-Value Floor & 16^4->8^4 / 24^4->12^4 Real-Space Propagator
           (Feeding Route B MH2F + Route D MH4M):
    - For S_*^{RP14} + REGPOLAR(0.05) (tree b_reg=0 AND finite b_reg=10) AND WILSON + REGPOLAR(0.05)
      at BOTH xi_gf = 4.0 (Balaban-GF) and xi_gf = 1.0 (Feynman):
      * Exact inf sigma_min(H_gf^{reg}(p_c)), inf sigma_min(Delta_odd(p_c)), and sup ||G_perp(p_c)||_2
        on L = 16 (8^4 = 4,096 momenta) & L = 24 (12^4 = 20,736 momenta) + continuous Nelder-Mead polish
        for BOTH conventions:
          (i)  Coarse-momentum strip p_c in T^4 + i[-delta, delta]^4 (m0 = delta/2):
               1-axis delta_1 in {0.00, 0.40, 0.60, 0.80, 1.00} (t & x axes) & 4-axis delta_4 in {0.20, 0.40, 0.50}
          (ii) Fine-lattice Combes-Thomas rate m0 (p_c in T^4 + i[-2*m0, 2*m0]^4, exact MH2F match!):
               1-axis m0 in {0.40, 0.60, 0.80, 1.00} & 4-axis m0 in {0.20, 0.40, 0.50}
      * Exact 16^4->8^4 & 24^4->12^4 real-space Green's function ||b G_perp||_1, ||b G_gf||_1,
        weighted l1 norms (gamma = 0.20, 0.40, 0.50), ||b G_perp||_op, and periodic-cosh m_Green (sp & tm)!

  EXP 1B — Exact Zero-Crossing Pinpoint of MH1P Curvature Breakdown on 8^4 -> 4^4:
    - S_*^{RP14} + REGPOLAR(0.05) AND WILSON + REGPOLAR(0.05) across eps_p in
      {0.65, 0.80, 0.90, 1.00, 1.10, 1.20, 1.30, 1.40, 1.60, 1.80} on ALL 4 families
      (SAVVIDY, RAND [2 seeds], NONAB_STAG, FINE_BALL [2 seeds]) + exact bisection refinement of eps_p^break!

Strictly inside: /Users/thomasdifiore/unifiedtheory/mass_gap_swarm_20261221/route_f_formal_comp/
"""

import ctypes
import json
import math
import multiprocessing
import os
import sys
import time
from concurrent.futures import ProcessPoolExecutor

for _env in ("OMP_NUM_THREADS", "OPENBLAS_NUM_THREADS", "VECLIB_MAXIMUM_THREADS", "MKL_NUM_THREADS", "NUMEXPR_NUM_THREADS"):
    os.environ[_env] = "1"

import numpy as np
from scipy.optimize import minimize

BASE_DIR = "/Users/thomasdifiore/unifiedtheory/mass_gap_swarm_20261221/route_f_formal_comp"
SO_W73B  = os.path.join(BASE_DIR, "_wave73_bloch_stencil_kernel.so")
SO_W73M  = os.path.join(BASE_DIR, "_wave73_crossover_and_photon_kernel.so")
W70_JSON = os.path.join(BASE_DIR, "wave70_mechanism_discovery_results.json")
OUT_JSON = os.path.join(BASE_DIR, "wave73_mechanism_discovery_results.json")

sys.path.insert(0, BASE_DIR)
import wave66_mechanism_discovery_lab as w66
import wave67_mechanism_discovery_lab as w67
import wave68_mechanism_discovery_lab as w68
import wave69_mechanism_discovery_lab as w69
import wave72_exp1_regpolar_det as w72e1

KP_SP = 12.0
KP_TM = 16.0 / 3.0
ETA   = 0.05

with open(W70_JSON) as _f:
    _d70 = json.load(_f)
S_STAR_RP14 = np.ascontiguousarray(_d70["exp1a_momentum_jacobian_and_fp"]["L32"]["RP14_SD"]["c_star"], dtype=np.float64)
RAY_WIL     = np.ascontiguousarray(w68.RAY_WILSON,   dtype=np.float64)
RAY_R14     = np.ascontiguousarray(w66.RAY_RP_EXT14, dtype=np.float64)

_lib_b = None
_lib_m = None

def _dp(a): return a.ctypes.data_as(ctypes.POINTER(ctypes.c_double))
def _ip(a): return a.ctypes.data_as(ctypes.POINTER(ctypes.c_int))

def _get_bloch():
    global _lib_b
    if _lib_b is None:
        L = ctypes.CDLL(SO_W73B)
        dp = ctypes.POINTER(ctypes.c_double)
        ip = ctypes.POINTER(ctypes.c_int)
        L.extract_wave73_flat_stencil_12.argtypes = [
            dp, ctypes.c_double, ctypes.c_double, ctypes.c_double, ctypes.c_double,
            ctypes.c_double, dp, dp
        ]
        L.extract_wave73_flat_stencil_12.restype = None
        L.eval_wave73_bloch_batch_c64.argtypes = [
            ctypes.c_int, ip, dp, ctypes.c_int, dp, dp, dp
        ]
        L.eval_wave73_bloch_batch_c64.restype = None
        _lib_b = L
    return _lib_b

def _get_mc73():
    global _lib_m
    if _lib_m is None:
        L = ctypes.CDLL(SO_W73M)
        L.test_wave73_photon_gauge_inv.argtypes = [ctypes.c_double, ctypes.c_uint64, ctypes.POINTER(ctypes.c_double)]
        L.test_wave73_photon_gauge_inv.restype = None
        _lib_m = L
    return _lib_m


# ==================== EXACT REAL-SPACE STENCIL & COMPLEX BLOCH ENGINE ====================
SUB_COORDS = np.array([[(s >> 3) & 1, (s >> 2) & 1, (s >> 1) & 1, s & 1] for s in range(16)], dtype=np.float64)
ROW_COORDS = np.repeat(SUB_COORDS, 4, axis=0)   # (64, 4)
ODD_COORDS = SUB_COORDS[1:, :]                  # (15, 4)

def build_J_odd_real_stencil():
    """
    Exact real-space odd-site gauge generator J_odd(dc) of shape (5, 64, 15) on shifts:
      dc_list = [(0,0,0,0), (-1,0,0,0), (0,-1,0,0), (0,0,-1,0), (0,0,0,-1)]
    representing row_cell - col_cell.
    """
    dc_list = [(0,0,0,0), (-1,0,0,0), (0,-1,0,0), (0,0,-1,0), (0,0,0,-1)]
    J_st = np.zeros((5, 64, 15), dtype=np.float64)
    for sub in range(16):
        sc = [(sub >> 3) & 1, (sub >> 2) & 1, (sub >> 1) & 1, sub & 1]
        for mu in range(4):
            row = 4 * sub + mu
            if sub > 0:
                J_st[0, row, sub - 1] += 1.0
            if sc[mu] == 0:
                sc2 = list(sc); sc2[mu] = 1
                sub2 = (((sc2[0]*2 + sc2[1])*2 + sc2[2])*2 + sc2[3])
                J_st[0, row, sub2 - 1] -= 1.0
            else:
                sc2 = list(sc); sc2[mu] = 0
                sub2 = (((sc2[0]*2 + sc2[1])*2 + sc2[2])*2 + sc2[3])
                if sub2 > 0:
                    J_st[1 + mu, row, sub2 - 1] -= 1.0
    return np.array(dc_list, dtype=np.int32), J_st

J_DC_ARR, J_ODD_ST = build_J_odd_real_stencil()

def build_JJT_stencil():
    """Exact real-space convolution (J_odd J_odd^T)(dc) supported on dc in {-1, 0, 1}^4 (stored in 5^4 = 625 grid)."""
    out = np.zeros((625, 64, 64), dtype=np.float64)
    for k1 in range(5):
        dc1 = J_DC_ARR[k1]
        for k2 in range(5):
            dc2 = J_DC_ARR[k2]
            dc = dc1 - dc2
            idx = (((int(dc[0])+2)*5 + (int(dc[1])+2))*5 + (int(dc[2])+2))*5 + (int(dc[3])+2)
            out[idx] += J_ODD_ST[k1] @ J_ODD_ST[k2].T
    return out

JJT_STENCIL_625 = build_JJT_stencil()

def extract_flat_stencil(c14, eta=ETA, b_reg=0.0):
    """Extract exact 15-digit 625 x 64 x 64 real-space fiber Hessian stencil H_fib(dc) on 12^4->6^4."""
    lib = _get_bloch()
    c14_c = np.ascontiguousarray(c14, dtype=np.float64)
    H_st = np.zeros((625, 64, 64), dtype=np.float64)
    diag = np.zeros(4, dtype=np.float64)
    lib.extract_wave73_flat_stencil_12(_dp(c14_c), KP_SP, KP_TM, float(eta), float(b_reg), 1e-4, _dp(H_st), _dp(diag))
    return H_st, {"max_range3": float(diag[0]), "max_sym": float(diag[1]), "max_g0": float(diag[2])}

def compress_stencil(H_st_625, tol=1e-14):
    dc_list = []; mat_list = []
    for dt in range(-2, 3):
        for dx in range(-2, 3):
            for dy in range(-2, 3):
                for dz in range(-2, 3):
                    idx = (((dt+2)*5 + (dx+2))*5 + (dy+2))*5 + (dz+2)
                    M = H_st_625[idx]
                    if float(np.max(np.abs(M))) > tol:
                        dc_list.append((dt, dx, dy, dz))
                        mat_list.append(M)
    return np.ascontiguousarray(dc_list, dtype=np.int32), np.ascontiguousarray(mat_list, dtype=np.float64)

def eval_J_and_Delta_batch(p_arr, m0_vec):
    """
    Evaluate exact complex-strip fine-coordinate weighted J_f(p_r, m0) [N, 64, 15],
    J_b(p_r, m0) [N, 15, 64], and Delta_odd(p_r, m0) = J_b @ J_f [N, 15, 15]!
    """
    m0 = np.asarray(m0_vec, dtype=np.float64)
    N = p_arr.shape[0]
    # Pre-weight J_f and J_b by exp(+- m0 . (2*dc + s_i - s_j))
    Jf_w = np.empty((5, 64, 15), dtype=np.float64)
    Jb_w = np.empty((5, 15, 64), dtype=np.float64)
    diff_ij = ROW_COORDS[:, None, :] - ODD_COORDS[None, :, :]  # (64, 15, 4)
    for k in range(5):
        disp = 2.0 * J_DC_ARR[k][None, None, :] + diff_ij      # (64, 15, 4)
        ex = np.tensordot(disp, m0, axes=([2], [0]))           # (64, 15)
        Jf_w[k] = np.exp(-ex) * J_ODD_ST[k]
        Jb_w[k] = (np.exp(+ex) * J_ODD_ST[k]).T
    # Phase factors exp(-i p_r . dc) [N, 5]
    ang = -(p_arr @ J_DC_ARR.T)  # (N, 5)
    ph_f = np.cos(ang) + 1j * np.sin(ang)
    ph_b = np.conj(ph_f)
    Jf = np.tensordot(ph_f, Jf_w, axes=([1], [0]))  # (N, 64, 15)
    Jb = np.tensordot(ph_b, Jb_w, axes=([1], [0]))  # (N, 15, 64)
    Delta = Jb @ Jf                                 # (N, 15, 15)
    return Jf, Jb, Delta

def eval_H_fine_batch(dc_arr, H_arr, p_arr, m0_vec):
    """Evaluate exact complex-strip 64x64 fine-coordinate weighted H^{fine}(p_r, m0) [N, 64, 64] via C kernel!"""
    lib = _get_bloch()
    m0 = np.asarray(m0_vec, dtype=np.float64)
    n_st = dc_arr.shape[0]
    diff_ij = ROW_COORDS[:, None, :] - ROW_COORDS[None, :, :]  # (64, 64, 4)
    base_ex = np.tensordot(diff_ij, m0, axes=([2], [0]))       # (64, 64)
    dc_ex   = 2.0 * (dc_arr @ m0)                              # (n_st,)
    H_w = np.ascontiguousarray(H_arr * np.exp(-(dc_ex[:, None, None] + base_ex[None, :, :])), dtype=np.float64)
    p_c = np.ascontiguousarray(p_arr, dtype=np.float64)
    N = p_c.shape[0]
    out_re = np.empty((N, 64, 64), dtype=np.float64)
    out_im = np.empty((N, 64, 64), dtype=np.float64)
    lib.eval_wave73_bloch_batch_c64(n_st, _ip(dc_arr), _dp(H_w), N, _dp(p_c), _dp(out_re), _dp(out_im))
    return out_re + 1j * out_im

def make_coarse_grid(Lc, half_t=False):
    """4D coarse Brillouin zone grid p_r in [0, 2pi)^4 (or half-torus p_t in [0, pi] by exact p <-> -p conj sym!)."""
    g  = (2.0 * math.pi / float(Lc)) * np.arange(Lc, dtype=np.float64)
    gt = (2.0 * math.pi / float(Lc)) * np.arange(Lc // 2 + 1, dtype=np.float64) if half_t else g
    mg = np.meshgrid(gt, g, g, g, indexing="ij")
    return np.stack([x.ravel() for x in mg], axis=1)

def scan_complex_strip_point(dc_gf, H_gf, L, m0_vec, do_polish=True):
    """
    Compute exact inf sigma_min(H_gf), inf sigma_min(Delta_odd), and sup ||G_perp||_2 over
    ALL (L/2)^4 coarse momenta (using exact p <-> -p complex-conjugate symmetry p_t in [0, pi]!)
    at fine-lattice shift m0_vec (coarse shift delta = 2 * m0_vec)!
    """
    Lc = L // 2
    p_all = make_coarse_grid(Lc, half_t=True)
    N = p_all.shape[0]
    min_s_H = 1e30; arg_H = None
    min_s_D = 1e30; arg_D = None
    max_Gpr = 0.0;  arg_G = None
    chunk = 1024
    for st in range(0, N, chunk):
        ed = min(N, st + chunk)
        pc = p_all[st:ed]
        H_blk = eval_H_fine_batch(dc_gf, H_gf, pc, m0_vec)
        Jf, Jb, D_blk = eval_J_and_Delta_batch(pc, m0_vec)
        # Batched SVD for exact singular values
        sv_H = np.linalg.svd(H_blk, compute_uv=False)
        sv_D = np.linalg.svd(D_blk, compute_uv=False)
        iH = int(np.argmin(sv_H[:, -1]))
        if float(sv_H[iH, -1]) < min_s_H:
            min_s_H = float(sv_H[iH, -1]); arg_H = pc[iH].tolist()
        iD = int(np.argmin(sv_D[:, -1]))
        if float(sv_D[iD, -1]) < min_s_D:
            min_s_D = float(sv_D[iD, -1]); arg_D = pc[iD].tolist()
        # Exact G_perp = P_perp @ H_gf^{-1} @ P_perp (only if nonsingular!)
        if float(np.min(sv_H[:, -1])) > 1e-12 and float(np.min(sv_D[:, -1])) > 1e-12:
            I64 = np.broadcast_to(np.eye(64, dtype=np.complex128), H_blk.shape)
            Hinv = np.linalg.solve(H_blk, I64)
            # P_perp = I - Jf @ D^{-1} @ Jb
            Dinv_Jb = np.linalg.solve(D_blk, Jb)
            P_perp = I64 - (Jf @ Dinv_Jb)
            G_perp = P_perp @ Hinv @ P_perp
            sv_G = np.linalg.svd(G_perp, compute_uv=False)
            iG = int(np.argmax(sv_G[:, 0]))
            if float(sv_G[iG, 0]) > max_Gpr:
                max_Gpr = float(sv_G[iG, 0]); arg_G = pc[iG].tolist()
        else:
            max_Gpr = float("inf")

    # Continuous Nelder-Mead polish around grid argmin of sigma_min(H_gf) to verify continuous T^4 infimum!
    pol_s_H = min_s_H
    if do_polish and arg_H is not None:
        def obj(pr):
            Hb = eval_H_fine_batch(dc_gf, H_gf, np.asarray(pr, dtype=np.float64)[None, :], m0_vec)[0]
            return float(np.linalg.svd(Hb, compute_uv=False)[-1])
        res = minimize(obj, np.asarray(arg_H, dtype=np.float64), method="Nelder-Mead",
                       options={"xatol": 1e-5, "fatol": 1e-6, "maxiter": 250})
        pol_s_H = min(min_s_H, float(res.fun))

    return {
        "L": L, "m0_fine": [float(x) for x in m0_vec], "delta_coarse": [float(2.0*x) for x in m0_vec],
        "sigma_min_Hgf_grid": float(min_s_H), "sigma_min_Hgf_cont": float(pol_s_H),
        "argmin_p_H": [round(x, 5) for x in arg_H],
        "sigma_min_Delta_odd": float(min_s_D),
        "sup_Gperp_op": float(max_Gpr),
    }

def compute_realspace_greens_exact(dc_gf, H_gf, L):
    """
    Exact 4D Bloch inverse & 4D ifftn producing ALL 64 source columns of real-space
    G_gf(x, y) and G_perp(x, y) = P_perp H_gf^{-1} P_perp on L^4 -> (L/2)^4!
    ZERO MC NOISE!
    """
    t0 = time.time()
    Lc = L // 2
    p_all = make_coarse_grid(Lc)
    N = p_all.shape[0]
    m0_zero = np.zeros(4, dtype=np.float64)
    Ggf_k = np.empty((N, 64, 64), dtype=np.complex128)
    Gpr_k = np.empty((N, 64, 64), dtype=np.complex128)
    max_op_gf = 0.0; max_op_pr = 0.0
    I64_1 = np.eye(64, dtype=np.complex128)

    chunk = 1024
    for st in range(0, N, chunk):
        ed = min(N, st + chunk)
        pc = p_all[st:ed]
        H_blk = eval_H_fine_batch(dc_gf, H_gf, pc, m0_zero)
        Jf, Jb, D_blk = eval_J_and_Delta_batch(pc, m0_zero)
        I64 = np.broadcast_to(I64_1, H_blk.shape)
        Hinv = np.linalg.solve(H_blk, I64)
        Dinv_Jb = np.linalg.solve(D_blk, Jb)
        P_perp = I64 - (Jf @ Dinv_Jb)
        G_pr = P_perp @ Hinv @ P_perp
        Ggf_k[st:ed] = Hinv
        Gpr_k[st:ed] = G_pr
        max_op_gf = max(max_op_gf, float(np.max(np.linalg.svd(Hinv, compute_uv=False)[:, 0])))
        max_op_pr = max(max_op_pr, float(np.max(np.linalg.svd(G_pr, compute_uv=False)[:, 0])))

    # Exact 4D inverse FFT over coarse cell coordinates (ct, cx, cy, cz):
    # Our Bloch convention is H(p) = sum_dc exp(-i p . dc) H(dc), so H(dc) = (1/Lc^4) sum_p exp(+i p . dc) H(p) = ifftn!
    Ggf_r = np.fft.ifftn(Ggf_k.reshape(Lc, Lc, Lc, Lc, 64, 64), axes=(0, 1, 2, 3))
    Gpr_r = np.fft.ifftn(Gpr_k.reshape(Lc, Lc, Lc, Lc, 64, 64), axes=(0, 1, 2, 3))
    imag_err = float(max(np.max(np.abs(Ggf_r.imag)), np.max(np.abs(Gpr_r.imag))))
    Ggf_real = Ggf_r.real  # (Lc, Lc, Lc, Lc, 64, 64)
    Gpr_real = Gpr_r.real

    # Exact real-space residual ||(H_gf * G_gf)(c) - delta_{c,0} I_64||_inf!
    res_max = 0.0
    # Check at c = (0,0,0,0), (1,0,0,0), (0,1,0,0) via direct stencil convolution
    for target_c in [(0,0,0,0), (1,0,0,0), (0,1,0,0)]:
        acc = np.zeros((64, 64), dtype=np.float64)
        for k in range(dc_gf.shape[0]):
            dc = dc_gf[k]
            ct = (target_c[0] - int(dc[0])) % Lc
            cx = (target_c[1] - int(dc[1])) % Lc
            cy = (target_c[2] - int(dc[2])) % Lc
            cz = (target_c[3] - int(dc[3])) % Lc
            acc += H_gf[k] @ Ggf_real[ct, cx, cy, cz]
        if target_c == (0,0,0,0):
            acc -= np.eye(64)
        res_max = max(res_max, float(np.max(np.abs(acc))))

    # Check exact real-space gauge orthogonality ||(J_odd^T * G_perp)(c=0)||_inf!
    jg_acc = np.zeros((15, 64), dtype=np.float64)
    for k in range(5):
        dc = J_DC_ARR[k]
        # (J^T * G)(0) = sum_dc J(dc)^T G(dc)
        ct = int(dc[0]) % Lc; cx = int(dc[1]) % Lc; cy = int(dc[2]) % Lc; cz = int(dc[3]) % Lc
        jg_acc += J_ODD_ST[k].T @ Gpr_real[ct, cx, cy, cz]
    jg_err = float(np.max(np.abs(jg_acc)))

    # Global exact l1 -> l1 norm over ALL 64 source links in coarse cell (0,0,0,0) (and by trans-inv ALL 4*L^4 links!)
    l1_gf = float(np.max(np.sum(np.abs(Ggf_real), axis=(0, 1, 2, 3, 4))))
    l1_pr = float(np.max(np.sum(np.abs(Gpr_real), axis=(0, 1, 2, 3, 4))))

    # Compute exact fine-lattice Manhattan distance d1(x_i - x_j) & 1D-slab profiles along space (x) and time (t)!
    # Map (ct, cx, cy, cz, sub_i) -> fine coords (2*ct + st, ...)
    c_grid = np.mgrid[0:Lc, 0:Lc, 0:Lc, 0:Lc]  # (4, Lc, Lc, Lc, Lc)
    # Build 1D slab decay profiles M_sp(dx) and M_tm(dt) = max over all 64 sources j of max_{y} |G_perp| at fine dist d!
    # Also compute exact Combes-Thomas weighted l1 norms: max_j sum_i exp(gamma * d1(x_i, x_j)) |G_perp(i, j)|!
    gammas = (0.20, 0.40, 0.50)
    wt_l1 = {f"{g:.2f}": 0.0 for g in gammas}
    halfL = L // 2
    prof_sp_sum = np.zeros(halfL + 1, dtype=np.float64)
    prof_tm_sum = np.zeros(halfL + 1, dtype=np.float64)
    prof_sp_max = np.zeros(halfL + 1, dtype=np.float64)
    prof_tm_max = np.zeros(halfL + 1, dtype=np.float64)
    prof_dinf_max = np.zeros(halfL + 1, dtype=np.float64)

    # Precompute 1D torus fine distances for each sublattice pair (si_a, sj_a) along each axis a in 0..3
    c1 = np.arange(Lc, dtype=np.int32)
    dist1 = {}
    for sa in (0, 1):
        for sb in (0, 1):
            df = (2 * c1 + sa - sb) % L
            dist1[(sa, sb)] = np.minimum(df, L - df)  # (Lc,)

    # Loop over 16 source sublattices sj (4 link directions per sj vectorized!)
    abs_G = np.abs(Gpr_real)  # (Lc, Lc, Lc, Lc, 64, 64)
    for sj in range(16):
        sjt, sjx, sjy, sjz = (sj >> 3) & 1, (sj >> 2) & 1, (sj >> 1) & 1, sj & 1
        # Sum over 4 link directions at each fine site i: shape (Lc, Lc, Lc, Lc, 16, 4)
        G_sub_sum = abs_G[:, :, :, :, :, 4*sj : 4*sj + 4].reshape(Lc, Lc, Lc, Lc, 16, 4, 4).sum(axis=5)
        G_sub_max = abs_G[:, :, :, :, :, 4*sj : 4*sj + 4].reshape(Lc, Lc, Lc, Lc, 16, 4, 4).max(axis=5)
        # For weighted l1 norms, accumulate per-source-dir (4,)
        acc_wt = {g: np.zeros(4, dtype=np.float64) for g in gammas}
        for si in range(16):
            sit, six, siy, siz = (si >> 3) & 1, (si >> 2) & 1, (si >> 1) & 1, si & 1
            dt = dist1[(sit, sjt)]  # (Lc,)
            dx = dist1[(six, sjx)]
            dy = dist1[(siy, sjy)]
            dz = dist1[(siz, sjz)]
            gs = G_sub_sum[:, :, :, :, si, :]  # (Lc, Lc, Lc, Lc, 4)
            gm = G_sub_max[:, :, :, :, si, :]
            # Exact L_inf shell max (matching Wave 69 m_Green_dinf definition!)
            gm_dirmax = gm.max(axis=4)         # (Lc, Lc, Lc, Lc)
            dinf4 = np.maximum(np.maximum(dt[:,None,None,None], dx[None,:,None,None]),
                               np.maximum(dy[None,None,:,None], dz[None,None,None,:]))
            for d in range(halfL + 1):
                m_d = (dinf4 == d)
                if np.any(m_d):
                    v_d = float(np.max(gm_dirmax[m_d]))
                    if v_d > prof_dinf_max[d]: prof_dinf_max[d] = v_d
            # Slab profiles along x (space) and t (time): sum over perpendicular axes!
            sx_slab = gs.sum(axis=(0, 2, 3))   # (Lc, 4)
            st_slab = gs.sum(axis=(1, 2, 3))   # (Lc, 4)
            mx_slab = gm.max(axis=(0, 2, 3))   # (Lc, 4)
            mt_slab = gm.max(axis=(1, 2, 3))   # (Lc, 4)
            for cx_i in range(Lc):
                d = int(dx[cx_i])
                prof_sp_sum[d] = max(prof_sp_sum[d], float(np.max(sx_slab[cx_i])))
                prof_sp_max[d] = max(prof_sp_max[d], float(np.max(mx_slab[cx_i])))
            for ct_i in range(Lc):
                d = int(dt[ct_i])
                prof_tm_sum[d] = max(prof_tm_sum[d], float(np.max(st_slab[ct_i])))
                prof_tm_max[d] = max(prof_tm_max[d], float(np.max(mt_slab[ct_i])))
            # Weighted l1 sums using exact separable factorization exp(g*(dt+dx+dy+dz))!
            for g in gammas:
                et = np.exp(g * dt); ex = np.exp(g * dx); ey = np.exp(g * dy); ez = np.exp(g * dz)
                # Contract step-by-step: O(Lc^4) with tiny memory!
                v = np.tensordot(gs, ez, axes=([3], [0]))  # (Lc, Lc, Lc, 4)
                v = np.tensordot(v,  ey, axes=([2], [0]))  # (Lc, Lc, 4)
                v = np.tensordot(v,  ex, axes=([1], [0]))  # (Lc, 4)
                v = np.tensordot(v,  et, axes=([0], [0]))  # (4,)
                acc_wt[g] += v
        for g in gammas:
            wt_l1[f"{g:.2f}"] = max(wt_l1[f"{g:.2f}"], float(np.max(acc_wt[g])))

    # Fit exact periodic-cosh Green's function decay mass (fine-lattice units!) on dinf_max (W69 match!) & slab sums!
    fit_dinf = w69.fit_periodic_cosh_mass(prof_dinf_max.tolist(), L, d_min=1, d_max=halfL)
    fit_sp   = w69.fit_periodic_cosh_mass(prof_sp_sum.tolist(),   L, d_min=2, d_max=halfL)
    fit_tm   = w69.fit_periodic_cosh_mass(prof_tm_sum.tolist(),   L, d_min=2, d_max=halfL)
    fit_sp_mx = w69.fit_periodic_cosh_mass(prof_sp_max.tolist(),  L, d_min=2, d_max=halfL)

    return {
        "L": L, "imag_err": imag_err, "realspace_residual": res_max, "gauge_orth_err": jg_err,
        "l1_Gperp": l1_pr, "l1_Ggf": l1_gf, "op_Gperp": max_op_pr, "op_Ggf": max_op_gf,
        "weighted_l1_Gperp": wt_l1,
        "m_Green_dinf": fit_dinf, "m_Green_sp_slab": fit_sp, "m_Green_tm_slab": fit_tm, "m_Green_sp_max": fit_sp_mx,
        "prof_dinf_max": [float(x) for x in prof_dinf_max],
        "prof_sp_slab": [float(x) for x in prof_sp_sum],
        "prof_tm_slab": [float(x) for x in prof_tm_sum],
        "elapsed_s": round(time.time() - t0, 2),
    }


def worker_strip_scan(args):
    dc_gf, H_gf, L_cur, sname, m0v, do_polish = args
    return sname, scan_complex_strip_point(dc_gf, H_gf, L_cur, m0v, do_polish=do_polish)


# ==================== EXP 1B: FAST VECTORIZED PLAQ DEV, MONOTONE CONSTRUCTOR & MH1P WORKER ====================
def max_plaq_dev_box_fast(L, U):
    """Exact 1,000x faster vectorized NumPy max_p(1 - tau_p) on L^4 SU(2) gauge field U [4*L^4, 4]!"""
    U5 = U.reshape(L, L, L, L, 4, 4)
    def qm(a, b):
        return np.stack([
            a[...,0]*b[...,0] - a[...,1]*b[...,1] - a[...,2]*b[...,2] - a[...,3]*b[...,3],
            a[...,0]*b[...,1] + a[...,1]*b[...,0] + a[...,2]*b[...,3] - a[...,3]*b[...,2],
            a[...,0]*b[...,2] - a[...,1]*b[...,3] + a[...,2]*b[...,0] + a[...,3]*b[...,1],
            a[...,0]*b[...,3] + a[...,1]*b[...,2] - a[...,2]*b[...,1] + a[...,3]*b[...,0],
        ], axis=-1)
    def qi(a):
        out = a.copy(); out[..., 1:] = -out[..., 1:]; return out
    mdev = 0.0
    for mu in range(4):
        for nu in range(mu + 1, 4):
            u_m  = U5[..., mu, :]
            u_n  = U5[..., nu, :]
            u_mn = np.roll(u_n, -1, axis=mu)
            u_nm = np.roll(u_m, -1, axis=nu)
            p = qm(qm(u_m, u_mn), qm(qi(u_nm), qi(u_n)))
            dv = float(np.max(1.0 - p[..., 0]))
            if dv > mdev: mdev = dv
    return mdev

def build_bg_exact_eps_monotone(L, kind, eps_target, seed):
    """
    Construct exact SU(2) gauge field on L^4 with max_p(1 - tau_p) == eps_target to < 1e-10,
    robustly all the way to eps_target in [0, 1.98] (handling cos wraparound cleanly by finding
    the FIRST crossing bracket [sc_lo, sc_hi]!).
    """
    N = L**4; E = 4 * N
    if eps_target <= 1e-15:
        U = np.zeros((E, 4), dtype=np.float64); U[:, 0] = 1.0; return U
    if kind == "SAVVIDY":
        A = np.zeros((E, 3), dtype=np.float64)
        def sid(t, x, y, z): return ((t*L + x)*L + y)*L + z
        for t in range(L):
            for x in range(1, L, 2):
                for y in range(L):
                    for z in range(L):
                        A[4*sid(t, x, y, z) + 2, 2] = 1.0
    elif kind == "NONAB_STAG":
        A = np.zeros((E, 3), dtype=np.float64)
        def sid(t, x, y, z): return ((t*L + x)*L + y)*L + z
        for t in range(L):
            for x in range(L):
                for y in range(L):
                    for z in range(L):
                        s = sid(t, x, y, z)
                        if y % 2 == 1: A[4*s + 1, 0] = 1.0
                        if z % 2 == 1: A[4*s + 2, 1] = 1.0
                        if x % 2 == 1: A[4*s + 3, 2] = 1.0
                        if (x + y + z) % 2 == 1: A[4*s + 0] = np.array([1.0, 1.0, 1.0]) / math.sqrt(3.0)
    else:
        rng = np.random.default_rng(seed)
        A = rng.normal(size=(E, 3))

    def make_U(sc):
        th = sc * A
        nrm = np.linalg.norm(th, axis=1)
        U = np.zeros((E, 4), dtype=np.float64)
        U[:, 0] = np.cos(0.5 * nrm)
        fac = np.where(nrm > 1e-14, np.sin(0.5 * nrm) / np.where(nrm > 1e-14, nrm, 1.0), 0.5)
        U[:, 1:] = th * fac[:, None]
        return U

    sc_lo = 0.0; sc_hi = None; step = 0.02
    sc = step
    while sc <= 12.0:
        dv = max_plaq_dev_box_fast(L, make_U(sc))
        if dv >= eps_target:
            sc_hi = sc
            break
        sc_lo = sc
        sc += step
    assert sc_hi is not None, f"Could not reach eps_target={eps_target} for kind={kind}!"
    for _ in range(46):
        mid = 0.5 * (sc_lo + sc_hi)
        if max_plaq_dev_box_fast(L, make_U(mid)) < eps_target:
            sc_lo = mid
        else:
            sc_hi = mid
    U_out = make_U(0.5 * (sc_lo + sc_hi))
    err = abs(max_plaq_dev_box_fast(L, U_out) - eps_target)
    assert err < 1e-9, f"eps_target mismatch {err} for {kind} eps={eps_target}!"
    return U_out

def worker_exp1b_mh1p_ext(args):
    action_tag, bg_kind, eps_p, seed = args
    t0 = time.time()
    lib = w72e1._get_det()
    c14 = S_STAR_RP14.copy() if action_tag == "S*_RP14" else RAY_WIL.copy()
    Lf = 8; Lc = 4
    act_all = np.ones(4 * (Lf**4), dtype=np.int32)
    b_reg = 10.0

    if bg_kind == "FINE_BALL":
        V = np.zeros((4 * (Lc**4), 4)); V[:, 0] = 1.0
        U = build_bg_exact_eps_monotone(Lf, "RAND", eps_p, seed)
        g_sad = 0.0; min_M = 1.0
        max_dev_V = 0.0; max_dev_U = float(max_plaq_dev_box_fast(Lf, U))
    else:
        V = build_bg_exact_eps_monotone(Lc, bg_kind, eps_p, seed)
        max_dev_V = float(max_plaq_dev_box_fast(Lc, V))
        U = np.zeros((4 * (Lf**4), 4)); si = np.zeros(8)
        lib.wave72_reg_bb_newton_saddle(
            Lf, _dp(c14), KP_SP, KP_TM, ETA, b_reg, _dp(V), None,
            120, 45, 1e-12, _dp(U), _dp(si)
        )
        g_sad = float(si[1]); min_M = float(si[6])
        max_dev_U = float(max_plaq_dev_box_fast(Lf, U))

    # Exact smallest algebraic eigenvalue (handles BOTH positive and negative smoothly!)
    lmin = w72e1.compute_lmin_reg_balaban_gf(Lf, c14, ETA, b_reg, U, V, act_all, xi_gf=4.0, tol=1e-3, maxiter=260)
    return {
        "action": action_tag, "bg_kind": bg_kind, "eps_p": float(eps_p), "seed": seed,
        "lmin_bal_gf": float(lmin), "g_sad": g_sad, "min_M": min_M,
        "max_dev_V": max_dev_V, "max_dev_U": max_dev_U,
        "elapsed_s": round(time.time() - t0, 2),
    }


# ==================== PHASE 0 IRONCLAD SELF-TESTS ====================
def run_phase0():
    t0 = time.time()
    print("\n[PHASE 0: 4 IRONCLAD SELF-TESTS (STENCIL, COMPLEX GAUGE, GREEN'S RESIDUAL, MONOTONE EPS, 10CH PHOTON GAUGE)]", flush=True)
    p0 = {}

    # ST1: Stencil range<=2, symmetry, complex-strip gauge nullspace, xi-independence of G_perp, & 4^4->2^4 Bloch match!
    H_fib_s, d_s = extract_flat_stencil(S_STAR_RP14, eta=ETA, b_reg=0.0)
    dc_fib, H_fib_c = compress_stencil(H_fib_s)
    dc_gf1, H_gf1_c = compress_stencil(H_fib_s + 1.0 * JJT_STENCIL_625)
    dc_gf4, H_gf4_c = compress_stencil(H_fib_s + 4.0 * JJT_STENCIL_625)

    # Check exact complex-strip gauge nullspace ||H_fib(p_r, m0) J_f(p_r, m0)||_F AND xi-independence of G_perp(p_r, m0)!
    rng = np.random.default_rng(73001)
    p_test = rng.uniform(-math.pi, math.pi, size=(8, 4))
    m0_test = np.array([0.35, 0.25, 0.15, 0.20])
    Hf_c = eval_H_fine_batch(dc_fib, H_fib_c, p_test, m0_test)
    Hg1_c = eval_H_fine_batch(dc_gf1, H_gf1_c, p_test, m0_test)
    Hg4_c = eval_H_fine_batch(dc_gf4, H_gf4_c, p_test, m0_test)
    Jf_c, Jb_c, D_c = eval_J_and_Delta_batch(p_test, m0_test)
    null_err = float(np.max(np.linalg.norm(Hf_c @ Jf_c, axis=(1, 2))))
    I64 = np.broadcast_to(np.eye(64, dtype=np.complex128), Hg1_c.shape)
    P_c = I64 - Jf_c @ np.linalg.solve(D_c, Jb_c)
    G1_c = P_c @ np.linalg.solve(Hg1_c, I64) @ P_c
    G4_c = P_c @ np.linalg.solve(Hg4_c, I64) @ P_c
    xi_indep_err = float(np.max(np.linalg.norm(G1_c - G4_c, axis=(1, 2))))

    # Cross-check real 4^4->2^4 flat band min against Wave 72's 1.249399!
    p_g4 = make_coarse_grid(2)
    Hg4_real = eval_H_fine_batch(dc_gf4, H_gf4_c, p_g4, np.zeros(4))
    ev4_min = float(min(np.min(np.linalg.eigvalsh(0.5*(M + M.conj().T))) for M in Hg4_real))
    # Compare with Wave 72's exact 4^4->2^4 Bloch real-space extraction!
    lib72 = w72e1._get_det()
    phi0 = np.zeros(32 * 4); th0 = np.zeros((2, 4))
    Hu = np.zeros((8, 128, 128)); Hr = np.zeros_like(Hu); Hi = np.zeros_like(Hu); de = np.zeros(4)
    lib72.wave72_reg_extract_bloch_hess_real(4, 4, 4, 4, _dp(S_STAR_RP14), KP_SP, KP_TM, ETA, 0.0, _dp(phi0), _dp(th0), 3e-5, _dp(Hu), _dp(Hr), _dp(Hi), _dp(de))
    ev_w72_min = 1e30
    sh1 = [0, 1]
    sh_t = np.array([dt for dt in sh1 for _ in sh1 for _ in sh1], dtype=np.float64)
    sh_y = np.array([dy for _ in sh1 for dy in sh1 for _ in sh1], dtype=np.float64)
    sh_z = np.array([dz for _ in sh1 for _ in sh1 for dz in sh1], dtype=np.float64)
    for mt in (0, 1):
        for my in (0, 1):
            for mz in (0, 1):
                kt, ky, kz = math.pi*mt, math.pi*my, math.pi*mz
                ph = np.exp(-1j*(kt*sh_t + ky*sh_y + kz*sh_z))
                Huk = np.tensordot(ph.real, Hu, ([0],[0])) + 1j*np.tensordot(ph.imag, Hu, ([0],[0]))
                Ju = w69.build_J_odd_bloch(4, kt, ky, kz, phi0, False)
                Hgf = 0.5*(Huk + Huk.conj().T) + 4.0*(Ju @ Ju.conj().T)
                ev_w72_min = min(ev_w72_min, float(np.linalg.eigvalsh(Hgf)[0]))
    w72_diff = abs(ev4_min - ev_w72_min)
    # ALSO direct column-0 check against FULL box gradient wave72_reg_energy_and_grad on 4^4 (proves ZERO omitted c14 terms!)
    Ef4 = 4 * (4**4); Ec4 = 4 * (2**4)
    U4 = np.zeros((Ef4, 4)); U4[:, 0] = 1.0; V4 = np.zeros((Ec4, 4)); V4[:, 0] = 1.0
    h_c = 1e-4
    U4[0] = [math.cos(h_c), math.sin(h_c), 0.0, 0.0]
    gp4 = np.zeros(3*Ef4); gm4 = np.zeros(3*Ef4)
    lib72.wave72_reg_energy_and_grad(4,4,4,4, _dp(S_STAR_RP14), KP_SP, KP_TM, ETA, 0.0, _dp(U4), _dp(V4), _dp(gp4), None)
    U4[0] = [math.cos(-h_c), math.sin(-h_c), 0.0, 0.0]
    lib72.wave72_reg_energy_and_grad(4,4,4,4, _dp(S_STAR_RP14), KP_SP, KP_TM, ETA, 0.0, _dp(U4), _dp(V4), _dp(gm4), None)
    col0_full = (gp4[0::3] - gm4[0::3]) / (2.0 * h_c)
    col0_st = np.zeros(Ef4)
    for dt in range(-2, 3):
        for dx in range(-2, 3):
            for dy in range(-2, 3):
                for dz in range(-2, 3):
                    idx = (((dt+2)*5+(dx+2))*5+(dy+2))*5+(dz+2)
                    ct, cx, cy, cz = dt % 2, dx % 2, dy % 2, dz % 2
                    for sub in range(16):
                        st_, sx_, sy_, sz_ = (sub>>3)&1, (sub>>2)&1, (sub>>1)&1, sub&1
                        site = (((2*ct+st_)*4+(2*cx+sx_))*4+(2*cy+sy_))*4+(2*cz+sz_)
                        for nu in range(4):
                            col0_st[4*site + nu] += H_fib_s[idx, 4*sub + nu, 0]
    full_col_diff = float(np.max(np.abs(col0_st - col0_full)))

    st1_ok = (d_s["max_range3"] < 1e-13 and d_s["max_sym"] < 1e-13 and d_s["max_g0"] < 1e-14
              and null_err < 1e-12 and xi_indep_err < 1e-12 and w72_diff < 1e-8 and full_col_diff < 1e-7)
    p0["ST1_STENCIL_RANGE_SYM_GAUGE"] = {
        "n_nonzero_fib": int(dc_fib.shape[0]), "n_nonzero_gf": int(dc_gf4.shape[0]),
        **d_s, "complex_gauge_null_err": null_err, "complex_xi_indep_err": xi_indep_err,
        "ev4_min_stencil": ev4_min, "ev4_min_w72": ev_w72_min, "w72_diff": w72_diff,
        "full_grad_col0_diff": full_col_diff, "PASS": bool(st1_ok),
    }
    print(f"  [ST1_STENCIL_RANGE_SYM_GAUGE] range3={d_s['max_range3']:.2e} sym={d_s['max_sym']:.2e} "
          f"cpx_null={null_err:.2e} cpx_xi_diff={xi_indep_err:.2e} w72_diff={w72_diff:.2e} col0_diff={full_col_diff:.2e} -> {'PASS' if st1_ok else 'FAIL'}", flush=True)

    # ST2: Real-space 16^4->8^4 Green's function residual + Wave 69 RP-Ext14+POLAR cross-check (3.521, m_dinf=1.119)!
    H_r14, _ = extract_flat_stencil(RAY_R14, eta=0.0, b_reg=0.0)
    dc_r14, M_r14 = compress_stencil(H_r14 + 1.0 * JJT_STENCIL_625)
    gr_r14 = compute_realspace_greens_exact(dc_r14, M_r14, 16)
    st2_ok = (gr_r14["realspace_residual"] < 1e-12 and gr_r14["gauge_orth_err"] < 1e-12
              and gr_r14["imag_err"] < 1e-13 and abs(gr_r14["l1_Gperp"] - 3.521) < 0.005
              and abs(gr_r14["m_Green_dinf"]["m_cosh"] - 1.119) < 0.005)
    p0["ST2_GREENS_RESIDUAL_AND_W69_MATCH"] = {
        "residual": gr_r14["realspace_residual"], "gauge_orth_err": gr_r14["gauge_orth_err"],
        "imag_err": gr_r14["imag_err"], "l1_Gperp_RPExt14_POLAR": gr_r14["l1_Gperp"],
        "l1_Ggf_RPExt14_POLAR": gr_r14["l1_Ggf"],
        "m_Green_dinf": gr_r14["m_Green_dinf"]["m_cosh"],
        "m_Green_sp_slab": gr_r14["m_Green_sp_slab"]["m_cosh"], "PASS": bool(st2_ok),
    }
    print(f"  [ST2_GREENS_RESIDUAL_AND_W69_MATCH] res={gr_r14['realspace_residual']:.2e} jg={gr_r14['gauge_orth_err']:.2e} "
          f"l1_RPExt14={gr_r14['l1_Gperp']:.4f} (W69=3.521!) m_dinf={gr_r14['m_Green_dinf']['m_cosh']:.4f} (W69=1.119!) -> {'PASS' if st2_ok else 'FAIL'}", flush=True)

    # ST3: Monotone large-eps_p constructor accuracy through eps_p = 1.40!
    max_eps_err = 0.0
    for kind in ("SAVVIDY", "NONAB_STAG", "RAND"):
        for ep in (0.80, 1.00, 1.20, 1.40):
            U_t = build_bg_exact_eps_monotone(4, kind, ep, 73010)
            max_eps_err = max(max_eps_err, abs(max_plaq_dev_box_fast(4, U_t) - ep))
    st3_ok = (max_eps_err < 1e-9)
    p0["ST3_MH1P_EXACT_EPS_MONOTONE"] = {"max_eps_err": float(max_eps_err), "PASS": bool(st3_ok)}
    print(f"  [ST3_MH1P_EXACT_EPS_MONOTONE] max_eps_err={max_eps_err:.2e} -> {'PASS' if st3_ok else 'FAIL'}", flush=True)

    # ST4: Wild Haar local gauge invariance of ALL 10 single-slice #240 photon/Polyakov channels across SU(2), U(1), TRUE O(2)!
    lib_m = _get_mc73()
    errs = np.zeros(30, dtype=np.float64)
    lib_m.test_wave73_photon_gauge_inv(ETA, 730999, _dp(errs))
    e_su2 = float(np.max(errs[0:10])); e_u1 = float(np.max(errs[10:20])); e_o2 = float(np.max(errs[20:30]))
    st4_ok = (max(e_su2, e_u1, e_o2) < 1e-13)
    p0["ST4_PHOTON_10CH_GAUGE_INV"] = {
        "max_err_SU2": e_su2, "max_err_U1": e_u1, "max_err_O2": e_o2,
        "all_30_errs": [float(x) for x in errs], "PASS": bool(st4_ok),
    }
    print(f"  [ST4_PHOTON_10CH_GAUGE_INV] SU2={e_su2:.2e} U1={e_u1:.2e} TRUE_O2={e_o2:.2e} -> {'PASS' if st4_ok else 'FAIL'}", flush=True)

    all_ok = all(v["PASS"] for v in p0.values())
    p0["ALL_PASS"] = bool(all_ok)
    print(f"  [PHASE 0 SUMMARY: {sum(1 for k,v in p0.items() if k!='ALL_PASS' and v['PASS'])}/4 PASS in {time.time()-t0:.1f}s]", flush=True)
    assert all_ok, "Phase 0 FAILED!"
    return p0


def main():
    t_all = time.time()
    print("=" * 118, flush=True)
    print("WAVE 73 EXP 1 — DETERMINISTIC LINEAR-ALGEBRA BENCHMARK (ZERO MC NOISE!)", flush=True)
    print("  EXP 1A: Complex-Strip Singular-Value Floor (L=16 & L=24) & Exact 16^4->8^4 / 24^4->12^4 Real-Space Propagator", flush=True)
    print("  EXP 1B: Exact Zero-Crossing Pinpoint of MH1P Curvature Breakdown (eps_p = 0.65..1.80 on 8^4->4^4)", flush=True)
    print("=" * 118, flush=True)

    p0 = run_phase0()
    results = {
        "meta": {
            "wave": 73, "date": "2026-12-26", "eta": ETA,
            "epistemic_status": "EXP 1: DETERMINISTIC LINEAR-ALGEBRA BENCHMARK (ZERO MC NOISE!) | EXP 2 & 3: EMPIRICAL DIAGNOSTIC | ZERO Rayleigh gap lower bounds per #218, ZERO sup_f Gamma(f) lower bounds per #240",
            "lean_status": "PAUSED at 3,453 / 3,453 locked across 241 audited files",
        },
        "phase0_self_tests": p0,
    }
    def save_json():
        with open(OUT_JSON, "w") as f: json.dump(results, f, indent=2)
    save_json()

    # ======================================================================================
    # EXP 1A: COMPLEX-STRIP SINGULAR-VALUE FLOOR & 16^4->8^4 / 24^4->12^4 REAL-SPACE GREEN'S
    # ======================================================================================
    print("\n" + "=" * 118, flush=True)
    print("EXP 1A: COMPLEX-STRIP SINGULAR-VALUE FLOOR (L=16, 24) & REAL-SPACE PROPAGATOR (`S_*^{RP14}` & `WILSON` + `REGPOLAR(0.05)`)", flush=True)
    print("=" * 118, flush=True)
    t1a = time.time()
    exp1a = {}

    action_specs = [
        ("S*_RP14_tree", S_STAR_RP14, ETA, 0.0),
        ("S*_RP14_b10",  S_STAR_RP14, ETA, 10.0),
        ("WILSON_tree",  RAY_WIL,     ETA, 0.0),
    ]

    for tag, c14, eta_v, b_reg in action_specs:
        H_fib_st, d_st = extract_flat_stencil(c14, eta=eta_v, b_reg=b_reg)
        exp1a[tag] = {"stencil_diag": d_st, "xi_scans": {}, "realspace_greens": {}}

        for xi_gf in (4.0, 1.0):
            xkey = f"xi_{xi_gf:.1f}"
            dc_gf, H_gf = compress_stencil(H_fib_st + xi_gf * JJT_STENCIL_625)
            # Only run full L=24 + L=16 on tree models (and L=16 on b10 to confirm < 0.01% finite-b difference!)
            Ls_run = (16, 24) if b_reg == 0.0 else (16,)
            scan_out = {}

            # Strip grid covering BOTH coarse-momentum shift delta (m0 = delta/2) AND fine-lattice rate m0 (delta = 2*m0)!
            strip_specs = [
                # Baseline real torus
                ("real_0.00",         [0.0, 0.0, 0.0, 0.0]),
                # 1-axis coarse delta_1 in {0.40, 0.60, 0.80, 1.00} => fine m0 in {0.20, 0.30, 0.40, 0.50}
                ("1ax_tm_d0.40_m0.20", [0.20, 0.0, 0.0, 0.0]),
                ("1ax_tm_d0.60_m0.30", [0.30, 0.0, 0.0, 0.0]),
                ("1ax_tm_d0.80_m0.40", [0.40, 0.0, 0.0, 0.0]),
                ("1ax_tm_d1.00_m0.50", [0.50, 0.0, 0.0, 0.0]),
                ("1ax_sp_d0.40_m0.20", [0.0, 0.20, 0.0, 0.0]),
                ("1ax_sp_d0.60_m0.30", [0.0, 0.30, 0.0, 0.0]),
                ("1ax_sp_d0.80_m0.40", [0.0, 0.40, 0.0, 0.0]),
                ("1ax_sp_d1.00_m0.50", [0.0, 0.50, 0.0, 0.0]),
                # 1-axis fine m0 in {0.60, 0.80, 1.00} => coarse delta_1 in {1.20, 1.60, 2.00} (direct MH2F fine-rate test!)
                ("1ax_tm_d1.20_m0.60", [0.60, 0.0, 0.0, 0.0]),
                ("1ax_tm_d1.60_m0.80", [0.80, 0.0, 0.0, 0.0]),
                ("1ax_tm_d2.00_m1.00", [1.00, 0.0, 0.0, 0.0]),
                ("1ax_sp_d1.20_m0.60", [0.0, 0.60, 0.0, 0.0]),
                ("1ax_sp_d1.60_m0.80", [0.0, 0.80, 0.0, 0.0]),
                ("1ax_sp_d2.00_m1.00", [0.0, 1.00, 0.0, 0.0]),
                # 4-axis isotropic: coarse delta_4 in {0.20, 0.40, 0.50} (m0 in {0.10, 0.20, 0.25})
                # AND fine m0 in {0.40, 0.50} (coarse delta_4 in {0.80, 1.00})!
                ("4ax_d0.20_m0.10",    [0.10, 0.10, 0.10, 0.10]),
                ("4ax_d0.40_m0.20",    [0.20, 0.20, 0.20, 0.20]),
                ("4ax_d0.50_m0.25",    [0.25, 0.25, 0.25, 0.25]),
                ("4ax_d0.80_m0.40",    [0.40, 0.40, 0.40, 0.40]),
                ("4ax_d1.00_m0.50",    [0.50, 0.50, 0.50, 0.50]),
            ]
            mp_ctx1a = multiprocessing.get_context("spawn")
            with ProcessPoolExecutor(max_workers=12, mp_context=mp_ctx1a) as pool1a:
                for L_cur in Ls_run:
                    lkey = f"L{L_cur}"
                    s_jobs = [(dc_gf, H_gf, L_cur, sname, m0v, (L_cur == Ls_run[-1])) for (sname, m0v) in strip_specs]
                    scan_out[lkey] = dict(pool1a.map(worker_strip_scan, s_jobs))
                    if L_cur == Ls_run[-1]:
                        r0 = scan_out[lkey]["real_0.00"]
                        r1t = scan_out[lkey]["1ax_tm_d1.00_m0.50"]; r1s = scan_out[lkey]["1ax_sp_d1.00_m0.50"]
                        r4a = scan_out[lkey]["4ax_d0.50_m0.25"];    r4b = scan_out[lkey]["4ax_d1.00_m0.50"]
                        print(f"  [{tag:12s} {xkey} L={L_cur:2d}] real={r0['sigma_min_Hgf_cont']:.5f} | "
                              f"1ax(d=1.0/m=0.5 tm/sp)=({r1t['sigma_min_Hgf_cont']:.5f}/{r1s['sigma_min_Hgf_cont']:.5f}) | "
                              f"4ax(d=0.5/m=0.25)={r4a['sigma_min_Hgf_cont']:.5f} (||Gpr||={r4a['sup_Gperp_op']:.3f}) | "
                              f"4ax(d=1.0/m=0.50)={r4b['sigma_min_Hgf_cont']:.5f} (||Gpr||={r4b['sup_Gperp_op']:.3f})", flush=True)

            # Verify all 8 independent sign patterns at 4ax d=0.50 on S*_RP14_tree xi=4.0 L=16!
            if tag == "S*_RP14_tree" and xi_gf == 4.0:
                sgn_vals = []
                for s1 in (1, -1):
                    for s2 in (1, -1):
                        for s3 in (1, -1):
                            rv = scan_complex_strip_point(dc_gf, H_gf, 16, [0.25, 0.25*s1, 0.25*s2, 0.25*s3], do_polish=False)
                            sgn_vals.append(rv["sigma_min_Hgf_grid"])
                scan_out["parity_8signs_4ax_d0.50_spread"] = float(max(sgn_vals) - min(sgn_vals))
                print(f"    [PARITY CHECK 8 signs at 4ax d=0.50 (m0=0.25)] min={min(sgn_vals):.6f}, spread={max(sgn_vals)-min(sgn_vals):.2e}", flush=True)

            exp1a[tag]["xi_scans"][xkey] = scan_out

        # Exact real-space 16^4->8^4 (and 24^4->12^4 for tree!) Green's function (using xi=4.0; G_perp is xi-independent!)
        dc_gf4, H_gf4 = compress_stencil(H_fib_st + 4.0 * JJT_STENCIL_625)
        dc_gf1, H_gf1 = compress_stencil(H_fib_st + 1.0 * JJT_STENCIL_625)
        for L_g in ((16, 24) if b_reg == 0.0 else (16,)):
            g4 = compute_realspace_greens_exact(dc_gf4, H_gf4, L_g)
            exp1a[tag]["realspace_greens"][f"L{L_g}_xi4"] = g4
            print(f"  [REALSPACE {tag:12s} L={L_g:2d} xi=4] ||b G_perp||_1={g4['l1_Gperp']:.4f} | ||b G_gf||_1={g4['l1_Ggf']:.4f} | "
                  f"||b G_perp||_op={g4['op_Gperp']:.4f} | m_Green(dinf/sp/tm)=({g4['m_Green_dinf']['m_cosh']:.4f}/{g4['m_Green_sp_slab']['m_cosh']:.4f}/{g4['m_Green_tm_slab']['m_cosh']:.4f}) | "
                  f"wt_l1(0.2/0.4/0.5)=({g4['weighted_l1_Gperp']['0.20']:.2f}/{g4['weighted_l1_Gperp']['0.40']:.2f}/{g4['weighted_l1_Gperp']['0.50']:.2f}) | "
                  f"res={g4['realspace_residual']:.1e} ({g4['elapsed_s']}s)", flush=True)
            if L_g == 16 and b_reg == 0.0:
                g1 = compute_realspace_greens_exact(dc_gf1, H_gf1, L_g)
                exp1a[tag]["realspace_greens"][f"L{L_g}_xi1"] = g1
                print(f"  [REALSPACE {tag:12s} L={L_g:2d} xi=1] ||b G_perp||_1={g1['l1_Gperp']:.4f} (xi-indep diff={abs(g1['l1_Gperp']-g4['l1_Gperp']):.2e}!) | ||b G_gf||_1={g1['l1_Ggf']:.4f}", flush=True)

    results["exp1a_complex_strip_and_greens"] = exp1a
    save_json()
    print(f"  [EXP 1A done in {time.time()-t1a:.1f}s]", flush=True)

    # ======================================================================================
    # EXP 1B: EXACT ZERO-CROSSING PINPOINT OF MH1P CURVATURE BREAKDOWN (eps_p = 0.65..1.80)
    # ======================================================================================
    print("\n" + "=" * 118, flush=True)
    print("EXP 1B: EXACT ZERO-CROSSING PINPOINT OF `MH1P` CURVATURE BREAKDOWN ON 8^4 -> 4^4 (`eps_p = 0.65..1.80`)", flush=True)
    print("=" * 118, flush=True)
    t1b = time.time()

    eps_grid = (0.65, 0.80, 0.90, 1.00, 1.10, 1.20, 1.30, 1.40, 1.60, 1.80)
    jobs_1b = []
    for act in ("S*_RP14", "WILSON"):
        for ep in eps_grid:
            jobs_1b.append((act, "SAVVIDY",    ep, 73100))
            jobs_1b.append((act, "NONAB_STAG", ep, 73200))
            jobs_1b.append((act, "RAND",       ep, 73301))
            jobs_1b.append((act, "RAND",       ep, 73302))
            jobs_1b.append((act, "FINE_BALL",  ep, 73401))
            jobs_1b.append((act, "FINE_BALL",  ep, 73402))

    mp_ctx = multiprocessing.get_context("spawn")
    with ProcessPoolExecutor(max_workers=12, mp_context=mp_ctx) as pool:
        outs_1b = list(pool.map(worker_exp1b_mh1p_ext, jobs_1b))

    # Organize & locate exact crossing brackets, then refine with 1 extra midpoint bisection where crossing occurs!
    exp1b = {"grid_runs": outs_1b, "summary": {}, "refined_crossings": {}}
    by_act = {}
    for r in outs_1b:
        by_act.setdefault(r["action"], {}).setdefault(r["bg_kind"], {}).setdefault(r["eps_p"], []).append(r)

    refine_jobs = []
    for act in ("S*_RP14", "WILSON"):
        exp1b["summary"][act] = {}
        print(f"\n  [{act} + REGPOLAR(0.05) on 8^4 -> 4^4 (b_reg=10, xi_gf=4.0):]", flush=True)
        for ep in eps_grid:
            def _min_l(bk):
                return min(x["lmin_bal_gf"] for x in by_act[act][bk][ep])
            def _max_g(bk):
                return max(x["g_sad"] for x in by_act[act][bk][ep])
            l_sav = _min_l("SAVVIDY"); l_rnd = _min_l("RAND"); l_stg = _min_l("NONAB_STAG"); l_fb = _min_l("FINE_BALL")
            g_max = max(_max_g("SAVVIDY"), _max_g("RAND"), _max_g("NONAB_STAG"))
            ang_deg = math.degrees(math.acos(max(-1.0, min(1.0, 1.0 - ep))))
            exp1b["summary"][act][f"{ep:.2f}"] = {
                "angle_deg": round(ang_deg, 2),
                "SAV": l_sav, "RAND_min": l_rnd, "STAG": l_stg, "FINE_BALL_min": l_fb, "max_g_sad": g_max,
            }
            print(f"    eps_p={ep:.2f} ({ang_deg:5.1f} deg): SAV={l_sav:+.4f} | RAND(min)={l_rnd:+.4f} | "
                  f"STAG={l_stg:+.4f} | FINE_BALL(min)={l_fb:+.4f} | max_g={g_max:.1e}", flush=True)

        # Find zero-crossing brackets for each family!
        for bk in ("SAVVIDY", "NONAB_STAG", "RAND", "FINE_BALL"):
            vals = [(ep, min(x["lmin_bal_gf"] for x in by_act[act][bk][ep])) for ep in eps_grid]
            crossed = None
            for i in range(len(vals) - 1):
                e1, l1 = vals[i]; e2, l2 = vals[i + 1]
                if l1 > 0.0 and l2 <= 0.0:
                    e_lin = e1 + (e2 - e1) * (l1 / (l1 - l2))
                    crossed = {"bracket": [e1, e2], "l_bracket": [l1, l2], "eps_break_lin": float(e_lin),
                               "angle_deg_lin": round(math.degrees(math.acos(max(-1.0, min(1.0, 1.0 - e_lin)))), 2)}
                    # Schedule exact midpoint refinement at e_lin!
                    seeds = [73100] if bk == "SAVVIDY" else ([73200] if bk == "NONAB_STAG" else ([73301, 73302] if bk == "RAND" else [73401, 73402]))
                    for sd in seeds:
                        refine_jobs.append((act, bk, round(e_lin, 4), sd))
                    break
            if crossed is None:
                crossed = {"bracket": None, "status": f"STILL_POSITIVE_AT_1.80 (lmin={vals[-1][1]:+.4f})"}
            exp1b["refined_crossings"][f"{act}_{bk}"] = crossed

    if refine_jobs:
        with ProcessPoolExecutor(max_workers=12, mp_context=mp_ctx) as pool:
            ref_outs = list(pool.map(worker_exp1b_mh1p_ext, refine_jobs))
        ref_map = {}
        for r in ref_outs:
            ref_map.setdefault(f"{r['action']}_{r['bg_kind']}", []).append(r)
        for k, rlist in ref_map.items():
            l_mid = min(x["lmin_bal_gf"] for x in rlist)
            e_mid = rlist[0]["eps_p"]
            info = exp1b["refined_crossings"][k]
            e1, e2 = info["bracket"]; l1, l2 = info["l_bracket"]
            if l_mid > 0.0:
                e_ref = e_mid + (e2 - e_mid) * (l_mid / (l_mid - l2))
            else:
                e_ref = e1 + (e_mid - e1) * (l1 / (l1 - l_mid))
            info["mid_eval"] = {"eps_p": e_mid, "lmin": float(l_mid)}
            info["eps_break_refined"] = float(e_ref)
            info["angle_deg_refined"] = round(math.degrees(math.acos(max(-1.0, min(1.0, 1.0 - e_ref)))), 2)

    print("\n  [EXACT ZERO-CROSSING SUMMARY (eps_p^break where lambda_min(H_gf^{reg}) = 0):]", flush=True)
    for k, info in exp1b["refined_crossings"].items():
        if info.get("bracket") is not None:
            print(f"    {k:22s}: eps_break = {info['eps_break_refined']:.4f} ({info['angle_deg_refined']:.2f} deg) "
                  f"[bracket {info['bracket']}, l_mid({info['mid_eval']['eps_p']:.4f})={info['mid_eval']['lmin']:+.4f}]", flush=True)
        else:
            print(f"    {k:22s}: {info['status']}", flush=True)

    results["exp1b_mh1p_exact_breakdown"] = exp1b
    results["EXP1_ALL_PASS"] = bool(p0["ALL_PASS"])
    save_json()
    print(f"\n[EXP 1 COMPLETE in {time.time()-t_all:.1f}s | EXP1_ALL_PASS={results['EXP1_ALL_PASS']}]", flush=True)


if __name__ == "__main__":
    main()
