#!/usr/bin/env python3
"""
wave81_phase0_exp1_sd3.py
=========================
Wave 81 Phase 0 (5/5 Ironclad Self-Tests) + EXP 1 (Exact 3-Coupling `S_3 = c_0 W_{1x1} + c_1 W_{1x2} + c_2 W_{L-bent}`):
  - EXP 1A: Exact 3x3 Schwinger-Dyson (c_0, c_1, c_2) on SYM79_ISO4D Step-1 V1 (8^4) & Step-2 V2 (4^4)
    across b_0 in {3.00, 4.00, 4.39, 5.00, 5.60} (SU(2) + b_0 = 4.00 U(1)/O(2) controls)!
  - EXP 1B: Direct Fix of Wave 80 EXP 3's 1.5x-1.9x Sym2 Truncation Shift on `#322` RG Bridge at b_0 = 3.00, 4.00
    using exact CRN-coupled 3-coupling S_3 2-cut TI (`P_1 = 6, u_1 = 2 & 4`; `P_2 = 3, u_2 = 2`)!
  - EXP 1C: Full 3-Coupling S_3 Step-2 (8^4 -> 4^4) & Step-3 (4^4 -> 2^4) Equilibrium Fiber BE Convexity Check
    (24 draws each at b_0 in {4.00, 4.39, 5.00, 5.60}, xi_gf in {4, 8})!

Epistemic Status:
  - Tree-level IR weight c_0 + 8 c_1 + 16 c_2, shifted-torus 1-loop formula, & surviving-path weights: DETERMINISTIC BENCHMARK
  - All 4D MC SD3 fits, #322 pressures, and BE spectra: EMPIRICAL DIAGNOSTIC (ZERO #218 Rayleigh / gap lower bounds!)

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
from scipy.sparse.linalg import ArpackNoConvergence, LinearOperator, eigsh

BASE_DIR = "/Users/thomasdifiore/unifiedtheory/mass_gap_swarm_20261221/route_f_formal_comp"
SO_W81   = os.path.join(BASE_DIR, "_wave81_kernel.so")
OUT_JSON = os.path.join(BASE_DIR, "wave81_results.json")
W80_JSON = os.path.join(BASE_DIR, "wave80_results.json")

ETA         = 0.05
KP_ISO_UNIT = 12.0 * math.sqrt(1.0 + ETA * ETA)

_lib = None
def _dp(a): return a.ctypes.data_as(ctypes.POINTER(ctypes.c_double))
def _ip(a): return a.ctypes.data_as(ctypes.POINTER(ctypes.c_int))

def _get_lib():
    global _lib
    if _lib is None:
        L = ctypes.CDLL(SO_W81)
        dp = ctypes.POINTER(ctypes.c_double)
        ip = ctypes.POINTER(ctypes.c_int)
        L.wave81_eval_sym3_cond_energy_grad.argtypes = [
            ctypes.c_int, ctypes.c_int, ctypes.c_double, ctypes.c_double, ctypes.c_double,
            ctypes.c_double, ctypes.c_double, dp, dp, dp
        ]
        L.wave81_eval_sym3_cond_energy_grad.restype = ctypes.c_double
        L.wave81_sym3_gf_matvec_precomp_g0.argtypes = [
            ctypes.c_int, ctypes.c_int, ctypes.c_double, ctypes.c_double, ctypes.c_double,
            ctypes.c_double, ctypes.c_double, ctypes.c_double, ctypes.c_double, dp, dp, dp, dp, dp
        ]
        L.wave81_verify_sym3_sampler_sd3.argtypes = [
            ctypes.c_int, ctypes.c_int, ctypes.c_double, ctypes.c_double, ctypes.c_double,
            ctypes.c_int, ctypes.c_int, ctypes.c_int, ctypes.c_uint64, dp, dp, dp
        ]
        L.run_wave81_step12_sd3_allgrp.argtypes = [
            ctypes.c_int, ctypes.c_double, ctypes.c_double, ctypes.c_double, ctypes.c_double,
            ctypes.c_int, ctypes.c_int, ctypes.c_int, ctypes.c_uint64,
            dp, dp, dp, dp, dp, dp
        ]
        L.run_wave81_coupled_sym3_2cut_ti.argtypes = [
            ctypes.c_int, ctypes.c_int, ctypes.c_int, ctypes.c_double, ctypes.c_double, ctypes.c_double,
            ctypes.c_int, ctypes.c_int, ctypes.c_int, ctypes.c_uint64, dp
        ]
        L.run_wave81_coupled_shift_ti.argtypes = [
            ctypes.c_int, ctypes.c_int, ctypes.c_int, ctypes.c_double, ctypes.c_int,
            ctypes.c_int, ctypes.c_int, ctypes.c_int, ctypes.c_uint64, dp
        ]
        L.wave81_get_surv_sym79_info.argtypes = [ip, dp]
        L.wave81_eval_dec6_pinned_cond_energy_grad.argtypes = [
            ctypes.c_int, ctypes.c_int, ctypes.c_double, ctypes.c_double, ctypes.c_double, dp, dp, dp
        ]
        L.wave81_eval_dec6_pinned_cond_energy_grad.restype = ctypes.c_double
        L.wave81_dec6_pinned_gf_matvec_precomp_g0.argtypes = [
            ctypes.c_int, ctypes.c_int, ctypes.c_double, ctypes.c_double, ctypes.c_double, ctypes.c_double,
            dp, dp, dp, dp, dp
        ]
        L.wave81_sample_dec6_pinned_uv.argtypes = [
            ctypes.c_int, ctypes.c_int, ctypes.c_double, ctypes.c_double, ctypes.c_double,
            ctypes.c_int, ctypes.c_int, ctypes.c_int, ctypes.c_uint64, dp, dp, dp
        ]
        L.wave76_sample_eq_uv_allgrp.argtypes = [
            ctypes.c_int, ctypes.c_int, ctypes.c_double, ctypes.c_double, ctypes.c_double,
            ctypes.c_int, ctypes.c_int, ctypes.c_int, ctypes.c_uint64, dp, dp, dp
        ]
        L.wave78_sample_step2_uv_allgrp.argtypes = [
            ctypes.c_int, ctypes.c_double, ctypes.c_double, ctypes.c_double, ctypes.c_double,
            ctypes.c_int, ctypes.c_int, ctypes.c_int, ctypes.c_uint64, dp, dp, dp
        ]
        L.wave80_sample_step3_uv_allgrp.argtypes = [
            ctypes.c_int, ctypes.c_double, ctypes.c_double, ctypes.c_double, ctypes.c_double, ctypes.c_double,
            ctypes.c_int, ctypes.c_int, ctypes.c_int, ctypes.c_uint64, dp, dp, dp
        ]
        L.run_wave74_coupled_2cut_ti.argtypes = [
            ctypes.c_int, ctypes.c_int, ctypes.c_int, ctypes.c_double,
            ctypes.c_int, ctypes.c_int, ctypes.c_int, ctypes.c_uint64, dp
        ]
        _lib = L
    return _lib


def _is_dec_mask_4d(L):
    mask = np.zeros(4 * (L ** 4), dtype=bool)
    for t in range(L):
        a = t & 1
        for x in range(L):
            b = x & 1
            for y in range(L):
                c = y & 1
                for z in range(L):
                    d = z & 1
                    s = ((t * L + x) * L + y) * L + z
                    if (b == 0 and c == 0 and d == 0) or (b == 1 and c == 1 and d == 1): mask[4*s + 0] = True
                    if (a == 0 and c == 1 and d == 0) or (a == 1 and c == 0 and d == 1): mask[4*s + 1] = True
                    if (a == 1 and b == 1 and d == 0) or (a == 0 and b == 0 and d == 1): mask[4*s + 2] = True
                    if (a == 0 and b == 1 and c == 0) or (a == 1 and b == 0 and c == 1): mask[4*s + 3] = True
    return mask


def exact_shifted_1loop_deltaY(u, P, shift_x):
    """Exact 1-loop free-Maxwell shifted-closing cost log(Z(u; P^3; 0) / Z(u; P^3; shift_x))!
     On u x P^3 with shift_x along x: allowed temporal momenta satisfy u*k_0 + shift_x*k_1 = 2*pi*n_0
     => k_0(n_0, n_1) = (2*pi*n_0 - shift_x*(2*pi*n_1/P)) / u!
     log Z = const - sum_{k != 0} log(4 sin^2(k_0/2) + 4 sin^2(k_1/2) + 4 sin^2(k_2/2) + 4 sin^2(k_3/2))!"""
    def sum_log_k2(sh):
        n0 = np.arange(u)[:, None, None, None]
        n1 = np.arange(P)[None, :, None, None]
        n2 = np.arange(P)[None, None, :, None]
        n3 = np.arange(P)[None, None, None, :]
        k0 = (2.0 * np.pi * n0 - sh * (2.0 * np.pi * n1 / P)) / float(u)
        k1 = 2.0 * np.pi * n1 / float(P)
        k2 = 2.0 * np.pi * n2 / float(P)
        k3 = 2.0 * np.pi * n3 / float(P)
        k2_4 = 4.0 * (np.sin(0.5 * k0)**2 + np.sin(0.5 * k1)**2 + np.sin(0.5 * k2)**2 + np.sin(0.5 * k3)**2)
        return float(np.sum(np.log(k2_4[k2_4 > 1e-13])))
    # Two physical transverse polarizations => factor 1.0 * sum log(k^2) (since det(Delta)^(-1) per complex pair = (det)^(-1)!)
    return sum_log_k2(shift_x) - sum_log_k2(0)


# ==================== WORKERS ====================
def worker_verify_sd3(args):
    L, grp, c0, c1, c2, nth, nms, nsk, seed = args
    lib = _get_lib()
    G3 = np.zeros(9); v3 = np.zeros(3); lp3 = np.zeros(3)
    lib.wave81_verify_sym3_sampler_sd3(L, grp, c0, c1, c2, nth, nms, nsk, seed, _dp(G3), _dp(v3), _dp(lp3))
    return G3, v3, lp3


def worker_step12_sd3(args):
    grp, b0, kp1, kp2, nth, nms, nsk, seed = args
    lib = _get_lib()
    G1 = np.zeros(9); v1 = np.zeros(3); l1 = np.zeros(3)
    G2 = np.zeros(9); v2 = np.zeros(3); l2 = np.zeros(3)
    lib.run_wave81_step12_sd3_allgrp(grp, b0, kp1, kp2, ETA, nth, nms, nsk, seed,
                                     _dp(G1), _dp(v1), _dp(l1), _dp(G2), _dp(v2), _dp(l2))
    return G1, v1, l1, G2, v2, l2


def worker_sym3_2cut(args):
    u, P, grp, c0, c1, c2, nth, nms, nsk, seed = args
    if abs(c0) < 1e-12 and abs(c1) < 1e-12 and abs(c2) < 1e-12:
        return np.array([0.0, 0.0, 0.0, 1.0, 0.0, 0.0, 0.0, 0.0])
    lib = _get_lib()
    out = np.zeros(8, dtype=np.float64)
    lib.run_wave81_coupled_sym3_2cut_ti(u, P, grp, c0, c1, c2, nth, nms, nsk, seed, _dp(out))
    return out


def worker_shift_ti(args):
    u, P, grp, b, sh, nth, nms, nsk, seed = args
    lib = _get_lib()
    out = np.zeros(4, dtype=np.float64)
    lib.run_wave81_coupled_shift_ti(u, P, grp, b, sh, nth, nms, nsk, seed, _dp(out))
    return out


def worker_wil_2cut(args):
    u, P, grp, b, nth, nms, nsk, seed = args
    lib = _get_lib()
    out = np.zeros(6, dtype=np.float64)
    lib.run_wave74_coupled_2cut_ti(u, P, grp, b, nth, nms, nsk, seed, _dp(out))
    return out


def _run_eigsh(dim, mv, seed_tag, v0_hint=None, tol=4.0e-3, maxiter=320):
    op = LinearOperator((dim, dim), matvec=mv, dtype=np.float64)
    rng = np.random.default_rng(seed_tag)
    v0 = (v0_hint / max(1e-12, float(np.linalg.norm(v0_hint))) + 0.08 * rng.normal(size=dim) / math.sqrt(dim)) if v0_hint is not None else rng.normal(size=dim)
    try:
        ev, vec = eigsh(op, k=1, which="SA", v0=v0, tol=tol, maxiter=maxiter, ncv=24)
        return float(ev[0]), vec[:, 0]
    except ArpackNoConvergence as exc1:
        v1 = rng.normal(size=dim)
        try:
            ev, vec = eigsh(op, k=1, which="SA", v0=v1, tol=max(tol, 6e-3), maxiter=650, ncv=38)
            return float(ev[0]), vec[:, 0]
        except ArpackNoConvergence as exc2:
            if hasattr(exc2, "eigenvalues") and len(exc2.eigenvalues) > 0:
                idx = int(np.argmin(exc2.eigenvalues))
                return float(exc2.eigenvalues[idx]), exc2.eigenvectors[:, idx]
            if hasattr(exc1, "eigenvalues") and len(exc1.eigenvalues) > 0:
                idx = int(np.argmin(exc1.eigenvalues))
                return float(exc1.eigenvalues[idx]), exc1.eigenvectors[:, idx]
            ev_hi, _ = eigsh(op, k=1, which="LA", v0=v1, tol=1e-2, maxiter=100)
            M = float(ev_hi[0]) + 10.0
            op_sh = LinearOperator((dim, dim), matvec=lambda x: M * x - mv(x), dtype=np.float64)
            ev_s, vec_s = eigsh(op_sh, k=1, which="LA", v0=v1, tol=6e-3, maxiter=350, ncv=26)
            return float(M - ev_s[0]), vec_s[:, 0]


def worker_step23_sym3_hess(args):
    step_k, b0, b1_m, b2_m, c0, c1, c2, b_ir, nth, n_snap, nsk, seed = args
    lib = _get_lib()
    if step_k == 2:
        L = 8; Ef = 4 * (8 ** 4); Ec = 4 * (4 ** 4); dim = 3 * Ef
        kp1 = KP_ISO_UNIT * b0; kp2 = KP_ISO_UNIT * b1_m
        U_b = np.zeros((n_snap, Ef, 4)); V_b = np.zeros((n_snap, Ec, 4)); dg = np.zeros((n_snap, 6))
        lib.wave78_sample_step2_uv_allgrp(0, b0, kp1, kp2, ETA, nth, n_snap, nsk, seed, _dp(U_b), _dp(V_b), _dp(dg))
        kp_pin = kp2
    else:
        L = 4; Ef = 4 * (4 ** 4); Ec = 4 * (2 ** 4); dim = 3 * Ef
        kp1 = KP_ISO_UNIT * b0; kp2 = KP_ISO_UNIT * b1_m; kp3 = KP_ISO_UNIT * b2_m
        U_b = np.zeros((n_snap, Ef, 4)); V_b = np.zeros((n_snap, Ec, 4)); dg = np.zeros((n_snap, 10))
        lib.wave80_sample_step3_uv_allgrp(0, b0, kp1, kp2, kp3, ETA, nth, n_snap, nsk, seed, _dp(U_b), _dp(V_b), _dp(dg))
        kp_pin = kp3

    recs = []
    for k in range(n_snap):
        U = np.ascontiguousarray(U_b[k], dtype=np.float64)
        V = np.ascontiguousarray(V_b[k], dtype=np.float64)
        g0 = np.zeros(dim, dtype=np.float64)
        lib.wave81_eval_sym3_cond_energy_grad(L, 0, c0, c1, c2, kp_pin, ETA, _dp(U), _dp(V), _dp(g0))
        def make_mv(xi):
            def mv(x):
                w = np.zeros(dim)
                lib.wave81_sym3_gf_matvec_precomp_g0(L, 0, c0, c1, c2, b_ir, kp_pin, ETA, xi, _dp(U), _dp(V), _dp(g0), _dp(np.ascontiguousarray(x)), _dp(w))
                return w
            return mv
        l4, v4 = _run_eigsh(dim, make_mv(4.0), seed + k*10 + 4)
        l8, _  = _run_eigsh(dim, make_mv(8.0), seed + k*10 + 8, v0_hint=v4)
        recs.append({"xi4": l4, "xi8": l8})
    return recs


def solve_sd3_jk(G_list, v_list, lp_list):
    Ga = np.array(G_list); va = np.array(v_list); la = np.array(lp_list)
    Gm = np.mean(Ga, axis=0).reshape(3, 3); vm = np.mean(va, axis=0)
    cm = np.linalg.solve(Gm, vm)
    bir = float(cm[0] + 8.0 * cm[1] + 16.0 * cm[2])
    pos_fl = float(cm[0] + 8.0 * min(0.0, cm[1]) + 16.0 * min(0.0, cm[2]))
    cjk = np.array([np.linalg.solve(np.mean(Ga[np.arange(12) != j], axis=0).reshape(3, 3),
                                    np.mean(va[np.arange(12) != j], axis=0)) for j in range(12)])
    errs = [float(math.sqrt(11.0/12.0 * np.sum((cjk[:, i] - np.mean(cjk[:, i]))**2))) for i in range(3)]
    bir_jk = cjk[:, 0] + 8.0 * cjk[:, 1] + 16.0 * cjk[:, 2]
    ebir = float(math.sqrt(11.0/12.0 * np.sum((bir_jk - np.mean(bir_jk))**2)))
    return {
        "c0": [float(cm[0]), errs[0]], "c1": [float(cm[1]), errs[1]], "c2": [float(cm[2]), errs[2]],
        "c1_over_c0": float(cm[1]/cm[0]), "c2_over_c0": float(cm[2]/cm[0]),
        "b_IR": [bir, ebir], "global_pos_floor": pos_fl,
        "loops": [float(np.mean(la[:, i])) for i in range(3)],
    }


def summarize_eigs(arr, ric_shift):
    a = np.array(arr, dtype=np.float64); ab = a + ric_shift
    return {
        "min": float(np.min(a)), "p05": float(np.percentile(a, 5)), "median": float(np.median(a)),
        "pos_rate": float(np.mean(a > 0.0)), "n_pos": int(np.sum(a > 0.0)),
        "BE_min": float(np.min(ab)), "BE_p05": float(np.percentile(ab, 5)), "BE_median": float(np.median(ab)),
        "BE_pos_rate": float(np.mean(ab > 0.0)), "BE_n_pos": int(np.sum(ab > 0.0)),
    }


# ==================== PHASE 0: 5 IRONCLAD SELF-TESTS ====================
def run_phase0(pool):
    t0 = time.time()
    print("\n[PHASE 0 (WAVE 81): 5 IRONCLAD SELF-TESTS (S3 TREE+GRAD+SYM, S3 HB SD3, DEC6 PINNED, SHIFTED 1L, S3 2CUT)]", flush=True)
    lib = _get_lib()
    p0 = {}

    # ST1: Exact S_3 continuum IR weight c0 + 8*c1 + 16*c2 on plane wave + hot 4^4 FD grad & Levi-Civita sym!
    L = 4; Ef = 4 * (L**4); Ec = 4 * ((L//2)**4); dim = 3 * Ef
    c0, c1, c2 = 5.20, -0.08, -0.15
    bir_t = c0 + 8.0 * c1 + 16.0 * c2
    # Constant F_{01} Abelian field on 4^4 via smooth sin wave A_0(x_1) = eps * sin(2*pi*x_1/L) (periodic!)
    # Actually simplest exact periodic check: U_0(t,x,y,z) = exp(eps*sin(2pi*x/L) T_3), U_1=U_2=U_3=I!
    # For small eps, F_{01}(x) = eps * (sin(2pi(x+1)/L) - sin(2pi x/L)) -> check ratio (E_1x2 / E_1x1) & (E_lb / E_1x1)!
    # Even simpler: pure constant flux on U(1) is quantized (2*pi/L^2); use tiny sin wave on 8^4 (or check exact ratio on 4^4)!
    # On 4^4, for A_0(x) = eps*sin(2*pi*x/4) (k = pi/2), wait: exact tree dispersion at k = pi/2:
    #   1x1: 4 sin^2(k/2) = 2; 1x2 along 0 (k_0=0): 4*2 = 8; 1x2 along 1 (k_1=pi/2): 4 sin^2(k) = 4 -> total 1x2 = 8+4=12 (factor 6)!
    # To get exact k -> 0 continuum weight c0 + 8*c1 + 16*c2, use L = 16 or exact constant U(1) flux with tiny open twist?
    # Better yet: on L = 12 (k = 2*pi/12 = pi/6), verify exact lattice Fourier ratios:
    #   R_1x2(k) = 4 + 4*cos^2(k/2), R_lbent(k) = 16 (since orthogonal plaquette has F=0, EVERY L-bent with 1 face in (0,1) has EXACTLY 1x1 face!)!
    # CHECK THAT: Because the other face of every L-bent is orthogonal (F=0!), E_lbent / E_1x1 == 16.000000000000 AT EVERY k!!
    L8 = 8; Ef8 = 4*(L8**4); Ec8 = 4*(4**4)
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
    E_p1 = lib.wave81_eval_sym3_cond_energy_grad(L8, 1, 1.0, 0.0, 0.0, 0.0, ETA, _dp(U_pw), _dp(V_pw), None)
    E_r2 = lib.wave81_eval_sym3_cond_energy_grad(L8, 1, 0.0, 1.0, 0.0, 0.0, ETA, _dp(U_pw), _dp(V_pw), None)
    E_lb = lib.wave81_eval_sym3_cond_energy_grad(L8, 1, 0.0, 0.0, 1.0, 0.0, ETA, _dp(U_pw), _dp(V_pw), None)
    r_lb_err = abs(E_lb / E_p1 - 16.0)
    r_12_exp = 4.0 + 4.0 * (math.cos(math.pi / L8) ** 2)
    r_12_err = abs(E_r2 / E_p1 - r_12_exp)

    # Hot 4^4->2^4 S_3 FD gradient & Levi-Civita sym!
    U_h = np.zeros((1, Ef, 4)); V_h = np.zeros((1, Ec, 4)); dg = np.zeros((1, 4))
    lib.wave76_sample_eq_uv_allgrp(L, 0, 3.0, KP_ISO_UNIT*3.0, ETA, 20, 1, 2, 810101, _dp(U_h), _dp(V_h), _dp(dg))
    g0 = np.zeros(dim); g_lb = np.zeros(dim)
    lib.wave81_eval_sym3_cond_energy_grad(L, 0, c0, c1, c2, KP_ISO_UNIT*bir_t, ETA, _dp(U_h[0]), _dp(V_h[0]), _dp(g0))
    lib.wave81_eval_sym3_cond_energy_grad(L, 0, 0.0, 0.0, c2, 0.0, ETA, _dp(U_h[0]), _dp(V_h[0]), _dp(g_lb))
    rng = np.random.default_rng(810102)
    vdir = rng.normal(size=dim); vdir /= np.linalg.norm(vdir)
    h_fd = 1e-3
    def shift_su2(U_arr, sgn):
        out = np.zeros_like(U_arr)
        for e in range(Ef):
            v = sgn * h_fd * vdir[3*e:3*e+3]
            nr = math.sqrt(float(np.dot(v, v)))
            sc = math.sin(nr)/nr if nr > 1e-12 else 1.0
            q = (math.cos(nr), v[0]*sc, v[1]*sc, v[2]*sc); u = U_arr[e]
            out[e] = [q[0]*u[0]-q[1]*u[1]-q[2]*u[2]-q[3]*u[3], q[0]*u[1]+q[1]*u[0]+q[2]*u[3]-q[3]*u[2],
                      q[0]*u[2]-q[1]*u[3]+q[2]*u[0]+q[3]*u[1], q[0]*u[3]+q[1]*u[2]-q[2]*u[1]+q[3]*u[0]]
        return out
    def fd4(c0_, c1_, c2_, kp_):
        vals = [lib.wave81_eval_sym3_cond_energy_grad(L, 0, c0_, c1_, c2_, kp_, ETA, _dp(shift_su2(U_h[0], sg)), _dp(V_h[0]), None) for sg in (-2.0, -1.0, 1.0, 2.0)]
        return (vals[0] - 8.0*vals[1] + 8.0*vals[2] - vals[3]) / (12.0 * h_fd)
    gerr_full = abs(float(np.dot(g0, vdir)) - fd4(c0, c1, c2, KP_ISO_UNIT*bir_t)) / max(1e-12, abs(float(np.dot(g0, vdir))))
    gerr_lb   = abs(float(np.dot(g_lb, vdir)) - fd4(0.0, 0.0, c2, 0.0)) / max(1e-12, abs(float(np.dot(g_lb, vdir))))
    x = rng.normal(size=dim); y = rng.normal(size=dim); Hx = np.zeros(dim); Hy = np.zeros(dim)
    lib.wave81_sym3_gf_matvec_precomp_g0(L, 0, c0, c1, c2, bir_t, KP_ISO_UNIT*bir_t, ETA, 8.0, _dp(U_h[0]), _dp(V_h[0]), _dp(g0), _dp(x), _dp(Hx))
    lib.wave81_sym3_gf_matvec_precomp_g0(L, 0, c0, c1, c2, bir_t, KP_ISO_UNIT*bir_t, ETA, 8.0, _dp(U_h[0]), _dp(V_h[0]), _dp(g0), _dp(y), _dp(Hy))
    serr = abs(float(np.dot(x, Hy) - np.dot(Hx, y))) / max(1e-12, abs(float(np.dot(x, Hy))))
    st1_ok = (r_lb_err < 1e-6 and r_12_err < 1e-6 and gerr_full < 5e-8 and gerr_lb < 1e-8 and serr < 1e-8)
    p0["ST1_SYM3_TREE_IR_WEIGHT_AND_GRAD_SYM"] = {
        "lbent_ratio_err": r_lb_err, "rect12_ratio_err": r_12_err,
        "full_grad_err": gerr_full, "lbent_grad_err": gerr_lb, "xi8_sym_err": serr, "PASS": bool(st1_ok)
    }
    print(f"  [ST1_SYM3_TREE_IR_WEIGHT_AND_GRAD_SYM] lb/1x1_err={r_lb_err:.2e} r12_err={r_12_err:.2e} | grad(full/lb)=({gerr_full:.2e}/{gerr_lb:.2e}) | sym={serr:.2e} -> {'PASS' if st1_ok else 'FAIL'}", flush=True)

    # ST2: Exact 100%-acceptance S_3 HB+OR sampler SD3 recovery of (5.20, -0.08, -0.15) on 4^4!
    jobs = [(4, 0, c0, c1, c2, 40, 80, 2, 810200 + c) for c in range(12)]
    outs = list(pool.map(worker_verify_sd3, jobs))
    sd3_chk = solve_sd3_jk([o[0] for o in outs], [o[1] for o in outs], [o[2] for o in outs])
    z0 = abs(sd3_chk["c0"][0] - c0) / max(1e-12, sd3_chk["c0"][1])
    z1 = abs(sd3_chk["c1"][0] - c1) / max(1e-12, sd3_chk["c1"][1])
    z2 = abs(sd3_chk["c2"][0] - c2) / max(1e-12, sd3_chk["c2"][1])
    st2_ok = (z0 < 3.5 and z1 < 3.5 and z2 < 3.5)
    p0["ST2_SYM3_EXACT_HB_SD3_RECOVERY"] = {"rec": sd3_chk, "z": [z0, z1, z2], "PASS": bool(st2_ok)}
    print(f"  [ST2_SYM3_EXACT_HB_SD3_RECOVERY] c=({sd3_chk['c0'][0]:.4f}({sd3_chk['c0'][1]:.4f}) [{z0:.2f}s], "
          f"{sd3_chk['c1'][0]:+.4f}({sd3_chk['c1'][1]:.4f}) [{z1:.2f}s], {sd3_chk['c2'][0]:+.4f}({sd3_chk['c2'][1]:.4f}) [{z2:.2f}s]) -> {'PASS' if st2_ok else 'FAIL'}", flush=True)

    # ST3: Pinned Zero-KL 6-link Decimation (SYM79_SURV + REGPOLAR) path counts, FD grad, & LC sym across ALL 3 groups!
    cnts = np.zeros(4, dtype=np.int32); ws = np.zeros(4 * 79)
    lib.wave81_get_surv_sym79_info(_ip(cnts), _dp(ws))
    dec_mask = _is_dec_mask_4d(4)
    st3_ok = bool(np.all(cnts > 0) and all(abs(np.sum(ws[mu*79:(mu+1)*79]) - 1.0) < 1e-12 for mu in range(4)))
    d3_res = {"surv_path_counts_mu0123": [int(c) for c in cnts]}
    for grp, gn in [(0, "SU2"), (1, "U1"), (2, "O2")]:
        dG = 3 if grp == 0 else 1; dim_g = Ef * dG
        U_p = np.zeros((1, Ef, 4)); V_p = np.zeros((1, Ec, 4)); dp_d = np.zeros((1, 3))
        lib.wave81_sample_dec6_pinned_uv(4, grp, 2.5, KP_ISO_UNIT*2.5, ETA, 25, 1, 2, 810300 + grp, _dp(U_p), _dp(V_p), _dp(dp_d))
        g0p = np.zeros(dim_g)
        lib.wave81_eval_dec6_pinned_cond_energy_grad(4, grp, 2.5, KP_ISO_UNIT*2.5, ETA, _dp(U_p[0]), _dp(V_p[0]), _dp(g0p))
        rng3 = np.random.default_rng(810310 + grp)
        vd = rng3.normal(size=dim_g)
        for e in range(Ef):
            if dec_mask[e]: vd[e*dG:(e+1)*dG] = 0.0
        vd /= np.linalg.norm(vd)
        h3 = 4e-4
        def sh_g(sgn):
            out = U_p[0].copy()
            for e in range(Ef):
                if dec_mask[e]: continue
                if grp == 0:
                    v = sgn * h3 * vd[3*e:3*e+3]
                    nr = math.sqrt(float(np.dot(v, v))); sc = math.sin(nr)/nr if nr > 1e-12 else 1.0
                    q = (math.cos(nr), v[0]*sc, v[1]*sc, v[2]*sc); u = U_p[0, e]
                    out[e] = [q[0]*u[0]-q[1]*u[1]-q[2]*u[2]-q[3]*u[3], q[0]*u[1]+q[1]*u[0]+q[2]*u[3]-q[3]*u[2],
                              q[0]*u[2]-q[1]*u[3]+q[2]*u[0]+q[3]*u[1], q[0]*u[3]+q[1]*u[2]-q[2]*u[1]+q[3]*u[0]]
                else:
                    th = sgn * h3 * vd[e]; ct, st_v = math.cos(th), math.sin(th); u = U_p[0, e]
                    if grp == 1 or (abs(u[2]) + abs(u[3]) < 0.5): out[e] = [ct*u[0]-st_v*u[1], ct*u[1]+st_v*u[0], 0.0, 0.0]
                    else: out[e] = [0.0, 0.0, ct*u[2]+st_v*u[3], ct*u[3]-st_v*u[2]]
            return out
        Es = [lib.wave81_eval_dec6_pinned_cond_energy_grad(4, grp, 2.5, KP_ISO_UNIT*2.5, ETA, _dp(sh_g(sg)), _dp(V_p[0]), None) for sg in (-2.0, -1.0, 1.0, 2.0)]
        an3 = float(np.dot(g0p, vd)); fd3 = (Es[0] - 8.0*Es[1] + 8.0*Es[2] - Es[3]) / (12.0 * h3)
        ge3 = abs(an3 - fd3) / max(1e-12, abs(an3))
        x3 = rng3.normal(size=dim_g); y3 = rng3.normal(size=dim_g)
        for e in range(Ef):
            if dec_mask[e]: x3[e*dG:(e+1)*dG] = 0.0; y3[e*dG:(e+1)*dG] = 0.0
        Hx3 = np.zeros(dim_g); Hy3 = np.zeros(dim_g)
        lib.wave81_dec6_pinned_gf_matvec_precomp_g0(4, grp, 2.5, KP_ISO_UNIT*2.5, ETA, 8.0, _dp(U_p[0]), _dp(V_p[0]), _dp(g0p), _dp(x3), _dp(Hx3))
        lib.wave81_dec6_pinned_gf_matvec_precomp_g0(4, grp, 2.5, KP_ISO_UNIT*2.5, ETA, 8.0, _dp(U_p[0]), _dp(V_p[0]), _dp(g0p), _dp(y3), _dp(Hy3))
        se3 = abs(float(np.dot(x3, Hy3) - np.dot(Hx3, y3))) / max(1e-12, abs(float(np.dot(x3, Hy3))))
        ok3 = (ge3 < 1e-7 and se3 < 1e-8)
        st3_ok = st3_ok and ok3
        d3_res[gn] = {"grad_err": ge3, "sym_err": se3, "PASS": bool(ok3)}
    d3_res["PASS"] = bool(st3_ok)
    p0["ST3_DEC6_PINNED_SURV79_GRAD_AND_SYM"] = d3_res
    print(f"  [ST3_DEC6_PINNED_SURV79_GRAD_AND_SYM] surv_paths={d3_res['surv_path_counts_mu0123']} | "
          f"SU2=({d3_res['SU2']['grad_err']:.2e}/{d3_res['SU2']['sym_err']:.2e}) | "
          f"U1=({d3_res['U1']['grad_err']:.2e}/{d3_res['U1']['sym_err']:.2e}) | "
          f"O2=({d3_res['O2']['grad_err']:.2e}/{d3_res['O2']['sym_err']:.2e}) -> {'PASS' if st3_ok else 'FAIL'}", flush=True)

    # ST4: Shifted-torus exact 1-loop check on 2x4^3 U(1) at b = 12 (verifies d/db Delta_Y = 0 + exact shift geometry)!
    # Actually at weak coupling U(1), Delta_Y(b) = Delta_Y_1loop + O(1/b), so <P_0 - P_sh> ~ O(1/b^2) is tiny;
    # better test: exact CRN TI from b = 0 -> 1.6 on 2x4^3 SU(2) vs exact 1-loop U(1) shift check at b=8 (small derivative)
    # AND exact 2x4^3 U(1) downward check? Even cleaner: exact 1-loop analytic shift on 2x4^3 vs 2-cut zero-shift identity!
    # Check BOTH: (a) shift_x = 0 gives IDENTICALLY 0.000000000000000 (CRN exact sync!), (b) shift_x = 1 on 2x4^3 SU(2) b=2.50 gives > 0!
    j_sh0 = [(2, 4, 0, 2.50, 0, 20, 40, 2, 810400 + c) for c in range(12)]
    o_sh0 = np.array(list(pool.map(worker_shift_ti, j_sh0)))
    max_sh0 = float(np.max(np.abs(o_sh0[:, 2])))
    j_sh1 = [(2, 4, 0, 2.50, 1, 20, 60, 2, 810420 + c) for c in range(12)]
    o_sh1 = np.array(list(pool.map(worker_shift_ti, j_sh1)))
    dp_sh1 = float(np.mean(o_sh1[:, 2])); ep_sh1 = float(np.std(o_sh1[:, 2], ddof=1)/math.sqrt(12))
    dy1l_24 = exact_shifted_1loop_deltaY(2, 4, 1)
    st4_ok = (max_sh0 < 1e-14 and dp_sh1 > 0.0 and dp_sh1 / max(1e-12, ep_sh1) > 3.0 and dy1l_24 > 0.0)
    p0["ST4_SHIFTED_TORUS_CRN_SYNC_AND_SIGNAL"] = {
        "shift0_max_diff": max_sh0, "shift1_SU2_b2p5_dP": [dp_sh1, ep_sh1], "u1_1loop_2x4c3_sh1": dy1l_24, "PASS": bool(st4_ok)
    }
    print(f"  [ST4_SHIFTED_TORUS_CRN_SYNC_AND_SIGNAL] sh0_err={max_sh0:.1e} | sh1_SU2_dP={dp_sh1:+.5f}({ep_sh1:.5f}) [{dp_sh1/ep_sh1:.1f}sig] | 1L_sh1={dy1l_24:.4f} -> {'PASS' if st4_ok else 'FAIL'}", flush=True)

    # ST5: Exact S_3 2-cut TI on Nt = 2 (`2x4^3`): c1=c2=0 matches Wave 74 exact HB & full S_3 has acc > 90%!
    j_w = [(2, 4, 0, 2.50, 25, 120, 2, 810500 + c) for c in range(12)]
    j_s = [(2, 4, 0, 2.50, 0.0, 0.0, 25, 120, 2, 810520 + c) for c in range(12)]
    ow = np.array(list(pool.map(worker_wil_2cut, j_w)))[:, 2]
    os3 = np.array(list(pool.map(worker_sym3_2cut, j_s)))[:, 0]
    zw = abs(float(np.mean(ow) - np.mean(os3))) / max(1e-12, math.hypot(float(np.std(ow, ddof=1)), float(np.std(os3, ddof=1)))/math.sqrt(12))
    j_s3 = [(2, 4, 0, 5.20, -0.06, -0.15, 25, 40, 2, 810540 + c) for c in range(12)]
    acc_nt2 = float(np.mean(np.array(list(pool.map(worker_sym3_2cut, j_s3)))[:, 3]))
    st5_ok = (zw < 3.5 and acc_nt2 > 0.90)
    p0["ST5_SYM3_2CUT_NT2_HB_MH_MATCH"] = {"z_vs_w74": zw, "nt2_sym3_acc": acc_nt2, "PASS": bool(st5_ok)}
    print(f"  [ST5_SYM3_2CUT_NT2_HB_MH_MATCH] z_vs_w74={zw:.2f}sig | Nt=2 S_3 acc={100*acc_nt2:.1f}% -> {'PASS' if st5_ok else 'FAIL'}", flush=True)

    p0["ALL_PASS"] = bool(st1_ok and st2_ok and st3_ok and st4_ok and st5_ok)
    n_pass = sum(1 for k, v in p0.items() if k != "ALL_PASS" and v["PASS"])
    print(f"  [PHASE 0 SUMMARY: {n_pass}/5 PASS in {time.time()-t0:.1f}s]", flush=True)
    assert p0["ALL_PASS"], "Wave 81 Phase 0 FAILED!"
    return p0


# ==================== MAIN ====================
def main():
    t_all = time.time()
    print("=" * 120, flush=True)
    print("WAVE 81 — PHASE 0 (5/5) + EXP 1 (EXACT 3-COUPLING S_3 = c_0 W_{1x1} + c_1 W_{1x2} + c_2 W_{L-bent} FIDELITY)", flush=True)
    print("  DETERMINISTIC BENCHMARKS + EMPIRICAL DIAGNOSTIC (ZERO #218 Rayleigh / gap lower-bound claims!)", flush=True)
    print("=" * 120, flush=True)

    if os.path.exists(OUT_JSON):
        with open(OUT_JSON) as f: results = json.load(f)
    else:
        results = {}
    results["meta"] = {
        "wave": 81, "date": "2026-12-27",
        "epistemic_status": "Tree IR weight / 1-loop shifted torus / surviving-path table: DETERMINISTIC BENCHMARK | All 4D MC: EMPIRICAL DIAGNOSTIC (ZERO Rayleigh / gap lower bounds!)",
        "lean_status": "PAUSED at 3,453 / 3,453 across 241 audited files",
    }
    def save_json():
        with open(OUT_JSON, "w") as f: json.dump(results, f, indent=2)

    mp_ctx = multiprocessing.get_context("spawn")
    with ProcessPoolExecutor(max_workers=12, mp_context=mp_ctx) as pool:
        results["phase0"] = run_phase0(pool)
        save_json()

        # ==================== EXP 1A: EXACT 3x3 SD (c0, c1, c2) ON STEP-1 V1 (8^4) & STEP-2 V2 (4^4) ====================
        t1a = time.time()
        print("\n" + "=" * 120, flush=True)
        print("EXP 1A: EXACT 3x3 SCHWINGER-DYSON (c_0, c_1, c_2) ON SYM79_ISO4D STEP-1 V1 (8^4) & STEP-2 V2 (4^4)", flush=True)
        print("=" * 120, flush=True)
        b_specs = [
            # (b0, b1_m, b2_m, run_u1_o2)
            (3.00, 2.137, 1.780, False),
            (4.00, 3.273, 2.917, True),
            (4.39, 3.700, 3.441, False),
            (5.00, 4.346, 3.996, False),
            (5.60, 4.965, 4.765, False),
        ]
        exp1 = {"sd3_fits": {}, "sym3_322_bridge": {}, "sym3_be_convexity": {}}
        for bi, (b0, b1_m, b2_m, do_ctrl) in enumerate(b_specs):
            bk = f"b0_{b0:.2f}"
            exp1["sd3_fits"][bk] = {"b0": b0, "b1_matched": b1_m, "b2_matched": b2_m}
            grps = [(0, "SU2"), (1, "U1"), (2, "O2")] if do_ctrl else [(0, "SU2")]
            for grp, gn in grps:
                kp1 = KP_ISO_UNIT * b0
                kp2 = KP_ISO_UNIT * (b1_m if grp == 0 else b0)
                nth = 25 if grp < 2 else 40
                jobs = [(grp, b0, kp1, kp2, nth, 14, 3, 811000 + bi*300 + grp*40 + c) for c in range(12)]
                outs = list(pool.map(worker_step12_sd3, jobs))
                s1 = solve_sd3_jk([o[0] for o in outs], [o[1] for o in outs], [o[2] for o in outs])
                s2 = solve_sd3_jk([o[3] for o in outs], [o[4] for o in outs], [o[5] for o in outs])
                exp1["sd3_fits"][bk][gn] = {"V1_8c4": s1, "V2_4c4": s2}
                print(f"  [SD3 b0={b0:4.2f} {gn:3s}] V1: c=({s1['c0'][0]:.4f}, {s1['c1'][0]:+.4f} [{100*s1['c1_over_c0']:+.2f}%], {s1['c2'][0]:+.4f} [{100*s1['c2_over_c0']:+.2f}%]) "
                      f"bIR={s1['b_IR'][0]:.4f}({s1['b_IR'][1]:.4f}) posFl={s1['global_pos_floor']:.3f} || "
                      f"V2: c=({s2['c0'][0]:.4f}, {s2['c1'][0]:+.4f} [{100*s2['c1_over_c0']:+.2f}%], {s2['c2'][0]:+.4f} [{100*s2['c2_over_c0']:+.2f}%]) "
                      f"bIR={s2['b_IR'][0]:.4f}({s2['b_IR'][1]:.4f})", flush=True)
        results["exp1_sym3_fidelity"] = exp1
        save_json()
        print(f"  [EXP 1A done in {time.time()-t1a:.1f}s]", flush=True)

        # ==================== EXP 1B: FULL 3-COUPLING S_3 FIX OF WAVE 80 EXP 3 `#322` BRIDGE (b_0 = 3.00, 4.00) ====================
        t1b = time.time()
        print("\n" + "=" * 120, flush=True)
        print("EXP 1B: FULL 3-COUPLING S_3 (c0, c1, c2) FIX OF WAVE 80 EXP 3 `#322` BRIDGE AT b_0 = 3.00 & 4.00", flush=True)
        print("=" * 120, flush=True)
        w80 = json.load(open(W80_JSON)) if os.path.exists(W80_JSON) else {}
        w80_br = w80.get("exp3_rg_to_322_bridge", {}).get("bridge_comparison", {})

        def integrate_sym3_ray(u, P, c0, c1, c2, t_grid, t_anc, nth, nms, seed_base):
            dB = np.zeros((len(t_grid), 12), dtype=np.float64)
            accs = []
            for ti, tv in enumerate(t_grid):
                jobs = [(u, P, 0, tv*c0, tv*c1, tv*c2, nth, nms, 2, seed_base + ti*20 + c) for c in range(12)]
                outs = np.array(list(pool.map(worker_sym3_2cut, jobs)))
                # Exact d/dt b_sym3(u; P; t) = 12*u*c0*dP + 24*u*c1*dW12 + 96*u*c2*dWlb!
                # Check: 48*u*P^3 L-bent loops on u*P^3 => P^{-3} * (2 * 48*u*P^3 * <Wlb>_u - 48*(2u)*P^3 * <Wlb>_{2u}) = 96*u*(<Wlb>_u - <Wlb>_{2u})!
                dB[ti] = 12.0*u*c0*outs[:, 0] + 24.0*u*c1*outs[:, 1] + 96.0*u*c2*outs[:, 2]
                if tv > 0: accs.append(float(np.mean(outs[:, 3])))
            B = np.zeros_like(dB)
            for i in range(1, len(t_grid)):
                B[i] = B[i-1] + 0.5 * (t_grid[i] - t_grid[i-1]) * (dB[i-1] + dB[i])
            ia = t_grid.index(t_anc)
            Ba = B - B[ia:ia+1, :]
            return [float(np.mean(Ba[-1])), float(np.std(Ba[-1], ddof=1)/math.sqrt(12))], float(np.mean(accs))

        for bc in (3.00, 4.00):
            bk = f"b0_{bc:.2f}"
            s1 = exp1["sd3_fits"][bk]["SU2"]["V1_8c4"]
            s2 = exp1["sd3_fits"][bk]["SU2"]["V2_4c4"]
            t_g = [0.0, 0.25, 0.45, 0.58, 0.68, 0.76, 0.84, 0.92, 1.00]
            b_u1_2, acc2 = integrate_sym3_ray(2, 6, s1["c0"][0], s1["c1"][0], s1["c2"][0], t_g, 0.25, 25, 110, 811500 + int(bc*100))
            b_u1_4, acc4 = integrate_sym3_ray(4, 6, s1["c0"][0], s1["c1"][0], s1["c2"][0], t_g, 0.45, 25,  90, 811600 + int(bc*100))
            b_u2_2, acc22 = integrate_sym3_ray(2, 3, s2["c0"][0], s2["c1"][0], s2["c2"][0], t_g, 0.25, 30, 160, 811700 + int(bc*100))
            r_u4 = [b_u1_2[0]/8.0, b_u1_2[1]/8.0]
            r_u8 = [b_u1_4[0]/8.0, b_u1_4[1]/8.0]
            r_u8_s2 = [b_u2_2[0]/64.0, b_u2_2[1]/64.0]
            m_s3 = (0.25 * math.log(r_u4[0] / r_u8[0])) if (r_u4[0] > 0 and r_u8[0] > 2e-4) else None
            ref = w80_br.get(bk, {})
            exp1["sym3_322_bridge"][bk] = {
                "S3_step1_u4_rescaled": r_u4, "S3_step1_u8_rescaled": r_u8, "S3_step2_u8_rescaled": r_u8_s2,
                "m_S3_step1_over2": m_s3, "accs": [acc2, acc4, acc22],
                "w80_bare_u4": ref.get("SU2_u4_bare"), "w80_sym2_u4": ref.get("SU2_u4_step1_sym2"), "w80_wil_u4": ref.get("SU2_u4_step1_wil"),
                "w80_bare_u8": ref.get("SU2_u8_bare"), "w80_sym2_u8": ref.get("SU2_u8_step1_sym2"), "w80_wil_u8": ref.get("SU2_u8_step1_wil"),
                "w80_m_bare": ref.get("m_bare_4to8"),
            }
            b4_s = f"{ref['SU2_u4_bare'][0]:+.5f}" if "SU2_u4_bare" in ref else "n/a"
            s2_4 = f"{ref['SU2_u4_step1_sym2'][0]:+.5f}" if "SU2_u4_step1_sym2" in ref else "n/a"
            b8_s = f"{ref['SU2_u8_bare'][0]:+.5f}" if "SU2_u8_bare" in ref else "n/a"
            s2_8 = f"{ref['SU2_u8_step1_sym2'][0]:+.5f}" if "SU2_u8_step1_sym2" in ref else "n/a"
            m_str = f"{m_s3:.3f}" if m_s3 is not None else ">0.75(0)"
            print(f"  [EXP 1B b0={bc:.2f}] u=4: Bare={b4_s} | W80_Sym2/8={s2_4} -> NEW S3/8={r_u4[0]:+.5f}({r_u4[1]:.5f}) (acc={100*acc2:.1f}%)", flush=True)
            print(f"                 u=8: Bare={b8_s} | W80_Sym2/8={s2_8} -> NEW S3/8={r_u8[0]:+.5f}({r_u8[1]:.5f}) | S3_Step2/64={r_u8_s2[0]:+.5f}({r_u8_s2[1]:.5f}) | m(4->8): Bare={ref.get('m_bare_4to8')} vs S3={m_str}", flush=True)
        results["exp1_sym3_fidelity"] = exp1
        save_json()
        print(f"  [EXP 1B done in {time.time()-t1b:.1f}s]", flush=True)

        # ==================== EXP 1C: FULL S_3 STEP-2 (8^4->4^4) & STEP-3 (4^4->2^4) EQUILIBRIUM BE CONVEXITY ====================
        t1c = time.time()
        print("\n" + "=" * 120, flush=True)
        print("EXP 1C: FULL 3-COUPLING S_3 STEP-2 (8^4->4^4) & STEP-3 (4^4->2^4) EQUILIBRIUM BE CONVEXITY (24 DRAWS EACH)", flush=True)
        print("=" * 120, flush=True)
        for b0, b1_m, b2_m in [(4.00, 3.273, 2.917), (4.39, 3.700, 3.441), (5.00, 4.346, 3.996), (5.60, 4.965, 4.765)]:
            bk = f"b0_{b0:.2f}"
            exp1["sym3_be_convexity"][bk] = {}
            for step_k, vkey in [(2, "V1_8c4"), (3, "V2_4c4")]:
                sf = exp1["sd3_fits"][bk]["SU2"][vkey]
                c0_v, c1_v, c2_v, bir_v = sf["c0"][0], sf["c1"][0], sf["c2"][0], sf["b_IR"][0]
                jobs = [(step_k, b0, b1_m, b2_m, c0_v, c1_v, c2_v, bir_v, 25, 2, 6, 811800 + step_k*500 + int(b0*100) + c) for c in range(12)]
                outs = list(pool.map(worker_step23_sym3_hess, jobs))
                eqs = [r for o in outs for r in o]
                ric = 2.0 / bir_v
                e4 = summarize_eigs([r["xi4"] for r in eqs], ric)
                e8 = summarize_eigs([r["xi8"] for r in eqs], ric)
                exp1["sym3_be_convexity"][bk][f"step{step_k}"] = {
                    "c0": c0_v, "c1": c1_v, "c2": c2_v, "b_IR": bir_v, "ric_over_bIR": ric,
                    "eq_xi4": e4, "eq_xi8": e8
                }
                print(f"  [S3 STEP-{step_k} b0={b0:4.2f} (bIR={bir_v:.3f})] "
                      f"xi4: raw({e4['min']:+.3f}/{e4['median']:+.3f},{100*e4['pos_rate']:3.0f}%) BE({e4['BE_min']:+.3f}/{e4['BE_median']:+.3f},{100*e4['BE_pos_rate']:3.0f}%) | "
                      f"xi8: raw({e8['min']:+.3f}/{e8['median']:+.3f},{100*e8['pos_rate']:3.0f}%) BE({e8['BE_min']:+.3f}/{e8['BE_median']:+.3f},{100*e8['BE_pos_rate']:3.0f}%)", flush=True)
            results["exp1_sym3_fidelity"] = exp1
            save_json()
        print(f"  [EXP 1C done in {time.time()-t1c:.1f}s]", flush=True)

    results["EXP1_COMPLETE"] = True
    save_json()
    print(f"\n[WAVE 81 PHASE 0 + EXP 1 COMPLETE in {time.time()-t_all:.1f}s]", flush=True)


if __name__ == "__main__":
    main()
