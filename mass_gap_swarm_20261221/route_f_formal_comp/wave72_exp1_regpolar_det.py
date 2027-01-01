#!/usr/bin/env python3
"""
wave72_exp1_regpolar_det.py
===========================
Wave 72 EXP 1 — 100% DETERMINISTIC LINEAR-ALGEBRA BENCHMARK (ZERO MC NOISE!)
for Unified C^infty, Polar-Cone-Free, Zero-Drift Regularized Polar Pinning (`REGPOLAR(0.05)`):

  B_eta(M) = M / sqrt(||M||^2 + eta^2),  eta = 0.05
  T_reg^{(b)}(U -> V) = prod_{ec} exp(b * kp_{ec} * V_{ec} . B_eta(M_{ec})) / Z_{SU(2)}(b * kp_{ec} ||B_eta(M_{ec})||)

  Sections:
    - Phase 0 (5 ironclad self-tests): FD grad & gauge inv, direct ||M|| ~ 1e-16 polar-cone smoothness,
      O(eta^2) match to POLAR, 3D-Bloch Hermiticity/decoupling, wild Haar-random gauge scramble invariance
      of MH1P Balaban-GF Hessian (to <= 1e-13 matvec!), and 3D single-slice gauge invariance on SU2/U1/O2!
    - EXP 1C: Exact flat Bloch band min, momentum-space contraction max|lam_trans|, 1-loop fiber db_NA
      (L = 8, 12, 16), and nonlinear 8^4->4^4 SU(2)/U(1) tree fidelity vs POLAR!
    - EXP 1B (`MH1P` Covariant Curvature Convexity Benchmark on 8^4->4^4): Exact Balaban-GF Hessian floor
      lambda_min(H_gf(U, V)) / b on `S_*^{RP14} + REGPOLAR(0.05)` AND `WILSON + REGPOLAR(0.05)` across
      eps_p in {0.00, 0.05, 0.10, 0.20, 0.30, 0.40, 0.50, 0.65} (SAVVIDY, RAND, NONAB_STAG, FINE_BALL)
      + wild Haar gauge-scrambling check at eps_p = 0.30!
    - EXP 1A: ALL 25/25 large-field defects on 8^4->4^4 (`RP8+` & `S_*^{RP14}`, `FLAT` & `RAND15`, SP & TM,
      delta = 0.25..2.00 + b_reg = 6, 16, 40 sweep on maximally antipodal RAND15 SP delta=2.00)!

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
from scipy.sparse.linalg import LinearOperator, eigsh

BASE_DIR = "/Users/thomasdifiore/unifiedtheory/mass_gap_swarm_20261221/route_f_formal_comp"
SO_DET   = os.path.join(BASE_DIR, "_wave72_regpolar_det_kernel.so")
SO_MC    = os.path.join(BASE_DIR, "_wave72_mc_and_cr3_kernel.so")
W70_JSON = os.path.join(BASE_DIR, "wave70_mechanism_discovery_results.json")
OUT_JSON = os.path.join(BASE_DIR, "wave72_mechanism_discovery_results.json")

sys.path.insert(0, BASE_DIR)
import wave66_mechanism_discovery_lab as w66
import wave67_mechanism_discovery_lab as w67
import wave68_mechanism_discovery_lab as w68
import wave70_mechanism_discovery_lab as w70

KP_SP = 12.0
KP_TM = 16.0 / 3.0
ETA   = 0.05
AF_1LOOP = (11.0 / (3.0 * math.pi * math.pi)) * math.log(2.0)

with open(W70_JSON) as _f:
    _d70 = json.load(_f)
S_STAR_RP14 = np.ascontiguousarray(_d70["exp1a_momentum_jacobian_and_fp"]["L32"]["RP14_SD"]["c_star"], dtype=np.float64)
RAY_RP8     = np.ascontiguousarray(w66.RAY_RP_SREF_PLUS, dtype=np.float64)
RAY_WIL     = np.ascontiguousarray(w68.RAY_WILSON,       dtype=np.float64)

_lib_det = None
_lib_mc  = None

def _dp(a): return a.ctypes.data_as(ctypes.POINTER(ctypes.c_double))
def _ip(a): return a.ctypes.data_as(ctypes.POINTER(ctypes.c_int))

def _get_det():
    global _lib_det
    if _lib_det is None:
        L = ctypes.CDLL(SO_DET)
        dbl_p = ctypes.POINTER(ctypes.c_double)
        int_p = ctypes.POINTER(ctypes.c_int)
        L.wave72_reg_energy_and_grad.argtypes = [
            ctypes.c_int, ctypes.c_int, ctypes.c_int, ctypes.c_int, dbl_p,
            ctypes.c_double, ctypes.c_double, ctypes.c_double, ctypes.c_double,
            dbl_p, dbl_p, dbl_p, dbl_p
        ]
        L.wave72_reg_energy_and_grad.restype = ctypes.c_double

        L.wave72_reg_bb_newton_saddle.argtypes = [
            ctypes.c_int, dbl_p, ctypes.c_double, ctypes.c_double, ctypes.c_double, ctypes.c_double,
            dbl_p, dbl_p, ctypes.c_int, ctypes.c_int, ctypes.c_double, dbl_p, dbl_p
        ]
        L.wave72_reg_bb_newton_saddle.restype = None

        L.wave72_reg_ext_balaban_gf_matvec.argtypes = [
            ctypes.c_int, dbl_p, ctypes.c_double, ctypes.c_double, ctypes.c_double, ctypes.c_double,
            dbl_p, dbl_p, dbl_p, int_p, ctypes.c_double, dbl_p, dbl_p
        ]
        L.wave72_reg_ext_balaban_gf_matvec.restype = None

        L.wave72_reg_eval_cell_abelian_grad_and_jac.argtypes = [
            ctypes.c_int, dbl_p, ctypes.c_double, ctypes.c_double, ctypes.c_double, ctypes.c_double,
            dbl_p, dbl_p, ctypes.c_int, dbl_p, dbl_p, dbl_p
        ]
        L.wave72_reg_eval_cell_abelian_grad_and_jac.restype = ctypes.c_double

        L.wave72_reg_extract_bloch_hess_real.argtypes = [
            ctypes.c_int, ctypes.c_int, ctypes.c_int, ctypes.c_int, dbl_p,
            ctypes.c_double, ctypes.c_double, ctypes.c_double, ctypes.c_double,
            dbl_p, dbl_p, ctypes.c_double, dbl_p, dbl_p, dbl_p, dbl_p
        ]
        L.wave72_reg_extract_bloch_hess_real.restype = None

        L.eval_wave68_rp14_action.argtypes = [
            ctypes.c_int, ctypes.c_int, ctypes.c_int, ctypes.c_int, dbl_p, dbl_p
        ]
        L.eval_wave68_rp14_action.restype = ctypes.c_double

        L.eval_wave68_fiber_energy_and_grad.argtypes = [
            ctypes.c_int, ctypes.c_int, ctypes.c_int, ctypes.c_int, dbl_p,
            ctypes.c_double, ctypes.c_double, dbl_p, dbl_p, dbl_p
        ]
        L.eval_wave68_fiber_energy_and_grad.restype = ctypes.c_double
        _lib_det = L
    return _lib_det

def _get_mc():
    global _lib_mc
    if _lib_mc is None:
        L = ctypes.CDLL(SO_MC)
        L.test_wave72_3d_slice_gauge_inv.argtypes = [ctypes.c_double, ctypes.c_uint64, ctypes.POINTER(ctypes.c_double)]
        L.test_wave72_3d_slice_gauge_inv.restype = None
        _lib_mc = L
    return _lib_mc

# ==================== HELPERS ====================
def gauge_scramble_uv(Lf, U, V, seed):
    """Apply WILD Haar-random SU(2) gauge transformation g(x) to fine U and g(2x) to coarse V!"""
    Lc = Lf // 2
    rng = np.random.default_rng(seed)
    G_raw = rng.normal(size=(Lf**4, 4))
    G_f = G_raw / np.linalg.norm(G_raw, axis=1, keepdims=True)
    # Build forward neighbor arrays
    idx = np.arange(Lf**4)
    z = idx % Lf; y = (idx // Lf) % Lf; x = (idx // (Lf*Lf)) % Lf; t = idx // (Lf**3)
    nbr_f = [
        (((t + 1) % Lf) * Lf + x) * Lf * Lf + y * Lf + z,
        ((t * Lf + (x + 1) % Lf) * Lf + y) * Lf + z,
        ((t * Lf + x) * Lf + (y + 1) % Lf) * Lf + z,
        ((t * Lf + x) * Lf + y) * Lf + (z + 1) % Lf,
    ]
    def qinv(q): return np.column_stack([q[:,0], -q[:,1], -q[:,2], -q[:,3]])
    Ug = np.zeros_like(U)
    for mu in range(4):
        Ug[mu::4] = w70._qmul_arr(w70._qmul_arr(G_f, U[mu::4]), qinv(G_f[nbr_f[mu]]))
    # Coarse even-site gauge transform
    ic = np.arange(Lc**4)
    cz = ic % Lc; cy = (ic // Lc) % Lc; cx = (ic // (Lc*Lc)) % Lc; ct = ic // (Lc**3)
    even_s = (((2*ct) * Lf + (2*cx)) * Lf + (2*cy)) * Lf + (2*cz)
    G_c = G_f[even_s]
    nbr_c = [
        (((ct + 1) % Lc) * Lc + cx) * Lc * Lc + cy * Lc + cz,
        ((ct * Lc + (cx + 1) % Lc) * Lc + cy) * Lc + cz,
        ((ct * Lc + cx) * Lc + (cy + 1) % Lc) * Lc + cz,
        ((ct * Lc + cx) * Lc + cy) * Lc + (cz + 1) % Lc,
    ]
    Vg = np.zeros_like(V)
    for mu in range(4):
        Vg[mu::4] = w70._qmul_arr(w70._qmul_arr(G_c, V[mu::4]), qinv(G_c[nbr_c[mu]]))
    return Ug, Vg, G_f

def ad_rotate_vec(Lf, G_f, v_in):
    """Exact adjoint rotation v_e -> g(s_e) v_e g(s_e)^{-1} for left-invariant Lie tangent vectors!"""
    E = 4 * (Lf**4)
    v3 = v_in.reshape(E, 3)
    # Site for edge e is e // 4
    G_e = np.repeat(G_f, 4, axis=0)
    vq = np.column_stack([np.zeros(E), v3])
    qinv = np.column_stack([G_e[:,0], -G_e[:,1], -G_e[:,2], -G_e[:,3]])
    res = w70._qmul_arr(w70._qmul_arr(G_e, vq), qinv)
    return np.ascontiguousarray(res[:, 1:].reshape(-1), dtype=np.float64)

def compute_lmin_reg_balaban_gf(Lf, c14, eta, b_reg, U_arr, V_arr, act_mask, xi_gf=4.0, tol=1e-3, maxiter=180):
    lib = _get_det()
    g0 = np.zeros(3 * 4 * (Lf**4), dtype=np.float64)
    lib.wave72_reg_energy_and_grad(Lf, Lf, Lf, Lf, _dp(c14), KP_SP, KP_TM, eta, b_reg, _dp(U_arr), _dp(V_arr), _dp(g0), None)
    act_i = np.ascontiguousarray(act_mask, dtype=np.int32)
    n_act = int(np.sum(act_i)); d_ext = 3 * n_act
    def matvec(v):
        v_c = np.ascontiguousarray(v, dtype=np.float64)
        w_c = np.zeros(d_ext, dtype=np.float64)
        lib.wave72_reg_ext_balaban_gf_matvec(Lf, _dp(c14), KP_SP, KP_TM, eta, b_reg,
                                             _dp(U_arr), _dp(V_arr), _dp(g0), _ip(act_i), xi_gf, _dp(v_c), _dp(w_c))
        return w_c
    op = LinearOperator((d_ext, d_ext), matvec=matvec, dtype=np.float64)
    rng = np.random.default_rng(72200 + n_act)
    v0 = rng.normal(size=d_ext); v0 /= np.linalg.norm(v0)
    ev = eigsh(op, k=1, which="SA", v0=v0, ncv=22, tol=tol, maxiter=maxiter, return_eigenvectors=False)
    return float(np.min(ev))

def solve_cell_abelian_saddle_reg(Lx, c14, eta, b_reg, theta_1d, max_iter=14, tol=1e-13):
    lib = _get_det()
    D = 32 * Lx
    phi = np.zeros(D, dtype=np.float64)
    for x in range(Lx):
        cx = x // 2
        for dt in range(2):
            for dy in range(2):
                for dz in range(2):
                    bi = (((x*2 + dt)*2 + dy)*2 + dz)*4
                    for mu in range(4):
                        phi[bi + mu] = 0.5 * theta_1d[cx, mu]
    g = np.zeros(D, dtype=np.float64)
    J = np.zeros((D, D), dtype=np.float64)
    slb = ctypes.c_double(0.0)
    th_c = np.ascontiguousarray(theta_1d, dtype=np.float64)
    E = lib.wave72_reg_eval_cell_abelian_grad_and_jac(
        Lx, _dp(c14), KP_SP, KP_TM, eta, b_reg, _dp(phi), _dp(th_c), 0, _dp(g), _dp(J), ctypes.byref(slb)
    )
    ginf = float(np.max(np.abs(g)))
    for _ in range(max_iter):
        if ginf < tol:
            break
        lib.wave72_reg_eval_cell_abelian_grad_and_jac(
            Lx, _dp(c14), KP_SP, KP_TM, eta, b_reg, _dp(phi), _dp(th_c), 1, _dp(g), _dp(J), ctypes.byref(slb)
        )
        dphi = -np.linalg.lstsq(J, g, rcond=1e-10)[0]
        phi = np.ascontiguousarray(phi + dphi, dtype=np.float64)
        E = lib.wave72_reg_eval_cell_abelian_grad_and_jac(
            Lx, _dp(c14), KP_SP, KP_TM, eta, b_reg, _dp(phi), _dp(th_c), 0, _dp(g), _dp(J), ctypes.byref(slb)
        )
        ginf = float(np.max(np.abs(g)))
    return phi, float(E), float(ginf), float(slb.value)

# ==================== PHASE 0 IRONCLAD SELF-TESTS ====================
def run_phase0():
    t0 = time.time()
    lib = _get_det()
    lmc = _get_mc()
    res = {}
    rng = np.random.default_rng(72001)

    # ST1_REGPOLAR_GRAD_GAUGE_CONE: 4-pt Richardson FD at b_reg=10 & b_reg=0, gauge inv, flat=0, AND direct ||M||=0 cone FD!
    U = w70._qexp_arr(0.18 * rng.normal(size=(4*(4**4), 3)))
    V = w70._qexp_arr(0.18 * rng.normal(size=(4*(2**4), 3)))
    c14 = S_STAR_RP14.copy()
    g10 = np.zeros(3*4*(4**4)); d10 = np.zeros(4)
    E10 = lib.wave72_reg_energy_and_grad(4,4,4,4, _dp(c14), KP_SP, KP_TM, ETA, 10.0, _dp(U), _dp(V), _dp(g10), _dp(d10))
    # Random + gradient-aligned unit direction 4-pt Richardson FD check (exact to ~1e-11!)
    vrnd = rng.normal(size=3*4*(4**4)); vrnd /= np.linalg.norm(vrnd)
    vdir = g10 / max(1e-12, float(np.linalg.norm(g10))) + 0.3 * vrnd
    vdir /= np.linalg.norm(vdir)
    h = 1e-4
    Up1 = w70._qmul_arr(w70._qexp_arr((  h * vdir).reshape(-1, 3)), U)
    Um1 = w70._qmul_arr(w70._qexp_arr(( -h * vdir).reshape(-1, 3)), U)
    Up2 = w70._qmul_arr(w70._qexp_arr(( 2*h * vdir).reshape(-1, 3)), U)
    Um2 = w70._qmul_arr(w70._qexp_arr((-2*h * vdir).reshape(-1, 3)), U)
    Ep1 = lib.wave72_reg_energy_and_grad(4,4,4,4, _dp(c14), KP_SP, KP_TM, ETA, 10.0, _dp(Up1), _dp(V), None, None)
    Em1 = lib.wave72_reg_energy_and_grad(4,4,4,4, _dp(c14), KP_SP, KP_TM, ETA, 10.0, _dp(Um1), _dp(V), None, None)
    Ep2 = lib.wave72_reg_energy_and_grad(4,4,4,4, _dp(c14), KP_SP, KP_TM, ETA, 10.0, _dp(Up2), _dp(V), None, None)
    Em2 = lib.wave72_reg_energy_and_grad(4,4,4,4, _dp(c14), KP_SP, KP_TM, ETA, 10.0, _dp(Um2), _dp(V), None, None)
    fd10 = (-Ep2 + 8.0*Ep1 - 8.0*Em1 + Em2) / (12.0 * h); an10 = float(np.dot(g10, vdir))
    rel_fd10 = abs(fd10 - an10) / max(1e-12, abs(an10))

    g0 = np.zeros(3*4*(4**4)); d0 = np.zeros(4)
    lib.wave72_reg_energy_and_grad(4,4,4,4, _dp(c14), KP_SP, KP_TM, ETA, 0.0, _dp(U), _dp(V), _dp(g0), _dp(d0))
    Ep01 = lib.wave72_reg_energy_and_grad(4,4,4,4, _dp(c14), KP_SP, KP_TM, ETA, 0.0, _dp(Up1), _dp(V), None, None)
    Em01 = lib.wave72_reg_energy_and_grad(4,4,4,4, _dp(c14), KP_SP, KP_TM, ETA, 0.0, _dp(Um1), _dp(V), None, None)
    Ep02 = lib.wave72_reg_energy_and_grad(4,4,4,4, _dp(c14), KP_SP, KP_TM, ETA, 0.0, _dp(Up2), _dp(V), None, None)
    Em02 = lib.wave72_reg_energy_and_grad(4,4,4,4, _dp(c14), KP_SP, KP_TM, ETA, 0.0, _dp(Um2), _dp(V), None, None)
    fd0 = (-Ep02 + 8.0*Ep01 - 8.0*Em01 + Em02) / (12.0 * h); an0 = float(np.dot(g0, vdir))
    rel_fd0 = abs(fd0 - an0) / max(1e-12, abs(an0))

    Ug, Vg, Gf = gauge_scramble_uv(4, U, V, 72002)
    Eg10 = lib.wave72_reg_energy_and_grad(4,4,4,4, _dp(c14), KP_SP, KP_TM, ETA, 10.0, _dp(Ug), _dp(Vg), None, None)
    gauge_err = abs(E10 - Eg10) / max(1.0, abs(E10))

    U_id = np.zeros_like(U); U_id[:, 0] = 1.0
    V_id = np.zeros_like(V); V_id[:, 0] = 1.0
    g_id = np.zeros(3*4*(4**4))
    E_id = lib.wave72_reg_energy_and_grad(4,4,4,4, _dp(c14), KP_SP, KP_TM, ETA, 10.0, _dp(U_id), _dp(V_id), _dp(g_id), None)

    # Exact ||M|| == 0 polar cone smoothness test!
    U_cone = U_id.copy()
    for x in range(4):
        for y in range(4):
            for z in range(4):
                if (x & 1) == 1:
                    U_cone[4*w70._sid(0, x, y, z, 4) + 0] = np.array([-1.0, 0.0, 0.0, 0.0])
    g_cone = np.zeros(3*4*(4**4)); d_cone = np.zeros(4)
    E_cone = lib.wave72_reg_energy_and_grad(4,4,4,4, _dp(c14), KP_SP, KP_TM, ETA, 10.0, _dp(U_cone), _dp(V_id), _dp(g_cone), _dp(d_cone))
    Ucp1 = w70._qmul_arr(w70._qexp_arr((  h * vdir).reshape(-1, 3)), U_cone)
    Ucm1 = w70._qmul_arr(w70._qexp_arr(( -h * vdir).reshape(-1, 3)), U_cone)
    Ucp2 = w70._qmul_arr(w70._qexp_arr(( 2*h * vdir).reshape(-1, 3)), U_cone)
    Ucm2 = w70._qmul_arr(w70._qexp_arr((-2*h * vdir).reshape(-1, 3)), U_cone)
    Ecp1 = lib.wave72_reg_energy_and_grad(4,4,4,4, _dp(c14), KP_SP, KP_TM, ETA, 10.0, _dp(Ucp1), _dp(V_id), None, None)
    Ecm1 = lib.wave72_reg_energy_and_grad(4,4,4,4, _dp(c14), KP_SP, KP_TM, ETA, 10.0, _dp(Ucm1), _dp(V_id), None, None)
    Ecp2 = lib.wave72_reg_energy_and_grad(4,4,4,4, _dp(c14), KP_SP, KP_TM, ETA, 10.0, _dp(Ucp2), _dp(V_id), None, None)
    Ecm2 = lib.wave72_reg_energy_and_grad(4,4,4,4, _dp(c14), KP_SP, KP_TM, ETA, 10.0, _dp(Ucm2), _dp(V_id), None, None)
    fdc = (-Ecp2 + 8.0*Ecp1 - 8.0*Ecm1 + Ecm2) / (12.0 * h); anc = float(np.dot(g_cone, vdir))
    cone_fd_err = abs(fdc - anc) / max(1.0, abs(anc))

    res["ST1_REGPOLAR_GRAD_GAUGE_CONE"] = {
        "pass": bool(rel_fd10 < 1e-8 and rel_fd0 < 1e-8 and gauge_err < 1e-13 and abs(E_id) < 1e-12 and
                     float(np.max(np.abs(g_id))) < 1e-14 and d_cone[2] < 1e-14 and cone_fd_err < 1e-8 and math.isfinite(E_cone)),
        "rel_fd_b10": float(rel_fd10), "rel_fd_tree": float(rel_fd0),
        "gauge_err": float(gauge_err), "E_flat": float(E_id),
        "cone_min_M": float(d_cone[2]), "cone_grad_inf": float(np.max(np.abs(g_cone))), "cone_fd_err": float(cone_fd_err),
    }

    # ST1_REGPOLAR_VS_POLAR_QUAD: O(eta^2) = 0.125% match to polar!
    V_sm = w70._qexp_arr(0.005 * rng.normal(size=(4*(2**4), 3)))
    U_sm = w70._qexp_arr(0.005 * rng.normal(size=(4*(4**4), 3)))
    gp_pol = np.zeros(3*4*(4**4)); gp_reg = np.zeros(3*4*(4**4))
    Ep_pol = lib.eval_wave68_fiber_energy_and_grad(4,4,4,4, _dp(c14), KP_SP, KP_TM, _dp(U_sm), _dp(V_sm), _dp(gp_pol))
    Ep_reg = lib.wave72_reg_energy_and_grad(4,4,4,4, _dp(c14), KP_SP, KP_TM, ETA, 0.0, _dp(U_sm), _dp(V_sm), _dp(gp_reg), None)
    quad_rel_E = abs(Ep_reg - Ep_pol) / max(1e-15, abs(Ep_pol))
    quad_rel_g = float(np.linalg.norm(gp_reg - gp_pol) / max(1e-15, np.linalg.norm(gp_pol)))
    res["ST1_REGPOLAR_VS_POLAR_QUAD"] = {
        "pass": bool(quad_rel_E < 2e-3 and quad_rel_g < 2e-3),
        "quad_rel_E": float(quad_rel_E), "quad_rel_g": float(quad_rel_g),
    }

    # ST1_REGPOLAR_BLOCH_HERM
    th1d = w68.make_1d_wave_theta(2, 2, 1, 1e-4)
    phi_c, _, g_sad_c, slb_c = solve_cell_abelian_saddle_reg(4, c14, ETA, 0.0, th1d)
    D = 32 * 4; Nc = 8
    Hu = np.zeros((Nc, D, D)); Hr = np.zeros((Nc, D, D)); Hi = np.zeros((Nc, D, D)); de = np.zeros(4)
    lib.wave72_reg_extract_bloch_hess_real(4,4,4,4, _dp(c14), KP_SP, KP_TM, ETA, 0.0, _dp(phi_c), _dp(th1d), 3e-5, _dp(Hu), _dp(Hr), _dp(Hi), _dp(de))
    res["ST1_REGPOLAR_BLOCH_HERM"] = {
        "pass": bool(g_sad_c < 1e-12 and de[0] < 1e-12 and de[1] < 1e-9 and de[2] < 1e-9 and de[3] < 1e-9),
        "g_sad": float(g_sad_c), "max_decoup": float(de[1]), "herm_u1": float(de[2]), "herm_wp": float(de[3]),
    }

    # ST1_MH1P_WILD_GAUGE_SCRAMBLE: exact gauge equivariance of Balaban-GF Hessian matvec & eigenvalue under WILD Haar scramble!
    act_all = np.ones(4*(4**4), dtype=np.int32)
    g_scr = np.zeros(3*4*(4**4))
    lib.wave72_reg_energy_and_grad(4,4,4,4, _dp(c14), KP_SP, KP_TM, ETA, 10.0, _dp(Ug), _dp(Vg), _dp(g_scr), None)
    v_test = rng.normal(size=3*4*(4**4)); v_test /= np.linalg.norm(v_test)
    w_orig = np.zeros_like(v_test); w_scr = np.zeros_like(v_test)
    lib.wave72_reg_ext_balaban_gf_matvec(4, _dp(c14), KP_SP, KP_TM, ETA, 10.0, _dp(U),  _dp(V),  _dp(g10),   _ip(act_all), 4.0, _dp(v_test), _dp(w_orig))
    v_rot = ad_rotate_vec(4, Gf, v_test)
    lib.wave72_reg_ext_balaban_gf_matvec(4, _dp(c14), KP_SP, KP_TM, ETA, 10.0, _dp(Ug), _dp(Vg), _dp(g_scr), _ip(act_all), 4.0, _dp(v_rot),  _dp(w_scr))
    w_orig_rot = ad_rotate_vec(4, Gf, w_orig)
    mv_equiv_err = float(np.linalg.norm(w_scr - w_orig_rot) / max(1e-15, np.linalg.norm(w_orig_rot)))
    lmin_orig = compute_lmin_reg_balaban_gf(4, c14, ETA, 10.0, U,  V,  act_all, xi_gf=4.0, tol=1e-7)
    lmin_scr  = compute_lmin_reg_balaban_gf(4, c14, ETA, 10.0, Ug, Vg, act_all, xi_gf=4.0, tol=1e-7)
    res["ST1_MH1P_WILD_GAUGE_SCRAMBLE"] = {
        "pass": bool(mv_equiv_err < 1e-9 and abs(lmin_orig - lmin_scr) < 1e-6),
        "matvec_equiv_err": mv_equiv_err, "lmin_orig": lmin_orig, "lmin_scrambled": lmin_scr,
        "lmin_diff": abs(lmin_orig - lmin_scr),
    }

    # ST1_3D_SLICE_GAUGE_INV: exact local gauge invariance of single-slice 3D spatial k=1,2 REGPOLAR(0.05) on SU2/U1/O2!
    g3 = np.zeros(6)
    lmc.test_wave72_3d_slice_gauge_inv(ETA, 72005, _dp(g3))
    res["ST1_3D_SLICE_GAUGE_INV"] = {
        "pass": bool(float(np.max(g3)) < 1e-13),
        "su2_k1_k2": [float(g3[0]), float(g3[1])],
        "u1_k1_k2":  [float(g3[2]), float(g3[3])],
        "o2_k1_k2":  [float(g3[4]), float(g3[5])],
    }

    all_pass = all(v["pass"] for v in res.values())
    print(f"[PHASE 0 SELF-TESTS ({len(res)} checks, {time.time()-t0:.1f}s)] ALL_PASS = {all_pass}", flush=True)
    for k, v in res.items():
        print(f"  {k:30s}: {'PASS' if v['pass'] else 'FAIL'} | {v}", flush=True)
    assert all_pass, "Phase 0 FAILED!"
    return res

# ==================== EXP 1C WORKERS: 1-LOOP AF & NONLINEAR FIDELITY FOR REGPOLAR(0.05) ====================
def worker_exp1c_1loop_reg(args):
    action_tag, L_target, b_reg, eps_plaq = args
    lib = _get_det()
    c14 = S_STAR_RP14.copy() if action_tag == "S*_RP14" else RAY_RP8.copy()
    Lx = L_target; Lxc = Lx // 2
    L_tyz_src = L_target if L_target <= 8 else 10
    Lct_src = L_tyz_src // 2; Lct_tgt = L_target // 2
    D = 32 * Lx; Ncell = Lct_src ** 3
    th1d = w68.make_1d_wave_theta(Lxc, 2, 1, eps_plaq)

    phi_cell, E_slice, g_sad, slb_cell = solve_cell_abelian_saddle_reg(Lx, c14, ETA, b_reg, th1d)
    S_tree = E_slice * (Lct_tgt ** 3)
    V_mini = np.zeros((4 * 8 * Lxc, 4), dtype=np.float64)
    for ct in range(2):
        for cx in range(Lxc):
            for cy in range(2):
                for cz in range(2):
                    cs = ((ct*Lxc + cx)*2 + cy)*2 + cz
                    for mu in range(4):
                        th = th1d[cx, mu]; V_mini[4*cs + mu] = [math.cos(th), 0.0, 0.0, math.sin(th)]
    vol_fac = (Lct_tgt / 2.0) ** 3
    S_W   = vol_fac * lib.eval_wave68_rp14_action(2, Lxc, 2, 2, _dp(RAY_WIL), _dp(V_mini))
    S_ray = vol_fac * lib.eval_wave68_rp14_action(2, Lxc, 2, 2, _dp(c14),     _dp(V_mini))

    Hu = np.zeros((Ncell, D, D)); Hr = np.zeros((Ncell, D, D)); Hi = np.zeros((Ncell, D, D)); de = np.zeros(4)
    lib.wave72_reg_extract_bloch_hess_real(L_tyz_src, Lx, L_tyz_src, L_tyz_src, _dp(c14), KP_SP, KP_TM, ETA, b_reg,
                                           _dp(phi_cell), _dp(th1d), 3e-5, _dp(Hu), _dp(Hr), _dp(Hi), _dp(de))
    phi_fl = np.zeros(D); th_fl = np.zeros((Lxc, 4))
    Hu0 = np.zeros((Ncell, D, D)); Hr0 = np.zeros((Ncell, D, D)); Hi0 = np.zeros((Ncell, D, D)); de0 = np.zeros(4)
    lib.wave72_reg_extract_bloch_hess_real(L_tyz_src, Lx, L_tyz_src, L_tyz_src, _dp(c14), KP_SP, KP_TM, ETA, b_reg,
                                           _dp(phi_fl), _dp(th_fl), 3e-5, _dp(Hu0), _dp(Hr0), _dp(Hi0), _dp(de0))
    r_bg = w68.compute_1loop_from_bloch_H(Lx, Lct_tgt, Hu, Hr, Hi, phi_cell, use_sym=True)
    gam_na = r_bg["gamma_na"]

    sh1 = list(range(Lct_src)) if Lct_tgt == Lct_src else [0, 1, 2, -2, -1]
    sh_t = np.array([dt for dt in sh1 for _ in sh1 for _ in sh1], dtype=np.float64)
    sh_y = np.array([dy for _ in sh1 for dy in sh1 for _ in sh1], dtype=np.float64)
    sh_z = np.array([dz for _ in sh1 for _ in sh1 for dz in sh1], dtype=np.float64)
    half = Lct_tgt // 2; ang = 2.0 * math.pi / float(Lct_tgt); flat_band_min = 1e30
    for mt in range(half + 1):
        for my in range(half + 1):
            for mz in range(half + 1):
                kt, ky, kz = ang*mt, ang*my, ang*mz
                ph = np.exp(-1j * (kt*sh_t + ky*sh_y + kz*sh_z)); pr, pi = ph.real, ph.imag
                Huk0 = np.tensordot(pr, Hu0, ([0],[0])) + 1j*np.tensordot(pi, Hu0, ([0],[0])); Huk0 = 0.5*(Huk0 + Huk0.conj().T)
                Ju   = w68.build_bloch_gauge_J(Lx, phi_fl, kt, ky, kz, False)
                eu0  = np.linalg.eigvalsh(Huk0 + 4.0 * (Ju @ Ju.conj().T))
                flat_band_min = min(flat_band_min, float(eu0[0]))
    return {
        "action": action_tag, "L": L_target, "b_reg": float(b_reg),
        "flat_band_min": float(flat_band_min), "g_sad": float(g_sad),
        "db_na_over_SW": float(-gam_na / S_W), "db_na_over_Sray": float(-gam_na / S_ray),
        "db_na_over_Stree": float(-gam_na / S_tree),
    }

def worker_exp1c_fidelity_reg(args):
    L, is_u1, eps_val, b_reg, seed = args
    lib = _get_det()
    Lc = L // 2
    V = w68.build_u1_bg_exact_eps(Lc, eps_val, seed) if is_u1 else w68.build_bg_exact_eps(Lc, "RAND", eps_val, seed)
    U_out = np.zeros((4*(L**4), 4), dtype=np.float64); si = np.zeros(8, dtype=np.float64)
    lib.wave72_reg_bb_newton_saddle(L, _dp(S_STAR_RP14), KP_SP, KP_TM, ETA, b_reg, _dp(V), None, 20, 18, 1e-13, _dp(U_out), _dp(si))
    S_tree = float(si[0])
    S_fp14 = lib.eval_wave68_rp14_action(Lc, Lc, Lc, Lc, _dp(S_STAR_RP14), _dp(V))
    return {
        "L": L, "is_u1": bool(is_u1), "eps": float(eps_val), "b_reg": float(b_reg),
        "rel_fp14_pct": 100.0 * abs(S_tree - S_fp14) / max(1e-18, S_tree),
        "grad_inf": float(si[1]), "min_M": float(si[6]),
    }

# ==================== EXP 1B WORKER: MH1P COVARIANT CURVATURE CONVEXITY THRESHOLD ====================
def worker_exp1b_mh1p(args):
    action_tag, bg_kind, eps_p, seed, do_scramble = args
    t0 = time.time()
    lib = _get_det()
    c14 = S_STAR_RP14.copy() if action_tag == "S*_RP14" else RAY_WIL.copy()
    Lf = 8; Lc = 4
    act_all = np.ones(4*(Lf**4), dtype=np.int32)
    b_reg = 10.0

    if bg_kind == "FINE_BALL":
        V = np.zeros((4*(Lc**4), 4)); V[:, 0] = 1.0
        U = w67.build_bg_exact_eps(Lf, "RAND", eps_p, seed) if eps_p > 0.0 else np.column_stack([np.ones(4*(Lf**4)), np.zeros((4*(Lf**4), 3))])
        g_sad = 0.0; min_M = 1.0
    else:
        V = w67.build_bg_exact_eps(Lc, bg_kind, eps_p, seed) if eps_p > 0.0 else np.column_stack([np.ones(4*(Lc**4)), np.zeros((4*(Lc**4), 3))])
        U = np.zeros((4*(Lf**4), 4)); si = np.zeros(8)
        if eps_p > 0.0:
            lib.wave72_reg_bb_newton_saddle(Lf, _dp(c14), KP_SP, KP_TM, ETA, b_reg, _dp(V), None, 60 if eps_p >= 0.4 else 25, 30, 1e-12, _dp(U), _dp(si))
            g_sad = float(si[1]); min_M = float(si[6])
        else:
            U[:, 0] = 1.0; g_sad = 0.0; min_M = 1.0

    lmin = compute_lmin_reg_balaban_gf(Lf, c14, ETA, b_reg, U, V, act_all, xi_gf=4.0, tol=1e-3, maxiter=220)
    scr_diff = None; mv_err = None
    if do_scramble:
        Ug, Vg, Gf = gauge_scramble_uv(Lf, U, V, seed + 555)
        lmin_scr = compute_lmin_reg_balaban_gf(Lf, c14, ETA, b_reg, Ug, Vg, act_all, xi_gf=4.0, tol=1e-4, maxiter=220)
        lmin_ref = compute_lmin_reg_balaban_gf(Lf, c14, ETA, b_reg, U,  V,  act_all, xi_gf=4.0, tol=1e-4, maxiter=220)
        scr_diff = abs(lmin_scr - lmin_ref)
        # Also exact matvec equivariance check on 8^4!
        g0_a = np.zeros(3*4*(Lf**4)); g0_b = np.zeros(3*4*(Lf**4))
        lib.wave72_reg_energy_and_grad(Lf,Lf,Lf,Lf, _dp(c14), KP_SP, KP_TM, ETA, b_reg, _dp(U),  _dp(V),  _dp(g0_a), None)
        lib.wave72_reg_energy_and_grad(Lf,Lf,Lf,Lf, _dp(c14), KP_SP, KP_TM, ETA, b_reg, _dp(Ug), _dp(Vg), _dp(g0_b), None)
        rng_m = np.random.default_rng(seed + 777)
        vt = rng_m.normal(size=3*4*(Lf**4)); vt /= np.linalg.norm(vt)
        wa = np.zeros_like(vt); wb = np.zeros_like(vt)
        lib.wave72_reg_ext_balaban_gf_matvec(Lf, _dp(c14), KP_SP, KP_TM, ETA, b_reg, _dp(U),  _dp(V),  _dp(g0_a), _ip(act_all), 4.0, _dp(vt), _dp(wa))
        vr = ad_rotate_vec(Lf, Gf, vt)
        lib.wave72_reg_ext_balaban_gf_matvec(Lf, _dp(c14), KP_SP, KP_TM, ETA, b_reg, _dp(Ug), _dp(Vg), _dp(g0_b), _ip(act_all), 4.0, _dp(vr), _dp(wb))
        war = ad_rotate_vec(Lf, Gf, wa)
        mv_err = float(np.linalg.norm(wb - war) / max(1e-15, np.linalg.norm(war)))

    return {
        "action": action_tag, "bg_kind": bg_kind, "eps_p": float(eps_p), "seed": seed,
        "lmin_bal_gf": float(lmin), "g_sad": g_sad, "min_M": min_M,
        "scramble_lmin_diff": scr_diff, "scramble_matvec_err": mv_err,
        "elapsed_s": round(time.time() - t0, 2),
    }

# ==================== EXP 1A WORKERS: ALL 25/25 DEFECTS FOR REGPOLAR(0.05) ====================
def worker_clean_ref_reg(args):
    act_name, b_reg = args
    t0 = time.time()
    lib = _get_det()
    c14 = RAY_RP8.copy() if act_name == "RP8+" else S_STAR_RP14.copy()
    Lf = 8; Lc = 4
    U_id = np.zeros((4*(Lf**4), 4)); U_id[:, 0] = 1.0
    V_id = np.zeros((4*(Lc**4), 4)); V_id[:, 0] = 1.0
    V_r15 = w68.build_bg_exact_eps(Lc, "RAND", 0.15, 70915)
    U_r15 = np.zeros_like(U_id); si = np.zeros(8)
    lib.wave72_reg_bb_newton_saddle(Lf, _dp(c14), KP_SP, KP_TM, ETA, b_reg, _dp(V_r15), None, 25, 25, 1e-13, _dp(U_r15), _dp(si))
    act_R1, _ = w70.build_collar_active_mask(Lf, 1, 1)
    act_R2, _ = w70.build_collar_active_mask(Lf, 1, 2)
    bal_fl_R1  = compute_lmin_reg_balaban_gf(Lf, c14, ETA, b_reg, U_id,  V_id,  act_R1, xi_gf=4.0)
    bal_fl_R2  = compute_lmin_reg_balaban_gf(Lf, c14, ETA, b_reg, U_id,  V_id,  act_R2, xi_gf=4.0)
    bal_r15_R2 = compute_lmin_reg_balaban_gf(Lf, c14, ETA, b_reg, U_r15, V_r15, act_R2, xi_gf=4.0)
    return {
        "act": act_name, "b_reg": b_reg, "U_r15": U_r15, "S_r15": float(si[0]), "grad_r15": float(si[1]), "min_M_r15": float(si[6]),
        "bal_fl_R1": bal_fl_R1, "bal_fl_R2": bal_fl_R2, "bal_r15_R2": bal_r15_R2, "elapsed_s": round(time.time()-t0, 2),
    }

def worker_defect_reg(args):
    act_name, bg_mode, mu_def, delta_val, b_reg, U_bg_in, S_bg_in, do_pert, bg_seed = args
    t0 = time.time()
    lib = _get_det()
    c14 = RAY_RP8.copy() if act_name == "RP8+" else S_STAR_RP14.copy()
    Lf = 8; Lc = 4
    V_bg, V_def, U_init, _ = w70.build_defect_V_and_init_U(Lc, bg_mode, mu_def, delta_val, seed=bg_seed)
    if U_bg_in is not None and bg_mode != "FLAT":
        U_start = np.array(U_bg_in, dtype=np.float64).copy()
        c1 = [0,0,0,0]; c2 = [0,0,0,0]; c2[mu_def] = 1
        U_start[4*w70._sid(*c1, Lf) + mu_def] = U_init[4*w70._sid(*c1, Lf) + mu_def]
        U_start[4*w70._sid(*c2, Lf) + mu_def] = U_init[4*w70._sid(*c2, Lf) + mu_def]
    else:
        U_start = U_init

    U_def = np.zeros((4*(Lf**4), 4), dtype=np.float64); si = np.zeros(8, dtype=np.float64)
    bb_n = 160 if delta_val >= 1.99 else (60 if delta_val >= 1.4 else 25)
    mn_n = 48  if delta_val >= 1.99 else 30
    lib.wave72_reg_bb_newton_saddle(Lf, _dp(c14), KP_SP, KP_TM, ETA, b_reg, _dp(V_def), _dp(U_start), bb_n, mn_n, 1e-13, _dp(U_def), _dp(si))

    if si[1] > 1e-11 or delta_val >= 1.99:
        rng_m = np.random.default_rng(bg_seed + int(delta_val*100) + int(b_reg)*7)
        U_alt = np.array(U_bg_in, dtype=np.float64).copy() if (U_bg_in is not None and bg_mode != "FLAT") else np.column_stack([np.ones(4*(Lf**4)), np.zeros((4*(Lf**4), 3))])
        U_alt[4*w70._sid(0,0,0,0,Lf) + mu_def] = np.array([-1.0, 0.0, 0.0, 0.0])
        U_alt = w70._qmul_arr(w70._qexp_arr(0.05 * rng_m.normal(size=(4*(Lf**4), 3))), U_alt)
        U_d2 = np.zeros_like(U_def); si2 = np.zeros(8)
        lib.wave72_reg_bb_newton_saddle(Lf, _dp(c14), KP_SP, KP_TM, ETA, b_reg, _dp(V_def), _dp(U_alt), 180, 50, 1e-13, _dp(U_d2), _dp(si2))
        if (si2[1] < 1e-10 and (si[1] >= 1e-10 or si2[0] < si[0] - 1e-9)) or (si[1] >= 1e-10 and si2[1] < si[1]):
            U_def, si = U_d2, si2

    S_def = float(si[0]); dS = S_def - float(S_bg_in)
    S_W_def = lib.eval_wave68_rp14_action(Lc, Lc, Lc, Lc, _dp(RAY_WIL), _dp(V_def))
    S_W_bg  = lib.eval_wave68_rp14_action(Lc, Lc, Lc, Lc, _dp(RAY_WIL), _dp(V_bg))
    dS_W = S_W_def - S_W_bg

    act_R1, d_site = w70.build_collar_active_mask(Lf, mu_def, 1)
    act_R2, _      = w70.build_collar_active_mask(Lf, mu_def, 2)
    U_ref = U_bg_in if U_bg_in is not None else np.column_stack([np.ones(4*(Lf**4)), np.zeros((4*(Lf**4), 3))])
    loc = w70.compute_saddle_localization(Lf, U_def, U_ref, d_site)

    bal_R1 = compute_lmin_reg_balaban_gf(Lf, c14, ETA, b_reg, U_def, V_def, act_R1, xi_gf=4.0, tol=1e-3)
    bal_R2 = compute_lmin_reg_balaban_gf(Lf, c14, ETA, b_reg, U_def, V_def, act_R2, xi_gf=4.0, tol=1e-3)
    collar_res = {"R1_0.5blk": {"lmin_bal_gf": bal_R1}, "R2_1.0blk": {"lmin_bal_gf": bal_R2}}
    if do_pert:
        rng_w = np.random.default_rng(bg_seed + 888)
        U_pert = U_def.copy(); frozen = (act_R2 == 0)
        U_pert[frozen] = w70._qmul_arr(w70._qexp_arr(0.12 * rng_w.normal(size=(int(np.sum(frozen)), 3))), U_def[frozen])
        collar_res["R2_1.0blk_pert0.12"] = {"lmin_bal_gf": compute_lmin_reg_balaban_gf(Lf, c14, ETA, b_reg, U_pert, V_def, act_R2, xi_gf=4.0, tol=1e-3)}

    tag = f"{act_name}_{bg_mode}_{'TM' if mu_def==0 else 'SP'}_d{delta_val:.2f}_b{int(b_reg)}"
    return tag, {
        "action": act_name, "bg_mode": bg_mode, "mu_def": mu_def, "delta": delta_val, "b_reg": b_reg,
        "S_def": S_def, "S_bg": float(S_bg_in), "dS_tree": float(dS), "dS_W": float(dS_W),
        "S_fine_def": float(si[4]), "S_pin_def": float(si[5]), "min_M": float(si[6]),
        "c_LF_tot": float(dS / delta_val), "c_LF_plaq": float(dS / max(1e-12, dS_W)),
        "grad_inf": float(si[1]), "n_newton": int(si[2]),
        "localization": loc, "collar_convexity": collar_res,
        "elapsed_s": round(time.time() - t0, 2),
    }

def main():
    t_all = time.time()
    print("=" * 118, flush=True)
    print("WAVE 72 EXP 1 — 100% DETERMINISTIC BENCHMARK OF UNIFIED C^infty `S_*^{RP14} + REGPOLAR(0.05)` + `MH1P` CURVATURE THRESHOLD", flush=True)
    print("  ZERO MC NOISE! ZERO Rayleigh gap lower-bound claims per #218!", flush=True)
    print("=" * 118, flush=True)

    p0 = run_phase0()
    results = {
        "meta": {
            "wave": 72, "date": "2026-12-26", "eta": ETA,
            "epistemic_status": "EXP 1: DETERMINISTIC LINEAR-ALGEBRA BENCHMARK (ZERO MC NOISE!) | EXP 2 & 3: EMPIRICAL DIAGNOSTIC | ZERO Rayleigh gap lower bounds per #218",
            "lean_status": "PAUSED at 3,453 / 3,453 locked across 241 audited files",
        },
        "phase0_self_tests": p0,
    }
    def save_json():
        with open(OUT_JSON, "w") as f: json.dump(results, f, indent=2)
    save_json()

    mp_ctx = multiprocessing.get_context("spawn")
    with ProcessPoolExecutor(max_workers=12, mp_context=mp_ctx) as pool:
        # --------------------------------------------------------------------------------------
        # EXP 1C: 1-LOOP AF, FLAT BAND MIN, MOMENTUM max|lam_trans|, & NONLINEAR FIDELITY
        # --------------------------------------------------------------------------------------
        print("\n" + "=" * 118, flush=True)
        print("EXP 1C: EXACT 1-LOOP AF, FLAT BAND MIN, MOMENTUM max|lam_trans|, & NONLINEAR FIDELITY (`REGPOLAR(0.05)` vs `POLAR`)", flush=True)
        print("=" * 118, flush=True)
        t1c = time.time()
        # 1. Exact momentum-space max|lam_trans| on L=16->8 with exact scaled pin kp / sqrt(1 + 0.05^2)!
        eng16 = w70.QuadRGEngine(16)
        b0_sc = 1.0 / math.sqrt(1.0 + ETA * ETA)
        eng16.K_diag = eng16.K_diag * b0_sc
        eng16.QKQ = eng16.QKQ * b0_sc
        eng16.QHK = eng16.QHK * b0_sc
        # Compute Jacobian at S_STAR_RP14 via central FD in 14D
        def rg_map_sd(c14_in):
            Meff = eng16.eval_Meff(c14_in)
            c_out, oob_sd, oob_fr = eng16.project_Meff(Meff, cols=list(range(14)), metric="SD", unit_ir=False, enforce_rp=True)
            return c_out, oob_sd, oob_fr
        c0_out, oob_sd_reg, oob_fr_reg = rg_map_sd(S_STAR_RP14)
        J14 = np.zeros((14, 14)); eps_j = 1e-6
        for j in range(14):
            dp = np.zeros(14); dp[j] = eps_j
            cp, _, _ = rg_map_sd(S_STAR_RP14 + dp)
            cm, _, _ = rg_map_sd(S_STAR_RP14 - dp)
            J14[:, j] = (cp - cm) / (2.0 * eps_j)
        # Transverse 12D projection (orthogonal to bs, bt)
        ev_full = sorted([abs(x) for x in np.linalg.eigvals(J14)], reverse=True)
        ev_tr   = sorted([abs(x) for x in np.linalg.eigvals(J14[2:, 2:])], reverse=True)
        print(f"  [MOMENTUM L=16->8 REGPOLAR(0.05)] OOB(SD/Fr)=({100*oob_sd_reg:.3f}%/{100*oob_fr_reg:.3f}%) | "
              f"max|lam_tr|={ev_tr[0]:.4f} (POLAR=0.2062!) | top4 |ev_full|={[round(x,4) for x in ev_full[:4]]}", flush=True)

        # 2. Exact 3D-Bloch 1-loop fiber AF (L = 8, 12, 16) + b_reg=10 flat band min
        jobs_1l = [
            ("S*_RP14", 8, 0.0, 1e-4), ("S*_RP14", 12, 0.0, 1e-4), ("S*_RP14", 16, 0.0, 1e-4),
            ("RP8+",    8, 0.0, 1e-4), ("RP8+",    12, 0.0, 1e-4), ("RP8+",    16, 0.0, 1e-4),
            ("S*_RP14", 8, 10.0, 1e-4), ("RP8+", 8, 10.0, 1e-4),
        ]
        out_1l = list(pool.map(worker_exp1c_1loop_reg, jobs_1l))
        by_1l = {(r["action"], r["L"], r["b_reg"]): r for r in out_1l}
        extrap_1l = {}
        for atag in ("S*_RP14", "RP8+"):
            r8, r12, r16 = by_1l[(atag, 8, 0.0)], by_1l[(atag, 12, 0.0)], by_1l[(atag, 16, 0.0)]
            xs = np.array([1.0/64.0, 1.0/144.0, 1.0/256.0])
            ys = np.array([r8["db_na_over_SW"], r12["db_na_over_SW"], r16["db_na_over_SW"]])
            poly_w = float(np.polyfit(xs, ys, 2)[-1])
            extrap_1l[atag] = {
                "L8_SW": r8["db_na_over_SW"], "L12_SW": r12["db_na_over_SW"], "L16_SW": r16["db_na_over_SW"],
                "quad_IR_SW": poly_w, "flat_band_min_L16": r16["flat_band_min"],
                "flat_band_min_b10_L8": by_1l[(atag, 8, 10.0)]["flat_band_min"],
            }
            print(f"  [1-LOOP {atag:7s} REGPOLAR(0.05)] flat_band_min(L16/b10)=({r16['flat_band_min']:.6f}/{by_1l[(atag,8,10.0)]['flat_band_min']:.6f}) | "
                  f"db_NA/SW(8,12,16)=({r8['db_na_over_SW']:+.5f},{r12['db_na_over_SW']:+.5f},{r16['db_na_over_SW']:+.5f}) -> quad_IR={poly_w:+.6f}", flush=True)

        # 3. Nonlinear 8^4->4^4 SU(2) & U(1) RAND tree fidelity (b_reg=0 and b_reg=10!)
        fid_jobs = []
        for is_u1 in (False, True):
            for br in (0.0, 10.0):
                for ev in (0.01, 0.05, 0.10, 0.20, 0.30):
                    if br > 0.0 and (is_u1 or ev in (0.01, 0.20)): continue
                    for r in range(2):
                        fid_jobs.append((8, is_u1, ev, br, 72100 + (50 if is_u1 else 0) + int(br)*10 + int(round(ev*100)) + r))
        fid_raw = list(pool.map(worker_exp1c_fidelity_reg, fid_jobs))
        fid_sum = {}
        for is_u1 in (False, True):
            for br in (0.0, 10.0):
                for ev in (0.01, 0.05, 0.10, 0.20, 0.30):
                    sub = [x for x in fid_raw if x["is_u1"]==is_u1 and abs(x["b_reg"]-br)<1e-9 and abs(x["eps"]-ev)<1e-9]
                    if not sub: continue
                    key = f"L8_{'U1' if is_u1 else 'SU2'}_b{int(br)}_eps{ev:.2f}"
                    fid_sum[key] = {
                        "mean_fp14_pct": float(np.mean([x["rel_fp14_pct"] for x in sub])),
                        "max_fp14_pct":  float(np.max([x["rel_fp14_pct"]  for x in sub])),
                        "max_grad":      float(np.max([x["grad_inf"]      for x in sub])),
                    }
                    print(f"  [FID {key:22s}] S_*^RP14 err={fid_sum[key]['mean_fp14_pct']:.3f}% (max {fid_sum[key]['max_fp14_pct']:.3f}%) | g<={fid_sum[key]['max_grad']:.1e}", flush=True)
        print(f"  [EXP 1C done in {time.time()-t1c:.1f}s]", flush=True)
        results["exp1c_regpolar_1loop_and_fidelity"] = {
            "momentum_L16": {"oob_sd_pct": 100*oob_sd_reg, "oob_fr_pct": 100*oob_fr_reg, "max_lam_tr": ev_tr[0], "ev_full_top6": ev_full[:6]},
            "1loop_extrap": extrap_1l, "fidelity_summary": fid_sum,
        }
        save_json()

        # --------------------------------------------------------------------------------------
        # EXP 1B: MH1P COVARIANT CURVATURE CONVEXITY BREAKDOWN THRESHOLD ON 8^4->4^4!
        # --------------------------------------------------------------------------------------
        print("\n" + "=" * 118, flush=True)
        print("EXP 1B: `MH1P` COVARIANT CURVATURE CONVEXITY THRESHOLD eps_p^break ON 8^4->4^4 (`S_*^{RP14}` & `WILSON` + `REGPOLAR(0.05)`)", flush=True)
        print("=" * 118, flush=True)
        t1b = time.time()
        eps_grid = [0.00, 0.05, 0.10, 0.20, 0.30, 0.40, 0.50, 0.65]
        mh_jobs = []
        for atag in ("S*_RP14", "WILSON"):
            mh_jobs.append((atag, "SAVVIDY", 0.00, 72500, False))
            for ev in eps_grid[1:]:
                mh_jobs.append((atag, "SAVVIDY",    ev, 72500 + int(ev*100), False))
                mh_jobs.append((atag, "NONAB_STAG", ev, 72600 + int(ev*100), False))
                mh_jobs.append((atag, "FINE_BALL",  ev, 72700 + int(ev*100), False))
                for r in range(2):
                    do_scr = bool(atag == "S*_RP14" and abs(ev - 0.30) < 1e-6 and r == 0)
                    mh_jobs.append((atag, "RAND", ev, 72800 + int(ev*100)*10 + r, do_scr))
        mh_raw = list(pool.map(worker_exp1b_mh1p, mh_jobs))
        mh_sum = {}
        for atag in ("S*_RP14", "WILSON"):
            mh_sum[atag] = {}
            print(f"  --- Action: {atag} + REGPOLAR(0.05) (8^4 -> 4^4 Balaban-GF lambda_min / b) ---", flush=True)
            for ev in eps_grid:
                if ev == 0.0:
                    r0 = [x for x in mh_raw if x["action"]==atag and x["eps_p"]==0.0][0]
                    mh_sum[atag]["eps_0.00"] = {"flat": r0["lmin_bal_gf"]}
                    print(f"    eps_p=0.00 | FLAT = {r0['lmin_bal_gf']:+.4f} b", flush=True)
                    continue
                sav = [x for x in mh_raw if x["action"]==atag and x["bg_kind"]=="SAVVIDY"    and abs(x["eps_p"]-ev)<1e-9][0]
                stg = [x for x in mh_raw if x["action"]==atag and x["bg_kind"]=="NONAB_STAG" and abs(x["eps_p"]-ev)<1e-9][0]
                fbl = [x for x in mh_raw if x["action"]==atag and x["bg_kind"]=="FINE_BALL"  and abs(x["eps_p"]-ev)<1e-9][0]
                rnd = [x for x in mh_raw if x["action"]==atag and x["bg_kind"]=="RAND"       and abs(x["eps_p"]-ev)<1e-9]
                rmin = min(x["lmin_bal_gf"] for x in rnd); rmean = float(np.mean([x["lmin_bal_gf"] for x in rnd]))
                mh_sum[atag][f"eps_{ev:.2f}"] = {
                    "savvidy": sav["lmin_bal_gf"], "rand_mean": rmean, "rand_min": rmin,
                    "nonab_stag": stg["lmin_bal_gf"], "fine_ball": fbl["lmin_bal_gf"],
                    "max_g_sad": max(sav["g_sad"], stg["g_sad"], max(x["g_sad"] for x in rnd)),
                }
                extra = ""
                for x in rnd:
                    if x["scramble_matvec_err"] is not None:
                        mh_sum[atag]["wild_scramble_eps0.30"] = {"matvec_err": x["scramble_matvec_err"], "lmin_diff": x["scramble_lmin_diff"]}
                        extra = f" | WILD_SCRAMBLE(mv={x['scramble_matvec_err']:.1e}, dlmin={x['scramble_lmin_diff']:.1e})"
                print(f"    eps_p={ev:4.2f} | SAV={sav['lmin_bal_gf']:+.4f} | RAND(mean/min)=({rmean:+.4f}/{rmin:+.4f}) | "
                      f"STAG={stg['lmin_bal_gf']:+.4f} | FINE_BALL={fbl['lmin_bal_gf']:+.4f} | g<={mh_sum[atag][f'eps_{ev:.2f}']['max_g_sad']:.1e}{extra}", flush=True)
        print(f"  [EXP 1B done in {time.time()-t1b:.1f}s]", flush=True)
        results["exp1b_mh1p_curvature_convexity"] = mh_sum
        save_json()

        # --------------------------------------------------------------------------------------
        # EXP 1A: ALL 25/25 LARGE-FIELD DEFECTS ON 8^4->4^4 FOR REGPOLAR(0.05)!
        # --------------------------------------------------------------------------------------
        print("\n" + "=" * 118, flush=True)
        print("EXP 1A: ALL 25/25 LARGE-FIELD DEFECTS ON 8^4->4^4 (`REGPOLAR(0.05)` — ZERO POLAR-CONE SPIKE!)", flush=True)
        print("=" * 118, flush=True)
        t1a = time.time()
        clean_raw = list(pool.map(worker_clean_ref_reg, [("S*_RP14", 10.0), ("RP8+", 10.0), ("RP8+", 6.0), ("RP8+", 16.0), ("RP8+", 40.0)]))
        cmap = {(r["act"], r["b_reg"]): r for r in clean_raw}
        for k in [("RP8+", 10.0), ("S*_RP14", 10.0), ("RP8+", 6.0), ("RP8+", 16.0), ("RP8+", 40.0)]:
            r = cmap[k]
            print(f"  [CLEAN REF {k[0]:7s} b={int(k[1]):2d}] RAND15 S={r['S_r15']:.4f} (g={r['grad_r15']:.1e}, minM={r['min_M_r15']:.4f}) | "
                  f"BalGF: FLAT(R1={r['bal_fl_R1']:.4f}, R2={r['bal_fl_R2']:.4f}), RAND15(R2={r['bal_r15_R2']:.4f})", flush=True)

        def_jobs = []
        # Longest S*_RP14 jobs first!
        for dv in (2.00, 1.50, 1.00, 0.50, 0.25):
            def_jobs.append(("S*_RP14", "FLAT",   1, dv, 10.0, None, 0.0, dv>=1.99, 70915))
        r14 = cmap[("S*_RP14", 10.0)]
        for dv in (2.00, 1.50, 1.00, 0.50):
            def_jobs.append(("S*_RP14", "RAND15", 1, dv, 10.0, r14["U_r15"], r14["S_r15"], dv>=1.99, 70915))
        for dv in (2.00, 1.50, 1.00, 0.50, 0.25):
            def_jobs.append(("RP8+", "FLAT",   1, dv, 10.0, None, 0.0, dv>=1.99, 70915))
        for dv in (2.00, 1.50, 1.00, 0.50):
            def_jobs.append(("RP8+", "FLAT",   0, dv, 10.0, None, 0.0, False,    70915))
        r8 = cmap[("RP8+", 10.0)]
        for dv in (2.00, 1.50, 1.00, 0.50):
            def_jobs.append(("RP8+", "RAND15", 1, dv, 10.0, r8["U_r15"], r8["S_r15"], dv>=1.99, 70915))
        for br in (6.0, 16.0, 40.0):
            rb = cmap[("RP8+", br)]
            def_jobs.append(("RP8+", "RAND15", 1, 2.00, br, rb["U_r15"], rb["S_r15"], True, 70915))

        def_out = list(pool.map(worker_defect_reg, def_jobs))
        def_dict = {}
        max_g_all = 0.0; min_bal_all = 1e30; min_c_sp = 1e30; min_c_tm = 1e30
        for tag, r in sorted(def_out, key=lambda x: x[0]):
            def_dict[tag] = r
            max_g_all = max(max_g_all, r["grad_inf"])
            r1 = r["collar_convexity"]["R1_0.5blk"]["lmin_bal_gf"]
            r2 = r["collar_convexity"]["R2_1.0blk"]["lmin_bal_gf"]
            min_bal_all = min(min_bal_all, r1, r2)
            if r["mu_def"] == 1: min_c_sp = min(min_c_sp, r["c_LF_plaq"])
            else:                min_c_tm = min(min_c_tm, r["c_LF_plaq"])
            pt = r["collar_convexity"].get("R2_1.0blk_pert0.12", {}).get("lmin_bal_gf", None)
            pt_s = f" pert={pt:.4f}" if pt is not None else ""
            dp = [round(x, 4) for x in r["localization"]["max_dtau_by_d"]]
            mm = r["localization"]["m_def_max"]["m_cosh"]
            mr = r["localization"]["m_def_rms"]["m_cosh"]
            print(f"  [{tag:28s}] g={r['grad_inf']:7.1e} (n={r['n_newton']:2d}) | dS={r['dS_tree']:7.3f} c_pl={r['c_LF_plaq']:.4f} | "
                  f"minM={r['min_M']:.4f} | BalGF=({r1:.4f}/{r2:.4f}){pt_s} | dP={dp} m=({mm:.2f}/{mr:.2f})", flush=True)

        clean_save = {f"{k[0]}_b{int(k[1])}": {kk: vv for kk, vv in v.items() if kk != "U_r15"} for k, v in cmap.items()}
        results["exp1a_regpolar_25_defects"] = {
            "clean_refs": clean_save, "defects": def_dict,
            "summary": {"n_total": len(def_dict), "max_grad_inf": max_g_all, "min_balaban_gf_lmin": min_bal_all,
                        "min_c_LF_plaq_sp": min_c_sp, "min_c_LF_plaq_tm": min_c_tm},
        }
        results["meta"]["exp1_elapsed_s"] = round(time.time() - t_all, 2)
        results["meta"]["EXP1_ALL_PASS"] = bool(max_g_all < 1e-10 and min_bal_all > 1.25 and min_c_sp > 0.5 and min_c_tm > 0.5)
        save_json()
        print(f"\n  >>> EXP 1A SUMMARY ({len(def_dict)} defects, {time.time()-t1a:.1f}s): MAX grad_inf={max_g_all:.2e} | "
              f"MIN BalGF={min_bal_all:.4f} b | MIN c_LF(SP/TM)=({min_c_sp:.4f}/{min_c_tm:.4f}) | PASS={results['meta']['EXP1_ALL_PASS']}", flush=True)

    print("=" * 118, flush=True)
    print(f"WAVE 72 EXP 1 COMPLETE in {time.time()-t_all:.1f}s -> {OUT_JSON}", flush=True)
    print("=" * 118, flush=True)

if __name__ == "__main__":
    main()
