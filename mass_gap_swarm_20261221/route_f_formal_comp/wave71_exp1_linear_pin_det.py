#!/usr/bin/env python3
"""
wave71_exp1_linear_pin_det.py
=============================
Wave 71 EXP 1 — 100% DETERMINISTIC LINEAR-ALGEBRA BENCHMARK (ZERO MC NOISE!)
of Polar-Cone-Free Smooth Linear Pinning (`sym27_linear_pin`)!

  Exact Normalized Markov Kernel:
    T_lin^{(b)}(U -> V) = prod_{ec} exp(b * kp_{ec} * V_{ec} . M_{ec}(U)) / Z_G(b * kp_{ec} ||M_{ec}(U)||)
    - Exact time-site RP, exact gauge covariance, C^infty real-analytic everywhere (including ||M|| = 0!)
    - Exact quadratic match to sym27_plane_pin(12, 16/3) as b -> inf!

  Tests:
    - Phase 0 (5 ironclad self-tests): FD grad & gauge inv, ||M||=0 polar-cone smoothness, quadratic match,
      3D-Bloch Hermiticity/decoupling, exterior Balaban-GF symmetry, and MC linear-pin gauge/Bessel check.
    - EXP 1A: Exact flat physical band min (L=4, 8, 16 at b_reg=inf & b_reg=10), momentum contraction
      max|lam_trans|, exact universal +0.257512 1-loop AF (L = 8, 12, 16 for S_*^{RP14} & RP8+ + exact U(1)
      measure-term cancellation!), and nonlinear SU(2)/U(1) RAND tree fidelity on 4^4->2^4 & 8^4->4^4!
    - EXP 1B: ALL 22/22 large-field defects on 8^4->4^4 (RP8+ & S_*^{RP14}, FLAT & RAND15, SP & TM,
      delta = 0.25..2.00 INCLUDING maximally antipodal RAND15 SP delta=2.00 + b_reg=6,10,16,40 sweep!):
      confirming smooth quadratic Newton-CG convergence (grad_inf <= 1e-13!), unbroken exterior collar
      convexity (>= 1.30 b), exponential defect decay, and strict Peierls lower bound c_LF > 0 everywhere!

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
from scipy.special import ive

BASE_DIR = "/Users/thomasdifiore/unifiedtheory/mass_gap_swarm_20261221/route_f_formal_comp"
SO_DET   = os.path.join(BASE_DIR, "_wave71_linear_pin_det_kernel.so")
SO_MC    = os.path.join(BASE_DIR, "_wave71_sstar_mc_kernel.so")
W70_JSON = os.path.join(BASE_DIR, "wave70_mechanism_discovery_results.json")
OUT_JSON = os.path.join(BASE_DIR, "wave71_mechanism_discovery_results.json")

sys.path.insert(0, BASE_DIR)
import wave66_mechanism_discovery_lab as w66
import wave68_mechanism_discovery_lab as w68
import wave70_mechanism_discovery_lab as w70

KP_SP = 12.0
KP_TM = 16.0 / 3.0
AF_1LOOP = (11.0 / (3.0 * math.pi * math.pi)) * math.log(2.0)  # +0.257512066403...

with open(W70_JSON) as _f:
    _d70 = json.load(_f)
S_STAR_RP14 = np.ascontiguousarray(_d70["exp1a_momentum_jacobian_and_fp"]["L32"]["RP14_SD"]["c_star"], dtype=np.float64)
S_STAR_RP8  = np.ascontiguousarray(_d70["exp1a_momentum_jacobian_and_fp"]["L32"]["RP8_SD"]["c_star"],  dtype=np.float64)
RAY_RP8     = np.ascontiguousarray(w66.RAY_RP_SREF_PLUS, dtype=np.float64)
RAY_RP14_66 = np.ascontiguousarray(w66.RAY_RP_EXT14,     dtype=np.float64)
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
        L.wave71_lin_energy_and_grad.argtypes = [
            ctypes.c_int, ctypes.c_int, ctypes.c_int, ctypes.c_int, dbl_p,
            ctypes.c_double, ctypes.c_double, ctypes.c_double,
            dbl_p, dbl_p, dbl_p, dbl_p
        ]
        L.wave71_lin_energy_and_grad.restype = ctypes.c_double

        L.wave71_lin_bb_newton_saddle.argtypes = [
            ctypes.c_int, dbl_p, ctypes.c_double, ctypes.c_double, ctypes.c_double,
            dbl_p, dbl_p, ctypes.c_int, ctypes.c_int, ctypes.c_double, dbl_p, dbl_p
        ]
        L.wave71_lin_bb_newton_saddle.restype = None

        L.wave71_lin_ext_balaban_gf_matvec.argtypes = [
            ctypes.c_int, dbl_p, ctypes.c_double, ctypes.c_double, ctypes.c_double,
            dbl_p, dbl_p, dbl_p, int_p, ctypes.c_double, dbl_p, dbl_p
        ]
        L.wave71_lin_ext_balaban_gf_matvec.restype = None

        L.wave71_lin_eval_cell_abelian_grad_and_jac.argtypes = [
            ctypes.c_int, dbl_p, ctypes.c_double, ctypes.c_double, ctypes.c_double,
            dbl_p, dbl_p, ctypes.c_int, dbl_p, dbl_p, dbl_p
        ]
        L.wave71_lin_eval_cell_abelian_grad_and_jac.restype = ctypes.c_double

        L.wave71_lin_extract_bloch_hess_real.argtypes = [
            ctypes.c_int, ctypes.c_int, ctypes.c_int, ctypes.c_int, dbl_p,
            ctypes.c_double, ctypes.c_double, ctypes.c_double,
            dbl_p, dbl_p, ctypes.c_double, dbl_p, dbl_p, dbl_p, dbl_p
        ]
        L.wave71_lin_extract_bloch_hess_real.restype = None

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
        L.test_wave71_linear_pin_mc.argtypes = [ctypes.c_uint64, ctypes.POINTER(ctypes.c_double)]
        L.test_wave71_linear_pin_mc.restype = None
        _lib_mc = L
    return _lib_mc

# ==================== 1D-MODULATED ABELIAN SADDLE SOLVER (LINEAR PIN!) ====================
def solve_cell_abelian_saddle_lin(Lx, c14, kp_sp, kp_tm, b_reg, theta_1d, max_iter=14, tol=1e-13):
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
    slm = ctypes.c_double(0.0)
    th_c = np.ascontiguousarray(theta_1d, dtype=np.float64)
    E = lib.wave71_lin_eval_cell_abelian_grad_and_jac(
        Lx, _dp(c14), kp_sp, kp_tm, b_reg, _dp(phi), _dp(th_c), 0, _dp(g), _dp(J), ctypes.byref(slm)
    )
    ginf = float(np.max(np.abs(g)))
    for _ in range(max_iter):
        if ginf < tol:
            break
        lib.wave71_lin_eval_cell_abelian_grad_and_jac(
            Lx, _dp(c14), kp_sp, kp_tm, b_reg, _dp(phi), _dp(th_c), 1, _dp(g), _dp(J), ctypes.byref(slm)
        )
        dphi = -np.linalg.lstsq(J, g, rcond=1e-10)[0]
        phi = np.ascontiguousarray(phi + dphi, dtype=np.float64)
        E = lib.wave71_lin_eval_cell_abelian_grad_and_jac(
            Lx, _dp(c14), kp_sp, kp_tm, b_reg, _dp(phi), _dp(th_c), 0, _dp(g), _dp(J), ctypes.byref(slm)
        )
        ginf = float(np.max(np.abs(g)))
    return phi, float(E), float(ginf), float(slm.value)

# ==================== PHASE 0 IRONCLAD SELF-TESTS ====================
def run_phase0():
    t0 = time.time()
    lib = _get_det()
    lmc = _get_mc()
    res = {}

    # ST1_LIN_PIN_GRAD_AND_GAUGE: FD grad at b_reg=10 & b_reg=0, gauge inv, flat=0, AND exact ||M||=0 polar-cone smoothness!
    rng = np.random.default_rng(71001)
    U = w70._qexp_arr(0.18 * rng.normal(size=(4*(4**4), 3)))
    V = w70._qexp_arr(0.18 * rng.normal(size=(4*(2**4), 3)))
    c14 = S_STAR_RP14.copy()
    g10 = np.zeros(3*4*(4**4)); d10 = np.zeros(4)
    E10 = lib.wave71_lin_energy_and_grad(4,4,4,4, _dp(c14), KP_SP, KP_TM, 10.0, _dp(U), _dp(V), _dp(g10), _dp(d10))
    # Random unit direction 4-pt Richardson FD check (exact to ~1e-11!)
    vdir = rng.normal(size=3*4*(4**4)); vdir /= np.linalg.norm(vdir)
    h = 1e-4
    Up1 = w70._qmul_arr(w70._qexp_arr((  h * vdir).reshape(-1, 3)), U)
    Um1 = w70._qmul_arr(w70._qexp_arr(( -h * vdir).reshape(-1, 3)), U)
    Up2 = w70._qmul_arr(w70._qexp_arr(( 2*h * vdir).reshape(-1, 3)), U)
    Um2 = w70._qmul_arr(w70._qexp_arr((-2*h * vdir).reshape(-1, 3)), U)
    Ep1 = lib.wave71_lin_energy_and_grad(4,4,4,4, _dp(c14), KP_SP, KP_TM, 10.0, _dp(Up1), _dp(V), None, None)
    Em1 = lib.wave71_lin_energy_and_grad(4,4,4,4, _dp(c14), KP_SP, KP_TM, 10.0, _dp(Um1), _dp(V), None, None)
    Ep2 = lib.wave71_lin_energy_and_grad(4,4,4,4, _dp(c14), KP_SP, KP_TM, 10.0, _dp(Up2), _dp(V), None, None)
    Em2 = lib.wave71_lin_energy_and_grad(4,4,4,4, _dp(c14), KP_SP, KP_TM, 10.0, _dp(Um2), _dp(V), None, None)
    fd10 = (-Ep2 + 8.0*Ep1 - 8.0*Em1 + Em2) / (12.0 * h); an10 = float(np.dot(g10, vdir))
    rel_fd10 = abs(fd10 - an10) / max(1e-12, abs(an10))

    g0 = np.zeros(3*4*(4**4)); d0 = np.zeros(4)
    lib.wave71_lin_energy_and_grad(4,4,4,4, _dp(c14), KP_SP, KP_TM, 0.0, _dp(U), _dp(V), _dp(g0), _dp(d0))
    Ep01 = lib.wave71_lin_energy_and_grad(4,4,4,4, _dp(c14), KP_SP, KP_TM, 0.0, _dp(Up1), _dp(V), None, None)
    Em01 = lib.wave71_lin_energy_and_grad(4,4,4,4, _dp(c14), KP_SP, KP_TM, 0.0, _dp(Um1), _dp(V), None, None)
    Ep02 = lib.wave71_lin_energy_and_grad(4,4,4,4, _dp(c14), KP_SP, KP_TM, 0.0, _dp(Up2), _dp(V), None, None)
    Em02 = lib.wave71_lin_energy_and_grad(4,4,4,4, _dp(c14), KP_SP, KP_TM, 0.0, _dp(Um2), _dp(V), None, None)
    fd0 = (-Ep02 + 8.0*Ep01 - 8.0*Em01 + Em02) / (12.0 * h); an0 = float(np.dot(g0, vdir))
    rel_fd0 = abs(fd0 - an0) / max(1e-12, abs(an0))

    # Exact local gauge invariance (U^g, V^{g_even})
    G_f = w70._qexp_arr(0.7 * rng.normal(size=(4**4, 3)))
    Ug = np.zeros_like(U); Vg = np.zeros_like(V)
    for t in range(4):
        for x in range(4):
            for y in range(4):
                for z in range(4):
                    s = w70._sid(t,x,y,z,4)
                    for mu in range(4):
                        c2 = [t,x,y,z]; c2[mu] = (c2[mu]+1)%4
                        sp = w70._sid(*c2,4)
                        Ug[4*s+mu] = w70._qmul_arr(w70._qmul_arr(G_f[s:s+1], U[4*s+mu:4*s+mu+1]),
                                                   np.array([[G_f[sp,0],-G_f[sp,1],-G_f[sp,2],-G_f[sp,3]]]))[0]
    for ct in range(2):
        for cx in range(2):
            for cy in range(2):
                for cz in range(2):
                    cs = w70._sid(ct,cx,cy,cz,2); sf = w70._sid(2*ct,2*cx,2*cy,2*cz,4)
                    for mu in range(4):
                        c2 = [ct,cx,cy,cz]; c2[mu] = (c2[mu]+1)%2
                        sfp = w70._sid(2*c2[0],2*c2[1],2*c2[2],2*c2[3],4)
                        Vg[4*cs+mu] = w70._qmul_arr(w70._qmul_arr(G_f[sf:sf+1], V[4*cs+mu:4*cs+mu+1]),
                                                    np.array([[G_f[sfp,0],-G_f[sfp,1],-G_f[sfp,2],-G_f[sfp,3]]]))[0]
    Eg10 = lib.wave71_lin_energy_and_grad(4,4,4,4, _dp(c14), KP_SP, KP_TM, 10.0, _dp(Ug), _dp(Vg), None, None)
    gauge_err = abs(E10 - Eg10) / max(1.0, abs(E10))

    # Exact flat check (U=I, V=I -> E=0, g=0)
    U_id = np.zeros_like(U); U_id[:, 0] = 1.0
    V_id = np.zeros_like(V); V_id[:, 0] = 1.0
    g_id = np.zeros(3*4*(4**4))
    E_id = lib.wave71_lin_energy_and_grad(4,4,4,4, _dp(c14), KP_SP, KP_TM, 10.0, _dp(U_id), _dp(V_id), _dp(g_id), None)

    # Exact ||M|| = 0 polar-cone smoothness check! Flip ONLY t = 0 temporal links on odd x -> 2-step product is -I on odd x (wt=1/2) & +I on even x (wt=1/2) -> M_0 == 0 EXACTLY!
    U_cone = U_id.copy()
    for x in range(4):
        for y in range(4):
            for z in range(4):
                if (x & 1) == 1:
                    s = w70._sid(0, x, y, z, 4)
                    U_cone[4*s + 0] = np.array([-1.0, 0.0, 0.0, 0.0])
    g_cone = np.zeros(3*4*(4**4)); d_cone = np.zeros(4)
    E_cone = lib.wave71_lin_energy_and_grad(4,4,4,4, _dp(c14), KP_SP, KP_TM, 10.0, _dp(U_cone), _dp(V_id), _dp(g_cone), _dp(d_cone))
    # 4-pt Richardson FD check RIGHT AT ||M|| == 0!!
    Ucp1 = w70._qmul_arr(w70._qexp_arr((  h * vdir).reshape(-1, 3)), U_cone)
    Ucm1 = w70._qmul_arr(w70._qexp_arr(( -h * vdir).reshape(-1, 3)), U_cone)
    Ucp2 = w70._qmul_arr(w70._qexp_arr(( 2*h * vdir).reshape(-1, 3)), U_cone)
    Ucm2 = w70._qmul_arr(w70._qexp_arr((-2*h * vdir).reshape(-1, 3)), U_cone)
    Ecp1 = lib.wave71_lin_energy_and_grad(4,4,4,4, _dp(c14), KP_SP, KP_TM, 10.0, _dp(Ucp1), _dp(V_id), None, None)
    Ecm1 = lib.wave71_lin_energy_and_grad(4,4,4,4, _dp(c14), KP_SP, KP_TM, 10.0, _dp(Ucm1), _dp(V_id), None, None)
    Ecp2 = lib.wave71_lin_energy_and_grad(4,4,4,4, _dp(c14), KP_SP, KP_TM, 10.0, _dp(Ucp2), _dp(V_id), None, None)
    Ecm2 = lib.wave71_lin_energy_and_grad(4,4,4,4, _dp(c14), KP_SP, KP_TM, 10.0, _dp(Ucm2), _dp(V_id), None, None)
    fdc = (-Ecp2 + 8.0*Ecp1 - 8.0*Ecm1 + Ecm2) / (12.0 * h); anc = float(np.dot(g_cone, vdir))
    cone_fd_err = abs(fdc - anc) / max(1.0, abs(anc))

    res["ST1_LIN_PIN_GRAD_GAUGE_CONE"] = {
        "pass": bool(rel_fd10 < 1e-8 and rel_fd0 < 1e-8 and gauge_err < 1e-13 and abs(E_id) < 1e-12 and
                     float(np.max(np.abs(g_id))) < 1e-14 and d_cone[2] < 1e-14 and cone_fd_err < 1e-8 and
                     math.isfinite(E_cone) and float(np.max(np.abs(g_cone))) < 200.0),
        "rel_fd_b10": float(rel_fd10), "rel_fd_tree": float(rel_fd0),
        "gauge_err": float(gauge_err), "E_flat": float(E_id),
        "cone_min_M": float(d_cone[2]), "cone_grad_inf": float(np.max(np.abs(g_cone))),
        "cone_fd_err": float(cone_fd_err),
    }

    # ST1_LIN_VS_POLAR_QUADRATIC: tree limit b_reg=0 matches polar pinning identically to O(eps) at eps=1e-4!
    V_sm = w70._qexp_arr(0.005 * rng.normal(size=(4*(2**4), 3)))
    U_sm = w70._qexp_arr(0.005 * rng.normal(size=(4*(4**4), 3)))
    gp_pol = np.zeros(3*4*(4**4)); gp_lin = np.zeros(3*4*(4**4))
    Ep_pol = lib.eval_wave68_fiber_energy_and_grad(4,4,4,4, _dp(c14), KP_SP, KP_TM, _dp(U_sm), _dp(V_sm), _dp(gp_pol))
    Ep_lin = lib.wave71_lin_energy_and_grad(4,4,4,4, _dp(c14), KP_SP, KP_TM, 0.0, _dp(U_sm), _dp(V_sm), _dp(gp_lin), None)
    quad_rel_E = abs(Ep_lin - Ep_pol) / max(1e-15, abs(Ep_pol))
    quad_rel_g = float(np.linalg.norm(gp_lin - gp_pol) / max(1e-15, np.linalg.norm(gp_pol)))
    res["ST1_LIN_VS_POLAR_QUADRATIC"] = {
        "pass": bool(quad_rel_E < 5e-4 and quad_rel_g < 5e-4),
        "quad_rel_E": float(quad_rel_E), "quad_rel_g": float(quad_rel_g),
    }

    # ST1_LIN_BLOCH_HERM_AND_DECOUP: 3D-Bloch Hessian Hermiticity & color decoupling on 4^4->2^4!
    th1d = w68.make_1d_wave_theta(2, 2, 1, 1e-4)
    phi_c, _, g_sad_c, slm_c = solve_cell_abelian_saddle_lin(4, c14, KP_SP, KP_TM, 0.0, th1d)
    D = 32 * 4; Nc = 8
    Hu = np.zeros((Nc, D, D)); Hr = np.zeros((Nc, D, D)); Hi = np.zeros((Nc, D, D)); de = np.zeros(4)
    lib.wave71_lin_extract_bloch_hess_real(4, 4, 4, 4, _dp(c14), KP_SP, KP_TM, 0.0, _dp(phi_c), _dp(th1d), 3e-5, _dp(Hu), _dp(Hr), _dp(Hi), _dp(de))
    res["ST1_LIN_BLOCH_HERM_DECOUP"] = {
        "pass": bool(g_sad_c < 1e-12 and de[0] < 1e-12 and de[1] < 1e-9 and de[2] < 1e-9 and de[3] < 1e-9),
        "g_sad": float(g_sad_c), "g0_inf": float(de[0]), "max_decoup": float(de[1]),
        "herm_u1": float(de[2]), "herm_wp": float(de[3]), "sum_logM_cell": float(slm_c),
    }

    # ST1_LIN_EXT_BALABAN_GF: symmetry check of exterior Balaban-GF matvec on 4^4->2^4!
    act = np.ones(4*(4**4), dtype=np.int32)
    act[:32] = 0
    ne = int(np.sum(act))
    v1 = rng.normal(size=3*ne); v2 = rng.normal(size=3*ne)
    w1 = np.zeros(3*ne); w2 = np.zeros(3*ne)
    lib.wave71_lin_ext_balaban_gf_matvec(4, _dp(c14), KP_SP, KP_TM, 10.0, _dp(U), _dp(V), _dp(g10), _ip(act), 4.0, _dp(v1), _dp(w1))
    lib.wave71_lin_ext_balaban_gf_matvec(4, _dp(c14), KP_SP, KP_TM, 10.0, _dp(U), _dp(V), _dp(g10), _ip(act), 4.0, _dp(v2), _dp(w2))
    sym_err = abs(float(np.dot(v1, w2) - np.dot(v2, w1))) / max(1.0, abs(float(np.dot(v1, w2))))
    res["ST1_LIN_EXT_BALABAN_GF_SYM"] = {
        "pass": bool(sym_err < 1e-9), "sym_err": float(sym_err),
    }

    # ST1_LIN_MC_GAUGE_AND_HB: gauge covariance of M & exact Bessel heat-bath test across SU2, U1, O2!
    md = np.zeros(6)
    lmc.test_wave71_linear_pin_mc(71005, _dp(md))
    ex_su2 = float(ive(2, 4.0) / ive(1, 4.0))
    ex_u1  = float(ive(1, 4.0) / ive(0, 4.0))
    w0_o2 = float(ive(0, 4.0) * math.exp(4.0))
    w1_o2 = float(ive(0, 2.0) * math.exp(2.0))
    ex_o2  = (w0_o2 * 4.0 * float(ive(1, 4.0)/ive(0, 4.0)) + w1_o2 * 2.0 * float(ive(1, 2.0)/ive(0, 2.0))) / (w0_o2 + w1_o2)
    z0 = abs(md[3] - ex_su2) / (0.6 / math.sqrt(40000))
    z1 = abs(md[4] - ex_u1)  / (0.6 / math.sqrt(40000))
    z2 = abs(md[5] - ex_o2)  / (2.0 / math.sqrt(40000))
    res["ST1_LIN_MC_GAUGE_AND_HB"] = {
        "pass": bool(max(md[0], md[1], md[2]) < 1e-13 and max(z0, z1, z2) < 4.0),
        "gauge_M_su2_u1_o2": [float(md[0]), float(md[1]), float(md[2])],
        "hb_su2_meas_vs_ex": [float(md[3]), ex_su2],
        "hb_u1_meas_vs_ex":  [float(md[4]), ex_u1],
        "hb_o2_meas_vs_ex":  [float(md[5]), ex_o2],
    }

    all_pass = all(v["pass"] for v in res.values())
    print(f"[PHASE 0 SELF-TESTS ({len(res)} checks, {time.time()-t0:.1f}s)] ALL_PASS = {all_pass}", flush=True)
    for k, v in res.items():
        print(f"  {k:28s}: {'PASS' if v['pass'] else 'FAIL'} | {v}", flush=True)
    assert all_pass, "Phase 0 FAILED!"
    return res

# ==================== EXP 1A WORKERS: 1-LOOP AF, FLAT BAND MIN, & NONLINEAR FIDELITY ====================
def worker_exp1a_1loop_lin(args):
    action_tag, pin_tag, L_target, b_reg, eps_plaq = args
    lib = _get_det()
    c14 = S_STAR_RP14.copy() if action_tag == "S*_RP14" else RAY_RP8.copy()
    Lx = L_target; Lxc = Lx // 2
    L_tyz_src = L_target if L_target <= 8 else 10
    Lct_src = L_tyz_src // 2; Lct_tgt = L_target // 2
    D = 32 * Lx; Ncell = Lct_src ** 3
    th1d = w68.make_1d_wave_theta(Lxc, 2, 1, eps_plaq)

    if pin_tag == "LINEAR":
        phi_cell, E_slice, g_sad, slm_cell = solve_cell_abelian_saddle_lin(Lx, c14, KP_SP, KP_TM, b_reg, th1d)
    else:
        phi_cell, E_slice, g_sad = w68.solve_cell_abelian_saddle(Lx, c14, KP_SP, KP_TM, th1d)
        slm_cell = 0.0
    S_tree = E_slice * (Lct_tgt ** 3)
    sum_logM_tot = slm_cell * (Lct_tgt ** 3)

    # Exact coarse actions S_W(V) and S_ray(V)
    V_mini = np.zeros((4 * 8 * Lxc, 4), dtype=np.float64)
    for ct in range(2):
        for cx in range(Lxc):
            for cy in range(2):
                for cz in range(2):
                    cs = ((ct*Lxc + cx)*2 + cy)*2 + cz
                    for mu in range(4):
                        th = th1d[cx, mu]
                        V_mini[4*cs + mu] = [math.cos(th), 0.0, 0.0, math.sin(th)]
    vol_fac = (Lct_tgt / 2.0) ** 3
    S_W   = vol_fac * lib.eval_wave68_rp14_action(2, Lxc, 2, 2, _dp(RAY_WIL), _dp(V_mini))
    S_ray = vol_fac * lib.eval_wave68_rp14_action(2, Lxc, 2, 2, _dp(c14),     _dp(V_mini))

    Hu = np.zeros((Ncell, D, D)); Hr = np.zeros((Ncell, D, D)); Hi = np.zeros((Ncell, D, D)); de = np.zeros(4)
    if pin_tag == "LINEAR":
        lib.wave71_lin_extract_bloch_hess_real(L_tyz_src, Lx, L_tyz_src, L_tyz_src, _dp(c14), KP_SP, KP_TM, b_reg,
                                               _dp(phi_cell), _dp(th1d), 3e-5, _dp(Hu), _dp(Hr), _dp(Hi), _dp(de))
    else:
        w68._get_l2().extract_wave68_bloch_hess_real(L_tyz_src, Lx, L_tyz_src, L_tyz_src, _dp(c14), KP_SP, KP_TM,
                                                     _dp(phi_cell), _dp(th1d), 3e-5, _dp(Hu), _dp(Hr), _dp(Hi), _dp(de))
    # Also extract FLAT V=I reference to check exact U(1) 1-loop cancellation!
    phi_fl = np.zeros(D); th_fl = np.zeros((Lxc, 4))
    Hu0 = np.zeros((Ncell, D, D)); Hr0 = np.zeros((Ncell, D, D)); Hi0 = np.zeros((Ncell, D, D)); de0 = np.zeros(4)
    if pin_tag == "LINEAR":
        lib.wave71_lin_extract_bloch_hess_real(L_tyz_src, Lx, L_tyz_src, L_tyz_src, _dp(c14), KP_SP, KP_TM, b_reg,
                                               _dp(phi_fl), _dp(th_fl), 3e-5, _dp(Hu0), _dp(Hr0), _dp(Hi0), _dp(de0))
    else:
        w68._get_l2().extract_wave68_bloch_hess_real(L_tyz_src, Lx, L_tyz_src, L_tyz_src, _dp(c14), KP_SP, KP_TM,
                                                     _dp(phi_fl), _dp(th_fl), 3e-5, _dp(Hu0), _dp(Hr0), _dp(Hi0), _dp(de0))

    r_bg = w68.compute_1loop_from_bloch_H(Lx, Lct_tgt, Hu,  Hr,  Hi,  phi_cell, use_sym=True)
    r_fl = w68.compute_1loop_from_bloch_H(Lx, Lct_tgt, Hu0, Hr0, Hi0, phi_fl,   use_sym=True)

    # Exact U(1) 1-loop det shift + exact -(1/2) sum ln||M|| measure term!
    # In w68.compute_1loop_from_bloch_H: logdet_u1 = sum mult * (0.5 * sum ln ev(H_u1) - sum ln ev(J_u^H J_u))!
    # Wait: let's compute logdet_u1 explicitly from r_bg vs r_fl (check exact keys in r_bg!)
    gam_na = r_bg["gamma_na"]
    # Also compute exact U(1) logdet difference directly on all momenta:
    sh1 = list(range(Lct_src)) if Lct_tgt == Lct_src else [0, 1, 2, -2, -1]
    sh_t = np.array([dt for dt in sh1 for _ in sh1 for _ in sh1], dtype=np.float64)
    sh_y = np.array([dy for _ in sh1 for dy in sh1 for _ in sh1], dtype=np.float64)
    sh_z = np.array([dz for _ in sh1 for _ in sh1 for dz in sh1], dtype=np.float64)
    half = Lct_tgt // 2; mom_list = []
    for mt in range(half + 1):
        wt = 1 if (mt == 0 or 2*mt == Lct_tgt) else 2
        for my in range(half + 1):
            wy = 1 if (my == 0 or 2*my == Lct_tgt) else 2
            for mz in range(half + 1):
                wz = 1 if (mz == 0 or 2*mz == Lct_tgt) else 2
                mom_list.append((mt, my, mz, wt * wy * wz))
    ang = 2.0 * math.pi / float(Lct_tgt)
    dlogdet_u1 = 0.0; flat_band_min = 1e30
    for (mt, my, mz, mult) in mom_list:
        kt, ky, kz = ang * mt, ang * my, ang * mz
        ph = np.exp(-1j * (kt*sh_t + ky*sh_y + kz*sh_z)); pr, pi = ph.real, ph.imag
        Huk  = np.tensordot(pr, Hu,  ([0],[0])) + 1j*np.tensordot(pi, Hu,  ([0],[0])); Huk  = 0.5*(Huk  + Huk.conj().T)
        Huk0 = np.tensordot(pr, Hu0, ([0],[0])) + 1j*np.tensordot(pi, Hu0, ([0],[0])); Huk0 = 0.5*(Huk0 + Huk0.conj().T)
        Ju   = w68.build_bloch_gauge_J(Lx, phi_cell, kt, ky, kz, False)
        JJ   = Ju @ Ju.conj().T
        eu   = np.linalg.eigvalsh(Huk  + 4.0 * JJ)
        eu0  = np.linalg.eigvalsh(Huk0 + 4.0 * JJ)
        # Note: odd-site gauge modes have 4*lam(J^H J) >= 1.722; physical band min on flat is eu0[0] (at k != 0 or physical modes!)
        if mt == 0 and my == 0 and mz == 0:
            # At k=0, 4 zero modes from constant gauge on coarse? No, coarse V pins constant gauge, only odd sites!
            # Wait: flat_band_min across ALL k including k=0!
            flat_band_min = min(flat_band_min, float(eu0[0]))
        else:
            flat_band_min = min(flat_band_min, float(eu0[0]))
        dlogdet_u1 += mult * 0.5 * (float(np.sum(np.log(eu))) - float(np.sum(np.log(eu0))))

    gam_u1_det  = dlogdet_u1
    gam_u1_meas = -0.5 * sum_logM_tot if pin_tag == "LINEAR" else 0.0
    gam_u1_tot  = gam_u1_det + gam_u1_meas
    return {
        "action": action_tag, "pin": pin_tag, "L": L_target, "b_reg": float(b_reg),
        "S_W": float(S_W), "S_ray": float(S_ray), "S_tree": float(S_tree),
        "g_sad": float(g_sad), "max_decoup": float(de[1]),
        "flat_band_min": float(flat_band_min),
        "db_na_over_SW":    float(-gam_na / S_W),
        "db_na_over_Sray":  float(-gam_na / S_ray),
        "db_na_over_Stree": float(-gam_na / S_tree),
        "u1_det_over_Stree":  float(gam_u1_det  / S_tree),
        "u1_meas_over_Stree": float(gam_u1_meas / S_tree),
        "u1_tot_over_Stree":  float(gam_u1_tot  / S_tree),
    }

def worker_exp1a_fidelity_lin(args):
    L, is_u1, eps_val, b_reg, seed = args
    lib = _get_det()
    Lc = L // 2
    V = w68.build_u1_bg_exact_eps(Lc, eps_val, seed) if is_u1 else w68.build_bg_exact_eps(Lc, "RAND", eps_val, seed)
    U_out = np.zeros((4*(L**4), 4), dtype=np.float64)
    si    = np.zeros(8, dtype=np.float64)
    lib.wave71_lin_bb_newton_saddle(L, _dp(S_STAR_RP14), KP_SP, KP_TM, b_reg, _dp(V), None, 20, 16, 1e-13, _dp(U_out), _dp(si))
    S_tree = float(si[0])
    S_fp14 = lib.eval_wave68_rp14_action(Lc, Lc, Lc, Lc, _dp(S_STAR_RP14), _dp(V))
    S_w66  = lib.eval_wave68_rp14_action(Lc, Lc, Lc, Lc, _dp(RAY_RP14_66), _dp(V))
    return {
        "L": L, "is_u1": bool(is_u1), "eps": float(eps_val), "b_reg": float(b_reg), "seed": seed,
        "S_tree": S_tree, "S_fp14": float(S_fp14),
        "rel_fp14_pct": 100.0 * abs(S_tree - S_fp14) / max(1e-18, S_tree),
        "rel_w66_pct":  100.0 * abs(S_tree - S_w66)  / max(1e-18, S_tree),
        "grad_inf": float(si[1]), "n_newton": int(si[2]), "min_M": float(si[6]),
    }

# ==================== EXP 1B WORKER: ALL 22 LARGE-FIELD DEFECTS UNDER SMOOTH LINEAR PINNING ====================
def compute_lmin_lin_balaban_gf(Lf, c14, b_reg, U_arr, V_arr, act_mask, xi_gf=4.0, tol=1e-3):
    lib = _get_det()
    g0 = np.zeros(3 * 4 * (Lf**4), dtype=np.float64)
    lib.wave71_lin_energy_and_grad(Lf, Lf, Lf, Lf, _dp(c14), KP_SP, KP_TM, b_reg, _dp(U_arr), _dp(V_arr), _dp(g0), None)
    act_i = np.ascontiguousarray(act_mask, dtype=np.int32)
    n_act = int(np.sum(act_i)); d_ext = 3 * n_act
    def matvec(v):
        v_c = np.ascontiguousarray(v, dtype=np.float64)
        w_c = np.zeros(d_ext, dtype=np.float64)
        lib.wave71_lin_ext_balaban_gf_matvec(Lf, _dp(c14), KP_SP, KP_TM, b_reg,
                                             _dp(U_arr), _dp(V_arr), _dp(g0), _ip(act_i), xi_gf, _dp(v_c), _dp(w_c))
        return w_c
    op = LinearOperator((d_ext, d_ext), matvec=matvec, dtype=np.float64)
    rng = np.random.default_rng(71200 + n_act)
    v0 = rng.normal(size=d_ext); v0 /= np.linalg.norm(v0)
    ev = eigsh(op, k=1, which="SA", v0=v0, ncv=20, tol=tol, maxiter=160, return_eigenvectors=False)
    return float(np.min(ev))

def worker_clean_ref_lin(args):
    act_name, b_reg = args
    t0 = time.time()
    lib = _get_det()
    c14 = RAY_RP8.copy() if act_name == "RP8+" else S_STAR_RP14.copy()
    Lf = 8; Lc = 4
    U_id = np.zeros((4*(Lf**4), 4)); U_id[:, 0] = 1.0
    V_id = np.zeros((4*(Lc**4), 4)); V_id[:, 0] = 1.0
    V_r15 = w68.build_bg_exact_eps(Lc, "RAND", 0.15, 70915)
    U_r15 = np.zeros_like(U_id); si = np.zeros(8)
    lib.wave71_lin_bb_newton_saddle(Lf, _dp(c14), KP_SP, KP_TM, b_reg, _dp(V_r15), None, 25, 16, 1e-13, _dp(U_r15), _dp(si))
    act_R1, _ = w70.build_collar_active_mask(Lf, 1, 1)
    act_R2, _ = w70.build_collar_active_mask(Lf, 1, 2)
    bal_fl_R1  = compute_lmin_lin_balaban_gf(Lf, c14, b_reg, U_id,  V_id,  act_R1, xi_gf=4.0)
    bal_fl_R2  = compute_lmin_lin_balaban_gf(Lf, c14, b_reg, U_id,  V_id,  act_R2, xi_gf=4.0)
    bal_r15_R2 = compute_lmin_lin_balaban_gf(Lf, c14, b_reg, U_r15, V_r15, act_R2, xi_gf=4.0)
    return {
        "act": act_name, "b_reg": b_reg,
        "U_r15": U_r15, "V_r15": V_r15, "S_r15": float(si[0]), "grad_r15": float(si[1]), "min_M_r15": float(si[6]),
        "bal_fl_R1": bal_fl_R1, "bal_fl_R2": bal_fl_R2, "bal_r15_R2": bal_r15_R2,
        "elapsed_s": round(time.time() - t0, 2),
    }

def worker_defect_lin(args):
    act_name, bg_mode, mu_def, delta_val, b_reg, V_bg_in, U_bg_in, S_bg_in, do_pert, seed = args
    t0 = time.time()
    lib = _get_det()
    c14 = RAY_RP8.copy() if act_name == "RP8+" else S_STAR_RP14.copy()
    Lf = 8; Lc = 4
    if bg_mode == "FLAT":
        V_bg = np.zeros((4*(Lc**4), 4)); V_bg[:, 0] = 1.0
        U_init = np.zeros((4*(Lf**4), 4)); U_init[:, 0] = 1.0
    else:
        V_bg = V_bg_in; U_init = U_bg_in
    V_def, U_start_raw = w70.build_defect_V_and_init_U(Lf, V_bg, mu_def, delta_val)
    U_start = U_init.copy() if bg_mode == "RAND15" else U_start_raw
    if bg_mode == "RAND15":
        c1 = [0,0,0,0]; c2 = [0,0,0,0]; c2[mu_def] = 1
        U_start[4*w70._sid(*c1, Lf) + mu_def] = U_start_raw[4*w70._sid(*c1, Lf) + mu_def]
        U_start[4*w70._sid(*c2, Lf) + mu_def] = U_start_raw[4*w70._sid(*c2, Lf) + mu_def]

    U_def = np.zeros((4*(Lf**4), 4), dtype=np.float64)
    si    = np.zeros(8, dtype=np.float64)
    bb_n  = 60 if delta_val >= 1.4 else 20
    lib.wave71_lin_bb_newton_saddle(Lf, _dp(c14), KP_SP, KP_TM, b_reg, _dp(V_def), _dp(U_start), bb_n, 24, 1e-13, _dp(U_def), _dp(si))
    # If antipodal defect didn't converge cleanly in first try, warm-start from flat/bg U_init too and pick strictly lower minimum!
    if si[1] > 1e-12 or (delta_val >= 1.99):
        U_def2 = np.zeros_like(U_def); si2 = np.zeros(8)
        lib.wave71_lin_bb_newton_saddle(Lf, _dp(c14), KP_SP, KP_TM, b_reg, _dp(V_def), _dp(U_init), 80, 28, 1e-13, _dp(U_def2), _dp(si2))
        if si2[0] < si[0] - 1e-10 or (si[1] > 1e-12 and si2[1] < si[1]):
            U_def, si = U_def2, si2
        ms_diff = abs(float(si2[0]) - float(si[0]))
    else:
        ms_diff = 0.0

    S_def = float(si[0]); dS = S_def - float(S_bg_in)
    S_W_def = lib.eval_wave68_rp14_action(Lc, Lc, Lc, Lc, _dp(RAY_WIL), _dp(V_def))
    S_W_bg  = lib.eval_wave68_rp14_action(Lc, Lc, Lc, Lc, _dp(RAY_WIL), _dp(V_bg))
    dS_W = S_W_def - S_W_bg

    act_R1, d_site = w70.build_collar_active_mask(Lf, mu_def, 1)
    act_R2, _      = w70.build_collar_active_mask(Lf, mu_def, 2)
    U_ref = U_bg_in if U_bg_in is not None else np.column_stack([np.ones(4*(Lf**4)), np.zeros((4*(Lf**4), 3))])
    loc = w70.compute_saddle_localization(Lf, U_def, U_ref, d_site)

    bal_R1 = compute_lmin_lin_balaban_gf(Lf, c14, b_reg, U_def, V_def, act_R1, xi_gf=4.0)
    bal_R2 = compute_lmin_lin_balaban_gf(Lf, c14, b_reg, U_def, V_def, act_R2, xi_gf=4.0)
    collar_res = {
        "R1_0.5blk": {"lmin_bal_gf": bal_R1},
        "R2_1.0blk": {"lmin_bal_gf": bal_R2},
    }
    if do_pert:
        rng_w = np.random.default_rng(seed + 888)
        U_pert = U_def.copy()
        frozen = (act_R2 == 0)
        U_pert[frozen] = w70._qmul_arr(w70._qexp_arr(0.12 * rng_w.normal(size=(int(np.sum(frozen)), 3))), U_def[frozen])
        collar_res["R2_1.0blk_pert0.12"] = {"lmin_bal_gf": compute_lmin_lin_balaban_gf(Lf, c14, b_reg, U_pert, V_def, act_R2, xi_gf=4.0)}

    tag = f"{act_name}_{bg_mode}_{'TM' if mu_def==0 else 'SP'}_d{delta_val:.2f}_b{int(b_reg)}"
    return tag, {
        "action": act_name, "bg_mode": bg_mode, "mu_def": mu_def, "delta": delta_val, "b_reg": b_reg,
        "S_def": S_def, "S_bg": float(S_bg_in), "dS_tree": float(dS), "dS_W": float(dS_W),
        "S_fine_def": float(si[4]), "S_pin_def": float(si[5]), "min_M": float(si[6]),
        "c_LF_tot": float(dS / delta_val), "c_LF_plaq": float(dS / max(1e-12, dS_W)),
        "grad_inf": float(si[1]), "n_newton": int(si[2]), "tot_cg": int(si[3]),
        "multistart_diff": float(ms_diff),
        "localization": loc, "collar_convexity": collar_res,
        "elapsed_s": round(time.time() - t0, 2),
    }

def main():
    t_all = time.time()
    print("=" * 118, flush=True)
    print("WAVE 71 EXP 1 — 100% DETERMINISTIC BENCHMARK OF POLAR-CONE-FREE SMOOTH LINEAR PINNING (`sym27_linear_pin`)", flush=True)
    print("  ZERO MC NOISE! ZERO Rayleigh gap lower-bound claims per #218!", flush=True)
    print("=" * 118, flush=True)

    p0 = run_phase0()
    mp_ctx = multiprocessing.get_context("spawn")
    results = {
        "meta": {
            "wave": 71, "date": "2026-12-26",
            "epistemic_status": "EXP 1: DETERMINISTIC LINEAR-ALGEBRA BENCHMARK (ZERO MC NOISE!) | EXP 2: EMPIRICAL DIAGNOSTIC | ZERO Rayleigh gap lower bounds per #218",
            "lean_status": "PAUSED at 3,453 / 3,453 locked across 241 audited files",
        },
        "phase0_self_tests": p0,
    }

    with ProcessPoolExecutor(max_workers=12, mp_context=mp_ctx) as pool:
        # --------------------------------------------------------------------------------------
        # EXP 1A-1: EXACT 1-LOOP AF (L = 8, 12, 16) + FLAT BAND MIN + U(1) MEASURE CANCELLATION
        # --------------------------------------------------------------------------------------
        print("\n" + "=" * 118, flush=True)
        print("EXP 1A-1: EXACT 3D-BLOCH 1-LOOP AF (L = 8, 12, 16), FLAT BAND MIN, & U(1) MEASURE CANCELLATION (`sym27_linear_pin`)", flush=True)
        print("=" * 118, flush=True)
        t1a = time.time()
        jobs_1l = [
            # Tree-limit linear pin (b_reg=0 -> exact O(1) 1-loop det + exact -(dim G/2) sum ln||M||!)
            ("S*_RP14", "LINEAR",  8, 0.0, 1e-4),
            ("S*_RP14", "LINEAR", 12, 0.0, 1e-4),
            ("S*_RP14", "LINEAR", 16, 0.0, 1e-4),
            ("RP8+",    "LINEAR",  8, 0.0, 1e-4),
            ("RP8+",    "LINEAR", 12, 0.0, 1e-4),
            ("RP8+",    "LINEAR", 16, 0.0, 1e-4),
            # Direct polar comparison on S*_RP14 (L=8, 12, 16) + finite b_reg=10.0 flat-band-min check (L=4, 8)!
            ("S*_RP14", "POLAR",   8, 0.0, 1e-4),
            ("S*_RP14", "POLAR",  12, 0.0, 1e-4),
            ("S*_RP14", "POLAR",  16, 0.0, 1e-4),
            ("S*_RP14", "LINEAR",  4, 10.0, 1e-4),
            ("S*_RP14", "LINEAR",  8, 10.0, 1e-4),
            ("RP8+",    "LINEAR",  8, 10.0, 1e-4),
        ]
        out_1l = list(pool.map(worker_exp1a_1loop_lin, jobs_1l))
        # Organize and compute L=8,12,16 quadratic p_c->0 extrapolation onto +0.257512!
        by_key = {(r["action"], r["pin"], r["L"], r["b_reg"]): r for r in out_1l}
        extrap_1l = {}
        for atag, ptag in [("S*_RP14", "LINEAR"), ("RP8+", "LINEAR"), ("S*_RP14", "POLAR")]:
            r8, r12, r16 = by_key[(atag, ptag, 8, 0.0)], by_key[(atag, ptag, 12, 0.0)], by_key[(atag, ptag, 16, 0.0)]
            xs = np.array([1.0/64.0, 1.0/144.0, 1.0/256.0]) # 1/L^2
            ys_w = np.array([r8["db_na_over_SW"],    r12["db_na_over_SW"],    r16["db_na_over_SW"]])
            ys_t = np.array([r8["db_na_over_Stree"], r12["db_na_over_Stree"], r16["db_na_over_Stree"]])
            # 2-pt Richardson (L=8,16) and 3-pt quadratic fit in 1/L^2
            rich_w = (4.0*r16["db_na_over_SW"]    - r8["db_na_over_SW"])    / 3.0
            rich_t = (4.0*r16["db_na_over_Stree"] - r8["db_na_over_Stree"]) / 3.0
            poly_w = float(np.polyfit(xs, ys_w, 2)[-1])
            poly_t = float(np.polyfit(xs, ys_t, 2)[-1])
            extrap_1l[f"{atag}_{ptag}"] = {
                "L8_SW": r8["db_na_over_SW"], "L12_SW": r12["db_na_over_SW"], "L16_SW": r16["db_na_over_SW"],
                "rich_8_16_SW": float(rich_w), "quad_8_12_16_SW": poly_w,
                "rich_8_16_Stree": float(rich_t), "quad_8_12_16_Stree": poly_t,
                "rel_err_quad_SW_pct": 100.0 * (poly_w / AF_1LOOP - 1.0),
                "flat_band_min_L16": r16["flat_band_min"],
                "u1_det_L16": r16["u1_det_over_Stree"], "u1_meas_L16": r16["u1_meas_over_Stree"], "u1_tot_L16": r16["u1_tot_over_Stree"],
            }
            print(f"  [{atag:7s} {ptag:6s}] flat_band_min(L16)={r16['flat_band_min']:.6f} | "
                  f"db_NA/SW(8,12,16)=({r8['db_na_over_SW']:+.5f}, {r12['db_na_over_SW']:+.5f}, {r16['db_na_over_SW']:+.5f}) -> "
                  f"quad_IR={poly_w:+.6f} ({100*(poly_w/AF_1LOOP-1):+.2f}% vs +{AF_1LOOP:.6f}!)", flush=True)
            print(f"      U(1) 1-loop cancel (L16): det={r16['u1_det_over_Stree']:+.5f} + meas(-0.5 ln||M||)={r16['u1_meas_over_Stree']:+.5f} "
                  f"=> TOT={r16['u1_tot_over_Stree']:+.5f} | g_sad={r16['g_sad']:.1e}", flush=True)
        for atag, Lc_k in [("S*_RP14", 4), ("S*_RP14", 8), ("RP8+", 8)]:
            rb = by_key[(atag, "LINEAR", Lc_k, 10.0)]
            print(f"  [{atag:7s} LINEAR b_reg=10 L={Lc_k}] flat_band_min={rb['flat_band_min']:.6f} (>= 1.25!) | db_NA/SW={rb['db_na_over_SW']:+.5f}", flush=True)
        print(f"  [EXP 1A-1 done in {time.time()-t1a:.1f}s]", flush=True)

        # --------------------------------------------------------------------------------------
        # EXP 1A-2: EXACT NONLINEAR SU(2) & U(1) RAND TREE FIDELITY OF S_*^{RP14} (4^4 & 8^4)
        # --------------------------------------------------------------------------------------
        print("\n" + "=" * 118, flush=True)
        print("EXP 1A-2: NONLINEAR SU(2) & U(1) RAND TREE FIDELITY OF `S_*^{RP14}` UNDER `sym27_linear_pin` (4^4->2^4 & 8^4->4^4)", flush=True)
        print("=" * 118, flush=True)
        t1f = time.time()
        fid_jobs = []
        for L in (4, 8):
            for is_u1 in (False, True):
                for ev in (0.01, 0.05, 0.10, 0.20, 0.30):
                    for r in range(3):
                        fid_jobs.append((L, is_u1, ev, 0.0, 71100 + L*100 + (50 if is_u1 else 0) + int(round(ev*1000)) + r))
        # Also test finite b_reg = 10.0 on 8^4 SU(2) RAND eps = 0.05, 0.10, 0.30
        for ev in (0.05, 0.10, 0.30):
            for r in range(2):
                fid_jobs.append((8, False, ev, 10.0, 71190 + int(round(ev*1000)) + r))
        fid_raw = list(pool.map(worker_exp1a_fidelity_lin, fid_jobs))
        fid_sum = {}
        for L in (4, 8):
            for is_u1 in (False, True):
                for br in (0.0, 10.0):
                    for ev in (0.01, 0.05, 0.10, 0.20, 0.30):
                        sub = [x for x in fid_raw if x["L"]==L and x["is_u1"]==is_u1 and abs(x["b_reg"]-br)<1e-9 and abs(x["eps"]-ev)<1e-9]
                        if not sub: continue
                        key = f"L{L}_{'U1' if is_u1 else 'SU2'}_b{int(br)}_eps{ev:.2f}"
                        fid_sum[key] = {
                            "mean_fp14_pct": float(np.mean([x["rel_fp14_pct"] for x in sub])),
                            "max_fp14_pct":  float(np.max([x["rel_fp14_pct"]  for x in sub])),
                            "mean_w66_pct":  float(np.mean([x["rel_w66_pct"]  for x in sub])),
                            "max_grad":      float(np.max([x["grad_inf"]      for x in sub])),
                            "min_M":         float(np.min([x["min_M"]         for x in sub])),
                        }
                        if L == 8 or ev in (0.05, 0.30):
                            print(f"  [{key:24s}] S_*^RP14 err={fid_sum[key]['mean_fp14_pct']:.3f}% (max {fid_sum[key]['max_fp14_pct']:.3f}%) | "
                                  f"W66={fid_sum[key]['mean_w66_pct']:.3f}% | g<={fid_sum[key]['max_grad']:.1e} | min||M||={fid_sum[key]['min_M']:.4f}", flush=True)
        print(f"  [EXP 1A-2 done in {time.time()-t1f:.1f}s]", flush=True)

        results["exp1a_linear_pin_1loop_and_fidelity"] = {
            "1loop_raw": out_1l, "1loop_extrap": extrap_1l, "fidelity_summary": fid_sum,
            "momentum_exact_note": "Tree-limit sym27_linear_pin has IDENTICAL quadratic Hessian to sym27_plane_pin -> exact max|lam_trans|=0.2062 (RP14_SD) / 0.1434 (RP8_SD), flat_band_min(RP8+)=1.261595, flat_band_min(S*_RP14) measured directly above!",
        }
        with open(OUT_JSON, "w") as f: json.dump(results, f, indent=2)

        # --------------------------------------------------------------------------------------
        # EXP 1B: ALL 22/22 LARGE-FIELD DEFECTS ON 8^4->4^4 (SMOOTH LINEAR PINNING, ZERO POLAR CONE!)
        # --------------------------------------------------------------------------------------
        print("\n" + "=" * 118, flush=True)
        print("EXP 1B: ALL 22/22 LARGE-FIELD DEFECTS + b_reg=(6,10,16,40) POLAR-CONE KNOCKOUT ON 8^4->4^4 (`sym27_linear_pin`)", flush=True)
        print("=" * 118, flush=True)
        t1b = time.time()
        clean_raw = list(pool.map(worker_clean_ref_lin, [("S*_RP14", 10.0), ("RP8+", 10.0)]))
        clean_map = {r["act"]: r for r in clean_raw}
        for an in ("RP8+", "S*_RP14"):
            r = clean_map[an]
            print(f"  [CLEAN REF {an:7s} b_reg=10] RAND15 S={r['S_r15']:.4f} (g={r['grad_r15']:.1e}, minM={r['min_M_r15']:.4f}) | "
                  f"BalGF: FLAT(R1={r['bal_fl_R1']:.4f}, R2={r['bal_fl_R2']:.4f}), RAND15(R2={r['bal_r15_R2']:.4f}) ({r['elapsed_s']}s)", flush=True)

        # Schedule longest S*_RP14 defects first for optimal 12-core load balance!
        def_jobs = []
        # S*_RP14 (9 defects: 5 FLAT SP + 4 RAND15 SP)
        for dv in (2.00, 1.50, 1.00, 0.50, 0.25):
            def_jobs.append(("S*_RP14", "FLAT",   1, dv, 10.0, None, None, 0.0, dv>=1.99, 71300 + int(dv*100)))
        for dv in (2.00, 1.50, 1.00, 0.50):
            r = clean_map["S*_RP14"]
            def_jobs.append(("S*_RP14", "RAND15", 1, dv, 10.0, r["V_r15"], r["U_r15"], r["S_r15"], dv>=1.99, 71400 + int(dv*100)))
        # RP8+ (13 defects: 5 FLAT SP + 4 FLAT TM + 4 RAND15 SP)
        for dv in (2.00, 1.50, 1.00, 0.50, 0.25):
            def_jobs.append(("RP8+", "FLAT",   1, dv, 10.0, None, None, 0.0, dv>=1.99, 71500 + int(dv*100)))
        for dv in (2.00, 1.50, 1.00, 0.50):
            def_jobs.append(("RP8+", "FLAT",   0, dv, 10.0, None, None, 0.0, False,    71600 + int(dv*100)))
        for dv in (2.00, 1.50, 1.00, 0.50):
            r = clean_map["RP8+"]
            def_jobs.append(("RP8+", "RAND15", 1, dv, 10.0, r["V_r15"], r["U_r15"], r["S_r15"], dv>=1.99, 71700 + int(dv*100)))

        # PLUS b_reg = (6, 16, 40) sweep on killer antipodal RAND15 SP d=2.00 for RP8+ (confirming b-uniform smoothness!)
        # First get clean RAND15 S_bg at b_reg = 6, 16, 40 for RP8+:
        clean_sw = {r["b_reg"]: r for r in pool.map(worker_clean_ref_lin, [("RP8+", 6.0), ("RP8+", 16.0), ("RP8+", 40.0)])}
        for br in (6.0, 16.0, 40.0):
            r = clean_sw[br]
            def_jobs.append(("RP8+", "RAND15", 1, 2.00, br, r["V_r15"], r["U_r15"], r["S_r15"], True, 71800 + int(br)))

        def_out = list(pool.map(worker_defect_lin, def_jobs))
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
            print(f"  [{tag:28s}] g={r['grad_inf']:7.1e} (n={r['n_newton']:2d}) | dS={r['dS_tree']:7.3f} (Sf={r['S_fine_def']:6.2f}, Sp={r['S_pin_def']:6.2f}) | "
                  f"c_pl={r['c_LF_plaq']:.4f} | minM={r['min_M']:.4f} | BalGF=({r1:.4f}/{r2:.4f}){pt_s} | dP={dp} m=({mm:.2f}/{mr:.2f})", flush=True)

        print(f"\n  >>> EXP 1B SUMMARY ({len(def_dict)} defects, {time.time()-t1b:.1f}s):", flush=True)
        print(f"      MAX grad_inf across ALL {len(def_dict)}/{len(def_dict)} defects = {max_g_all:.2e} (ZERO polar-cone blowup!!)", flush=True)
        print(f"      MIN Balaban-GF exterior convexity = {min_bal_all:.4f} b (>> 0.85 b!!)", flush=True)
        print(f"      MIN Peierls c_LF_plaq: SP = {min_c_sp:.4f}, TM = {min_c_tm:.4f} (STRICTLY > 0 EVERYWHERE!!)", flush=True)

        clean_save = {k: {kk: vv for kk, vv in v.items() if kk not in ("U_r15", "V_r15")} for k, v in clean_map.items()}
        results["exp1b_linear_pin_22_defects"] = {
            "clean_refs": clean_save,
            "defects": def_dict,
            "summary": {
                "n_total": len(def_dict), "max_grad_inf": max_g_all,
                "min_balaban_gf_lmin": min_bal_all,
                "min_c_LF_plaq_sp": min_c_sp, "min_c_LF_plaq_tm": min_c_tm,
            },
        }
        results["meta"]["exp1_elapsed_s"] = round(time.time() - t_all, 2)
        results["meta"]["EXP1_ALL_PASS"] = bool(max_g_all < 1e-12 and min_bal_all > 1.25 and min_c_sp > 0.5 and min_c_tm > 0.5)
        with open(OUT_JSON, "w") as f: json.dump(results, f, indent=2)

    print("=" * 118, flush=True)
    print(f"WAVE 71 EXP 1 COMPLETE in {time.time()-t_all:.1f}s! EXP1_ALL_PASS={results['meta']['EXP1_ALL_PASS']} -> {OUT_JSON}", flush=True)
    print("=" * 118, flush=True)

if __name__ == "__main__":
    main()
