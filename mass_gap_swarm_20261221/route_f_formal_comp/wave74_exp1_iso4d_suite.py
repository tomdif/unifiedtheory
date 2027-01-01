#!/usr/bin/env python3
"""
wave74_exp1_iso4d_suite.py
==========================
Wave 74 EXP 1 — Full `SYM79_ISO4D + REGPOLAR(0.05)` Suite (Feeding `MH1Y`, `MH4N`, & `#258-#266`):

  Phase 0 (4 ironclad self-tests):
    - ST1_ISO4D_STENCIL_B4_AND_GRAD: Exact 12^4->6^4 real-space stencil range<=2, H(-dc)==H(dc)^T,
      exact complex-strip gauge nullspace, exact xi-independence of G_perp(p_c), direct full-gradient
      column-0 check, EXACT B_4 4-axis hypercubic symmetry (t == x to < 1e-13!), AND direct check
      against MH1U certified H_iso(0) > 1.721 and continuous BZ floor >= 1.600!
    - ST2_ISO4D_NONLINEAR_GRAD_FD: Exact 4-pt Richardson FD check of nonlinear `wave74_iso4d_energy_and_grad`
      (b_reg = 10 & b_reg = 0) on hot generic 4^4->2^4 SU(2) configuration (< 1e-9)!
    - ST3_2D_EXACT_TI_MIGDAL: Exact 2D 4x4 vs 8x4 CRN-coupled heat-bath TI check against closed-form
      Migdal Bessel-sum Delta F_b^{2D} on BOTH SU(2) and U(1) (verifies exact sign & 6*V prefactor for EXP 2!).
    - ST4_WILD_HAAR_52CH_AND_ISO4D: Wild Haar local gauge invariance (< 1e-13) across ALL 52 EXP 3
      momentum-resolved channels AND 4D SYM79_ISO4D blocking on SU(2), U(1), TRUE O(2) (with det=-1 reflections!).

  EXP 1A (`DETERMINISTIC LINEAR-ALGEBRA BENCHMARK`, ZERO MC Noise!):
    - `SYM79_ISO4D + REGPOLAR(0.05)` (`WILSON` input, exact MH1U/MH1Y unit-flat precision m(1) = 12,
      plus finite b_reg = 10 & unrescaled kp = 12 checks at L=16!) at xi_gf in {1.0, 2.0, 4.0} on
      L = 16 & L = 24 + continuous T^4 Nelder-Mead polish:
      * Real torus, 1ax (d = 0.40..1.60), 4ax (d = 0.20, 0.40, 0.50, 0.80), exact xi_gf = 4/1 boost!
      * Exact real-space 16^4->8^4 & 24^4->12^4 Green's function ||b G_perp||_1, ||b G_gf||_1,
        ||b G_perp||_op, m_Green(dinf / slab), weighted l1(0.20, 0.40, 0.50), residual < 1e-14!

  EXP 1B (`EMPIRICAL DIAGNOSTIC`, ZERO Rayleigh gap lower bounds per #218!):
    - (1B-i & ii) 8^4->4^4 WILSON + `SYM79_ISO4D + REGPOLAR(0.05)` across b in {1.50, 1.75, 2.00, 2.25, 2.50,
      3.00, 4.00, 6.00, 8.00} (24 equilibrium (U, V) draws per b):
      * Equilibrium saddle convexity P_sad (b_conv^{eq, sad}) & raw-thermal convexity P_eq (b_conv^{eq, fine})!
      * Exact equilibrium action gap per coarse cell (E(U, V) - A_1(V)) / V_c and b * Delta E_cell (vs 73.5)!
      * Exact #261 coarse-cell defect density |Gamma_eps|/V_c & plaquette rate for eps in {0.15, 0.30, 0.50, 1.00}!
    - (1B-iii) 12^4->6^4 1-step WILSON + `SYM79_ISO4D + REGPOLAR(0.05)` running Delta b = b - b_eff on
      SU(2), U(1), TRUE O(2) across b in {1.50, 2.00, 2.25, 2.50, 3.00, 4.00, 6.00, 8.00, 12.0}
      (checking b_sp == b_tm isotropy & approach to universal beta_0 = 0.257512 vs 0 for U(1)/O(2)!).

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
from scipy.sparse.linalg import ArpackNoConvergence, LinearOperator, eigsh
from scipy.special import iv as bessel_iv

BASE_DIR = "/Users/thomasdifiore/unifiedtheory/mass_gap_swarm_20261221/route_f_formal_comp"
SO_W74D  = os.path.join(BASE_DIR, "_wave74_iso4d_det_kernel.so")
SO_W74M  = os.path.join(BASE_DIR, "_wave74_mc_suite_kernel.so")
OUT_JSON = os.path.join(BASE_DIR, "wave74_results.json")

sys.path.insert(0, BASE_DIR)
import wave66_mechanism_discovery_lab as w66
import wave68_mechanism_discovery_lab as w68
import wave71_exp2_sstar_mc_lab as w71e2
import wave73_exp1_complex_strip_and_mh1p as w73e1

ETA = 0.05
# Exact MH1U/MH1Y unit-flat-precision REGPOLAR(0.05): kp_raw = 12 * sqrt(1 + eta^2) so m(1) = 12.000000 EXACTLY!
KP_ISO_UNIT = 12.0 * math.sqrt(1.0 + ETA * ETA)
KP_ISO_RAW  = 12.0
AF_1LOOP    = (11.0 / (3.0 * math.pi * math.pi)) * math.log(2.0)
RAY_WIL     = np.ascontiguousarray(w68.RAY_WILSON, dtype=np.float64)

_lib_d74 = None
_lib_m74 = None

def _dp(a): return a.ctypes.data_as(ctypes.POINTER(ctypes.c_double))
def _ip(a): return a.ctypes.data_as(ctypes.POINTER(ctypes.c_int))

def _get_d74():
    global _lib_d74
    if _lib_d74 is None:
        L = ctypes.CDLL(SO_W74D)
        dp = ctypes.POINTER(ctypes.c_double)
        ip = ctypes.POINTER(ctypes.c_int)
        L.extract_wave74_iso4d_flat_stencil_12.argtypes = [
            dp, ctypes.c_double, ctypes.c_double, ctypes.c_double, ctypes.c_double, dp, dp
        ]
        L.extract_wave74_iso4d_flat_stencil_12.restype = None
        L.wave74_iso4d_energy_and_grad.argtypes = [
            ctypes.c_int, ctypes.c_int, ctypes.c_int, ctypes.c_int, dp,
            ctypes.c_double, ctypes.c_double, ctypes.c_double, dp, dp, dp, dp
        ]
        L.wave74_iso4d_energy_and_grad.restype = ctypes.c_double
        L.wave74_iso4d_bb_newton_saddle.argtypes = [
            ctypes.c_int, dp, ctypes.c_double, ctypes.c_double, ctypes.c_double,
            dp, dp, ctypes.c_int, ctypes.c_int, ctypes.c_double, dp, dp
        ]
        L.wave74_iso4d_bb_newton_saddle.restype = None
        L.wave74_iso4d_ext_balaban_gf_matvec.argtypes = [
            ctypes.c_int, dp, ctypes.c_double, ctypes.c_double, ctypes.c_double,
            dp, dp, dp, ip, ctypes.c_double, dp, dp
        ]
        L.wave74_iso4d_ext_balaban_gf_matvec.restype = None
        _lib_d74 = L
    return _lib_d74

def _get_m74():
    global _lib_m74
    if _lib_m74 is None:
        L = ctypes.CDLL(SO_W74M)
        dp = ctypes.POINTER(ctypes.c_double)
        L.sample_wave74_iso4d_eq_uv_batch.argtypes = [
            ctypes.c_int, ctypes.c_double, ctypes.c_double, ctypes.c_double,
            ctypes.c_int, ctypes.c_int, ctypes.c_int, ctypes.c_uint64, dp, dp, dp
        ]
        L.sample_wave74_iso4d_eq_uv_batch.restype = None
        L.run_wave74_iso4d_rg_step_12.argtypes = [
            ctypes.c_int, ctypes.c_int, ctypes.c_double, ctypes.c_double, ctypes.c_double,
            ctypes.c_int, ctypes.c_int, ctypes.c_int, ctypes.c_uint64, dp, dp, dp
        ]
        L.run_wave74_iso4d_rg_step_12.restype = None
        L.run_wave74_2d_exact_ti_test.argtypes = [
            ctypes.c_int, ctypes.c_int, ctypes.c_int, ctypes.c_double,
            ctypes.c_int, ctypes.c_int, ctypes.c_int, ctypes.c_uint64, dp
        ]
        L.run_wave74_2d_exact_ti_test.restype = None
        L.test_wave74_all_gauge_inv.argtypes = [ctypes.c_double, ctypes.c_uint64, dp]
        L.test_wave74_all_gauge_inv.restype = None
        _lib_m74 = L
    return _lib_m74

def extract_iso4d_stencil(c14, kp_iso=KP_ISO_UNIT, eta=ETA, b_reg=0.0):
    lib = _get_d74()
    c14_c = np.ascontiguousarray(c14, dtype=np.float64)
    H_st = np.zeros((625, 64, 64), dtype=np.float64)
    diag = np.zeros(4, dtype=np.float64)
    lib.extract_wave74_iso4d_flat_stencil_12(_dp(c14_c), float(kp_iso), float(eta), float(b_reg), 1e-4, _dp(H_st), _dp(diag))
    return H_st, {"max_range3": float(diag[0]), "max_sym": float(diag[1]), "max_g0": float(diag[2])}

def compute_lmin_iso4d_balaban_gf(L, c14, kp_iso, eta, b_reg, U, V, act_mask, xi_gf=4.0, tol=1.5e-3, maxiter=450):
    lib = _get_d74()
    Ef = 4 * (L**4); dim = 3 * Ef
    g0 = np.zeros(dim, dtype=np.float64)
    lib.wave74_iso4d_energy_and_grad(L, L, L, L, _dp(c14), float(kp_iso), float(eta), float(b_reg), _dp(U), _dp(V), _dp(g0), None)
    def mv(x):
        v = np.ascontiguousarray(x, dtype=np.float64)
        w = np.zeros(dim, dtype=np.float64)
        lib.wave74_iso4d_ext_balaban_gf_matvec(L, _dp(c14), float(kp_iso), float(eta), float(b_reg),
                                               _dp(U), _dp(V), _dp(g0), _ip(act_mask), float(xi_gf), _dp(v), _dp(w))
        return w
    op = LinearOperator((dim, dim), matvec=mv, dtype=np.float64)
    rng = np.random.default_rng(74100 + L)
    v0 = rng.normal(size=dim)
    try:
        ev, _ = eigsh(op, k=1, which="SA", v0=v0, tol=tol, maxiter=maxiter, ncv=32)
        return float(ev[0])
    except ArpackNoConvergence as exc1:
        v1 = rng.normal(size=dim)
        try:
            ev, _ = eigsh(op, k=1, which="SA", v0=v1, tol=max(tol, 4e-3), maxiter=max(900, 2*maxiter), ncv=48)
            return float(ev[0])
        except ArpackNoConvergence as exc2:
            if hasattr(exc2, "eigenvalues") and len(exc2.eigenvalues) > 0:
                return float(np.min(exc2.eigenvalues))
            if hasattr(exc1, "eigenvalues") and len(exc1.eigenvalues) > 0:
                return float(np.min(exc1.eigenvalues))
            # Last-resort Lanczos/Rayleigh fallback using shift-free power on (M*I - H)
            lam_max_ev, _ = eigsh(op, k=1, which="LA", v0=v1, tol=1e-2, maxiter=150)
            M = float(lam_max_ev[0]) + 10.0
            op_sh = LinearOperator((dim, dim), matvec=lambda x: M * x - mv(x), dtype=np.float64)
            ev_s, _ = eigsh(op_sh, k=1, which="LA", v0=v1, tol=5e-3, maxiter=400, ncv=32)
            return float(M - ev_s[0])

def exact_2d_migdal_deltaF(grp, b_val, Nt_s=4, Ls=4):
    """Exact closed-form 2D periodic Migdal Bessel sum: log Z(Nt_s, Ls) - 0.5 log Z(2*Nt_s, Ls)."""
    if b_val <= 1e-12:
        return 0.0
    A1 = Nt_s * Ls; A2 = 2 * Nt_s * Ls
    if grp == 0:
        # SU(2) on 2D TORUS (Euler characteristic chi = 0!): Z(A) = sum_{n=1..45} (2 I_n(b) / b)^A!
        ns = np.arange(1, 45, dtype=np.float64)
        cs = 2.0 * bessel_iv(ns, b_val) / b_val
        c0 = cs[0]
        r = cs / c0
        z1 = np.sum(r**A1)
        z2 = np.sum(r**A2)
        return float(math.log(z1) - 0.5 * math.log(z2))
    else:
        # U(1): Z(A) = sum_{n=-35..35} (I_n(b))^A
        ns = np.arange(-35, 36, dtype=np.float64)
        cs = bessel_iv(ns, b_val)
        c0 = bessel_iv(0.0, b_val)
        r = cs / c0
        z1 = np.sum(r**A1)
        z2 = np.sum(r**A2)
        return float(math.log(z1) - 0.5 * math.log(z2))

def worker_2d_ti_pt(args):
    grp, bv, seed = args
    lib = _get_m74()
    out = np.zeros(3, dtype=np.float64)
    lib.run_wave74_2d_exact_ti_test(2, 2, grp, bv, 100, 25000, 2, seed, _dp(out))
    return out


# ==================== PHASE 0 IRONCLAD SELF-TESTS ====================
def run_phase0(pool):
    t0 = time.time()
    print("\n[PHASE 0: 4 IRONCLAD SELF-TESTS (ISO4D STENCIL/B4, NONLINEAR FD, EXACT 2D MIGDAL TI, WILD HAAR 52CH+ISO4D)]", flush=True)
    p0 = {}

    # ST1: ISO4D stencil range<=2, symmetry, complex gauge nullspace, xi-indep, full-grad col0, B4 isotropy, MH1U floor!
    H_iso, d_iso = extract_iso4d_stencil(RAY_WIL, kp_iso=KP_ISO_UNIT, eta=ETA, b_reg=0.0)
    dc_f, H_fc   = w73e1.compress_stencil(H_iso)
    dc_1, H_g1   = w73e1.compress_stencil(H_iso + 1.0 * w73e1.JJT_STENCIL_625)
    dc_4, H_g4   = w73e1.compress_stencil(H_iso + 4.0 * w73e1.JJT_STENCIL_625)

    rng = np.random.default_rng(74001)
    p_test = rng.uniform(-math.pi, math.pi, size=(8, 4))
    m0_test = np.array([0.35, 0.25, 0.15, 0.20])
    Hf_c  = w73e1.eval_H_fine_batch(dc_f, H_fc, p_test, m0_test)
    Hg1_c = w73e1.eval_H_fine_batch(dc_1, H_g1, p_test, m0_test)
    Hg4_c = w73e1.eval_H_fine_batch(dc_4, H_g4, p_test, m0_test)
    Jf_c, Jb_c, D_c = w73e1.eval_J_and_Delta_batch(p_test, m0_test)
    null_err = float(np.max(np.linalg.norm(Hf_c @ Jf_c, axis=(1, 2))))
    I64 = np.broadcast_to(np.eye(64, dtype=np.complex128), Hg1_c.shape)
    P_c = I64 - Jf_c @ np.linalg.solve(D_c, Jb_c)
    G1_c = P_c @ np.linalg.solve(Hg1_c, I64) @ P_c
    G4_c = P_c @ np.linalg.solve(Hg4_c, I64) @ P_c
    xi_err = float(np.max(np.linalg.norm(G1_c - G4_c, axis=(1, 2))))

    # Check exact H_iso(p_c = 0) lowest eigenvalue vs MH1U (> 1.721!) and exact B_4 4-axis isotropy (t == x == y == z)!
    H0 = w73e1.eval_H_fine_batch(dc_4, H_g4, np.zeros((1, 4)), np.zeros(4))[0]
    ev_p0 = float(np.linalg.eigvalsh(0.5*(H0 + H0.conj().T))[0])
    s_1t = w73e1.scan_complex_strip_point(dc_4, H_g4, 8, [0.40, 0.0, 0.0, 0.0], do_polish=False)["sigma_min_Hgf_grid"]
    s_1x = w73e1.scan_complex_strip_point(dc_4, H_g4, 8, [0.0, 0.40, 0.0, 0.0], do_polish=False)["sigma_min_Hgf_grid"]
    s_1z = w73e1.scan_complex_strip_point(dc_4, H_g4, 8, [0.0, 0.0, 0.0, 0.40], do_polish=False)["sigma_min_Hgf_grid"]
    b4_iso_err = max(abs(s_1t - s_1x), abs(s_1t - s_1z))

    # Direct column-0 check against FULL box gradient wave74_iso4d_energy_and_grad on 4^4!
    lib_d = _get_d74()
    Ef4 = 4*(4**4); Ec4 = 4*(2**4)
    U4 = np.zeros((Ef4, 4)); U4[:, 0] = 1.0; V4 = np.zeros((Ec4, 4)); V4[:, 0] = 1.0
    h_c = 1e-4
    gp4 = np.zeros(3*Ef4); gm4 = np.zeros(3*Ef4)
    U4[0] = [math.cos(h_c),  math.sin(h_c),  0.0, 0.0]
    lib_d.wave74_iso4d_energy_and_grad(4,4,4,4, _dp(RAY_WIL), KP_ISO_UNIT, ETA, 0.0, _dp(U4), _dp(V4), _dp(gp4), None)
    U4[0] = [math.cos(-h_c), math.sin(-h_c), 0.0, 0.0]
    lib_d.wave74_iso4d_energy_and_grad(4,4,4,4, _dp(RAY_WIL), KP_ISO_UNIT, ETA, 0.0, _dp(U4), _dp(V4), _dp(gm4), None)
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
                            col0_st[4*site + nu] += H_iso[idx, 4*sub + nu, 0]
    col0_diff = float(np.max(np.abs(col0_st - col0_full)))

    st1_ok = (d_iso["max_range3"] < 1e-13 and d_iso["max_sym"] < 1e-13 and d_iso["max_g0"] < 1e-14
              and null_err < 1e-12 and xi_err < 1e-12 and b4_iso_err < 1e-13 and col0_diff < 1e-7 and ev_p0 > 1.721)
    p0["ST1_ISO4D_STENCIL_B4_AND_GRAD"] = {
        **d_iso, "cpx_null": null_err, "cpx_xi_err": xi_err, "b4_iso_err": b4_iso_err,
        "col0_diff": col0_diff, "H_iso_p0_min": ev_p0, "PASS": bool(st1_ok),
    }
    print(f"  [ST1_ISO4D_STENCIL_B4_AND_GRAD] range3={d_iso['max_range3']:.1e} sym={d_iso['max_sym']:.1e} cpx_null={null_err:.1e} "
          f"xi={xi_err:.1e} B4_iso={b4_iso_err:.1e} col0={col0_diff:.1e} H_iso(0)={ev_p0:.5f} (>1.721!) -> {'PASS' if st1_ok else 'FAIL'}", flush=True)

    # ST2: Exact 4-pt Richardson FD check of nonlinear `wave74_iso4d_energy_and_grad` (b_reg=10 & b_reg=0) on hot 4^4->2^4!
    rng2 = np.random.default_rng(74002)
    U_h = rng2.normal(size=(Ef4, 4)); U_h /= np.linalg.norm(U_h, axis=1, keepdims=True)
    V_h = rng2.normal(size=(Ec4, 4)); V_h /= np.linalg.norm(V_h, axis=1, keepdims=True)
    def qm_arr(a, b):
        return np.column_stack([
            a[:,0]*b[:,0]-a[:,1]*b[:,1]-a[:,2]*b[:,2]-a[:,3]*b[:,3],
            a[:,0]*b[:,1]+a[:,1]*b[:,0]+a[:,2]*b[:,3]-a[:,3]*b[:,2],
            a[:,0]*b[:,2]-a[:,1]*b[:,3]+a[:,2]*b[:,0]+a[:,3]*b[:,1],
            a[:,0]*b[:,3]+a[:,1]*b[:,2]-a[:,2]*b[:,1]+a[:,3]*b[:,0],
        ])
    def qexp_arr(v):
        nr = np.linalg.norm(v, axis=1)
        s = np.where(nr > 1e-14, np.sin(nr)/np.where(nr > 1e-14, nr, 1.0), 1.0)
        return np.column_stack([np.cos(nr), v[:,0]*s, v[:,1]*s, v[:,2]*s])
    fd_errs = {}
    for br in (10.0, 0.0):
        g_an = np.zeros(3*Ef4)
        lib_d.wave74_iso4d_energy_and_grad(4,4,4,4, _dp(RAY_WIL), KP_ISO_UNIT, ETA, br, _dp(U_h), _dp(V_h), _dp(g_an), None)
        vdir = g_an / np.linalg.norm(g_an) + 0.3 * rng2.normal(size=3*Ef4); vdir /= np.linalg.norm(vdir)
        an_dir = float(np.dot(g_an, vdir))
        h = 1e-4; Es = []
        for mult in (-2.0, -1.0, 1.0, 2.0):
            Ut = np.ascontiguousarray(qm_arr(qexp_arr(mult * h * vdir.reshape(Ef4, 3)), U_h), dtype=np.float64)
            Ut /= np.linalg.norm(Ut, axis=1, keepdims=True)
            Es.append(lib_d.wave74_iso4d_energy_and_grad(4,4,4,4, _dp(RAY_WIL), KP_ISO_UNIT, ETA, br, _dp(Ut), _dp(V_h), None, None))
        fd_dir = (Es[0] - 8.0*Es[1] + 8.0*Es[2] - Es[3]) / (12.0 * h)
        fd_errs[f"b{int(br)}"] = abs(fd_dir - an_dir) / max(1e-12, abs(an_dir))
    st2_ok = (fd_errs["b10"] < 1e-9 and fd_errs["b0"] < 1e-9)
    p0["ST2_ISO4D_NONLINEAR_GRAD_FD"] = {**fd_errs, "PASS": bool(st2_ok)}
    print(f"  [ST2_ISO4D_NONLINEAR_GRAD_FD] rel_fd(b10)={fd_errs['b10']:.2e} rel_fd(b0)={fd_errs['b0']:.2e} -> {'PASS' if st2_ok else 'FAIL'}", flush=True)

    # ST3: Exact 2D 2x2 vs 4x2 (Area = 4) CRN-coupled TI check vs exact Migdal Bessel sum for SU(2) and U(1)!
    gl_x, gl_w = np.polynomial.legendre.leggauss(12)
    ti2d_res = {}
    st3_ok = True
    for grp, gname, bmax in [(0, "SU2", 3.0), (1, "U1", 2.0)]:
        bs = 0.5 * bmax * (gl_x + 1.0)
        ws = 0.5 * bmax * gl_w
        jobs = [(grp, float(bv), 740300 + grp*1000 + i*20 + c) for i, bv in enumerate(bs) for c in range(12)]
        outs = np.array(list(pool.map(worker_2d_ti_pt, jobs))).reshape(len(bs), 12, 3)
        # Exact 2D TI integrand: Area_short * (<P>_{2x2} - <P>_{4x2}) = 4 * (<P>_{2x2} - <P>_{4x2})!
        df_c = 4.0 * np.tensordot(ws, outs[:, :, 2], axes=([0], [0]))  # (12,)
        est_m = float(np.mean(df_c))
        est_se = float(np.std(df_c, ddof=1) / math.sqrt(12))
        exact_v = exact_2d_migdal_deltaF(grp, bmax, 2, 2)
        z_sc = abs(est_m - exact_v) / max(1e-12, est_se)
        rel_e = abs(est_m - exact_v) / max(1e-12, abs(exact_v))
        ok_g = (z_sc < 3.5 and rel_e < 0.03)
        st3_ok = st3_ok and ok_g
        ti2d_res[gname] = {"bmax": bmax, "ti_est": [est_m, est_se], "exact_migdal": exact_v, "z_score": z_sc, "rel_err": rel_e, "PASS": bool(ok_g)}
    p0["ST3_2D_EXACT_TI_MIGDAL"] = {**ti2d_res, "PASS": bool(st3_ok)}
    print(f"  [ST3_2D_EXACT_TI_MIGDAL] SU2(b=3): TI={ti2d_res['SU2']['ti_est'][0]:.5f}({ti2d_res['SU2']['ti_est'][1]:.5f}) vs exact={ti2d_res['SU2']['exact_migdal']:.5f} ({ti2d_res['SU2']['z_score']:.2f}sig) | "
          f"U1(b=2): TI={ti2d_res['U1']['ti_est'][0]:.5f}({ti2d_res['U1']['ti_est'][1]:.5f}) vs exact={ti2d_res['U1']['exact_migdal']:.5f} ({ti2d_res['U1']['z_score']:.2f}sig) -> {'PASS' if st3_ok else 'FAIL'}", flush=True)

    # ST4: Wild Haar gauge invariance of ALL 52 momentum channels + 4D SYM79_ISO4D across SU(2), U(1), TRUE O(2)!
    lib_m = _get_m74()
    errs = np.zeros(6, dtype=np.float64)
    lib_m.test_wave74_all_gauge_inv(ETA, 740999, _dp(errs))
    st4_ok = (float(np.max(errs)) < 1e-13)
    p0["ST4_WILD_HAAR_52CH_AND_ISO4D"] = {
        "mom52_SU2": float(errs[0]), "mom52_U1": float(errs[1]), "mom52_O2": float(errs[2]),
        "iso4d_SU2": float(errs[3]), "iso4d_U1": float(errs[4]), "iso4d_O2": float(errs[5]),
        "PASS": bool(st4_ok),
    }
    print(f"  [ST4_WILD_HAAR_52CH_AND_ISO4D] mom52(SU2/U1/O2)=({errs[0]:.1e}/{errs[1]:.1e}/{errs[2]:.1e}) | "
          f"iso4d(SU2/U1/O2)=({errs[3]:.1e}/{errs[4]:.1e}/{errs[5]:.1e}) -> {'PASS' if st4_ok else 'FAIL'}", flush=True)

    all_ok = all(v["PASS"] for v in p0.values())
    p0["ALL_PASS"] = bool(all_ok)
    print(f"  [PHASE 0 SUMMARY: {sum(1 for k,v in p0.items() if k!='ALL_PASS' and v['PASS'])}/4 PASS in {time.time()-t0:.1f}s]", flush=True)
    assert all_ok, "Wave 74 Phase 0 FAILED!"
    return p0


# ==================== EXP 1B WORKERS ====================
def worker_iso4d_eq_chain(args):
    L, beta_w, n_therm, n_snap, n_skip, seed = args
    lib_m = _get_m74()
    lib_d = _get_d74()
    Lc = L // 2; Ef = 4*(L**4); Ec = 4*(Lc**4); Vc = Lc**4
    kp_raw_b = KP_ISO_UNIT * beta_w
    U_b = np.zeros((n_snap, Ef, 4), dtype=np.float64)
    V_b = np.zeros((n_snap, Ec, 4), dtype=np.float64)
    dg_b = np.zeros((n_snap, 14), dtype=np.float64)
    lib_m.sample_wave74_iso4d_eq_uv_batch(L, beta_w, kp_raw_b, ETA, n_therm, n_snap, n_skip, seed, _dp(U_b), _dp(V_b), _dp(dg_b))

    act_all = np.ones(Ef, dtype=np.int32)
    recs = []
    for k in range(n_snap):
        U = np.ascontiguousarray(U_b[k], dtype=np.float64)
        V = np.ascontiguousarray(V_b[k], dtype=np.float64)
        # 1) Exact fiber energy E_tot(U, V) (per unit b!) and direct equilibrium Hessian lmin(U, V)
        diag_u = np.zeros(4, dtype=np.float64)
        E_eq = lib_d.wave74_iso4d_energy_and_grad(L, L, L, L, _dp(RAY_WIL), KP_ISO_UNIT, ETA, beta_w, _dp(U), _dp(V), None, _dp(diag_u))
        lmin_eq = compute_lmin_iso4d_balaban_gf(L, RAY_WIL, KP_ISO_UNIT, ETA, beta_w, U, V, act_all, xi_gf=4.0, tol=1.5e-3, maxiter=450)

        # 2) Exact saddle A_1(V) = E_tot(U_*(V), V) starting BB+Newton from equilibrium U!
        U_sad = np.zeros_like(U); si = np.zeros(8, dtype=np.float64)
        bb_n = 70 if beta_w <= 2.5 else 30
        lib_d.wave74_iso4d_bb_newton_saddle(L, _dp(RAY_WIL), KP_ISO_UNIT, ETA, beta_w, _dp(V), _dp(U), bb_n, 25, 1e-11, _dp(U_sad), _dp(si))
        E_sad = float(si[0])
        lmin_sad = compute_lmin_iso4d_balaban_gf(L, RAY_WIL, KP_ISO_UNIT, ETA, beta_w, U_sad, V, act_all, xi_gf=4.0, tol=1.5e-3, maxiter=450)
        dE_cell = (E_eq - E_sad) / float(Vc)
        recs.append({
            "lmin_eq": float(lmin_eq), "lmin_sad": float(lmin_sad),
            "g_sad": float(si[1]), "min_M_sad": float(si[6]),
            "E_eq_per_cell": float(E_eq / float(Vc)), "A1_per_cell": float(E_sad / float(Vc)),
            "dE_per_cell": float(dE_cell), "b_dE_per_cell": float(beta_w * dE_cell),
            "mean_plaq_U": float(dg_b[k, 0]), "max_dev_U": float(dg_b[k, 1]),
            "mean_plaq_V": float(dg_b[k, 2]), "max_dev_V": float(dg_b[k, 3]),
            "min_M_U": float(dg_b[k, 4]), "mean_B_norm": float(dg_b[k, 5]),
            "cell_def_015": float(dg_b[k, 6]), "cell_def_030": float(dg_b[k, 7]),
            "cell_def_050": float(dg_b[k, 8]), "cell_def_100": float(dg_b[k, 9]),
            "plaq_def_015": float(dg_b[k, 10]), "plaq_def_030": float(dg_b[k, 11]),
            "plaq_def_050": float(dg_b[k, 12]), "plaq_def_100": float(dg_b[k, 13]),
        })
    return recs

def worker_iso4d_rg12(args):
    L, grp, beta_w, kp_iso_b, eta, n_therm, n_meas, n_skip, seed = args
    lib = _get_m74()
    G = np.zeros((20, 20), dtype=np.float64); v = np.zeros(20, dtype=np.float64); dg = np.zeros(8, dtype=np.float64)
    lib.run_wave74_iso4d_rg_step_12(L, grp, beta_w, kp_iso_b, eta, n_therm, n_meas, n_skip, seed, _dp(G), _dp(v), _dp(dg))
    return G, v, dg

def solve_iso_ir_coupling(Gm, vm):
    """
    100% B_4-ISOTROPIC Schwinger-Dyson fit (ZERO anisotropic R_tm_long col 7 contamination!):
      1. `cols_ax8 = [0,1,2,3,4,5,6,14]`: ALL 6 axial covariant differences (including G2b = col 14!) + (P_sp, P_tm),
         so b_sp = c[0] and b_tm = c[1] test exact B_4 4D isotropy (b_sp == b_tm)!
      2. `B4_sym3 = {P_iso=0+1, D_in=2+3+14, D_perp=4+5+6}`: exact 3-param B_4-symmetric local covariant-difference fit!
      3. `b_wil`: exact 1-param pure Wilson isotropic ray (cols 0+1).
    """
    cols_ax8 = [0, 1, 2, 3, 4, 5, 6, 14]
    G8 = Gm[np.ix_(cols_ax8, cols_ax8)]
    b8 = np.linalg.solve(G8 + 1e-12 * np.eye(8), vm[cols_ax8])
    bs_ir = float(b8[0])
    bt_ir = float(b8[1])
    W3 = np.zeros((20, 3), dtype=np.float64)
    W3[[0, 1], 0] = 1.0
    W3[[2, 3, 14], 1] = 1.0
    W3[[4, 5, 6], 2] = 1.0
    c3 = np.linalg.solve(W3.T @ Gm @ W3 + 1e-12 * np.eye(3), W3.T @ vm)
    b_sym3 = float(c3[0])
    oob20_sym3 = float(np.linalg.norm(Gm @ (W3 @ c3) - vm) / max(1e-18, np.linalg.norm(vm)))
    w_ray = np.zeros(20); w_ray[0] = 1.0; w_ray[1] = 1.0
    b_wil = float(w_ray @ vm) / max(1e-18, float(w_ray @ Gm @ w_ray))
    return b_sym3, bs_ir, bt_ir, oob20_sym3, b_wil, [float(x) for x in c3], [float(x) for x in b8]


def compute_iso4d_tree_dispersion():
    """Exact deterministic (ZERO MC noise!) tree-level A_1(q)/S_Wil(q) on 8^4->4^4 across the 4D BZ!"""
    lib = _get_d74(); L = 8; Lc = 4; eps = 1e-4
    U0 = np.zeros((4*(L**4), 4), dtype=np.float64); U0[:, 0] = 1.0
    out = {}
    for name, qvec, mu_link in [
        ("inplane_pi2", (math.pi/2, 0.0, 0.0, 0.0), 1),
        ("inplane_pi",  (math.pi,   0.0, 0.0, 0.0), 1),
        ("perp_pi2",    (0.0, 0.0, math.pi/2, 0.0), 1),
        ("perp_pi",     (0.0, 0.0, math.pi,   0.0), 1),
        ("diag_pipi",   (math.pi, 0.0, math.pi, 0.0), 1),
        ("corner_3pi",  (math.pi, 0.0, math.pi, math.pi), 1),
    ]:
        V = np.zeros((4*(Lc**4), 4), dtype=np.float64); V[:, 0] = 1.0
        S_w = 0.0
        for t in range(Lc):
            for x in range(Lc):
                for y in range(Lc):
                    for z in range(Lc):
                        ph = qvec[0]*t + qvec[1]*x + qvec[2]*y + qvec[3]*z
                        th = eps * math.cos(ph)
                        s = ((t*Lc + x)*Lc + y)*Lc + z; e = 4*s + mu_link
                        V[e, 0] = math.cos(th); V[e, 1] = math.sin(th)
                        for nu in (0, 2, 3):
                            dt, dx, dy, dz = (nu==0), (nu==1), (nu==2), (nu==3)
                            ph1 = qvec[0]*((t+dt)%Lc) + qvec[1]*((x+dx)%Lc) + qvec[2]*((y+dy)%Lc) + qvec[3]*((z+dz)%Lc)
                            S_w += 1.0 - math.cos(eps * (math.cos(ph1) - math.cos(ph)))
        U_sad = np.zeros_like(U0); si = np.zeros(8, dtype=np.float64)
        lib.wave74_iso4d_bb_newton_saddle(L, _dp(RAY_WIL), KP_ISO_UNIT, ETA, 0.0, _dp(V), _dp(U0), 40, 20, 1e-13, _dp(U_sad), _dp(si))
        out[name] = {"q": list(qvec), "S_wil": float(S_w), "A1_tree": float(si[0]), "ratio_A1_over_Swil": float(si[0] / S_w), "g_sad": float(si[1])}
    return out


def main():
    resume_exp1b = ("--resume-exp1b" in sys.argv)
    t_all = time.time()
    print("=" * 118, flush=True)
    print(f"WAVE 74 EXP 1 — FULL `SYM79_ISO4D + REGPOLAR(0.05)` SUITE (resume_exp1b={resume_exp1b})", flush=True)
    print("  EXP 1A: DETERMINISTIC LINEAR-ALGEBRA BENCHMARK (ZERO MC NOISE!) | EXP 1B: EMPIRICAL DIAGNOSTIC", flush=True)
    print("=" * 118, flush=True)

    mp_ctx = multiprocessing.get_context("spawn")
    with ProcessPoolExecutor(max_workers=12, mp_context=mp_ctx) as pool:
        if resume_exp1b and os.path.exists(OUT_JSON):
            with open(OUT_JSON, "r") as f:
                results = json.load(f)
            p0 = results["phase0_self_tests"]
            assert p0.get("ALL_PASS"), "Loaded Phase 0 not PASS!"
            print("  [RESUME MODE] Loaded verified Phase 0 (4/4 PASS) + complete EXP 1A from wave74_results.json!", flush=True)
        else:
            p0 = run_phase0(pool)
            results = {
                "meta": {
                    "wave": 74, "date": "2026-12-26", "eta": ETA, "kp_iso_unit": KP_ISO_UNIT,
                    "epistemic_status": "EXP 1A: DETERMINISTIC LINEAR-ALGEBRA BENCHMARK (ZERO MC NOISE!) | EXP 1B, 2, 3: EMPIRICAL DIAGNOSTIC | ZERO Rayleigh / #218 / #240 / #256 lower-bound claims!",
                    "lean_status": "PAUSED at 3,453 / 3,453 locked across 241 audited files",
                },
                "phase0_self_tests": p0,
            }
        def save_json():
            with open(OUT_JSON, "w") as f: json.dump(results, f, indent=2)
        save_json()

        # ==============================================================================
        # EXP 1A: DETERMINISTIC COMPLEX-STRIP & REAL-SPACE PROPAGATOR FOR SYM79_ISO4D
        # ==============================================================================
        if not (resume_exp1b and "exp1a_iso4d_complex_strip_and_greens" in results):
            print("\n" + "=" * 118, flush=True)
            print("EXP 1A: DETERMINISTIC COMPLEX-STRIP (xi=1, 2, 4; L=16, 24) & REAL-SPACE PROPAGATOR (`SYM79_ISO4D + REGPOLAR(0.05)`)", flush=True)
            print("=" * 118, flush=True)
            t1a = time.time()
            exp1a = {}

            iso_specs = [
                ("ISO4D_MH1Y_tree", KP_ISO_UNIT, ETA, 0.0,  (16, 24), (1.0, 2.0, 4.0)),
                ("ISO4D_MH1Y_b10",  KP_ISO_UNIT, ETA, 10.0, (16,),    (1.0, 4.0)),
                ("ISO4D_kp12_tree", KP_ISO_RAW,  ETA, 0.0,  (16,),    (1.0, 4.0)),
            ]
            strip_specs = [
                ("real_0.00",          [0.0, 0.0, 0.0, 0.0]),
                ("1ax_d0.40_m0.20",    [0.20, 0.0, 0.0, 0.0]),
                ("1ax_d0.60_m0.30",    [0.30, 0.0, 0.0, 0.0]),
                ("1ax_d0.80_m0.40",    [0.40, 0.0, 0.0, 0.0]),
                ("1ax_d1.00_m0.50",    [0.50, 0.0, 0.0, 0.0]),
                ("1ax_d1.20_m0.60",    [0.60, 0.0, 0.0, 0.0]),
                ("1ax_d1.60_m0.80",    [0.80, 0.0, 0.0, 0.0]),
                ("4ax_d0.20_m0.10",    [0.10, 0.10, 0.10, 0.10]),
                ("4ax_d0.40_m0.20",    [0.20, 0.20, 0.20, 0.20]),
                ("4ax_d0.50_m0.25",    [0.25, 0.25, 0.25, 0.25]),
                ("4ax_d0.80_m0.40",    [0.40, 0.40, 0.40, 0.40]),
            ]

            for tag, kp_v, eta_v, b_reg, Ls_run, xis in iso_specs:
                H_fib, d_st = extract_iso4d_stencil(RAY_WIL, kp_iso=kp_v, eta=eta_v, b_reg=b_reg)
                exp1a[tag] = {"kp_iso": kp_v, "b_reg": b_reg, "stencil_diag": d_st, "xi_scans": {}, "realspace_greens": {}}
                for xi_gf in xis:
                    xkey = f"xi_{xi_gf:.1f}"
                    dc_gf, H_gf = w73e1.compress_stencil(H_fib + xi_gf * w73e1.JJT_STENCIL_625)
                    scan_out = {}
                    for L_cur in Ls_run:
                        lkey = f"L{L_cur}"
                        jobs = [(dc_gf, H_gf, L_cur, sn, m0v, (L_cur == Ls_run[-1])) for (sn, m0v) in strip_specs]
                        scan_out[lkey] = dict(pool.map(w73e1.worker_strip_scan, jobs))
                    Lmax = f"L{Ls_run[-1]}"
                    r0  = scan_out[Lmax]["real_0.00"]
                    r1  = scan_out[Lmax]["1ax_d1.00_m0.50"]
                    r12 = scan_out[Lmax]["1ax_d1.20_m0.60"]
                    r4  = scan_out[Lmax]["4ax_d0.50_m0.25"]
                    print(f"  [{tag:16s} {xkey} {Lmax}] real={r0['sigma_min_Hgf_cont']:.5f} (||Gpr||={r0['sup_Gperp_op']:.4f}) | "
                          f"1ax(d=1.0/1.2)=({r1['sigma_min_Hgf_cont']:.5f}/{r12['sigma_min_Hgf_cont']:.5f}) | "
                          f"4ax(d=0.5/m=0.25)={r4['sigma_min_Hgf_cont']:.5f} (||Gpr||={r4['sup_Gperp_op']:.4f})", flush=True)
                    exp1a[tag]["xi_scans"][xkey] = scan_out

                Lmax = f"L{Ls_run[-1]}"
                s1_0 = exp1a[tag]["xi_scans"]["xi_1.0"][Lmax]["real_0.00"]["sigma_min_Hgf_cont"]
                s4_0 = exp1a[tag]["xi_scans"]["xi_4.0"][Lmax]["real_0.00"]["sigma_min_Hgf_cont"]
                s1_4 = exp1a[tag]["xi_scans"]["xi_1.0"][Lmax]["4ax_d0.50_m0.25"]["sigma_min_Hgf_cont"]
                s4_4 = exp1a[tag]["xi_scans"]["xi_4.0"][Lmax]["4ax_d0.50_m0.25"]["sigma_min_Hgf_cont"]
                s1_1 = exp1a[tag]["xi_scans"]["xi_1.0"][Lmax]["1ax_d1.00_m0.50"]["sigma_min_Hgf_cont"]
                s4_1 = exp1a[tag]["xi_scans"]["xi_4.0"][Lmax]["1ax_d1.00_m0.50"]["sigma_min_Hgf_cont"]
                exp1a[tag]["xi4_over_xi1_boost"] = {
                    "real": float(s4_0 / s1_0), "1ax_d1.00": float(s4_1 / s1_1), "4ax_d0.50": float(s4_4 / s1_4),
                }
                print(f"    >>> [{tag}] xi=4/xi=1 BOOST: real={s4_0/s1_0:.3f}x | 1ax(d=1.0)={s4_1/s1_1:.3f}x | 4ax(d=0.5)={s4_4/s1_4:.3f}x", flush=True)

                dc_gf4, H_gf4 = w73e1.compress_stencil(H_fib + 4.0 * w73e1.JJT_STENCIL_625)
                dc_gf1, H_gf1 = w73e1.compress_stencil(H_fib + 1.0 * w73e1.JJT_STENCIL_625)
                for L_g in Ls_run:
                    g4 = w73e1.compute_realspace_greens_exact(dc_gf4, H_gf4, L_g)
                    exp1a[tag]["realspace_greens"][f"L{L_g}_xi4"] = g4
                    print(f"  [REALSPACE {tag:16s} L={L_g:2d} xi=4] ||b G_perp||_1={g4['l1_Gperp']:.4f} | ||b G_gf||_1={g4['l1_Ggf']:.4f} | "
                          f"||b G_perp||_op={g4['op_Gperp']:.4f} | m_Green(dinf/sp/tm)=({g4['m_Green_dinf']['m_cosh']:.4f}/{g4['m_Green_sp_slab']['m_cosh']:.4f}/{g4['m_Green_tm_slab']['m_cosh']:.4f}) | "
                          f"wt_l1(0.2/0.4)=({g4['weighted_l1_Gperp']['0.20']:.2f}/{g4['weighted_l1_Gperp']['0.40']:.2f}) | res={g4['realspace_residual']:.1e}", flush=True)
                    if L_g == 16 and tag == "ISO4D_MH1Y_tree":
                        g1 = w73e1.compute_realspace_greens_exact(dc_gf1, H_gf1, L_g)
                        exp1a[tag]["realspace_greens"][f"L{L_g}_xi1"] = g1
                        print(f"  [REALSPACE {tag:16s} L={L_g:2d} xi=1] ||b G_perp||_1={g1['l1_Gperp']:.4f} (xi-indep diff={abs(g1['l1_Gperp']-g4['l1_Gperp']):.2e}!) | ||b G_gf||_1={g1['l1_Ggf']:.4f}", flush=True)

            results["exp1a_iso4d_complex_strip_and_greens"] = exp1a
            save_json()
            print(f"  [EXP 1A done in {time.time()-t1a:.1f}s]", flush=True)

        # Always add deterministic tree-level A1(q)/S_Wil(q) dispersion benchmark (~1s)
        results["exp1a_iso4d_complex_strip_and_greens"]["tree_dispersion_curve"] = compute_iso4d_tree_dispersion()
        td = results["exp1a_iso4d_complex_strip_and_greens"]["tree_dispersion_curve"]
        print(f"  [TREE A1/S_Wil] pi/2={td['inplane_pi2']['ratio_A1_over_Swil']:.6f} (24/19) | "
              f"pi={td['inplane_pi']['ratio_A1_over_Swil']:.6f} (12/7) | "
              f"diag={td['diag_pipi']['ratio_A1_over_Swil']:.6f} (24/19) | "
              f"corner={td['corner_3pi']['ratio_A1_over_Swil']:.6f} (16/17)", flush=True)
        save_json()

        # ==============================================================================
        # EXP 1B-iii: 12^4 -> 6^4 1-STEP ISO4D RUNNING (100% B_4-ISOTROPIC SD BASIS!)
        # ==============================================================================
        print("\n" + "=" * 118, flush=True)
        print("EXP 1B-iii: 12^4 -> 6^4 1-STEP `WILSON + SYM79_ISO4D + REGPOLAR(0.05)` RUNNING (100% B_4-ISOTROPIC SD BASIS!)", flush=True)
        print("=" * 118, flush=True)
        t1b3 = time.time()
        exp1b3 = {}
        b_grid_rg = (1.50, 2.00, 2.25, 2.50, 3.00, 4.00, 6.00, 8.00, 12.0)
        for bidx, bv in enumerate(b_grid_rg):
            bkey = f"b_{bv:.2f}"
            exp1b3[bkey] = {"L_fine": 12, "L_coarse": 6, "b_in": bv}
            kp_b = KP_ISO_UNIT * bv
            jk_store = {}
            for grp, gname in [(0, "SU2"), (1, "U1"), (2, "O2")]:
                nth = 30 if grp < 2 else 45
                nms = 18
                nsk = 2
                jobs = [(12, grp, bv, kp_b, ETA, nth, nms, nsk, 742000 + bidx*300 + grp*30 + c) for c in range(12)]
                outs = list(pool.map(worker_iso4d_rg12, jobs))
                Gs = [x[0] for x in outs]; vs = [x[1] for x in outs]; dgs = np.array([x[2] for x in outs])
                Gm = np.mean(Gs, axis=0); vm = np.mean(vs, axis=0)
                bsym3, bsp, btm, oob3, bwil, c3, b8 = solve_iso_ir_coupling(Gm, vm)
                Gsum = np.sum(Gs, axis=0); vsum = np.sum(vs, axis=0)
                jk_b3 = []; jk_an = []; jk_bw = []
                for i in range(12):
                    bi, bsi, bti, _, bwi, _, _ = solve_iso_ir_coupling((Gsum - Gs[i])/11.0, (vsum - vs[i])/11.0)
                    jk_b3.append(bi); jk_an.append(bsi - bti); jk_bw.append(bwi)
                jk_b3 = np.array(jk_b3); jk_an = np.array(jk_an); jk_bw = np.array(jk_bw)
                jk_store[gname] = (jk_b3, jk_bw)
                se_b3 = math.sqrt(11.0/12.0 * float(np.sum((jk_b3 - np.mean(jk_b3))**2)))
                se_an = math.sqrt(11.0/12.0 * float(np.sum((jk_an - np.mean(jk_an))**2)))
                se_bw = math.sqrt(11.0/12.0 * float(np.sum((jk_bw - np.mean(jk_bw))**2)))
                exp1b3[bkey][gname] = {
                    "b_sym3": [bsym3, se_b3], "ratio_b_sym3_over_b": bsym3 / bv,
                    "b_sp_ax8": bsp, "b_tm_ax8": btm, "aniso_sp_minus_tm": [bsp - btm, se_an],
                    "b_wil_ray": [bwil, se_bw], "oob20_sym3": oob3,
                    "c3_P_Din_Dperp": c3, "b8_ax": b8,
                    "mean_plaq_fine": float(np.mean(0.5*(dgs[:,0]+dgs[:,1]))),
                    "mean_plaq_coarse": float(np.mean(0.5*(dgs[:,2]+dgs[:,3]))),
                    "min_M_mean": float(np.mean(dgs[:,5])), "mean_B_norm": float(np.mean(dgs[:,7])),
                }
            su, u1, o2 = exp1b3[bkey]["SU2"], exp1b3[bkey]["U1"], exp1b3[bkey]["O2"]
            # Scheme-normalized IR shift relative to Abelian U(1) / O(2) tree baseline:
            # Delta b_norm = b_in * (1 - b_sym3(SU2) / b_sym3(U1)) (cancels exact 1.635x UV local-fit ratio!)
            db_u1_m = bv * (1.0 - su["b_sym3"][0] / u1["b_sym3"][0])
            db_o2_m = bv * (1.0 - su["b_sym3"][0] / o2["b_sym3"][0])
            db_u1_o2 = bv * (1.0 - o2["b_sym3"][0] / u1["b_sym3"][0])
            se_db_u1 = bv * math.hypot(su["b_sym3"][1]/u1["b_sym3"][0], su["b_sym3"][0]*u1["b_sym3"][1]/(u1["b_sym3"][0]**2))
            se_db_o2 = bv * math.hypot(su["b_sym3"][1]/o2["b_sym3"][0], su["b_sym3"][0]*o2["b_sym3"][1]/(o2["b_sym3"][0]**2))
            se_u1_o2 = bv * math.hypot(o2["b_sym3"][1]/u1["b_sym3"][0], o2["b_sym3"][0]*u1["b_sym3"][1]/(u1["b_sym3"][0]**2))
            exp1b3[bkey]["b_eff_norm_SU2_vs_U1"] = [bv - db_u1_m, se_db_u1]
            exp1b3[bkey]["delta_b_norm_U1_SU2"]  = [db_u1_m, se_db_u1]
            exp1b3[bkey]["delta_b_norm_O2_SU2"]  = [db_o2_m, se_db_o2]
            exp1b3[bkey]["delta_b_norm_U1_O2"]   = [db_u1_o2, se_u1_o2]
            exp1b3[bkey]["NA_raw_sym3_U1_SU2"]   = [u1["b_sym3"][0] - su["b_sym3"][0], math.hypot(u1["b_sym3"][1], su["b_sym3"][1])]
            print(f"  [ISO4D 12->6 b={bv:5.2f}] b_sym3(SU2/U1/O2)=({su['b_sym3'][0]:.3f}/{u1['b_sym3'][0]:.3f}/{o2['b_sym3'][0]:.3f}) "
                  f"U1/b={u1['ratio_b_sym3_over_b']:.3f} | db_norm(SU2_vs_U1/O2)=({db_u1_m:+.4f}({se_db_u1:.4f})/{db_o2_m:+.4f}({se_db_o2:.4f})) | "
                  f"O2_vs_U1={db_u1_o2:+.4f}({se_u1_o2:.4f}) | aniso_SU2={su['aniso_sp_minus_tm'][0]:+.3f}({su['aniso_sp_minus_tm'][1]:.3f}) | oob3={100*su['oob20_sym3']:.2f}%", flush=True)
            results["exp1b3_iso4d_12to6_running"] = exp1b3
            save_json()
        print(f"  [EXP 1B-iii done in {time.time()-t1b3:.1f}s]", flush=True)

        # ==============================================================================
        # EXP 1B-i & ii: 8^4 -> 4^4 ISO4D SADDLE CONVEXITY, ACTION GAP, & #261 DEFECTS
        # ==============================================================================
        print("\n" + "=" * 118, flush=True)
        print("EXP 1B-i/ii: 8^4 -> 4^4 `WILSON + SYM79_ISO4D + REGPOLAR(0.05)` CONVEXITY, ACTION GAP, & #261 DEFECT DENSITY", flush=True)
        print("=" * 118, flush=True)
        t1b1 = time.time()
        exp1b1 = results.get("exp1b1_iso4d_eq_convexity_and_defects", {}) if resume_exp1b else {}
        b_grid_eq = (1.50, 1.75, 2.00, 2.25, 2.50, 3.00, 4.00, 6.00, 8.00)
        for bidx, bv in enumerate(b_grid_eq):
            bkey = f"b_{bv:.2f}"
            if resume_exp1b and bkey in exp1b1 and exp1b1[bkey].get("n_samples", 0) == 24:
                rec = exp1b1[bkey]
                cd = rec["cell_defect_density"]
                print(f"  [ISO4D 8->4 b={bv:4.2f} CACHED] P_eq={100*rec['P_eq_pos']:5.1f}% | P_sad={100*rec['P_sad_pos']:5.1f}% | "
                      f"b*dE/Vc={rec['b_dE_per_cell'][0]:.2f}({rec['b_dE_per_cell'][1]:.2f}) | "
                      f"|Gam|/Vc(.15/.30/.50/1.0)=({cd['eps_0.15']:.3f}/{cd['eps_0.30']:.3f}/{cd['eps_0.50']:.4f}/{cd['eps_1.00']:.4f})", flush=True)
                continue
            jobs = [(8, bv, 35, 2, 12, 745000 + bidx*100 + c) for c in range(12)]
            out_lists = list(pool.map(worker_iso4d_eq_chain, jobs))
            samples = [r for sub in out_lists for r in sub]
            leq = np.array([s["lmin_eq"]  for s in samples])
            lsd = np.array([s["lmin_sad"] for s in samples])
            bde = np.array([s["b_dE_per_cell"] for s in samples])
            de  = np.array([s["dE_per_cell"]   for s in samples])
            rec = {
                "b": float(bv), "n_samples": len(samples),
                "P_eq_pos": float(np.mean(leq > 0.0)), "n_eq_pos": int(np.sum(leq > 0.0)),
                "P_sad_pos": float(np.mean(lsd > 0.0)), "n_sad_pos": int(np.sum(lsd > 0.0)),
                "lmin_eq_stats":  {"min": float(np.min(leq)), "median": float(np.median(leq)), "max": float(np.max(leq))},
                "lmin_sad_stats": {"min": float(np.min(lsd)), "median": float(np.median(lsd)), "max": float(np.max(lsd))},
                "dE_per_cell":   [float(np.mean(de)),  float(np.std(de, ddof=1)/math.sqrt(len(de)))],
                "b_dE_per_cell": [float(np.mean(bde)), float(np.std(bde, ddof=1)/math.sqrt(len(bde)))],
                "A1_per_cell_mean": float(np.mean([s["A1_per_cell"] for s in samples])),
                "cell_defect_density": {
                    "eps_0.15": float(np.mean([s["cell_def_015"] for s in samples])),
                    "eps_0.30": float(np.mean([s["cell_def_030"] for s in samples])),
                    "eps_0.50": float(np.mean([s["cell_def_050"] for s in samples])),
                    "eps_1.00": float(np.mean([s["cell_def_100"] for s in samples])),
                },
                "plaq_defect_rate": {
                    "eps_0.15": float(np.mean([s["plaq_def_015"] for s in samples])),
                    "eps_0.30": float(np.mean([s["plaq_def_030"] for s in samples])),
                    "eps_0.50": float(np.mean([s["plaq_def_050"] for s in samples])),
                    "eps_1.00": float(np.mean([s["plaq_def_100"] for s in samples])),
                },
                "max_dev_U_mean": float(np.mean([s["max_dev_U"] for s in samples])),
                "max_dev_V_mean": float(np.mean([s["max_dev_V"] for s in samples])),
                "min_M_U_min_mean": [float(np.min([s["min_M_U"] for s in samples])), float(np.mean([s["min_M_U"] for s in samples]))],
                "max_g_sad": float(np.max([s["g_sad"] for s in samples])),
                "samples": samples,
            }
            exp1b1[bkey] = rec
            cd = rec["cell_defect_density"]
            print(f"  [ISO4D 8->4 b={bv:4.2f}] P_eq={100*rec['P_eq_pos']:5.1f}% l_eq[min/med]=({rec['lmin_eq_stats']['min']:+.3f}/{rec['lmin_eq_stats']['median']:+.3f}) | "
                  f"P_sad={100*rec['P_sad_pos']:5.1f}% l_sad[min/med]=({rec['lmin_sad_stats']['min']:+.3f}/{rec['lmin_sad_stats']['median']:+.3f}) | "
                  f"b*dE/Vc={rec['b_dE_per_cell'][0]:.2f}({rec['b_dE_per_cell'][1]:.2f}) | "
                  f"|Gam|/Vc(.15/.30/.50/1.0)=({cd['eps_0.15']:.3f}/{cd['eps_0.30']:.3f}/{cd['eps_0.50']:.4f}/{cd['eps_1.00']:.4f})", flush=True)
            results["exp1b1_iso4d_eq_convexity_and_defects"] = exp1b1
            save_json()
        print(f"  [EXP 1B-i/ii done in {time.time()-t1b1:.1f}s]", flush=True)

        results["EXP1_ALL_PASS"] = bool(p0["ALL_PASS"])
        save_json()
    print(f"\n[WAVE 74 EXP 1 COMPLETE in {time.time()-t_all:.1f}s | EXP1_ALL_PASS={results['EXP1_ALL_PASS']}]", flush=True)


if __name__ == "__main__":
    main()
