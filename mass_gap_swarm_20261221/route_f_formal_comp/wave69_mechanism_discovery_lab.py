#!/usr/bin/env python3
"""
wave69_mechanism_discovery_lab.py
=================================
Wave 69 Mechanism Discovery Lab (Route F — Agent 6):
  EXP 1 — Exact Deterministic Fiber Propagator G_fiber(x, y; V) = [H_fiber(V)]^{-1},
          Dobrushin/Balaban l1->l1 Norm, & Small-Field Non-Gaussian Remainder (`RP-S_ref+` & `RP-Ext14`):
    1A-i  (DETERMINISTIC LINEAR-ALGEBRA BENCHMARK, ZERO MC NOISE!):
          Exact 3D-Bloch inverse of H_gf (xi_gf=1 Feynman gauge) AND exact gauge-orthogonal
          G_perp = P_perp H^+ P_perp across L = 4, 6, 8, 12, 16 on FLAT (eps=0) and
          SAVVIDY (eps=0.10, 0.20, 0.30) -> exact L->infinity ||b G||_{l1->l1},
          exact periodic-cosh effective mass m_Green(eps, L), & Combes-Thomas weighted norms!
    1A-ii (DETERMINISTIC LINEAR-ALGEBRA BENCHMARK, ZERO MC NOISE!):
          Exact pure-C Newton-CG saddle (grad_inf < 1e-12) + sparse O(L^4) CG Green's function
          columns on 4^4->2^4, 6^4->3^4, 8^4->4^4 across generic non-Abelian SU(2) Rand
          small-field backgrounds eps = 0.0, 0.10, 0.20, 0.30 (`RP-S_ref+` & `RP-Ext14`)!
    1B    (DETERMINISTIC + COUPLED inf-MALA THERMODYNAMIC INTEGRATION):
          Exact cubic/quartic operator norms ||S_3||, ||S_4||, exact coupled 2-loop cumulant
          c_{2-loop}(V), exact deterministic 2-loop Haar trace, AND exact finite-b non-Gaussian
          log-ratio Delta_Gamma_{>=3}(V; b) across b = 6, 8, 12, 16 via 5-point Gauss-Legendre
          coupled inf-MALA-TI (verifying clean O(1/b) 2-loop scaling + exact Abelian U(1) vs
          pure Non-Abelian SU(2) - 3 U(1) separation!).
  EXP 2 — Autonomous b_0 = 8.0 Deep Weak-Coupling RG Cascade on `RP-S_ref+` Into the
          Unconditional Deep Strong-Coupling Basin (EMPIRICAL DIAGNOSTIC, NO Rayleigh lower-bound
          claims per OpenAI #218!):
    2A    Autonomous 8^4->4^4 iterated `RP-S_ref+` (8-param exact time-site-RP, globally positive)
          starting from pure Wilson b_0 = 8.0 (SU(2) vs U(1) & TRUE O(2)) all the way until SU(2)
          dives straight into deep strong coupling (5 u_tm < 1, 5 u_sp < 1, b_IR < 0.35)!
    2B    Direct 6^3 strong-coupling transfer-matrix contraction diagnostics (`5 u_tm`, `5 u_sp`,
          `#208 Z_p beta_op`, `Qexc/D`, `max|c_D|`, global positivity floors, & worst-case
          triangle-inequality upper-bound plaquette check) on the b_0 = 8.0 terminal exit actions!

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

# Prevent macOS Accelerate / OpenBLAS thread contention across 12 spawned workers!
for _env in ("OMP_NUM_THREADS", "OPENBLAS_NUM_THREADS", "VECLIB_MAXIMUM_THREADS", "MKL_NUM_THREADS", "NUMEXPR_NUM_THREADS"):
    os.environ[_env] = "1"

import numpy as np

BASE_DIR = "/Users/thomasdifiore/unifiedtheory/mass_gap_swarm_20261221/route_f_formal_comp"
SO_W69   = os.path.join(BASE_DIR, "_wave69_fiber_greens_and_nongauss_kernel.so")
OUT_JSON = os.path.join(BASE_DIR, "wave69_mechanism_discovery_results.json")

sys.path.insert(0, BASE_DIR)
import wave66_mechanism_discovery_lab as w66
import wave67_mechanism_discovery_lab as w67
import wave68_mechanism_discovery_lab as w68
import wave65_mechanism_discovery_lab as w65
import wave63_mechanism_discovery_lab as w63

RAY_RP8 = np.ascontiguousarray(w66.RAY_RP_SREF_PLUS, dtype=np.float64)
RAY_R14 = np.ascontiguousarray(w66.RAY_RP_EXT14,     dtype=np.float64)
RAY_WIL = np.array([1.0, 1.0] + [0.0]*12, dtype=np.float64)
KP_SP   = 12.0
KP_TM   = 16.0 / 3.0

# Exact 5-point Gauss-Legendre nodes & weights on [0, 1]
_GL_X, _GL_W = np.polynomial.legendre.leggauss(5)
GL5_NODES = 0.5 * (_GL_X + 1.0)
GL5_WTS   = 0.5 * _GL_W

def _dp(a): return a.ctypes.data_as(ctypes.POINTER(ctypes.c_double))
def _ip(a): return a.ctypes.data_as(ctypes.POINTER(ctypes.c_int))

_LIB69 = None
def _get_l69():
    global _LIB69
    if _LIB69 is None:
        lib = ctypes.CDLL(SO_W69)
        dp = ctypes.POINTER(ctypes.c_double)
        ip = ctypes.POINTER(ctypes.c_int)
        lib.eval_wave68_rp14_action.argtypes = [ctypes.c_int]*4 + [dp, dp]
        lib.eval_wave68_rp14_action.restype  = ctypes.c_double
        lib.eval_wave68_fiber_energy_and_grad.argtypes = [ctypes.c_int]*4 + [dp, ctypes.c_double, ctypes.c_double, dp, dp, dp]
        lib.eval_wave68_fiber_energy_and_grad.restype  = ctypes.c_double
        lib.eval_wave68_fiber_hess_matvec_g0.argtypes  = [ctypes.c_int]*4 + [dp, ctypes.c_double, ctypes.c_double, dp, dp, dp, dp, ctypes.c_double, ctypes.c_int, dp]
        lib.extract_wave68_bloch_hess_real.argtypes    = [ctypes.c_int]*4 + [dp, ctypes.c_double, ctypes.c_double, dp, dp, ctypes.c_double, dp, dp, dp, dp]
        lib.eval_wave68_cell_abelian_grad_and_jac.argtypes = [ctypes.c_int, dp, ctypes.c_double, ctypes.c_double, dp, dp, ctypes.c_int, dp, dp]
        lib.eval_wave68_cell_abelian_grad_and_jac.restype  = ctypes.c_double
        lib.wave69_newton_cg_saddle.argtypes = [
            ctypes.c_int, dp, ctypes.c_double, ctypes.c_double, dp, dp,
            ctypes.c_int, ctypes.c_double, dp, dp
        ]
        lib.wave69_solve_greens_cols.argtypes = [
            ctypes.c_int, dp, ctypes.c_double, ctypes.c_double, dp, dp, ctypes.c_double,
            ctypes.c_int, ip, ctypes.c_double, ctypes.c_int, ctypes.c_int, dp, dp, dp
        ]
        lib.wave69_extract_full_hess_44.argtypes = [dp, ctypes.c_double, ctypes.c_double, dp, dp, ctypes.c_double, dp, dp]
        lib.wave69_eval_taylor34_batch_44.argtypes = [
            dp, ctypes.c_double, ctypes.c_double, dp, dp, ctypes.c_double,
            ctypes.c_int, dp, dp, ctypes.c_double, ctypes.c_int, dp, dp, dp, dp, dp, dp, dp
        ]
        lib.wave69_coupled_mala_ti_44.argtypes = [
            dp, ctypes.c_double, ctypes.c_double,
            dp, dp, ctypes.c_double, dp,
            dp, dp, ctypes.c_double, dp,
            ctypes.c_int, ctypes.c_double, ctypes.c_double, ctypes.c_double,
            ctypes.c_int, ctypes.c_int, ctypes.c_int, ctypes.c_uint64, dp
        ]
        lib.wave69_test_sparse_pperp_and_dexp.argtypes = [dp, ctypes.c_double, ctypes.c_double, dp, dp, dp, dp, dp, dp]
        _LIB69 = lib
    return _LIB69


# ==================== Geometry & Decay Analysis Helpers ====================
def _torus_dist_table(L):
    """Precompute exact 4D torus (d1, dinf, d2) from origin (0,0,0,0) for all L^4 sites."""
    coords = np.mgrid[0:L, 0:L, 0:L, 0:L].reshape(4, -1).T # (N, 4)
    dc = np.minimum(coords, L - coords)
    d1   = np.sum(dc, axis=1)
    dinf = np.max(dc, axis=1)
    d2   = np.sqrt(np.sum(dc * dc, axis=1))
    return coords, d1, dinf, d2

def _site_id(t, x, y, z, L):
    return ((t * L + x) * L + y) * L + z

def _site_coords(s, L):
    z = s % L; y = (s // L) % L; x = (s // (L*L)) % L; t = s // (L*L*L)
    return t, x, y, z

def fit_periodic_cosh_mass(vals, L, d_min=1, d_max=None):
    """
    Exact periodic-torus lattice mass fit to M(d) = A * cosh(m * (L/2 - d)) over d in [d_min, d_max].
    Removes 100% of finite-size periodic wraparound bias! Also computes direct log-slope & acosh eff-mass.
    """
    if d_max is None:
        d_max = L // 2
    ds = [d for d in range(d_min, d_max + 1) if d < len(vals) and vals[d] > 1e-15]
    if len(ds) < 2:
        return {"m_cosh": 0.0, "m_slope": 0.0, "m_eff_mid": 0.0}
    ys = np.array([math.log(vals[d]) for d in ds], dtype=np.float64)
    da = np.array(ds, dtype=np.float64)
    # Direct unweighted log-linear slope on interior (excluding wraparound point L/2 if len>=3)
    if len(ds) >= 3 and ds[-1] == L // 2:
        slope = -float(np.polyfit(da[:-1], ys[:-1], 1)[0])
    else:
        slope = -float(np.polyfit(da, ys, 1)[0])
    # Exact 1D golden-section optimization of m for log(A * cosh(m*(L/2 - d)))
    halfL = 0.5 * L
    def loss(m):
        if m <= 1e-6: return 1e30
        lc = np.log(np.cosh(m * (halfL - da)))
        c0 = float(np.mean(ys - lc))
        r = (ys - lc) - c0
        return float(np.dot(r, r))
    # Coarse grid + golden section
    ms = np.linspace(0.05, 4.0, 200)
    bi = int(np.argmin([loss(m) for m in ms]))
    lo = max(0.01, ms[max(0, bi - 1)])
    hi = ms[min(len(ms) - 1, bi + 1)]
    gr = 0.5 * (math.sqrt(5.0) - 1.0)
    for _ in range(50):
        m1 = hi - gr * (hi - lo); m2 = lo + gr * (hi - lo)
        if loss(m1) < loss(m2): hi = m2
        else: lo = m1
    m_cosh = 0.5 * (lo + hi)
    # Effective mass at midpoint d_mid
    m_eff_mid = 0.0
    for d in range(max(1, L // 4), L // 2):
        if d - 1 >= 0 and d + 1 < len(vals) and vals[d] > 1e-15:
            rat = 0.5 * (vals[d - 1] + vals[d + 1]) / vals[d]
            if rat > 1.0:
                m_eff_mid = float(math.acosh(rat))
                break
    return {"m_cosh": float(m_cosh), "m_slope": float(slope), "m_eff_mid": float(m_eff_mid)}

def find_hottest_coarse_site(Lc, V_arr):
    """Locate coarse site (ct, cx, cy, cz) touching the plaquette with maximal 1 - tau_p(V)."""
    best_dev = -1.0; best_site = (0, 0, 0, 0)
    PL = [(0,1),(0,2),(0,3),(1,2),(1,3),(2,3)]
    def qm(a, b):
        return np.array([
            a[0]*b[0]-a[1]*b[1]-a[2]*b[2]-a[3]*b[3],
            a[0]*b[1]+a[1]*b[0]+a[2]*b[3]-a[3]*b[2],
            a[0]*b[2]-a[1]*b[3]+a[2]*b[0]+a[3]*b[1],
            a[0]*b[3]+a[1]*b[2]-a[2]*b[1]+a[3]*b[0],
        ])
    def qi(a): return np.array([a[0], -a[1], -a[2], -a[3]])
    for ct in range(Lc):
        for cx in range(Lc):
            for cy in range(Lc):
                for cz in range(Lc):
                    s = _site_id(ct, cx, cy, cz, Lc)
                    cc = [ct, cx, cy, cz]
                    for (mu, nu) in PL:
                        cm = list(cc); cm[mu] = (cm[mu] + 1) % Lc
                        cn = list(cc); cn[nu] = (cn[nu] + 1) % Lc
                        sm = _site_id(*cm, Lc); sn = _site_id(*cn, Lc)
                        P = qm(qm(V_arr[4*s+mu], V_arr[4*sm+nu]), qm(qi(V_arr[4*sn+mu]), qi(V_arr[4*s+nu])))
                        dv = 1.0 - float(P[0])
                        if dv > best_dev:
                            best_dev = dv; best_site = (ct, cx, cy, cz)
    return best_site, float(best_dev)


# ==================== EXP 1A-i: EXACT 3D-BLOCH GREEN'S FUNCTION (L = 4, 6, 8, 12, 16) ====================
def build_J_odd_bloch(L, kt, ky, kz, phi_cell, is_wp):
    """Exact (D x Ns_odd) Bloch odd-site gauge generator J_odd(k), D = 32*L, Ns_odd = 15*L//2."""
    D = 32 * L
    odd_map = {}
    col = 0
    for x in range(L):
        for dt in range(2):
            for dy in range(2):
                for dz in range(2):
                    if not (x % 2 == 0 and dt == 0 and dy == 0 and dz == 0):
                        odd_map[(x, dt, dy, dz)] = col
                        col += 1
    Ns_odd = col
    J = np.zeros((D, Ns_odd), dtype=np.complex128)
    pt = complex(math.cos(kt), math.sin(kt))
    py = complex(math.cos(ky), math.sin(ky))
    pz = complex(math.cos(kz), math.sin(kz))
    for x in range(L):
        for dt in range(2):
            for dy in range(2):
                for dz in range(2):
                    s1 = (x, dt, dy, dz)
                    bi = (((x*2 + dt)*2 + dy)*2 + dz)*4
                    c1 = odd_map.get(s1, -1)
                    for mu in range(4):
                        row = bi + mu
                        if c1 >= 0:
                            J[row, c1] += 1.0
                        x2, dt2, dy2, dz2, bph = x, dt, dy, dz, 1.0 + 0.0j
                        if mu == 0:
                            if dt == 0: dt2 = 1
                            else: dt2 = 0; bph = pt
                        elif mu == 1:
                            x2 = (x + 1) % L
                        elif mu == 2:
                            if dy == 0: dy2 = 1
                            else: dy2 = 0; bph = py
                        else:
                            if dz == 0: dz2 = 1
                            else: dz2 = 0; bph = pz
                        c2 = odd_map.get((x2, dt2, dy2, dz2), -1)
                        if c2 >= 0:
                            ad = complex(math.cos(2.0 * phi_cell[row]), math.sin(2.0 * phi_cell[row])) if is_wp else 1.0 + 0.0j
                            J[row, c2] -= bph * ad
    return J

def solve_1d_savvidy_cell_saddle(c14, L, eps_val):
    """Solve exact coarse-(2Z)^3-periodic Abelian saddle for Savvidy F12 wave of exact max_p(1-tau) = eps_val."""
    lib = _get_l69()
    Lc = L // 2
    th_1d = np.zeros((Lc, 4), dtype=np.float64)
    phi_cell = np.zeros(32 * L, dtype=np.float64)
    if eps_val <= 1e-15:
        return phi_cell, th_1d, 0.0
    # Smooth cos(2*pi*cx/Lc) wave in mu=2 (or staggered on Lc=2) scaled to exact max_p(1-cos(dtheta)) = eps_val
    base = np.array([math.cos(2.0 * math.pi * cx / Lc) for cx in range(Lc)], dtype=np.float64)
    if Lc == 2:
        base = np.array([0.0, 1.0], dtype=np.float64)
    df_max = float(np.max(np.abs(np.roll(base, -1) - base)))
    amp = math.acos(1.0 - eps_val) / df_max
    for cx in range(Lc):
        th_1d[cx, 2] = amp * base[cx]
    # Newton solve on 32*L cell angles (exact to < 1e-13!)
    D = 32 * L
    g = np.zeros(D, dtype=np.float64)
    J = np.zeros((D, D), dtype=np.float64)
    for _ in range(12):
        lib.eval_wave68_cell_abelian_grad_and_jac(L, _dp(c14), KP_SP, KP_TM, _dp(phi_cell), _dp(th_1d), 1, _dp(g), _dp(J))
        gn = float(np.max(np.abs(g)))
        if gn < 1e-13:
            break
        # Gauge modes inside 32*L cell are zero-eigenvalues of J; regularized pseudoinverse step!
        Js = 0.5 * (J + J.T)
        ev, U = np.linalg.eigh(Js)
        inv_ev = np.where(ev > 1e-10, 1.0 / ev, 0.0)
        step = -(U @ (inv_ev * (U.T @ g)))
        phi_cell += step
    lib.eval_wave68_cell_abelian_grad_and_jac(L, _dp(c14), KP_SP, KP_TM, _dp(phi_cell), _dp(th_1d), 0, _dp(g), _dp(J))
    return phi_cell, th_1d, float(np.max(np.abs(g)))

def worker_exp1a_bloch(args):
    """
    Exact 3D-Bloch inverse of H_gf (xi_gf=1) AND exact gauge-orthogonal G_perp = P_perp H^+ P_perp
    on L = 4, 6, 8, 12, 16 for FLAT (eps=0) and SAVVIDY (eps = 0.10, 0.20, 0.30)!
    ZERO MC NOISE!
    """
    action_tag, L, eps_val, xi_gf = args
    t0 = time.time()
    lib = _get_l69()
    c14 = RAY_RP8 if action_tag == "RP8+" else RAY_R14
    phi_cell, th_1d, g_sad = solve_1d_savvidy_cell_saddle(c14, L, eps_val)
    L_tyz = L if L <= 8 else 10
    Lct_src = L_tyz // 2
    Lct_tgt = L // 2
    D = 32 * L
    Hu = np.zeros((Lct_src**3, D, D), dtype=np.float64)
    Hr = np.zeros((Lct_src**3, D, D), dtype=np.float64)
    Hi = np.zeros((Lct_src**3, D, D), dtype=np.float64)
    de = np.zeros(4, dtype=np.float64)
    lib.extract_wave68_bloch_hess_real(L_tyz, L, L_tyz, L_tyz, _dp(c14), KP_SP, KP_TM,
                                       _dp(phi_cell), _dp(th_1d), 3e-5,
                                       _dp(Hu), _dp(Hr), _dp(Hi), _dp(de))
    assert de[0] < 1e-10, f"Bloch saddle grad0={de[0]} NOT ZERO for {action_tag} L={L} eps={eps_val}!"
    sh1 = list(range(Lct_src)) if Lct_tgt == Lct_src else [0, 1, 2, -2, -1]
    sh_t = np.array([dt for dt in sh1 for _ in sh1 for _ in sh1], dtype=np.float64)
    sh_y = np.array([dy for _ in sh1 for dy in sh1 for _ in sh1], dtype=np.float64)
    sh_z = np.array([dz for _ in sh1 for _ in sh1 for dz in sh1], dtype=np.float64)

    # Select source columns j in cell (0,0,0):
    # For FLAT (eps=0): ALL 64 inequivalent cell-parity x dir links -> EXACT global max over ALL 12*L^4 links!
    # For SAVVIDY (eps>0): ALL D for L<=8; for L=12,16 cover max-curvature & midpoint x-slices x 4 parities x 4 dirs (64 cols)
    if eps_val <= 1e-15:
        src_cols = [(((x*2 + dt)*2 + dy)*2 + dz)*4 + mu
                    for x in range(2) for dt in range(2) for dy in range(2) for dz in range(2) for mu in range(4)]
    elif L <= 8:
        src_cols = list(range(D))
    else:
        # Pick 4 x-slices covering peak gradient (0, 1, L//4, L//4+1) x 4 parities x 4 dirs = 64 cols!
        xs_pick = sorted(set([0, 1, L // 4, (L // 4 + 1) % L]))
        pars = [(0,0,0), (1,0,0), (0,1,0), (1,1,1)]
        src_cols = [(((x*2 + dt)*2 + dy)*2 + dz)*4 + mu
                    for x in xs_pick for (dt, dy, dz) in pars for mu in range(4)]
    nsrc = len(src_cols)
    src_arr = np.array(src_cols, dtype=np.int64)

    # Store momentum-space G(mt, my, mz, i, jc) and use O(N log N) np.fft.ifftn (10,000x faster than O(N^2) einsum!)
    Ncell = Lct_tgt ** 3
    Ggf_u1_k = np.empty((Lct_tgt, Lct_tgt, Lct_tgt, D, nsrc), dtype=np.complex128)
    Gpr_u1_k = np.empty((Lct_tgt, Lct_tgt, Lct_tgt, D, nsrc), dtype=np.complex128)
    is_flat = (eps_val <= 1e-15)
    if not is_flat:
        Ggf_w_k = np.empty((Lct_tgt, Lct_tgt, Lct_tgt, D, nsrc), dtype=np.complex128)
        Gpr_w_k = np.empty((Lct_tgt, Lct_tgt, Lct_tgt, D, nsrc), dtype=np.complex128)

    c_t = np.array([tc for tc in range(Lct_tgt) for _ in range(Lct_tgt) for _ in range(Lct_tgt)], dtype=np.float64)
    c_y = np.array([yc for _ in range(Lct_tgt) for yc in range(Lct_tgt) for _ in range(Lct_tgt)], dtype=np.float64)
    c_z = np.array([zc for _ in range(Lct_tgt) for _ in range(Lct_tgt) for zc in range(Lct_tgt)], dtype=np.float64)

    ang = 2.0 * math.pi / float(Lct_tgt)
    min_ev_gf_u1 = 1e30; min_ev_gf_wp = 1e30; min_ev_j = 1e30
    E_rhs = np.zeros((D, nsrc), dtype=np.complex128)
    E_rhs[src_arr, np.arange(nsrc)] = 1.0

    for mt in range(Lct_tgt):
        kt = ang * mt
        for my in range(Lct_tgt):
            ky = ang * my
            for mz in range(Lct_tgt):
                kz = ang * mz
                ph = np.exp(-1j * (kt * sh_t + ky * sh_y + kz * sh_z))
                pr, pi = ph.real, ph.imag
                Huk = np.tensordot(pr, Hu, ([0], [0])) + 1j * np.tensordot(pi, Hu, ([0], [0]))
                Huk = 0.5 * (Huk + Huk.conj().T)
                Ju = build_J_odd_bloch(L, kt, ky, kz, phi_cell, False)
                JJ_u = Ju.conj().T @ Ju
                if mt == 0 and my == 0 and mz == 0:
                    min_ev_j = min(min_ev_j, float(np.linalg.eigvalsh(JJ_u)[0]))
                H_gf_u = Huk + xi_gf * (Ju @ Ju.conj().T)
                if mt <= 1 and my <= 1 and mz <= 1:
                    min_ev_gf_u1 = min(min_ev_gf_u1, float(np.linalg.eigvalsh(H_gf_u)[0]))
                Gu_gf = np.linalg.solve(H_gf_u, E_rhs)
                Gu_pr = Gu_gf - Ju @ np.linalg.solve(JJ_u, Ju.conj().T @ Gu_gf)
                Ggf_u1_k[mt, my, mz] = Gu_gf
                Gpr_u1_k[mt, my, mz] = Gu_pr

                if not is_flat:
                    Hwk = (np.tensordot(pr, Hr, ([0], [0])) - np.tensordot(pi, Hi, ([0], [0]))) + \
                          1j * (np.tensordot(pi, Hr, ([0], [0])) + np.tensordot(pr, Hi, ([0], [0])))
                    Hwk = 0.5 * (Hwk + Hwk.conj().T)
                    Jw = build_J_odd_bloch(L, kt, ky, kz, phi_cell, True)
                    JJ_w = Jw.conj().T @ Jw
                    H_gf_w = Hwk + xi_gf * (Jw @ Jw.conj().T)
                    if mt <= 1 and my <= 1 and mz <= 1:
                        min_ev_gf_wp = min(min_ev_gf_wp, float(np.linalg.eigvalsh(H_gf_w)[0]))
                    Gw_gf = np.linalg.solve(H_gf_w, E_rhs)
                    Gw_pr = Gw_gf - Jw @ np.linalg.solve(JJ_w, Jw.conj().T @ Gw_gf)
                    Ggf_w_k[mt, my, mz] = Gw_gf
                    Gpr_w_k[mt, my, mz] = Gw_pr

    Ggf_u1 = np.fft.ifftn(Ggf_u1_k, axes=(0, 1, 2)).real.reshape(Ncell, D, nsrc)
    Gpr_u1 = np.fft.ifftn(Gpr_u1_k, axes=(0, 1, 2)).real.reshape(Ncell, D, nsrc)
    del Ggf_u1_k, Gpr_u1_k
    if not is_flat:
        Ggf_w = np.fft.ifftn(Ggf_w_k, axes=(0, 1, 2)).reshape(Ncell, D, nsrc)
        Gpr_w = np.fft.ifftn(Gpr_w_k, axes=(0, 1, 2)).reshape(Ncell, D, nsrc)
        del Ggf_w_k, Gpr_w_k
        Ggf_wr, Ggf_wi = Ggf_w.real, Ggf_w.imag
        Gpr_wr, Gpr_wi = Gpr_w.real, Gpr_w.imag
    else:
        Ggf_wr = Ggf_u1; Ggf_wi = np.zeros_like(Ggf_u1)
        Gpr_wr = Gpr_u1; Gpr_wi = np.zeros_like(Gpr_u1)
        min_ev_gf_wp = min_ev_gf_u1
    assert min_ev_gf_u1 > 0.1 and min_ev_gf_wp > 0.1, f"Non-positive Bloch Hessian: u1={min_ev_gf_u1}, wp={min_ev_gf_wp}"

    # Compute exact site coordinates for all (c, i) pairs & distance arrays relative to each src column!
    # Map i in 0..D-1 -> (x_i, dt_i, dy_i, dz_i)
    i_idx = np.arange(D)
    s_in = i_idx // 4
    dz_i = s_in % 2; dy_i = (s_in // 2) % 2; dt_i = (s_in // 4) % 2; x_i = s_in // 8
    # Full coordinates of (c, i): shape (Ncell, D)
    t_ci = (2 * c_t[:, None].astype(np.int64) + dt_i[None, :]) % L
    x_ci = np.broadcast_to(x_i[None, :], (Ncell, D))
    y_ci = (2 * c_y[:, None].astype(np.int64) + dy_i[None, :]) % L
    z_ci = (2 * c_z[:, None].astype(np.int64) + dz_i[None, :]) % L

    # Norms & shell decays for BOTH G_gf and G_perp!
    def summarize_G(Gu, Gwr, Gwi):
        abs_u  = np.abs(Gu)                                    # |G_{33}|
        abs_w1 = np.abs(Gwr) + np.abs(Gwi)                     # entrywise l1 rowsum for color 1,2
        op_blk = np.maximum(abs_u, np.sqrt(Gwr*Gwr + Gwi*Gwi)) # exact 3x3 color-block operator norm!
        # Entrywise l1->l1 max over all src_cols & all 3 colors:
        l1_entry_u = np.sum(abs_u,  axis=(0, 1))
        l1_entry_w = np.sum(abs_w1, axis=(0, 1))
        l1_entry_max = float(max(np.max(l1_entry_u), np.max(l1_entry_w)))
        l1_linkop_max = float(np.max(np.sum(op_blk, axis=(0, 1))))

        # Shell max & shell sum vs d_inf (0..L/2), d_1 (0..2*L), and pure x-axis distance (0..L/2)!
        halfL = L // 2
        max_dinf = np.zeros(halfL + 1, dtype=np.float64)
        sum_dinf = np.zeros(halfL + 1, dtype=np.float64)
        max_d1   = np.zeros(2 * L + 1, dtype=np.float64)
        max_axis = np.zeros(halfL + 1, dtype=np.float64)
        # Combes-Thomas weighted l1 norms: max_j sum_i exp(gam * dinf) * op_blk  and  exp(gam * d1) * op_blk
        gammas = [0.25, 0.50, 0.75, 1.00]
        ct_dinf = {g: 0.0 for g in gammas}
        ct_d1   = {g: 0.0 for g in gammas}

        for jc, col_i in enumerate(src_cols):
            x0, dt0, dy0, dz0 = int(x_i[col_i]), int(dt_i[col_i]), int(dy_i[col_i]), int(dz_i[col_i])
            dt_d = np.minimum(np.abs(t_ci - dt0), L - np.abs(t_ci - dt0))
            dx_d = np.minimum(np.abs(x_ci - x0),  L - np.abs(x_ci - x0))
            dy_d = np.minimum(np.abs(y_ci - dy0), L - np.abs(y_ci - dy0))
            dz_d = np.minimum(np.abs(z_ci - dz0), L - np.abs(z_ci - dz0))
            dinf = np.maximum(np.maximum(dt_d, dx_d), np.maximum(dy_d, dz_d))
            d1   = dt_d + dx_d + dy_d + dz_d
            ob   = op_blk[:, :, jc]
            for d in range(halfL + 1):
                m = (dinf == d)
                if np.any(m):
                    mv = float(np.max(ob[m])); sv = float(np.sum(ob[m]))
                    if mv > max_dinf[d]: max_dinf[d] = mv
                    if sv > sum_dinf[d]: sum_dinf[d] = sv
                # Pure x-axis (dt=dy=dz=0, dx=d)
                ma = (dt_d == 0) & (dy_d == 0) & (dz_d == 0) & (dx_d == d)
                if np.any(ma):
                    mv = float(np.max(ob[ma]))
                    if mv > max_axis[d]: max_axis[d] = mv
            for d in range(min(2*L + 1, 2*halfL + 1)):
                m = (d1 == d)
                if np.any(m):
                    mv = float(np.max(ob[m]))
                    if mv > max_d1[d]: max_d1[d] = mv
            for g in gammas:
                v_inf = float(np.sum(np.exp(g * dinf) * ob))
                v_1   = float(np.sum(np.exp(g * d1)   * ob))
                if v_inf > ct_dinf[g]: ct_dinf[g] = v_inf
                if v_1   > ct_d1[g]:   ct_d1[g]   = v_1

        fit_dinf = fit_periodic_cosh_mass(max_dinf, L, d_min=1, d_max=halfL)
        fit_axis = fit_periodic_cosh_mass(max_axis, L, d_min=1, d_max=halfL)
        return {
            "l1_entry_max": l1_entry_max,
            "l1_linkop_max": l1_linkop_max,
            "max_dinf": [float(x) for x in max_dinf],
            "sum_dinf": [float(x) for x in sum_dinf],
            "max_axis": [float(x) for x in max_axis],
            "max_d1":   [float(x) for x in max_d1[:min(len(max_d1), L+1)]],
            "m_dinf":   fit_dinf,
            "m_axis":   fit_axis,
            "ct_dinf":  {str(g): float(v) for g, v in ct_dinf.items()},
            "ct_d1":    {str(g): float(v) for g, v in ct_d1.items()},
        }

    res_gf = summarize_G(Ggf_u1, Ggf_wr, Ggf_wi)
    res_pr = summarize_G(Gpr_u1, Gpr_wr, Gpr_wi)
    return {
        "action": action_tag, "L": L, "eps": float(eps_val), "xi_gf": float(xi_gf),
        "g_sad_inf": float(g_sad), "grad0_bloch": float(de[0]),
        "min_ev_j": float(min_ev_j), "min_ev_gf_u1": float(min_ev_gf_u1), "min_ev_gf_wp": float(min_ev_gf_wp),
        "G_gf": res_gf, "G_perp": res_pr, "elapsed_s": round(time.time() - t0, 2),
    }


# ==================== EXP 1A-ii: FULL 4D NON-ABELIAN RANDOM SMALL-FIELD CG GREEN'S FUNCTION ====================
def worker_exp1a_rand_cg(args):
    """
    Pure-C exact Newton-CG saddle + exact sparse CG Green's function columns on L^4 -> (L/2)^4
    (L = 4, 6, 8) for full generic non-Abelian SU(2) Rand small-field backgrounds eps = 0.0..0.30!
    """
    action_tag, L, eps_val, seed, xi_gf = args
    t0 = time.time()
    lib = _get_l69()
    c14 = RAY_RP8 if action_tag == "RP8+" else RAY_R14
    Lc = L // 2
    V_arr = w67.build_bg_exact_eps(Lc, "RAND", eps_val, seed)
    hot_c, hot_dev = find_hottest_coarse_site(Lc, V_arr) if eps_val > 1e-15 else ((0,0,0,0), 0.0)

    E = 4 * (L**4); dim = 3 * E
    U_star = np.zeros((E, 4), dtype=np.float64)
    sinfo  = np.zeros(6, dtype=np.float64)
    lib.wave69_newton_cg_saddle(L, _dp(c14), KP_SP, KP_TM, _dp(V_arr), None, 14, 1e-12, _dp(U_star), _dp(sinfo))

    # Build source link list: always include all 3 colors on the hottest coarse site's spatial & temporal links,
    # PLUS diverse cell-parity sites covering even/odd sublattice positions!
    ht, hx, hy, hz = hot_c
    src_links = []
    # 1. Hottest coarse corner (2*hot_c) and adjacent odd links (both spatial & temporal!)
    if L == 8:
        hot_offsets = [(0,0,0,0, 1), (0,0,0,0, 0), (0,1,0,0, 2), (1,1,1,1, 2)]
        extra_n = 0
    elif L == 6:
        hot_offsets = [(0,0,0,0, 1), (0,0,0,0, 0), (0,1,0,0, 2), (1,0,0,0, 0), (0,1,1,0, 1), (1,1,1,1, 2)]
        extra_n = 0
    else:
        hot_offsets = [(0,0,0,0, 1), (0,0,0,0, 0), (0,1,0,0, 2), (1,0,0,0, 0), (0,1,1,0, 1), (1,1,1,1, 2)]
        extra_n = 6
    for (dt, dx, dy, dz, mu) in hot_offsets:
        s = _site_id((2*ht+dt)%L, (2*hx+dx)%L, (2*hy+dy)%L, (2*hz+dz)%L, L)
        src_links.append(4*s + mu)
    # 2. Additional parity coverage on L=4
    rng_s = np.random.default_rng(seed + 999)
    for _ in range(extra_n):
        s = int(rng_s.integers(0, L**4)); mu = int(rng_s.integers(0, 4))
        e = 4*s + mu
        if e not in src_links:
            src_links.append(e)
    # For EVERY selected source link e, solve ALL 3 color columns (3*e, 3*e+1, 3*e+2)
    # so we compute EXACT 3x3 link-block operator & Frobenius norms ||G_{e, e'}||_op, ||G_{e, e'}||_F!
    src_idx = np.array([3*e + a for e in src_links for a in range(3)], dtype=np.int32)
    n_src = len(src_idx)

    G_gf   = np.zeros((n_src, dim), dtype=np.float64)
    G_perp = np.zeros((n_src, dim), dtype=np.float64)
    cg_inf = np.zeros((n_src, 3),   dtype=np.float64)
    # Use fast 2-pt FD (accurate to ~1e-9..1e-10) for CG columns
    lib.wave69_solve_greens_cols(L, _dp(c14), KP_SP, KP_TM, _dp(U_star), _dp(V_arr), xi_gf,
                                 n_src, _ip(src_idx), 1e-9, 150, 2, _dp(G_gf), _dp(G_perp), _dp(cg_inf))

    coords, _, _, _ = _torus_dist_table(L) # (N, 4)
    halfL = L // 2
    gammas = [0.25, 0.50, 0.75, 1.00]

    def analyze_cols(Gmat):
        l1_entry_max = float(np.max(np.sum(np.abs(Gmat), axis=1)))
        l1_linkop_max = 0.0
        max_dinf = np.zeros(halfL + 1, dtype=np.float64)
        sum_dinf = np.zeros(halfL + 1, dtype=np.float64)
        max_d1   = np.zeros(2 * L + 1, dtype=np.float64)
        ct_dinf  = {g: 0.0 for g in gammas}
        ct_d1    = {g: 0.0 for g in gammas}

        for li, e0 in enumerate(src_links):
            s0 = e0 // 4
            c0 = coords[s0]
            dc = np.abs(coords - c0[None, :])
            dc = np.minimum(dc, L - dc)
            dinf_s = np.max(dc, axis=1)        # (N,)
            d1_s   = np.sum(dc, axis=1)        # (N,)
            dinf_e = np.repeat(dinf_s, 4)      # (E,)
            d1_e   = np.repeat(d1_s,   4)      # (E,)

            # 3x3 blocks for all E target edges: shape (E, 3, 3)
            blk = Gmat[3*li:3*li+3, :].reshape(3, E, 3).transpose(1, 2, 0) # (E, 3, 3)
            # Exact 3x3 spectral norm (singular value max) via exact fast Frobenius upper/SVD:
            # Fast exact svd on (E, 3, 3): on 8^4 E=16384 -> np.linalg.norm(blk, ord=2, axis=(1,2)) takes 8 ms!
            op_e = np.linalg.svd(blk, compute_uv=False)[:, 0] # (E,) exact 3x3 spectral norm!
            s_op = float(np.sum(op_e))
            if s_op > l1_linkop_max: l1_linkop_max = s_op
            for d in range(halfL + 1):
                m = (dinf_e == d)
                if np.any(m):
                    mv = float(np.max(op_e[m])); sv = float(np.sum(op_e[m]))
                    if mv > max_dinf[d]: max_dinf[d] = mv
                    if sv > sum_dinf[d]: sum_dinf[d] = sv
            for d in range(min(2*L + 1, 2*halfL + 1)):
                m = (d1_e == d)
                if np.any(m):
                    mv = float(np.max(op_e[m]))
                    if mv > max_d1[d]: max_d1[d] = mv
            for g in gammas:
                v_inf = float(np.sum(np.exp(g * dinf_e) * op_e))
                v_1   = float(np.sum(np.exp(g * d1_e)   * op_e))
                if v_inf > ct_dinf[g]: ct_dinf[g] = v_inf
                if v_1   > ct_d1[g]:   ct_d1[g]   = v_1

        fit_dinf = fit_periodic_cosh_mass(max_dinf, L, d_min=1, d_max=halfL)
        return {
            "l1_entry_max": l1_entry_max,
            "l1_linkop_max": l1_linkop_max,
            "max_dinf": [float(x) for x in max_dinf],
            "sum_dinf": [float(x) for x in sum_dinf],
            "max_d1":   [float(x) for x in max_d1[:min(len(max_d1), L+1)]],
            "m_dinf":   fit_dinf,
            "ct_dinf":  {str(g): float(v) for g, v in ct_dinf.items()},
            "ct_d1":    {str(g): float(v) for g, v in ct_d1.items()},
        }

    r_gf = analyze_cols(G_gf)
    r_pr = analyze_cols(G_perp)
    res_perp_vals = [float(x) for x in cg_inf[:, 2] if x >= 0.0]
    return {
        "action": action_tag, "L": L, "eps": float(eps_val), "seed": int(seed), "hot_dev": hot_dev,
        "S_tree": float(sinfo[0]), "grad_inf": float(sinfo[1]), "n_newton": int(sinfo[2]),
        "max_plaq_dev_f": float(sinfo[4]), "n_src_links": len(src_links),
        "cg_iters_mean": float(np.mean(cg_inf[:, 0])), "cg_res_gf_max": float(np.max(cg_inf[:, 1])),
        "cg_res_perp_max": float(max(res_perp_vals)) if res_perp_vals else 0.0,
        "G_gf": r_gf, "G_perp": r_pr, "elapsed_s": round(time.time() - t0, 2),
    }


# ==================== EXP 1B: EXACT NON-GAUSSIAN CUBIC/QUARTIC REMAINDER & inf-MALA-TI ====================
def build_aligned_whitened_basis_44(c14, U_V, V_arr, Q_perp_I, grp="SU2"):
    """
    Build exact dense 3072x3072 Hessian H(U_V; V), Procrustes-aligned orthonormal basis Q_perp(V)
    matching Q_perp_I smoothly as V -> I, and exact symmetric inverse square root:
      L_V = Q_perp(V) * (Q_perp(V)^T H(V) Q_perp(V))^{-1/2}  [shape (3072, dp), dp=2352 (SU2) or 784 (U1)!]
    Also returns exact deterministic Tr(G_perp(V)) = sum(1 / ev) for exact 2-loop Haar trace!
    """
    lib = _get_l69()
    H = np.zeros((3072, 3072), dtype=np.float64)
    dg = np.zeros(2, dtype=np.float64)
    lib.wave69_extract_full_hess_44(_dp(c14), KP_SP, KP_TM, _dp(U_V), _dp(V_arr), 3e-5, _dp(H), _dp(dg))
    f0 = lib.eval_wave68_fiber_energy_and_grad(4, 4, 4, 4, _dp(c14), KP_SP, KP_TM, _dp(U_V), _dp(V_arr), None)

    if grp == "U1":
        # Cartan a = 3 subspace (indices 2, 5, 8, ..., 3071): dim = 1024, odd gauge = 240 -> dp = 784!
        idx3 = np.arange(2, 3072, 3)
        Q_odd_full = w66.build_odd_gauge_orbit_44(U_V) # (3072, 720)
        # Extract Cartan odd-site gauge columns (every 3rd column, restricted to idx3!)
        Q_odd_u1 = Q_odd_full[np.ix_(idx3, np.arange(2, 720, 3))] # (1024, 240)
        # Re-orthonormalize (exact for Abelian U_V!)
        Q_odd_u1, _ = np.linalg.qr(Q_odd_u1, mode="reduced")
        if Q_perp_I is None:
            # Build orthonormal complement of Q_odd_u1 in R^1024
            P = np.eye(1024) - Q_odd_u1 @ Q_odd_u1.T
            evp, Up = np.linalg.eigh(P)
            Q_sub = Up[:, evp > 0.5] # (1024, 784)
        else:
            Q_sub_I = Q_perp_I[idx3, :] # (1024, 784)
            M = Q_sub_I - Q_odd_u1 @ (Q_odd_u1.T @ Q_sub_I)
            Uu, _, Vtu = np.linalg.svd(M, full_matrices=False)
            Q_sub = Uu @ Vtu # exact Procrustes-aligned orthonormal basis!
        H_sub = H[np.ix_(idx3, idx3)]
        Hp = Q_sub.T @ (H_sub @ Q_sub)
        Hp = 0.5 * (Hp + Hp.T)
        ev, Uh = np.linalg.eigh(Hp)
        assert ev[0] > 0.5, f"Non-positive U1 H_perp min ev = {ev[0]}"
        S_inv_sqrt = (Uh * (1.0 / np.sqrt(ev))[None, :]) @ Uh.T
        L_sub = Q_sub @ S_inv_sqrt # (1024, 784)
        L_full = np.zeros((3072, 784), dtype=np.float64)
        L_full[idx3, :] = L_sub
        Q_full = np.zeros((3072, 784), dtype=np.float64)
        Q_full[idx3, :] = Q_sub
        return {
            "f0": float(f0), "L": np.ascontiguousarray(L_full), "Q_perp": Q_full,
            "ev_min": float(ev[0]), "ev_max": float(ev[-1]), "tr_G": float(np.sum(1.0 / ev)),
            "g0_inf": float(dg[0]), "hess_asym": float(dg[1]), "dp": 784,
        }
    else:
        Q_odd = w66.build_odd_gauge_orbit_44(U_V) # (3072, 720)
        if Q_perp_I is None:
            P = np.eye(3072) - Q_odd @ Q_odd.T
            evp, Up = np.linalg.eigh(P)
            Q_perp = Up[:, evp > 0.5] # (3072, 2352)
        else:
            M = Q_perp_I - Q_odd @ (Q_odd.T @ Q_perp_I)
            Uu, _, Vtu = np.linalg.svd(M, full_matrices=False)
            Q_perp = Uu @ Vtu # (3072, 2352) Procrustes-aligned!
        Hp = Q_perp.T @ (H @ Q_perp)
        Hp = 0.5 * (Hp + Hp.T)
        ev, Uh = np.linalg.eigh(Hp)
        assert ev[0] > 0.5, f"Non-positive SU2 H_perp min ev = {ev[0]}"
        S_inv_sqrt = (Uh * (1.0 / np.sqrt(ev))[None, :]) @ Uh.T
        L_full = Q_perp @ S_inv_sqrt # (3072, 2352)
        return {
            "f0": float(f0), "L": np.ascontiguousarray(L_full), "Q_perp": Q_perp,
            "ev_min": float(ev[0]), "ev_max": float(ev[-1]), "tr_G": float(np.sum(1.0 / ev)),
            "g0_inf": float(dg[0]), "hess_asym": float(dg[1]), "dp": 2352,
        }

def worker_exp1b_taylor_crn(args):
    """Coupled CRN Gaussian batch evaluating exact S_3, S_4, 2-loop cumulant, & b=16/32 IS check!"""
    c14, U_V, V_arr, f0_V, L_V, U_I, I_arr, f0_I, L_I, n_draw, b_list, seed = args
    lib = _get_l69()
    dp = L_V.shape[1]
    rng = np.random.default_rng(seed)
    W = rng.normal(size=(n_draw, dp))
    quad_ex = 0.5 * np.sum(W * W, axis=1)
    phi_V = np.ascontiguousarray(W @ L_V.T, dtype=np.float64)
    phi_I = np.ascontiguousarray(W @ L_I.T, dtype=np.float64)
    ba = np.ascontiguousarray(b_list, dtype=np.float64)
    nb = len(b_list)

    def eval_one(U0, Va, f0, phi):
        qfd = np.zeros(n_draw); s3 = np.zeros(n_draw); s4 = np.zeros(n_draw)
        rp  = np.zeros((n_draw, nb)); rm = np.zeros((n_draw, nb)); rh = np.zeros((n_draw, nb))
        lib.wave69_eval_taylor34_batch_44(_dp(c14), KP_SP, KP_TM, _dp(U0), _dp(Va), f0,
                                          n_draw, _dp(phi), _dp(quad_ex), 5e-3, nb, _dp(ba),
                                          _dp(qfd), _dp(s3), _dp(s4), _dp(rp), _dp(rm), _dp(rh))
        return qfd, s3, s4, rp, rm, rh

    qV, s3V, s4V, rpV, rmV, rhV = eval_one(U_V, V_arr, f0_V, phi_V)
    qI, s3I, s4I, rpI, rmI, rhI = eval_one(U_I, I_arr, f0_I, phi_I)
    return {
        "quad_err_V": float(np.max(np.abs(qV - quad_ex) / np.maximum(1.0, quad_ex))),
        "quad_err_I": float(np.max(np.abs(qI - quad_ex) / np.maximum(1.0, quad_ex))),
        "s3V_rms": float(np.sqrt(np.mean(s3V**2))), "s3I_rms": float(np.sqrt(np.mean(s3I**2))),
        "s4V_mean": float(np.mean(s4V)), "s4I_mean": float(np.mean(s4I)),
        "s4V_rms": float(np.sqrt(np.mean(s4V**2))), "s4I_rms": float(np.sqrt(np.mean(s4I**2))),
        "d_s4": float(np.mean(s4V - s4I)),
        "d_s3sq": float(np.mean(s3V**2 - s3I**2)),
        "c2loop": float(np.mean((s4V - 0.5*s3V**2) - (s4I - 0.5*s3I**2))),
        # Exact antithetic log-mean-exp per b (for b=16, 32 IS cross-check!)
        "is_log_V": [float(np.log(np.mean(0.5*(np.exp(-rpV[:, i]) + np.exp(-rmV[:, i]))))) for i in range(nb)],
        "is_log_I": [float(np.log(np.mean(0.5*(np.exp(-rpI[:, i]) + np.exp(-rmI[:, i]))))) for i in range(nb)],
        "d_rhaar_b": [float(np.mean(rhV[:, i] - rhI[:, i])) for i in range(nb)],
    }

def worker_exp1b_mala_ti_chain(args):
    """One independent chain running all 5 Gauss-Legendre nodes of coupled inf-MALA-TI for (V, I, b)!"""
    c14, U_V, V_arr, f0_V, L_V, U_I, I_arr, f0_I, L_I, b_val, dt, n_therm, n_meas, n_skip, seed = args
    lib = _get_l69()
    dp = L_V.shape[1]
    dR_nodes = np.zeros(5, dtype=np.float64)
    dH_nodes = np.zeros(5, dtype=np.float64)
    accs_V = []; accs_I = []; accs_B = []; max_angs = []; wdiffs = []
    for q in range(5):
        out = np.zeros(12, dtype=np.float64)
        lib.wave69_coupled_mala_ti_44(
            _dp(c14), KP_SP, KP_TM,
            _dp(U_V), _dp(V_arr), f0_V, _dp(L_V),
            _dp(U_I), _dp(I_arr), f0_I, _dp(L_I),
            dp, b_val, float(GL5_NODES[q]), dt, n_therm, n_meas, n_skip,
            int(seed + 1000 * q), _dp(out)
        )
        dR_nodes[q] = out[0]
        dH_nodes[q] = out[3]
        accs_V.append(out[6]); accs_I.append(out[7]); accs_B.append(out[8])
        max_angs.append(max(out[9], out[10])); wdiffs.append(out[11])
    dGamma_act = float(np.dot(GL5_WTS, dR_nodes))
    dGamma_haar_avg = float(np.dot(GL5_WTS, dH_nodes))
    return {
        "dGamma_act": dGamma_act, "dGamma_haar": dGamma_haar_avg,
        "dR_nodes": [float(x) for x in dR_nodes],
        "acc_V": float(np.mean(accs_V)), "acc_I": float(np.mean(accs_I)), "acc_both": float(np.mean(accs_B)),
        "max_ang": float(max(max_angs)), "rms_wdiff": float(np.mean(wdiffs)),
    }

def compute_unit_sphere_op_norms_44(c14, U_V, V_arr, f0_V, Q_perp, grp="SU2", seed=69123):
    """
    Deterministic operator-size diagnostics for S_3(v), S_4(v) on unit vectors ||v||_2 = 1 in H_perp:
      1. Single-link projected unit vectors e_{e,a}^perp / ||e_{e,a}^perp|| (exact local cubic/quartic bound!)
      2. Random unit vectors in H_perp & normalized lowest/highest Hessian directions!
    """
    lib = _get_l69()
    rng = np.random.default_rng(seed)
    dp = Q_perp.shape[1]
    vecs = []
    # 1. Sample 64 local projected unit vectors (single link perturbations projected to H_perp!)
    idx_cand = np.arange(2, 3072, 3) if grp == "U1" else np.arange(0, 3072, 12)
    step = max(1, len(idx_cand) // 64)
    for ii in idx_cand[::step][:64]:
        v = Q_perp @ Q_perp[ii, :]
        vn = float(np.linalg.norm(v))
        if vn > 1e-8:
            vecs.append(v / vn)
    # 2. Sample 64 random delocalized unit vectors in H_perp
    for _ in range(64):
        z = rng.normal(size=dp); z /= np.linalg.norm(z)
        vecs.append(Q_perp @ z)
    V_mat = np.ascontiguousarray(np.array(vecs, dtype=np.float64))
    n = len(vecs)
    qfd = np.zeros(n); s3 = np.zeros(n); s4 = np.zeros(n)
    b_d = np.array([16.0]); rp = np.zeros(n); rm = np.zeros(n); rh = np.zeros(n)
    lib.wave69_eval_taylor34_batch_44(_dp(c14), KP_SP, KP_TM, _dp(U_V), _dp(V_arr), f0_V,
                                      n, _dp(V_mat), None, 2e-2, 1, _dp(b_d),
                                      _dp(qfd), _dp(s3), _dp(s4), _dp(rp), _dp(rm), _dp(rh))
    n_loc = n - 64
    return {
        "S3_loc_unit_max": float(np.max(np.abs(s3[:n_loc]))),
        "S4_loc_unit_max": float(np.max(np.abs(s4[:n_loc]))),
        "S3_rand_unit_max": float(np.max(np.abs(s3[n_loc:]))),
        "S4_rand_unit_max": float(np.max(np.abs(s4[n_loc:]))),
    }


# ==================== EXP 2: AUTONOMOUS b_0 = 8.0 RP-S_ref+ CASCADE & 6^3 EXIT ====================
def run_rp8_step_parallel(pool, grp, is_w, c_cur, step, seed_base, nth=20, nms=20):
    bs_ir, bt_ir = w66.ir_stiffness_14(c_cur)
    b_eff = 0.5 * (bs_ir + bt_ir)
    kp_sp, kp_tm = 12.0 * b_eff, (16.0 / 3.0) * b_eff
    eps_rw = min(1.2, 1.35 / math.sqrt(max(b_eff, 0.25)))
    jobs = [(8, grp, is_w, c_cur.tolist(), kp_sp, kp_tm, nth, nms, 2, eps_rw, 2,
             seed_base + step * 30 + c) for c in range(12)]
    outs = list(pool.map(w66.worker_exp2_rg_step, jobs))
    Gs = [x[0] for x in outs]; vs = [x[1] for x in outs]; dgs = np.array([x[2] for x in outs])
    Gm = np.mean(Gs, axis=0); vm = np.mean(vs, axis=0)
    fit_cols = list(range(8))
    b_next_20 = w66.fit_sd_subset(Gm, vm, fit_cols)
    c_next = w66.clamp_rp14(b_next_20[:14], "rp8")
    fl_s, fl_t = w66.positivity_floors_14(c_next)
    bs_n, bt_n = w66.ir_stiffness_14(c_next)
    b_n = 0.5 * (bs_n + bt_n)
    # Jackknife SE across 12 independent chains
    Gsum = np.sum(Gs, axis=0); vsum = np.sum(vs, axis=0)
    b_jk = []
    for i in range(12):
        bj = w66.fit_sd_subset((Gsum - Gs[i]) / 11.0, (vsum - vs[i]) / 11.0, fit_cols)[:14]
        cj = w66.clamp_rp14(bj, "rp8")
        s1, t1 = w66.ir_stiffness_14(cj)
        b_jk.append(0.5 * (s1 + t1))
    b_se = math.sqrt(11.0 / 12.0 * float(np.sum((np.array(b_jk) - np.mean(b_jk)) ** 2)))
    oob_s = w66.rel_oob_20(Gm, vm, np.r_[c_next, np.zeros(6)], list(range(20)))
    max_cd = float(np.max(np.abs(c_next[2:8])))
    usp = w66.su2_u1(max(0.005, c_next[0]))
    utm = w66.su2_u1(max(0.005, c_next[1]))
    rec = {
        "step": int(step), "b_in": float(b_eff), "b_out": [float(b_n), float(b_se)],
        "db_step": float(b_eff - b_n),
        "bs_ir": float(bs_n), "bt_ir": float(bt_n),
        "bs_plaq": float(c_next[0]), "bt_plaq": float(c_next[1]), "R_tm_long": float(c_next[7]),
        "fl_s": float(fl_s), "fl_t": float(fl_t),
        "time_site_rp_exact": bool(c_next[7] >= -1e-15),
        "positivity_ok": bool(fl_s > 0.0 and fl_t > 0.0),
        "oob20": float(oob_s), "max_abs_cD": max_cd,
        "5u_sp": float(5.0 * usp), "5u_tm": float(5.0 * utm),
        "mh_acc": float(np.mean(dgs[:, 4])), "pc_sp": float(np.mean(dgs[:, 2])), "pc_tm": float(np.mean(dgs[:, 3])),
        "c8_out": [float(x) for x in c_next[:8]],
    }
    return c_next, rec


# ==================== MAIN ORCHESTRATOR ====================
def main():
    t_start = time.time()
    print("=" * 116, flush=True)
    print("WAVE 69 MECHANISM DISCOVERY LAB (Route F — Agent 6)", flush=True)
    print("  EXP 1A: Exact Deterministic Fiber Green's Function [H_fiber(V)]^{-1}, m_Green, & ||b G||_{l1->l1} (L=4..16)", flush=True)
    print("  EXP 1B: Exact Cubic/Quartic Operator Norms & Finite-b O(1/b) Non-Gaussian Remainder via Coupled inf-MALA-TI", flush=True)
    print("  EXP 2 : Autonomous b_0 = 8.0 Deep Weak-Coupling RG Cascade on RP-S_ref+ -> 6^3 Deep Strong-Coupling Exit", flush=True)
    print("=" * 116, flush=True)

    # ==================== PHASE 0: IRONCLAD SELF-TESTS ====================
    t0 = time.time()
    lib = _get_l69()
    rng0 = np.random.default_rng(690001)

    # ST1_SPARSE_PPERP_VS_DENSE & ST1_DEXP_T_GRAD_FD
    V_test = w67.build_bg_exact_eps(2, "RAND", 0.20, 6901)
    U_test = np.zeros((1024, 4), dtype=np.float64)
    sinfo4 = np.zeros(6, dtype=np.float64)
    lib.wave69_newton_cg_saddle(4, _dp(RAY_R14), KP_SP, KP_TM, _dp(V_test), None, 14, 1e-13, _dp(U_test), _dp(sinfo4))
    v_rand = rng0.normal(size=3072)
    phi_rand = 0.25 * rng0.normal(size=3072)
    vp_sparse = np.zeros(3072, dtype=np.float64)
    p0_errs = np.zeros(4, dtype=np.float64)
    lib.wave69_test_sparse_pperp_and_dexp(_dp(RAY_R14), KP_SP, KP_TM, _dp(U_test), _dp(V_test), _dp(v_rand), _dp(phi_rand), _dp(vp_sparse), _dp(p0_errs))
    Q_odd_4 = w66.build_odd_gauge_orbit_44(U_test)
    vp_dense = v_rand - Q_odd_4 @ (Q_odd_4.T @ v_rand)
    pperp_vs_dense_err = float(np.max(np.abs(vp_sparse - vp_dense)))

    # ST1_NEWTON_SADDLE_44_64: verify exact 6^4 saddle too!
    V_test6 = w67.build_bg_exact_eps(3, "RAND", 0.20, 6902)
    U_test6 = np.zeros((4 * (6**4), 4), dtype=np.float64)
    sinfo6  = np.zeros(6, dtype=np.float64)
    lib.wave69_newton_cg_saddle(6, _dp(RAY_RP8), KP_SP, KP_TM, _dp(V_test6), None, 14, 1e-12, _dp(U_test6), _dp(sinfo6))

    # ST1_FULL_HESS44_SYM_GAUGE: verify wave69_extract_full_hess_44 against Wave 68 matvec & H*J_odd = 0
    H_test = np.zeros((3072, 3072), dtype=np.float64)
    h_dg   = np.zeros(2, dtype=np.float64)
    lib.wave69_extract_full_hess_44(_dp(RAY_R14), KP_SP, KP_TM, _dp(U_test), _dp(V_test), 3e-5, _dp(H_test), _dp(h_dg))
    hj_err = float(np.max(np.abs(H_test @ Q_odd_4)))
    g0_z = np.zeros(3072); mv_w68 = np.zeros(3072)
    lib.eval_wave68_fiber_energy_and_grad(4, 4, 4, 4, _dp(RAY_R14), KP_SP, KP_TM, _dp(U_test), _dp(V_test), _dp(g0_z))
    vn_u = v_rand / np.linalg.norm(v_rand)
    lib.eval_wave68_fiber_hess_matvec_g0(4, 4, 4, 4, _dp(RAY_R14), KP_SP, KP_TM, _dp(U_test), _dp(V_test), _dp(g0_z), _dp(vn_u), 3e-5, 4, _dp(mv_w68))
    hess_mv_err = float(np.max(np.abs(H_test @ vn_u - mv_w68)))

    # ST1_GREENS_BLOCH_VS_CG_44: compare 3D-Bloch inverse vs exact 4D CG AND exact xi-invariance of G_perp!
    V_sav4 = w67.build_bg_exact_eps(2, "SAVVIDY", 0.20, 6903)
    U_sav4 = np.zeros((1024, 4), dtype=np.float64); si_sav4 = np.zeros(6)
    lib.wave69_newton_cg_saddle(4, _dp(RAY_R14), KP_SP, KP_TM, _dp(V_sav4), None, 14, 1e-13, _dp(U_sav4), _dp(si_sav4))
    src_p0 = np.array([0, 1, 2, 12, 13, 14], dtype=np.int32)
    Gg1 = np.zeros((6, 3072)); Gp1 = np.zeros((6, 3072)); ci1 = np.zeros((6, 3))
    Gg2 = np.zeros((6, 3072)); Gp2 = np.zeros((6, 3072)); ci2 = np.zeros((6, 3))
    lib.wave69_solve_greens_cols(4, _dp(RAY_R14), KP_SP, KP_TM, _dp(U_sav4), _dp(V_sav4), 1.0, 6, _ip(src_p0), 1e-11, 200, 4, _dp(Gg1), _dp(Gp1), _dp(ci1))
    lib.wave69_solve_greens_cols(4, _dp(RAY_R14), KP_SP, KP_TM, _dp(U_sav4), _dp(V_sav4), 2.0, 6, _ip(src_p0), 1e-11, 200, 4, _dp(Gg2), _dp(Gp2), _dp(ci2))
    xi_invar_err = float(np.max(np.abs(Gp1 - Gp2)))
    # Cross-check against direct dense matrix inversion on 4^4 AND against 3D-Bloch l1 norm!
    H_sav4 = np.zeros((3072, 3072)); d_sav4 = np.zeros(2)
    lib.wave69_extract_full_hess_44(_dp(RAY_R14), KP_SP, KP_TM, _dp(U_sav4), _dp(V_sav4), 3e-5, _dp(H_sav4), _dp(d_sav4))
    bloch_sav4 = worker_exp1a_bloch(("RP14", 4, 0.20, 1.0))
    # Compare CG G_perp against dense pseudoinverse P_perp (H + J_odd J_odd^T)^{-1}
    Q_odd_s4 = w66.build_odd_gauge_orbit_44(U_sav4)
    P_p_s4 = np.eye(3072) - Q_odd_s4 @ Q_odd_s4.T
    # Solve (H + Q_odd Q_odd^T)^{-1} and project P_perp -> exact H^+ P_perp!
    E6 = np.zeros((3072, 6)); E6[src_p0, np.arange(6)] = 1.0
    Gp_dense = P_p_s4 @ np.linalg.solve(H_sav4 + Q_odd_s4 @ Q_odd_s4.T, E6)
    gp_vs_dense_err = float(np.max(np.abs(Gp1.T - Gp_dense)))
    # Also verify 3D-Bloch l1_entry_max on SAVVIDY L=4 matches dense G_perp l1_entry_max!
    bloch_flat4 = worker_exp1a_bloch(("RP14", 4, 0.0, 1.0))
    # Check flat 4^4 dense G_perp l1_entry_max vs bloch_flat4!
    V_id2 = np.zeros((64, 4)); V_id2[:, 0] = 1.0
    U_id4 = np.zeros((1024, 4)); U_id4[:, 0] = 1.0
    H_id4 = np.zeros((3072, 3072)); d_id4 = np.zeros(2)
    lib.wave69_extract_full_hess_44(_dp(RAY_R14), KP_SP, KP_TM, _dp(U_id4), _dp(V_id2), 3e-5, _dp(H_id4), _dp(d_id4))
    Q_odd_id = w66.build_odd_gauge_orbit_44(U_id4)
    P_p_id = np.eye(3072) - Q_odd_id @ Q_odd_id.T
    Gp_id_dense = P_p_id @ np.linalg.inv(H_id4 + Q_odd_id @ Q_odd_id.T) @ P_p_id
    l1_id_dense = float(np.max(np.sum(np.abs(Gp_id_dense), axis=1)))
    bloch_vs_dense_l1_err = abs(l1_id_dense - bloch_flat4["G_perp"]["l1_entry_max"])

    # ST1_TAYLOR34_AND_U1_EVEN: verify f''(0)==phi^T H phi, S_3(phi; I)==0 on U(1), step-halving h=5e-3 vs 2.5e-3
    b_id_su2 = build_aligned_whitened_basis_44(RAY_RP8, U_id4, V_id2, None, "SU2")
    b_id_u1  = build_aligned_whitened_basis_44(RAY_RP8, U_id4, V_id2, None, "U1")
    w_t_u1  = rng0.normal(size=(4, 784)); phi_t_u1  = np.ascontiguousarray(w_t_u1 @ b_id_u1["L"].T)
    w_t_su2 = rng0.normal(size=(4, 2352)); phi_t_su2 = np.ascontiguousarray(w_t_su2 @ b_id_su2["L"].T)
    qex_u1  = 0.5 * np.sum(w_t_u1**2, axis=1); qex_su2 = 0.5 * np.sum(w_t_su2**2, axis=1)
    q1=np.zeros(4); s3a=np.zeros(4); s4a=np.zeros(4); b_d=np.array([32.0]); rp=np.zeros(4); rm=np.zeros(4); rh=np.zeros(4)
    lib.wave69_eval_taylor34_batch_44(_dp(RAY_RP8), KP_SP, KP_TM, _dp(U_id4), _dp(V_id2), 0.0, 4, _dp(phi_t_u1), _dp(qex_u1), 5e-3, 1, _dp(b_d), _dp(q1), _dp(s3a), _dp(s4a), _dp(rp), _dp(rm), _dp(rh))
    u1_s3_flat_max = float(np.max(np.abs(s3a)))
    q2=np.zeros(4); s3b=np.zeros(4); s4b=np.zeros(4); q3=np.zeros(4); s3c=np.zeros(4); s4c=np.zeros(4)
    lib.wave69_eval_taylor34_batch_44(_dp(RAY_RP8), KP_SP, KP_TM, _dp(U_id4), _dp(V_id2), 0.0, 4, _dp(phi_t_su2), _dp(qex_su2), 5e-3,   1, _dp(b_d), _dp(q2), _dp(s3b), _dp(s4b), _dp(rp), _dp(rm), _dp(rh))
    lib.wave69_eval_taylor34_batch_44(_dp(RAY_RP8), KP_SP, KP_TM, _dp(U_id4), _dp(V_id2), 0.0, 4, _dp(phi_t_su2), _dp(qex_su2), 2.5e-3, 1, _dp(b_d), _dp(q3), _dp(s3c), _dp(s4c), _dp(rp), _dp(rm), _dp(rh))
    quad_fd_err = float(np.max(np.abs(q2 - qex_su2) / qex_su2))
    s3_h_err    = float(np.max(np.abs(s3b - s3c) / np.maximum(1.0, np.abs(s3c))))
    s4_h_err    = float(np.max(np.abs(s4b - s4c) / np.maximum(1.0, np.abs(s4c))))

    # ST1_INF_MALA_LAM0_EXACT: at lambda = 0, inf-MALA acceptance MUST be identically 1.000000!
    out_lam0 = np.zeros(12, dtype=np.float64)
    lib.wave69_coupled_mala_ti_44(_dp(RAY_RP8), KP_SP, KP_TM,
                                  _dp(U_id4), _dp(V_id2), 0.0, _dp(b_id_su2["L"]),
                                  _dp(U_id4), _dp(V_id2), 0.0, _dp(b_id_su2["L"]),
                                  2352, 8.0, 0.0, 0.50, 10, 40, 1, 69099, _dp(out_lam0))
    lam0_acc_err = abs(1.0 - out_lam0[6]) + abs(1.0 - out_lam0[7])

    # ST2_RP8_CLAMP_POS_RP: verify clamp_rp14("rp8") guarantees R_tm_long >= 0 & positive floors
    c_bad = np.array([1.0, 0.8, -0.2, -0.3, -0.2, -0.2, -0.2, -0.05, 0.1, 0.1, 0.1, 0.1, 0.1, 0.1])
    c_fix = w66.clamp_rp14(c_bad, "rp8")
    fls_f, flt_f = w66.positivity_floors_14(c_fix)

    p0_checks = {
        "ST1_SPARSE_PPERP_VS_DENSE": {"pass": bool(pperp_vs_dense_err < 1e-12 and p0_errs[0] < 1e-11 and p0_errs[1] < 1e-12 and p0_errs[3] < 1e-13),
                                      "vs_dense": pperp_vs_dense_err, "JT_vperp": float(p0_errs[0]), "idem": float(p0_errs[1]), "JTJ_err": float(p0_errs[3])},
        "ST1_DEXP_T_GRAD_FD":        {"pass": bool(p0_errs[2] < 1e-9), "rel_fd_err": float(p0_errs[2])},
        "ST1_NEWTON_SADDLE_44_64":   {"pass": bool(sinfo4[1] < 1e-12 and sinfo6[1] < 1e-11),
                                      "g44": float(sinfo4[1]), "it44": int(sinfo4[2]), "g64": float(sinfo6[1]), "it64": int(sinfo6[2])},
        "ST1_FULL_HESS44_SYM_GAUGE": {"pass": bool(h_dg[1] < 1e-10 and hj_err < 1e-10 and hess_mv_err < 1e-9),
                                      "asym": float(h_dg[1]), "HJ_odd": hj_err, "mv_err": hess_mv_err},
        "ST1_GREENS_BLOCH_VS_CG_44": {"pass": bool(xi_invar_err < 1e-9 and gp_vs_dense_err < 1e-9 and bloch_vs_dense_l1_err < 1e-9 and float(np.max(ci1[:, 2])) < 1e-9),
                                      "xi_invar": xi_invar_err, "gp_vs_dense": gp_vs_dense_err,
                                      "bloch_vs_dense_l1": bloch_vs_dense_l1_err, "res_perp": float(np.max(ci1[:, 2]))},
        "ST1_TAYLOR34_AND_U1_EVEN":  {"pass": bool(u1_s3_flat_max < 1e-10 and quad_fd_err < 1e-9 and s3_h_err < 1e-4 and s4_h_err < 1e-3),
                                      "u1_s3_flat": u1_s3_flat_max, "quad_err": quad_fd_err, "s3_herr": s3_h_err, "s4_herr": s4_h_err},
        "ST1_INF_MALA_LAM0_EXACT":   {"pass": bool(lam0_acc_err < 1e-15), "acc_V": float(out_lam0[6]), "acc_I": float(out_lam0[7])},
        "ST2_RP8_CLAMP_POS_RP":      {"pass": bool(c_fix[7] >= 0.0 and fls_f > 0.0 and flt_f > 0.0 and np.max(np.abs(c_fix[8:])) == 0.0),
                                      "fl_s": float(fls_f), "fl_t": float(flt_f), "R_tm_lg": float(c_fix[7])},
    }
    all_p0 = all(v["pass"] for v in p0_checks.values())
    print(f"\n[PHASE 0 SELF-TESTS ({len(p0_checks)} checks, {time.time()-t0:.1f}s)] ALL_PASS = {all_p0}", flush=True)
    for k, v in p0_checks.items():
        print(f"  {k:26s}: {'PASS' if v['pass'] else 'FAIL'} | { {kk: (round(vv, 12) if isinstance(vv, float) else vv) for kk, vv in v.items() if kk != 'pass'} }", flush=True)
    assert all_p0, "Phase 0 self-test FAILED!"

    results = {
        "meta": {
            "wave": 69, "date": "2026-12-26",
            "epistemic_status": {
                "exp1a": "DETERMINISTIC LINEAR-ALGEBRA BENCHMARK (ZERO MC NOISE)",
                "exp1b": "DETERMINISTIC + COUPLED inf-MALA-TI EMPIRICAL DIAGNOSTIC",
                "exp2":  "EMPIRICAL DIAGNOSTIC (ZERO Rayleigh gap-lower-bound claims per OpenAI #218)",
            },
            "lean_status": "PAUSED at 3,453 / 3,453 locked across 241 audited files",
        },
        "phase0_self_tests": p0_checks,
    }
    def save_json():
        with open(OUT_JSON, "w") as f:
            json.dump(results, f, indent=2)
    save_json()

    mp_ctx = multiprocessing.get_context("spawn")
    with ProcessPoolExecutor(max_workers=12, mp_context=mp_ctx) as pool:

        # ==============================================================================
        # EXP 1A-i — EXACT 3D-BLOCH FIBER PROPAGATOR (L = 4, 6, 8, 12, 16; FLAT & SAVVIDY)
        # ==============================================================================
        print("\n" + "=" * 116, flush=True)
        print("EXP 1A-i: EXACT DETERMINISTIC 3D-BLOCH FIBER GREEN'S FUNCTION (L = 4, 6, 8, 12, 16; ZERO MC NOISE!)", flush=True)
        print("=" * 116, flush=True)
        t1a = time.time()
        jobs_bloch = []
        for act in ("RP8+", "RP14"):
            for L in (4, 6, 8, 12, 16):
                for ev in (0.0, 0.10, 0.20, 0.30):
                    if L == 16 and ev not in (0.0, 0.30):
                        continue
                    jobs_bloch.append((act, L, ev, 1.0))
        exp1a_bloch = {}
        for r in pool.map(worker_exp1a_bloch, jobs_bloch):
            key = f"{r['action']}_L{r['L']}_eps{r['eps']:.2f}"
            exp1a_bloch[key] = r
            gf = r["G_gf"]; gp = r["G_perp"]
            print(f"  {key:20s} | l1(entry/op): GF=({gf['l1_entry_max']:6.3f}/{gf['l1_linkop_max']:6.3f}) "
                  f"PERP=({gp['l1_entry_max']:6.3f}/{gp['l1_linkop_max']:6.3f}) | "
                  f"m_Green(dinf/axis): GF=({gf['m_dinf']['m_cosh']:.3f}/{gf['m_axis']['m_cosh']:.3f}) "
                  f"PERP=({gp['m_dinf']['m_cosh']:.3f}/{gp['m_axis']['m_cosh']:.3f}) | "
                  f"CT(0.50)=({gf['ct_dinf']['0.5']:6.2f}/{gp['ct_dinf']['0.5']:6.2f}) | {r['elapsed_s']:.1f}s", flush=True)
        print(f"  [EXP 1A-i done in {time.time()-t1a:.1f}s]", flush=True)
        results["exp1a_bloch_exact"] = exp1a_bloch
        save_json()

        # ==============================================================================
        # EXP 1A-ii — FULL 4D NON-ABELIAN RANDOM SMALL-FIELD CG GREEN'S FUNCTION (L = 4, 6, 8)
        # ==============================================================================
        print("\n" + "=" * 116, flush=True)
        print("EXP 1A-ii: EXACT SPARSE-CG FIBER PROPAGATOR ON FULL NON-ABELIAN SU(2) RAND BACKGROUNDS (L = 4, 6, 8; eps = 0..0.30)", flush=True)
        print("=" * 116, flush=True)
        t1a2 = time.time()
        exp1a_cg = {}
        for act in ("RP8+", "RP14"):
            for L, n_seeds in [(4, 3), (6, 2), (8, 2)]:
                jobs_batch = [(act, L, ev, 691000 + L*100 + int(round(ev*100))*10 + s, 1.0)
                              for ev in (0.10, 0.20, 0.30) for s in range(n_seeds)]
                res_batch = list(pool.map(worker_exp1a_rand_cg, jobs_batch))
                for ev in (0.10, 0.20, 0.30):
                    sub = [r for r in res_batch if abs(r["eps"] - ev) < 1e-6]
                    key = f"{act}_L{L}_RAND_eps{ev:.2f}"
                    exp1a_cg[key] = {
                        "runs": sub,
                        "max_grad_inf": max(r["grad_inf"] for r in sub),
                        "max_cg_res_perp": max(r["cg_res_perp_max"] for r in sub),
                        "gf_l1_entry_max": max(r["G_gf"]["l1_entry_max"] for r in sub),
                        "gf_l1_op_max":    max(r["G_gf"]["l1_linkop_max"] for r in sub),
                        "pr_l1_entry_max": max(r["G_perp"]["l1_entry_max"] for r in sub),
                        "pr_l1_op_max":    max(r["G_perp"]["l1_linkop_max"] for r in sub),
                        "gf_m_dinf_min":   min(r["G_gf"]["m_dinf"]["m_cosh"] for r in sub),
                        "pr_m_dinf_min":   min(r["G_perp"]["m_dinf"]["m_cosh"] for r in sub),
                        "gf_ct05_max":     max(r["G_gf"]["ct_dinf"]["0.5"] for r in sub),
                        "pr_ct05_max":     max(r["G_perp"]["ct_dinf"]["0.5"] for r in sub),
                    }
                    s0 = exp1a_cg[key]
                    print(f"  {key:24s} | g_sad<={s0['max_grad_inf']:.1e} res<={s0['max_cg_res_perp']:.1e} | "
                          f"max l1(en/op): GF=({s0['gf_l1_entry_max']:6.3f}/{s0['gf_l1_op_max']:6.3f}) "
                          f"PERP=({s0['pr_l1_entry_max']:6.3f}/{s0['pr_l1_op_max']:6.3f}) | "
                          f"min m_Green: GF={s0['gf_m_dinf_min']:.3f} PERP={s0['pr_m_dinf_min']:.3f} | "
                          f"CT(0.50)=({s0['gf_ct05_max']:6.2f}/{s0['pr_ct05_max']:6.2f})", flush=True)
        print(f"  [EXP 1A-ii done in {time.time()-t1a2:.1f}s]", flush=True)
        results["exp1a_rand_cg_exact"] = exp1a_cg
        save_json()

        # ==============================================================================
        # EXP 1B — EXACT NON-GAUSSIAN CUBIC/QUARTIC REMAINDER & O(1/b) 2-LOOP DECAY (4^4->2^4)
        # ==============================================================================
        print("\n" + "=" * 116, flush=True)
        print("EXP 1B: NON-GAUSSIAN CUBIC/QUARTIC REMAINDER R_{>=3}(V; b) & O(1/b) 2-LOOP SCALING (4^4->2^4, b=6,8,12,16)", flush=True)
        print("=" * 116, flush=True)
        t1b = time.time()
        b_scan = [6.0, 8.0, 12.0, 16.0]
        exp1b_out = {}

        # Prebuild backgrounds on 2^4
        V_I      = np.zeros((64, 4), dtype=np.float64); V_I[:, 0] = 1.0
        U_I      = np.zeros((1024, 4), dtype=np.float64); U_I[:, 0] = 1.0
        V_sav005 = w67.build_bg_exact_eps(2, "SAVVIDY", 0.05, 6920)
        V_sav010 = w67.build_bg_exact_eps(2, "SAVVIDY", 0.10, 6921)
        V_su2r10 = w67.build_bg_exact_eps(2, "RAND",    0.10, 6922)
        V_u1r10  = w68.build_u1_bg_exact_eps(2, 0.10, 6923)

        bg_specs_by_act = {
            "RP8+": [
                ("SAV005_SU2", V_sav005, "SU2", 0.05),
                ("SAV005_U1",  V_sav005, "U1",  0.05),
                ("SAV010_SU2", V_sav010, "SU2", 0.10),
                ("SAV010_U1",  V_sav010, "U1",  0.10),
                ("RAND10_SU2", V_su2r10, "SU2", 0.10),
                ("RAND10_U1",  V_u1r10,  "U1",  0.10),
            ],
            "RP14": [
                ("SAV005_SU2", V_sav005, "SU2", 0.05),
                ("SAV005_U1",  V_sav005, "U1",  0.05),
                ("RAND10_SU2", V_su2r10, "SU2", 0.10),
                ("RAND10_U1",  V_u1r10,  "U1",  0.10),
            ],
        }

        for act in ("RP8+", "RP14"):
            c14 = RAY_RP8 if act == "RP8+" else RAY_R14
            base_I_su2 = build_aligned_whitened_basis_44(c14, U_I, V_I, None, "SU2")
            base_I_u1  = build_aligned_whitened_basis_44(c14, U_I, V_I, None, "U1")
            op_I_su2   = compute_unit_sphere_op_norms_44(c14, U_I, V_I, 0.0, base_I_su2["Q_perp"], "SU2", 69300)
            op_I_u1    = compute_unit_sphere_op_norms_44(c14, U_I, V_I, 0.0, base_I_u1["Q_perp"],  "U1",  69301)
            exp1b_out[act] = {
                "flat_ref": {
                    "SU2": {"ev_min": base_I_su2["ev_min"], "ev_max": base_I_su2["ev_max"], "tr_G": base_I_su2["tr_G"], "op_norms": op_I_su2},
                    "U1":  {"ev_min": base_I_u1["ev_min"],  "ev_max": base_I_u1["ev_max"],  "tr_G": base_I_u1["tr_G"],  "op_norms": op_I_u1},
                },
                "backgrounds": {},
            }
            for btag, V_bg, grp, ev in bg_specs_by_act[act]:
                U_V = np.zeros((1024, 4), dtype=np.float64); si_v = np.zeros(6)
                lib.wave69_newton_cg_saddle(4, _dp(c14), KP_SP, KP_TM, _dp(V_bg), None, 14, 1e-13, _dp(U_V), _dp(si_v))
                base_I = base_I_su2 if grp == "SU2" else base_I_u1
                base_V = build_aligned_whitened_basis_44(c14, U_V, V_bg, base_I["Q_perp"], grp)
                op_V   = compute_unit_sphere_op_norms_44(c14, U_V, V_bg, base_V["f0"], base_V["Q_perp"], grp, 69310 + len(exp1b_out[act]["backgrounds"]))
                S_tree = float(base_V["f0"])
                # Exact deterministic 2-loop Haar trace shift: (1/3) * (Tr(G_perp(V)) - Tr(G_perp(I))) [0 for U(1)!]
                c2_haar_det = (1.0 / 3.0) * (base_V["tr_G"] - base_I["tr_G"]) if grp == "SU2" else 0.0

                # 1. Exact coupled CRN Gaussian draws for S_3, S_4 & exact 2-loop cumulant c_{2-loop} (12 x 600 = 7,200 draws!)
                t_jobs = [(c14, U_V, V_bg, S_tree, base_V["L"], U_I, V_I, 0.0, base_I["L"],
                           600, [16.0, 32.0], 694000 + (0 if act=="RP8+" else 5000) + len(exp1b_out[act]["backgrounds"])*100 + c)
                          for c in range(12)]
                t_res = list(pool.map(worker_exp1b_taylor_crn, t_jobs))
                c2_ms   = w66.mean_se([r["c2loop"] for r in t_res])
                ds4_ms  = w66.mean_se([r["d_s4"]   for r in t_res])
                ds3_ms  = w66.mean_se([-0.5 * r["d_s3sq"] for r in t_res])
                s3V_rms = float(np.mean([r["s3V_rms"] for r in t_res]))
                s4V_mn  = float(np.mean([r["s4V_mean"] for r in t_res]))
                s4V_rms = float(np.mean([r["s4V_rms"] for r in t_res]))
                # Direct antithetic IS at b=32 (cross-check on SAV005_SU2 & SAV005_U1!)
                is32_ms = w66.mean_se([-(r["is_log_V"][1] - r["is_log_I"][1]) for r in t_res])

                # 2. Exact finite-b coupled 5-point Gauss-Legendre inf-MALA-TI across b = 6, 8, 12, 16!
                b_results = {}
                b_list_run = [6.0, 8.0, 12.0, 16.0]
                if act == "RP8+" and btag in ("SAV005_SU2", "SAV005_U1"):
                    b_list_run = [6.0, 8.0, 12.0, 16.0, 32.0] # include b=32 for Phase 0 TI vs IS cross-check!
                for bv in b_list_run:
                    # Tune inf-MALA dt for ~92-98% simultaneous acceptance!
                    dt_use = 0.55 if grp == "U1" else (0.30 if bv <= 6.5 else (0.40 if bv <= 8.5 else 0.55))
                    nth_m, nms_m = (80, 220) if act == "RP8+" else (60, 160)
                    m_jobs = [(c14, U_V, V_bg, S_tree, base_V["L"], U_I, V_I, 0.0, base_I["L"],
                               bv, dt_use, nth_m, nms_m, 2,
                               695000 + (0 if act=="RP8+" else 10000) + len(exp1b_out[act]["backgrounds"])*500 + int(bv)*20 + c)
                              for c in range(12)]
                    m_res = list(pool.map(worker_exp1b_mala_ti_chain, m_jobs))
                    dg_ms  = w66.mean_se([r["dGamma_act"]  for r in m_res])
                    bdg_ms = [bv * dg_ms[0], bv * dg_ms[1]]
                    db_ms  = [-dg_ms[0] / S_tree, dg_ms[1] / S_tree]
                    dh_ms  = w66.mean_se([r["dGamma_haar"] for r in m_res])
                    b_results[str(int(bv))] = {
                        "b": bv, "dt": dt_use,
                        "dGamma_act": dg_ms, "b_times_dGamma_act": bdg_ms,
                        "db_shift_2loop": db_ms, "dGamma_haar": dh_ms,
                        "acc_V": float(np.mean([r["acc_V"] for r in m_res])),
                        "acc_I": float(np.mean([r["acc_I"] for r in m_res])),
                        "acc_both": float(np.mean([r["acc_both"] for r in m_res])),
                        "max_ang": float(max(r["max_ang"] for r in m_res)),
                        "rms_wdiff": float(np.mean([r["rms_wdiff"] for r in m_res])),
                    }

                rec_bg = {
                    "grp": grp, "eps": ev, "S_tree": S_tree, "grad_sad": float(si_v[1]),
                    "ev_min": base_V["ev_min"], "tr_G": base_V["tr_G"], "op_norms": op_V,
                    "gauss_S3_rms": s3V_rms, "gauss_S4_mean": s4V_mn, "gauss_S4_rms": s4V_rms,
                    "dE_S4": ds4_ms, "neg_half_dE_S3sq": ds3_ms,
                    "c2loop_act": c2_ms, "c2loop_shift_over_Stree": [-c2_ms[0]/S_tree, c2_ms[1]/S_tree],
                    "c2loop_haar_det": float(c2_haar_det), "is_b32_check": is32_ms,
                    "quad_fd_max_err": float(max(max(r["quad_err_V"], r["quad_err_I"]) for r in t_res)),
                    "by_b": b_results,
                }
                exp1b_out[act]["backgrounds"][btag] = rec_bg

                # Phase 0 cross-check on RP8+ SAV005 at b=32 (TI vs c2loop/32 vs direct IS!)
                if act == "RP8+" and btag == "SAV005_SU2":
                    ti32 = b_results["32"]["b_times_dGamma_act"]
                    diff_c2 = abs(ti32[0] - c2_ms[0]) / max(0.05, math.hypot(ti32[1], c2_ms[1]))
                    p0_checks["ST1_MALA_TI_VS_C2LOOP_B32"] = {
                        "pass": bool(diff_c2 < 3.5 and b_results["32"]["acc_both"] > 0.90),
                        "b32_TI": ti32, "c2loop": c2_ms, "b32_IS": [32.0*is32_ms[0], 32.0*is32_ms[1]],
                        "z_diff": float(diff_c2), "acc_both": b_results["32"]["acc_both"],
                    }

                b_str = " | ".join(f"b={int(bv)}:{b_results[str(int(bv))]['b_times_dGamma_act'][0]:+.4f}({b_results[str(int(bv))]['b_times_dGamma_act'][1]:.4f})"
                                   for bv in b_scan)
                acc_min = min(b_results[str(int(bv))]["acc_both"] for bv in b_scan)
                ang_max = max(b_results[str(int(bv))]["max_ang"]  for bv in b_scan)
                print(f"  [{act:4s} {btag:10s}] Stree={S_tree:6.3f} | S3_rms={s3V_rms:5.2f} S4_mn={s4V_mn:+6.2f} | "
                      f"c2loop={c2_ms[0]:+.4f}({c2_ms[1]:.4f}) [dS4={ds4_ms[0]:+.4f}, -S3^2/2={ds3_ms[0]:+.4f}]", flush=True)
                print(f"    b*dGam_act: {b_str} | accB>={acc_min:.3f} maxAng={ang_max:.3f}<<pi", flush=True)

            # Print explicit Abelian vs Pure Non-Abelian (SU(2) - 3*U(1)) separation on SAV005!
            bgs = exp1b_out[act]["backgrounds"]
            if "SAV005_SU2" in bgs and "SAV005_U1" in bgs:
                su = bgs["SAV005_SU2"]; u1 = bgs["SAV005_U1"]; St = su["S_tree"]
                na_c2 = [su["c2loop_act"][0] - 3.0*u1["c2loop_act"][0], math.hypot(su["c2loop_act"][1], 3.0*u1["c2loop_act"][1])]
                na_by_b = {}
                for bv in b_scan:
                    k = str(int(bv))
                    vs = su["by_b"][k]["dGamma_act"]; vu = u1["by_b"][k]["dGamma_act"]
                    d_na = [vs[0] - 3.0*vu[0], math.hypot(vs[1], 3.0*vu[1])]
                    na_by_b[k] = {
                        "dGamma_NA": d_na, "b_times_dGamma_NA": [bv*d_na[0], bv*d_na[1]],
                        "db_NA_2loop": [-d_na[0]/St, d_na[1]/St],
                    }
                exp1b_out[act]["NA_decomp_SAV005"] = {"c2loop_NA": na_c2, "c2loop_db_NA": [-na_c2[0]/St, na_c2[1]/St], "by_b": na_by_b}
                s_na = " | ".join(f"b={int(bv)}: db_NA={na_by_b[str(int(bv))]['db_NA_2loop'][0]:+.4f}({na_by_b[str(int(bv))]['db_NA_2loop'][1]:.4f})" for bv in b_scan)
                print(f"    >>> [{act}] SAV005 PURE NA (SU2 - 3*U1): c2_NA/St={-na_c2[0]/St:+.4f}({na_c2[1]/St:.4f})/b | {s_na}", flush=True)

        print(f"  [EXP 1B done in {time.time()-t1b:.1f}s]", flush=True)
        results["exp1b_nongauss_2loop"] = exp1b_out
        save_json()

        # ==============================================================================
        # EXP 2A — AUTONOMOUS b_0 = 8.0 DEEP WEAK-COUPLING RG CASCADE ON `RP-S_ref+` (8^4->4^4)
        # ==============================================================================
        print("\n" + "=" * 116, flush=True)
        print("EXP 2A: AUTONOMOUS b_0 = 8.0 DEEP WEAK-COUPLING RG CASCADE ON `RP-S_ref+` (8^4->4^4, SU(2) vs U(1) & TRUE O(2))", flush=True)
        print("=" * 116, flush=True)
        t2a = time.time()

        # 1. Run SU(2) autonomously from pure Wilson b_0 = 8.0 until deep strong coupling (5 u < 1 & b_IR < 0.35)!
        c_su2 = np.zeros(14, dtype=np.float64); c_su2[0] = 8.0; c_su2[1] = 8.0
        traj_su2 = []
        k_entry_5u = None
        max_steps = 28
        for step in range(1, max_steps + 1):
            is_w = 1 if step == 1 else 0
            c_su2, rec = run_rp8_step_parallel(pool, 0, is_w, c_su2, step, 696000, nth=20, nms=20)
            traj_su2.append(rec)
            print(f"  [SU2 k={step:2d}] b_IR: {rec['b_in']:6.3f} -> {rec['b_out'][0]:6.3f}({rec['b_out'][1]:.3f}) "
                  f"[db={rec['db_step']:+.3f}] | fl=({rec['fl_s']:.3f},{rec['fl_t']:.3f}) RP={rec['time_site_rp_exact']} "
                  f"Pos={rec['positivity_ok']} | 5u=({rec['5u_tm']:.3f},{rec['5u_sp']:.3f}) | OOB20={100*rec['oob20']:5.2f}% | "
                  f"max|cD|={rec['max_abs_cD']:.4f}", flush=True)
            if k_entry_5u is None and rec["5u_tm"] < 1.0 and rec["5u_sp"] < 1.0:
                k_entry_5u = step
            if k_entry_5u is not None and (rec["b_out"][0] < 0.35 or step >= k_entry_5u + 1):
                break
        K_tot = len(traj_su2)

        # 2. Run U(1) and TRUE O(2) for the EXACT SAME number of steps K_tot from b_0 = 8.0!
        trajs_ab = {}
        for grp, gname, sbase in [(1, "U1", 697000), (2, "TRUE_O2", 698000)]:
            c_ab = np.zeros(14, dtype=np.float64); c_ab[0] = 8.0; c_ab[1] = 8.0
            tr = []
            for step in range(1, K_tot + 1):
                is_w = 1 if step == 1 else 0
                c_ab, rec = run_rp8_step_parallel(pool, grp, is_w, c_ab, step, sbase, nth=18, nms=18)
                tr.append(rec)
            trajs_ab[gname] = tr
            b_end = tr[-1]["b_out"][0]; b_k1 = tr[0]["b_out"][0]
            drift_pct = 100.0 * (b_end - b_k1) / (max(1, K_tot - 1) * b_k1)
            lock_rat  = b_end / max(1e-6, traj_su2[-1]["b_out"][0])
            rp_all    = all(r["time_site_rp_exact"] and r["positivity_ok"] for r in tr)
            print(f"  [{gname:7s} k=1..{K_tot:2d}] b_IR: {b_k1:.3f} -> {tr[K_tot//2]['b_out'][0]:.3f} -> {b_end:.3f}({tr[-1]['b_out'][1]:.3f}) | "
                  f"drift={drift_pct:+.3f}%/step | lock_ratio({gname}/SU2)={lock_rat:.1f}x | "
                  f"OOB20(end)={100*tr[-1]['oob20']:.2f}% | RP&Pos_all={rp_all}", flush=True)

        print(f"  [EXP 2A done in {time.time()-t2a:.1f}s]", flush=True)
        results["exp2a_b8_cascade"] = {
            "b0": 8.0, "model": "RP-S_ref+ (8-param exact time-site-RP)", "K_tot": K_tot,
            "k_entry_5u": k_entry_5u,
            "SU2": traj_su2, "U1": trajs_ab["U1"], "TRUE_O2": trajs_ab["TRUE_O2"],
            "all_steps_rp_and_pos": bool(all(r["time_site_rp_exact"] and r["positivity_ok"]
                                             for tr in (traj_su2, trajs_ab["U1"], trajs_ab["TRUE_O2"]) for r in tr)),
            "lock_ratio_U1_over_SU2": float(trajs_ab["U1"][-1]["b_out"][0] / max(1e-6, traj_su2[-1]["b_out"][0])),
            "lock_ratio_O2_over_SU2": float(trajs_ab["TRUE_O2"][-1]["b_out"][0] / max(1e-6, traj_su2[-1]["b_out"][0])),
        }
        save_json()

        # ==============================================================================
        # EXP 2B — DIRECT 6^3 STRONG-COUPLING TRANSFER-MATRIX CONTRACTION CHECK (ZERO Rayleigh claims!)
        # ==============================================================================
        print("\n" + "=" * 116, flush=True)
        print("EXP 2B: DIRECT 6^3 STRONG-COUPLING CONTRACTION DIAGNOSTICS ON b_0 = 8.0 TERMINAL EXITS (NO Rayleigh lower bounds per #218!)", flush=True)
        print("=" * 116, flush=True)
        t2b = time.time()

        # Built-in b_W = 1.020 calibration + Entry step + Deep exit step + Conservative Triangle-UB of Deep exit!
        st_entry = traj_su2[k_entry_5u - 1] if k_entry_5u is not None else traj_su2[-1]
        st_deep  = traj_su2[-1]
        c8_d = st_deep["c8_out"]
        # Worst-case triangle-inequality upper-bound plaquette couplings incorporating ALL |c_D| couplings!
        bs_ub = max(0.01, c8_d[0] + 8.0*abs(c8_d[2]) + 4.0*abs(c8_d[4]) + 4.0*abs(c8_d[5]))
        bt_ub = max(0.01, c8_d[1] + 4.0*abs(c8_d[3]) + 8.0*abs(c8_d[6]) + 4.0*abs(c8_d[7]))

        exit_specs = [
            ("CALIB_W1.020",    1.020, 1.020, 0.0, [1.020, 1.020], None),
            (f"b8_ENTRY_k{st_entry['step']}", max(0.01, st_entry["bs_plaq"]), max(0.01, st_entry["bt_plaq"]),
             st_entry["max_abs_cD"], [st_entry["fl_s"], st_entry["fl_t"]], st_entry["step"]),
            (f"b8_DEEP_k{st_deep['step']}",   max(0.01, st_deep["bs_plaq"]),  max(0.01, st_deep["bt_plaq"]),
             st_deep["max_abs_cD"],  [st_deep["fl_s"], st_deep["fl_t"]],   st_deep["step"]),
            (f"b8_DEEP_k{st_deep['step']}_UB", bs_ub, bt_ub,
             st_deep["max_abs_cD"],  [st_deep["fl_s"], st_deep["fl_t"]],   st_deep["step"]),
        ]
        exp2b_out = {}
        for idx_e, (ename, bsp, btm, mcd, fls, k_st) in enumerate(exit_specs):
            usp = w66.su2_u1(bsp); utm = w66.su2_u1(btm)
            out = list(pool.map(w65.worker_exit63, [
                (6, bsp, btm, utm, usp, 150, 1200, 2, 699000 + idx_e*100 + c) for c in range(12)
            ]))
            MZtr = np.array([r[0] for r in out]); MZti = np.array([r[1] for r in out])
            MZsr = np.array([r[2] for r in out]); MZsi = np.array([r[3] for r in out])
            sc   = np.array([r[4] for r in out])
            g_tm = w63.analyze_3x3_gram_jk(MZtr, MZti, 6)
            g_sp = w63.analyze_3x3_gram_jk(MZsr, MZsi, 6)
            D_tm = sc[:, 4]; T_tm = sc[:, 6]
            D_sp = sc[:, 12]; T_sp = sc[:, 13]
            Qexc_tm = w66.mean_se((T_tm - D_tm) / D_tm)
            Qexc_sp = w66.mean_se((T_sp - D_sp) / D_sp)
            if ename == "CALIB_W1.020":
                D_cal = w66.mean_se(D_tm)
                assert 0.0028 < g_tm["beta_op"][0] < 0.0038 and 1.74 < D_cal[0] < 1.79, f"CALIB FAILED: {g_tm['beta_op']}, {D_cal}"
                p0_checks["ST2_EXIT63_CALIB"] = {"pass": True, "Z_beta_op": g_tm["beta_op"], "D": D_cal}
            exp2b_out[ename] = {
                "k_step": k_st, "bs": float(bsp), "bt": float(btm), "max_abs_cD": float(mcd), "floors": fls,
                "u_sp": float(usp), "u_tm": float(utm), "5u_sp": float(5.0*usp), "5u_tm": float(5.0*utm),
                "mag_beta_op_tm": g_tm["beta_op"], "mag_beta_op_sp": g_sp["beta_op"],
                "Qexc_over_D_tm": Qexc_tm, "Qexc_over_D_sp": Qexc_sp,
            }
            print(f"  [{ename:16s}] bs={bsp:.4f} bt={btm:.4f} max|cD|={mcd:.4f} fl=({fls[0]:.3f},{fls[1]:.3f}) | "
                  f"5u=(tm:{5*utm:.4f}, sp:{5*usp:.4f}) | #208 beta_op=(tm:{g_tm['beta_op'][0]:.2e}, sp:{g_sp['beta_op'][0]:.2e}) | "
                  f"Qexc/D=(tm:{Qexc_tm[0]:+.2e}, sp:{Qexc_sp[0]:+.2e})", flush=True)
        print(f"  [EXP 2B done in {time.time()-t2b:.1f}s]", flush=True)
        results["exp2b_exit63_terminal"] = exp2b_out

    results["meta"]["total_elapsed_s"] = round(time.time() - t_start, 2)
    results["meta"]["ALL_PASS"] = bool(all(v["pass"] for v in p0_checks.values()))
    save_json()
    print("\n" + "=" * 116, flush=True)
    print(f"WAVE 69 MECHANISM DISCOVERY LAB COMPLETE in {time.time()-t_start:.1f}s! ALL_PASS={results['meta']['ALL_PASS']} | Saved -> {OUT_JSON}", flush=True)
    print("=" * 116, flush=True)

if __name__ == "__main__":
    main()
