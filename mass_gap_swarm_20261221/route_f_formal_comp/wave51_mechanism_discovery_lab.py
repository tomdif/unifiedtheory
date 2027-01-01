#!/usr/bin/env python3
"""
wave51_mechanism_discovery_lab.py

Wave 51 Mechanism Hunt #6 — 100% Mechanism Discovery Lab (EMPIRICAL DIAGNOSTIC)
12-Core C-Accelerated Head-to-Head 4D Diagnostics across SU(2) vs KT-1 U(1) vs KT-2 TRUE O(2):

  Exp 1: Route C's L^0-Scale-Invariant Twist-Ratio RG Flow q_1(2L; b)/q_1(L; b) (Thm M3P2-A1/A2)
         & Double-Twist #130 F={23, 01} Ratio Z_{23,01}/Z_{23} (Thm M3P2-A3), using exact
         zero-quadrature-error Multi-Stage BAR + Parallel Tempering & exact 16-sector O(2) bridge!
  Exp 2: Route A's 4D Adjoint Covariant Laplacian Gap lambda_min(-Delta_U^{adj, 4D}) &
         Route D's 3D Seam Floor lambda_min(-Delta_U^{adj, 3D}) (Thm MH4-2A) across
         L in {4, 6, 8, 10} and b in {2.30, 3.00, 4.00, 6.00, 8.00, 12.00}, PLUS 4D plaquette
         commutator D_comm & Makeenko-Migdal opposite-orientation figure-8 splitting (Thm MH4-3A)!
  Exp 3: High-b (b = 16, 32) Two-Timescale-Unbiased (k*dt*b >= 3.2) Asymptotic-Scaling Check of
         Route B Wave 28's all-BZ champion polar_sym19(0.10, 0.15, 0) (alpha=19) vs
         polar_ape2(1/4) (alpha=20) across A0_EXACT_FLAT (V=I), A2_PERT_PI, A1_FULL_EQ on 4^4->2^4
         and A2_PERT_PI on 6^4->3^4, with exact KT-1 U(1) & KT-2 TRUE O(2) 4.000 controls!

Strictly confined to /Users/thomasdifiore/unifiedtheory/mass_gap_swarm_20261221/route_f_formal_comp/.
"""

import ctypes
import json
import math
import multiprocessing as mp
import os
import sys
import time
from concurrent.futures import ProcessPoolExecutor
import numpy as np
from scipy.sparse import csr_matrix
from scipy.sparse.linalg import eigsh

os.environ["OPENBLAS_NUM_THREADS"] = "1"
os.environ["OMP_NUM_THREADS"] = "1"
os.environ["MKL_NUM_THREADS"] = "1"
os.environ["VECLIB_MAXIMUM_THREADS"] = "1"

BASE_DIR = "/Users/thomasdifiore/unifiedtheory/mass_gap_swarm_20261221/route_f_formal_comp"
sys.path.insert(0, BASE_DIR)
import wave40_sphaleron_and_score_lab as w40
from wave47_midpoint_and_rayleigh_lab import (
    build_coarse_eigenmode_grads,
    fft_autocorr,
    jackknife_ratio,
    mean_se,
)

SO_TWIST = os.path.join(BASE_DIR, "_wave51_twist_rg_kernel.so")
SO_ADJ   = os.path.join(BASE_DIR, "_wave51_adj_laplacian_kernel.so")
SO_SYM19 = os.path.join(BASE_DIR, "_wave51_sym19_vs_ape2_kernel.so")
OUT_JSON = os.path.join(BASE_DIR, "wave51_mechanism_discovery_results.json")

N_WORKERS = 12
c_dbl_p = ctypes.POINTER(ctypes.c_double)
c_i32_p = ctypes.POINTER(ctypes.c_int32)

_LIB_TW = None
_LIB_ADJ = None
_LIB_S19 = None


def _get_lib_tw():
    global _LIB_TW
    if _LIB_TW is None:
        lib = ctypes.CDLL(SO_TWIST)
        lib.wave51_twist_selftest.argtypes = [c_dbl_p]
        lib.wave51_run_bar_pt.argtypes = [
            ctypes.c_int, ctypes.c_int, ctypes.c_int, ctypes.c_int, ctypes.c_int,
            ctypes.c_double, ctypes.c_int, c_dbl_p, ctypes.c_int,
            ctypes.c_int, ctypes.c_int, ctypes.c_int, ctypes.c_int, ctypes.c_uint64,
            c_dbl_p, c_dbl_p, c_dbl_p, c_dbl_p, c_dbl_p,
        ]
        _LIB_TW = lib
    return _LIB_TW


def _get_lib_adj():
    global _LIB_ADJ
    if _LIB_ADJ is None:
        lib = ctypes.CDLL(SO_ADJ)
        lib.wave51_adj_fd_selftest.argtypes = [c_dbl_p]
        lib.wave51_adj_sample_config.argtypes = [
            ctypes.c_int, ctypes.c_int, ctypes.c_double, ctypes.c_int, ctypes.c_int,
            ctypes.c_uint64, ctypes.c_uint64,
            c_dbl_p, c_i32_p, c_i32_p, c_i32_p,
            c_dbl_p, c_i32_p, c_i32_p, c_i32_p, c_dbl_p,
        ]
        _LIB_ADJ = lib
    return _LIB_ADJ


def _get_lib_s19():
    global _LIB_S19
    if _LIB_S19 is None:
        lib = ctypes.CDLL(SO_SYM19)
        lib.wave51_sym19_selftest.argtypes = [c_dbl_p]
        lib.wave51_sym19_run_chain.argtypes = [
            ctypes.c_int, ctypes.c_int, ctypes.c_int, ctypes.c_int,
            ctypes.c_double, ctypes.c_double, ctypes.c_double,
            ctypes.c_int, ctypes.c_int, ctypes.c_int, ctypes.c_uint64, ctypes.c_uint64,
            c_dbl_p, c_dbl_p, c_dbl_p,
        ]
        _LIB_S19 = lib
    return _LIB_S19


# ==============================================================================
# GENERALIZED LC COARSE GEOMETRY HELPERS (EXACT FOR LC = 2 AND LC = 3!)
# ==============================================================================
def _q_mul(a, b):
    return np.array([
        a[0]*b[0] - a[1]*b[1] - a[2]*b[2] - a[3]*b[3],
        a[0]*b[1] + a[1]*b[0] + a[2]*b[3] - a[3]*b[2],
        a[0]*b[2] - a[1]*b[3] + a[2]*b[0] + a[3]*b[1],
        a[0]*b[3] + a[1]*b[2] - a[2]*b[1] + a[3]*b[0],
    ], dtype=np.float64)


def _q_inv(a):
    return np.array([a[0], -a[1], -a[2], -a[3]], dtype=np.float64)


def _q_adj_rot(q):
    w, x, y, z = q[0], q[1], q[2], q[3]
    return np.array([
        [w*w + x*x - y*y - z*z, 2.0*(x*y - w*z),       2.0*(x*z + w*y)],
        [2.0*(x*y + w*z),       w*w - x*x + y*y - z*z, 2.0*(y*z - w*x)],
        [2.0*(x*z - w*y),       2.0*(y*z + w*x),       w*w - x*x - y*y + z*z],
    ], dtype=np.float64)


def _c_idx(LC, t, x, y, z):
    return (((t % LC) * LC + (x % LC)) * LC + (y % LC)) * LC + (z % LC)


def build_coarse_horiz_basis_gen(LC: int, g_ab: int, V_lg: np.ndarray):
    """Exact horizontal space Q_H(V_lg) = ker(d_V^*) on LC^4 for SU(2) (g_ab=0) or U(1)/O(2) (g_ab=1)."""
    NC = LC ** 4
    EC = 4 * NC
    if g_ab == 0:
        V = V_lg.reshape(EC, 4)
        # Gauge generator G: R^{3*NC} -> R^{3*EC}, right-invariant frame!
        # Infinitesimal gauge transform g_x = exp(eps_x): V_{x,mu} -> g_x V_{x,mu} g_{x+mu}^{-1}
        # = V_{x,mu} * exp(R(V_{x,mu}^{-1}) eps_x - eps_{x+mu})
        G = np.zeros((3 * EC, 3 * NC), dtype=np.float64)
        for t in range(LC):
            for x in range(LC):
                for y in range(LC):
                    for z in range(LC):
                        s = _c_idx(LC, t, x, y, z)
                        c = [t, x, y, z]
                        for mu in range(4):
                            cp = list(c); cp[mu] = (cp[mu] + 1) % LC
                            sp = _c_idx(LC, *cp)
                            ec = 4 * s + mu
                            R_inv = _q_adj_rot(_q_inv(V[ec]))
                            G[3*ec:3*ec+3, 3*s:3*s+3] += R_inv
                            G[3*ec:3*ec+3, 3*sp:3*sp+3] -= np.eye(3)
        # SVD of G -> orthogonal complement of col(G) = ker(G^T)!
        U, sv, _ = np.linalg.svd(G, full_matrices=True)
        rank = int(np.sum(sv > 1e-8))
        Q_H = U[:, rank:]
        return Q_H, rank
    else:
        G = np.zeros((EC, NC), dtype=np.float64)
        for t in range(LC):
            for x in range(LC):
                for y in range(LC):
                    for z in range(LC):
                        s = _c_idx(LC, t, x, y, z)
                        c = [t, x, y, z]
                        for mu in range(4):
                            cp = list(c); cp[mu] = (cp[mu] + 1) % LC
                            sp = _c_idx(LC, *cp)
                            ec = 4 * s + mu
                            G[ec, s] += 1.0
                            G[ec, sp] -= 1.0
        U, sv, _ = np.linalg.svd(G, full_matrices=True)
        rank = int(np.sum(sv > 1e-8))
        Q_H = U[:, rank:]
        return Q_H, rank


def build_k0_toron_basis_gen(LC: int, g_ab: int):
    NC = LC ** 4
    EC = 4 * NC
    if g_ab == 0:
        B = np.zeros((3 * EC, 12), dtype=np.float64)
        inv_n = 1.0 / math.sqrt(NC)
        for s in range(NC):
            for mu in range(4):
                ec = 4 * s + mu
                for a in range(3):
                    B[3*ec + a, 3*mu + a] = inv_n
        return B
    else:
        B = np.zeros((EC, 4), dtype=np.float64)
        inv_n = 1.0 / math.sqrt(NC)
        for s in range(NC):
            for mu in range(4):
                B[4*s + mu, mu] = inv_n
        return B


def build_poly_k0_grad_gen(LC: int, g_ab: int, V_lg: np.ndarray):
    """
    100% gauge-invariant k=0 Polyakov loop gradients (4 columns, one per axis mu in {0,1,2,3}):
      f_mu(V) = sum_{x_perp} chi(P_mu(x_perp)), right-invariant derivative d/deps|_0 chi(W * exp(eps T_a)).
    """
    NC = LC ** 4
    EC = 4 * NC
    dim = 3 if g_ab == 0 else 1
    grads = np.zeros((dim * EC, 4), dtype=np.float64)
    if g_ab == 0:
        V = V_lg.reshape(EC, 4)
        for mu in range(4):
            # Iterate over transverse hyperplane x_mu = 0
            for t in range(LC if mu != 0 else 1):
                for x in range(LC if mu != 1 else 1):
                    for y in range(LC if mu != 2 else 1):
                        for z in range(LC if mu != 3 else 1):
                            # Collect links along axis mu
                            links = []
                            c = [t, x, y, z]
                            for k in range(LC):
                                s = _c_idx(LC, *c)
                                links.append(4 * s + mu)
                                c[mu] = (c[mu] + 1) % LC
                            # Prefixes and suffixes
                            pref = [np.array([1.0, 0.0, 0.0, 0.0])]
                            for k in range(LC):
                                pref.append(_q_mul(pref[-1], V[links[k]]))
                            suff = [None] * (LC + 1)
                            suff[LC] = np.array([1.0, 0.0, 0.0, 0.0])
                            for k in range(LC - 1, -1, -1):
                                suff[k] = _q_mul(V[links[k]], suff[k + 1])
                            for k in range(LC):
                                # P = pref[k] * V_k * exp(eps T_a) * suff[k+1]
                                # chi(P) = chi(suff[k+1] * pref[k] * V_k * exp(eps T_a))
                                # d/deps|_0 chi(W * exp(eps T_a)) = -W_{1,2,3}
                                W = _q_mul(_q_mul(suff[k + 1], pref[k]), V[links[k]])
                                ec = links[k]
                                grads[3*ec:3*ec+3, mu] -= W[1:4]
    else:
        th = V_lg.reshape(EC)
        for mu in range(4):
            for t in range(LC if mu != 0 else 1):
                for x in range(LC if mu != 1 else 1):
                    for y in range(LC if mu != 2 else 1):
                        for z in range(LC if mu != 3 else 1):
                            links = []
                            c = [t, x, y, z]
                            s_th = 0.0
                            for k in range(LC):
                                s = _c_idx(LC, *c)
                                ec = 4 * s + mu
                                links.append(ec)
                                s_th += th[ec]
                                c[mu] = (c[mu] + 1) % LC
                            sn = -math.sin(s_th)
                            for ec in links:
                                grads[ec, mu] += sn
    return grads


def integrate_acf_twoscale(acf: np.ndarray, dt: float, b: float):
    """Two-timescale-safe Green-Kubo ACF integrator (floor k*dt*b >= 3.2)."""
    c0 = float(acf[0])
    if c0 <= 1e-18:
        return 0.0, 0.0, 0.0
    max_lag = len(acf) - 1
    k_floor = min(max_lag, max(4, int(math.ceil(3.2 / (dt * b)))))
    run = 0.5 * c0
    best_I = dt * run
    neg = 0
    for k in range(1, max_lag + 1):
        ck = float(acf[k])
        if k >= k_floor:
            if ck <= 0.0:
                neg += 1
                if neg >= 2:
                    break
            else:
                neg = 0
        run += ck
        I_k = dt * (run - 0.5 * ck)
        best_I = max(I_k, 1e-18)
        tau_k = best_I / c0
        if k >= k_floor and k * dt >= 6.0 * tau_k:
            break
    lam = c0 / best_I if best_I > 1e-18 else 0.0
    return c0, best_I, lam


def zero_bias_loo_gk_ts(proj_list, dt: float, max_lag: int, b: float):
    n_c = len(proj_list)
    n_modes = proj_list[0].shape[1]
    means = np.array([p.mean(axis=0) for p in proj_list])
    acfs = np.zeros((n_c, max_lag + 1), dtype=np.float64)
    for c in range(n_c):
        other = np.delete(means, c, axis=0)
        mu_tr = other.mean(axis=0)
        var_tr = other.var(axis=0, ddof=1)
        ac_sum = np.zeros(max_lag + 1, dtype=np.float64)
        for j in range(n_modes):
            ac_sum += fft_autocorr(proj_list[c][:, j], float(mu_tr[j]), max_lag) - float(var_tr[j]) / (n_c - 1.0)
        acfs[c] = ac_sum
    return integrate_acf_twoscale(acfs.mean(axis=0), dt, b)


# ==============================================================================
# PHASE 0: COMPREHENSIVE SELF-TESTS ST1 + ST2 + ST3
# ==============================================================================
def run_all_selftests():
    print("=" * 100, flush=True)
    print("PHASE 0: RUNNING EXACT SELF-TESTS ST1 + ST2 + ST3", flush=True)
    print("=" * 100, flush=True)
    t0 = time.time()

    # ST1
    l1 = _get_lib_tw()
    out1 = np.zeros(8, dtype=np.float64)
    l1.wave51_twist_selftest(out1.ctypes.data_as(c_dbl_p))
    assert np.max(out1[:5]) < 1e-12 and out1[5] < 1e-10 and out1[6] < 1e-12 and out1[7] < 1e-12
    print(f"  [ST1 PASS] staple_dS={out1[:3].max():.2e}, vac_SU2={out1[3]:.2e}, vac_O2={out1[4]:.2e}, "
          f"vac_U1={out1[5]:.2e}, obs={out1[6]:.2e}, swap={out1[7]:.2e}", flush=True)

    # ST2
    l2 = _get_lib_adj()
    out2 = np.zeros(4, dtype=np.float64)
    l2.wave51_adj_fd_selftest(out2.ctypes.data_as(c_dbl_p))
    assert out2[0] < 2e-5 and out2[1] < 1e-8 and out2[2] < 1e-8 and out2[3] < 1e-13

    def _adj_eigs(L, grp, b, nt, sd, gsd):
        dim = 3 if grp == 0 else 1
        N4, N3 = dim * L**4, dim * L**3
        m4, m3 = N4 * (1 + 8*dim), N3 * (1 + 6*dim)
        d4 = np.empty(m4); i4 = np.empty(m4, dtype=np.int32); p4 = np.empty(N4+1, dtype=np.int32); n4 = ctypes.c_int32()
        d3 = np.empty(m3); i3 = np.empty(m3, dtype=np.int32); p3 = np.empty(N3+1, dtype=np.int32); n3 = ctypes.c_int32()
        obs = np.empty(8)
        l2.wave51_adj_sample_config(L, grp, b, nt, 2, sd, gsd,
                                    d4.ctypes.data_as(c_dbl_p), i4.ctypes.data_as(c_i32_p), p4.ctypes.data_as(c_i32_p), ctypes.byref(n4),
                                    d3.ctypes.data_as(c_dbl_p), i3.ctypes.data_as(c_i32_p), p3.ctypes.data_as(c_i32_p), ctypes.byref(n3),
                                    obs.ctypes.data_as(c_dbl_p))
        A4 = csr_matrix((d4[:n4.value], i4[:n4.value], p4), shape=(N4, N4))
        A3 = csr_matrix((d3[:n3.value], i3[:n3.value], p3), shape=(N3, N3))
        ev4 = np.sort(eigsh(A4, k=5, which="SA", tol=1e-9, return_eigenvectors=False))
        ev3 = np.sort(eigsh(A3, k=5, which="SA", tol=1e-9, return_eigenvectors=False))
        return ev4, ev3, obs

    e4a, e3a, oa = _adj_eigs(4, 0, 2.3, 40, 51777, 0)
    e4b, e3b, ob = _adj_eigs(4, 0, 2.3, 40, 51777, 98765)
    gi4 = float(np.max(np.abs(e4a - e4b)))
    gi3 = float(np.max(np.abs(e3a - e3b)))
    gio = float(np.max(np.abs(oa - ob)))
    assert gi4 < 1e-11 and gi3 < 1e-11 and gio < 1e-12
    e4u, _, _ = _adj_eigs(4, 1, 3.0, 20, 51778, 0)
    e4o, _, oo = _adj_eigs(4, 2, 3.0, 20, 51778, 77777)
    assert abs(e4u[0]) < 1e-11 and abs(e4u[1] - 2.0) < 1e-11
    assert abs(e4o[0]) < 1e-11 and abs(e4o[1] - 2.0) < 1e-11
    print(f"  [ST2 PASS] FD_lap={out2[0]:.2e}, FD_grad={out2[1]:.2e}, Frob==4Dc={out2[3]:.2e}, "
          f"GI_4D={gi4:.2e}, GI_3D={gi3:.2e}, U1/O2_flat_err={max(abs(e4u[1]-2), abs(e4o[1]-2)):.2e}", flush=True)

    # ST3
    l3 = _get_lib_s19()
    out3 = np.zeros(11, dtype=np.float64)
    l3.wave51_sym19_selftest(out3.ctypes.data_as(c_dbl_p))
    assert np.max(out3[:3]) < 1e-6 and np.max(out3[3:6]) < 1e-8 and np.max(out3[6:9]) < 1e-13
    assert out3[9] < 1e-6 and out3[10] < 1e-13

    # Cross-check generalized LC=2 horizontal projector & poly_k0 gradient vs w40/w47
    rng = np.random.default_rng(5103)
    V_su2 = rng.normal(size=(64, 4)); V_su2 /= np.linalg.norm(V_su2, axis=1, keepdims=True)
    Q_old, _ = w40.build_coarse_horiz_basis(0, V_su2.ravel())
    Q_new, _ = build_coarse_horiz_basis_gen(2, 0, V_su2.ravel())
    proj_err = float(np.max(np.abs(Q_old @ Q_old.T - Q_new @ Q_new.T)))
    _, g_old = build_coarse_eigenmode_grads(0, V_su2.ravel())["poly_k0"]
    g_new = build_poly_k0_grad_gen(2, 0, V_su2.ravel())
    poly_err = float(np.max(np.abs(np.abs(g_old) - np.abs(g_new))))
    assert proj_err < 1e-12 and poly_err < 1e-12
    print(f"  [ST3 PASS] sym19 4^4 FD_F={out3[:3].max():.2e}, FD_sc={out3[3:6].max():.2e}, LG_cov={out3[6:9].max():.2e}, "
          f"6^4 FD_F={out3[9]:.2e}, LG={out3[10]:.2e}, gen_proj={proj_err:.2e}, gen_poly={poly_err:.2e}", flush=True)

    return {
        "all_pass": True,
        "elapsed_s": time.time() - t0,
        "ST1": [float(x) for x in out1],
        "ST2": {"fd": [float(x) for x in out2], "gi4": gi4, "gi3": gi3, "gio": gio},
        "ST3": {"c_checks": [float(x) for x in out3], "gen_proj_err": proj_err, "gen_poly_err": poly_err},
    }


# ==============================================================================
# EXPERIMENT 1: TWIST-RATIO RG FLOW q_1(2L; b)/q_1(L; b) & DOUBLE-TWIST #130
# ==============================================================================
def _make_twist_lambdas(M: int):
    """Symmetric lambda grid clustered around 0.5 for sharp twist transition."""
    u = np.linspace(-1.0, 1.0, M, dtype=np.float64)
    # Mix linear + cubic so spacing near 0.5 is 3x denser than endpoints
    y = 0.35 * u + 0.65 * (u ** 3)
    return 0.5 * (1.0 + y)


def _make_eta_lambdas(M: int):
    t = np.linspace(0.0, 1.0, M, dtype=np.float64)
    return (0.30 * t + 0.70 * t * t).astype(np.float64)


def _worker_bar_pt(args):
    L, grp, mode, c_mask, baxis, b, lams, split_init, n_burn, spm, n_meas, n_or, seed = args
    lib = _get_lib_tw()
    M = len(lams)
    lr_bar, lr_ti = ctypes.c_double(), ctypes.c_double()
    mobs = np.zeros(M, dtype=np.float64)
    sacc = np.zeros(M - 1, dtype=np.float64)
    meta = np.zeros(4, dtype=np.float64)
    lib.wave51_run_bar_pt(
        L, grp, mode, c_mask, baxis, float(b), M, lams.ctypes.data_as(c_dbl_p),
        int(split_init), n_burn, spm, n_meas, n_or, int(seed),
        ctypes.byref(lr_bar), ctypes.byref(lr_ti),
        mobs.ctypes.data_as(c_dbl_p), sacc.ctypes.data_as(c_dbl_p), meta.ctypes.data_as(c_dbl_p),
    )
    return {
        "lr_bar": float(lr_bar.value),
        "lr_ti": float(lr_ti.value),
        "min_swap": float(meta[0]),
        "mean_swap": float(meta[1]),
        "tot_ref_end": int(round(meta[3])),
    }


def _worker_o2_eta_pair(args):
    """Compute exact log(Z_0^{O(2)}(h_next)/Z_0^{O(2)}(h_prev)) = dF(with C) - dF(without C) in one seed."""
    L, c_mask_prev, baxis, b, lams, n_burn, spm, n_meas, seedA, seedB = args
    lib = _get_lib_tw()
    M = len(lams)
    lrA, lrB, tiA, tiB = ctypes.c_double(), ctypes.c_double(), ctypes.c_double(), ctypes.c_double()
    mobs = np.zeros(M, dtype=np.float64); sacc = np.zeros(M - 1, dtype=np.float64)
    metaA = np.zeros(4, dtype=np.float64); metaB = np.zeros(4, dtype=np.float64)
    lib.wave51_run_bar_pt(
        L, 3, 2, c_mask_prev, baxis, float(b), M, lams.ctypes.data_as(c_dbl_p),
        0, n_burn, spm, n_meas, 1, int(seedA),
        ctypes.byref(lrA), ctypes.byref(tiA), mobs.ctypes.data_as(c_dbl_p), sacc.ctypes.data_as(c_dbl_p), metaA.ctypes.data_as(c_dbl_p),
    )
    lib.wave51_run_bar_pt(
        L, 3, 2, c_mask_prev | (1 << baxis), baxis, float(b), M, lams.ctypes.data_as(c_dbl_p),
        0, n_burn, spm, n_meas, 1, int(seedB),
        ctypes.byref(lrB), ctypes.byref(tiB), mobs.ctypes.data_as(c_dbl_p), sacc.ctypes.data_as(c_dbl_p), metaB.ctypes.data_as(c_dbl_p),
    )
    return {
        "d_log_r": float(lrB.value - lrA.value),
        "d_ti": float(tiB.value - tiA.value),
        "min_swap": float(min(metaA[0], metaB[0])),
    }


def exact_o2_1loop_q1(L: int, b_eff: float):
    """
    Exact 4D lattice 1-loop (including exact 2-torsion 2^3=8 vacuum count / Z_2 stabilizer = 4!)
    for all 16 flat Z_2-cohomology sectors of KT-2 TRUE 4D O(2):
      log r_w(L; b_eff) = 2*ln(2) - 1.5*ln(2*pi*b_eff) - 2*ln(L) - (ld_w - ld_0)
    """
    ks_p = np.array([2.0 * math.pi * n / L for n in range(L)])
    ks_a = np.array([2.0 * math.pi * (n + 0.5) / L for n in range(L)])
    lp = 4.0 * np.sin(ks_p / 2.0) ** 2
    la = 4.0 * np.sin(ks_a / 2.0) ** 2
    ld = {}
    for w in range(5):
        arrs = [la if i < w else lp for i in range(4)]
        grid = arrs[0][:, None, None, None] + arrs[1][None, :, None, None] + arrs[2][None, None, :, None] + arrs[3][None, None, None, :]
        vals = grid.ravel()
        vals = vals[vals > 1e-12]
        ld[w] = float(np.sum(np.log(vals)))
    log_r = {}
    r = {}
    for w in range(1, 5):
        lr = 2.0 * math.log(2.0) - 1.5 * math.log(2.0 * math.pi * b_eff) - 2.0 * math.log(L) - (ld[w] - ld[0])
        log_r[w] = lr
        r[w] = math.exp(lr)
    q1_u1 = math.exp(-(L ** 4) * b_eff * (1.0 - math.cos(math.pi / (L * L))))
    num = q1_u1 + 2.0 * r[1] * q1_u1 + 2.0 * r[1] + r[2] * q1_u1 + 5.0 * r[2] + 4.0 * r[3] + r[4]
    den = 1.0 + 4.0 * r[1] + 6.0 * r[2] + 4.0 * r[3] + r[4]
    q1 = num / den
    return {"log_r": log_r, "q1": q1, "log_q1": math.log(q1)}


def run_exp1(pool):
    print("\n" + "=" * 100, flush=True)
    print("EXP 1: 4D TWIST-RATIO RG FLOW q_1(2L; b)/q_1(L; b) & DOUBLE-TWIST #130 F={23, 01}", flush=True)
    print("=" * 100, flush=True)
    t0 = time.time()

    # 1A. Single-twist log q_1(L; b) for SU(2) and KT-1 U(1)
    single_specs = []
    for grp, gname in [(0, "SU(2)"), (1, "U(1)")]:
        for b in [2.20, 2.50, 3.00]:
            for L in [3, 4, 6]:
                single_specs.append((grp, gname, L, b, 1))
        # L = 8 scale doubling (4 -> 8!) for all 3 b on SU(2) and b=2.50 on U(1)
        bs8 = [2.20, 2.50, 3.00] if grp == 0 else [2.50]
        for b in bs8:
            single_specs.append((grp, gname, 8, b, 1))
    # Plus hysteresis check (cold-only init split_init=0 on 4^4 SU(2) b=3.00)
    single_specs.append((0, "SU(2)_COLD_CHECK", 4, 3.00, 0))
    # Plus exact TRUE O(2) single-twist checks:
    #   - h=0000 (ordered O(2)_0 -> confirms U(1) collapse) on 4^4 b=2.50
    #   - h=0001 (twist-eater sector -> confirms exact identity log q_1 = 0.000) on 4^4 b=2.50

    single_rows = []
    for idx, (grp, gname, L, b, split_init) in enumerate(single_specs):
        tp = time.time()
        M = 17 if L == 3 else (21 if L <= 6 else 29)
        lams = _make_twist_lambdas(M)
        n_burn = 80 if L <= 4 else (60 if L == 6 else 50)
        n_meas = 200 if L <= 4 else (140 if L == 6 else 100)
        spm = 2
        n_seeds = 12
        tasks = [
            (L, grp, 0, 0, 0, b, lams, split_init, n_burn, spm, n_meas, 1, 51100000 + idx * 1000 + s * 17)
            for s in range(n_seeds)
        ]
        res = list(pool.map(_worker_bar_pt, tasks))
        lq, lq_se = mean_se([r["lr_bar"] for r in res])
        lti, _ = mean_se([r["lr_ti"] for r in res])
        min_sw = float(min(r["min_swap"] for r in res))
        q1_val = math.exp(lq)
        q1_se = q1_val * lq_se
        row = {
            "group": gname, "grp": grp, "L": L, "b": b, "M": M, "split_init": split_init,
            "log_q1": lq, "log_q1_se": lq_se, "log_q1_ti": lti,
            "q1": q1_val, "q1_se": q1_se, "min_swap": min_sw, "elapsed_s": time.time() - tp,
        }
        single_rows.append(row)
        print(f"  [1A] {gname:16s} L={L} b={b:.2f} (M={M:2d} {row['elapsed_s']:5.1f}s min_sw={min_sw:.3f}) | "
              f"log_q1 = {lq:+.4f} ± {lq_se:.4f} (TI={lti:+.4f}) | q1 = {q1_val:.5f} ± {q1_se:.5f}", flush=True)

    # 1B. KT-2 TRUE O(2) Non-Perturbative 16-Sector Bridge on L=3, 4 (b=2.20, 2.50, 3.00) + Exact 1-loop Calibration
    o2_mc_rows = []
    for idx, (L, b) in enumerate([(3, 2.20), (3, 2.50), (3, 3.00), (4, 2.20), (4, 2.50), (4, 3.00)]):
        tp = time.time()
        M = 31 if L == 3 else 45
        lams = _make_eta_lambdas(M)
        n_burn = 60 if L == 3 else 50
        n_meas = 150 if L == 3 else 110
        # Measure sequential steps w=0->1 (axis 3), 1->2 (axis 2), 2->3 (axis 1), 3->4 (axis 0)
        # Note: sum gives exact log r_1, log r_2, log r_3, log r_4 with propagated jackknife SE!
        step_d = []
        min_sw_all = 1.0
        for step_i, (cm_prev, baxis) in enumerate([(0, 3), (8, 2), (12, 1), (14, 0)]):
            tasks = [
                (L, cm_prev, baxis, b, lams, n_burn, 2, n_meas,
                 51200000 + idx * 10000 + step_i * 1000 + s * 13,
                 51250000 + idx * 10000 + step_i * 1000 + s * 19)
                for s in range(12)
            ]
            res = list(pool.map(_worker_o2_eta_pair, tasks))
            step_d.append(np.array([r["d_log_r"] for r in res]))
            min_sw_all = min(min_sw_all, min(r["min_swap"] for r in res))
        # Per-seed cumulative log r_1..4 -> exact q_1^{O(2)} per seed!
        lr1_s = step_d[0]
        lr2_s = lr1_s + step_d[1]
        lr3_s = lr2_s + step_d[2]
        lr4_s = lr3_s + step_d[3]
        # Grab matching U(1) q1(L; b)
        u1_match = next(r for r in single_rows if r["group"] == "U(1)" and r["L"] == L and abs(r["b"] - b) < 1e-9)
        q1_u1 = u1_match["q1"]
        q1_seeds = []
        lq1_seeds = []
        for s in range(12):
            r1, r2, r3, r4 = math.exp(lr1_s[s]), math.exp(lr2_s[s]), math.exp(lr3_s[s]), math.exp(lr4_s[s])
            q = (q1_u1 + 2*r1*q1_u1 + 2*r1 + r2*q1_u1 + 5*r2 + 4*r3 + r4) / (1.0 + 4*r1 + 6*r2 + 4*r3 + r4)
            q1_seeds.append(q)
            lq1_seeds.append(math.log(q))
        m_lr1, se_lr1 = mean_se(lr1_s)
        m_lr2, se_lr2 = mean_se(lr2_s)
        m_lq, se_lq = mean_se(lq1_seeds)
        m_q, se_q = mean_se(q1_seeds)
        # Also fit effective b_eff matching log r_1 to exact 1-loop formula
        g_bare = exact_o2_1loop_q1(L, b)
        # Exact shift d(log r1) = -1.5 log(b_eff / b) => b_eff = b * exp(-(m_lr1 - g_bare["log_r"][1])/1.5)
        b_eff_fit = b * math.exp(-(m_lr1 - g_bare["log_r"][1]) / 1.5)
        g_eff = exact_o2_1loop_q1(L, b_eff_fit)
        row = {
            "group": "TRUE_O(2)_16SEC_MC", "L": L, "b": b, "M": M,
            "log_r1": m_lr1, "log_r1_se": se_lr1, "log_r2": m_lr2, "log_r2_se": se_lr2,
            "log_q1": m_lq, "log_q1_se": se_lq, "q1": m_q, "q1_se": se_q,
            "log_q1_1loop_bare": g_bare["log_q1"], "b_eff_fit": b_eff_fit,
            "log_q1_1loop_beff": g_eff["log_q1"], "min_swap": min_sw_all, "elapsed_s": time.time() - tp,
        }
        o2_mc_rows.append(row)
        print(f"  [1B] TRUE_O(2)_16SEC  L={L} b={b:.2f} (M={M:2d} {row['elapsed_s']:5.1f}s min_sw={min_sw_all:.3f}) | "
              f"log_r1={m_lr1:+.3f}±{se_lr1:.3f} | log_q1={m_lq:+.4f}±{se_lq:.4f} (1loop_bare={g_bare['log_q1']:+.3f}, b_eff={b_eff_fit:.2f}) | q1={m_q:.5f}", flush=True)

    # Exact 1-loop L = 3, 4, 6, 8, 16, 32 scaling table for TRUE O(2) using calibrated b_eff per b!
    o2_analytic_scaling = {}
    for b in [2.20, 2.50, 3.00]:
        beffs = [r["b_eff_fit"] for r in o2_mc_rows if abs(r["b"] - b) < 1e-9]
        beff_mean = float(np.mean(beffs))
        o2_analytic_scaling[f"{b:.2f}"] = {
            "b_eff_calibrated": beff_mean,
            "by_L": {str(L): exact_o2_1loop_q1(L, beff_mean) for L in [3, 4, 6, 8, 16, 32]},
        }

    # Verify TRUE O(2) exact twist-eater identity log q_1(h=0001) == 0 on 4^4 b=2.50
    lams17 = _make_twist_lambdas(17)
    te_res = list(pool.map(_worker_bar_pt, [
        (4, 2, 0, 8, 0, 2.50, lams17, 1, 60, 2, 150, 0, 51300000 + s * 17) for s in range(12)
    ]))
    te_lq, te_se = mean_se([r["lr_bar"] for r in te_res])
    print(f"  [1B-CHECK] TRUE_O(2) h=(0,0,0,1) 4^4 b=2.50 exact identity check: log_q1 = {te_lq:+.4f} ± {te_se:.4f} (exact = 0.0000!)", flush=True)

    # 1C. Scale-doubling RG ratios q_1(6; b)/q_1(3; b) and q_1(8; b)/q_1(4; b)
    rg_ratios = []
    def _find_s(gname, L, b):
        return next((r for r in single_rows if r["group"] == gname and r["L"] == L and abs(r["b"] - b) < 1e-9), None)
    for gname in ["SU(2)", "U(1)"]:
        for (L1, L2) in [(3, 6), (4, 8)]:
            for b in [2.20, 2.50, 3.00]:
                r1, r2 = _find_s(gname, L1, b), _find_s(gname, L2, b)
                if r1 is None or r2 is None:
                    continue
                dlog = r2["log_q1"] - r1["log_q1"]
                dlog_se = math.hypot(r1["log_q1_se"], r2["log_q1_se"])
                ratio = math.exp(dlog)
                ratio_se = ratio * dlog_se
                z = dlog / max(dlog_se, 1e-12)
                rg_ratios.append({
                    "group": gname, "pair": f"{L1}->{L2}", "b": b,
                    "d_log_q1": dlog, "d_log_q1_se": dlog_se,
                    "ratio_q2_over_q1": ratio, "ratio_se": ratio_se, "z_above_1": z,
                })
                print(f"  [1C RG] {gname:8s} {L1}->{L2} b={b:.2f} | d_log_q1 = {dlog:+.4f} ± {dlog_se:.4f} ({z:+.2f}σ) | "
                      f"q1({L2})/q1({L1}) = {ratio:.4f} ± {ratio_se:.4f}", flush=True)
    for b in [2.20, 2.50, 3.00]:
        sc = o2_analytic_scaling[f"{b:.2f}"]["by_L"]
        for (L1, L2) in [(3, 6), (4, 8), (8, 16), (16, 32)]:
            dlog = sc[str(L2)]["log_q1"] - sc[str(L1)]["log_q1"]
            ratio = math.exp(dlog)
            rg_ratios.append({
                "group": "TRUE_O(2)_16SEC_CAL", "pair": f"{L1}->{L2}", "b": b,
                "d_log_q1": dlog, "d_log_q1_se": 0.0,
                "ratio_q2_over_q1": ratio, "ratio_se": 0.0, "z_above_1": 0.0,
            })
        print(f"  [1C RG] TRUE_O(2) b={b:.2f} (16-sec cal b_eff={o2_analytic_scaling[f'{b:.2f}']['b_eff_calibrated']:.2f}): "
              f"q1(6)/q1(3)={math.exp(sc['6']['log_q1']-sc['3']['log_q1']):.4f}, "
              f"q1(8)/q1(4)={math.exp(sc['8']['log_q1']-sc['4']['log_q1']):.4f}, "
              f"q1(32)/q1(16)={math.exp(sc['32']['log_q1']-sc['16']['log_q1']):.4f}, "
              f"q1(32)={sc['32']['q1']:.5f}", flush=True)

    # 1D. Double-twist ratio Z_{23,01} / Z_{23} (#130's tau_s & Route C Thm M3P2-A3!) on 4^4 at b = 2.30, 3.00
    dt_specs = [
        (0, "SU(2)",             0, 2.30),
        (0, "SU(2)",             0, 3.00),
        (1, "U(1)",              0, 2.30),
        (1, "U(1)",              0, 3.00),
        (2, "TRUE_O(2)_TE_h0001", 8, 2.30),
        (2, "TRUE_O(2)_TE_h0001", 8, 3.00),
    ]
    double_rows = []
    lams21 = _make_twist_lambdas(21)
    for idx, (grp, gname, cmask, b) in enumerate(dt_specs):
        tp = time.time()
        n_or = 1 if grp in (0, 1) else 0
        tasks = [
            (4, grp, 1, cmask, 0, b, lams21, 1, 80, 2, 200, n_or, 51400000 + idx * 1000 + s * 17)
            for s in range(12)
        ]
        res = list(pool.map(_worker_bar_pt, tasks))
        lq, lq_se = mean_se([r["lr_bar"] for r in res])
        lti, _ = mean_se([r["lr_ti"] for r in res])
        min_sw = float(min(r["min_swap"] for r in res))
        ratio = math.exp(lq)
        row = {
            "group": gname, "grp": grp, "c_mask": cmask, "L": 4, "b": b,
            "log_Z2301_over_Z23": lq, "log_se": lq_se, "log_ti": lti,
            "Z2301_over_Z23": ratio, "min_swap": min_sw, "elapsed_s": time.time() - tp,
        }
        double_rows.append(row)
        print(f"  [1D DOUBLE-TWIST] {gname:20s} 4^4 b={b:.2f} ({row['elapsed_s']:4.1f}s min_sw={min_sw:.3f}) | "
              f"log(Z_2301/Z_23) = {lq:+.4f} ± {lq_se:.4f} (TI={lti:+.4f}) | ratio = {ratio:.5e}", flush=True)

    return {
        "elapsed_s": time.time() - t0,
        "single_twist": single_rows,
        "o2_16sec_mc": o2_mc_rows,
        "o2_analytic_scaling": o2_analytic_scaling,
        "o2_te_identity_check": {"log_q1": te_lq, "se": te_se},
        "rg_ratios": rg_ratios,
        "double_twist": double_rows,
    }


# ==============================================================================
# EXPERIMENT 2: 4D & 3D ADJOINT COVARIANT LAPLACIAN GAP + D_comm + MAKEENKO-MIGDAL
# ==============================================================================
def _worker_adj_one(args):
    L, grp, b, n_therm, seed = args
    lib = _get_lib_adj()
    dim = 3 if grp == 0 else 1
    N4, N3 = dim * (L ** 4), dim * (L ** 3)
    m4, m3 = N4 * (1 + 8 * dim), N3 * (1 + 6 * dim)
    d4 = np.empty(m4, dtype=np.float64); i4 = np.empty(m4, dtype=np.int32); p4 = np.empty(N4 + 1, dtype=np.int32); n4 = ctypes.c_int32()
    d3 = np.empty(m3, dtype=np.float64); i3 = np.empty(m3, dtype=np.int32); p3 = np.empty(N3 + 1, dtype=np.int32); n3 = ctypes.c_int32()
    obs = np.empty(8, dtype=np.float64)
    n_or = 2 if grp in (0, 1) else 0
    lib.wave51_adj_sample_config(
        L, grp, float(b), n_therm, n_or, int(seed), 0,
        d4.ctypes.data_as(c_dbl_p), i4.ctypes.data_as(c_i32_p), p4.ctypes.data_as(c_i32_p), ctypes.byref(n4),
        d3.ctypes.data_as(c_dbl_p), i3.ctypes.data_as(c_i32_p), p3.ctypes.data_as(c_i32_p), ctypes.byref(n3),
        obs.ctypes.data_as(c_dbl_p),
    )
    A4 = csr_matrix((d4[:n4.value], i4[:n4.value], p4), shape=(N4, N4))
    A3 = csr_matrix((d3[:n3.value], i3[:n3.value], p3), shape=(N3, N3))
    ev4 = np.sort(eigsh(A4, k=5, which="SA", tol=1e-7, maxiter=5000, return_eigenvectors=False))
    ev3 = np.sort(eigsh(A3, k=5, which="SA", tol=1e-7, maxiter=5000, return_eigenvectors=False))
    return {
        "ev4": [float(x) for x in ev4],
        "ev3": [float(x) for x in ev3],
        "obs": [float(x) for x in obs],
    }


def run_exp2(pool):
    print("\n" + "=" * 100, flush=True)
    print("EXP 2: 4D & 3D ADJOINT COVARIANT LAPLACIAN GAP + D_comm + MAKEENKO-MIGDAL FIGURE-8", flush=True)
    print("=" * 100, flush=True)
    t0 = time.time()

    specs = []
    # Full 3-group grid: L in {4, 6, 8} x b in {2.30, 3.00, 4.00, 6.00}
    for L in [4, 6, 8]:
        for b in [2.30, 3.00, 4.00, 6.00]:
            specs.append((0, "SU(2)", L, b, 24))
            specs.append((1, "U(1)", L, b, 12))
            specs.append((2, "TRUE_O(2)", L, b, 12))
    # Deep weak-coupling SU(2) scaling check: b in {8.00, 12.00} across L in {4, 6, 8}
    for L in [4, 6, 8]:
        for b in [8.00, 12.00]:
            specs.append((0, "SU(2)", L, b, 24))
    # Large-volume SU(2) check: L = 10 at b in {3.00, 4.00, 6.00}
    for b in [3.00, 4.00, 6.00]:
        specs.append((0, "SU(2)", 10, b, 12))

    rows = []
    for idx, (grp, gname, L, b, n_cfg) in enumerate(specs):
        tp = time.time()
        n_therm = 200 if L <= 8 else 140
        tasks = [(L, grp, b, n_therm, 52000000 + idx * 1000 + s * 29) for s in range(n_cfg)]
        res = list(pool.map(_worker_adj_one, tasks))

        l4_0, l4_0_se = mean_se([r["ev4"][0] for r in res])
        l4_1, l4_1_se = mean_se([r["ev4"][1] for r in res])
        l4_3, l4_3_se = mean_se([r["ev4"][3] for r in res])
        l3_0, l3_0_se = mean_se([r["ev3"][0] for r in res])
        l3_1, l3_1_se = mean_se([r["ev3"][1] for r in res])
        l3_3, l3_3_se = mean_se([r["ev3"][3] for r in res])

        plaq, plaq_se     = mean_se([r["obs"][0] for r in res])
        dcomm, dcomm_se   = mean_se([r["obs"][1] for r in res])
        frob, frob_se     = mean_se([r["obs"][2] for r in res])
        fig8_ex, fig8_se  = mean_se([r["obs"][3] for r in res])
        chi_ab, _         = mean_se([r["obs"][4] for r in res])
        mm_lhs, mm_lhs_se = mean_se([r["obs"][5] for r in res])
        mm_rhs, mm_rhs_se = mean_se([r["obs"][6] for r in res])
        f_ref             = float(np.mean([r["obs"][7] for r in res]))

        free_gap = 4.0 * math.sin(math.pi / L) ** 2
        row = {
            "group": gname, "grp": grp, "L": L, "b": b, "n_cfg": n_cfg,
            "free_4sin2": free_gap,
            "lam4_0": l4_0, "lam4_0_se": l4_0_se, "lam4_0_x_b": l4_0 * b,
            "lam4_1": l4_1, "lam4_1_se": l4_1_se,
            "lam4_3": l4_3, "lam4_3_se": l4_3_se,
            "lam3_0": l3_0, "lam3_0_se": l3_0_se, "lam3_0_x_b": l3_0 * b,
            "lam3_1": l3_1, "lam3_1_se": l3_1_se,
            "lam3_3": l3_3, "lam3_3_se": l3_3_se,
            "plaq": plaq, "plaq_se": plaq_se,
            "D_comm": dcomm, "D_comm_se": dcomm_se, "D_comm_x_b2": dcomm * b * b,
            "frob_comm": frob, "frob_comm_se": frob_se,
            "fig8_excess": fig8_ex, "fig8_excess_se": fig8_se,
            "chi_A_chi_B": chi_ab,
            "R_fig8_MM": mm_lhs / max(chi_ab, 1e-12),
            "MM_LHS": mm_lhs, "MM_LHS_se": mm_lhs_se,
            "MM_RHS": mm_rhs, "MM_RHS_se": mm_rhs_se,
            "frac_ref": f_ref,
            "elapsed_s": time.time() - tp,
        }
        rows.append(row)
        if grp == 0 or (L in (4, 8) and b in (2.30, 6.00)):
            print(f"  [EXP2] {gname:9s} L={L:2d} b={b:5.2f} ({row['elapsed_s']:4.1f}s) | "
                  f"4D_l0={l4_0:.5f}±{l4_0_se:.5f} (b*l0={l4_0*b:.3f}, free={free_gap:.4f}) | "
                  f"3D_l0={l3_0:.5f} (b*l0={l3_0*b:.3f}) | Dc={dcomm:.5f} (b2*Dc={dcomm*b*b:.3f}) | "
                  f"R_MM={row['R_fig8_MM']:.4f} (L/R={mm_lhs:.4f}/{mm_rhs:.4f})", flush=True)

    # Power-law scaling fit of SU(2) lam4_0(b) and lam3_0(b) at L = 8 across b = 3..12!
    su2_l8 = [r for r in rows if r["group"] == "SU(2)" and r["L"] == 8 and r["b"] >= 3.0]
    log_b = np.log([r["b"] for r in su2_l8])
    p4_fit = float(-np.polyfit(log_b, np.log([r["lam4_0"] for r in su2_l8]), 1)[0])
    p3_fit = float(-np.polyfit(log_b, np.log([r["lam3_0"] for r in su2_l8]), 1)[0])
    pdc_fit = float(-np.polyfit(log_b, np.log([r["D_comm"] for r in su2_l8]), 1)[0])
    print(f"  [EXP2 FIT L=8 SU(2) b=3..12] lam4_0 ~ b^(-{p4_fit:.3f}), lam3_0 ~ b^(-{p3_fit:.3f}), D_comm ~ b^(-{pdc_fit:.3f})", flush=True)

    return {
        "elapsed_s": time.time() - t0,
        "rows": rows,
        "power_fits_L8_b3_12": {"p_lam4_0": p4_fit, "p_lam3_0": p3_fit, "p_D_comm": pdc_fit},
    }


# ==============================================================================
# EXPERIMENT 3: HIGH-b (b=16, 32) ASYMPTOTIC SCALING — polar_sym19 vs polar_ape2
# ==============================================================================
def _worker_exp3_one_V(args):
    LF, grp, cmode, pin_mode, b, kappa, h, n_burn, spm, n_meas, n_c, cseed, ch_base = args
    lib = _get_lib_s19()
    LC = LF // 2
    EC = 4 * (LC ** 4)
    dim = 3 if grp == 0 else 1
    sdim = dim * EC
    vlen = (4 * EC) if grp == 0 else EC
    dt = spm * h
    max_lag = min(n_meas // 3, 250)
    k2 = kappa * kappa

    V_lg = np.empty(vlen, dtype=np.float64)
    score_list = []
    accs, p_cs, lgs, n_rfs, n_rcs, n_rfib = [], [], [], [], [], []
    for c in range(n_c):
        Vo = np.empty(vlen, dtype=np.float64)
        sco = np.empty((n_meas, sdim), dtype=np.float64)
        meta = np.empty(7, dtype=np.float64)
        lib.wave51_sym19_run_chain(
            LF, grp, cmode, pin_mode, float(b), float(kappa),
            float(h), n_burn, spm, n_meas, int(cseed), int(ch_base + c * 23),
            Vo.ctypes.data_as(c_dbl_p), sco.ctypes.data_as(c_dbl_p), meta.ctypes.data_as(c_dbl_p),
        )
        if c == 0:
            V_lg[:] = Vo
        score_list.append(sco)
        accs.append(float(meta[0]))
        p_cs.append(float(meta[2]))
        lgs.append(float(meta[3]))
        n_rfs.append(int(round(meta[4])))
        n_rcs.append(int(round(meta[5])))
        n_rfib.append(int(round(meta[6])))

    g_ab = 0 if grp == 0 else 1

    # 1. Exact 100% gauge-invariant k=0 Polyakov loop mode R(poly_k0)
    grads_pk0 = build_poly_k0_grad_gen(LC, g_ab, V_lg)
    denom_pk0 = float(np.sum(grads_pk0 ** 2))
    projs_pk0 = [sc @ grads_pk0 for sc in score_list]
    _, I_pk0, _ = zero_bias_loo_gk_ts(projs_pk0, dt, max_lag, b)
    Q_pk0 = float(k2 * I_pk0)
    R_pk0_pt = Q_pk0 / max(denom_pk0, 1e-18)

    # 2. Horizontal space Q_H(V_lg) & Landau-gauge k=0 toron subspace M_12 / M_4
    Q_H, _ = build_coarse_horiz_basis_gen(LC, g_ab, V_lg)
    d_H = Q_H.shape[1]
    S_H = [sc @ Q_H for sc in score_list]

    _, I_tr, _ = zero_bias_loo_gk_ts(S_H, dt, max_lag, b)
    R_iso = float(k2 * I_tr / d_H)

    B_tor = build_k0_toron_basis_gen(LC, g_ab)
    M_tor = Q_H.T @ B_tor
    U_s, svals, _ = np.linalg.svd(M_tor, full_matrices=False)
    keep = svals > 1e-6
    Q_tor = U_s[:, keep]
    n_tor = int(Q_tor.shape[1])
    projs_tor = [s @ Q_tor for s in S_H]

    # 2a. M_12 (or M_4) trace average
    _, I_tor, _ = zero_bias_loo_gk_ts(projs_tor, dt, max_lag, b)
    M12_tr = float(k2 * I_tor / max(n_tor, 1))

    # 2b. Top-4 highest-sv Cartan toron trace
    n_c4 = min(4, n_tor)
    projs_c4 = [p[:, :n_c4] for p in projs_tor]
    _, I_c4, _ = zero_bias_loo_gk_ts(projs_c4, dt, max_lag, b)
    M4_cartan = float(k2 * I_c4 / max(n_c4, 1))

    # 2c. M_12 (or M_4) top eigenvalue CV (Bartlett window covering t*b = 2.0!)
    K_w = min(max_lag // 2, max(25, int(round(2.0 / (dt * b)))))
    mu_tor = np.mean([p.mean(axis=0) for p in projs_tor], axis=0)
    G_tor = np.empty((n_c, n_tor, n_tor), dtype=np.float64)
    for c in range(n_c):
        xc = projs_tor[c] - mu_tor[None, :]
        mat = 0.5 * (xc.T @ xc) / n_meas
        for lag in range(1, K_w + 1):
            w = 1.0 - lag / (K_w + 1.0)
            Cl = (xc[:-lag].T @ xc[lag:]) / (n_meas - lag)
            mat += w * 0.5 * (Cl + Cl.T)
        G_tor[c] = dt * mat
    G_tor_tot = G_tor.sum(axis=0)
    cm_tor = np.array([p.mean(axis=0) for p in projs_tor])
    acfs_top = np.empty((n_c, max_lag + 1), dtype=np.float64)
    for c in range(n_c):
        G_tr = (G_tor_tot - G_tor[c]) / (n_c - 1.0)
        G_tr = 0.5 * (G_tr + G_tr.T)
        _, ev = np.linalg.eigh(G_tr)
        v_top = ev[:, -1]
        trm = np.delete(cm_tor, c, axis=0) @ v_top
        acfs_top[c] = fft_autocorr(projs_tor[c] @ v_top, float(trm.mean()), max_lag) - float(trm.var(ddof=1)) / (n_c - 1.0)
    _, I_top, _ = integrate_acf_twoscale(acfs_top.mean(axis=0), dt, b)
    M12_top = float(k2 * I_top)

    # 2d. Full d_H worst-case C_gk_cv (144D on LC=2, 729D on LC=3)
    mu_all = np.mean([s.mean(axis=0) for s in S_H], axis=0)
    G_w = np.empty((n_c, d_H, d_H), dtype=np.float64)
    for c in range(n_c):
        xc = S_H[c] - mu_all[None, :]
        mat = 0.5 * (xc.T @ xc) / n_meas
        for lag in range(1, K_w + 1):
            w = 1.0 - lag / (K_w + 1.0)
            Cl = (xc[:-lag].T @ xc[lag:]) / (n_meas - lag)
            mat += w * 0.5 * (Cl + Cl.T)
        G_w[c] = dt * mat
    G_tot = G_w.sum(axis=0)
    cm_H = np.array([s.mean(axis=0) for s in S_H])
    acfs_gk = np.empty((n_c, max_lag + 1), dtype=np.float64)
    for c in range(n_c):
        G_tr = (G_tot - G_w[c]) / (n_c - 1.0)
        G_tr = 0.5 * (G_tr + G_tr.T)
        _, ev = np.linalg.eigh(G_tr)
        v_gk = ev[:, -1]
        trm = np.delete(cm_H, c, axis=0) @ v_gk
        acfs_gk[c] = fft_autocorr(S_H[c] @ v_gk, float(trm.mean()), max_lag) - float(trm.var(ddof=1)) / (n_c - 1.0)
    _, I_gk, _ = integrate_acf_twoscale(acfs_gk.mean(axis=0), dt, b)
    C_gk_cv = float(k2 * I_gk)

    return {
        "Q_pk0": Q_pk0, "D_pk0": denom_pk0, "R_pk0_pt": R_pk0_pt,
        "R_iso": R_iso, "M12_tr": M12_tr, "M4_cartan": M4_cartan,
        "M12_top": M12_top, "C_gk_cv": C_gk_cv,
        "min_acc": float(min(accs)), "mean_P_coarse": float(np.mean(p_cs)),
        "lg_tr": float(lgs[0]), "sv_min": float(svals.min()), "sv_max": float(svals.max()),
        "n_ref_fine": int(n_rfs[0]), "n_ref_coarse": int(n_rcs[0]), "n_ref_fiber_acc": int(sum(n_rfib)),
    }


def run_exp3(pool):
    print("\n" + "=" * 100, flush=True)
    print("EXP 3: HIGH-b (b=16, 32) ASYMPTOTIC SCALING — polar_sym19(0.10, 0.15, 0) a=19 vs polar_ape2(1/4) a=20", flush=True)
    print("=" * 100, flush=True)
    t0 = time.time()

    # Spec: (LF, ens_name, cmode, pin_mode, kname, grp, gname, alpha, b, n_V)
    specs = [
        # 1. Exact V=I baseline (A0_EXACT_FLAT): directly tests 1-loop 4 - c_1^{flat}/b (n_V=6 independent 6-chain groups = 36 chains!)
        (4, "A0_FLAT",    0, 0, "ape2",  0, "SU(2)",     20.0, 16.0,  6),
        (4, "A0_FLAT",    0, 0, "ape2",  0, "SU(2)",     20.0, 32.0,  6),
        (4, "A0_FLAT",    0, 3, "sym19", 0, "SU(2)",     19.0, 16.0,  6),
        (4, "A0_FLAT",    0, 3, "sym19", 0, "SU(2)",     19.0, 32.0,  6),
        (4, "A0_FLAT",    0, 3, "sym19", 1, "U(1)",      19.0, 32.0,  6),
        (4, "A0_FLAT",    0, 3, "sym19", 2, "TRUE_O(2)", 19.0, 32.0,  6),
        # 2. Perturbative P_mu ~ I basin (A2_PERT_PI) at b=16, 32 + KT-1/KT-2 b=32 controls
        (4, "A2_PERT_PI", 3, 0, "ape2",  0, "SU(2)",     20.0, 16.0, 12),
        (4, "A2_PERT_PI", 3, 0, "ape2",  0, "SU(2)",     20.0, 32.0, 12),
        (4, "A2_PERT_PI", 3, 3, "sym19", 0, "SU(2)",     19.0, 16.0, 12),
        (4, "A2_PERT_PI", 3, 3, "sym19", 0, "SU(2)",     19.0, 32.0, 12),
        (4, "A2_PERT_PI", 3, 0, "ape2",  1, "U(1)",      20.0, 32.0, 12),
        (4, "A2_PERT_PI", 3, 3, "sym19", 1, "U(1)",      19.0, 32.0, 12),
        (4, "A2_PERT_PI", 3, 0, "ape2",  2, "TRUE_O(2)", 20.0, 32.0, 12),
        (4, "A2_PERT_PI", 3, 3, "sym19", 2, "TRUE_O(2)", 19.0, 32.0, 12),
        # 3. Full equilibrium mu_c (A1_FULL_EQ) at b=16, 32
        (4, "A1_FULL_EQ", 2, 0, "ape2",  0, "SU(2)",     20.0, 32.0, 12),
        (4, "A1_FULL_EQ", 2, 3, "sym19", 0, "SU(2)",     19.0, 16.0, 12),
        (4, "A1_FULL_EQ", 2, 3, "sym19", 0, "SU(2)",     19.0, 32.0, 12),
        # 4. Volume check 6^4 -> 3^4 (A2_PERT_PI at b=16)
        (6, "A2_PERT_PI", 3, 0, "ape2",  0, "SU(2)",     20.0, 16.0,  4),
        (6, "A2_PERT_PI", 3, 3, "sym19", 0, "SU(2)",     19.0, 16.0,  4),
        (6, "A2_PERT_PI", 3, 3, "sym19", 1, "U(1)",      19.0, 16.0,  4),
    ]

    n_c = 6
    n_meas = 750
    n_burn = 220
    rows = []
    global_min_acc = 1.0

    for idx, (LF, ens, cmode, pin_mode, kname, grp, gname, alpha, b, n_V) in enumerate(specs):
        tp = time.time()
        kappa = alpha * b
        scale = 2.30 / b
        h_base = 0.00040 if grp == 0 else 0.00060
        stiff = 1.0 + (0.034 if grp == 0 else 0.030) * (alpha - 2.5)
        h = h_base * scale / stiff
        dt_target = 0.020 * scale
        spm = max(1, int(round(dt_target / h)))
        dt = spm * h

        tasks = [
            (LF, grp, cmode, pin_mode, b, kappa, h, n_burn, spm, n_meas, n_c,
             53000000 + idx * 1000 + iv * 41,
             53500000 + idx * 10000 + iv * 200)
            for iv in range(n_V)
        ]
        v_res = list(pool.map(_worker_exp3_one_V, tasks))
        min_acc = float(min(vr["min_acc"] for vr in v_res))
        global_min_acc = min(global_min_acc, min_acc)

        Qs = np.array([vr["Q_pk0"] for vr in v_res])
        Ds = np.array([vr["D_pk0"] for vr in v_res])
        if float(Ds.sum()) > 1e-12:
            R_pk0_avg, R_pk0_se = jackknife_ratio(Qs, Ds)
            c1_pk0, c1_pk0_se = b * (4.0 - R_pk0_avg), b * R_pk0_se
            pk0_str = f"R(po0)={R_pk0_avg:.3f}±{R_pk0_se:.3f} (c1={c1_pk0:+.2f})"
        else:
            R_pk0_avg, R_pk0_se, c1_pk0, c1_pk0_se = None, None, None, None
            pk0_str = "R(po0)=N/A(V=I)"
        m12_tr, m12_tr_se   = mean_se([vr["M12_tr"] for vr in v_res])
        m4_c, m4_c_se       = mean_se([vr["M4_cartan"] for vr in v_res])
        m12_top, m12_top_se = mean_se([vr["M12_top"] for vr in v_res])
        cgk, cgk_se         = mean_se([vr["C_gk_cv"] for vr in v_res])
        riso, riso_se       = mean_se([vr["R_iso"] for vr in v_res])

        row = {
            "LF": LF, "LC": LF // 2, "ensemble": ens, "coarse_mode": cmode,
            "kernel": kname, "pin_mode": pin_mode, "group": gname, "grp": grp,
            "alpha": alpha, "b": b, "kappa": kappa, "n_V": n_V, "n_c": n_c, "n_meas": n_meas,
            "h": h, "spm": spm, "dt": dt, "min_acc": min_acc,
            "mean_P_coarse": float(np.mean([vr["mean_P_coarse"] for vr in v_res])),
            "mean_lg_tr": float(np.mean([vr["lg_tr"] for vr in v_res])),
            "mean_sv_min": float(np.mean([vr["sv_min"] for vr in v_res])),
            "M12_tr": m12_tr, "M12_tr_se": m12_tr_se,
            "c1_M12_tr": b * (4.0 - m12_tr), "c1_M12_tr_se": b * m12_tr_se,
            "M4_cartan": m4_c, "M4_cartan_se": m4_c_se,
            "c1_M4_cartan": b * (4.0 - m4_c), "c1_M4_cartan_se": b * m4_c_se,
            "M12_top": m12_top, "M12_top_se": m12_top_se,
            "C_gk_cv": cgk, "C_gk_cv_se": cgk_se,
            "R_iso": riso, "R_iso_se": riso_se,
            "R_poly_k0": R_pk0_avg, "R_poly_k0_se": R_pk0_se,
            "c1_poly_k0": c1_pk0, "c1_poly_k0_se": c1_pk0_se,
            "tot_ref_fine": int(sum(vr["n_ref_fine"] for vr in v_res)),
            "tot_ref_coarse": int(sum(vr["n_ref_coarse"] for vr in v_res)),
            "tot_ref_fiber_acc": int(sum(vr["n_ref_fiber_acc"] for vr in v_res)),
            "elapsed_s": time.time() - tp,
        }
        rows.append(row)
        print(
            f"  [EXP3 {LF}^4 {ens:10s}] {kname:5s} a={alpha:4.1f} {gname:9s} b={b:4.1f} ({row['elapsed_s']:5.1f}s acc>={min_acc:.4f} lg={row['mean_lg_tr']:.3f}) | "
            f"M12={m12_tr:.3f}±{m12_tr_se:.3f} (c1={row['c1_M12_tr']:+.2f}±{row['c1_M12_tr_se']:.2f}) "
            f"M4c={m4_c:.3f}±{m4_c_se:.3f} top={m12_top:.3f} Cgk={cgk:.3f} | {pk0_str}",
            flush=True,
        )

    return {
        "elapsed_s": time.time() - t0,
        "global_min_acc": global_min_acc,
        "rows": rows,
    }


def main():
    t0 = time.time()
    st = run_all_selftests()

    ctx = mp.get_context("spawn")
    with ProcessPoolExecutor(max_workers=N_WORKERS, mp_context=ctx) as pool:
        e1 = run_exp1(pool)
        e2 = run_exp2(pool)
        e3 = run_exp3(pool)

    out = {
        "wave": 51,
        "label": "WAVE51_MECHANISM_DISCOVERY_LAB",
        "epistemic_label": "EMPIRICAL DIAGNOSTIC",
        "total_elapsed_s": time.time() - t0,
        "selftests": st,
        "exp1_twist_rg": e1,
        "exp2_adj_laplacian": e2,
        "exp3_sym19_vs_ape2": e3,
    }
    with open(OUT_JSON, "w") as f:
        json.dump(out, f, indent=2)
    print("\n" + "=" * 100, flush=True)
    print(f"WAVE 51 MECHANISM DISCOVERY LAB COMPLETED IN {out['total_elapsed_s']:.1f}s -> {OUT_JSON}", flush=True)
    print("=" * 100, flush=True)


if __name__ == "__main__":
    main()
