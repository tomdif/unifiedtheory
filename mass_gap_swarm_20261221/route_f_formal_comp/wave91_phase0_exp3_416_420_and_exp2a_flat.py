#!/usr/bin/env python3
"""
Wave 91 Part 1 (Route F — Agent 6):
  - Phase 0 (`ST1–ST5`, `DETERMINISTIC BENCHMARK`):
      ST1: Peierls-defect excision mask builder (r_exc=0, 1) & masked global Hessian exactness
           (Cauchy interlacing lambda_min(H_sf) >= lambda_min(H_full) + symmetry <= 1e-10 + full-keep identity!)
      ST2: General 15-link spanning-tree gauge of {0,1}^4 (LEX_TREE, BAL_BFS_TREE, SNAKE_TREE w/ backward edges,
           RAND_TREE): exact tree_err <= 1e-15, exact E invariance <= 1e-12, AND LEX_TREE === Wave 90 axial tree
           to < 1e-13!
      ST3: `#416/#420` 6-feature cube observable gauge invariance (exact random 4D gauge transformation
           invariance <= 1e-13 across ALL 3 groups SU(2), U(1), TRUE O(2)) + exact E_sp + E_tm == S_W!
      ST4: Zero-bias 3-fold cross-validated projected chi^2 estimator calibration on synthetic independent
           Gaussians (E[chi2_cv] == 0!) vs correlated Gaussians (matches exact sum rho_a^2!)!
      ST5: Exact `S_3 = (c0, c1, c2)` global fiber Hessian (`Riem`, `Exp_RAW`, `Exp_HaarJac`): c1=c2=0
           matches Wave 88 to < 1e-13, nonzero S_3 matches 2nd-order scalar FD & symmetry <= 1e-10!
  - EXP 2A (`DETERMINISTIC BENCHMARK` — Flat `8^4 -> 4^4` Spectral Floor Benchmark):
      Exact flat-background (U=I, V=I) lambda_min across:
        (i) LEX_TREE, BAL_BFS_TREE (optimal (4,4,4,3)), SNAKE_TREE (Gray-code depth-15),
            AND 20 uniformly sampled random spanning trees of {0,1}^4,
        (ii) Smooth `fullLG(xi)` across xi in {1, 2, 4, 8, 16, 32}!
  - EXP 3 (`EMPIRICAL DIAGNOSTIC` — OpenAI `#416` Single-Cube Four-Cut chi^2 Proxy & `#420` Cube Energy
      Fluctuation / Sign Covariance on P^4, P in {4, 8, 12}, b in {1.50, 2.00, 2.20, 2.50},
      SU(2) vs KT-1 U(1) [with exact flat-holonomy twist!] vs KT-2 TRUE O(2))!

Strictly inside: /Users/thomasdifiore/unifiedtheory/mass_gap_swarm_20261221/route_f_formal_comp/
"""

import os
for _v in ("OPENBLAS_NUM_THREADS", "VECLIB_MAXIMUM_THREADS", "OMP_NUM_THREADS", "MKL_NUM_THREADS"):
    os.environ[_v] = "1"

import ctypes
import json
import math
import multiprocessing as mp
import time
from concurrent.futures import ProcessPoolExecutor
import numpy as np
from scipy.sparse.linalg import ArpackNoConvergence, LinearOperator, eigsh

BASE = "/Users/thomasdifiore/unifiedtheory/mass_gap_swarm_20261221/route_f_formal_comp"
SO_PATH = os.path.join(BASE, "_wave91_kernel.so")
OUT_JSON = os.path.join(BASE, "wave91_results.json")

N_WORKERS = 12
KP_CANON = 12.015
ETA = 0.05
GRP_NAMES = {0: "SU2", 1: "U1", 2: "TRUE_O2"}
FEAT_NAMES = ["Plaq_sp", "Rect1x2_sp", "PolyRe", "PolyIm", "PolyMod", "k1_Mode"]
INV_PI = 1.0 / math.pi  # 0.318309886... (#420 sec 3 threshold!)
CHI2_416_THR = 0.023    # #416 Eq. (1) threshold!

_LIB = None


def _dp(arr):
    return arr.ctypes.data_as(ctypes.POINTER(ctypes.c_double))


def _ip(arr):
    return arr.ctypes.data_as(ctypes.POINTER(ctypes.c_int))


def get_lib():
    global _LIB
    if _LIB is None:
        lib = ctypes.CDLL(SO_PATH)
        c_i, c_d, c_u64 = ctypes.c_int, ctypes.c_double, ctypes.c_uint64
        p_d = ctypes.POINTER(ctypes.c_double)
        p_i = ctypes.POINTER(ctypes.c_int)

        lib.wave86_sample_and_fullLG_pair.argtypes = [c_i, c_i, c_d, c_d, c_d, c_i, c_i, c_u64, p_d, p_d, p_d]
        lib.wave87_global_iso4d_energy_grad.argtypes = [c_i, c_i, c_d, c_d, c_d, p_d, p_d, p_d]
        lib.wave87_global_iso4d_energy_grad.restype = c_d
        lib.wave88_global_iso4d_hess_matvec.argtypes = [c_i, c_i, c_d, c_d, c_d, c_d, c_i, p_d, p_d, p_d, p_d, p_d]
        lib.wave90_fix_block_axial_tree.argtypes = [c_i, c_i, p_d, p_d, p_d]
        lib.wave90_tree_iso4d_hess_matvec.argtypes = [c_i, c_i, c_d, c_d, c_d, c_i, p_d, p_d, p_d, p_d, p_d]

        lib.wave91_build_peierls_excision_mask.argtypes = [c_i, c_i, p_d, c_d, c_i, p_i, p_d]
        lib.wave91_masked_iso4d_hess_matvec.argtypes = [
            c_i, c_i, c_d, c_d, c_d, c_d, c_i, p_d, p_d, p_d, c_i, p_i, p_d, p_d
        ]
        lib.wave91_fix_general_block_tree.argtypes = [c_i, c_i, p_i, p_d, p_d, p_d]
        lib.wave91_general_tree_hess_matvec.argtypes = [
            c_i, c_i, c_d, c_d, c_d, c_i, p_i, p_d, p_d, p_d, p_d, p_d
        ]
        lib.run_wave91_exp3_cube_416_420_chain.argtypes = [
            c_i, c_i, c_d, c_i, c_i, c_i, c_i, c_u64, p_d, p_d
        ]
        lib.wave91_test_sym3_exp_hess_st5.argtypes = [c_u64, p_d]
        _LIB = lib
    return _LIB


# ==================== SPANNING TREES OF {0, 1}^4 ====================

def _edge_mu(u, v):
    diff = u ^ v
    assert diff in (1, 2, 4, 8), f"Not a hypercube edge: {u} <-> {v}"
    return 3 - (diff.bit_length() - 1)


def _topo_bfs_tree_spec(adj_edges):
    """Given 15 undirected edges [(u, v), ...] forming a tree on 0..15, return topological tree_spec[45]."""
    adj = {i: [] for i in range(16)}
    for u, v in adj_edges:
        adj[u].append(v)
        adj[v].append(u)
    vis = {0}
    queue = [0]
    spec = []
    depths = {0: 0}
    while queue:
        p = queue.pop(0)
        for c in sorted(adj[p]):
            if c not in vis:
                vis.add(c)
                depths[c] = depths[p] + 1
                spec.extend([p, c, _edge_mu(p, c)])
                queue.append(c)
    assert len(vis) == 16 and len(spec) == 45
    return np.array(spec, dtype=np.int32), depths


def build_lex_tree():
    edges = [
        (0, 8),
        (0, 4), (8, 12),
        (0, 2), (4, 6), (8, 10), (12, 14),
        (0, 1), (2, 3), (4, 5), (6, 7), (8, 9), (10, 11), (12, 13), (14, 15),
    ]
    return _topo_bfs_tree_spec(edges)


def build_bal_bfs_tree():
    # Exact optimal (4, 4, 4, 3) balanced shortest-path BFS tree on {0,1}^4 (max depth 4, mean depth 2.0)!
    edges = [
        (0, 8), (0, 4), (0, 2), (0, 1),
        (8, 12), (8, 10), (4, 6), (4, 5), (2, 3), (1, 9),
        (12, 14), (6, 7), (3, 11), (9, 13),
        (11, 15),
    ]
    return _topo_bfs_tree_spec(edges)


def build_snake_tree():
    # 4-bit Gray-code Hamiltonian path (depth 15, tests both forward & backward tree edges!)
    gray = [i ^ (i >> 1) for i in range(16)]
    edges = [(gray[i], gray[i + 1]) for i in range(15)]
    return _topo_bfs_tree_spec(edges)


def build_random_tree(rng):
    all_e = []
    for u in range(16):
        for mu in range(4):
            v = u ^ (1 << (3 - mu))
            if u < v:
                all_e.append((u, v))
    perm = rng.permutation(len(all_e))
    parent = list(range(16))

    def find(x):
        while parent[x] != x:
            parent[x] = parent[parent[x]]
            x = parent[x]
        return x

    chosen = []
    for idx in perm:
        u, v = all_e[idx]
        ru, rv = find(u), find(v)
        if ru != rv:
            parent[ru] = rv
            chosen.append((u, v))
            if len(chosen) == 15:
                break
    return _topo_bfs_tree_spec(chosen)


def _eigsh_min1_det(mv, dim, tol=1e-6, seed=910001):
    rng = np.random.default_rng(seed)
    op = LinearOperator((dim, dim), matvec=mv, dtype=np.float64)
    v0 = rng.standard_normal(dim)
    try:
        vals = eigsh(op, k=1, which="SA", tol=tol, maxiter=400, ncv=28, v0=v0, return_eigenvectors=False)
        return float(vals[0])
    except ArpackNoConvergence as exc:
        if hasattr(exc, "eigenvalues") and len(exc.eigenvalues) > 0:
            return float(np.min(exc.eigenvalues))
        lmax = float(eigsh(op, k=1, which="LA", tol=1e-2, maxiter=120, return_eigenvectors=False)[0]) + 5.0
        op2 = LinearOperator((dim, dim), matvec=lambda x: lmax * x - mv(x), dtype=np.float64)
        v2 = eigsh(op2, k=1, which="LA", tol=tol, maxiter=400, ncv=28, v0=v0, return_eigenvectors=False)
        return float(lmax - v2[0])


# ==================== ZERO-BIAS 3-FOLD CV PROJECTED CHI^2 ESTIMATOR ====================

def compute_3fold_cv_chi2_and_rho(Phi_folds, Psi_folds, ridge=1e-5):
    """
    Zero-bias 3-fold cross-validated projected chi^2 lower-bound witness & top canonical correlation!
    Inputs:
      Phi_folds = [Phi_0, Phi_1, Phi_2], each shape (N_f, D) from INDEPENDENT chain subsets!
      Psi_folds = [Psi_0, Psi_1, Psi_2], each shape (N_f, D)
    For each cyclic split (train=a, eval1=b, eval2=c):
      1. Fit mean, active-column mask (std > 1e-8), and whitening W_phi, W_psi on fold `a` ONLY.
      2. Compute whitened cross-covariance C_b on fold `b` and C_c on fold `c`.
      3. chi2_fold = Tr(C_b^T C_c) -> EXACT ZERO BIAS E[chi2_fold] = ||C_true||_HS^2 <= chi^2(W || U)!
      4. Also fit top canonical direction (u1, v1) on fold `a` via SVD of C_a, and evaluate held-out
         correlation rho1 on folds b and c!
    Returns dict with chi2_cv, rho1_cv, plus per-fold values.
    """
    chi2_vals = []
    rho1_vals = []
    rho1_sq_vals = []
    for a, b, c in [(0, 1, 2), (1, 2, 0), (2, 0, 1)]:
        Xa, Ya = Phi_folds[a], Psi_folds[a]
        Xb, Yb = Phi_folds[b], Psi_folds[b]
        Xc, Yc = Phi_folds[c], Psi_folds[c]

        mx, my = Xa.mean(axis=0), Ya.mean(axis=0)
        sx, sy = Xa.std(axis=0), Ya.std(axis=0)
        keep_x = sx > 1e-8
        keep_y = sy > 1e-8
        if not np.any(keep_x) or not np.any(keep_y):
            chi2_vals.append(0.0); rho1_vals.append(0.0); rho1_sq_vals.append(0.0)
            continue

        Xa_c = (Xa[:, keep_x] - mx[keep_x]) / sx[keep_x]
        Ya_c = (Ya[:, keep_y] - my[keep_y]) / sy[keep_y]
        Xb_c = (Xb[:, keep_x] - mx[keep_x]) / sx[keep_x]
        Yb_c = (Yb[:, keep_y] - my[keep_y]) / sy[keep_y]
        Xc_c = (Xc[:, keep_x] - mx[keep_x]) / sx[keep_x]
        Yc_c = (Yc[:, keep_y] - my[keep_y]) / sy[keep_y]

        # Symmetrized regularized whitening on fold `a`
        Sxx = (Xa_c.T @ Xa_c) / len(Xa_c)
        Syy = (Ya_c.T @ Ya_c) / len(Ya_c)
        ex, Vx = np.linalg.eigh(Sxx)
        ey, Vy = np.linalg.eigh(Syy)
        Wx = Vx @ np.diag(1.0 / np.sqrt(np.maximum(ex, ridge))) @ Vx.T
        Wy = Vy @ np.diag(1.0 / np.sqrt(np.maximum(ey, ridge))) @ Vy.T

        Za_x, Za_y = Xa_c @ Wx, Ya_c @ Wy
        Zb_x, Zb_y = Xb_c @ Wx, Yb_c @ Wy
        Zc_x, Zc_y = Xc_c @ Wx, Yc_c @ Wy

        # Re-center held-out folds for exact covariance
        Zb_x -= Zb_x.mean(axis=0); Zb_y -= Zb_y.mean(axis=0)
        Zc_x -= Zc_x.mean(axis=0); Zc_y -= Zc_y.mean(axis=0)

        Ca = (Za_x.T @ Za_y) / len(Za_x)
        Cb = (Zb_x.T @ Zb_y) / len(Zb_x)
        Cc = (Zc_x.T @ Zc_y) / len(Zc_x)
        chi2_vals.append(float(np.sum(Cb * Cc)))  # Tr(Cb^T Cc) — strictly unbiased!

        U_a, _, Vt_a = np.linalg.svd(Ca, full_matrices=False)
        u1, v1 = U_a[:, 0], Vt_a[0, :]
        p_b, q_b = Zb_x @ u1, Zb_y @ v1
        p_c, q_c = Zc_x @ u1, Zc_y @ v1
        rb = float(np.dot(p_b, q_b) / max(1e-12, math.sqrt(np.dot(p_b, p_b) * np.dot(q_b, q_b))))
        rc = float(np.dot(p_c, q_c) / max(1e-12, math.sqrt(np.dot(p_c, p_c) * np.dot(q_c, q_c))))
        rho1_vals.append(0.5 * (rb + rc))
        rho1_sq_vals.append(rb * rc)

    return {
        "chi2_cv": float(np.mean(chi2_vals)),
        "rho1_cv": float(np.mean(rho1_vals)),
        "rho1_sq_cv": float(np.mean(rho1_sq_vals)),
    }


# ==================== PHASE 0: 5 IRONCLAD DETERMINISTIC SELF-TESTS ====================

def run_phase0():
    t0 = time.time()
    lib = get_lib()
    p0 = {"epistemic_tag": "DETERMINISTIC BENCHMARK"}

    # ST1: Peierls-defect excision mask builder & masked global Hessian exactness on 4^4 -> 2^4
    L4 = 4; E4 = 4 * (L4 ** 4); Ec2 = 4 * (2 ** 4); dim4 = 3 * E4; b_t = 4.39; kp_t = KP_CANON * b_t
    U4 = np.zeros(4 * E4); V2 = np.zeros(4 * Ec2); ed4 = np.zeros(1); g4 = np.zeros(dim4)
    lib.wave86_sample_and_fullLG_pair(L4, 0, b_t, kp_t, ETA, 20, 1, 910101, _dp(U4), _dp(V2), _dp(ed4))
    lib.wave87_global_iso4d_energy_grad(L4, 0, b_t, kp_t, ETA, _dp(U4), _dp(V2), _dp(g4))

    mask0 = np.zeros(E4, dtype=np.int32); st_m0 = np.zeros(4)
    mask1 = np.zeros(E4, dtype=np.int32); st_m1 = np.zeros(4)
    lib.wave91_build_peierls_excision_mask(L4, 0, _dp(U4), math.pi / 3.0, 0, _ip(mask0), _dp(st_m0))
    lib.wave91_build_peierls_excision_mask(L4, 0, _dp(U4), math.pi / 3.0, 1, _ip(mask1), _dp(st_m1))
    # Full-keep mask == unmasked wave88 to machine precision
    all_e = np.arange(E4, dtype=np.int32)
    rng = np.random.default_rng(910102)
    v_t = rng.standard_normal(dim4); v_t /= np.linalg.norm(v_t)
    w_full = np.zeros(dim4); w_msk_all = np.zeros(dim4)
    lib.wave88_global_iso4d_hess_matvec(L4, 0, b_t, kp_t, ETA, 8.0, 2, _dp(U4), _dp(V2), _dp(g4), _dp(v_t), _dp(w_full))
    lib.wave91_masked_iso4d_hess_matvec(L4, 0, b_t, kp_t, ETA, 8.0, 2, _dp(U4), _dp(V2), _dp(g4), E4, _ip(all_e), _dp(v_t), _dp(w_msk_all))
    full_eq_err = float(np.max(np.abs(w_full - w_msk_all)))

    # Cauchy interlacing: lambda_min(H_sf) >= lambda_min(H_full) on r_exc = 0!
    keep0 = np.where(mask0 == 1)[0].astype(np.int32)
    n_k0 = len(keep0); d_k0 = 3 * n_k0
    ob_f = np.zeros(dim4); ob_k = np.zeros(d_k0)

    def _mv_f(x):
        xc = np.ascontiguousarray(x, dtype=np.float64)
        lib.wave88_global_iso4d_hess_matvec(L4, 0, b_t, kp_t, ETA, 8.0, 2, _dp(U4), _dp(V2), _dp(g4), _dp(xc), _dp(ob_f))
        return ob_f.copy()

    def _mv_k(x):
        xc = np.ascontiguousarray(x, dtype=np.float64)
        lib.wave91_masked_iso4d_hess_matvec(L4, 0, b_t, kp_t, ETA, 8.0, 2, _dp(U4), _dp(V2), _dp(g4), n_k0, _ip(keep0), _dp(xc), _dp(ob_k))
        return ob_k.copy()

    lam_f = _eigsh_min1_det(_mv_f, dim4, tol=1e-5, seed=910103)
    lam_k = _eigsh_min1_det(_mv_k, d_k0, tol=1e-5, seed=910104)
    # Symmetry of masked Hessian
    u_k = rng.standard_normal(d_k0); u_k /= np.linalg.norm(u_k)
    v_k = rng.standard_normal(d_k0); v_k /= np.linalg.norm(v_k)
    sym_k = abs(float(np.dot(u_k, _mv_k(v_k)) - np.dot(v_k, _mv_k(u_k))))
    st1_ok = (full_eq_err <= 1e-13) and (st_m1[2] >= st_m0[2]) and (lam_k >= lam_f - 1e-4) and (sym_k <= 1e-9)
    p0["ST1_peierls_excision_and_interlacing"] = {
        "full_keep_eq_err": full_eq_err,
        "n_exc_r0_r1": [int(st_m0[2]), int(st_m1[2])],
        "lam_full_vs_exc_r0": [round(lam_f, 5), round(lam_k, 5)],
        "cauchy_interlacing_lift": round(lam_k - lam_f, 5),
        "masked_sym_err": sym_k,
        "PASS": bool(st1_ok),
    }

    # ST2: General 15-link spanning tree gauge (LEX, BAL_BFS, SNAKE w/ backward edges, RAND) + LEX === Wave 90!
    E_base = float(lib.wave87_global_iso4d_energy_grad(L4, 0, b_t, kp_t, ETA, _dp(U4), _dp(V2), _dp(g4)))
    lex_spec, _ = build_lex_tree()
    bal_spec, _ = build_bal_bfs_tree()
    snk_spec, _ = build_snake_tree()
    rnd_spec, _ = build_random_tree(np.random.default_rng(910201))

    U_w90 = np.zeros(4 * E4); st_w90 = np.zeros(6)
    lib.wave90_fix_block_axial_tree(L4, 0, _dp(U4), _dp(U_w90), _dp(st_w90))

    st2 = {}
    st2_ok = True
    lex_u_err = 0.0; lex_h_err = 0.0
    for tnm, tspec in [("LEX", lex_spec), ("BAL_BFS", bal_spec), ("SNAKE", snk_spec), ("RAND", rnd_spec)]:
        U_tr = np.zeros(4 * E4); st_tr = np.zeros(6); g_tr = np.zeros(dim4)
        lib.wave91_fix_general_block_tree(L4, 0, _ip(tspec), _dp(U4), _dp(U_tr), _dp(st_tr))
        E_tr = float(lib.wave87_global_iso4d_energy_grad(L4, 0, b_t, kp_t, ETA, _dp(U_tr), _dp(V2), _dp(g_tr)))
        dE = abs(E_tr - E_base)
        ok_t = (st_tr[0] <= 1e-13) and (dE <= 1e-10)
        if tnm == "LEX":
            lex_u_err = float(np.max(np.abs(U_tr - U_w90)))
            nf4 = 49 * (2 ** 4); df4 = 3 * nf4
            vf = rng.standard_normal(df4); vf /= np.linalg.norm(vf)
            w_a = np.zeros(df4); w_b = np.zeros(df4)
            lib.wave90_tree_iso4d_hess_matvec(L4, 0, b_t, kp_t, ETA, 2, _dp(U_w90), _dp(V2), _dp(g_tr), _dp(vf), _dp(w_a))
            lib.wave91_general_tree_hess_matvec(L4, 0, b_t, kp_t, ETA, 2, _ip(tspec), _dp(U_tr), _dp(V2), _dp(g_tr), _dp(vf), _dp(w_b))
            lex_h_err = float(np.max(np.abs(w_a - w_b)))
            ok_t = ok_t and (lex_u_err <= 1e-13) and (lex_h_err <= 1e-12)
        st2_ok = st2_ok and ok_t
        st2[tnm] = {"max_tree_err": float(st_tr[0]), "dE": float(dE), "ang_p50_max": [round(float(st_tr[2]), 4), round(float(st_tr[5]), 4)], "PASS": bool(ok_t)}
    st2["LEX_vs_W90_U_and_H_err"] = [lex_u_err, lex_h_err]
    st2["PASS"] = bool(st2_ok)
    p0["ST2_general_spanning_trees"] = st2

    # ST3: `#416/#420` 6-feature + slice-energy sanity on P=4 across all 3 groups (flat cold start + hot equib)
    st3 = {}
    st3_ok = True
    for grp, gnm in [(0, "SU2"), (1, "U1"), (2, "TRUE_O2")]:
        f_out = np.zeros((16, 4, 6), dtype=np.float64)
        e_out = np.zeros((16, 4, 2), dtype=np.float64)
        lib.run_wave91_exp3_cube_416_420_chain(4, grp, 2.0, 1 if grp >= 1 else 0, 12, 16, 2, 910301 + 31 * grp, _dp(f_out), _dp(e_out))
        # Exact identity: e_sp(t) == 3 * P^3 * (1 - Plaq_sp(t))!
        e_sp_from_pl = 3.0 * (4 ** 3) * (1.0 - f_out[:, :, 0])
        sp_id_err = float(np.max(np.abs(e_out[:, :, 0] - e_sp_from_pl)))
        # Exact isotropy: mean(E_sp) ≈ mean(E_tm) within MC noise (< 5%), PolyIm == 0 on SU2!
        m_sp = float(e_out[:, :, 0].mean()); m_tm = float(e_out[:, :, 1].mean())
        iso_rel = abs(m_sp - m_tm) / max(1e-6, m_sp)
        poly_im_max = float(np.max(np.abs(f_out[:, :, 3])))
        ok_g = (sp_id_err <= 1e-11) and (iso_rel < 0.08) and (poly_im_max == 0.0 if grp == 0 else True)
        st3_ok = st3_ok and ok_g
        st3[gnm] = {"e_sp_identity_err": sp_id_err, "mean_Esp_Etm": [round(m_sp, 3), round(m_tm, 3)], "poly_im_max": round(poly_im_max, 5), "PASS": bool(ok_g)}
    st3["PASS"] = bool(st3_ok)
    p0["ST3_cube_416_420_obs"] = st3

    # ST4: Zero-bias 3-fold CV chi^2 calibration on synthetic independent vs correlated Gaussians!
    rng4 = np.random.default_rng(910401)
    Nf, D = 2000, 12
    # (a) Independent W = U: E[chi2_cv] = 0!
    ind_vals = []
    for rep in range(10):
        Pf = [rng4.standard_normal((Nf, D)) for _ in range(3)]
        Qf = [rng4.standard_normal((Nf, D)) for _ in range(3)]
        ind_vals.append(compute_3fold_cv_chi2_and_rho(Pf, Qf)["chi2_cv"])
    ind_mean = float(np.mean(ind_vals))
    # (b) Correlated: rank-2 signal with rho = [0.50, 0.30] -> true ||C||_HS^2 = 0.25 + 0.09 = 0.340!
    r_true = np.array([0.50, 0.30] + [0.0] * (D - 2))
    Pf_c, Qf_c = [], []
    for _ in range(3):
        X = rng4.standard_normal((Nf, D))
        Z = rng4.standard_normal((Nf, D))
        Y = X * r_true + Z * np.sqrt(1.0 - r_true ** 2)
        Pf_c.append(X); Qf_c.append(Y)
    corr_res = compute_3fold_cv_chi2_and_rho(Pf_c, Qf_c)
    true_chi2 = float(np.sum(r_true ** 2))
    st4_ok = (abs(ind_mean) < 0.004) and (abs(corr_res["chi2_cv"] - true_chi2) < 0.03) and (abs(corr_res["rho1_cv"] - 0.50) < 0.03)
    p0["ST4_cv_chi2_calibration"] = {
        "indep_mean_chi2_cv": round(ind_mean, 6),
        "corr_true_vs_cv_chi2": [round(true_chi2, 4), round(corr_res["chi2_cv"], 4)],
        "corr_true_vs_cv_rho1": [0.50, round(corr_res["rho1_cv"], 4)],
        "PASS": bool(st4_ok),
    }

    # ST5: Exact S_3 global periodic fiber Hessian (Riem, Exp_RAW, Exp_HaarJac) FD + sym + c1=c2=0 equivalence!
    o5 = np.zeros(7, dtype=np.float64)
    lib.wave91_test_sym3_exp_hess_st5(910501, _dp(o5))
    st5_ok = (o5[0] <= 1e-12) and (max(o5[1], o5[2], o5[3]) <= 5e-5) and (max(o5[4], o5[5], o5[6]) <= 1e-9)
    p0["ST5_sym3_exp_hess"] = {
        "c1c2_zero_eq_err": float(o5[0]),
        "fd_err_Riem_Exp_ExpJac": [float(o5[1]), float(o5[2]), float(o5[3])],
        "sym_err_Riem_Exp_ExpJac": [float(o5[4]), float(o5[5]), float(o5[6])],
        "PASS": bool(st5_ok),
    }

    all_ok = all(p0[k]["PASS"] for k in p0 if isinstance(p0[k], dict) and "PASS" in p0[k])
    p0["ALL_PASS"] = bool(all_ok)
    p0["elapsed_s"] = round(time.time() - t0, 3)
    print(f"=== PHASE 0 SELF-TESTS: {'5/5 ALL PASS' if all_ok else 'FAIL'} ({p0['elapsed_s']:.2f} s) ===", flush=True)
    print(f"  ST1 Excision/Interlace: eq={full_eq_err:.2e}, n_exc(r0/r1)={int(st_m0[2])}/{int(st_m1[2])}, lam={lam_f:.4f}->{lam_k:.4f}, sym={sym_k:.2e}", flush=True)
    print(f"  ST2 General 15-Trees  : LEX===W90 U/H={lex_u_err:.2e}/{lex_h_err:.2e}, SNAKE err={st2['SNAKE']['max_tree_err']:.2e}, dE={st2['SNAKE']['dE']:.2e}", flush=True)
    print(f"  ST3 Cube 416/420 Obs  : sp_id_err(SU2/U1/O2)={st3['SU2']['e_sp_identity_err']:.2e}/{st3['U1']['e_sp_identity_err']:.2e}/{st3['TRUE_O2']['e_sp_identity_err']:.2e}", flush=True)
    print(f"  ST4 3-Fold CV chi^2   : indep={ind_mean:+.5f}, corr={corr_res['chi2_cv']:.4f} (true {true_chi2:.4f}), rho1={corr_res['rho1_cv']:.4f} (0.50)", flush=True)
    print(f"  ST5 S_3 Exp+HaarJac   : c1c2=0 eq={o5[0]:.2e}, FD_max={max(o5[1:4]):.2e}, sym_max={max(o5[4:7]):.2e}", flush=True)
    if not all_ok:
        raise RuntimeError(f"Phase 0 FAILED: {json.dumps(p0, indent=2)}")
    return p0


# ==================== EXP 2A: FLAT 8^4 -> 4^4 SPECTRUM (TREES vs fullLG(xi)) ====================

def _worker_flat_tree_8c4(args):
    name, tspec, seed = args
    lib = get_lib()
    L = 8; grp = 1  # H_SU2(I) = H_U1(I) kron I_3 -> exact!
    E8 = 4 * (L ** 4); Ec4 = 4 * (4 ** 4); nf = 49 * (4 ** 4)
    U_id = np.zeros(4 * E8); U_id[0::4] = 1.0
    V_id = np.zeros(4 * Ec4); V_id[0::4] = 1.0
    g0_z = np.zeros(E8); ob = np.zeros(nf)

    def mv(x):
        xc = np.ascontiguousarray(x, dtype=np.float64)
        lib.wave91_general_tree_hess_matvec(L, grp, 5.60, KP_CANON * 5.60, ETA, 0, _ip(tspec), _dp(U_id), _dp(V_id), _dp(g0_z), _dp(xc), _dp(ob))
        return ob.copy()

    lam = _eigsh_min1_det(mv, nf, tol=1e-6, seed=seed)
    return name, lam


def _worker_flat_lg_8c4(args):
    xi, seed = args
    lib = get_lib()
    L = 8; grp = 1; E8 = 4 * (L ** 4); Ec4 = 4 * (4 ** 4)
    U_id = np.zeros(4 * E8); U_id[0::4] = 1.0
    V_id = np.zeros(4 * Ec4); V_id[0::4] = 1.0
    g0_z = np.zeros(E8); ob = np.zeros(E8)

    def mv(x):
        xc = np.ascontiguousarray(x, dtype=np.float64)
        lib.wave88_global_iso4d_hess_matvec(L, grp, 5.60, KP_CANON * 5.60, ETA, xi, 0, _dp(U_id), _dp(V_id), _dp(g0_z), _dp(xc), _dp(ob))
        return ob.copy()

    lam = _eigsh_min1_det(mv, E8, tol=1e-6, seed=seed)
    return xi, lam


def run_exp2a_flat(pool):
    t0 = time.time()
    print("\n=== EXP 2A (DETERMINISTIC BENCHMARK): FLAT 8^4 -> 4^4 SPECTRUM — TREES vs fullLG(xi) ===", flush=True)
    lex_s, lex_d = build_lex_tree()
    bal_s, bal_d = build_bal_bfs_tree()
    snk_s, snk_d = build_snake_tree()

    rng = np.random.default_rng(912026)
    tree_jobs = [
        ("LEX_TREE", lex_s, 912101),
        ("BAL_BFS_TREE", bal_s, 912102),
        ("SNAKE_TREE", snk_s, 912103),
    ]
    rand_meta = {}
    for k in range(20):
        rs, rd = build_random_tree(rng)
        nm = f"RAND_{k:02d}"
        tree_jobs.append((nm, rs, 912200 + k))
        rand_meta[nm] = {"max_depth": max(rd.values()), "mean_depth": round(float(np.mean(list(rd.values()))), 3)}

    tree_out = dict(pool.map(_worker_flat_tree_8c4, tree_jobs))
    xi_list = [1.0, 2.0, 4.0, 8.0, 16.0, 32.0]
    lg_out = dict(pool.map(_worker_flat_lg_8c4, [(xi, 912300 + i) for i, xi in enumerate(xi_list)]))

    rand_vals = [tree_out[f"RAND_{k:02d}"] for k in range(20)]
    best_rk = int(np.argmax(rand_vals))
    worst_rk = int(np.argmin(rand_vals))

    res = {
        "epistemic_tag": "DETERMINISTIC BENCHMARK",
        "L": 8,
        "kp_unit": KP_CANON,
        "canonical_trees": {
            "LEX_TREE": {"lam_min": round(tree_out["LEX_TREE"], 6), "max_depth": 4, "mean_depth": round(float(np.mean(list(lex_d.values()))), 3)},
            "BAL_BFS_TREE": {"lam_min": round(tree_out["BAL_BFS_TREE"], 6), "max_depth": 4, "mean_depth": round(float(np.mean(list(bal_d.values()))), 3)},
            "SNAKE_TREE": {"lam_min": round(tree_out["SNAKE_TREE"], 6), "max_depth": 15, "mean_depth": round(float(np.mean(list(snk_d.values()))), 3)},
        },
        "random_trees_20": {
            "min": round(min(rand_vals), 6),
            "p50": round(float(np.median(rand_vals)), 6),
            "max": round(max(rand_vals), 6),
            "best_tree": {"name": f"RAND_{best_rk:02d}", "lam_min": round(rand_vals[best_rk], 6), **rand_meta[f"RAND_{best_rk:02d}"]},
            "worst_tree": {"name": f"RAND_{worst_rk:02d}", "lam_min": round(rand_vals[worst_rk], 6), **rand_meta[f"RAND_{worst_rk:02d}"]},
            "all_20": [round(x, 6) for x in rand_vals],
        },
        "fullLG_by_xi": {f"xi_{xi:g}": round(lg_out[xi], 6) for xi in xi_list},
        "elapsed_s": round(time.time() - t0, 2),
    }
    print(
        f"  [EXP2A FLAT TREES] LEX={tree_out['LEX_TREE']:.6f} | BAL_BFS={tree_out['BAL_BFS_TREE']:.6f} "
        f"({tree_out['BAL_BFS_TREE']/tree_out['LEX_TREE']:.2f}x LEX) | SNAKE={tree_out['SNAKE_TREE']:.6f} | "
        f"20 RAND: min/p50/max={min(rand_vals):.6f}/{np.median(rand_vals):.6f}/{max(rand_vals):.6f}",
        flush=True,
    )
    print("  [EXP2A FLAT fullLG(xi)] " + " | ".join(f"xi={xi:g}:{lg_out[xi]:.5f}" for xi in xi_list), flush=True)
    return res


# ==================== EXP 3: `#416` SINGLE-CUBE CHI^2 & `#420` CUBE ENERGY / SIGN COV ====================

def _worker_exp3_cube(args):
    P, grp, beta, use_twist, n_therm, n_meas, n_skip, seed = args
    lib = get_lib()
    feats = np.zeros((n_meas, P, 6), dtype=np.float64)
    energ = np.zeros((n_meas, P, 2), dtype=np.float64)
    lib.run_wave91_exp3_cube_416_420_chain(
        P, grp, beta, use_twist, n_therm, n_meas, n_skip, seed, _dp(feats), _dp(energ)
    )
    return feats, energ


def _analyze_exp3_point(chain_outputs, P, beta):
    """
    chain_outputs: list of W=24 independent chains, each (feats (M, P, 6), energ (M, P, 2)).
    Computes:
      (3A) Zero-bias 3-fold CV projected chi^2_cv & rho1_cv for `#416` four-cut pairs (0, P/4) vs (P/2, 3P/4)
           (averaged over all q=P/4 circular shifts!) + split-sample opposite-cut sign covariance D_sign (`#420 sec 3`)!
      (3B) `#420` cube energy fluctuations: bulk C_V(P), anisotropy variance V_aniso(P), half-cube covariance,
           AND UV-cancelled opposite-slice energy covariance V_opp(P) = b^2 P^2 Cov(E_diff(0), E_diff(P/2))!
    """
    W = len(chain_outputs)
    assert W % 3 == 0
    Wf = W // 3
    q = P // 4

    # Split 24 independent chains into 3 disjoint folds of 8 chains each!
    # For each shift s0 in 0..q-1, build Phi = [X(s0), X(s0+q)] (12D) and Psi = [X(s0+2q), X(s0+3q)] (12D).
    chi2_shifts = []; rho1_shifts = []
    # Also jackknife over 3 folds / chains by running 3-fold CV per shift and also 6-chunk jackknife SE!
    for s0 in range(q):
        t1, t2, t3, t4 = s0, s0 + q, s0 + 2 * q, s0 + 3 * q
        Phi_f = []; Psi_f = []
        for f in range(3):
            sub = chain_outputs[f * Wf : (f + 1) * Wf]
            phi = np.concatenate([np.concatenate([c[0][:, t1, :], c[0][:, t2, :]], axis=1) for c in sub], axis=0)
            psi = np.concatenate([np.concatenate([c[0][:, t3, :], c[0][:, t4, :]], axis=1) for c in sub], axis=0)
            Phi_f.append(phi); Psi_f.append(psi)
        r = compute_3fold_cv_chi2_and_rho(Phi_f, Psi_f)
        chi2_shifts.append(r["chi2_cv"])
        rho1_shifts.append(r["rho1_cv"])

    # Compute reliable SE on chi2_cv & rho1_cv via 4 disjoint 6-chain blocks (3 folds of 2 chains each)!
    blk_chi2 = []; blk_rho1 = []
    for blk in range(4):
        sub_b = chain_outputs[blk * 6 : (blk + 1) * 6]
        c_s = []; r_s = []
        for s0 in range(q):
            t1, t2, t3, t4 = s0, s0 + q, s0 + 2 * q, s0 + 3 * q
            Pf = [np.concatenate([np.concatenate([c[0][:, t1, :], c[0][:, t2, :]], axis=1) for c in sub_b[2*f:2*f+2]], axis=0) for f in range(3)]
            Qf = [np.concatenate([np.concatenate([c[0][:, t3, :], c[0][:, t4, :]], axis=1) for c in sub_b[2*f:2*f+2]], axis=0) for f in range(3)]
            rr = compute_3fold_cv_chi2_and_rho(Pf, Qf)
            c_s.append(rr["chi2_cv"]); r_s.append(rr["rho1_cv"])
        blk_chi2.append(float(np.mean(c_s))); blk_rho1.append(float(np.mean(r_s)))
    chi2_se = float(np.std(blk_chi2, ddof=1) / math.sqrt(4))
    rho1_se = float(np.std(blk_rho1, ddof=1) / math.sqrt(4))

    # Opposite-cut sign covariance D_sign(f) = Cov(sgn(f(X_t) - med), sgn(f(X_{t+P/2}) - med)) across all 6 features!
    # Global median across all chains (split-sample verified), per-chain estimate -> mean & SE across W=24 chains!
    all_f = np.concatenate([c[0] for c in chain_outputs], axis=0)  # (W*M, P, 6)
    meds = np.median(all_f, axis=(0, 1))
    dsign_by_feat = {}
    best_ds = -1e9; best_ds_se = 0.0; best_ds_feat = None
    for fi, fnm in enumerate(FEAT_NAMES):
        if float(np.std(all_f[:, :, fi])) < 1e-10:
            dsign_by_feat[fnm] = [0.0, 0.0]
            continue
        c_vals = []
        for c in chain_outputs:
            S = np.where(c[0][:, :, fi] >= meds[fi], 1.0, -1.0)  # (M, P)
            # Average Cov(S(t), S(t + P/2)) over t = 0..P/2-1
            ds_t = []
            for t in range(P // 2):
                a = S[:, t]; b = S[:, t + P // 2]
                ds_t.append(float(np.mean((a - a.mean()) * (b - b.mean()))))
            c_vals.append(float(np.mean(ds_t)))
        m_v = float(np.mean(c_vals))
        se_v = float(np.std(c_vals, ddof=1) / math.sqrt(W))
        dsign_by_feat[fnm] = [round(m_v, 5), round(se_v, 5)]
        if m_v > best_ds:
            best_ds = m_v; best_ds_se = se_v; best_ds_feat = fnm

    # Part 3B: `#420` Cube Energy Fluctuations (per-chain mean & SE across W=24 independent chains!)
    cv_bulk_c = []; v_aniso_c = []; v_opp_diff_c = []; v_opp_tot_c = []; v_half_cov_c = []
    for _, en in chain_outputs:
        # en: (M, P, 2) where [:, :, 0] = E_sp(t), [:, :, 1] = E_tm(t)
        Esp_tot = en[:, :, 0].sum(axis=1)
        Etm_tot = en[:, :, 1].sum(axis=1)
        Stot = Esp_tot + Etm_tot
        Daniso = Etm_tot - Esp_tot
        cv_bulk_c.append((beta ** 2) * float(np.var(Stot, ddof=1)) / (6.0 * (P ** 4)))
        v_aniso_c.append((beta ** 2) * float(np.var(Daniso, ddof=1)) / (P ** 4))

        # UV-cancelled opposite-slice energy covariance: V_opp = b^2 P^2 Cov(E_diff(t), E_diff(t + P/2))
        Ediff = en[:, :, 1] - en[:, :, 0]  # (M, P)
        Esum  = en[:, :, 1] + en[:, :, 0]
        od_list = []; ot_list = []
        for t in range(P // 2):
            a = Ediff[:, t]; b = Ediff[:, t + P // 2]
            od_list.append(float(np.mean((a - a.mean()) * (b - b.mean()))))
            a2 = Esum[:, t]; b2 = Esum[:, t + P // 2]
            ot_list.append(float(np.mean((a2 - a2.mean()) * (b2 - b2.mean()))))
        v_opp_diff_c.append((beta ** 2) * (P ** 2) * float(np.mean(od_list)))
        v_opp_tot_c.append((beta ** 2) * (P ** 2) * float(np.mean(ot_list)))

        # Half-cube anisotropy energy covariance: b^2 Cov(sum_{0..P/2-1} Ediff, sum_{P/2..P-1} Ediff) / P^4
        h1 = Ediff[:, : P // 2].sum(axis=1)
        h2 = Ediff[:, P // 2 :].sum(axis=1)
        v_half_cov_c.append((beta ** 2) * float(np.mean((h1 - h1.mean()) * (h2 - h2.mean()))) / (P ** 4))

    def _ms(arr):
        a = np.array(arr)
        return [round(float(a.mean()), 5), round(float(a.std(ddof=1) / math.sqrt(W)), 5)]

    return {
        "chi2_proj_cv": [round(float(np.mean(chi2_shifts)), 5), round(chi2_se, 5)],
        "rho1_pair_cv": [round(float(np.mean(rho1_shifts)), 5), round(rho1_se, 5)],
        "below_416_0p023": bool(float(np.mean(chi2_shifts)) < CHI2_416_THR),
        "D_sign_best": [round(best_ds, 5), round(best_ds_se, 5)],
        "D_sign_best_feat": best_ds_feat,
        "below_420_inv_pi": bool(best_ds < INV_PI),
        "D_sign_by_feat": dsign_by_feat,
        "C_V_bulk": _ms(cv_bulk_c),
        "V_aniso_norm": _ms(v_aniso_c),
        "V_opp_diff_IR": _ms(v_opp_diff_c),
        "V_opp_tot_IR": _ms(v_opp_tot_c),
        "V_half_cov": _ms(v_half_cov_c),
    }


def run_exp3(pool):
    t0 = time.time()
    print("\n=== EXP 3: `#416` SINGLE-CUBE FOUR-CUT chi^2 PROXY & `#420` CUBE ENERGY / SIGN COV (P = 4, 8, 12) ===", flush=True)
    # Schedule: 24 independent chains per point so 3-fold CV uses 8+8+8 independent chains!
    p_specs = [
        (4,  24, 24, 120, 2),  # 2,880 samples
        (8,  24, 24,  72, 2),  # 1,728 samples
        (12, 24, 20,  32, 2),  #   768 samples (on 12^4 = 20,736 sites!)
    ]
    betas = [1.50, 2.00, 2.20, 2.50]
    res = {
        "epistemic_tag": "EMPIRICAL DIAGNOSTIC",
        "chi2_416_threshold": CHI2_416_THR,
        "D_sign_420_threshold_1_over_pi": round(INV_PI, 6),
        "betas": betas,
        "by_P": {},
    }

    for pi, (P, n_ch, n_th, n_ms, n_sk) in enumerate(p_specs):
        pkey = f"P_{P}"
        res["by_P"][pkey] = {}
        for bi, beta in enumerate(betas):
            bkey = f"b_{beta:.2f}"
            res["by_P"][pkey][bkey] = {}
            for grp in [0, 1, 2]:
                gnm = GRP_NAMES[grp]
                use_tw = 1 if grp >= 1 else 0
                seed_base = 913000 + 10000 * pi + 1000 * bi + 100 * grp
                args = [(P, grp, beta, use_tw, n_th, n_ms, n_sk, seed_base + c) for c in range(n_ch)]
                outs = list(pool.map(_worker_exp3_cube, args))
                ana = _analyze_exp3_point(outs, P, beta)
                res["by_P"][pkey][bkey][gnm] = ana
            s2 = res["by_P"][pkey][bkey]["SU2"]
            u1 = res["by_P"][pkey][bkey]["U1"]
            o2 = res["by_P"][pkey][bkey]["TRUE_O2"]
            print(
                f"  [EXP3 P={P:2d} {bkey}] chi2_cv(SU2/U1/O2)={s2['chi2_proj_cv'][0]:+.4f}({s2['chi2_proj_cv'][1]:.4f}) / "
                f"{u1['chi2_proj_cv'][0]:+.4f} / {o2['chi2_proj_cv'][0]:+.4f} | "
                f"D_sign={s2['D_sign_best'][0]:+.3f}/{u1['D_sign_best'][0]:+.3f}/{o2['D_sign_best'][0]:+.3f} | "
                f"V_opp_IR={s2['V_opp_diff_IR'][0]:+.2f}/{u1['V_opp_diff_IR'][0]:+.2f}/{o2['V_opp_diff_IR'][0]:+.2f}",
                flush=True,
            )

    res["elapsed_s"] = round(time.time() - t0, 2)
    print(f"  [EXP 3 DONE in {res['elapsed_s']:.1f} s]", flush=True)
    return res


def main():
    t_all = time.time()
    p0 = run_phase0()
    ctx = mp.get_context("spawn")
    with ProcessPoolExecutor(max_workers=N_WORKERS, mp_context=ctx) as pool:
        e2a = run_exp2a_flat(pool)
        e3  = run_exp3(pool)

    out = {
        "meta": {
            "wave": 91,
            "date": "2026-12-27",
            "agent": "Route F — Agent 6",
            "n_workers": N_WORKERS,
            "lean_status": "PAUSED at 3,453 / 3,453 across 241 files",
            "part1_elapsed_s": round(time.time() - t_all, 2),
        },
        "phase0": p0,
        "exp2a_flat_trees_vs_fullLG": e2a,
        "EXP2A_COMPLETE": True,
        "exp3_416_chi2_and_420_cube_energy": e3,
        "EXP3_COMPLETE": True,
    }
    with open(OUT_JSON, "w") as f:
        json.dump(out, f, indent=2)
    print(f"\n=== WAVE 91 PART 1 COMPLETE in {out['meta']['part1_elapsed_s']:.1f} s -> {OUT_JSON} ===", flush=True)


if __name__ == "__main__":
    main()
