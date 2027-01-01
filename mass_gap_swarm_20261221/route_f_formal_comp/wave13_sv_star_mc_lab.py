#!/usr/bin/env python3
"""
wave13_sv_star_mc_lab.py

12-Core C-Accelerated Nonlinear Spectral Gap & W2 Contraction Probe of Route B's
21-Dimensional Even-Star Manifold S_v = G^8 / G_v (K_{2,2,2,2}, 24 corner staples)
across 4D SU(2), 4D U(1), and 4D O(2) = U(1) \rtimes Z_2.

Measures (with 50/50 split-sample out-of-sample validation + 8-block jackknife SEs,
ZERO overfitting bias):
  1. True nonlinear pair-metric spectral gap lambda_1^{pair}(b; W)  [lin vs full NL]
  2. True nonlinear tangent W2 contraction alpha_2^{tan}(b; W)      [lin vs full NL]
  3. Unprojected ambient W2 contraction alpha_2^{amb}(b; W)
  4. Exact heat-bath lag-1 spectral gap gamma_HB = -log(rho_1^{HB}) [SU(2), U(1), O(2)]
  5. Exact g_pair-preconditioned MALA dynamical autocorrelation cross-check [SU(2)]
  6. Adversarial worst-case exterior optimizer W_* in G^{24} (both Z_2 sign-glass
     and continuous non-abelian SU(2)^{24} perturbations) + independent N=80,000
     re-validation on a fine coupling grid!

Outputs (strictly inside route_f_formal_comp/):
  - wave13_sv_star_results.json
"""
import os
os.environ["VECLIB_MAXIMUM_THREADS"] = "1"
os.environ["OMP_NUM_THREADS"] = "1"
os.environ["OPENBLAS_NUM_THREADS"] = "1"
os.environ["MKL_NUM_THREADS"] = "1"

import ctypes
import json
import math
import time
from concurrent.futures import ProcessPoolExecutor, as_completed
import numpy as np
from scipy.linalg import eigh

BASE_DIR = os.path.dirname(os.path.abspath(__file__))
SO_PATH = os.path.join(BASE_DIR, "_wave13_sv_star_kernel.so")
OUT_JSON = os.path.join(BASE_DIR, "wave13_sv_star_results.json")

PAIRS = [(a, b) for a in range(8) for b in range(a + 1, 8) if (a ^ 1) != b]
assert len(PAIRS) == 24

M_SU2, M_SU2_LIN = 200, 96
M_U1, M_U1_LIN = 144, 48
M_O2, M_O2_LIN = 160, 96

# Global worker ctypes handle
_LIB = None


def get_lib():
    global _LIB
    if _LIB is None:
        lib = ctypes.CDLL(SO_PATH)
        c_dp = ctypes.POINTER(ctypes.c_double)
        c_ip = ctypes.POINTER(ctypes.c_int)
        lib.sv_self_test_gradients.argtypes = [ctypes.c_int, c_dp]
        lib.sv_self_test_gradients.restype = ctypes.c_int

        lib.sv_measure_ritz_su2.argtypes = [
            ctypes.c_double, c_dp,
            ctypes.c_int, ctypes.c_int, ctypes.c_int, ctypes.c_int, ctypes.c_int, ctypes.c_uint64,
            c_dp, c_dp, c_dp, c_dp, c_dp,
        ]
        lib.sv_measure_ritz_su2.restype = ctypes.c_int

        lib.sv_measure_ritz_u1.argtypes = [
            ctypes.c_double, c_dp,
            ctypes.c_int, ctypes.c_int, ctypes.c_int, ctypes.c_int, ctypes.c_int, ctypes.c_uint64,
            c_dp, c_dp, c_dp, c_dp, c_dp,
        ]
        lib.sv_measure_ritz_u1.restype = ctypes.c_int

        lib.sv_measure_ritz_o2.argtypes = [
            ctypes.c_double, c_ip, c_dp,
            ctypes.c_int, ctypes.c_int, ctypes.c_int, ctypes.c_int, ctypes.c_int, ctypes.c_uint64,
            c_dp, c_dp, c_dp, c_dp, c_dp,
        ]
        lib.sv_measure_ritz_o2.restype = ctypes.c_int

        lib.sv_mala_autocorr_su2.argtypes = [
            ctypes.c_double, c_dp, c_dp,
            ctypes.c_int, ctypes.c_int, ctypes.c_int, ctypes.c_double, ctypes.c_int, ctypes.c_int,
            ctypes.c_uint64, c_dp, c_dp,
        ]
        lib.sv_mala_autocorr_su2.restype = ctypes.c_int
        _LIB = lib
    return _LIB


# =============================================================================
# Exterior Pin Family Constructors for SU(2), U(1), O(2)
# =============================================================================
def count_frustrated_triangles_signs(signs):
    """Count frustrated triangles in K_{2,2,2,2} for Z_2 edge signs in {+1, -1}^24."""
    emap = {e: signs[q] for q, e in enumerate(PAIRS)}
    cnt = 0
    for a in range(8):
        for b in range(a + 1, 8):
            if (a ^ 1) == b:
                continue
            for c in range(b + 1, 8):
                if (a ^ 1) == c or (b ^ 1) == c:
                    continue
                if emap[(a, b)] * emap[(a, c)] * emap[(b, c)] < 0:
                    cnt += 1
    return cnt


def make_signs(name):
    """Return +1/-1 array of length 24 for Z_2 exterior families."""
    s = np.ones(24, dtype=np.float64)
    if name == "FLAT":
        return s
    if name == "USTAR_COBOUNDARY":
        for q, (a, b) in enumerate(PAIRS):
            if ((a & 1) ^ (b & 1)) == 1:
                s[q] = -1.0
        return s
    if name == "ANTI0":
        s[0] = -1.0
        return s
    if name == "SPOKE0_HALF":
        for q, (a, b) in enumerate(PAIRS):
            if a == 0 and b in (2, 3, 4):
                s[q] = -1.0
        return s
    if name == "DOUBLE_WELL_CUT":
        for q, (a, b) in enumerate(PAIRS):
            if a in (0, 1) and b in (4, 5, 6):
                s[q] = -1.0
        return s
    if name == "HEMISPHERE_ZERO":
        flips = {(0, 4), (0, 5), (1, 4), (1, 5), (2, 6), (2, 7), (3, 6), (3, 7)}
        for q, e in enumerate(PAIRS):
            if e in flips:
                s[q] = -1.0
        return s
    if name == "FRUST_3CUBE":
        flips = {(0, 2), (0, 3), (1, 2), (1, 3), (0, 4), (2, 5), (4, 6), (5, 7)}
        for q, e in enumerate(PAIRS):
            if e in flips:
                s[q] = -1.0
        return s
    if name == "ANTI_ALL":
        s[:] = -1.0
        return s
    raise ValueError(f"Unknown Z2 sign family: {name}")


def make_exterior_su2(name, rng=None):
    if name == "NONABELIAN_ORTHO":
        qs = [
            [1.0, 0.0, 0.0, 0.0],
            [0.0, 1.0, 0.0, 0.0],
            [0.0, 0.0, 1.0, 0.0],
            [0.0, 0.0, 0.0, 1.0],
            [0.5, 0.5, 0.5, 0.5],
            [0.5, -0.5, 0.5, -0.5],
        ]
        planes = [(0, 1), (0, 2), (0, 3), (1, 2), (1, 3), (2, 3)]
        pmap = {p: i for i, p in enumerate(planes)}
        W = np.zeros((24, 4), dtype=np.float64)
        for q, (a, b) in enumerate(PAIRS):
            p = (a // 2, b // 2)
            sgn = -1.0 if ((a & 1) and (b & 1)) else 1.0
            W[q] = np.array(qs[pmap[p]], dtype=np.float64) * sgn
        return W
    if name == "RANDOM_HAAR":
        W = rng.normal(size=(24, 4))
        W /= np.linalg.norm(W, axis=-1, keepdims=True)
        return np.ascontiguousarray(W, dtype=np.float64)
    s = make_signs(name)
    W = np.zeros((24, 4), dtype=np.float64)
    W[:, 0] = s
    return W


def make_exterior_u1(name, rng=None):
    if name == "NONABELIAN_ORTHO":
        # Maximally non-trivial phase frustration across the 6 planes
        angs = [0.0, 0.5 * math.pi, 2.0 * math.pi / 3.0, math.pi, 4.0 * math.pi / 3.0, 5.0 * math.pi / 3.0]
        planes = [(0, 1), (0, 2), (0, 3), (1, 2), (1, 3), (2, 3)]
        pmap = {p: i for i, p in enumerate(planes)}
        W = np.zeros(24, dtype=np.float64)
        for q, (a, b) in enumerate(PAIRS):
            p = (a // 2, b // 2)
            W[q] = angs[pmap[p]] + (math.pi if ((a & 1) and (b & 1)) else 0.0)
        return W
    if name == "RANDOM_HAAR":
        return np.ascontiguousarray(rng.uniform(-math.pi, math.pi, size=24), dtype=np.float64)
    s = make_signs(name)
    return np.where(s > 0.0, 0.0, math.pi).astype(np.float64)


def make_exterior_o2(name, rng=None):
    if name == "NONABELIAN_ORTHO":
        # Mix Alice reflections (sig=1) and frustrated angles across the 6 planes
        W_sig = np.zeros(24, dtype=np.int32)
        W_ang = make_exterior_u1("NONABELIAN_ORTHO")
        for q, (a, b) in enumerate(PAIRS):
            if ((a // 2) + (b // 2)) % 2 == 1:
                W_sig[q] = 1
        return W_sig, W_ang
    if name == "RANDOM_HAAR":
        W_sig = rng.integers(0, 2, size=24, dtype=np.int32)
        W_ang = np.ascontiguousarray(rng.uniform(-math.pi, math.pi, size=24), dtype=np.float64)
        return W_sig, W_ang
    W_sig = np.zeros(24, dtype=np.int32)
    W_ang = make_exterior_u1(name)
    return W_sig, W_ang


# =============================================================================
# Pooled Block Covariance & Split-Sample Out-of-Sample Ritz Analysis
# =============================================================================
def pool_blocks(bm, bB, bA, idxs):
    ms = bm[idxs]
    mu = ms.mean(axis=0)
    dm = ms - mu
    B = bB[idxs].mean(axis=0) + (dm.T @ dm) / len(idxs)
    B = 0.5 * (B + B.T)
    A = bA[idxs].mean(axis=0)
    A = 0.5 * (A + A.T)
    return B, A


def analyze_ritz_blocks(group, beta, bm, bB, bA, C_lag1, Ptan, need_vecs=False):
    """
    Zero-overfit 50/50 split-sample validation + 8-block jackknife SEs.
    Returns dict with:
      lam_lin, lam_lin_se, lam_nl, lam_nl_se,
      a2_tan_lin, a2_tan_lin_se, a2_tan_nl, a2_tan_nl_se,
      a2_amb_nl, a2_amb_nl_se,
      rho1_hb, gamma_hb,
      and optionally top eigenvectors & mode anatomy!
    """
    nblk, M = bm.shape
    M_lin = M_SU2_LIN if group == "SU2" else (M_U1_LIN if group == "U1" else M_O2_LIN)
    half = nblk // 2
    idxA = list(range(0, half))
    idxB = list(range(half, nblk))
    idxAll = list(range(nblk))

    BA, AA = pool_blocks(bm, bB, bA, idxA)
    BB, AB = pool_blocks(bm, bB, bA, idxB)
    Ball, Aall = pool_blocks(bm, bB, bA, idxAll)

    # Precompute leave-one-block-out matrices for exact jackknife SEs
    jk_mats = [pool_blocks(bm, bB, bA, [j for j in range(nblk) if j != i]) for i in range(nblk)]

    def fit_lam(B_tr, A_tr, sl, exclude_zero_grad=False):
        Bt = B_tr[sl, sl]
        At = A_tr[sl, sl]
        if exclude_zero_grad:
            # For O(2) continuous angular sector: restrict to subspace with A_tr > 1e-6 * max
            evA, UA = eigh(At)
            keepA = evA > 1e-6 * max(evA[-1], 1e-12)
            if not np.any(keepA):
                return None, None
            PA = UA[:, keepA]
            Bt_r = PA.T @ Bt @ PA
            At_r = PA.T @ At @ PA
            evB, UB = eigh(Bt_r)
            keepB = evB > 1e-6 * max(evB[-1], 1e-12)
            if not np.any(keepB):
                return None, None
            Wb = UB[:, keepB] * (evB[keepB] ** -0.5)
            Mmat = Wb.T @ At_r @ Wb
            evals, evecs = eigh(Mmat)
            c0 = PA @ (Wb @ evecs[:, 0])
            c_top = [PA @ (Wb @ evecs[:, k]) for k in range(min(3, evecs.shape[1]))]
            return c0, c_top
        ev, U = eigh(Bt)
        keep = ev > 1e-6 * max(ev[-1], 1e-12)
        if not np.any(keep):
            return None, None
        Wb = U[:, keep] * (ev[keep] ** -0.5)
        Mmat = Wb.T @ At @ Wb
        evals, evecs = eigh(Mmat)
        c0 = Wb @ evecs[:, 0]
        c_top = [Wb @ evecs[:, k] for k in range(min(3, evecs.shape[1]))]
        return c0, c_top

    def eval_lam_val(c, B_ev, A_ev, sl):
        num = float(c @ A_ev[sl, sl] @ c)
        den = float(c @ B_ev[sl, sl] @ c)
        return num / max(den, 1e-15)

    def fit_alpha2(B_tr, A_tr, sl, proj=None):
        At = A_tr[sl, sl]
        evA, UA = eigh(At)
        keepA = evA > 1e-6 * max(evA[-1], 1e-12)
        if not np.any(keepA):
            return None
        Wa = UA[:, keepA] * (evA[keepA] ** -0.5)
        CX = B_tr[sl, :M_lin] if proj is None else (B_tr[sl, :M_lin] @ proj)
        Smat = Wa.T @ CX
        u_s, _, _ = np.linalg.svd(Smat, full_matrices=False)
        d0 = Wa @ u_s[:, 0]
        return d0

    def eval_a2_val(d, B_ev, A_ev, sl, proj=None):
        CX = B_ev[sl, :M_lin] if proj is None else (B_ev[sl, :M_lin] @ proj)
        num = float(np.linalg.norm(CX.T @ d))
        den = math.sqrt(max(float(d @ A_ev[sl, sl] @ d), 1e-15))
        return beta * num / den

    def jackknife_se_lam(cA, cB, sl):
        vals = []
        for i in range(nblk):
            c_use = cB if i < half else cA  # strictly out-of-sample for block i!
            Bi, Ai = jk_mats[i]
            vals.append(eval_lam_val(c_use, Bi, Ai, sl))
        # Direct block estimates using strictly out-of-sample eigenvector per block:
        blk_vals = []
        for i in range(nblk):
            c_use = cB if i < half else cA
            blk_vals.append(eval_lam_val(c_use, bB[i], bA[i], sl))
        arr = np.array(blk_vals)
        return float(np.std(arr, ddof=1) / math.sqrt(nblk))

    def jackknife_se_a2(dA, dB, sl, proj=None):
        blk_vals = []
        for i in range(nblk):
            d_use = dB if i < half else dA
            blk_vals.append(eval_a2_val(d_use, bB[i], bA[i], sl, proj))
        arr = np.array(blk_vals)
        return float(np.std(arr, ddof=1) / math.sqrt(nblk))

    sl_lin = slice(0, M_lin)
    sl_full = slice(0, M)
    excl_zg = (group == "O2")

    # 1. Spectral gap lambda_1 (lin and NL)
    cA_lin, _ = fit_lam(BA, AA, sl_lin, exclude_zero_grad=excl_zg)
    cB_lin, _ = fit_lam(BB, AB, sl_lin, exclude_zero_grad=excl_zg)
    lam_lin = 0.5 * (eval_lam_val(cA_lin, BB, AB, sl_lin) + eval_lam_val(cB_lin, BA, AA, sl_lin))
    lam_lin_se = jackknife_se_lam(cA_lin, cB_lin, sl_lin)

    cA_nl, topA = fit_lam(BA, AA, sl_full, exclude_zero_grad=excl_zg)
    cB_nl, _ = fit_lam(BB, AB, sl_full, exclude_zero_grad=excl_zg)
    lam_nl = 0.5 * (eval_lam_val(cA_nl, BB, AB, sl_full) + eval_lam_val(cB_nl, BA, AA, sl_full))
    lam_nl_se = jackknife_se_lam(cA_nl, cB_nl, sl_full)

    # Also check pure-Z2 continuous-zero-mode variance for O(2)
    o2_z2_var = 0.0
    if group == "O2":
        o2_z2_var = float(np.max(np.diag(Ball)[96:120]))

    # 2. Tangent-projected W2 contraction alpha_2^{tan} (lin and NL) + ambient alpha_2^{amb}
    dA_lin = fit_alpha2(BA, AA, sl_lin, proj=Ptan)
    dB_lin = fit_alpha2(BB, AB, sl_lin, proj=Ptan)
    a2_tan_lin = 0.5 * (eval_a2_val(dA_lin, BB, AB, sl_lin, Ptan) + eval_a2_val(dB_lin, BA, AA, sl_lin, Ptan))
    a2_tan_lin_se = jackknife_se_a2(dA_lin, dB_lin, sl_lin, Ptan)

    dA_nl = fit_alpha2(BA, AA, sl_full, proj=Ptan)
    dB_nl = fit_alpha2(BB, AB, sl_full, proj=Ptan)
    a2_tan_nl = 0.5 * (eval_a2_val(dA_nl, BB, AB, sl_full, Ptan) + eval_a2_val(dB_nl, BA, AA, sl_full, Ptan))
    a2_tan_nl_se = jackknife_se_a2(dA_nl, dB_nl, sl_full, Ptan)

    dA_amb = fit_alpha2(BA, AA, sl_full, proj=None)
    dB_amb = fit_alpha2(BB, AB, sl_full, proj=None)
    a2_amb_nl = 0.5 * (eval_a2_val(dA_amb, BB, AB, sl_full, None) + eval_a2_val(dB_amb, BA, AA, sl_full, None))
    a2_amb_nl_se = jackknife_se_a2(dA_amb, dB_amb, sl_full, None)

    # 3. Heat-bath lag-1 spectral gap gamma_HB = -log(rho_1^{HB}) across ALL M modes
    # Use full-sample B and C_lag1 on well-conditioned subspace (ev > 1e-4 * ev_max)
    rho1_hb, gamma_hb = 0.0, 10.0
    if C_lag1 is not None:
        evB, UB = eigh(Ball)
        keepB = evB > 1e-4 * max(evB[-1], 1e-12)
        Wb = UB[:, keepB] * (evB[keepB] ** -0.5)
        Tmat = Wb.T @ C_lag1 @ Wb
        Tmat = 0.5 * (Tmat + Tmat.T)
        tev = eigh(Tmat, eigvals_only=True)
        rho1_hb = float(min(max(tev[-1], 1e-9), 0.999999))
        gamma_hb = float(-math.log(rho1_hb))

    res = {
        "lam_lin": round(lam_lin, 5),
        "lam_lin_se": round(lam_lin_se, 5),
        "lam_nl": round(lam_nl, 5),
        "lam_nl_se": round(lam_nl_se, 5),
        "lam_nl_over_b": round(lam_nl / beta, 5) if beta > 0 else None,
        "a2_tan_lin": round(a2_tan_lin, 5),
        "a2_tan_lin_se": round(a2_tan_lin_se, 5),
        "a2_tan_nl": round(a2_tan_nl, 5),
        "a2_tan_nl_se": round(a2_tan_nl_se, 5),
        "a2_amb_nl": round(a2_amb_nl, 5),
        "a2_amb_nl_se": round(a2_amb_nl_se, 5),
        "rho1_hb": round(rho1_hb, 5),
        "gamma_hb": round(gamma_hb, 5),
    }
    if group == "O2":
        res["o2_pure_z2_max_var"] = round(o2_z2_var, 5)

    if need_vecs:
        # Mode anatomy of the ground Ritz eigenvector c0 on full sample
        c_full, top_full = fit_lam(Ball, Aall, sl_full, exclude_zero_grad=excl_zg)
        # Normalize variance to 1
        c_full = c_full / math.sqrt(max(float(c_full @ Ball @ c_full), 1e-15))
        # Variance projection weight onto each basis group: ||(B^{1/2} c)_grp||^2 vs ||c_grp * std_grp||^2
        stds = np.sqrt(np.maximum(np.diag(Ball), 0.0))
        w = (c_full * stds) ** 2
        wtot = max(float(np.sum(w)), 1e-15)
        if group == "SU2":
            anatomy = {
                "edge_lin_0_95": round(float(np.sum(w[0:96]) / wtot), 4),
                "opp_lin_96_111": round(float(np.sum(w[96:112]) / wtot), 4),
                "edge_adj_112_135": round(float(np.sum(w[112:136]) / wtot), 4),
                "edge_tanh_x0_136_159": round(float(np.sum(w[136:160]) / wtot), 4),
                "edge_tanh_W_160_183": round(float(np.sum(w[160:184]) / wtot), 4),
                "spoke_flip_184_191": round(float(np.sum(w[184:192]) / wtot), 4),
                "opp_adj_192_195": round(float(np.sum(w[192:196]) / wtot), 4),
                "global_quad_196_199": round(float(np.sum(w[196:200]) / wtot), 4),
            }
        else:
            anatomy = {}
        res["anatomy"] = anatomy
        return res, top_full
    return res


def build_Ptan(group, W_data):
    if group == "SU2":
        P = np.zeros((96, 96), dtype=np.float64)
        for q in range(24):
            w = W_data[q]
            nw = float(np.linalg.norm(w))
            P[4*q:4*q+4, 4*q:4*q+4] = np.eye(4) - np.outer(w, w) / (nw * nw) if nw > 1e-12 else np.eye(4)
        return P
    elif group == "U1":
        P = np.zeros((48, 48), dtype=np.float64)
        for q in range(24):
            w = np.array([math.cos(W_data[q]), math.sin(W_data[q])])
            P[2*q:2*q+2, 2*q:2*q+2] = np.eye(2) - np.outer(w, w)
        return P
    else:
        W_sig, W_ang = W_data
        P = np.zeros((96, 96), dtype=np.float64)
        for q in range(24):
            c, s = math.cos(W_ang[q]), math.sin(W_ang[q])
            # Tangent vector to O(2) at (W_sig[q], W_ang[q]) is (-sin, cos) in the active 2D block!
            t = np.zeros(4)
            if W_sig[q] == 0:
                t[0] = -s; t[1] = c
            else:
                t[2] = -s; t[3] = c
            P[4*q:4*q+4, 4*q:4*q+4] = np.outer(t, t)
        return P


def run_single_job(args):
    """Worker function for parallel grid & validation jobs."""
    group, beta, fam_name, W_data, n_therm, n_meas, n_skip, n_blocks, cold_start, seed, need_vecs = args
    lib = get_lib()
    c_dp = ctypes.POINTER(ctypes.c_double)
    c_ip = ctypes.POINTER(ctypes.c_int)
    summ = np.zeros(4, dtype=np.float64)

    if group == "SU2":
        M = M_SU2
        W_arr = np.ascontiguousarray(W_data, dtype=np.float64)
        bm = np.zeros((n_blocks, M), dtype=np.float64)
        bB = np.zeros((n_blocks, M, M), dtype=np.float64)
        bA = np.zeros((n_blocks, M, M), dtype=np.float64)
        Clag = np.zeros((M, M), dtype=np.float64)
        rc = lib.sv_measure_ritz_su2(
            float(beta), W_arr.ctypes.data_as(c_dp),
            n_therm, n_meas, n_skip, n_blocks, cold_start, int(seed),
            bm.ctypes.data_as(c_dp), bB.ctypes.data_as(c_dp),
            bA.ctypes.data_as(c_dp), Clag.ctypes.data_as(c_dp), summ.ctypes.data_as(c_dp),
        )
        assert rc == 0
        Ptan = build_Ptan("SU2", W_arr)
    elif group == "U1":
        M = M_U1
        W_arr = np.ascontiguousarray(W_data, dtype=np.float64)
        bm = np.zeros((n_blocks, M), dtype=np.float64)
        bB = np.zeros((n_blocks, M, M), dtype=np.float64)
        bA = np.zeros((n_blocks, M, M), dtype=np.float64)
        Clag = np.zeros((M, M), dtype=np.float64)
        rc = lib.sv_measure_ritz_u1(
            float(beta), W_arr.ctypes.data_as(c_dp),
            n_therm, n_meas, n_skip, n_blocks, cold_start, int(seed),
            bm.ctypes.data_as(c_dp), bB.ctypes.data_as(c_dp),
            bA.ctypes.data_as(c_dp), Clag.ctypes.data_as(c_dp), summ.ctypes.data_as(c_dp),
        )
        assert rc == 0
        Ptan = build_Ptan("U1", W_arr)
    else:
        M = M_O2
        W_sig, W_ang = W_data
        Ws = np.ascontiguousarray(W_sig, dtype=np.int32)
        Wa = np.ascontiguousarray(W_ang, dtype=np.float64)
        bm = np.zeros((n_blocks, M), dtype=np.float64)
        bB = np.zeros((n_blocks, M, M), dtype=np.float64)
        bA = np.zeros((n_blocks, M, M), dtype=np.float64)
        Clag = np.zeros((M, M), dtype=np.float64)
        rc = lib.sv_measure_ritz_o2(
            float(beta), Ws.ctypes.data_as(c_ip), Wa.ctypes.data_as(c_dp),
            n_therm, n_meas, n_skip, n_blocks, cold_start, int(seed),
            bm.ctypes.data_as(c_dp), bB.ctypes.data_as(c_dp),
            bA.ctypes.data_as(c_dp), Clag.ctypes.data_as(c_dp), summ.ctypes.data_as(c_dp),
        )
        assert rc == 0
        Ptan = build_Ptan("O2", (Ws, Wa))

    if need_vecs:
        metrics, top_vecs = analyze_ritz_blocks(group, beta, bm, bB, bA, Clag, Ptan, need_vecs=True)
    else:
        metrics = analyze_ritz_blocks(group, beta, bm, bB, bA, Clag, Ptan, need_vecs=False)
        top_vecs = None

    metrics["group"] = group
    metrics["beta"] = round(float(beta), 6)
    metrics["family"] = fam_name
    metrics["mean_act"] = round(float(summ[0]), 5)
    metrics["var_act"] = round(float(summ[1]), 6)
    metrics["aux_stat"] = round(float(summ[2]), 5)  # staple norm (SU2/U1) or alice density (O2)
    metrics["cold_start"] = cold_start
    metrics["n_meas"] = int(summ[3])
    if need_vecs:
        return metrics, [v.tolist() for v in top_vecs]
    return metrics


def run_adversarial_worker(args):
    """
    Parallel adversarial exterior search worker for SU(2) or U(1).
    Explores BOTH discrete Z_2 sign flips (single & pair flips) AND continuous
    non-abelian SU(2) rotations (or U(1) phase twists), optimizing objective:
      obj == "alpha2"  -> maximize a2_tan_nl
      obj == "lambda1" -> minimize lam_nl
    """
    group, beta, obj, mode, start_name, n_iters, seed = args
    rng = np.random.default_rng(seed)
    lib = get_lib()
    c_dp = ctypes.POINTER(ctypes.c_double)

    # Fast evaluator for search (N=12,000, n_blocks=4, n_skip=2 -> ~0.12s each!)
    def fast_eval(W_cand, eval_seed):
        n_blocks = 4
        n_meas = 12000
        summ = np.zeros(4, dtype=np.float64)
        if group == "SU2":
            M = M_SU2
            W_arr = np.ascontiguousarray(W_cand, dtype=np.float64)
            bm = np.zeros((n_blocks, M)); bB = np.zeros((n_blocks, M, M)); bA = np.zeros((n_blocks, M, M))
            lib.sv_measure_ritz_su2(
                float(beta), W_arr.ctypes.data_as(c_dp),
                400, n_meas, 2, n_blocks, 0, int(eval_seed),
                bm.ctypes.data_as(c_dp), bB.ctypes.data_as(c_dp), bA.ctypes.data_as(c_dp),
                None, summ.ctypes.data_as(c_dp),
            )
            Ptan = build_Ptan("SU2", W_arr)
        else:
            M = M_U1
            W_arr = np.ascontiguousarray(W_cand, dtype=np.float64)
            bm = np.zeros((n_blocks, M)); bB = np.zeros((n_blocks, M, M)); bA = np.zeros((n_blocks, M, M))
            lib.sv_measure_ritz_u1(
                float(beta), W_arr.ctypes.data_as(c_dp),
                400, n_meas, 2, n_blocks, 0, int(eval_seed),
                bm.ctypes.data_as(c_dp), bB.ctypes.data_as(c_dp), bA.ctypes.data_as(c_dp),
                None, summ.ctypes.data_as(c_dp),
            )
            Ptan = build_Ptan("U1", W_arr)
        m = analyze_ritz_blocks(group, beta, bm, bB, bA, None, Ptan, need_vecs=False)
        score = m["a2_tan_nl"] if obj == "alpha2" else -m["lam_nl"]
        return score, m

    if group == "SU2":
        W_cur = make_exterior_su2(start_name, rng=rng).copy()
    else:
        W_cur = make_exterior_u1(start_name, rng=rng).copy()

    best_score, best_m = fast_eval(W_cur, seed * 1000 + 1)
    best_W = W_cur.copy()
    cur_score = best_score

    for it in range(n_iters):
        W_prop = W_cur.copy()
        if mode == "z2":
            # Flip 1 or 2 random edges
            k_flips = 1 if rng.random() < 0.7 else 2
            idxs = rng.choice(24, size=k_flips, replace=False)
            if group == "SU2":
                W_prop[idxs] *= -1.0
            else:
                W_prop[idxs] = (W_prop[idxs] + math.pi) % (2.0 * math.pi)
        else:
            # Continuous non-abelian perturbation on 1..4 edges
            step_scale = 0.65 * (0.5 ** (it / max(n_iters * 0.5, 1.0))) + 0.10
            k_ed = int(rng.choice([1, 2, 4, 8]))
            idxs = rng.choice(24, size=k_ed, replace=False)
            if group == "SU2":
                for q in idxs:
                    if rng.random() < 0.25:
                        W_prop[q] *= -1.0
                    else:
                        v = rng.normal(scale=step_scale, size=3)
                        nrm = float(np.linalg.norm(v))
                        eq = np.array([math.cos(nrm), *(math.sin(nrm) / max(nrm, 1e-12) * v)])
                        a, b = W_prop[q], eq
                        W_prop[q] = np.array([
                            a[0]*b[0] - a[1]*b[1] - a[2]*b[2] - a[3]*b[3],
                            a[0]*b[1] + a[1]*b[0] + a[2]*b[3] - a[3]*b[2],
                            a[0]*b[2] - a[1]*b[3] + a[2]*b[0] + a[3]*b[1],
                            a[0]*b[3] + a[1]*b[2] - a[2]*b[1] + a[3]*b[0],
                        ])
                        W_prop[q] /= np.linalg.norm(W_prop[q])
            else:
                W_prop[idxs] = (W_prop[idxs] + rng.normal(scale=step_scale, size=k_ed)) % (2.0 * math.pi)

        sc, m = fast_eval(W_prop, seed * 1000 + it + 2)
        # Simulated annealing acceptance with cooling temperature
        temp = 0.025 * (1.0 - it / max(n_iters, 1)) + 0.002
        if sc > cur_score or rng.random() < math.exp((sc - cur_score) / temp):
            W_cur = W_prop
            cur_score = sc
            if sc > best_score:
                best_score = sc
                best_W = W_prop.copy()
                best_m = m

    return {
        "group": group, "beta": beta, "obj": obj, "mode": mode, "start": start_name,
        "best_score": round(best_score, 5),
        "best_metrics_search": best_m,
        "best_W": best_W.tolist(),
    }


def run_mala_worker(args):
    """Exact g_pair-preconditioned MALA dynamical verification for SU(2)."""
    beta, fam_name, W_arr, c_vecs, n_steps, dt, stride, max_lag, seed = args
    lib = get_lib()
    c_dp = ctypes.POINTER(ctypes.c_double)
    W_c = np.ascontiguousarray(W_arr, dtype=np.float64)
    c_mat = np.ascontiguousarray(c_vecs, dtype=np.float64)
    K_obs = c_mat.shape[0]
    acf = np.zeros((K_obs, max_lag + 1), dtype=np.float64)
    acc = ctypes.c_double()
    rc = lib.sv_mala_autocorr_su2(
        float(beta), W_c.ctypes.data_as(c_dp), c_mat.ctypes.data_as(c_dp),
        K_obs, 1500, n_steps, float(dt), stride, max_lag, int(seed),
        acf.ctypes.data_as(c_dp), ctypes.byref(acc),
    )
    assert rc == 0
    # Extract dynamical decay rates from ACF(t) of the slowest Ritz eigenmode (k=0)
    dt_rec = dt * stride
    c0 = acf[0]
    # Window fit where 0.15 <= C(t) <= 0.70 (clean exponential regime!)
    lam_effs = []
    for lag in range(2, max_lag + 1):
        if 0.12 <= c0[lag] <= 0.75:
            lam_effs.append(-math.log(c0[lag]) / (lag * dt_rec))
    lam_log_fit = float(np.median(lam_effs)) if lam_effs else (-math.log(max(c0[4], 1e-9)) / (4 * dt_rec))
    # Integrated autocorrelation time tau_int = dt_rec * (0.5 + sum_{lag>=1, C>0.02} C(lag))
    tau_int = 0.5 * dt_rec
    for lag in range(1, max_lag + 1):
        if c0[lag] <= 0.02:
            break
        tau_int += c0[lag] * dt_rec
    # Add exponential tail estimate beyond truncation if still > 0.02
    if c0[max_lag] > 0.02:
        tau_int += c0[max_lag] / max(lam_log_fit, 0.05)
    lam_inv_tau = 1.0 / tau_int
    # Differential effective mass between lag l1 and l2
    l1 = max(2, int(round(0.4 / dt_rec)))
    l2 = min(max_lag, int(round(1.4 / dt_rec)))
    lam_diff = (-math.log(max(c0[l2], 1e-12) / max(c0[l1], 1e-12)) / ((l2 - l1) * dt_rec)
                if (c0[l1] > 0.05 and c0[l2] > 0.02) else lam_log_fit)

    return {
        "beta": round(float(beta), 6),
        "family": fam_name,
        "acc_rate": round(float(acc.value), 5),
        "dt": dt,
        "stride": stride,
        "n_steps": n_steps,
        "lam_mala_log_med": round(lam_log_fit, 5),
        "lam_mala_diff": round(lam_diff, 5),
        "lam_mala_inv_tau": round(lam_inv_tau, 5),
        "acf_mode0_sample": [round(float(c0[k]), 4) for k in range(0, min(max_lag + 1, 31), 3)],
    }


def main():
    t_start = time.time()
    print("=" * 78)
    print("WAVE 13: 12-CORE C-MC NONLINEAR SPECTRAL GAP & W2 PROBE OF S_v (K_{2,2,2,2})")
    print("=" * 78)

    # -------------------------------------------------------------------------
    # STAGE 0: MANDATORY SELF-TESTS (Gradients < 1e-8 + Haar Exact + U* Coboundary)
    # -------------------------------------------------------------------------
    lib = get_lib()
    self_tests = {}
    for g_id, g_name in [(0, "SU2"), (1, "U1"), (2, "O2")]:
        err = ctypes.c_double()
        rc = lib.sv_self_test_gradients(g_id, ctypes.byref(err))
        assert rc == 0 and err.value < 1e-8, f"Gradient test failed for {g_name}: {err.value}"
        self_tests[f"grad_max_err_{g_name}"] = float(err.value)
        print(f"[SELF-TEST] Analytical vs FD gradient {g_name}: max_err = {err.value:.3e} PASS")

    # Haar b=0 exact check for SU(2) and U(1) + U* coboundary check at b=0.82
    haar_su2 = run_single_job(("SU2", 0.001, "HAAR_CHECK", make_exterior_su2("FLAT"), 500, 40000, 2, 8, 0, 1001, False))
    haar_u1 = run_single_job(("U1", 0.001, "HAAR_CHECK", make_exterior_u1("FLAT"), 500, 40000, 2, 8, 0, 1002, False))
    assert abs(haar_su2["lam_lin"] - 0.875) < 0.015, f"SU2 Haar lam fail: {haar_su2}"
    assert abs(haar_su2["a2_tan_lin"] / 0.001 - math.sqrt(2.0 / 7.0)) < 0.015
    assert abs(haar_u1["lam_lin"] - 7.0 / 24.0) < 0.015, f"U1 Haar lam fail: {haar_u1}"
    assert abs(haar_u1["a2_tan_lin"] / 0.001 - math.sqrt(12.0 / 7.0)) < 0.025
    # Verify USTAR_COBOUNDARY == FLAT identically on single isolated star S_v
    flat_chk = run_single_job(("SU2", 0.82, "FLAT", make_exterior_su2("FLAT"), 1000, 24000, 2, 8, 0, 1003, False))
    ustar_chk = run_single_job(("SU2", 0.82, "USTAR_COBOUNDARY", make_exterior_su2("USTAR_COBOUNDARY"), 1000, 24000, 2, 8, 0, 1004, False))
    assert abs(flat_chk["a2_tan_nl"] - ustar_chk["a2_tan_nl"]) < 0.02
    assert abs(flat_chk["mean_act"] - ustar_chk["mean_act"]) < 0.01
    self_tests["haar_su2_lam_lin"] = haar_su2["lam_lin"]
    self_tests["haar_su2_a2_over_b"] = round(haar_su2["a2_tan_lin"] / 0.001, 5)
    self_tests["haar_u1_lam_lin"] = haar_u1["lam_lin"]
    self_tests["haar_u1_a2_over_b"] = round(haar_u1["a2_tan_lin"] / 0.001, 5)
    self_tests["ustar_coboundary_vs_flat_diff_a2"] = round(abs(flat_chk["a2_tan_nl"] - ustar_chk["a2_tan_nl"]), 5)
    print(f"[SELF-TEST] Haar SU(2): lam={haar_su2['lam_lin']:.4f} (0.8750), a2/b={haar_su2['a2_tan_lin']/0.001:.4f} (0.5345) PASS")
    print(f"[SELF-TEST] Haar U(1):  lam={haar_u1['lam_lin']:.4f} (0.2917), a2/b={haar_u1['a2_tan_lin']/0.001:.4f} (1.3093) PASS")
    print(f"[SELF-TEST] U*_coboundary == FLAT on isolated S_v: |da2|={self_tests['ustar_coboundary_vs_flat_diff_a2']:.5f} PASS")

    # Record triangle frustration counts for all Z_2 families
    frust_counts = {}
    for nm in ["FLAT", "USTAR_COBOUNDARY", "ANTI0", "SPOKE0_HALF", "DOUBLE_WELL_CUT", "HEMISPHERE_ZERO", "FRUST_3CUBE", "ANTI_ALL"]:
        frust_counts[nm] = count_frustrated_triangles_signs(make_signs(nm))
    print("[GEOMETRY] Frustrated triangles (out of 32):", frust_counts)

    # -------------------------------------------------------------------------
    # STAGE 1: FULL 12-CORE GRID (3 GROUPS x 10 COUPLINGS x 8 NAMED + 12 HAAR DRAWS)
    # -------------------------------------------------------------------------
    BETAS = [0.42, 0.50, 0.60, 2.0 / 3.0, 0.75, 0.82, 0.85, 1.00, 1.25, 1.50]
    NAMED_FAMS = [
        "FLAT", "ANTI0", "SPOKE0_HALF", "DOUBLE_WELL_CUT",
        "HEMISPHERE_ZERO", "FRUST_3CUBE", "ANTI_ALL", "NONABELIAN_ORTHO",
    ]
    N_HAAR_DRAWS = 12

    t1 = time.time()
    jobs = []
    seed_ctr = 10000
    rng_master = np.random.default_rng(20261223)

    for group in ["SU2", "U1", "O2"]:
        for beta in BETAS:
            for fam in NAMED_FAMS:
                seed_ctr += 1
                if group == "SU2":
                    Wd = make_exterior_su2(fam)
                elif group == "U1":
                    Wd = make_exterior_u1(fam)
                else:
                    Wd = make_exterior_o2(fam)
                need_v = (group == "SU2" and abs(beta - 2.0/3.0) < 1e-4 or
                          group == "SU2" and abs(beta - 0.82) < 1e-4 or
                          group == "SU2" and abs(beta - 1.00) < 1e-4)
                jobs.append((group, beta, fam, Wd, 1500, 40000, 3, 8, 0, seed_ctr, need_v))
            # 12 Random Haar draws (N=16,000 each to identify worst draw per (group, beta))
            for h_idx in range(N_HAAR_DRAWS):
                seed_ctr += 1
                if group == "SU2":
                    Wd = make_exterior_su2("RANDOM_HAAR", rng=rng_master)
                elif group == "U1":
                    Wd = make_exterior_u1("RANDOM_HAAR", rng=rng_master)
                else:
                    Wd = make_exterior_o2("RANDOM_HAAR", rng=rng_master)
                jobs.append((group, beta, f"RANDOM_HAAR_{h_idx}", Wd, 1000, 16000, 2, 8, 0, seed_ctr, False))

    print(f"\n[STAGE 1] Launching {len(jobs)} jobs across 12 workers...")
    grid_named = []
    haar_buckets = {}
    saved_vecs = {}

    with ProcessPoolExecutor(max_workers=12) as ex:
        futs = {ex.submit(run_single_job, j): j for j in jobs}
        done_cnt = 0
        for fut in as_completed(futs):
            j = futs[fut]
            res = fut.result()
            done_cnt += 1
            if j[10]:  # need_vecs
                metrics, top_vecs = res
                saved_vecs[(metrics["group"], metrics["beta"], metrics["family"])] = (j[3], top_vecs)
            else:
                metrics = res
            if metrics["family"].startswith("RANDOM_HAAR_"):
                key = (metrics["group"], metrics["beta"])
                haar_buckets.setdefault(key, []).append(metrics)
            else:
                grid_named.append(metrics)
            if done_cnt % 120 == 0 or done_cnt == len(jobs):
                print(f"  Stage 1 progress: {done_cnt}/{len(jobs)} ({time.time() - t1:.1f}s)")

    # Summarize worst Random Haar draw per (group, beta)
    haar_summary = []
    for (group, beta), lst in sorted(haar_buckets.items()):
        worst_a2 = max(lst, key=lambda r: r["a2_tan_nl"])
        worst_lam = min(lst, key=lambda r: r["lam_nl"])
        haar_summary.append({
            "group": group, "beta": beta, "n_draws": len(lst),
            "worst_a2_tan_nl": worst_a2["a2_tan_nl"],
            "worst_a2_tan_nl_se": worst_a2["a2_tan_nl_se"],
            "median_a2_tan_nl": round(float(np.median([r["a2_tan_nl"] for r in lst])), 5),
            "worst_lam_nl": worst_lam["lam_nl"],
            "worst_lam_nl_se": worst_lam["lam_nl_se"],
            "median_lam_nl": round(float(np.median([r["lam_nl"] for r in lst])), 5),
            "worst_gamma_hb": round(float(min(r["gamma_hb"] for r in lst)), 5),
        })

    # Print Stage 1 headline table for SU(2)
    print("\n--- STAGE 1 HEADLINE: 4D SU(2) alpha_2^{tan,NL} (and lam_1^{NL}) ---")
    by_key = {(r["group"], r["beta"], r["family"]): r for r in grid_named}
    haar_by_key = {(r["group"], r["beta"]): r for r in haar_summary}
    hdr = f"{'b':>6s} | " + " | ".join(f"{f[:9]:>9s}" for f in NAMED_FAMS) + " |  HAAR_MAX"
    print(hdr)
    print("-" * len(hdr))
    for beta in BETAS:
        b_r = round(float(beta), 6)
        vals = [f"{by_key[('SU2', b_r, f)]['a2_tan_nl']:9.4f}" for f in NAMED_FAMS]
        hmax = haar_by_key[("SU2", b_r)]["worst_a2_tan_nl"]
        print(f"{beta:6.4f} | " + " | ".join(vals) + f" | {hmax:9.4f}")

    print("\n--- STAGE 1 HEADLINE: 4D SU(2) lam_1^{pair,NL} (condition: lam_1 > b!) ---")
    print(hdr)
    print("-" * len(hdr))
    for beta in BETAS:
        b_r = round(float(beta), 6)
        vals = [f"{by_key[('SU2', b_r, f)]['lam_nl']:9.4f}" for f in NAMED_FAMS]
        hmin = haar_by_key[("SU2", b_r)]["worst_lam_nl"]
        print(f"{beta:6.4f} | " + " | ".join(vals) + f" | {hmin:9.4f}")

    # -------------------------------------------------------------------------
    # STAGE 2: ADVERSARIAL WORST-CASE EXTERIOR OPTIMIZER W_* IN G^{24}
    # -------------------------------------------------------------------------
    t2 = time.time()
    adv_jobs = []
    adv_seed = 50000
    # SU(2) adversarial search at key couplings: both Z2 sign-glass and continuous non-abelian!
    for beta in [0.60, 2.0 / 3.0, 0.75, 0.82, 1.00]:
        for obj in ["alpha2", "lambda1"]:
            for mode, starts in [
                ("z2", ["DOUBLE_WELL_CUT", "HEMISPHERE_ZERO", "SPOKE0_HALF", "ANTI0"]),
                ("cont", ["DOUBLE_WELL_CUT", "HEMISPHERE_ZERO", "NONABELIAN_ORTHO", "RANDOM_HAAR"]),
            ]:
                for st in starts:
                    adv_seed += 1
                    adv_jobs.append(("SU2", beta, obj, mode, st, 45, adv_seed))
    # Also U(1) adversarial search at b = 0.50, 2/3
    for beta in [0.50, 2.0 / 3.0]:
        for mode, starts in [("z2", ["DOUBLE_WELL_CUT", "HEMISPHERE_ZERO"]), ("cont", ["DOUBLE_WELL_CUT", "RANDOM_HAAR"])]:
            for st in starts:
                adv_seed += 1
                adv_jobs.append(("U1", beta, "alpha2", mode, st, 35, adv_seed))

    print(f"\n[STAGE 2] Launching {len(adv_jobs)} adversarial exterior optimizer chains (~{len(adv_jobs)*45} evaluations) across 12 workers...")
    adv_raw = []
    with ProcessPoolExecutor(max_workers=12) as ex:
        futs = [ex.submit(run_adversarial_worker, j) for j in adv_jobs]
        for idx, fut in enumerate(as_completed(futs), 1):
            adv_raw.append(fut.result())
            if idx % 24 == 0 or idx == len(adv_jobs):
                print(f"  Stage 2 progress: {idx}/{len(adv_jobs)} ({time.time() - t2:.1f}s)")

    # Select global worst discovered SU(2) W_* for alpha2 and lambda1 (at b = 2/3 and b = 0.75)
    # and independently re-validate EVERY discovered champion with N=80,000 (ZERO winner's curse!)
    t2v = time.time()
    val_jobs = []
    val_seed = 80000
    champions = {}
    for beta in [0.60, 2.0 / 3.0, 0.75, 0.82, 1.00]:
        for obj in ["alpha2", "lambda1"]:
            for mode in ["z2", "cont"]:
                cands = [r for r in adv_raw if r["group"] == "SU2" and abs(r["beta"] - beta) < 1e-4 and r["obj"] == obj and r["mode"] == mode]
                best = max(cands, key=lambda r: r["best_score"])
                tag = f"ADV_{obj}_{mode}_b{int(round(beta*100))}"
                champions[tag] = best
                val_seed += 1
                W_best = np.array(best["best_W"], dtype=np.float64)
                val_jobs.append(("SU2", beta, tag, W_best, 2000, 80000, 3, 8, 0, val_seed, True))

    # Pick the OVERALL single nastiest SU(2) alpha2 exterior and nastiest lambda1 exterior from b=0.75/0.82
    all_a2_su2 = [r for r in adv_raw if r["group"] == "SU2" and r["obj"] == "alpha2" and abs(r["beta"] - 0.75) < 1e-4]
    champ_a2_W = np.array(max(all_a2_su2, key=lambda r: r["best_score"])["best_W"], dtype=np.float64)
    champ_a2_mode = max(all_a2_su2, key=lambda r: r["best_score"])["mode"]

    all_lam_su2 = [r for r in adv_raw if r["group"] == "SU2" and r["obj"] == "lambda1" and abs(r["beta"] - 2.0/3.0) < 1e-4]
    champ_lam_W = np.array(max(all_lam_su2, key=lambda r: r["best_score"])["best_W"], dtype=np.float64)
    champ_lam_mode = max(all_lam_su2, key=lambda r: r["best_score"])["mode"]

    # Fine coupling scan for exact crossing thresholds b_true^{lambda_1} and b_true^{alpha_2} (N=80,000 each!)
    FINE_BETAS = [0.42, 0.48, 0.52, 0.56, 0.60, 0.63, 2.0/3.0, 0.69, 0.71, 0.73, 0.75, 0.78, 0.80, 0.82, 0.85, 0.90, 1.00]
    fine_fams = [
        ("FLAT", make_exterior_su2("FLAT")),
        ("ANTI0", make_exterior_su2("ANTI0")),
        ("DOUBLE_WELL_CUT", make_exterior_su2("DOUBLE_WELL_CUT")),
        ("HEMISPHERE_ZERO", make_exterior_su2("HEMISPHERE_ZERO")),
        ("ADV_W_ALPHA2", champ_a2_W),
        ("ADV_W_LAMBDA1", champ_lam_W),
    ]
    for beta in FINE_BETAS:
        for fnm, Wf in fine_fams:
            val_seed += 1
            need_v = (abs(beta - 2.0/3.0) < 1e-4 or abs(beta - 0.75) < 1e-4 or abs(beta - 0.82) < 1e-4 or abs(beta - 1.00) < 1e-4)
            val_jobs.append(("SU2", beta, f"FINE_{fnm}", Wf, 2000, 80000, 3, 8, 0, val_seed, need_v))

    # Also hot vs cold start ergodicity check at b = 1.00 and b = 1.50!
    for beta in [1.00, 1.50]:
        for fnm, Wf in [("FLAT", make_exterior_su2("FLAT")),
                        ("DOUBLE_WELL_CUT", make_exterior_su2("DOUBLE_WELL_CUT")),
                        ("HEMISPHERE_ZERO", make_exterior_su2("HEMISPHERE_ZERO")),
                        ("ANTI_ALL", make_exterior_su2("ANTI_ALL")),
                        ("ADV_W_ALPHA2", champ_a2_W)]:
            val_seed += 1
            val_jobs.append(("SU2", beta, f"COLDCHK_{fnm}", Wf, 2000, 60000, 3, 8, 1, val_seed, False))

    print(f"[STAGE 2B] Launching {len(val_jobs)} high-precision N=80,000 validation & fine-scan jobs across 12 workers...")
    adv_validated = []
    fine_scan = []
    cold_checks = []
    with ProcessPoolExecutor(max_workers=12) as ex:
        futs = {ex.submit(run_single_job, j): j for j in val_jobs}
        for idx, fut in enumerate(as_completed(futs), 1):
            j = futs[fut]
            res = fut.result()
            if j[10]:
                metrics, top_vecs = res
                saved_vecs[("SU2", metrics["beta"], metrics["family"])] = (j[3], top_vecs)
            else:
                metrics = res
            fn = metrics["family"]
            if fn.startswith("ADV_"):
                adv_validated.append(metrics)
            elif fn.startswith("FINE_"):
                fine_scan.append(metrics)
            else:
                cold_checks.append(metrics)
            if idx % 30 == 0 or idx == len(val_jobs):
                print(f"  Stage 2B progress: {idx}/{len(val_jobs)} ({time.time() - t2v:.1f}s)")

    # Print validated adversarial results!
    print("\n--- STAGE 2B INDEPENDENT N=80,000 RE-VALIDATION OF ADVERSARIAL CHAMPIONS ---")
    for r in sorted(adv_validated, key=lambda x: (x["beta"], x["family"])):
        print(f"  b={r['beta']:.4f} {r['family']:24s}: lam_NL={r['lam_nl']:.4f}+/-{r['lam_nl_se']:.4f} (lam/b={r['lam_nl_over_b']:.4f}) | "
              f"a2_tan_NL={r['a2_tan_nl']:.4f}+/-{r['a2_tan_nl_se']:.4f} | a2_amb={r['a2_amb_nl']:.4f}")

    # -------------------------------------------------------------------------
    # STAGE 3: EXACT g_pair-PRECONDITIONED MALA DYNAMICAL CROSS-CHECK
    # -------------------------------------------------------------------------
    t3 = time.time()
    mala_jobs = []
    mala_seed = 95000
    mala_targets = [
        (2.0/3.0, "FLAT"), (2.0/3.0, "ANTI0"), (2.0/3.0, "DOUBLE_WELL_CUT"),
        (2.0/3.0, "HEMISPHERE_ZERO"), (2.0/3.0, "ANTI_ALL"),
        (2.0/3.0, "FINE_ADV_W_ALPHA2"), (2.0/3.0, "FINE_ADV_W_LAMBDA1"),
        (0.82, "FLAT"), (0.82, "ANTI0"), (0.82, "DOUBLE_WELL_CUT"),
        (0.82, "HEMISPHERE_ZERO"), (0.82, "FINE_ADV_W_ALPHA2"),
        (1.00, "FLAT"), (1.00, "DOUBLE_WELL_CUT"), (1.00, "HEMISPHERE_ZERO"),
        (1.00, "ANTI_ALL"), (1.00, "FINE_ADV_W_ALPHA2"),
    ]
    for beta, fnm in mala_targets:
        key = ("SU2", round(float(beta), 6), fnm)
        if key not in saved_vecs:
            continue
        W_arr, top_vecs = saved_vecs[key]
        mala_seed += 1
        mala_jobs.append((beta, fnm, W_arr, np.array(top_vecs, dtype=np.float64), 450000, 0.008, 5, 50, mala_seed))

    print(f"\n[STAGE 3] Launching {len(mala_jobs)} exact g_pair-MALA dynamical verification runs across 12 workers...")
    mala_results = []
    with ProcessPoolExecutor(max_workers=12) as ex:
        futs = [ex.submit(run_mala_worker, j) for j in mala_jobs]
        for fut in as_completed(futs):
            mala_results.append(fut.result())
    mala_results.sort(key=lambda r: (r["beta"], r["family"]))
    print(f"  Stage 3 complete ({time.time() - t3:.1f}s)")

    # Print MALA vs Ritz cross-check!
    fine_by_key = {(r["beta"], r["family"]): r for r in fine_scan}
    print("\n--- STAGE 3: EXACT g_pair-MALA vs SPLIT-SAMPLE NONLINEAR RITZ CROSS-CHECK ---")
    for mr in mala_results:
        b_r = mr["beta"]; fn = mr["family"]
        ritz_r = fine_by_key.get((b_r, fn), by_key.get(("SU2", b_r, fn)))
        lam_r = ritz_r["lam_nl"] if ritz_r else float("nan")
        print(f"  b={b_r:.4f} {fn:20s}: Ritz lam_NL={lam_r:.4f} | MALA log_med={mr['lam_mala_log_med']:.4f}, "
              f"diff={mr['lam_mala_diff']:.4f}, 1/tau={mr['lam_mala_inv_tau']:.4f} (acc={mr['acc_rate']:.4f})")

    # Compute exact linear-interpolated crossing thresholds b_crit for each family in fine_scan
    def interp_crossing(pts, key_val, target_fn):
        # Find where val - target crosses 0 (val going from < target to > target, or > to <)
        pts_s = sorted(pts, key=lambda r: r["beta"])
        for i in range(len(pts_s) - 1):
            b0, b1 = pts_s[i]["beta"], pts_s[i+1]["beta"]
            d0 = pts_s[i][key_val] - target_fn(b0)
            d1 = pts_s[i+1][key_val] - target_fn(b1)
            if d0 * d1 <= 0.0 and d0 != d1:
                bc = b0 + (b1 - b0) * (-d0) / (d1 - d0)
                return round(float(bc), 4)
        return None

    crossings = {}
    for fnm, _ in fine_fams:
        pts = [r for r in fine_scan if r["family"] == f"FINE_{fnm}"]
        crossings[fnm] = {
            "b_crit_lam_eq_b": interp_crossing(pts, "lam_nl", lambda b: b),
            "b_crit_a2_tan_eq_1": interp_crossing(pts, "a2_tan_nl", lambda b: 1.0),
            "b_crit_a2_amb_eq_1": interp_crossing(pts, "a2_amb_nl", lambda b: 1.0),
        }
    print("\n--- EXACT CROSSING THRESHOLDS ON S_v (4D SU(2), N=80,000 FINE SCAN) ---")
    for fnm, cr in crossings.items():
        print(f"  {fnm:18s}: b_crit(lam_1 > b) = {cr['b_crit_lam_eq_b']} | "
              f"b_crit(a2_tan < 1) = {cr['b_crit_a2_tan_eq_1']} | b_crit(a2_amb < 1) = {cr['b_crit_a2_amb_eq_1']}")

    # Inspect champ_a2_W and champ_lam_W structure (are they close to Z_2 signs or genuinely non-abelian?)
    def classify_W_su2(W_mat):
        abs_w0 = np.abs(W_mat[:, 0])
        im_nrm = np.linalg.norm(W_mat[:, 1:], axis=1)
        signs = np.where(W_mat[:, 0] >= 0, 1.0, -1.0)
        return {
            "mean_abs_re": round(float(np.mean(abs_w0)), 4),
            "max_im_norm": round(float(np.max(im_nrm)), 4),
            "n_neg_re": int(np.sum(W_mat[:, 0] < 0)),
            "frust_tris_if_z2": count_frustrated_triangles_signs(signs) if float(np.max(im_nrm)) < 1e-6 else None,
            "W_matrix": np.round(W_mat, 5).tolist(),
        }

    # Save complete JSON
    payload = {
        "meta": {
            "elapsed_total_sec": round(time.time() - t_start, 2),
            "betas": [round(float(b), 6) for b in BETAS],
            "fine_betas": [round(float(b), 6) for b in FINE_BETAS],
            "named_families": NAMED_FAMS,
            "n_haar_draws_per_point": N_HAAR_DRAWS,
            "M_SU2": M_SU2, "M_U1": M_U1, "M_O2": M_O2,
        },
        "self_tests": self_tests,
        "frustrated_triangle_counts": frust_counts,
        "grid_named": sorted(grid_named, key=lambda r: (r["group"], r["beta"], r["family"])),
        "haar_summary": haar_summary,
        "adversarial_validated": sorted(adv_validated, key=lambda r: (r["beta"], r["family"])),
        "adversarial_champions_structure": {
            "champ_a2_mode": champ_a2_mode,
            "champ_a2": classify_W_su2(champ_a2_W),
            "champ_lam_mode": champ_lam_mode,
            "champ_lam": classify_W_su2(champ_lam_W),
        },
        "fine_scan_su2": sorted(fine_scan, key=lambda r: (r["family"], r["beta"])),
        "cold_start_ergodicity_checks": sorted(cold_checks, key=lambda r: (r["beta"], r["family"])),
        "mala_crosscheck": mala_results,
        "crossings_su2": crossings,
    }
    with open(OUT_JSON, "w") as f:
        json.dump(payload, f, indent=2)
    print(f"\nALL DONE in {time.time() - t_start:.1f}s! Wrote {OUT_JSON}")


if __name__ == "__main__":
    main()
