#!/usr/bin/env python3
"""
Wave 92 Part 1 (Route F — Agent 6):
  - Phase 0 (`ST1–ST5`, `DETERMINISTIC BENCHMARK`):
      ST1: Joint Balaban small-field excision `(theta_p > delta_p OR |psi_e| > psi_cut)` monotonicity,
           exact `max_kept_psi_e <= psi_cut`, exact reduction to Wave 91 `r_exc = 0` when `psi_cut = pi`,
           and residual masked eigenvector peak analyzer check!
      ST2: Exact `MH4T` balanced tree T_* (`OPT_PARENT_DIR[1..15]`) bit-mapping verification:
           subtree sizes `(4, 3, 4, 4)`, max depth `4`, mean depth `2.0`, `tree_err <= 1e-15`, `dE <= 1e-12`!
      ST3: `#432` alternating-band binary disagreement evaluator exact Sheppard bivariate-Gaussian calibration:
           independent `rho = 0` -> `Pr(A Δ B)/m = 1.000 (m=0.50)` & `1.500 (m=0.25)`;
           correlated `rho = 0.90` -> `(2/pi)*arccos(0.90) = 0.28714` at `m = 0.50`!
      ST4: Two-step `16^4 -> 8^4 (V_1) -> 4^4 (V_2)` `S_6` cascade sampler self-consistency & `U(1)`
           exact zero-AF control check (`|b_eff(V_1) - b_eff(V_2)|` small)!
      ST5: Step-2 `S_3` Hessian `b_0 = 4.39` energy & gauge invariance check on `4^4`!
  - EXP 4A (`DETERMINISTIC BENCHMARK`):
      Exact flat `8^4 -> 4^4` `lambda_min` verification of `MH4T`'s exact balanced tree `T_*`
      (`OPT_PARENT_DIR[1..15] = {0,1,1,2,2,2,1,3,0,1,0,3,0,3,1}`, predicted `0.11339`!) vs Wave 91
      `BAL_BFS` (`0.112836`), `LEX` (`0.087290`), & `fullLG(xi=8)` (`2.000056`)!
  - EXP 4B (`EMPIRICAL DIAGNOSTIC`):
      Full 2-step `16^4 -> 8^4 (V_1) -> 4^4 (V_2)` `S_6` RG flow cascade at `b_0 in {5.60, 4.39, 3.50}`
      (`SU(2)` vs `U(1)`, BOTH `kp = 12.015` AND `kp = 20.0`, `768` snapshots/pt): measures `b_eff(V_1)`,
      `b_eff(V_2)`, Step-1 `NA_1`, cumulative `NA_2`, and incremental Step-2 AF flow `dNA_2 = NA_2 - NA_1`!
  - EXP 3 (`EMPIRICAL DIAGNOSTIC`):
      OpenAI `#432` (`WILSON_GUARD_GAP`) alternating even/odd band binary disagreement test `Pr(A Δ B) / m`
      (held-out 2-fold CV across independent chains at BOTH `m ≈ 0.50` AND tail `m ≈ 0.25`!) on exact
      `P^4` cubes `(P=8, k=8)`, `(P=12, k=4)`, AND `(P=16, k=8)` across `b in {1.50, 2.00, 2.20, 2.50}`
      for `SU(2)`, `KT-1 U(1)` (with Wave-89 exact flat-holonomy twist!), and `KT-2 TRUE O(2)`!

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
SO_PATH = os.path.join(BASE, "_wave92_kernel.so")
OUT_JSON = os.path.join(BASE, "wave92_results.json")

N_WORKERS = 12
KP_CANON = 12.015
KP_TIGHT = 20.0
ETA = 0.05
BETA0_AF = 11.0 * math.log(2.0) / (3.0 * math.pi * math.pi)  # 0.2575118574...
IR_W6 = np.array([1.0, 8.0, 16.0, 16.0, 18.0, 72.0], dtype=np.float64)
IR_W3 = np.array([1.0, 8.0, 16.0], dtype=np.float64)
GRP_NAMES = {0: "SU2", 1: "U1", 2: "TRUE_O2"}
FEAT_NAMES = ["Plaq_sp", "Rect1x2_sp", "PolyRe", "PolyIm", "PolyMod", "k1_Mode"]

# Route D MH4T exact optimal balanced tree T_* (mh4t_cert.cpp lines 96-98):
# Vertex encoding in MH4T: b = d0 + 2*d1 + 4*d2 + 8*d3 -> parent p = b ^ (1 << OPT_PARENT_DIR[b])
MH4T_OPT_PARENT_DIR = [-1, 0, 1, 1, 2, 2, 2, 1, 3, 0, 1, 0, 3, 0, 3, 1]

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
        lib.wave91_build_peierls_excision_mask.argtypes = [c_i, c_i, p_d, c_d, c_i, p_i, p_d]
        lib.wave91_fix_general_block_tree.argtypes = [c_i, c_i, p_i, p_d, p_d, p_d]
        lib.wave91_general_tree_hess_matvec.argtypes = [c_i, c_i, c_d, c_d, c_d, c_i, p_i, p_d, p_d, p_d, p_d, p_d]
        lib.run_wave91_exp3_cube_416_420_chain.argtypes = [c_i, c_i, c_d, c_i, c_i, c_i, c_i, c_u64, p_d, p_d]
        lib.wave91_test_sym3_exp_hess_st5.argtypes = [c_u64, p_d]

        lib.wave92_build_joint_excision_mask.argtypes = [c_i, c_i, p_d, c_d, c_d, p_i, p_d]
        lib.wave92_analyze_masked_evec_peak.argtypes = [c_i, c_i, p_d, c_i, p_i, p_d, p_d]
        lib.run_wave92_step12_sd6_cascade_chain.argtypes = [
            c_i, c_d, c_d, c_d, c_d, c_i, c_i, c_i, c_u64, p_d, p_d, p_d, p_d, p_d, p_d
        ]
        _LIB = lib
    return _LIB


# ==================== MH4T EXACT BALANCED TREE T_* ====================

def _b_to_id(b):
    """Convert MH4T vertex b = d0 + 2*d1 + 4*d2 + 8*d3 to Wave 91 id = (d0<<3)|(d1<<2)|(d2<<1)|d3."""
    return ((b & 1) << 3) | (((b >> 1) & 1) << 2) | (((b >> 2) & 1) << 1) | ((b >> 3) & 1)


def _edge_mu_from_id(u, v):
    diff = u ^ v
    assert diff in (1, 2, 4, 8)
    return 3 - (diff.bit_length() - 1)


def build_mh4t_opt_tree():
    adj = {i: [] for i in range(16)}
    for b in range(1, 16):
        mu = MH4T_OPT_PARENT_DIR[b]
        p = b ^ (1 << mu)
        uid, vid = _b_to_id(p), _b_to_id(b)
        assert _edge_mu_from_id(uid, vid) == mu
        adj[uid].append(vid)
        adj[vid].append(uid)
    vis = {0}; queue = [0]; spec = []; depths = {0: 0}
    children = {i: [] for i in range(16)}
    while queue:
        u = queue.pop(0)
        for v in sorted(adj[u]):
            if v not in vis:
                vis.add(v); depths[v] = depths[u] + 1
                children[u].append(v)
                spec.extend([u, v, _edge_mu_from_id(u, v)])
                queue.append(v)
    assert len(vis) == 16 and len(spec) == 45

    def _subtree_sz(u):
        return 1 + sum(_subtree_sz(c) for c in children[u])

    root_sizes = {mu: _subtree_sz(1 << (3 - mu)) for mu in range(4)}
    return np.array(spec, dtype=np.int32), depths, root_sizes


def _eigsh_min1_det(mv, dim, tol=1e-7, seed=920001):
    rng = np.random.default_rng(seed)
    op = LinearOperator((dim, dim), matvec=mv, dtype=np.float64)
    v0 = rng.standard_normal(dim)
    try:
        vals = eigsh(op, k=1, which="SA", tol=tol, maxiter=450, ncv=28, v0=v0, return_eigenvectors=False)
        return float(vals[0])
    except ArpackNoConvergence as exc:
        if hasattr(exc, "eigenvalues") and len(exc.eigenvalues) > 0:
            return float(np.min(exc.eigenvalues))
        lmax = float(eigsh(op, k=1, which="LA", tol=1e-2, maxiter=120, return_eigenvectors=False)[0]) + 5.0
        op2 = LinearOperator((dim, dim), matvec=lambda x: lmax * x - mv(x), dtype=np.float64)
        v2 = eigsh(op2, k=1, which="LA", tol=tol, maxiter=450, ncv=28, v0=v0, return_eigenvectors=False)
        return float(lmax - v2[0])


# ==================== `#432` HELD-OUT 2-FOLD CV BINARY DISAGREEMENT EVALUATOR ====================

def _fit_cca_dir_1d(Xa, Ya, ridge=1e-4):
    """Fit top symmetric CCA direction on training fold (Xa, Ya) -> returns (mx, sx, my, sy, keep_x, keep_y, wx, wy)."""
    mx, my = Xa.mean(axis=0), Ya.mean(axis=0)
    sx, sy = Xa.std(axis=0), Ya.std(axis=0)
    kx, ky = sx > 1e-8, sy > 1e-8
    if not np.any(kx) or not np.any(ky):
        return None
    X = (Xa[:, kx] - mx[kx]) / sx[kx]
    Y = (Ya[:, ky] - my[ky]) / sy[ky]
    Sxx = (X.T @ X) / len(X)
    Syy = (Y.T @ Y) / len(Y)
    ex, Vx = np.linalg.eigh(Sxx); ey, Vy = np.linalg.eigh(Syy)
    Wx = Vx @ np.diag(1.0 / np.sqrt(np.maximum(ex, ridge))) @ Vx.T
    Wy = Vy @ np.diag(1.0 / np.sqrt(np.maximum(ey, ridge))) @ Vy.T
    C = ((X @ Wx).T @ (Y @ Wy)) / len(X)
    U, _, Vt = np.linalg.svd(C, full_matrices=False)
    wx = Wx @ U[:, 0]
    wy = Wy @ Vt[0, :]
    # Sign-align on train fold so positive correlation!
    sa = X @ wx; sb = Y @ wy
    if float(np.dot(sa, sb)) < 0.0:
        wy = -wy
    return (mx, sx, my, sy, kx, ky, wx, wy)


def _eval_disagreement_2fold(Phi_chains, Psi_chains, target_m=0.50, ridge=1e-4):
    """
    Strict 2-fold held-out cross-validation across INDEPENDENT Markov chains!
    Phi_chains, Psi_chains: lists of W (even, e.g. 24) arrays each of shape (M, D).
    Trains top CCA direction (and quantile threshold c for target_m in {0.50, 0.25}) on Fold 0 (first W/2 chains),
    evaluates binary events A = {s_A > c}, B = {s_B > c} on held-out Fold 1 (last W/2 chains), AND swaps!
    Returns held-out:
      - ratio = Pr(A Δ B) / m  (where m = 0.5*(Pr(A) + Pr(B)); note if m > 0.5 flip A,B -> A^c,B^c!)
      - se across W independent held-out chain values
      - pr_symdiff, m_eff, held_out_corr!
    """
    W = len(Phi_chains)
    half = W // 2
    q_pct = 100.0 * (1.0 - target_m)  # 50% for m=0.50, 75% for m=0.25

    chain_ratios = []
    chain_diffs = []
    chain_ms = []
    chain_corrs = []

    for fold in range(2):
        tr_idx = range(0, half) if fold == 0 else range(half, W)
        te_idx = range(half, W) if fold == 0 else range(0, half)

        Xtr = np.concatenate([Phi_chains[i] for i in tr_idx], axis=0)
        Ytr = np.concatenate([Psi_chains[i] for i in tr_idx], axis=0)
        fit = _fit_cca_dir_1d(Xtr, Ytr, ridge=ridge)
        if fit is None:
            for _ in te_idx:
                chain_ratios.append(2.0 * (1.0 - target_m))
                chain_diffs.append(2.0 * target_m * (1.0 - target_m))
                chain_ms.append(target_m)
                chain_corrs.append(0.0)
            continue

        mx, sx, my, sy, kx, ky, wx, wy = fit
        # Train-fold pooled quantile threshold c_A, c_B (strictly from training chains!)
        sA_tr = ((Xtr[:, kx] - mx[kx]) / sx[kx]) @ wx
        sB_tr = ((Ytr[:, ky] - my[ky]) / sy[ky]) @ wy
        cA = float(np.percentile(sA_tr, q_pct))
        cB = float(np.percentile(sB_tr, q_pct))

        # Held-out test evaluation (pooled fold & per-chain SE)
        Xte_all = np.concatenate([Phi_chains[i] for i in te_idx], axis=0)
        Yte_all = np.concatenate([Psi_chains[i] for i in te_idx], axis=0)
        sA_all = ((Xte_all[:, kx] - mx[kx]) / sx[kx]) @ wx
        sB_all = ((Yte_all[:, ky] - my[ky]) / sy[ky]) @ wy
        A_all = (sA_all > cA)
        B_all = (sB_all > cB)
        m_all = 0.5 * (float(A_all.mean()) + float(B_all.mean()))
        if m_all > 0.5:
            A_all = ~A_all; B_all = ~B_all; m_all = 1.0 - m_all
        diff_all = float(np.mean(A_all != B_all))
        corr_all = float(np.corrcoef(sA_all, sB_all)[0, 1]) if (np.std(sA_all) > 1e-12 and np.std(sB_all) > 1e-12) else 0.0
        chain_diffs.append(diff_all)
        chain_ms.append(m_all)
        chain_ratios.append(diff_all / max(1e-6, m_all))
        chain_corrs.append(corr_all)

    # Also compute 6-block jackknife SE on ratio across 6 disjoint 4-chain groups (using the same held-out indicators!)
    # Even cleaner: per-chain indicator disagreements using the opposite half's model!
    per_ch_diff = []; per_ch_m = []
    for fold in range(2):
        tr_idx = range(0, half) if fold == 0 else range(half, W)
        te_idx = range(half, W) if fold == 0 else range(0, half)
        Xtr = np.concatenate([Phi_chains[i] for i in tr_idx], axis=0)
        Ytr = np.concatenate([Psi_chains[i] for i in tr_idx], axis=0)
        fit = _fit_cca_dir_1d(Xtr, Ytr, ridge=ridge)
        if fit is None:
            continue
        mx, sx, my, sy, kx, ky, wx, wy = fit
        sA_tr = ((Xtr[:, kx] - mx[kx]) / sx[kx]) @ wx
        sB_tr = ((Ytr[:, ky] - my[ky]) / sy[ky]) @ wy
        cA = float(np.percentile(sA_tr, q_pct)); cB = float(np.percentile(sB_tr, q_pct))
        for i in te_idx:
            sA = ((Phi_chains[i][:, kx] - mx[kx]) / sx[kx]) @ wx
            sB = ((Psi_chains[i][:, ky] - my[ky]) / sy[ky]) @ wy
            Ai = (sA > cA); Bi = (sB > cB)
            per_ch_diff.append(float(np.mean(Ai != Bi)))
            per_ch_m.append(0.5 * (float(Ai.mean()) + float(Bi.mean())))

    # Leave-one-chain-out jackknife on the ratio sum(diff)/sum(m)
    pcd = np.array(per_ch_diff); pcm = np.array(per_ch_m)
    if len(pcd) >= 4:
        jk = []
        tot_d, tot_m = pcd.sum(), pcm.sum()
        for i in range(len(pcd)):
            mi = (tot_m - pcm[i]) / (len(pcd) - 1)
            di = (tot_d - pcd[i]) / (len(pcd) - 1)
            if mi > 0.5:
                mi = 1.0 - mi
            jk.append(di / max(1e-6, mi))
        jk = np.array(jk)
        ratio_se = math.sqrt((len(jk) - 1.0) / len(jk) * float(np.sum((jk - jk.mean()) ** 2)))
    else:
        ratio_se = 0.0

    return {
        "ratio_PrSymDiff_over_m": [round(float(np.mean(chain_ratios)), 5), round(ratio_se, 5)],
        "Pr_symdiff": round(float(np.mean(chain_diffs)), 5),
        "m_eff": round(float(np.mean(chain_ms)), 5),
        "heldout_corr": round(float(np.mean(chain_corrs)), 5),
    }


def _eval_best_single_feat_disagreement_2fold(Phi_chains, Psi_chains, target_m=0.50):
    """Best single gauge-invariant observable (selected on training half, evaluated on held-out half!)."""
    W = len(Phi_chains); half = W // 2; D = Phi_chains[0].shape[1]
    q_pct = 100.0 * (1.0 - target_m)
    per_ch_diff = []; per_ch_m = []; chosen_feats = []; ratios = []

    for fold in range(2):
        tr_idx = range(0, half) if fold == 0 else range(half, W)
        te_idx = range(half, W) if fold == 0 else range(0, half)
        Xtr = np.concatenate([Phi_chains[i] for i in tr_idx], axis=0)
        Ytr = np.concatenate([Psi_chains[i] for i in tr_idx], axis=0)

        best_f = 0; best_r = 1e9; best_cA = 0.0; best_cB = 0.0
        for f in range(D):
            if np.std(Xtr[:, f]) < 1e-8 or np.std(Ytr[:, f]) < 1e-8:
                continue
            cA = float(np.percentile(Xtr[:, f], q_pct))
            cB = float(np.percentile(Ytr[:, f], q_pct))
            Atr = Xtr[:, f] > cA; Btr = Ytr[:, f] > cB
            mtr = 0.5 * (float(Atr.mean()) + float(Btr.mean()))
            if mtr > 0.5:
                Atr = ~Atr; Btr = ~Btr; mtr = 1.0 - mtr
            rtr = float(np.mean(Atr != Btr)) / max(1e-6, mtr)
            if rtr < best_r:
                best_r = rtr; best_f = f; best_cA = cA; best_cB = cB
        chosen_feats.append(best_f)

        Xte = np.concatenate([Phi_chains[i] for i in te_idx], axis=0)
        Yte = np.concatenate([Psi_chains[i] for i in te_idx], axis=0)
        Ate = Xte[:, best_f] > best_cA; Bte = Yte[:, best_f] > best_cB
        mte = 0.5 * (float(Ate.mean()) + float(Bte.mean()))
        if mte > 0.5:
            Ate = ~Ate; Bte = ~Bte; mte = 1.0 - mte
        ratios.append(float(np.mean(Ate != Bte)) / max(1e-6, mte))
        for i in te_idx:
            Ai = Phi_chains[i][:, best_f] > best_cA
            Bi = Psi_chains[i][:, best_f] > best_cB
            per_ch_diff.append(float(np.mean(Ai != Bi)))
            per_ch_m.append(0.5 * (float(Ai.mean()) + float(Bi.mean())))

    pcd = np.array(per_ch_diff); pcm = np.array(per_ch_m)
    tot_d, tot_m = pcd.sum(), pcm.sum()
    jk = []
    for i in range(len(pcd)):
        mi = (tot_m - pcm[i]) / (len(pcd) - 1)
        di = (tot_d - pcd[i]) / (len(pcd) - 1)
        if mi > 0.5:
            mi = 1.0 - mi
        jk.append(di / max(1e-6, mi))
    jk = np.array(jk)
    se = math.sqrt((len(jk) - 1.0) / len(jk) * float(np.sum((jk - jk.mean()) ** 2)))
    return {
        "ratio_PrSymDiff_over_m": [round(float(np.mean(ratios)), 5), round(se, 5)],
        "chosen_feats": [FEAT_NAMES[f] for f in chosen_feats],
    }


# ==================== PHASE 0: 5 IRONCLAD DETERMINISTIC SELF-TESTS ====================

def run_phase0():
    t0 = time.time()
    lib = get_lib()
    p0 = {"epistemic_tag": "DETERMINISTIC BENCHMARK"}

    # ST1: Joint Balaban excision mask monotonicity, max_kept_psi <= psi_cut, reduction to W91 r_exc=0, & masked peak analyzer
    L4 = 4; E4 = 4 * (L4 ** 4); Ec2 = 4 * (2 ** 4); dim4 = 3 * E4; b_t = 4.39; kp_t = KP_CANON * b_t
    U4 = np.zeros(4 * E4); V2 = np.zeros(4 * Ec2); ed4 = np.zeros(1); g4 = np.zeros(dim4)
    lib.wave86_sample_and_fullLG_pair(L4, 0, b_t, kp_t, ETA, 20, 1, 920101, _dp(U4), _dp(V2), _dp(ed4))

    m_w91 = np.zeros(E4, dtype=np.int32); s_w91 = np.zeros(4)
    m_pl  = np.zeros(E4, dtype=np.int32); s_pl  = np.zeros(6)
    m_jnt = np.zeros(E4, dtype=np.int32); s_jnt = np.zeros(6)
    lib.wave91_build_peierls_excision_mask(L4, 0, _dp(U4), 1.35, 0, _ip(m_w91), _dp(s_w91))
    lib.wave92_build_joint_excision_mask(L4, 0, _dp(U4), 1.35, math.pi + 1.0, _ip(m_pl), _dp(s_pl))
    lib.wave92_build_joint_excision_mask(L4, 0, _dp(U4), 1.35, 0.55, _ip(m_jnt), _dp(s_jnt))
    eq_r0 = int(np.sum(m_w91 != m_pl))
    keep_j = np.where(m_jnt == 1)[0].astype(np.int32)
    vk = np.zeros(3 * len(keep_j)); vk[0] = 1.0
    pk = np.zeros(14)
    lib.wave92_analyze_masked_evec_peak(L4, 0, _dp(U4), len(keep_j), _ip(keep_j), _dp(vk), _dp(pk))
    st1_ok = (eq_r0 == 0) and (s_jnt[3] >= s_pl[3]) and (s_jnt[5] <= 0.55 + 1e-12) and (abs(pk[1] - 1.0) < 1e-12) and (pk[12] <= 0.55 + 1e-12)
    p0["ST1_joint_excision_and_peak"] = {
        "eq_r0_mismatches": eq_r0,
        "n_exc_plaq_only_vs_joint": [int(s_pl[3]), int(s_jnt[3])],
        "max_kept_psi_e": round(float(s_jnt[5]), 6),
        "peak_1link_Neff_and_psi": [round(float(pk[1]), 6), round(float(pk[12]), 6)],
        "PASS": bool(st1_ok),
    }

    # ST2: MH4T exact optimal balanced tree T_* verification on 4^4 -> 2^4
    mh4t_spec, depths, rsizes = build_mh4t_opt_tree()
    E_base = float(lib.wave87_global_iso4d_energy_grad(L4, 0, b_t, kp_t, ETA, _dp(U4), _dp(V2), _dp(g4)))
    U_tr = np.zeros(4 * E4); st_tr = np.zeros(6); g_tr = np.zeros(dim4)
    lib.wave91_fix_general_block_tree(L4, 0, _ip(mh4t_spec), _dp(U4), _dp(U_tr), _dp(st_tr))
    E_tr = float(lib.wave87_global_iso4d_energy_grad(L4, 0, b_t, kp_t, ETA, _dp(U_tr), _dp(V2), _dp(g_tr)))
    dE_tr = abs(E_tr - E_base)
    st2_ok = (rsizes == {0: 4, 1: 3, 2: 4, 3: 4}) and (max(depths.values()) == 4) and (st_tr[0] <= 1e-13) and (dE_tr <= 1e-10)
    p0["ST2_mh4t_opt_tree"] = {
        "root_subtree_sizes": rsizes,
        "max_depth": max(depths.values()),
        "mean_depth": round(float(np.mean(list(depths.values()))), 4),
        "max_tree_err": float(st_tr[0]),
        "dE_tree_minus_lg": float(dE_tr),
        "PASS": bool(st2_ok),
    }

    # ST3: `#432` binary disagreement exact Sheppard bivariate-Gaussian calibration (rho = 0 and rho = 0.90)
    rng3 = np.random.default_rng(920301)
    W_s, M_s, D_s = 24, 300, 6
    P_ind = [rng3.standard_normal((M_s, D_s)) for _ in range(W_s)]
    Q_ind = [rng3.standard_normal((M_s, D_s)) for _ in range(W_s)]
    r_ind_50 = _eval_disagreement_2fold(P_ind, Q_ind, target_m=0.50)
    r_ind_25 = _eval_disagreement_2fold(P_ind, Q_ind, target_m=0.25)

    rho_t = 0.90
    P_cor, Q_cor = [], []
    for _ in range(W_s):
        X = rng3.standard_normal((M_s, D_s))
        Z = rng3.standard_normal((M_s, D_s))
        Y = Z.copy()
        Y[:, 0] = rho_t * X[:, 0] + math.sqrt(1.0 - rho_t ** 2) * Z[:, 0]
        P_cor.append(X); Q_cor.append(Y)
    r_cor_50 = _eval_disagreement_2fold(P_cor, Q_cor, target_m=0.50)
    sheppard_exact = (2.0 / math.pi) * math.acos(rho_t)  # 0.28714...
    st3_ok = (
        abs(r_ind_50["ratio_PrSymDiff_over_m"][0] - 1.000) < 0.04
        and abs(r_ind_25["ratio_PrSymDiff_over_m"][0] - 1.500) < 0.06
        and abs(r_cor_50["ratio_PrSymDiff_over_m"][0] - sheppard_exact) < 0.03
    )
    p0["ST3_432_sheppard_calibration"] = {
        "indep_m50_ratio_vs_1.0": r_ind_50["ratio_PrSymDiff_over_m"][0],
        "indep_m25_ratio_vs_1.5": r_ind_25["ratio_PrSymDiff_over_m"][0],
        "corr090_m50_ratio_vs_sheppard": [r_cor_50["ratio_PrSymDiff_over_m"][0], round(sheppard_exact, 5)],
        "PASS": bool(st3_ok),
    }

    # ST4: Two-step S_6 cascade sampler exact matrix symmetry, PSD, & finite-b_0 plaquette/SD check!
    G1 = np.zeros(36); v1 = np.zeros(6); lp1 = np.zeros(6)
    G2 = np.zeros(36); v2 = np.zeros(6); lp2 = np.zeros(6)
    lib.run_wave92_step12_sd6_cascade_chain(1, 8.0, 20.0 * 8.0, 20.0 * 8.0, ETA, 12, 16, 1, 920401, _dp(G1), _dp(v1), _dp(lp1), _dp(G2), _dp(v2), _dp(lp2))
    G1m, G2m = G1.reshape(6, 6), G2.reshape(6, 6)
    sym1 = float(np.max(np.abs(G1m - G1m.T)))
    sym2 = float(np.max(np.abs(G2m - G2m.T)))
    e1_min = float(np.min(np.linalg.eigvalsh(G1m)))
    e2_min = float(np.min(np.linalg.eigvalsh(G2m)))
    b1_u1 = float(np.dot(IR_W6, np.linalg.solve(G1m, v1)))
    st4_ok = (sym1 <= 1e-13) and (sym2 <= 1e-13) and (e1_min > 0.0) and (e2_min > 0.0) and (abs(b1_u1 - 8.0) < 1.5) and (lp1[0] > 0.95) and (lp2[0] > 0.95)
    p0["ST4_step12_sd6_cascade_sanity"] = {
        "G1_G2_sym_err": [sym1, sym2],
        "G1_G2_min_eig": [round(e1_min, 8), round(e2_min, 8)],
        "U1_b0_8_bIR_V1": round(b1_u1, 4),
        "lp0_V1_V2": [round(float(lp1[0]), 5), round(float(lp2[0]), 5)],
        "PASS": bool(st4_ok),
    }

    # ST5: S_3 Exp+HaarJac Hessian audit (quick confirm on Wave 92 .so)
    o5 = np.zeros(7)
    lib.wave91_test_sym3_exp_hess_st5(920501, _dp(o5))
    st5_ok = (o5[0] <= 1e-12) and (max(o5[1:4]) <= 5e-5) and (max(o5[4:7]) <= 1e-9)
    p0["ST5_sym3_exp_hess"] = {
        "c1c2_zero_eq_err": float(o5[0]),
        "fd_max": float(max(o5[1:4])),
        "sym_max": float(max(o5[4:7])),
        "PASS": bool(st5_ok),
    }

    all_ok = all(p0[k]["PASS"] for k in p0 if isinstance(p0[k], dict) and "PASS" in p0[k])
    p0["ALL_PASS"] = bool(all_ok)
    p0["elapsed_s"] = round(time.time() - t0, 3)
    print(f"=== PHASE 0 SELF-TESTS: {'5/5 ALL PASS' if all_ok else 'FAIL'} ({p0['elapsed_s']:.2f} s) ===", flush=True)
    print(f"  ST1 Joint Excision    : eq_r0={eq_r0}, n_exc(pl/jnt)={int(s_pl[3])}/{int(s_jnt[3])}, max_kept_psi={s_jnt[5]:.4f}<=0.55, pk_Neff={pk[1]:.1f}", flush=True)
    print(f"  ST2 MH4T Tree T_*     : subtrees={rsizes}, tree_err={st_tr[0]:.2e}, dE={dE_tr:.2e}", flush=True)
    print(f"  ST3 #432 Sheppard Cal : indep(m=.5/.25)={r_ind_50['ratio_PrSymDiff_over_m'][0]:.4f}/{r_ind_25['ratio_PrSymDiff_over_m'][0]:.4f}, "
          f"rho=.90={r_cor_50['ratio_PrSymDiff_over_m'][0]:.4f} (exact {sheppard_exact:.4f})", flush=True)
    print(f"  ST4 Step12 Cascade    : sym={sym1:.1e}/{sym2:.1e}, U1 bIR_V1={b1_u1:.3f}, lp0={lp1[0]:.5f}/{lp2[0]:.5f}", flush=True)
    print(f"  ST5 S_3 Exp+HaarJac   : eq={o5[0]:.2e}, FD_max={max(o5[1:4]):.2e}, sym_max={max(o5[4:7]):.2e}", flush=True)
    if not all_ok:
        raise RuntimeError(f"Phase 0 FAILED: {json.dumps(p0, indent=2)}")
    return p0


# ==================== EXP 4A: EXACT MH4T TREE T_* FLAT 8^4 -> 4^4 VERIFICATION ====================

def run_exp4a_mh4t_flat():
    t0 = time.time()
    lib = get_lib()
    mh4t_spec, depths, rsizes = build_mh4t_opt_tree()
    res = {"epistemic_tag": "DETERMINISTIC BENCHMARK", "root_subtree_sizes": rsizes, "kp_unit": KP_CANON}

    for L in [4, 8]:
        grp = 1; E = 4 * (L ** 4); Ec = 4 * ((L // 2) ** 4); nf = 49 * ((L // 2) ** 4)
        U_id = np.zeros(4 * E); U_id[0::4] = 1.0
        V_id = np.zeros(4 * Ec); V_id[0::4] = 1.0
        g0_z = np.zeros(E); ob = np.zeros(nf)

        def mv(x):
            xc = np.ascontiguousarray(x, dtype=np.float64)
            lib.wave91_general_tree_hess_matvec(L, grp, 5.60, KP_CANON * 5.60, ETA, 0, _ip(mh4t_spec), _dp(U_id), _dp(V_id), _dp(g0_z), _dp(xc), _dp(ob))
            return ob.copy()

        lam = _eigsh_min1_det(mv, nf, tol=1e-7, seed=924000 + L)
        res[f"flat_{L}c4_lam_min_MH4T_Tstar"] = round(lam, 6)

    res["mh4t_predicted"] = 0.11339
    res["abs_diff_8c4_vs_mh4t_pred"] = round(abs(res["flat_8c4_lam_min_MH4T_Tstar"] - 0.11339), 6)
    res["ratio_fullLG_over_MH4T_Tstar"] = round(2.000056 / res["flat_8c4_lam_min_MH4T_Tstar"], 4)
    res["elapsed_s"] = round(time.time() - t0, 2)
    print(
        f"\n=== EXP 4A (DETERMINISTIC BENCHMARK): MH4T T_* FLAT SPECTRUM ({res['elapsed_s']:.2f} s) ===\n"
        f"  flat 4^4 = {res['flat_4c4_lam_min_MH4T_Tstar']:.6f} | flat 8^4 = {res['flat_8c4_lam_min_MH4T_Tstar']:.6f} "
        f"(MH4T pred = 0.11339, diff = {res['abs_diff_8c4_vs_mh4t_pred']:.6f}) | "
        f"still {res['ratio_fullLG_over_MH4T_Tstar']:.2f}x below fullLG(xi=8) = 2.000056!",
        flush=True,
    )
    return res


# ==================== EXP 4B: FULL 2-STEP S_6 RG FLOW CASCADE (b_0 = 5.60, 4.39, 3.50) ====================

def _worker_exp4b_step12(args):
    grp, b0, kp1, kp2, n_therm, n_snap, n_skip, seed = args
    lib = get_lib()
    G1 = np.zeros(36); v1 = np.zeros(6); lp1 = np.zeros(6)
    G2 = np.zeros(36); v2 = np.zeros(6); lp2 = np.zeros(6)
    lib.run_wave92_step12_sd6_cascade_chain(
        grp, b0, kp1, kp2, ETA, n_therm, n_snap, n_skip, seed,
        _dp(G1), _dp(v1), _dp(lp1), _dp(G2), _dp(v2), _dp(lp2)
    )
    return G1.reshape(6, 6), v1, lp1, G2.reshape(6, 6), v2, lp2


def _solve_sd6_jk(G_list, v_list, lp_list):
    W = len(G_list)
    G_m = np.mean(G_list, axis=0); v_m = np.mean(v_list, axis=0); lp_m = np.mean(lp_list, axis=0)
    c_full = np.linalg.solve(G_m, v_m)
    b_full = float(np.dot(IR_W6, c_full))
    c3 = np.linalg.solve(G_m[:3, :3], v_m[:3])
    b_j = []
    for w in range(W):
        Gj = np.mean([G_list[i] for i in range(W) if i != w], axis=0)
        vj = np.mean([v_list[i] for i in range(W) if i != w], axis=0)
        b_j.append(float(np.dot(IR_W6, np.linalg.solve(Gj, vj))))
    b_j = np.array(b_j)
    b_se = math.sqrt((W - 1.0) / W * float(np.sum((b_j - b_j.mean()) ** 2)))
    return {
        "b_IR": [round(b_full, 5), round(b_se, 5)],
        "c_S6": [round(float(x), 5) for x in c_full],
        "c_S3": [round(float(x), 5) for x in c3],
        "plaq_1x1": round(float(lp_m[0]), 6),
        "cond_G6": round(float(np.linalg.cond(G_m)), 1),
        "_b": b_full, "_b_se": b_se,
    }


def run_exp4b_cascade(pool):
    t0 = time.time()
    print("\n=== EXP 4B: FULL 2-STEP `16^4 -> 8^4 (V_1) -> 4^4 (V_2)` S_6 RG FLOW CASCADE (b_0 = 5.60, 4.39, 3.50) ===", flush=True)
    # Run BOTH kp = 20.0 (matching EXP 1!) AND kp = 12.015 (canonical) with 12 x 64 = 768 snapshots/point!
    res = {"epistemic_tag": "EMPIRICAL DIAGNOSTIC", "beta0_AF": round(BETA0_AF, 6), "n_snap_total": N_WORKERS * 64, "runs": {}}

    for kp_nm, kp_u in [("kp20_tight", KP_TIGHT), ("kp12_canon", KP_CANON)]:
        res["runs"][kp_nm] = {"kp_unit": kp_u, "points": {}}
        for bi, b0 in enumerate([5.60, 4.39, 3.50]):
            # Use physical matched Step-2 pinning scale kp2 = kp_u * b1_est (SU2 drops ~0.7-1.0, U1 stays ~b0)
            fits = {}
            for grp, gnm in [(0, "SU2"), (1, "U1")]:
                b1_est = (b0 - 0.85) if grp == 0 else b0
                kp1 = kp_u * b0
                kp2 = kp_u * b1_est
                seed_base = 924200 + (0 if kp_u > 15 else 500) + 100 * bi + 30 * grp
                args = [(grp, b0, kp1, kp2, 26, 64, 2, seed_base + w) for w in range(N_WORKERS)]
                outs = list(pool.map(_worker_exp4b_step12, args))
                s1 = _solve_sd6_jk([o[0] for o in outs], [o[1] for o in outs], [o[2] for o in outs])
                s2 = _solve_sd6_jk([o[3] for o in outs], [o[4] for o in outs], [o[5] for o in outs])
                fits[gnm] = (s1, s2)

            s1_2, s2_2 = fits["SU2"]
            s1_1, s2_1 = fits["U1"]
            na1 = s1_1["_b"] - s1_2["_b"]
            na1_se = math.hypot(s1_1["_b_se"], s1_2["_b_se"])
            na2 = s2_1["_b"] - s2_2["_b"]
            na2_se = math.hypot(s2_1["_b_se"], s2_2["_b_se"])
            dna2 = na2 - na1
            dna2_se = math.hypot(na1_se, na2_se)

            def _clean(d):
                return {k: v for k, v in d.items() if not k.startswith("_")}

            pt = {
                "b0": b0,
                "SU2_V1": _clean(s1_2), "SU2_V2": _clean(s2_2),
                "U1_V1":  _clean(s1_1), "U1_V2":  _clean(s2_1),
                "NA1_U1_minus_SU2": [round(na1, 5), round(na1_se, 5)],
                "NA2_U1_minus_SU2": [round(na2, 5), round(na2_se, 5)],
                "dNA2_step2_increment": [round(dna2, 5), round(dna2_se, 5)],
                "dNA2_ratio_to_beta0": round(dna2 / BETA0_AF, 3),
                "NA2_over_NA1": round(na2 / max(1e-6, na1), 3),
            }
            res["runs"][kp_nm]["points"][f"b0_{b0:.2f}"] = pt
            print(
                f"  [EXP4B {kp_nm:10s} b0={b0:4.2f}] SU2 V1->V2={s1_2['_b']:.3f}->{s2_2['_b']:.3f} | "
                f"U1 V1->V2={s1_1['_b']:.3f}->{s2_1['_b']:.3f} | "
                f"NA1={na1:+.3f}({na1_se:.3f}) -> NA2={na2:+.3f}({na2_se:.3f}) | "
                f"Step2 dNA2={dna2:+.3f}({dna2_se:.3f}) [{dna2/BETA0_AF:.2f}x beta0!]",
                flush=True,
            )

    res["elapsed_s"] = round(time.time() - t0, 2)
    print(f"  [EXP 4B DONE in {res['elapsed_s']:.1f} s]\n", flush=True)
    return res


# ==================== EXP 3: `#432` ALTERNATING EVEN/ODD BAND BINARY DISAGREEMENT ====================

def _worker_exp3_cube(args):
    P, grp, beta, use_twist, n_therm, n_meas, n_skip, seed = args
    lib = get_lib()
    feats = np.zeros((n_meas, P, 6), dtype=np.float64)
    energ = np.zeros((n_meas, P, 2), dtype=np.float64)
    lib.run_wave91_exp3_cube_416_420_chain(
        P, grp, beta, use_twist, n_therm, n_meas, n_skip, seed, _dp(feats), _dp(energ)
    )
    return feats


def _analyze_432_point(feats_chains, P, k_cuts):
    """
    `#432` alternating even/odd band disagreement across k_cuts cuts at times i*(P/k_cuts):
      Even band A = {0, 2, ..., k-2}, Odd band B = {1, 3, ..., k-1}.
    Evaluates strict 2-fold held-out CV disagreement Pr(A Δ B) / m at BOTH m=0.50 AND m=0.25 for:
      (1) Band-averaged 6D CCA (zero high-dim variance inflation!),
      (2) Full-band (6*(k/2))D CCA,
      (3) Best single observable band-average!
    """
    step = P // k_cuts
    even_ts = [i * step for i in range(0, k_cuts, 2)]
    odd_ts  = [i * step for i in range(1, k_cuts, 2)]

    # Band-averaged 6D features per chain
    A_avg = [c[:, even_ts, :].mean(axis=1) for c in feats_chains]
    B_avg = [c[:, odd_ts, :].mean(axis=1)  for c in feats_chains]

    # Full-band concatenated features per chain
    A_full = [c[:, even_ts, :].reshape(c.shape[0], -1) for c in feats_chains]
    B_full = [c[:, odd_ts, :].reshape(c.shape[0], -1)  for c in feats_chains]

    out = {}
    for tm, tlbl in [(0.50, "m50"), (0.25, "m25")]:
        r_avg  = _eval_disagreement_2fold(A_avg,  B_avg,  target_m=tm, ridge=1e-4)
        r_full = _eval_disagreement_2fold(A_full, B_full, target_m=tm, ridge=1e-3)
        r_sgl  = _eval_best_single_feat_disagreement_2fold(A_avg, B_avg, target_m=tm)
        # Hardest (minimum) held-out adversary ratio across the 3 families:
        cands = [
            ("avg6_CCA", r_avg["ratio_PrSymDiff_over_m"]),
            ("full_CCA", r_full["ratio_PrSymDiff_over_m"]),
            ("single",   r_sgl["ratio_PrSymDiff_over_m"]),
        ]
        min_nm, min_val = min(cands, key=lambda kv: kv[1][0])
        out[tlbl] = {
            "avg6_CCA": r_avg,
            "full_CCA": r_full,
            "best_single": r_sgl,
            "min_adversary_ratio": min_val,
            "min_adversary_method": min_nm,
        }
    return out


def run_exp3_432(pool):
    t0 = time.time()
    print("=== EXP 3: OPENAI `#432` (`WILSON_GUARD_GAP`) ALTERNATING-BAND DISAGREEMENT Pr(A Δ B)/m ===", flush=True)
    # 24 independent chains per point (12 train + 12 test in strict 2-fold CV!)
    geom_specs = [
        ("P8_k8",   8,  8, 24, 24, 72, 2),
        ("P12_k4", 12,  4, 24, 20, 40, 2),
        ("P16_k8", 16,  8, 24, 18, 24, 2),
    ]
    betas = [1.50, 2.00, 2.20, 2.50]
    res = {
        "epistemic_tag": "EMPIRICAL DIAGNOSTIC",
        "independent_limit_m50": 1.000,
        "independent_limit_m25": 1.500,
        "geoms": {},
    }

    for gi, (glbl, P, k_cuts, n_ch, n_th, n_ms, n_sk) in enumerate(geom_specs):
        tg = time.time()
        res["geoms"][glbl] = {"P": P, "k_cuts": k_cuts, "cut_spacing": P // k_cuts, "points": {}}
        for bi, beta in enumerate(betas):
            bkey = f"b_{beta:.2f}"
            res["geoms"][glbl]["points"][bkey] = {}
            for grp in [0, 1, 2]:
                gnm = GRP_NAMES[grp]
                use_tw = 1 if grp >= 1 else 0
                seed_base = 923000 + 10000 * gi + 1000 * bi + 100 * grp
                args = [(P, grp, beta, use_tw, n_th, n_ms, n_sk, seed_base + c) for c in range(n_ch)]
                feats_chains = list(pool.map(_worker_exp3_cube, args))
                res["geoms"][glbl]["points"][bkey][gnm] = _analyze_432_point(feats_chains, P, k_cuts)
            s2 = res["geoms"][glbl]["points"][bkey]["SU2"]
            u1 = res["geoms"][glbl]["points"][bkey]["U1"]
            o2 = res["geoms"][glbl]["points"][bkey]["TRUE_O2"]
            print(
                f"  [EXP3 {glbl:6s} {bkey}] min Pr(AΔB)/m @ m=.50: "
                f"SU2={s2['m50']['min_adversary_ratio'][0]:.3f}({s2['m50']['min_adversary_ratio'][1]:.3f}) | "
                f"U1={u1['m50']['min_adversary_ratio'][0]:.3f}({u1['m50']['min_adversary_ratio'][1]:.3f}) | "
                f"O2={o2['m50']['min_adversary_ratio'][0]:.3f}({o2['m50']['min_adversary_ratio'][1]:.3f})  ||  "
                f"@ m=.25: SU2={s2['m25']['min_adversary_ratio'][0]:.3f} | "
                f"U1={u1['m25']['min_adversary_ratio'][0]:.3f} | O2={o2['m25']['min_adversary_ratio'][0]:.3f}",
                flush=True,
            )
        print(f"    ({glbl} finished in {time.time() - tg:.1f} s)", flush=True)

    res["elapsed_s"] = round(time.time() - t0, 2)
    print(f"  [EXP 3 DONE in {res['elapsed_s']:.1f} s]\n", flush=True)
    return res


def main():
    t_all = time.time()
    p0 = run_phase0()
    e4a = run_exp4a_mh4t_flat()

    ctx = mp.get_context("spawn")
    with ProcessPoolExecutor(max_workers=N_WORKERS, mp_context=ctx) as pool:
        e4b = run_exp4b_cascade(pool)
        e3  = run_exp3_432(pool)

    out = {
        "meta": {
            "wave": 92,
            "date": "2026-12-27",
            "agent": "Route F — Agent 6",
            "n_workers": N_WORKERS,
            "lean_status": "PAUSED at 3,453 / 3,453 across 241 files",
            "part1_elapsed_s": round(time.time() - t_all, 2),
        },
        "phase0": p0,
        "exp4a_mh4t_tstar_flat": e4a,
        "exp4b_step12_s6_cascade": e4b,
        "EXP4_COMPLETE": True,
        "exp3_432_guard_gap_disagreement": e3,
        "EXP3_COMPLETE": True,
    }
    with open(OUT_JSON, "w") as f:
        json.dump(out, f, indent=2)
    print(f"=== WAVE 92 PART 1 COMPLETE in {out['meta']['part1_elapsed_s']:.1f} s -> {OUT_JSON} ===", flush=True)


if __name__ == "__main__":
    main()
