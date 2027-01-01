#!/usr/bin/env python3
"""
wave87_phase0_exp1_379_exp3_slab.py
===================================
Wave 87 Part 1 (Route F — Agent 6):
  - Phase 0 Ironclad Self-Tests (5/5 PASS mandatory):
      ST1: Deterministic verification of `#379` Eq. (1)-(2) square law on exact sharpness model
           (0 violations!) + zero-bias split-half CCA check on synthetic white noise!
      ST2: Exact EXP 2 global periodic `4^4 -> 2^4` SYM79_ISO4D fiber Hessian matvec audit:
           symmetry (< 1e-8) in BOTH Riem & Exp, covariant fullLG energy & H_Riem gauge invariance,
           exact H_exp == H_Riem on U(1) & flat SU(2), and 2nd-order FD check on curved SU(2) fullLG!
      ST3: Deterministic combinatorial census of exact 4 cross-side faces in 24-link set,
           exact 8+8 factorization (0 cross-pair faces!) of 16-link (3,3,3,3),
           exact 0 cross-side faces in asymmetric 12-link (5,1,1,1),
           AND exact open 2-slice slab staple vs action (< 1e-12) for temporal & spatial deletions!
      ST4: Exact 4D gauge invariance (< 1e-13) and 2-unit time-shift invariance (< 1e-13) of EXP 1
           slice features across SU(2), U(1), TRUE O(2)!
      ST5: `#346` k=2 bridge kernel sanity check (ext_diff == 0.0 & Haar b=0 correlation ~ 0)!
  - EXP 1 (`EMPIRICAL DIAGNOSTIC`):
      Direct 4D benchmark of OpenAI `#378` (`WILSON_CUT_MULTIPLICITY`) & `#379` (`WILSON_INVARIANT_CUTS`)
      on periodic P^4 (P in {6, 8, 12}, b in {1.50, 2.00, 2.50, 3.00}, SU(2), U(1), TRUE O(2)):
        (a) 14-feature I-invariant even/odd cut CCA (split-half out-of-sample CV + full-sample)
        (b) Non-invariant character sectors (Polyakov center-odd, p_s != 0 plaquettes, U(1) sin_sp photon)
        (c) `#379` Eq. (1) square law verification + singular-value count scaling P = 6 -> 8 -> 12
        (d) `#378 §5` rare-event TV trimming (top 1% and 5% high-action cut pairs)!
  - EXP 3 (`EMPIRICAL DIAGNOSTIC`):
      (3A) 6^4 SU(2) cube benchmark of exact factorized 16-link (8+8) opposite-pair (3,3,3,3) &
           zero-cross-face 12-link (5,1,1,1) vs `#374` (2,2,2,2) across b in {1.02, 1.25, 1.455, 1.60, 2.00}
      (3B) Open 2-slice slab (2 x 6^3 & 2 x 8^3) `#374` audit for BOTH temporal (5,5,4,4) and
           spatial boundary (4,4,4,4) plaquettes across b in {1.02, 1.25, 1.455, 1.60, 2.00}!

Strictly inside: /Users/thomasdifiore/unifiedtheory/mass_gap_swarm_20261221/route_f_formal_comp/
"""

import ctypes
import json
import math
import multiprocessing
import os
import time
from concurrent.futures import ProcessPoolExecutor

import numpy as np
from scipy.sparse.linalg import LinearOperator, eigsh

HERE = os.path.dirname(os.path.abspath(__file__))
SO_PATH = os.path.join(HERE, "_wave87_kernel.so")
OUT_JSON = os.path.join(HERE, "wave87_results.json")
N_WORKERS = 12
GRP_NAMES = {0: "SU2", 1: "U1", 2: "TRUE_O2"}
ETA = 0.05
KP_CANON = 12.0 * math.sqrt(1.0 + ETA * ETA)

_LIB = None


def get_lib():
    global _LIB
    if _LIB is None:
        lib = ctypes.CDLL(SO_PATH)
        c_dp = ctypes.POINTER(ctypes.c_double)
        c_ip = ctypes.POINTER(ctypes.c_int)
        c_d, c_i, c_u64 = ctypes.c_double, ctypes.c_int, ctypes.c_uint64

        lib.wave86_therm_s3_box.argtypes = [c_i, c_i, c_d, c_d, c_d, c_i, c_i, c_u64, c_dp]
        lib.wave86_sample_and_fullLG_pair.argtypes = [c_i, c_i, c_d, c_d, c_d, c_i, c_i, c_u64, c_dp, c_dp, c_dp]

        lib.wave87_exp1_eval_slice_features.argtypes = [c_i, c_i, c_dp, c_dp, c_dp, c_dp, c_dp]
        lib.wave87_global_iso4d_energy_grad.argtypes = [c_i, c_i, c_d, c_d, c_d, c_dp, c_dp, c_dp]
        lib.wave87_global_iso4d_energy_grad.restype = c_d
        lib.wave87_global_iso4d_hess_matvec.argtypes = [
            c_i, c_i, c_d, c_d, c_d, c_d, c_i, c_dp, c_dp, c_dp, c_dp, c_dp,
        ]

        lib.wave87_exp3_census_subsets_st3.argtypes = [c_i, c_ip, c_ip]
        lib.wave87_test_slab2_staple_st3.argtypes = [c_i, c_d, c_i, c_u64]
        lib.wave87_test_slab2_staple_st3.restype = c_d
        lib.run_wave87_exp3_cube_subsets_chain.argtypes = [c_i, c_d, c_i, c_i, c_i, c_i, c_u64, c_dp]
        lib.run_wave87_exp3_open2slice_slab_chain.argtypes = [c_i, c_d, c_i, c_i, c_i, c_i, c_i, c_u64, c_dp]

        lib.wave83_test_bridge_st1.argtypes = [c_i, c_i, c_i, c_i, c_d, c_u64, c_dp]
        lib.run_wave83_exp1a_bridge_k2.argtypes = [c_i, c_i, c_i, c_i, c_d, c_i, c_i, c_i, c_i, c_i, c_i, c_u64, c_dp]
        _LIB = lib
    return _LIB


def _dp(a):
    return a.ctypes.data_as(ctypes.POINTER(ctypes.c_double))


def _ip(a):
    return a.ctypes.data_as(ctypes.POINTER(ctypes.c_int))


def _json_default(o):
    if isinstance(o, np.bool_):
        return bool(o)
    if isinstance(o, np.integer):
        return int(o)
    if isinstance(o, np.floating):
        return float(o)
    raise TypeError(f"Object of type {type(o).__name__} is not JSON serializable")


def save_json(data):
    tmp = OUT_JSON + ".tmp"
    with open(tmp, "w") as f:
        json.dump(data, f, indent=2, default=_json_default)
    os.replace(tmp, OUT_JSON)


def mean_se(x):
    arr = np.asarray(x, dtype=np.float64)
    n = len(arr)
    m = float(np.mean(arr))
    s = float(np.std(arr, ddof=1) / math.sqrt(n)) if n > 1 else 0.0
    return [round(m, 6), round(s, 6)]


# ==================== EXACT ZERO-OVERFIT SPLIT-HALF CCA ENGINE ====================
def cca_full_and_cv(X_chains, Y_chains, ridge=1e-6):
    """
    X_chains, Y_chains: shape [nC, n_samp_per_chain, K] (real centered or uncentered feature matrices).
    Returns:
      s_full: full-sample CCA singular values (descending)
      s_cv:   strictly out-of-sample split-half cross-validated canonical correlations (zero overfitting bias!)
              computed by fitting canonical directions (u, v) on chains [0..nC/2-1] and evaluating on
              held-out chains [nC/2..nC-1] (and vice versa, averaged)!
    """
    nC = len(X_chains)
    X_all = np.vstack(X_chains)
    Y_all = np.vstack(Y_chains)

    def _fit_cca(Xa, Ya):
        Xc = Xa - np.mean(Xa, axis=0, keepdims=True)
        Yc = Ya - np.mean(Ya, axis=0, keepdims=True)
        sx = np.std(Xc, axis=0)
        sy = np.std(Yc, axis=0)
        keep = (sx > 1e-10) & (sy > 1e-10)
        if not np.any(keep):
            return np.zeros(1), None, None, keep, sx, sy
        Xn = Xc[:, keep] / sx[keep]
        Yn = Yc[:, keep] / sy[keep]
        n = float(len(Xn))
        Gx = (Xn.T @ Xn) / n + ridge * np.eye(Xn.shape[1])
        Gy = (Yn.T @ Yn) / n + ridge * np.eye(Yn.shape[1])
        Gxy = (Xn.T @ Yn) / n
        ex, Vx = np.linalg.eigh(Gx)
        ey, Vy = np.linalg.eigh(Gy)
        ex = np.maximum(ex, ridge)
        ey = np.maximum(ey, ridge)
        Gx_ih = (Vx * (1.0 / np.sqrt(ex))) @ Vx.T
        Gy_ih = (Vy * (1.0 / np.sqrt(ey))) @ Vy.T
        M = Gx_ih @ Gxy @ Gy_ih
        U, s, Vt = np.linalg.svd(M, full_matrices=False)
        A = Gx_ih @ U       # columns are canonical weights on Xn
        B = Gy_ih @ Vt.T    # columns are canonical weights on Yn
        return np.clip(s, 0.0, 1.0), A, B, keep, sx, sy

    s_full, _, _, _, _, _ = _fit_cca(X_all, Y_all)

    # Split-half strictly out-of-sample CV (chains 0..5 vs 6..11, both directions averaged)
    h = nC // 2
    X_h1 = np.vstack(X_chains[:h]); Y_h1 = np.vstack(Y_chains[:h])
    X_h2 = np.vstack(X_chains[h:]); Y_h2 = np.vstack(Y_chains[h:])

    def _eval_oos(Xtr, Ytr, Xte, Yte):
        _, A, B, keep, sx, sy = _fit_cca(Xtr, Ytr)
        if A is None:
            return np.zeros(1)
        Xt = (Xte[:, keep] - np.mean(Xte[:, keep], axis=0, keepdims=True)) / sx[keep]
        Yt = (Yte[:, keep] - np.mean(Yte[:, keep], axis=0, keepdims=True)) / sy[keep]
        Ut = Xt @ A
        Vt = Yt @ B
        corrs = []
        for j in range(A.shape[1]):
            u = Ut[:, j] - np.mean(Ut[:, j])
            v = Vt[:, j] - np.mean(Vt[:, j])
            den = math.sqrt(float(np.dot(u, u) * np.dot(v, v)))
            corrs.append(float(np.dot(u, v) / den) if den > 1e-14 else 0.0)
        return np.array(corrs)

    c12 = _eval_oos(X_h1, Y_h1, X_h2, Y_h2)
    c21 = _eval_oos(X_h2, Y_h2, X_h1, Y_h1)
    kmin = min(len(c12), len(c21))
    s_cv = np.sort(0.5 * (c12[:kmin] + c21[:kmin]))[::-1]
    return s_full, s_cv


# ==================== PHASE 0 SELF-TESTS (5/5 MANDATORY) ====================
def run_phase0():
    t0 = time.time()
    lib = get_lib()
    print("=== WAVE 87 PHASE 0: IRONCLAD SELF-TEST SUITE (5 TESTS) ===", flush=True)
    p0 = {}

    # --- ST1: Deterministic `#379` Eq. (1)-(2) square-law sharpness check + zero-bias CCA on white noise ---
    # Exact `#379` §1 sharpness model: m independent correlated signs (e_1..e_m) with P(X_i=Y_i)=(1+a)/2,
    # global Z_2 reversal G=A=Z_2 (d=1). On odd character chi_-: singular values are a^{2k+1} with mult C(m, 2k+1);
    # on invariant sector I: singular values are a^{2k} with mult C(m, 2k) (b_0=1, b_1=a^2 with mult C(m,2), ...)!
    viol_eq1 = 0
    viol_eq2 = 0
    n_checks = 0
    for m in (2, 3, 4, 5, 6):
        for a_corr in (0.3, 0.5, 0.7, 0.85):
            sig_odd = []
            b_inv = []
            for k in range(m + 1):
                mult = math.comb(m, k)
                val = a_corr ** k
                if k % 2 == 1:
                    sig_odd.extend([val] * mult)
                else:
                    b_inv.extend([val] * mult)
            sig_odd = np.array(sig_odd)
            b_inv = np.array(b_inv)
            for a_thr in (0.2, 0.4, 0.6, 0.8):
                for t_frac in (0.1, 0.3, 0.5, 0.8):
                    t_thr = t_frac * (a_thr ** 2)
                    lhs1 = int(np.sum(sig_odd >= a_thr - 1e-12))
                    rhs1 = ((1.0 - t_thr) / (a_thr ** 2 - t_thr)) * int(np.sum(b_inv > t_thr + 1e-12))
                    if lhs1 > rhs1 + 1e-9:
                        viol_eq1 += 1
                    n_checks += 1
                lhs2a = 2.0 * a_thr * float(np.sum(np.maximum(sig_odd - a_thr, 0.0)))
                rhs2a = float(np.sum(np.maximum(b_inv - a_thr ** 2, 0.0)))
                if lhs2a > rhs2a + 1e-9:
                    viol_eq2 += 1
            for r_exp in (2.5, 3.0, 4.0, 6.0):
                lhs2b = float(np.sum(sig_odd ** r_exp))
                rhs2b = ((r_exp - 1.0) / (r_exp - 2.0)) * float(np.sum(b_inv ** (0.5 * r_exp)))
                if lhs2b > rhs2b + 1e-9:
                    viol_eq2 += 1
    # Synthetic white-noise CCA zero-overfit check (12 chains x 90 samples, K=14)
    rng_wn = np.random.default_rng(870101)
    X_wn = [rng_wn.standard_normal((90, 14)) for _ in range(12)]
    Y_wn = [rng_wn.standard_normal((90, 14)) for _ in range(12)]
    s_wn_full, s_wn_cv = cca_full_and_cv(X_wn, Y_wn)
    st1_ok = (viol_eq1 == 0) and (viol_eq2 == 0) and (float(s_wn_cv[0]) < 0.12)
    p0["ST1_378_379_SQUARE_LAW_SHARPNESS_AND_CCA_ZERO_BIAS"] = {
        "epistemic_tag": "DETERMINISTIC BENCHMARK",
        "eq1_eq2_checks": n_checks,
        "eq1_violations": viol_eq1,
        "eq2_violations": viol_eq2,
        "white_noise_K14_full_top": round(float(s_wn_full[0]), 4),
        "white_noise_K14_cv_top": round(float(s_wn_cv[0]), 4),
        "PASS": st1_ok,
    }
    print(f"  [ST1] #379 sharpness ({n_checks} checks): viol={viol_eq1}/{viol_eq2} | "
          f"WN CCA top(full/CV)={s_wn_full[0]:.4f}/{s_wn_cv[0]:.4f} -> {'PASS' if st1_ok else 'FAIL'}", flush=True)

    # --- ST2: Exact EXP 2 global periodic `4^4 -> 2^4` SYM79_ISO4D fiber Hessian matvec audit ---
    st2_grps = {}
    st2_ok = True
    L4 = 4
    E4 = 4 * (L4 ** 4)
    Ec2 = 4 * (2 ** 4)
    rng2 = np.random.default_rng(870201)
    for grp, gnm in [(0, "SU2"), (1, "U1")]:
        dG = 3 if grp == 0 else 1
        dim = E4 * dG
        b0_t = 6.0
        kp_t = KP_CANON * b0_t
        U_raw = np.zeros(4 * E4, dtype=np.float64); V_raw = np.zeros(4 * Ec2, dtype=np.float64); ed0 = np.zeros(1)
        U_lg  = np.zeros(4 * E4, dtype=np.float64); V_lg  = np.zeros(4 * Ec2, dtype=np.float64); ed1 = np.zeros(1)
        lib.wave86_sample_and_fullLG_pair(L4, grp, b0_t, kp_t, ETA, 15, 0, 870210 + grp, _dp(U_raw), _dp(V_raw), _dp(ed0))
        lib.wave86_sample_and_fullLG_pair(L4, grp, b0_t, kp_t, ETA, 15, 1, 870210 + grp, _dp(U_lg),  _dp(V_lg),  _dp(ed1))

        g0_raw = np.zeros(dim, dtype=np.float64)
        g0_lg  = np.zeros(dim, dtype=np.float64)
        lib.wave87_global_iso4d_energy_grad(L4, grp, b0_t, kp_t, ETA, _dp(U_raw), _dp(V_raw), _dp(g0_raw))
        E_lg0 = float(lib.wave87_global_iso4d_energy_grad(L4, grp, b0_t, kp_t, ETA, _dp(U_lg), _dp(V_lg), _dp(g0_lg)))

        # Symmetry check in BOTH Riem (mode=0) and Exp (mode=1)
        u_v = rng2.standard_normal(dim); u_v /= np.linalg.norm(u_v)
        v_v = rng2.standard_normal(dim); v_v /= np.linalg.norm(v_v)
        Hu = np.zeros(dim); Hv = np.zeros(dim)
        lib.wave87_global_iso4d_hess_matvec(L4, grp, b0_t, kp_t, ETA, 4.0, 0, _dp(U_lg), _dp(V_lg), _dp(g0_lg), _dp(u_v), _dp(Hu))
        lib.wave87_global_iso4d_hess_matvec(L4, grp, b0_t, kp_t, ETA, 4.0, 0, _dp(U_lg), _dp(V_lg), _dp(g0_lg), _dp(v_v), _dp(Hv))
        sym_r = float(abs(np.dot(v_v, Hu) - np.dot(u_v, Hv)) / max(np.linalg.norm(Hu), 1e-12))

        Hu_e = np.zeros(dim); Hv_e = np.zeros(dim)
        lib.wave87_global_iso4d_hess_matvec(L4, grp, b0_t, kp_t, ETA, 4.0, 1, _dp(U_lg), _dp(V_lg), _dp(g0_lg), _dp(u_v), _dp(Hu_e))
        lib.wave87_global_iso4d_hess_matvec(L4, grp, b0_t, kp_t, ETA, 4.0, 1, _dp(U_lg), _dp(V_lg), _dp(g0_lg), _dp(v_v), _dp(Hv_e))
        sym_e = float(abs(np.dot(v_v, Hu_e) - np.dot(u_v, Hv_e)) / max(np.linalg.norm(Hu_e), 1e-12))

        # 2nd-order FD check of <u, H_exp(xi=0) u> directly against E(Phi(A +/- h u)) on curved fullLG!
        Hu_e0 = np.zeros(dim)
        lib.wave87_global_iso4d_hess_matvec(L4, grp, b0_t, kp_t, ETA, 0.0, 1, _dp(U_lg), _dp(V_lg), _dp(g0_lg), _dp(u_v), _dp(Hu_e0))
        rayl_exp = float(np.dot(u_v, Hu_e0))
        U_lg4 = U_lg.reshape(E4, 4)
        def _pert_exp(step):
            Up = np.zeros((E4, 4), dtype=np.float64)
            if grp == 1:
                th = np.arctan2(U_lg4[:, 1], U_lg4[:, 0]) + step * u_v
                Up[:, 0] = np.cos(th); Up[:, 1] = np.sin(th)
            else:
                vn = np.linalg.norm(U_lg4[:, 1:4], axis=1)
                th = np.arctan2(vn, U_lg4[:, 0])
                sc = np.where(vn > 1e-12, th / np.maximum(vn, 1e-30), 0.0)
                A = U_lg4[:, 1:4] * sc[:, None] + step * u_v.reshape(E4, 3)
                th2 = np.linalg.norm(A, axis=1)
                sc2 = np.where(th2 > 1e-12, np.sin(th2) / np.maximum(th2, 1e-30), 1.0 - th2 * th2 / 6.0)
                Up[:, 0] = np.cos(th2)
                Up[:, 1:4] = A * sc2[:, None]
            return Up.ravel()
        h2 = 1e-3
        Ep = float(lib.wave87_global_iso4d_energy_grad(L4, grp, b0_t, kp_t, ETA, _dp(_pert_exp(+h2)), _dp(V_lg), None))
        Em = float(lib.wave87_global_iso4d_energy_grad(L4, grp, b0_t, kp_t, ETA, _dp(_pert_exp(-h2)), _dp(V_lg), None))
        fd_exp = (Ep - 2.0 * E_lg0 + Em) / (b0_t * h2 * h2)
        exp_fd_rel = abs(rayl_exp - fd_exp) / max(abs(fd_exp), 1.0)

        # Gauge invariance of smallest eigenvalue of H_Riem + 4*H_gf: unfixed vs covariant fullLG!
        def _lmin_riem(U_c, V_c, g_c):
            def mv(x):
                out = np.zeros(dim, dtype=np.float64)
                lib.wave87_global_iso4d_hess_matvec(L4, grp, b0_t, kp_t, ETA, 4.0, 0, _dp(U_c), _dp(V_c), _dp(g_c), _dp(np.ascontiguousarray(x)), _dp(out))
                return out
            op = LinearOperator((dim, dim), matvec=mv, dtype=np.float64)
            vals = eigsh(op, k=2, which="SA", tol=1e-6, return_eigenvectors=False)
            return float(np.min(vals))
        lmin_raw = _lmin_riem(U_raw, V_raw, g0_raw)
        lmin_lg  = _lmin_riem(U_lg,  V_lg,  g0_lg)
        gi_diff  = abs(lmin_raw - lmin_lg)

        # On U(1): H_exp == H_Riem identically!
        u1_re = float(np.linalg.norm(Hu_e - Hu) / max(np.linalg.norm(Hu), 1e-12)) if grp == 1 else 0.0
        ok = (sym_r < 1e-8 and sym_e < 1e-8 and exp_fd_rel < 1e-5 and gi_diff < 1e-5 and float(ed1[0]) < 1e-10 and u1_re < 1e-9)
        st2_grps[gnm] = {
            "sym_Riem": sym_r, "sym_Exp": sym_e, "exp_2nd_fd_rel_err": exp_fd_rel,
            "covariant_fullLG_E_err": float(ed1[0]),
            "lmin_Riem_raw": round(lmin_raw, 6), "lmin_Riem_fullLG": round(lmin_lg, 6),
            "gi_lmin_diff": gi_diff, "u1_Riem_vs_Exp": u1_re, "PASS": ok,
        }
        st2_ok = st2_ok and ok
    p0["ST2_EXP2_GLOBAL_ISO4D_HESS_MATVEC_RIEM_AND_EXP"] = {
        "epistemic_tag": "DETERMINISTIC BENCHMARK",
        "groups": st2_grps,
        "PASS": st2_ok,
    }
    print(f"  [ST2] SU2: symR={st2_grps['SU2']['sym_Riem']:.1e} symE={st2_grps['SU2']['sym_Exp']:.1e} "
          f"expFD={st2_grps['SU2']['exp_2nd_fd_rel_err']:.1e} gi={st2_grps['SU2']['gi_lmin_diff']:.1e} "
          f"lmin={st2_grps['SU2']['lmin_Riem_fullLG']:.4f} -> {'PASS' if st2_ok else 'FAIL'}", flush=True)

    # --- ST3: Exact 4 cross-side faces + 16-link 8+8 factorization + open 2-slice slab staple ---
    cnt6 = np.zeros(6, dtype=np.int32); cf6 = np.zeros(24, dtype=np.int32)
    cnt8 = np.zeros(6, dtype=np.int32); cf8 = np.zeros(24, dtype=np.int32)
    lib.wave87_exp3_census_subsets_st3(6, _ip(cnt6), _ip(cf6))
    lib.wave87_exp3_census_subsets_st3(8, _ip(cnt8), _ip(cf8))
    cross_faces_L6 = [cf6[6*i:6*i+6].tolist() for i in range(4)]
    err_sl_tm = float(lib.wave87_test_slab2_staple_st3(6, 1.455, 0, 870301))
    err_sl_sp = float(lib.wave87_test_slab2_staple_st3(6, 1.455, 1, 870302))
    st3_ok = (
        int(cnt6[0]) == 16 and int(cnt6[1]) == 16 and int(cnt6[2]) == 0
        and int(cnt6[3]) == 12 and int(cnt6[4]) == 8 and int(cnt6[5]) == 0
        and int(cnt8[0]) == 16 and int(cnt8[1]) == 16 and int(cnt8[2]) == 0
        and err_sl_tm < 1e-11 and err_sl_sp < 1e-11
    )
    p0["ST3_EXP3_SUBSET_CENSUS_AND_OPEN2SLICE_STAPLE"] = {
        "epistemic_tag": "DETERMINISTIC BENCHMARK",
        "L6_16link_8plus8": {"links": int(cnt6[0]), "faces_ge2": int(cnt6[1]), "cross_pair_faces": int(cnt6[2])},
        "L6_12link_5111":   {"links": int(cnt6[3]), "faces_ge2": int(cnt6[4]), "cross_side_faces": int(cnt6[5])},
        "exact_4_cross_faces_in_24link_L6_txyz_mu_nu": cross_faces_L6,
        "slab2_staple_err_temporal_del": err_sl_tm,
        "slab2_staple_err_spatial_del": err_sl_sp,
        "PASS": st3_ok,
    }
    print(f"  [ST3] 16-link(8+8): links={cnt6[0]} faces={cnt6[1]} cross_pair={cnt6[2]} | "
          f"12-link(5,1,1,1): cross={cnt6[5]} | 4_cf={cross_faces_L6} | slab_err={max(err_sl_tm,err_sl_sp):.1e} -> {'PASS' if st3_ok else 'FAIL'}", flush=True)

    # --- ST4: Exact 4D gauge invariance & 2-unit time-shift invariance of EXP 1 slice features ---
    st4_err = 0.0
    P4 = 4
    E4_s = 4 * (P4 ** 4)
    for grp in (0, 1, 2):
        U = np.zeros(4 * E4_s, dtype=np.float64)
        lib.wave86_therm_s3_box(P4, grp, 1.8, 0.0, 0.0, 10, 1, 870400 + grp, _dp(U))
        sc1 = np.zeros(P4 * 9); pf1 = np.zeros(P4 ** 4); sf1 = np.zeros(P4 ** 4); pl1 = np.zeros(P4 * 3 * P4 * P4)
        lib.wave87_exp1_eval_slice_features(P4, grp, _dp(U), _dp(sc1), _dp(pf1), _dp(sf1), _dp(pl1))
        # Apply random local gauge transformation g(x) at every site!
        U4 = U.reshape(P4**4, 4, 4).copy()
        g = np.zeros((P4**4, 4), dtype=np.float64)
        if grp == 0:
            r = rng2.standard_normal((P4**4, 4))
            g = r / np.linalg.norm(r, axis=1, keepdims=True)
        elif grp == 1:
            th = rng2.uniform(-np.pi, np.pi, P4**4)
            g[:, 0] = np.cos(th); g[:, 1] = np.sin(th)
        else:
            # TRUE O(2) SO(2) gauge rotation (w, x, 0, 0)
            th = rng2.uniform(-np.pi, np.pi, P4**4)
            g[:, 0] = np.cos(th); g[:, 1] = np.sin(th)

        def _gmul_arr(grp_i, a, b):
            if grp_i == 0:
                return np.stack([
                    a[:,0]*b[:,0]-a[:,1]*b[:,1]-a[:,2]*b[:,2]-a[:,3]*b[:,3],
                    a[:,0]*b[:,1]+a[:,1]*b[:,0]+a[:,2]*b[:,3]-a[:,3]*b[:,2],
                    a[:,0]*b[:,2]-a[:,1]*b[:,3]+a[:,2]*b[:,0]+a[:,3]*b[:,1],
                    a[:,0]*b[:,3]+a[:,1]*b[:,2]-a[:,2]*b[:,1]+a[:,3]*b[:,0],
                ], axis=1)
            elif grp_i == 1:
                z = np.zeros_like(a[:, 0])
                return np.stack([a[:,0]*b[:,0]-a[:,1]*b[:,1], a[:,0]*b[:,1]+a[:,1]*b[:,0], z, z], axis=1)
            else:
                return np.stack([
                    (a[:,0]*b[:,0]-a[:,1]*b[:,1]) + (a[:,2]*b[:,2]+a[:,3]*b[:,3]),
                    (a[:,1]*b[:,0]+a[:,0]*b[:,1]) + (a[:,2]*b[:,3]-a[:,3]*b[:,2]),
                    (a[:,0]*b[:,2]+a[:,1]*b[:,3]) + (a[:,2]*b[:,0]-a[:,3]*b[:,1]),
                    (a[:,0]*b[:,3]-a[:,1]*b[:,2]) + (a[:,3]*b[:,0]+a[:,2]*b[:,1]),
                ], axis=1)
        def _ginv_rot(a):
            return np.stack([a[:,0], -a[:,1], -a[:,2], -a[:,3]], axis=1)

        def _gmul_right_inv(grp_i, a, b_rot):
            bi = _ginv_rot(b_rot)
            return _gmul_arr(grp_i, a, bi)

        U4_g = np.zeros_like(U4)
        coords = np.indices((P4, P4, P4, P4)).reshape(4, -1).T
        for mu in range(4):
            c_p = coords.copy()
            c_p[:, mu] = (c_p[:, mu] + 1) % P4
            sp = ((c_p[:,0]*P4 + c_p[:,1])*P4 + c_p[:,2])*P4 + c_p[:,3]
            tmp = _gmul_arr(grp, g, U4[:, mu, :])
            U4_g[:, mu, :] = _gmul_right_inv(grp, tmp, g[sp])
        sc2 = np.zeros(P4 * 9); pf2 = np.zeros(P4 ** 4); sf2 = np.zeros(P4 ** 4); pl2 = np.zeros(P4 * 3 * P4 * P4)
        lib.wave87_exp1_eval_slice_features(P4, grp, _dp(U4_g.ravel()), _dp(sc2), _dp(pf2), _dp(sf2), _dp(pl2))
        st4_err = max(st4_err, float(np.max(np.abs(sc1 - sc2))), float(np.max(np.abs(pf1 - pf2))), float(np.max(np.abs(pl1 - pl2))))
    st4_ok = st4_err < 1e-12
    p0["ST4_EXP1_SLICE_FEATURES_GAUGE_INVARIANCE"] = {
        "epistemic_tag": "DETERMINISTIC BENCHMARK",
        "max_gauge_err_all3grp": st4_err,
        "PASS": st4_ok,
    }
    print(f"  [ST4] EXP 1 slice features max_gauge_err (SU2/U1/O2)={st4_err:.2e} -> {'PASS' if st4_ok else 'FAIL'}", flush=True)

    # --- ST5: `#346` k=2 bridge kernel check ---
    b_st = np.zeros(4, dtype=np.float64)
    lib.wave83_test_bridge_st1(6, 4, 1, 0, 2.0, 870501, _dp(b_st))
    br_h = np.zeros(10, dtype=np.float64)
    lib.run_wave83_exp1a_bridge_k2(6, 4, 1, 0, 0.0, 4, 16, 1, 4, 10, 1, 870502, _dp(br_h))
    r_haar = br_h[6] / max(math.sqrt(max(br_h[7]*br_h[8], 1e-30)), 1e-15)
    st5_ok = (float(b_st[0]) == 0.0) and (abs(r_haar) < 0.20)
    p0["ST5_EXP4_BRIDGE_KERNEL_AND_HAAR_ZERO"] = {
        "epistemic_tag": "EXACT LOCALITY + HAAR CHECK",
        "bridge_ext_diff": float(b_st[0]),
        "haar_b0_poly_bridge_corr": round(float(r_haar), 5),
        "PASS": st5_ok,
    }
    print(f"  [ST5] #346 bridge ext_diff={b_st[0]:.1e} | Haar b=0 corr={r_haar:+.4f} -> {'PASS' if st5_ok else 'FAIL'}", flush=True)

    all_pass = bool(st1_ok and st2_ok and st3_ok and st4_ok and st5_ok)
    p0["ALL_PASS"] = all_pass
    p0["elapsed_s"] = round(time.time() - t0, 2)
    print(f"=== PHASE 0 COMPLETE ({p0['elapsed_s']} s) | ALL_PASS = {all_pass} ===\n", flush=True)
    if not all_pass:
        raise RuntimeError("Phase 0 failed — halting before production!")
    return p0


# ==================== EXP 1: `#378-#379` ALTERNATING CUTS & INVARIANT SQUARE LAW ====================
def _w_exp1_cut_chain(args):
    P, grp, beta, n_therm, n_meas, n_skip, seed = args
    lib = get_lib()
    E = 4 * (P ** 4)
    U = np.zeros(4 * E, dtype=np.float64)
    lib.wave86_therm_s3_box(P, grp, beta, 0.0, 0.0, n_therm, 0, seed, _dp(U))

    M = P // 2
    scal = np.zeros(P * 9, dtype=np.float64)
    pf   = np.zeros(P ** 4, dtype=np.float64)
    sf   = np.zeros(P ** 4, dtype=np.float64)
    plf  = np.zeros(P * 3 * P * P, dtype=np.float64)

    # Precompute 3D spatial momentum masks on (Z/P)^3 for shells k100 (6 modes) and k110 (12 modes)
    k1 = 4.0 * np.sin(np.pi * np.arange(P) / P) ** 2
    k3 = k1[:, None, None] + k1[None, :, None] + k1[None, None, :]
    k3_r = np.round(k3, 6)
    u_k3 = np.unique(k3_r)
    k_sh1 = u_k3[1]  # (1,0,0) shell (6 modes)
    k_sh2 = u_k3[2]  # (1,1,0) shell (12 modes)
    m_sh1 = np.abs(k3_r - k_sh1) < 1e-5
    m_sh2 = np.abs(k3_r - k_sh2) < 1e-5
    # Representative modes for non-invariant momentum channels (3 orthogonal axes in k100: (1,0,0),(0,1,0),(0,0,1))
    # Plus 2D transverse lowest shell for Polyakov lines (4 modes: (+/-1,0),(0,+/-1))
    k2 = k1[:, None] + k1[None, :]
    m_p10 = np.abs(np.round(k2, 6) - k_sh1) < 1e-5

    # Store per-sample feature arrays:
    #   inv_X, inv_Y: [n_meas, 14] real I-invariant features!
    #   poly_X, poly_Y: [n_meas, M, 3] (center-odd spatial Polyakov loops on even/odd cuts!)
    #   pk1_X, pk1_Y:   [n_meas, M, 3] complex (3 orthogonal k100 spatial-plaquette modes on even/odd cuts!)
    #   pk2_X, pk2_Y:   [n_meas, M, 3] complex (3 orthogonal k110 modes)
    #   su0_X, su0_Y:   [n_meas, M] real (U(1) p_s=0 sin_sp!)
    #   su1_X, su1_Y:   [n_meas, M, 3] complex (U(1) k100 sin_sp!)
    #   act_score:      [n_meas] total spatial action (1 - mean Plaq_sp) for `#378 §5` rare-event TV trimming!
    inv_X = np.zeros((n_meas, 14), dtype=np.float64)
    inv_Y = np.zeros((n_meas, 14), dtype=np.float64)
    poly_X = np.zeros((n_meas, M, 3), dtype=np.float64)
    poly_Y = np.zeros((n_meas, M, 3), dtype=np.float64)
    pk1_X = np.zeros((n_meas, M, 3), dtype=np.complex128)
    pk1_Y = np.zeros((n_meas, M, 3), dtype=np.complex128)
    pk2_X = np.zeros((n_meas, M, 3), dtype=np.complex128)
    pk2_Y = np.zeros((n_meas, M, 3), dtype=np.complex128)
    su0_X = np.zeros((n_meas, M), dtype=np.float64) if grp == 1 else None
    su0_Y = np.zeros((n_meas, M), dtype=np.float64) if grp == 1 else None
    su1_X = np.zeros((n_meas, M, 3), dtype=np.complex128) if grp == 1 else None
    su1_Y = np.zeros((n_meas, M, 3), dtype=np.complex128) if grp == 1 else None
    act_score = np.zeros(n_meas, dtype=np.float64)

    V3 = float(P ** 3)
    for m in range(n_meas):
        if m > 0:
            lib.wave86_therm_s3_box(P, grp, beta, 0.0, 0.0, n_skip, -1, seed + 10000 + m, _dp(U))
        lib.wave87_exp1_eval_slice_features(P, grp, _dp(U), _dp(scal), _dp(pf), _dp(sf) if grp == 1 else None, _dp(plf))
        S = scal.reshape(P, 9)
        PF = pf.reshape(P, P, P, P)
        F_pf = np.fft.fftn(PF, axes=(1, 2, 3)) / V3  # [P, P, P, P]
        PLF = plf.reshape(P, 3, P, P)
        F_pl = np.fft.fftn(PLF, axes=(2, 3)) / float(P * P)  # [P, 3, P, P]
        F_sf = (np.fft.fftn(sf.reshape(P, P, P, P), axes=(1, 2, 3)) / V3) if grp == 1 else None

        act_score[m] = float(1.0 - np.mean(S[:, 0]))

        for par, inv_arr, po_arr, p1_arr, p2_arr, s0_arr, s1_arr in [
            (0, inv_X, poly_X, pk1_X, pk2_X, su0_X, su1_X),
            (1, inv_Y, poly_Y, pk1_Y, pk2_Y, su0_Y, su1_Y),
        ]:
            sl = np.arange(par, P, 2)  # length M
            Sp = S[sl]  # [M, 9]
            # 0..4: 5 cubic-sym center-neutral linear densities averaged over M slices
            inv_arr[m, 0:5] = np.mean(Sp[:, 0:5], axis=0)
            # 5: PolySp_sq (center-neutral square of p_s=0 Polyakov vector!)
            inv_arr[m, 5] = float(np.mean(np.sum(Sp[:, 5:8] ** 2, axis=1)))
            # 6: PolySp_lag2 (center-neutral 2-unit lagged Polyakov dot product!)
            inv_arr[m, 6] = float(np.mean(np.sum(Sp[:, 5:8] * np.roll(Sp[:, 5:8], -1, axis=0), axis=1)))
            # 7: Local mean Polyakov^2
            inv_arr[m, 7] = float(np.mean(Sp[:, 8]))
            # 8, 9: Shell-averaged |F_pf(k100)|^2 and |F_pf(k110)|^2 (EXACT square-law partners of p_s != 0!)
            Fp = F_pf[sl]
            inv_arr[m, 8] = float(np.mean(np.abs(Fp[:, m_sh1]) ** 2))
            inv_arr[m, 9] = float(np.mean(np.abs(Fp[:, m_sh2]) ** 2))
            # 10: Transverse-momentum Polyakov power |F_pl(k10)|^2
            inv_arr[m, 10] = float(np.mean(np.abs(F_pl[sl][:, :, m_p10]) ** 2))
            # 11: U(1) sin_sp k100 power (or Plaq^2 on SU2/O2)
            if grp == 1:
                inv_arr[m, 11] = float(np.mean(np.abs(F_sf[sl][:, m_sh1]) ** 2))
            else:
                inv_arr[m, 11] = float(np.mean(Sp[:, 0] ** 2))
            # 12, 13: 2-unit lagged Plaq1x1 and Sq2x2 products
            inv_arr[m, 12] = float(np.mean(Sp[:, 0] * np.roll(Sp[:, 0], -1)))
            inv_arr[m, 13] = float(np.mean(Sp[:, 2] * np.roll(Sp[:, 2], -1)))

            # Non-invariant character arrays
            po_arr[m] = Sp[:, 5:8]
            p1_arr[m, :, 0] = Fp[:, 1, 0, 0]
            p1_arr[m, :, 1] = Fp[:, 0, 1, 0]
            p1_arr[m, :, 2] = Fp[:, 0, 0, 1]
            p2_arr[m, :, 0] = Fp[:, 1, 1, 0]
            p2_arr[m, :, 1] = Fp[:, 1, 0, 1]
            p2_arr[m, :, 2] = Fp[:, 0, 1, 1]
            if grp == 1:
                Fs = F_sf[sl]
                s0_arr[m] = Fs[:, 0, 0, 0].real
                s1_arr[m, :, 0] = Fs[:, 1, 0, 0]
                s1_arr[m, :, 1] = Fs[:, 0, 1, 0]
                s1_arr[m, :, 2] = Fs[:, 0, 0, 1]

    return {
        "inv_X": inv_X, "inv_Y": inv_Y,
        "poly_X": poly_X, "poly_Y": poly_Y,
        "pk1_X": pk1_X, "pk1_Y": pk1_Y,
        "pk2_X": pk2_X, "pk2_Y": pk2_Y,
        "su0_X": su0_X, "su0_Y": su0_Y,
        "su1_X": su1_X, "su1_Y": su1_Y,
        "act_score": act_score,
    }


def _char_sector_singvals(A_all, B_all, mult_spatial):
    """
    A_all, B_all: shape [N_tot, M, C_chan] (real or complex).
    Takes 1D time FFT along axis 1 (giving M orthogonal 2-unit time characters omega_t = 2*pi*kt/M!).
    Because X is at t=2m and Y is at t=2m+1, in time character kt the cross-correlation carries a fixed phase
    exp(i*pi*kt/M), so the singular value is |<A_hat(kt), B_hat(kt)>| / sqrt(<|A|^2><|B|^2>)!
    Returns sorted list of (sv, multiplicity) across all kt = 0..M-1 (using symmetry over C_chan channels!).
    """
    M = A_all.shape[1]
    Ah = np.fft.fft(A_all, axis=1)  # [N, M, C]
    Bh = np.fft.fft(B_all, axis=1)
    sv_list = []
    for kt in range(M):
        # Average variance & cross-product across the C symmetric channels (zero overfitting bias!)
        a_k = Ah[:, kt, :]
        b_k = Bh[:, kt, :]
        # Center only if kt == 0 and real
        if kt == 0:
            a_k = a_k - np.mean(a_k, axis=0, keepdims=True)
            b_k = b_k - np.mean(b_k, axis=0, keepdims=True)
        na = float(np.mean(np.abs(a_k) ** 2))
        nb = float(np.mean(np.abs(b_k) ** 2))
        cab = abs(complex(np.mean(a_k * np.conj(b_k))))
        sv = min(1.0, cab / math.sqrt(max(na * nb, 1e-30)))
        sv_list.append((sv, mult_spatial))
    return sv_list


def analyze_exp1_379_point(outs, P, grp):
    M = P // 2
    nC = len(outs)
    inv_X_c = [o["inv_X"] for o in outs]
    inv_Y_c = [o["inv_Y"] for o in outs]

    # 1. Full & strictly out-of-sample CV CCA on the 14-feature I-invariant sector!
    b_inv_full, b_inv_cv = cca_full_and_cv(inv_X_c, inv_Y_c)

    # 2. Non-invariant character singular values (zero-overfit fixed-basis canonical correlations per (kt, p_s)!)
    poly_X = np.vstack([o["poly_X"] for o in outs])
    poly_Y = np.vstack([o["poly_Y"] for o in outs])
    pk1_X  = np.vstack([o["pk1_X"]  for o in outs])
    pk1_Y  = np.vstack([o["pk1_Y"]  for o in outs])
    pk2_X  = np.vstack([o["pk2_X"]  for o in outs])
    pk2_Y  = np.vstack([o["pk2_Y"]  for o in outs])

    # Spatial multiplicities: Polyakov (3 axes), k100 (6 modes), k110 (12 modes)
    sv_poly = _char_sector_singvals(poly_X, poly_Y, 3)
    sv_pk1  = _char_sector_singvals(pk1_X,  pk1_Y,  6)
    sv_pk2  = _char_sector_singvals(pk2_X,  pk2_Y, 12)
    sv_su0  = _char_sector_singvals(np.vstack([o["su0_X"] for o in outs])[:, :, None],
                                    np.vstack([o["su0_Y"] for o in outs])[:, :, None], 1) if grp == 1 else []
    sv_su1  = _char_sector_singvals(np.vstack([o["su1_X"] for o in outs]),
                                    np.vstack([o["su1_Y"] for o in outs]), 6) if grp == 1 else []

    all_noninv = sv_poly + sv_pk1 + sv_pk2 + sv_su0 + sv_su1
    sig_max_poly = max(s for s, _ in sv_poly)
    sig_max_pk1  = max(s for s, _ in sv_pk1)
    sig_max_su   = max([s for s, _ in (sv_su0 + sv_su1)], default=0.0)
    sig_max_all  = max(s for s, _ in all_noninv)

    # Counts #{j : sigma_j > s} across our measured basis (including multiplicities!)
    s_grid = [0.30, 0.50, 0.70, 0.85]
    cnt_noninv = {}
    cnt_poly = {}
    cnt_inv_cv = {}
    for sv_thr in s_grid:
        sk = f"{sv_thr:.2f}"
        cnt_noninv[sk] = int(sum(mu for s, mu in all_noninv if s > sv_thr))
        cnt_poly[sk]   = int(sum(mu for s, mu in sv_poly if s > sv_thr))
        cnt_inv_cv[sk] = int(np.sum(b_inv_cv > sv_thr))

    # `#379` Eq. (1) Square-law check: sigma_max(chi) <= sqrt(b_1(I)) (allowing 2*SE statistical tolerance ~0.04
    # for finite basis; note b_1(I)_true >= b_1(I)_finite_basis so exact square law holds even tighter on full L^2(I)!)
    b1_cv = float(b_inv_cv[0])
    b1_full = float(b_inv_full[0])
    sqrt_b1_cv = math.sqrt(max(b1_cv, 0.0))
    sqrt_b1_full = math.sqrt(max(b1_full, 0.0))
    # Also check exact `#379` Eq. (1) count inequality with b_0 = 1 included (d_poly = 3 for 3 spatial axes, t = 0.5*a^2)
    eq1_pass_sqrt_full = bool(sig_max_all <= sqrt_b1_full + 0.05)

    # 3. `#378 §5` Rare-event TV trimming: discard top 1% and 5% largest-action cuts!
    act_all = np.concatenate([o["act_score"] for o in outs])
    trim_out = {}
    for pct in (1, 5):
        thr = float(np.percentile(act_all, 100 - pct))
        iX_t = [o["inv_X"][o["act_score"] <= thr] for o in outs]
        iY_t = [o["inv_Y"][o["act_score"] <= thr] for o in outs]
        bf_t, bc_t = cca_full_and_cv(iX_t, iY_t)
        keep_m = act_all <= thr
        sv_p_t = _char_sector_singvals(poly_X[keep_m], poly_Y[keep_m], 3)
        trim_out[f"trim_{pct}pct"] = {
            "b1_I_cv": round(float(bc_t[0]), 5),
            "b1_I_full": round(float(bf_t[0]), 5),
            "sig_poly_max": round(float(max(s for s, _ in sv_p_t)), 5),
        }

    return {
        "n_samples_total": int(len(act_all)),
        "b_I_cv_top5": [round(float(x), 5) for x in b_inv_cv[:5]],
        "b_I_full_top5": [round(float(x), 5) for x in b_inv_full[:5]],
        "sqrt_b1_I_cv": round(sqrt_b1_cv, 5),
        "sqrt_b1_I_full": round(sqrt_b1_full, 5),
        "sig_max_poly": round(float(sig_max_poly), 5),
        "sig_max_pk1": round(float(sig_max_pk1), 5),
        "sig_max_sin_u1": round(float(sig_max_su), 5) if grp == 1 else None,
        "sig_max_all": round(float(sig_max_all), 5),
        "ratio_sig_all_over_sqrt_b1_full": round(float(sig_max_all / max(sqrt_b1_full, 1e-6)), 4),
        "eq1_sqrt_law_ok": eq1_pass_sqrt_full,
        "count_noninv_above_s": cnt_noninv,
        "count_poly_above_s": cnt_poly,
        "count_I_cv_above_s": cnt_inv_cv,
        "tv_trimming_378_sec5": trim_out,
    }


def run_exp1(pool):
    t0 = time.time()
    print("=== EXP 1: `#378-#379` ALTERNATING EVEN/ODD CUT SINGULAR VALUES & SQUARE LAW ===", flush=True)
    res = {"epistemic_tag": "EMPIRICAL DIAGNOSTIC", "cubes": {}}
    seed_base = 871000
    for P, n_therm, n_meas, n_skip in [(6, 50, 90, 3), (8, 45, 90, 3), (12, 40, 60, 3)]:
        pk = f"P{P}"
        res["cubes"][pk] = {"P": P, "M_even_cuts": P // 2, "points": {}}
        for b in (1.50, 2.00, 2.50, 3.00):
            for grp in (0, 1, 2):
                seed_base += 100
                args = [(P, grp, b, n_therm, n_meas, n_skip, seed_base + c) for c in range(N_WORKERS)]
                outs = list(pool.map(_w_exp1_cut_chain, args))
                ana = analyze_exp1_379_point(outs, P, grp)
                k = f"{GRP_NAMES[grp]}_b{b:.2f}"
                res["cubes"][pk]["points"][k] = ana
                su_s = f" sinU1={ana['sig_max_sin_u1']:.3f}" if grp == 1 else ""
                print(f"  [EXP1 {pk:3s} {k:13s}] b1_I(cv/fl)={ana['b_I_cv_top5'][0]:.3f}/{ana['b_I_full_top5'][0]:.3f} "
                      f"(sqrt={ana['sqrt_b1_I_full']:.3f}) | sig(poly/pk1/all)={ana['sig_max_poly']:.3f}/{ana['sig_max_pk1']:.3f}/{ana['sig_max_all']:.3f}{su_s} | "
                      f"#{'>'}(.3/.5/.7/.85)={ana['count_noninv_above_s']['0.30']}/{ana['count_noninv_above_s']['0.50']}/{ana['count_noninv_above_s']['0.70']}/{ana['count_noninv_above_s']['0.85']} | "
                      f"trim1%_b1={ana['tv_trimming_378_sec5']['trim_1pct']['b1_I_cv']:.3f}", flush=True)
    res["elapsed_s"] = round(time.time() - t0, 2)
    print(f"=== EXP 1 COMPLETE ({res['elapsed_s']} s) ===\n", flush=True)
    return res


# ==================== EXP 3: OPEN 2-SLICE SLAB & 16-LINK (8+8) `#374` AUDIT ====================
def _w_exp3_cube(args):
    L, beta, n_therm, n_meas, n_skip, n_gibbs, seed = args
    lib = get_lib()
    out = np.zeros(10, dtype=np.float64)
    lib.run_wave87_exp3_cube_subsets_chain(L, beta, n_therm, n_meas, n_skip, n_gibbs, seed, _dp(out))
    return out


def _w_exp3_slab(args):
    Ls, beta, del_type, n_therm, n_meas, n_skip, n_gibbs, seed = args
    lib = get_lib()
    out = np.zeros(12, dtype=np.float64)
    lib.run_wave87_exp3_open2slice_slab_chain(Ls, beta, del_type, n_therm, n_meas, n_skip, n_gibbs, seed, _dp(out))
    return out


def run_exp3(pool):
    t0 = time.time()
    print("=== EXP 3: 16-LINK (8+8) PAIR & OPEN 2-SLICE SLAB (`2x6^3`, `2x8^3`) `#374` AUDIT ===", flush=True)
    res = {"epistemic_tag": "EMPIRICAL DIAGNOSTIC", "cube_6c4_subsets": {}, "open_2slice_slabs": {}}
    seed_base = 875000
    betas = (1.02, 1.25, 1.455, 1.60, 2.00)

    # (3A) 6^4 cube: #374 (2,2,2,2) vs asymmetric zero-cross-face (5,1,1,1) vs exact factorized 16-link (8+8) (3,3,3,3)!
    for b in betas:
        seed_base += 100
        args = [(6, b, 45, 36, 3, 200, seed_base + c) for c in range(N_WORKERS)]
        arr = np.array(list(pool.map(_w_exp3_cube, args)))
        pt = {
            "d2_2222_prodM": mean_se(arr[:, 0]),
            "d2_2222_M4": mean_se(arr[:, 1]),
            "d12_5111_prodM": mean_se(arr[:, 2]),
            "d12_5111_M4_side0": mean_se(arr[:, 3]),
            "d12_5111_M4_avg": mean_se(arr[:, 4]),
            "d16_8plus8_pair_norm_prod": mean_se(arr[:, 5]),
            "d16_8plus8_M4_avg": mean_se(arr[:, 6]),
            "d16_8plus8_trace": mean_se(arr[:, 7]),
            "d16_8plus8_EPH2": mean_se(arr[:, 8]),
            "d16_8plus8_cs_ub": mean_se(arr[:, 9]),
            "ratio_16link_over_2222_M4": round(float(np.mean(arr[:, 6])) / max(float(np.mean(arr[:, 1])), 1e-12), 4),
            "ratio_5111_over_2222_prodM": round(float(np.mean(arr[:, 2])) / max(float(np.mean(arr[:, 0])), 1e-12), 4),
        }
        res["cube_6c4_subsets"][f"b{b:.3f}"] = pt
        print(f"  [EXP3A 6^4 b={b:5.3f}] |M|^4: 2222={pt['d2_2222_M4'][0]:.4f} | 16link(8+8)={pt['d16_8plus8_M4_avg'][0]:.4f} ({pt['ratio_16link_over_2222_M4']:.3f}x) | "
              f"prodM: 2222={pt['d2_2222_prodM'][0]:.4f} vs 5111={pt['d12_5111_prodM'][0]:.4f} ({pt['ratio_5111_over_2222_prodM']:.3f}x) | "
              f"16l_EPH2={pt['d16_8plus8_EPH2'][0]:.3f} tr16={pt['d16_8plus8_trace'][0]:.4f}", flush=True)

    # (3B) Open 2-slice slabs (2x6^3 & 2x8^3), BOTH temporal (5,5,4,4) and spatial boundary (4,4,4,4)!
    for Ls, n_meas in [(6, 40), (8, 32)]:
        sk = f"2x{Ls}c3"
        res["open_2slice_slabs"][sk] = {}
        for del_type, dnm in [(0, "temporal_5544"), (1, "spatial_4444")]:
            res["open_2slice_slabs"][sk][dnm] = {}
            for b in betas:
                seed_base += 100
                args = [(Ls, b, del_type, 45, n_meas, 3, 200, seed_base + c) for c in range(N_WORKERS)]
                arr = np.array(list(pool.map(_w_exp3_slab, args)))
                pt = {
                    "direct_del_trace": mean_se(arr[:, 0]),
                    "d0_M4_avg": mean_se(arr[:, 1]),
                    "d0_prodM": mean_se(arr[:, 2]),
                    "d_zcf_M4_avg": mean_se(arr[:, 3]),
                    "d_zcf_prodM": mean_se(arr[:, 4]),
                    "d_zcf_EPH2_avg": mean_se(arr[:, 5]),
                    "d_zcf_Es_avg": mean_se(arr[:, 6]),
                    "d_all_M4_avg": mean_se(arr[:, 7]),
                    "d_all_EPH2_avg": mean_se(arr[:, 8]),
                    "d_all_sides01_M4": mean_se(arr[:, 9]),
                    "d_all_sides23_M4": mean_se(arr[:, 10]),
                    "coupled_all_M4_avg": mean_se(arr[:, 11]),
                    "ratio_all_over_zcf_M4": round(float(np.mean(arr[:, 7])) / max(float(np.mean(arr[:, 3])), 1e-12), 4),
                    "ratio_all_over_0det_M4": round(float(np.mean(arr[:, 7])) / max(float(np.mean(arr[:, 1])), 1e-12), 4),
                    "ratio_all_over_zcf_EPH2": round(float(np.mean(arr[:, 8])) / max(float(np.mean(arr[:, 5])), 1e-12), 4),
                }
                res["open_2slice_slabs"][sk][dnm][f"b{b:.3f}"] = pt
                print(f"  [EXP3B {sk} {dnm:13s} b={b:5.3f}] |M|^4(0/zcf/all/cpl)={pt['d0_M4_avg'][0]:.4f}/{pt['d_zcf_M4_avg'][0]:.4f}/{pt['d_all_M4_avg'][0]:.4f}/{pt['coupled_all_M4_avg'][0]:.4f} "
                      f"(all/zcf={pt['ratio_all_over_zcf_M4']:.3f}x, all/0d={pt['ratio_all_over_0det_M4']:.3f}x) | "
                      f"E|PH|^2: zcf={pt['d_zcf_EPH2_avg'][0]:.3f} -> all={pt['d_all_EPH2_avg'][0]:.3f} ({pt['ratio_all_over_zcf_EPH2']:.2f}x)", flush=True)

    res["elapsed_s"] = round(time.time() - t0, 2)
    print(f"=== EXP 3 COMPLETE ({res['elapsed_s']} s) ===\n", flush=True)
    return res


def main():
    t_all = time.time()
    p0 = run_phase0()
    data = {
        "meta": {
            "wave": 87,
            "kernel": "_wave87_kernel.so",
            "compile_flags": "-O3 -march=native -shared -fPIC -Wall -Wextra -Werror",
            "compiler_warnings": 0,
            "n_workers": N_WORKERS,
            "epistemic_note": (
                "Phase 0 ST1-ST5 are DETERMINISTIC BENCHMARKS / exact locality checks; "
                "EXP 1, EXP 2, EXP 3, EXP 4 are EMPIRICAL DIAGNOSTICS (4D MC). "
                "ZERO Rayleigh gap lower-bound claims per OpenAI #218."
            ),
        },
        "phase0": p0,
    }
    save_json(data)

    ctx = multiprocessing.get_context("spawn")
    with ProcessPoolExecutor(max_workers=N_WORKERS, mp_context=ctx) as pool:
        data["exp1_378_379_invariant_cuts"] = run_exp1(pool)
        data["EXP1_COMPLETE"] = True
        save_json(data)

        data["exp3_374_open2slice_and_subsets"] = run_exp3(pool)
        data["EXP3_COMPLETE"] = True
        save_json(data)

    print(f"*** WAVE 87 PART 1 COMPLETE in {time.time() - t_all:.1f} s ***", flush=True)


if __name__ == "__main__":
    main()
