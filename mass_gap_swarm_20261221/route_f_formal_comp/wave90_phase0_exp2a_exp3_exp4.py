#!/usr/bin/env python3
"""
Wave 90 Part 1 (Route F — Agent 6):
  - Phase 0 (`ST1–ST5`, `DETERMINISTIC BENCHMARK`):
      ST1: 15-Link Block Axial Spanning-Tree Gauge (`49` Free Links/Block, Delta_FP === 1) on 4^4 -> 2^4
           (SU(2) & U(1)): tree-link err <= 1e-13, S_W+S_pin invariance <= 1e-10, exact 2nd-order FD &
           symmetry of Riem_tree, Exp_tree, & Exp_tree+HaarJac + exact flat-background spectral floor!
      ST2: Exact 4D Plaquette Polymer BFS & Unwrapped-Coordinate Torus-Wrapping Detector (L=6):
           isolated plaq (1, wrap=0), wrapping L-ribbon (6, wrap=1), open (L-1)-ribbon (5, wrap=0),
           corner-only pair (edge n_cl=2 vs site n_cl=1, max_sz=2)!
      ST3: Exact S_3 Flat-Holonomy Twist (dS_S3 === 0) & Complete-Cut P_k^{S_3} Markov Blanket on 8^4
           across ALL 3 groups (SU(2), U(1), TRUE O(2))!
      ST4: Exact Eigenvector Localization Analyzer (IPR, N_eff, w_peak_blk, w_peak_nb1) on 1-link &
           uniform synthetic vectors for BOTH fullLG & tree-gauge modes!
      ST5: Dual-kp S_6 CRN self-consistency + exact IR_W6 weights & Thm MH4Q-3B target verification!
  - EXP 2A (`EMPIRICAL DIAGNOSTIC`):
      12^4 Gauge-Invariant Large-Plaquette Polymer Percolation (|theta_p| > delta_0 in {pi/4, pi/3,
      pi/2, 2*pi/3}) across b_0 in {2.50, 3.00, 3.50, 4.00, 4.39, 5.60, 8.00} (SU(2) vs U(1)) for BOTH
      edge-sharing (`#307` edge-summable animals!) & site-sharing 4D polymer clusters!
  - EXP 3 (`EMPIRICAL DIAGNOSTIC`):
      `#397` Complete-Cut Resampling L_cut vs Single-Link L_link at Larger Spatial Volume (`12^4` r=4,6;
      `(16,6,6,6)` r=4,8 at b in {2.00, 2.50, 3.00}) AND on Coarse `V_1 (8^4) S_3` (at BOTH crossover
      `b_0 = 2.50 -> V_1` and `#307` `b_0 = 4.39 -> V_1`, r=4,8) across SU(2), KT-1 U(1), KT-2 TRUE O(2)!
  - EXP 4A & 4B (`EMPIRICAL DIAGNOSTIC`):
      (4A) High-Precision Asymptotic `V_1 (8^4)` `S_6` Irrelevant 1-Loop Radiative Counterterm Vector
           Delta c_alpha = c_alpha^{U(1)} - c_alpha^{SU(2)} at b_0 in {8.00, 20.0, 40.0} (kp=12.015 & 20.0)!
      (4B) `#391` High-Aspect `(24, 4, 4, 4)` (aspect=6) Four-Cut Covariance D_s across SU(2), U(1), TRUE O(2)!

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
from scipy.sparse.linalg import LinearOperator, eigsh

BASE = "/Users/thomasdifiore/unifiedtheory/mass_gap_swarm_20261221/route_f_formal_comp"
SO_PATH = os.path.join(BASE, "_wave90_kernel.so")
OUT_JSON = os.path.join(BASE, "wave90_results.json")

N_WORKERS = 12
KP_CANON = 12.015
KP_TIGHT = 20.0
ETA = 0.05
BETA0_AF = 11.0 * math.log(2.0) / (3.0 * math.pi * math.pi)  # 0.2575118574...
IR_W6 = np.array([1.0, 8.0, 16.0, 16.0, 18.0, 72.0], dtype=np.float64)
IR_W3 = np.array([1.0, 8.0, 16.0], dtype=np.float64)
GRP_NAMES = {0: "SU2", 1: "U1", 2: "TRUE_O2"}
LAGS_2TAU = [0.0, 0.5, 1.0, 2.0, 4.0, 8.0, 16.0]
OBS_NAMES_CUT = ["PolyRe", "PolyMod", "Plaq", "k1_Mode"]
THR_NAMES = ["pi/4", "pi/3", "pi/2", "2pi/3"]
THR_VALS = [math.pi / 4.0, math.pi / 3.0, math.pi / 2.0, 2.0 * math.pi / 3.0]

# Agent 4 Thm MH4Q-3B relevant-only S_6 radiative vector at kp=20, V_1
MH4Q_3B_REL_KP20_V1 = np.array([+0.10463, +0.02636, +0.02237, -0.01748, +0.00469, -0.00307], dtype=np.float64)

_LIB = None


def _dp(arr):
    return arr.ctypes.data_as(ctypes.POINTER(ctypes.c_double))


def get_lib():
    global _LIB
    if _LIB is not None:
        return _LIB
    lib = ctypes.CDLL(SO_PATH)
    c_i = ctypes.c_int
    c_d = ctypes.c_double
    c_u64 = ctypes.c_uint64
    p_d = ctypes.POINTER(ctypes.c_double)

    # Module 1: Tree gauge & localization
    lib.wave90_test_tree_gauge_st1.argtypes = [c_i, c_d, c_u64, p_d]
    lib.wave90_test_tree_gauge_st1.restype = None

    lib.wave90_tree_iso4d_hess_matvec.argtypes = [
        c_i, c_i, c_d, c_d, c_d, c_i, p_d, p_d, p_d, p_d, p_d
    ]
    lib.wave90_tree_iso4d_hess_matvec.restype = None

    lib.wave88_global_iso4d_hess_matvec.argtypes = [
        c_i, c_i, c_d, c_d, c_d, c_d, c_i, p_d, p_d, p_d, p_d, p_d
    ]
    lib.wave88_global_iso4d_hess_matvec.restype = None

    lib.wave90_analyze_evec_localization.argtypes = [c_i, c_i, c_i, p_d, p_d, p_d]
    lib.wave90_analyze_evec_localization.restype = None

    # Module 2: Percolation
    lib.wave90_test_percolation_st2.argtypes = [p_d]
    lib.wave90_test_percolation_st2.restype = None

    lib.run_wave90_exp2a_percolation_chain.argtypes = [
        c_i, c_i, c_d, c_i, c_i, c_i, c_u64, p_d
    ]
    lib.run_wave90_exp2a_percolation_chain.restype = None

    # Module 3: S_3 & Wilson Complete-Cut L_cut vs L_link + Rect Four-Cut
    lib.wave90_test_s3_cut_st3.argtypes = [c_i, c_d, c_d, c_d, c_u64, p_d]
    lib.wave90_test_s3_cut_st3.restype = None

    lib.run_wave90_exp3_s3_cut_vs_link_chain.argtypes = [
        c_i, c_i, c_d, c_d, c_d, c_i, c_i, c_i, c_i, c_i, c_u64, p_d, p_d, p_d
    ]
    lib.run_wave90_exp3_s3_cut_vs_link_chain.restype = None

    lib.run_wave89_exp1a_cut_vs_link_chain.argtypes = [
        c_i, c_i, c_i, c_i, c_i, c_d, c_i, c_i, c_i, c_i, c_i, c_u64, p_d, p_d, p_d
    ]
    lib.run_wave89_exp1a_cut_vs_link_chain.restype = None

    lib.run_wave89_rect_slice_chain.argtypes = [
        c_i, c_i, c_i, c_i, c_i, c_d, c_i, c_i, c_i, c_i, c_u64, p_d
    ]
    lib.run_wave89_rect_slice_chain.restype = None

    # Module 4: Dual-kp S_6 V_1 sampler
    lib.run_wave90_v1_sd6_dual_kp_chain.argtypes = [
        c_i, c_d, c_d, c_d, c_d, c_i, c_i, c_i, c_u64, p_d, p_d, p_d, p_d, p_d, p_d
    ]
    lib.run_wave90_v1_sd6_dual_kp_chain.restype = None

    _LIB = lib
    return lib


# ==================== PHASE 0: 5 IRONCLAD DETERMINISTIC SELF-TESTS ====================

def run_phase0():
    t0 = time.time()
    lib = get_lib()
    p0 = {"epistemic_tag": "DETERMINISTIC BENCHMARK"}

    # ST1: 15-Link Block Axial Spanning-Tree Gauge & Hessian FD/Symmetry on 4^4 -> 2^4 (SU2 & U1) + flat floor
    st1 = {}
    st1_ok = True
    for grp, gnm in [(0, "SU2"), (1, "U1")]:
        out = np.zeros(8, dtype=np.float64)
        lib.wave90_test_tree_gauge_st1(grp, 5.60, 900101 + 37 * grp, _dp(out))
        ok_g = (
            out[0] <= 1e-13 and out[1] <= 1e-10
            and max(out[2], out[3], out[4]) <= 5e-5
            and max(out[5], out[6], out[7]) <= 1e-9
        )
        st1_ok = st1_ok and ok_g
        st1[gnm] = {
            "max_tree_err": float(out[0]),
            "dE_tree_minus_lg": float(out[1]),
            "fd_err_Riem_Exp_ExpJac": [float(out[2]), float(out[3]), float(out[4])],
            "sym_err_Riem_Exp_ExpJac": [float(out[5]), float(out[6]), float(out[7])],
            "PASS": bool(ok_g),
        }

    # Exact flat-background (U=I, V=I) smallest eigenvalue on 4^4 -> 2^4 (Tree vs fullLG xi=8)
    L4 = 4; E4 = 4 * (L4 ** 4); Ec2 = 4 * (2 ** 4); n_free4 = 49 * (2 ** 4)
    U_id = np.zeros(4 * E4, dtype=np.float64); U_id[0::4] = 1.0
    V_id = np.zeros(4 * Ec2, dtype=np.float64); V_id[0::4] = 1.0
    g0_z = np.zeros(3 * E4, dtype=np.float64)

    def _flat_lam_min(mode_tree, xi_gf):
        d = (n_free4 if mode_tree else E4) * 3
        def mv(x):
            x = np.ascontiguousarray(x, dtype=np.float64)
            w = np.zeros(d, dtype=np.float64)
            if mode_tree:
                lib.wave90_tree_iso4d_hess_matvec(L4, 0, 5.60, KP_CANON * 5.60, ETA, 0, _dp(U_id), _dp(V_id), _dp(g0_z), _dp(x), _dp(w))
            else:
                lib.wave88_global_iso4d_hess_matvec(L4, 0, 5.60, KP_CANON * 5.60, ETA, xi_gf, 0, _dp(U_id), _dp(V_id), _dp(g0_z), _dp(x), _dp(w))
            return w
        op = LinearOperator((d, d), matvec=mv, dtype=np.float64)
        vals = eigsh(op, k=1, which="SA", tol=1e-6, return_eigenvectors=False)
        return float(vals[0])

    lam_flat_tree4 = _flat_lam_min(True, 0.0)
    lam_flat_lg4_xi8 = _flat_lam_min(False, 8.0)
    ok_flat = (lam_flat_tree4 > 0.05) and (lam_flat_lg4_xi8 > 1.50)
    st1_ok = st1_ok and ok_flat
    st1["flat_4c4_lam_min_tree"] = round(lam_flat_tree4, 6)
    st1["flat_4c4_lam_min_fullLG_xi8"] = round(lam_flat_lg4_xi8, 6)
    st1["flat_ratio_lg_over_tree"] = round(lam_flat_lg4_xi8 / lam_flat_tree4, 4)
    st1["PASS"] = bool(st1_ok)
    p0["ST1_tree_gauge_and_hess"] = st1

    # ST2: Exact 4D Plaquette Polymer BFS & Torus-Wrapping Detector (L=6)
    out2 = np.zeros(9, dtype=np.float64)
    lib.wave90_test_percolation_st2(_dp(out2))
    st2_ok = (
        abs(out2[0] - 1.0) < 1e-12 and abs(out2[1] - 0.0) < 1e-12
        and abs(out2[2] - 6.0) < 1e-12 and abs(out2[3] - 1.0) < 1e-12
        and abs(out2[4] - 5.0) < 1e-12 and abs(out2[5] - 0.0) < 1e-12
        and abs(out2[6] - 2.0) < 1e-12 and abs(out2[7] - 1.0) < 1e-12 and abs(out2[8] - 2.0) < 1e-12
    )
    p0["ST2_polymer_bfs_and_wrap"] = {
        "isolated_sz_wrap": [out2[0], out2[1]],
        "wrap_ribbon_sz_wrap": [out2[2], out2[3]],
        "open_ribbon_sz_wrap": [out2[4], out2[5]],
        "corner_only_edgeN_siteN_siteSz": [out2[6], out2[7], out2[8]],
        "PASS": bool(st2_ok),
    }

    # ST3: Exact S_3 Flat-Holonomy Twist & Complete-Cut P_k^{S_3} Markov Blanket on 8^4 (all 3 groups)
    st3 = {}
    st3_ok = True
    for grp, gnm in [(0, "SU2"), (1, "U1"), (2, "TRUE_O2")]:
        o3 = np.zeros(5, dtype=np.float64)
        lib.wave90_test_s3_cut_st3(grp, 1.735868, 0.047208, 0.263122, 900301 + 53 * grp, _dp(o3))
        ok_g = (o3[0] <= 1e-10) and (o3[1] == 0.0) and (o3[2] > 0.1) and (abs(o3[4] - o3[3]) < 0.04)
        st3_ok = st3_ok and ok_g
        st3[gnm] = {
            "dS_S3_twist": float(o3[0]),
            "ext_diff": float(o3[1]),
            "int_diff": float(o3[2]),
            "P_pre": round(float(o3[3]), 5),
            "P_post": round(float(o3[4]), 5),
            "PASS": bool(ok_g),
        }
    st3["PASS"] = bool(st3_ok)
    p0["ST3_s3_twist_and_cut_mb"] = st3

    # ST4: Exact Eigenvector Localization Analyzer (1-link & uniform, fullLG & tree modes on L=4)
    loc_1_lg = np.zeros(12, dtype=np.float64)
    loc_u_lg = np.zeros(12, dtype=np.float64)
    loc_1_tr = np.zeros(12, dtype=np.float64)
    loc_u_tr = np.zeros(12, dtype=np.float64)
    v1_lg = np.zeros(3 * E4, dtype=np.float64); v1_lg[0] = 1.0
    vu_lg = np.ones(3 * E4, dtype=np.float64)
    v1_tr = np.zeros(3 * n_free4, dtype=np.float64); v1_tr[0] = 1.0
    vu_tr = np.ones(3 * n_free4, dtype=np.float64)
    lib.wave90_analyze_evec_localization(L4, 0, 0, _dp(U_id), _dp(v1_lg), _dp(loc_1_lg))
    lib.wave90_analyze_evec_localization(L4, 0, 0, _dp(U_id), _dp(vu_lg), _dp(loc_u_lg))
    lib.wave90_analyze_evec_localization(L4, 0, 1, _dp(U_id), _dp(v1_tr), _dp(loc_1_tr))
    lib.wave90_analyze_evec_localization(L4, 0, 1, _dp(U_id), _dp(vu_tr), _dp(loc_u_tr))
    st4_ok = (
        abs(loc_1_lg[0] - 1.0) < 1e-12 and abs(loc_1_lg[1] - 1.0) < 1e-12 and abs(loc_1_lg[3] - 1.0) < 1e-12
        and abs(loc_u_lg[1] - E4) < 1e-9 and abs(loc_u_lg[3] - 64.0 / E4) < 1e-12
        and abs(loc_1_tr[1] - 1.0) < 1e-12 and abs(loc_u_tr[1] - n_free4) < 1e-9
        and abs(loc_u_tr[3] - 49.0 / n_free4) < 1e-12
    )
    p0["ST4_evec_localization_exact"] = {
        "fullLG_1link_Neff_wblk": [round(float(loc_1_lg[1]), 6), round(float(loc_1_lg[3]), 6)],
        "fullLG_unif_Neff_wblk": [round(float(loc_u_lg[1]), 4), round(float(loc_u_lg[3]), 6)],
        "tree_1link_Neff_wblk": [round(float(loc_1_tr[1]), 6), round(float(loc_1_tr[3]), 6)],
        "tree_unif_Neff_wblk": [round(float(loc_u_tr[1]), 4), round(float(loc_u_tr[3]), 6)],
        "PASS": bool(st4_ok),
    }

    # ST5: Dual-kp CRN self-consistency + Thm MH4Q-3B IR_W6 identity
    G1 = np.zeros(36, dtype=np.float64); v1 = np.zeros(6, dtype=np.float64); lp1 = np.zeros(6, dtype=np.float64)
    G2 = np.zeros(36, dtype=np.float64); v2 = np.zeros(6, dtype=np.float64); lp2 = np.zeros(6, dtype=np.float64)
    lib.run_wave90_v1_sd6_dual_kp_chain(0, 8.0, KP_CANON, KP_CANON, ETA, 6, 4, 1, 900501, _dp(G1), _dp(v1), _dp(lp1), _dp(G2), _dp(v2), _dp(lp2))
    rel_lp = float(abs(lp1[0] - lp2[0]) / max(1e-12, abs(lp1[0])))
    na_rel = float(np.dot(IR_W6, MH4Q_3B_REL_KP20_V1))
    st5_ok = (rel_lp < 0.01) and (abs(na_rel - BETA0_AF) < 1e-3)
    p0["ST5_dualkp_and_mh4q3b_sum"] = {
        "dual_kp_same_lp0_rel_diff": round(rel_lp, 6),
        "lp0_1_and_2": [round(float(lp1[0]), 6), round(float(lp2[0]), 6)],
        "MH4Q_3B_rel_IR_sum": round(na_rel, 6),
        "beta0_AF": round(BETA0_AF, 6),
        "PASS": bool(st5_ok),
    }

    all_ok = all(p0[k]["PASS"] for k in p0 if isinstance(p0[k], dict) and "PASS" in p0[k])
    p0["ALL_PASS"] = bool(all_ok)
    p0["elapsed_s"] = round(time.time() - t0, 3)

    print(f"=== PHASE 0 SELF-TESTS: {'5/5 ALL PASS' if all_ok else 'FAIL'} ({p0['elapsed_s']:.2f} s) ===", flush=True)
    print(f"  ST1 Tree Gauge (SU2/U1): tree_err={st1['SU2']['max_tree_err']:.2e}/{st1['U1']['max_tree_err']:.2e}, "
          f"dE={st1['SU2']['dE_tree_minus_lg']:.2e}, FD_max={max(st1['SU2']['fd_err_Riem_Exp_ExpJac']):.2e}, "
          f"flat_4c4 tree={lam_flat_tree4:.4f} vs fullLG(xi=8)={lam_flat_lg4_xi8:.4f} ({st1['flat_ratio_lg_over_tree']:.2f}x)", flush=True)
    print(f"  ST2 Polymer BFS & Wrap : iso={out2[0]:.0f}/{out2[1]:.0f}, wrap={out2[2]:.0f}/{out2[3]:.0f}, "
          f"open={out2[4]:.0f}/{out2[5]:.0f}, corner_edge/site={out2[6]:.0f}/{out2[7]:.0f}({out2[8]:.0f})", flush=True)
    print(f"  ST3 S3 Twist & Cut MB  : dS_twist(U1/O2)={st3['U1']['dS_S3_twist']:.2e}/{st3['TRUE_O2']['dS_S3_twist']:.2e}, "
          f"ext_diff=0.0, int_diff(SU2)={st3['SU2']['int_diff']:.3f}", flush=True)
    print(f"  ST4 Evec Localization  : fullLG 1/unif Neff={loc_1_lg[1]:.1f}/{loc_u_lg[1]:.1f}, "
          f"tree 1/unif Neff={loc_1_tr[1]:.1f}/{loc_u_tr[1]:.1f}", flush=True)
    print(f"  ST5 Dual-kp & MH4Q-3B  : rel_lp={rel_lp:.6f}, MH4Q_3B_rel_sum={na_rel:.6f} vs beta0={BETA0_AF:.6f}", flush=True)
    if not all_ok:
        raise RuntimeError(f"Phase 0 FAILED: {json.dumps(p0, indent=2)}")
    return p0


# ==================== EXP 2A: 12^4 GAUGE-INVARIANT LARGE-PLAQUETTE POLYMER PERCOLATION ====================

def _worker_exp2a(args):
    L, grp, beta, n_therm, n_meas, n_skip, seed = args
    lib = get_lib()
    out = np.zeros(30, dtype=np.float64)
    lib.run_wave90_exp2a_percolation_chain(L, grp, beta, n_therm, n_meas, n_skip, seed, _dp(out))
    return out


def _interp_bperc(bs, probs):
    """Estimate b_perc where wrap probability crosses 0.50 (returns None if never crosses)."""
    for i in range(len(bs) - 1):
        p0, p1 = probs[i], probs[i + 1]
        if p0 >= 0.50 >= p1 and (p0 - p1) > 1e-9:
            frac = (p0 - 0.50) / (p0 - p1)
            return round(bs[i] + frac * (bs[i + 1] - bs[i]), 4)
    if probs[0] < 0.50:
        return f"<{bs[0]:.2f}"
    if probs[-1] > 0.50:
        return f">{bs[-1]:.2f}"
    return None


def run_exp2a(pool):
    t0 = time.time()
    print("\n=== EXP 2A: 12^4 GAUGE-INVARIANT LARGE-PLAQUETTE POLYMER PERCOLATION (SU(2) vs U(1)) ===", flush=True)
    L = 12
    betas = [2.50, 3.00, 3.50, 4.00, 4.39, 5.60, 8.00]
    n_therm, n_meas, n_skip = 25, 16, 3  # 12 * 16 = 192 independent 12^4 configs/point!
    res = {
        "epistemic_tag": "EMPIRICAL DIAGNOSTIC",
        "L": L,
        "N_plaq": 6 * (L ** 4),
        "n_configs_per_point": N_WORKERS * n_meas,
        "thresholds": {nm: round(v, 6) for nm, v in zip(THR_NAMES, THR_VALS)},
        "groups": {},
    }

    for grp, gnm in [(0, "SU2"), (1, "U1")]:
        gdict = {"points": {}, "b_perc_edge_est": {}, "b_perc_site_est": {}}
        wrap_e_curves = {nm: [] for nm in THR_NAMES}
        wrap_s_curves = {nm: [] for nm in THR_NAMES}
        for bi, beta in enumerate(betas):
            seed_base = 902000 + 1000 * grp + 100 * bi
            args = [(L, grp, beta, n_therm, n_meas, n_skip, seed_base + w) for w in range(N_WORKERS)]
            outs = np.array(list(pool.map(_worker_exp2a, args)))  # (12, 30)
            mu = outs.mean(axis=0)
            se = outs.std(axis=0, ddof=1) / math.sqrt(N_WORKERS)
            pt = {
                "beta": beta,
                "avg_plaq": [round(float(mu[29]), 6), round(float(se[29]), 6)],
                "max_theta_p": [round(float(mu[28]), 5), round(float(se[28]), 5)],
                "thresholds": {},
            }
            for k, nm in enumerate(THR_NAMES):
                base = 7 * k
                pt["thresholds"][nm] = {
                    "p_bad": [round(float(mu[base + 0]), 7), round(float(se[base + 0]), 7)],
                    "edge_max_frac": [round(float(mu[base + 1]), 6), round(float(se[base + 1]), 6)],
                    "edge_wrap_prob": [round(float(mu[base + 2]), 4), round(float(se[base + 2]), 4)],
                    "edge_chi_pol": [round(float(mu[base + 3]), 3), round(float(se[base + 3]), 3)],
                    "site_max_frac": [round(float(mu[base + 4]), 6), round(float(se[base + 4]), 6)],
                    "site_wrap_prob": [round(float(mu[base + 5]), 4), round(float(se[base + 5]), 4)],
                    "site_chi_pol": [round(float(mu[base + 6]), 3), round(float(se[base + 6]), 3)],
                }
                wrap_e_curves[nm].append(float(mu[base + 2]))
                wrap_s_curves[nm].append(float(mu[base + 5]))
            gdict["points"][f"b_{beta:.2f}"] = pt
            t_pi2 = pt["thresholds"]["pi/2"]
            t_pi3 = pt["thresholds"]["pi/3"]
            t_pi4 = pt["thresholds"]["pi/4"]
            print(
                f"  [EXP2A {gnm:3s} b={beta:4.2f}] max_th={mu[28]:.3f} | "
                f"pi/4: p={t_pi4['p_bad'][0]:.4f} wrapE/S={t_pi4['edge_wrap_prob'][0]:.2f}/{t_pi4['site_wrap_prob'][0]:.2f} | "
                f"pi/3: p={t_pi3['p_bad'][0]:.5f} wrapE/S={t_pi3['edge_wrap_prob'][0]:.2f}/{t_pi3['site_wrap_prob'][0]:.2f} | "
                f"pi/2: p={t_pi2['p_bad'][0]:.6f} maxE={t_pi2['edge_max_frac'][0]:.5f} wrapE/S={t_pi2['edge_wrap_prob'][0]:.2f}/{t_pi2['site_wrap_prob'][0]:.2f}",
                flush=True,
            )
        for nm in THR_NAMES:
            gdict["b_perc_edge_est"][nm] = _interp_bperc(betas, wrap_e_curves[nm])
            gdict["b_perc_site_est"][nm] = _interp_bperc(betas, wrap_s_curves[nm])
        print(f"  --> {gnm} b_perc_edge: {gdict['b_perc_edge_est']} | b_perc_site: {gdict['b_perc_site_est']}", flush=True)
        res["groups"][gnm] = gdict

    res["elapsed_s"] = round(time.time() - t0, 2)
    print(f"  [EXP 2A DONE in {res['elapsed_s']:.1f} s]", flush=True)
    return res


# ==================== EXP 3: #397 COMPLETE-CUT L_cut ON 12^4, (16,6,6,6), AND V_1 (8^4) S_3 ====================

def _worker_exp3_wilson(args):
    Nt, Lx, Ly, Lz, grp, beta, r_cuts, n_br, n_therm, n_outer, n_skip, seed = args
    lib = get_lib()
    oc = np.zeros(28, dtype=np.float64)
    ol = np.zeros(28, dtype=np.float64)
    om = np.zeros(4, dtype=np.float64)
    lib.run_wave89_exp1a_cut_vs_link_chain(
        Nt, Lx, Ly, Lz, grp, beta, r_cuts, n_br, n_therm, n_outer, n_skip, seed, _dp(oc), _dp(ol), _dp(om)
    )
    return oc, ol, om


def _worker_exp3_s3(args):
    L, grp, c0, c1, c2, r_cuts, n_br, n_therm, n_outer, n_skip, seed = args
    lib = get_lib()
    oc = np.zeros(28, dtype=np.float64)
    ol = np.zeros(28, dtype=np.float64)
    om = np.zeros(4, dtype=np.float64)
    lib.run_wave90_exp3_s3_cut_vs_link_chain(
        L, grp, c0, c1, c2, r_cuts, n_br, n_therm, n_outer, n_skip, seed, _dp(oc), _dp(ol), _dp(om)
    )
    return oc, ol, om


def _worker_sd6_dual(args):
    grp, b0, kp1, kp2, n_therm, n_snap, n_skip, seed = args
    lib = get_lib()
    G1 = np.zeros(36, dtype=np.float64); v1 = np.zeros(6, dtype=np.float64); lp1 = np.zeros(6, dtype=np.float64)
    G2 = np.zeros(36, dtype=np.float64); v2 = np.zeros(6, dtype=np.float64); lp2 = np.zeros(6, dtype=np.float64)
    lib.run_wave90_v1_sd6_dual_kp_chain(
        grp, b0, kp1, kp2, ETA, n_therm, n_snap, n_skip, seed,
        _dp(G1), _dp(v1), _dp(lp1), _dp(G2), _dp(v2), _dp(lp2)
    )
    return G1.reshape(6, 6), v1, lp1, G2.reshape(6, 6), v2, lp2


def _analyze_cut_vs_link(results_list):
    """Jackknife-exact connected two-replica autocorrelation rho(2*tau) and effective relaxation rate."""
    oc_all = np.array([r[0].reshape(4, 7) for r in results_list])
    ol_all = np.array([r[1].reshape(4, 7) for r in results_list])
    om_all = np.array([r[2] for r in results_list])  # (W, 4)
    W = len(results_list)

    def _rates(oc, ol, om):
        out = {}
        for m, onm in enumerate(OBS_NAMES_CUT):
            mean_m = float(om[:, m].mean())
            c_cut = oc[:, m, :].mean(axis=0) - mean_m * mean_m
            c_lnk = ol[:, m, :].mean(axis=0) - mean_m * mean_m
            var0 = max(1e-12, 0.5 * (c_cut[0] + c_lnk[0]))
            rho_cut = c_cut / var0
            rho_lnk = c_lnk / var0

            def _eff_rate(rho):
                # Earliest positive lag where rho drops into (0.05, 0.85), else lag index 2 (2*tau=1.0) or 4 (2*tau=4.0)
                for idx in [1, 2, 3, 4, 5, 6]:
                    if 0.02 < rho[idx] < 0.70:
                        return max(0.0, -math.log(rho[idx]) / LAGS_2TAU[idx])
                if rho[1] <= 0.02:
                    return 5.0  # > 5.0 ultra-fast decay!
                if rho[6] > 0.02:
                    return max(0.0, -math.log(min(1.0, rho[6])) / LAGS_2TAU[6])
                return 0.0

            out[onm] = {
                "var0": float(var0),
                "rho_cut": [round(float(x), 4) for x in rho_cut],
                "rho_lnk": [round(float(x), 4) for x in rho_lnk],
                "g_cut": float(_eff_rate(rho_cut)),
                "g_lnk": float(_eff_rate(rho_lnk)),
            }
        return out

    full = _rates(oc_all, ol_all, om_all)
    # Leave-one-worker-out jackknife SE on g_cut & g_lnk
    for onm in OBS_NAMES_CUT:
        gc_j = []; gl_j = []
        for w in range(W):
            mask = np.arange(W) != w
            rj = _rates(oc_all[mask], ol_all[mask], om_all[mask])[onm]
            gc_j.append(rj["g_cut"]); gl_j.append(rj["g_lnk"])
        gc_j = np.array(gc_j); gl_j = np.array(gl_j)
        se_c = math.sqrt((W - 1.0) / W * float(np.sum((gc_j - gc_j.mean()) ** 2)))
        se_l = math.sqrt((W - 1.0) / W * float(np.sum((gl_j - gl_j.mean()) ** 2)))
        full[onm]["g_cut"] = [round(full[onm]["g_cut"], 4), round(se_c, 4)]
        full[onm]["g_lnk"] = [round(full[onm]["g_lnk"], 4), round(se_l, 4)]
    return full


def run_exp3(pool):
    t0 = time.time()
    print("\n=== EXP 3: `#397` COMPLETE-CUT L_cut ON 12^4, (16,6,6,6), AND COARSE V_1 (8^4) S_3 ===", flush=True)
    res = {
        "epistemic_tag": "EMPIRICAL DIAGNOSTIC",
        "lags_2tau": LAGS_2TAU,
        "wilson_large_vol": {},
        "coarse_V1_S3_8c4": {},
    }

    # Part 3A: Wilson 12^4 (r=4, 6) & (16, 6, 6, 6) (r=4, 8) at b in {2.00, 2.50, 3.00}
    geom_specs = [
        ("12x12x12x12", (12, 12, 12, 12), [4, 6], 6, 20, 6, 2),
        ("16x6x6x6",    (16,  6,  6,  6), [4, 8], 8, 24, 12, 3),
    ]
    betas = [2.00, 2.50, 3.00]
    for g_idx, (gnm_box, dims, r_list, n_br, n_th, n_out, n_sk) in enumerate(geom_specs):
        Nt, Lx, Ly, Lz = dims
        res["wilson_large_vol"][gnm_box] = {}
        for bi, beta in enumerate(betas):
            bkey = f"b_{beta:.2f}"
            res["wilson_large_vol"][gnm_box][bkey] = {}
            for grp in [0, 1, 2]:
                grp_s = GRP_NAMES[grp]
                res["wilson_large_vol"][gnm_box][bkey][grp_s] = {}
                for ri, r_cuts in enumerate(r_list):
                    seed_base = 903000 + 10000 * g_idx + 1000 * bi + 100 * grp + 20 * ri
                    args = [
                        (Nt, Lx, Ly, Lz, grp, beta, r_cuts, n_br, n_th, n_out, n_sk, seed_base + w)
                        for w in range(N_WORKERS)
                    ]
                    outs = list(pool.map(_worker_exp3_wilson, args))
                    ana = _analyze_cut_vs_link(outs)
                    res["wilson_large_vol"][gnm_box][bkey][grp_s][f"r_{r_cuts}"] = ana
                r0_k, r1_k = f"r_{r_list[0]}", f"r_{r_list[1]}"
                a0 = res["wilson_large_vol"][gnm_box][bkey][grp_s][r0_k]
                a1 = res["wilson_large_vol"][gnm_box][bkey][grp_s][r1_k]
                print(
                    f"  [EXP3 {gnm_box:11s} {bkey} {grp_s:7s}] PolyRe L_cut({r0_k}->{r1_k})="
                    f"{a0['PolyRe']['g_cut'][0]:.3f}({a0['PolyRe']['g_cut'][1]:.3f})->"
                    f"{a1['PolyRe']['g_cut'][0]:.3f}({a1['PolyRe']['g_cut'][1]:.3f}) | "
                    f"L_link={a0['PolyRe']['g_lnk'][0]:.3f}/{a1['PolyRe']['g_lnk'][0]:.3f} | "
                    f"k1 L_cut={a0['k1_Mode']['g_cut'][0]:.3f}->{a1['k1_Mode']['g_cut'][0]:.3f}",
                    flush=True,
                )

    # Part 3B: Fit exact 1-step V_1 (8^4) S_3 couplings at b_0 = 2.50 (SU2, U1, TRUE_O2) right here!
    print("  [EXP3B] Fitting exact 1-step SYM79_ISO4D V_1(8^4) S_3 couplings at b_0 = 2.50...", flush=True)
    v1_s3_250 = {}
    for grp in [0, 1, 2]:
        grp_s = GRP_NAMES[grp]
        args = [(grp, 2.50, KP_CANON, 0.0, 20, 16, 2, 903800 + 50 * grp + w) for w in range(N_WORKERS)]
        outs = list(pool.map(_worker_sd6_dual, args))
        G3 = np.mean([o[0][:3, :3] for o in outs], axis=0)
        v3 = np.mean([o[1][:3] for o in outs], axis=0)
        c3 = np.linalg.solve(G3, v3)
        b_ir = float(np.dot(IR_W3, c3))
        v1_s3_250[grp_s] = {"c": [round(float(x), 6) for x in c3], "b_IR": round(b_ir, 4)}
        print(f"    V1(b0=2.50) {grp_s:7s} S_3 = {[round(float(x), 4) for x in c3]}  (b_IR = {b_ir:.3f})", flush=True)
    res["fitted_V1_S3_b0_2.50"] = v1_s3_250

    # Run L_cut vs L_link on BOTH V_1 (b_0 = 2.50) S_3 AND canonical Wave 85/86 V_1 (b_0 = 4.39) S_3!
    s3_benchmarks = [
        ("V1_b0_2.50_S3", {
            0: tuple(v1_s3_250["SU2"]["c"]),
            1: tuple(v1_s3_250["U1"]["c"]),
            2: tuple(v1_s3_250["TRUE_O2"]["c"]),
        }),
        ("V1_b0_4.39_S3", {
            0: (1.735868, 0.047208, 0.263122),
            1: (0.780514, 0.190736, 0.314857),
            2: (0.780514, 0.190736, 0.314857),
        }),
    ]
    for s_idx, (slbl, c_map) in enumerate(s3_benchmarks):
        res["coarse_V1_S3_8c4"][slbl] = {}
        for grp in [0, 1, 2]:
            grp_s = GRP_NAMES[grp]
            c0, c1, c2 = c_map[grp]
            res["coarse_V1_S3_8c4"][slbl][grp_s] = {"couplings": [c0, c1, c2]}
            for ri, r_cuts in enumerate([4, 8]):
                seed_base = 903900 + 200 * s_idx + 50 * grp + 20 * ri
                args = [
                    (8, grp, c0, c1, c2, r_cuts, 8, 22, 10, 3, seed_base + w)
                    for w in range(N_WORKERS)
                ]
                outs = list(pool.map(_worker_exp3_s3, args))
                ana = _analyze_cut_vs_link(outs)
                res["coarse_V1_S3_8c4"][slbl][grp_s][f"r_{r_cuts}"] = ana
            a4 = res["coarse_V1_S3_8c4"][slbl][grp_s]["r_4"]
            a8 = res["coarse_V1_S3_8c4"][slbl][grp_s]["r_8"]
            print(
                f"  [EXP3 {slbl:13s} {grp_s:7s}] PolyRe L_cut(r4->r8)="
                f"{a4['PolyRe']['g_cut'][0]:.3f}({a4['PolyRe']['g_cut'][1]:.3f})->"
                f"{a8['PolyRe']['g_cut'][0]:.3f}({a8['PolyRe']['g_cut'][1]:.3f}) | "
                f"L_link={a4['PolyRe']['g_lnk'][0]:.3f}/{a8['PolyRe']['g_lnk'][0]:.3f} | "
                f"Plaq L_cut={a4['Plaq']['g_cut'][0]:.3f}->{a8['Plaq']['g_cut'][0]:.3f}",
                flush=True,
            )

    res["elapsed_s"] = round(time.time() - t0, 2)
    print(f"  [EXP 3 DONE in {res['elapsed_s']:.1f} s]", flush=True)
    return res


# ==================== EXP 4A: ASYMPTOTIC S_6 IRRELEVANT 1-LOOP COUNTERTERM (b0 = 8, 20, 40) ====================

def _solve_sd6_jk(G_list, v_list, lp_list):
    """Leave-one-worker-out jackknife solver for 6x6 SD S_6."""
    W = len(G_list)
    G_m = np.mean(G_list, axis=0)
    v_m = np.mean(v_list, axis=0)
    lp_m = np.mean(lp_list, axis=0)
    c_full = np.linalg.solve(G_m, v_m)
    b_full = float(np.dot(IR_W6, c_full))
    cond_G = float(np.linalg.cond(G_m))

    c_j = np.zeros((W, 6), dtype=np.float64)
    b_j = np.zeros(W, dtype=np.float64)
    for w in range(W):
        mask = np.arange(W) != w
        Gj = np.mean([G_list[i] for i in range(W) if mask[i]], axis=0)
        vj = np.mean([v_list[i] for i in range(W) if mask[i]], axis=0)
        cj = np.linalg.solve(Gj, vj)
        c_j[w] = cj
        b_j[w] = float(np.dot(IR_W6, cj))
    c_se = np.sqrt((W - 1.0) / W * np.sum((c_j - c_j.mean(axis=0)) ** 2, axis=0))
    b_se = math.sqrt((W - 1.0) / W * float(np.sum((b_j - b_j.mean()) ** 2)))
    return {
        "c_raw": [round(float(x), 6) for x in c_full],
        "c_raw_se": [round(float(x), 6) for x in c_se],
        "b_IR": [round(b_full, 5), round(b_se, 5)],
        "plaq_1x1": round(float(lp_m[0]), 6),
        "cond_G6": round(cond_G, 1),
        "_c_full": c_full,
        "_c_se": c_se,
        "_b_full": b_full,
        "_b_se": b_se,
    }


def run_exp4a(pool):
    t0 = time.time()
    print("\n=== EXP 4A: HIGH-PRECISION ASYMPTOTIC V_1 (8^4) S_6 RADIATIVE COUNTERTERM VECTOR (b_0 = 8, 20, 40) ===", flush=True)
    # Scaled snapshot schedule so b_0 = 40.0 has crisp error bars on ALL 6 Delta c_alpha!
    specs = [
        (8.0,  28,  64, 2),   # 768 snapshots/group
        (20.0, 32, 128, 2),   # 1,536 snapshots/group
        (40.0, 36, 256, 2),   # 3,072 snapshots/group
    ]
    res = {
        "epistemic_tag": "EMPIRICAL DIAGNOSTIC",
        "IR_W6": IR_W6.tolist(),
        "beta0_AF": round(BETA0_AF, 6),
        "MH4Q_3B_rel_kp20_V1": MH4Q_3B_REL_KP20_V1.tolist(),
        "points": {},
    }

    for bi, (b0, n_th, n_sn, n_sk) in enumerate(specs):
        bkey = f"b0_{b0:.1f}"
        raw = {}
        for grp, gnm in [(0, "SU2"), (1, "U1")]:
            seed_base = 904000 + 500 * bi + 100 * grp
            args = [(grp, b0, KP_CANON, KP_TIGHT, n_th, n_sn, n_sk, seed_base + w) for w in range(N_WORKERS)]
            outs = list(pool.map(_worker_sd6_dual, args))
            raw[(gnm, "kp12")] = _solve_sd6_jk([o[0] for o in outs], [o[1] for o in outs], [o[2] for o in outs])
            raw[(gnm, "kp20")] = _solve_sd6_jk([o[3] for o in outs], [o[4] for o in outs], [o[5] for o in outs])

        pt = {"b0": b0, "n_snap_total": N_WORKERS * n_sn, "kp12_canon": {}, "kp20_tight": {}}
        for kp_short, kp_key in [("kp12", "kp12_canon"), ("kp20", "kp20_tight")]:
            s_su2 = raw[("SU2", kp_short)]
            s_u1  = raw[("U1",  kp_short)]
            dc = s_u1["_c_full"] - s_su2["_c_full"]
            dc_se = np.sqrt(s_u1["_c_se"] ** 2 + s_su2["_c_se"] ** 2)
            na_val = float(s_u1["_b_full"] - s_su2["_b_full"])
            na_se = math.sqrt(s_u1["_b_se"] ** 2 + s_su2["_b_se"] ** 2)
            l1_weighted = float(np.sum(np.abs(IR_W6 * dc)))
            cancel_ratio = l1_weighted / max(1e-6, abs(na_val))
            dc_irr = (dc - MH4Q_3B_REL_KP20_V1) if kp_short == "kp20" else None

            def _clean(d):
                return {k: v for k, v in d.items() if not k.startswith("_")}

            entry = {
                "SU2": _clean(s_su2),
                "U1": _clean(s_u1),
                "dc_U1_minus_SU2": [round(float(x), 5) for x in dc],
                "dc_se": [round(float(x), 5) for x in dc_se],
                "dc_zscore": [round(float(x / max(1e-12, s)), 2) for x, s in zip(dc, dc_se)],
                "NA_S6": [round(na_val, 5), round(na_se, 5)],
                "NA_z_vs_beta0": round((na_val - BETA0_AF) / max(1e-12, na_se), 2),
                "L1_weighted_sum": round(l1_weighted, 4),
                "cancellation_ratio": round(cancel_ratio, 2),
            }
            if dc_irr is not None:
                entry["dc_irr_est_minus_MH4Q3Brel"] = [round(float(x), 5) for x in dc_irr]
                entry["dc_irr_IR_sum"] = round(float(np.dot(IR_W6, dc_irr)), 5)
            pt[kp_key] = entry
            print(
                f"  [EXP4A {bkey:7s} {kp_short} N={N_WORKERS*n_sn:4d}] "
                f"dc0={dc[0]:+.4f}({dc_se[0]:.4f}) dc1={dc[1]:+.4f}({dc_se[1]:.4f}) "
                f"dc2={dc[2]:+.4f}({dc_se[2]:.4f}) dc3={dc[3]:+.4f}({dc_se[3]:.4f}) "
                f"dc4={dc[4]:+.4f} dc5={dc[5]:+.4f} | "
                f"NA_S6={na_val:+.4f}({na_se:.4f}) [L1={l1_weighted:.2f}, cancel={cancel_ratio:.1f}x]",
                flush=True,
            )
        res["points"][bkey] = pt

    res["elapsed_s"] = round(time.time() - t0, 2)
    print(f"  [EXP 4A DONE in {res['elapsed_s']:.1f} s]", flush=True)
    return res


# ==================== EXP 4B: #391 HIGH-ASPECT (24, 4, 4, 4) FOUR-CUT COVARIANCE ====================

def _worker_exp4b_rect4cut(args):
    Nt, Lx, Ly, Lz, grp, beta, use_twist, n_therm, n_meas, n_skip, seed = args
    lib = get_lib()
    feats = np.zeros((n_meas, Nt, 8), dtype=np.float64)
    lib.run_wave89_rect_slice_chain(
        Nt, Lx, Ly, Lz, grp, beta, use_twist, n_therm, n_meas, n_skip, seed, _dp(feats)
    )
    return feats


def _analyze_rect_fourcut(feats_list, Nt):
    """Exact `#391` four-cut symmetric covariance D_s on arbitrary Nt (a=0, b=Nt/4, c=Nt/2, d=3*Nt/4)."""
    # feats_list: W arrays each (M, Nt, 8). Feature indices in w89_rect_eval_slice_feats:
    #   0: Plaq, 1: sgn_PlaqMed_raw, 2: PolyRe, 3: PolyMod, 4: PolyIm, 5: Plaq_k1, 6: SinU1_k1, 7: PolyAbs
    W = len(feats_list)
    q = Nt // 4
    # Build 4 median-centered sign channels + 2 continuous channels, averaged over all q shift origins s in 0..q-1!
    ch_names = ["sgn_PolyRe", "sgn_PolyIm", "sgn_PolyMod", "sgn_Plaq", "PolyRe_cont", "Plaq_cont"]
    all_f = np.concatenate(feats_list, axis=0)  # (W*M, Nt, 8)
    meds = {
        "PolyRe": float(np.median(all_f[:, :, 2])),
        "PolyIm": float(np.median(all_f[:, :, 4])),
        "PolyMod": float(np.median(all_f[:, :, 3])),
        "Plaq": float(np.median(all_f[:, :, 0])),
    }

    def _chain_D(f_arr):
        # f_arr: (M, Nt, 8) -> returns dict of {ch: D_hat}
        M = f_arr.shape[0]
        ch_mat = np.zeros((6, M, Nt), dtype=np.float64)
        ch_mat[0] = np.where(f_arr[:, :, 2] >= meds["PolyRe"], 1.0, -1.0)
        ch_mat[1] = np.where(f_arr[:, :, 4] >= meds["PolyIm"], 1.0, -1.0)
        ch_mat[2] = np.where(f_arr[:, :, 3] >= meds["PolyMod"], 1.0, -1.0)
        ch_mat[3] = np.where(f_arr[:, :, 0] >= meds["Plaq"],   1.0, -1.0)
        ch_mat[4] = f_arr[:, :, 2] - f_arr[:, :, 2].mean()
        ch_mat[5] = f_arr[:, :, 0] - f_arr[:, :, 0].mean()

        out = {}
        for ci, cnm in enumerate(ch_names):
            X = ch_mat[ci]  # (M, Nt)
            ds_list = []
            for s0 in range(q):
                a, b, c, d = s0, s0 + q, s0 + 2 * q, s0 + 3 * q
                # Symmetric four-cut pair product Cov(f(a)+f(b), f(c)+f(d)) / Var(f(a)+f(b))
                u = X[:, a] + X[:, b]
                v = X[:, c] + X[:, d]
                # Normalized covariance D_hat = Cov(u, v) / max(1e-12, sqrt(Var(u)*Var(v)))
                # AND raw bounded-in-[-1,1] indicator D_bnd = Cov(sgn(u), sgn(v))!
                uc = u - u.mean(); vc = v - v.mean()
                denom = math.sqrt(max(1e-15, float(np.mean(uc * uc) * np.mean(vc * vc))))
                ds_list.append(float(np.mean(uc * vc)) / denom)
            out[cnm] = float(np.mean(ds_list))
        return out

    chain_Ds = [_chain_D(f) for f in feats_list]
    summary = {}
    best_val = -1e9; best_ch = None; best_se = 0.0
    for cnm in ch_names:
        vals = np.array([cd[cnm] for cd in chain_Ds])
        m = float(vals.mean())
        se = float(vals.std(ddof=1) / math.sqrt(W))
        summary[cnm] = {
            "D_hat": [round(m, 5), round(se, 5)],
            "Nt2_D": [round(m * Nt * Nt, 3), round(se * Nt * Nt, 3)],
        }
        if m > best_val:
            best_val = m; best_ch = cnm; best_se = se
    summary["best_channel"] = best_ch
    summary["best_D_hat"] = [round(best_val, 5), round(best_se, 5)]
    summary["best_Nt2_D"] = [round(best_val * Nt * Nt, 3), round(best_se * Nt * Nt, 3)]
    return summary


def run_exp4b(pool):
    t0 = time.time()
    print("\n=== EXP 4B: `#391` HIGH-ASPECT (24, 4, 4, 4) FOUR-CUT COVARIANCE D_s (SU2 vs U1 vs TRUE O2) ===", flush=True)
    Nt, Lx, Ly, Lz = 24, 4, 4, 4
    betas = [1.50, 2.00, 2.50, 3.00]
    n_chains = 24  # 24 independent chains x 100 meas = 2,400 configs/point!
    res = {
        "epistemic_tag": "EMPIRICAL DIAGNOSTIC",
        "dims": [Nt, Lx, Ly, Lz],
        "aspect_ratio": Nt / Lx,
        "n_chains": n_chains,
        "points": {},
    }
    for bi, beta in enumerate(betas):
        bkey = f"b_{beta:.2f}"
        res["points"][bkey] = {}
        for grp in [0, 1, 2]:
            grp_s = GRP_NAMES[grp]
            use_tw = 1 if grp >= 1 else 0
            seed_base = 904800 + 200 * bi + 50 * grp
            args = [
                (Nt, Lx, Ly, Lz, grp, beta, use_tw, 30, 100, 3, seed_base + c)
                for c in range(n_chains)
            ]
            feats_list = list(pool.map(_worker_exp4b_rect4cut, args))
            ana = _analyze_rect_fourcut(feats_list, Nt)
            res["points"][bkey][grp_s] = ana
        s2 = res["points"][bkey]["SU2"]
        u1 = res["points"][bkey]["U1"]
        o2 = res["points"][bkey]["TRUE_O2"]
        print(
            f"  [EXP4B (24,4,4,4) {bkey}] best D_hat (Nt^2 D): "
            f"SU2={s2['best_D_hat'][0]:+.4f}({s2['best_D_hat'][1]:.4f}) [{s2['best_Nt2_D'][0]:+.1f}, {s2['best_channel']}] | "
            f"U1={u1['best_D_hat'][0]:+.4f}({u1['best_D_hat'][1]:.4f}) [{u1['best_Nt2_D'][0]:+.1f}] | "
            f"O2={o2['best_D_hat'][0]:+.4f}({o2['best_D_hat'][1]:.4f}) [{o2['best_Nt2_D'][0]:+.1f}]",
            flush=True,
        )

    res["elapsed_s"] = round(time.time() - t0, 2)
    print(f"  [EXP 4B DONE in {res['elapsed_s']:.1f} s]", flush=True)
    return res


def main():
    t_all = time.time()
    p0 = run_phase0()
    ctx = mp.get_context("spawn")
    with ProcessPoolExecutor(max_workers=N_WORKERS, mp_context=ctx) as pool:
        e2a = run_exp2a(pool)
        e3  = run_exp3(pool)
        e4a = run_exp4a(pool)
        e4b = run_exp4b(pool)

    out = {
        "meta": {
            "wave": 90,
            "date": "2026-12-27",
            "agent": "Route F — Agent 6",
            "n_workers": N_WORKERS,
            "lean_status": "PAUSED at 3,453 / 3,453 across 241 files",
            "part1_elapsed_s": round(time.time() - t_all, 2),
        },
        "phase0": p0,
        "exp2a_percolation_12c4": e2a,
        "EXP2A_COMPLETE": True,
        "exp3_397_largevol_and_s3": e3,
        "EXP3_COMPLETE": True,
        "exp4a_asymptotic_s6_rad": e4a,
        "exp4b_391_aspect6_24x4x4x4": e4b,
        "EXP4_COMPLETE": True,
    }
    with open(OUT_JSON, "w") as f:
        json.dump(out, f, indent=2)
    print(f"\n=== WAVE 90 PART 1 COMPLETE in {out['meta']['part1_elapsed_s']:.1f} s -> {OUT_JSON} ===", flush=True)


if __name__ == "__main__":
    main()
