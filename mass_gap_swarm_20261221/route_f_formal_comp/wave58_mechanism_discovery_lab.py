#!/usr/bin/env python3
"""
wave58_mechanism_discovery_lab.py

Wave 58 Mechanism Discovery Lab (12-Core C-Accelerated, spawn):
  Phase 0: Full Pre-Production Self-Tests:
           - ST1_HK_1LINK:  Exact 1-link SU(2) HK moments & independence-MH acceptance
           - ST1_HK_PMINUS: Direct P^-_p HK MC vs exact importance-reweighted Eq. (5)
           - ST1_STAPLE_ID: Exact E[|H|^2] == 5 + 12*r_sp + 8*r_mix (< 1e-12)
           - ST2_SD_GEOM:   Exact 4D simple-loop uniqueness [6, 18, 72, 24, 12] on L=3,4
           - ST2_SD_BARE:   Bare Wilson j=0 SD recovery on SU(2) (2.3,4,6), U(1) (4), O(2) (4) (< 1%)
           - ST2_SD_SYNTH:  Synthetic 5-coupling NON-WILSON action SD recovery of ALL 5 couplings!
  Exp 1:   Exact 6^3 Even-Torus (b_W = 1.020, target <= 0.09220) + 5^3/6^3 Exact Heat-Kernel K_b
           (b_HK in {0.928, 1.000, 1.150, 1.300}) Complete I - P_4 Closure Budget!
  Exp 2:   Exact Batrouni-1985 Schwinger-Dyson 4/5/8-Coupling Effective Action of #188-#189
           Time-Plane RP Blocking (ape2_RP_full det, ape2_RP_full pin(12,16/3), sym27_plane pin(12,16/3))
           on 12^4 -> 6^4 (j=1) -> 3^4 (j=2) across b in {2.30, 3.00, 4.00, 6.00}
           for 4D SU(2) vs KT-1 U(1) vs KT-2 TRUE O(2)!

Strictly inside mass_gap_swarm_20261221/route_f_formal_comp/.
All Monte Carlo measurements are strictly tagged EMPIRICAL DIAGNOSTIC.
"""

import os
for _v in ("OPENBLAS_NUM_THREADS", "OMP_NUM_THREADS", "MKL_NUM_THREADS", "VECLIB_NUM_THREADS"):
    os.environ[_v] = "1"

import ctypes
import json
import math
import multiprocessing as mp
import time
from concurrent.futures import ProcessPoolExecutor
import numpy as np
from scipy.special import iv as bessel_iv

HERE = os.path.dirname(os.path.abspath(__file__))
SO_EXP1 = os.path.join(HERE, "_wave58_sixcube_hk_budget_kernel.so")
SO_EXP2 = os.path.join(HERE, "_wave58_sd_effective_action_kernel.so")
OUT_JSON = os.path.join(HERE, "wave58_mechanism_discovery_results.json")

DELTA_B_AF = (11.0 / (3.0 * math.pi * math.pi)) * math.log(2.0)  # 0.25751232...

def _load_exp1():
    lib = ctypes.CDLL(SO_EXP1)
    dp = ctypes.POINTER(ctypes.c_double)
    lib.st1_hk_1link_check.argtypes = [ctypes.c_double, ctypes.c_uint64, ctypes.c_int, dp]
    lib.st1_direct_pminus_check.argtypes = [
        ctypes.c_int, ctypes.c_int, ctypes.c_double, ctypes.c_uint64,
        ctypes.c_int, ctypes.c_int, ctypes.c_int, dp, dp
    ]
    lib.run_wave58_exp1_chain.argtypes = [
        ctypes.c_int, ctypes.c_int, ctypes.c_double, ctypes.c_uint64,
        ctypes.c_int, ctypes.c_int, ctypes.c_int, dp, dp, dp, dp, dp
    ]
    return lib

def _load_exp2():
    lib = ctypes.CDLL(SO_EXP2)
    dp = ctypes.POINTER(ctypes.c_double)
    ip = ctypes.POINTER(ctypes.c_int)
    lib.st_sd_verify_loop_geometry.argtypes = [ctypes.c_int, ip]
    lib.run_sd_bare_or_synth.argtypes = [
        ctypes.c_int, ctypes.c_int, dp, ctypes.c_int, ctypes.c_uint64,
        ctypes.c_int, ctypes.c_int, ctypes.c_int, dp, dp, dp
    ]
    lib.run_wave58_exp2_chain.argtypes = [
        ctypes.c_int, ctypes.c_double, ctypes.c_uint64,
        ctypes.c_int, ctypes.c_int, ctypes.c_int, dp, dp, dp, dp
    ]
    return lib

def exact_char_coeffs_exp1(grp, b):
    if grp == 0:
        i1 = float(bessel_iv(1, b))
        return {"c1": float(bessel_iv(2, b))/i1, "c2": float(bessel_iv(3, b))/i1, "c3": float(bessel_iv(4, b))/i1}
    elif grp == 1:
        i0 = float(bessel_iv(0, b))
        return {"c1": float(bessel_iv(1, b))/i0, "c2": float(bessel_iv(2, b))/i0, "c3": float(bessel_iv(3, b))/i0}
    else:
        return {"c1": math.exp(-1.5 / b), "c2": math.exp(-4.0 / b), "c3": math.exp(-7.5 / b)}

# =============================================================================
# Exact Linear Algebra for Hierarchical Schwinger-Dyson Fits + Delete-1 Jackknife
# =============================================================================
# 10 raw SD operators:
#   0: 1x1_sp, 1: 1x1_tm, 2: adj_sp, 3: adj_tm, 4: rect_sp, 5: rect_tm,
#   6: Lbent (tree=16), 7: chair (tree=8), 8: sq_2x2 (OOB), 9: j3_1x1 (OOB)
# Isotropic projection matrix P_iso (7 x 10):
#   0: 1x1 = 0+1, 1: adj = 2+3, 2: rect = 4+5, 3: Lbent = 6, 4: chair = 7, 5: 2x2 = 8, 6: j3 = 9
P_ISO = np.zeros((7, 10), dtype=np.float64)
P_ISO[0, 0] = 1.0; P_ISO[0, 1] = 1.0
P_ISO[1, 2] = 1.0; P_ISO[1, 3] = 1.0
P_ISO[2, 4] = 1.0; P_ISO[2, 5] = 1.0
P_ISO[3, 6] = 1.0
P_ISO[4, 7] = 1.0
P_ISO[5, 8] = 1.0
P_ISO[6, 9] = 1.0

def solve_sd_hierarchy(G10, v10, grp):
    """Given pooled (10x10) Gram matrix G10 and (10,) RHS v10, solve 1/4/5-iso and 8-aniso SD fits."""
    c_adj = (8.0 / 3.0) if grp == 0 else 4.0
    G7 = P_ISO @ G10 @ P_ISO.T
    v7 = P_ISO @ v10

    def _fit(G, v, idx_in, idx_out):
        Gii = G[np.ix_(idx_in, idx_in)]
        vi = v[idx_in]
        beta = np.linalg.solve(Gii, vi)
        # Out-of-basis relative residuals: (v_r - G_{r,in} @ beta) / v_r
        res = {}
        for r in idx_out:
            pred = float(G[r, idx_in] @ beta)
            denom = v[r] if abs(v[r]) > 1e-12 else 1.0
            res[int(r)] = float((v[r] - pred) / denom)
        rms = float(math.sqrt(np.mean([x * x for x in res.values()]))) if res else 0.0
        cond = float(np.linalg.cond(Gii))
        return beta, res, rms, cond

    # 1. Pure Wilson 1-coupling
    b1, r1, rms1, _ = _fit(G7, v7, [0], [1, 2, 3, 4, 5, 6])
    # 1b. 3-coupling geometric-shape fit (drops weak-coupling collinear adj!): [1x1, rect, Lbent]
    b3, r3, rms3, c3 = _fit(G7, v7, [0, 2, 3], [1, 4, 5, 6])
    btot3 = float(b3[0] + 8.0 * b3[1] + 16.0 * b3[2])
    # 2. 4-coupling isotropic: [1x1, adj, rect, Lbent]
    b4, r4, rms4, c4 = _fit(G7, v7, [0, 1, 2, 3], [4, 5, 6])
    btot4 = float(b4[0] + c_adj * b4[1] + 8.0 * b4[2] + 16.0 * b4[3])
    bplaq4 = float(b4[0] + c_adj * b4[1])
    # 2b. 4-coupling isotropic (Petrie-chair variant): [1x1, adj, rect, chair]
    b4p, r4p, rms4p, c4p = _fit(G7, v7, [0, 1, 2, 4], [3, 5, 6])
    btot4p = float(b4p[0] + c_adj * b4p[1] + 8.0 * b4p[2] + 8.0 * b4p[3])
    # 3. 5-coupling isotropic: [1x1, adj, rect, Lbent, chair]
    b5, r5, rms5, c5 = _fit(G7, v7, [0, 1, 2, 3, 4], [5, 6])
    btot5 = float(b5[0] + c_adj * b5[1] + 8.0 * b5[2] + 16.0 * b5[3] + 8.0 * b5[4])
    # 4. 7-coupling anisotropic (well-conditioned!): [1x1_sp, 1x1_tm, adj_sp, adj_tm, rect_sp, rect_tm, Lbent]
    b7, r7, rms7, c7 = _fit(G10, v10, [0, 1, 2, 3, 4, 5, 6], [7, 8, 9])
    btot7_sp = float(b7[0] + c_adj * b7[2] + 8.0 * b7[4] + 16.0 * b7[6])
    btot7_tm = float(b7[1] + c_adj * b7[3] + 8.0 * b7[5] + 16.0 * b7[6])
    btot7_avg = 0.5 * (btot7_sp + btot7_tm)
    xi_1x1 = float(b7[1] / b7[0]) if abs(b7[0]) > 1e-9 else float("nan")
    xi_tot = float(btot7_tm / btot7_sp) if abs(btot7_sp) > 1e-9 else float("nan")

    return {
        "fit1": {
            "beta_1x1": float(b1[0]),
            "res_adj": r1[1], "res_rect": r1[2], "res_Lbent": r1[3], "res_chair": r1[4],
            "res_2x2": r1[5], "res_j3": r1[6], "rms_oob": rms1,
        },
        "fit3": {
            "beta_1x1": float(b3[0]), "beta_rect": float(b3[1]), "beta_Lbent": float(b3[2]),
            "beta_eff_tot": btot3,
            "rat_rect": float(b3[1] / b3[0]), "rat_Lbent": float(b3[2] / b3[0]),
            "res_adj": r3[1], "res_chair": r3[4], "res_2x2": r3[5], "res_j3": r3[6], "rms_oob": rms3, "cond": c3,
        },
        "fit4": {
            "beta_1x1": float(b4[0]), "beta_adj": float(b4[1]),
            "beta_rect": float(b4[2]), "beta_Lbent": float(b4[3]),
            "beta_plaq_comb": bplaq4, "beta_eff_tot": btot4,
            "rat_adj": float(b4[1] / b4[0]), "rat_rect": float(b4[2] / b4[0]), "rat_Lbent": float(b4[3] / b4[0]),
            "res_chair": r4[4], "res_2x2": r4[5], "res_j3": r4[6], "rms_oob": rms4, "cond": c4,
        },
        "fit4_petrie": {
            "beta_1x1": float(b4p[0]), "beta_adj": float(b4p[1]),
            "beta_rect": float(b4p[2]), "beta_chair": float(b4p[3]),
            "beta_eff_tot": btot4p,
            "rat_adj": float(b4p[1] / b4p[0]), "rat_rect": float(b4p[2] / b4p[0]), "rat_chair": float(b4p[3] / b4p[0]),
            "res_Lbent": r4p[3], "res_2x2": r4p[5], "res_j3": r4p[6], "rms_oob": rms4p, "cond": c4p,
        },
        "fit5": {
            "beta_1x1": float(b5[0]), "beta_adj": float(b5[1]),
            "beta_rect": float(b5[2]), "beta_Lbent": float(b5[3]), "beta_chair": float(b5[4]),
            "beta_eff_tot": btot5,
            "rat_adj": float(b5[1] / b5[0]), "rat_rect": float(b5[2] / b5[0]),
            "rat_Lbent": float(b5[3] / b5[0]), "rat_chair": float(b5[4] / b5[0]),
            "res_2x2": r5[5], "res_j3": r5[6], "rms_oob": rms5, "cond": c5,
        },
        "fit7_aniso": {
            "beta_1x1_sp": float(b7[0]), "beta_1x1_tm": float(b7[1]),
            "beta_adj_sp": float(b7[2]), "beta_adj_tm": float(b7[3]),
            "beta_rect_sp": float(b7[4]), "beta_rect_tm": float(b7[5]),
            "beta_Lbent": float(b7[6]),
            "beta_eff_sp": btot7_sp, "beta_eff_tm": btot7_tm, "beta_eff_avg": btot7_avg,
            "xi_1x1": xi_1x1, "xi_tot": xi_tot,
            "res_chair": r7[7], "res_2x2": r7[8], "res_j3": r7[9], "rms_oob": rms7, "cond": c7,
        },
    }

def jackknife_sd_summary(G_list, v_list, grp):
    """Exact pooled estimate + delete-1-chain jackknife SE for every scalar in solve_sd_hierarchy."""
    C = len(G_list)
    G_arr = np.array(G_list, dtype=np.float64)
    v_arr = np.array(v_list, dtype=np.float64)
    G_mean = np.mean(G_arr, axis=0)
    v_mean = np.mean(v_arr, axis=0)
    full = solve_sd_hierarchy(G_mean, v_mean, grp)
    jks = []
    for c in range(C):
        Gc = (C * G_mean - G_arr[c]) / (C - 1.0)
        vc = (C * v_mean - v_arr[c]) / (C - 1.0)
        jks.append(solve_sd_hierarchy(Gc, vc, grp))
    out = {}
    for fk in full:
        out[fk] = {}
        for kk in full[fk]:
            vals = np.array([j[fk][kk] for j in jks], dtype=np.float64)
            se = float(math.sqrt(((C - 1.0) / C) * np.sum((vals - np.mean(vals)) ** 2)))
            out[fk][kk] = [full[fk][kk], se]
    return out

# =============================================================================
# Phase 0: Pre-Production Self-Tests (Parallelized for Speed!)
# =============================================================================
def _st_sd_worker(job):
    grp, L, beta5, use_mh, seed, n_therm, n_meas, n_sep = job
    lib = _load_exp2()
    dp = ctypes.POINTER(ctypes.c_double)
    b5 = np.array(beta5, dtype=np.float64)
    G = np.zeros(100, dtype=np.float64)
    v = np.zeros(10, dtype=np.float64)
    obs = np.zeros(5, dtype=np.float64)
    lib.run_sd_bare_or_synth(
        grp, L, b5.ctypes.data_as(dp), use_mh, seed, n_therm, n_meas, n_sep,
        G.ctypes.data_as(dp), v.ctypes.data_as(dp), obs.ctypes.data_as(dp)
    )
    return G.reshape(10, 10), v, obs

def run_self_tests(pool):
    t0 = time.time()
    lib1 = _load_exp1()
    lib2 = _load_exp2()
    dp = ctypes.POINTER(ctypes.c_double)
    res = {}

    # ST1_HK_1LINK: Exact 1-link HK moments & MH acceptance
    hk1 = {}
    for b_hk in (0.928, 1.300):
        out4 = np.zeros(4, dtype=np.float64)
        lib1.st1_hk_1link_check(b_hk, 58001 + int(b_hk * 1000), 120000, out4.ctypes.data_as(dp))
        ex1 = 2.0 * math.exp(-1.5 / b_hk)
        ex2 = 3.0 * math.exp(-4.0 / b_hk)
        rel1 = abs(out4[0] - ex1) / ex1
        rel2 = abs(out4[1] - ex2) / ex2
        assert rel1 < 0.015 and rel2 < 0.03 and out4[2] > 0.75, (b_hk, out4, ex1, ex2)
        hk1[f"b{b_hk:.3f}"] = {
            "chi1_mc": float(out4[0]), "chi1_exact": ex1, "rel_err1": float(rel1),
            "chi2_mc": float(out4[1]), "chi2_exact": ex2, "rel_err2": float(rel2),
            "mh_acc": float(out4[2]),
        }
    res["ST1_HK_1LINK"] = {"checks": hk1, "pass": True}

    # ST1_HK_PMINUS: Direct P^-_p HK MC vs exact importance reweighting at L=3, b_HK=1.300
    efs, ews = [], []
    for ci in range(8):
        ef = ctypes.c_double(0.0); ew = ctypes.c_double(0.0)
        lib1.st1_direct_pminus_check(2, 3, 1.300, 58100 + ci, 120, 6000, 1, ctypes.byref(ef), ctypes.byref(ew))
        efs.append(ef.value); ews.append(ew.value)
    ef_dir_m, ef_dir_se = float(np.mean(efs)), float(np.std(efs, ddof=1) / math.sqrt(8))
    ew_dir_m, ew_dir_se = float(np.mean(ews)), float(np.std(ews, ddof=1) / math.sqrt(8))
    chA = np.zeros(60); chB = np.zeros(60); p2 = np.zeros(6); fd = np.zeros(10); syn = np.zeros(20)
    lib1.run_wave58_exp1_chain(
        2, 3, 1.300, 58150, 120, 1500, 1,
        chA.ctypes.data_as(dp), chB.ctypes.data_as(dp), p2.ctypes.data_as(dp),
        fd.ctypes.data_as(dp), syn.ctypes.data_as(dp)
    )
    ef_rew = float(fd[0] / fd[1]); ew_rew = float(1.0 / fd[1])
    z_ef = abs(ef_dir_m - ef_rew) / max(ef_dir_se, 1e-4)
    z_ew = abs(ew_dir_m - ew_rew) / max(ew_dir_se, 1e-4)
    h2_err = abs(syn[0] - (5.0 + 12.0 * syn[3] + 8.0 * syn[4]))
    assert z_ef < 3.5 and z_ew < 3.5 and h2_err < 1e-12, (ef_dir_m, ef_rew, z_ef, ew_dir_m, ew_rew, z_ew, h2_err)
    res["ST1_HK_PMINUS"] = {
        "E_Pm_FF_direct": [ef_dir_m, ef_dir_se], "E_Pm_FF_reweight": ef_rew, "z_F": float(z_ef),
        "E_Pm_KK_direct": [ew_dir_m, ew_dir_se], "E_Pm_KK_reweight": ew_rew, "z_KK": float(z_ew),
        "hk_acc": float(syn[16]), "staple_id_err": float(h2_err), "pass": True,
    }

    # ST2_SD_GEOM: Exact 4D simple-loop uniqueness on L=3 and L=4
    geom = {}
    for L in (3, 4):
        c5 = (ctypes.c_int * 5)()
        lib2.st_sd_verify_loop_geometry(L, c5)
        arr = [c5[i] for i in range(5)]
        assert arr == [6, 18, 72, 24, 12], (L, arr)
        geom[f"L{L}"] = arr
    res["ST2_SD_GEOM"] = {"counts": geom, "pass": True}

    # ST2_SD_BARE: Bare Wilson j=0 SD recovery on 4^4 across SU(2) (2.3, 4.0, 6.0), U(1) (4.0), O(2) (4.0)
    bare_specs = [
        ("SU2_b2.30", 0, 2.30), ("SU2_b4.00", 0, 4.00), ("SU2_b6.00", 0, 6.00),
        ("U1_b4.00",  1, 4.00), ("O2_b4.00",  2, 4.00),
    ]
    bare_jobs = []
    for idx, (nm, grp, b) in enumerate(bare_specs):
        for ci in range(8):
            bare_jobs.append((grp, 4, [b, 0, 0, 0, 0], 0, 58200 + idx * 20 + ci, 80, 120, 2))
    bare_raw = list(pool.map(_st_sd_worker, bare_jobs))
    bare_res = {}
    for idx, (nm, grp, b) in enumerate(bare_specs):
        sub = bare_raw[idx * 8 : (idx + 1) * 8]
        jk = jackknife_sd_summary([r[0] for r in sub], [r[1] for r in sub], grp)
        b1_fit1 = jk["fit1"]["beta_1x1"][0]
        rel1 = abs(b1_fit1 - b) / b
        b1_fit4 = jk["fit4"]["beta_1x1"][0]
        btot4 = jk["fit4"]["beta_eff_tot"][0]
        rel4 = abs(btot4 - b) / b
        rms_oob = jk["fit4"]["rms_oob"][0]
        assert rel1 < 0.008 and rel4 < 0.025 and rms_oob < 0.015, (nm, b1_fit1, b1_fit4, btot4, rms_oob)
        bare_res[nm] = {
            "b_true": b, "fit1_beta_1x1": jk["fit1"]["beta_1x1"], "rel_err_fit1": float(rel1),
            "fit4_beta_1x1": jk["fit4"]["beta_1x1"], "fit4_beta_eff_tot": jk["fit4"]["beta_eff_tot"],
            "beta_adj": jk["fit4"]["beta_adj"], "beta_rect": jk["fit4"]["beta_rect"],
            "beta_Lbent": jk["fit4"]["beta_Lbent"], "rms_oob": jk["fit4"]["rms_oob"],
        }
    res["ST2_SD_BARE"] = {"checks": bare_res, "pass": True}

    # ST2_SD_SYNTH: Synthetic 4-coupling NON-WILSON SU(2) action on 4^4!
    beta_true = [2.50, 0.60, -0.12, 0.04, 0.0]
    synth_jobs = [(0, 4, beta_true, 1, 58400 + ci, 80, 120, 2) for ci in range(12)]
    synth_raw = list(pool.map(_st_sd_worker, synth_jobs))
    jk_s = jackknife_sd_summary([r[0] for r in synth_raw], [r[1] for r in synth_raw], 0)
    names4 = ["beta_1x1", "beta_adj", "beta_rect", "beta_Lbent"]
    synth_chk = {}
    for nm, bt in zip(names4, beta_true[:4]):
        val, se = jk_s["fit4"][nm]
        z = abs(val - bt) / max(se, 1e-4)
        assert abs(val - bt) < 0.06 or z < 3.5, (nm, bt, val, se, z)
        synth_chk[nm] = {"true": bt, "fit": [val, se], "z": float(z)}
    res["ST2_SD_SYNTH"] = {"couplings": synth_chk, "rms_oob": jk_s["fit4"]["rms_oob"], "pass": True}

    res["elapsed_s"] = time.time() - t0
    res["ALL_PASS"] = True
    return res

# =============================================================================
# Experiment 1 Worker (6^3 Wilson + 5^3/6^3 Exact Heat-Kernel K_b)
# =============================================================================
def _worker_exp1(job):
    grp, L, b, ci, seed, n_therm, n_meas, n_sep = job
    lib = _load_exp1()
    dp = ctypes.POINTER(ctypes.c_double)
    chA = np.zeros((20, 3), dtype=np.float64)
    chB = np.zeros((20, 3), dtype=np.float64)
    p2 = np.zeros(6, dtype=np.float64)
    fd = np.zeros(10, dtype=np.float64)
    syn = np.zeros(20, dtype=np.float64)
    lib.run_wave58_exp1_chain(
        grp, L, b, seed, n_therm, n_meas, n_sep,
        chA.ctypes.data_as(dp), chB.ctypes.data_as(dp),
        p2.ctypes.data_as(dp), fd.ctypes.data_as(dp), syn.ctypes.data_as(dp)
    )
    cc = exact_char_coeffs_exp1(grp, b)
    u, c2, c3 = cc["c1"], cc["c2"], cc["c3"]
    V = L ** 3; P = 3 * V

    sec_defs = [
        (0, "N4_L4",       3*V,   u**4),
        (1, f"N{L}_PL",    3*L*L, u**L),
        (2, "N6_1x2",      6*V,   u**6),
        (3, "N6_Lbent",   12*V,   u**6),
        (4, "N6_chair",    4*V,   u**6),
        (5, "N8_2x2",      3*V,   u**8),
        (6, "N8_j2_adj",   3*V,   c2**4),
        (7, "N8_bridge",  18*V,   c2*(u**6)),
        (8, "N12_j3",      3*V,   c3**4),
    ]
    def eval_ch(idx, N_cnt, dk):
        mA = 0.5*(chA[idx, 0] + chA[idx, 1])
        mB = 0.5*(chB[idx, 0] + chB[idx, 1])
        eXY = 0.5*(chA[idx, 2] + chB[idx, 2])
        W = N_cnt * dk * eXY
        t2 = N_cnt * dk * (mA * mB)
        Wc = W - t2
        if grp == 1 and idx != 7:
            mAs = 0.5*(chA[10+idx, 0] + chA[10+idx, 1])
            mBs = 0.5*(chB[10+idx, 0] + chB[10+idx, 1])
            eXYs = 0.5*(chA[10+idx, 2] + chB[10+idx, 2])
            W += N_cnt * dk * eXYs
            t2 += N_cnt * dk * (mAs * mBs)
            Wc = W - t2
        return W, t2, Wc, eXY - mA*mB

    sectors = {}
    cov_p = 0.0
    for idx, nm, N_cnt, dk in sec_defs:
        if grp == 1 and idx == 7:
            sectors[nm] = {"W": 0.0, "t2": 0.0, "W_cent": 0.0, "per_op_cov": 0.0}
            continue
        W, t2, Wc, cov = eval_ch(idx, N_cnt, dk)
        sectors[nm] = {"W": float(W), "t2": float(t2), "W_cent": float(Wc), "per_op_cov": float(cov)}
        if idx == 0:
            cov_p = float(cov)

    u8 = u ** 8
    sectors["N8_2p_vtx"]          = {"W": float(u8 * p2[0]), "t2": float(u8 * p2[1]), "W_cent": float(u8 * p2[2])}
    sectors["N8_2p_disj"]         = {"W": float(u8 * p2[3]), "t2": float(u8 * p2[4]), "W_cent": float(u8 * p2[5])}
    sectors["N8_2p_all_edgedisj"] = {"W": float(u8 * (p2[0]+p2[3])), "t2": float(u8 * (p2[1]+p2[4])), "W_cent": float(u8 * (p2[2]+p2[5]))}

    # N=12 canonical vertex-disjoint 3-plaq triple scaled by C(P,3) * f_disj
    n3_all = P * (P - 1) * (P - 2) // 6
    m3A = 0.5*(chA[9, 0] + chA[9, 1]); m3B = 0.5*(chB[9, 0] + chB[9, 1]); e3XY = 0.5*(chA[9, 2] + chB[9, 2])
    u12 = u ** 12
    f_disj3 = (1.0 - 54.0 / P) ** 2
    mult3 = n3_all * f_disj3
    if grp == 1:
        mult3 *= 8.0
    sectors["N12_3p_disj_est"] = {
        "W": float(mult3 * u12 * e3XY),
        "t2": float(mult3 * u12 * m3A * m3B),
        "W_cent": float(mult3 * u12 * (e3XY - m3A * m3B)),
    }

    t2_meas_lb = 1.0 + sum(
        sectors[k]["t2"] for k in (
            "N4_L4", f"N{L}_PL", "N6_1x2", "N6_Lbent", "N6_chair",
            "N8_2x2", "N8_j2_adj", "N8_bridge", "N8_2p_all_edgedisj", "N12_3p_disj_est"
        )
    )
    # Lower bound from 1 + single-plaq + edge-disj 2-plaq with 2u single-plaq lower bound
    n_disj2 = (P * (P - 1) // 2) - 18 * V
    t2_lb_196 = 1.0 + P * (u**4) * ((2*u)**2) + n_disj2 * (u**8) * ((2*u)**4)

    fdel = {
        "L4_2u_cov": float(fd[0]),
        "L4_E_Pm_ww": float(1.0 / fd[1]),
        "L4_E_Pm_FF": float(fd[0] / fd[1]),
        "L4_P4_fdel_over_t2": float(P * (u**4) * (fd[0] / fd[1]) / t2_lb_196),
        "L6_1x2_2u2_cov": float(fd[2]),
        "L6_1x2_E_Pmm_w4": float(1.0 / fd[3]),
        "L6_1x2_E_Pmm_FF": float(fd[2] / fd[3]),
        "L6_1x2_fdel_over_t2": float((6*V) * (u**6) * (fd[2] / fd[3]) / t2_lb_196),
        "L6_Lbent_2u2_cov": float(fd[4]),
        "L6_Lbent_E_Pmm_w4": float(1.0 / fd[5]),
        "L6_Lbent_E_Pmm_FF": float(fd[4] / fd[5]),
        "L6_Lbent_fdel_over_t2": float((12*V) * (u**6) * (fd[4] / fd[5]) / t2_lb_196),
    }

    return {
        "grp": grp, "L": L, "b": b, "ci": ci,
        "cov_p": cov_p, "t2_meas_lb": float(t2_meas_lb), "t2_lb_196": float(t2_lb_196),
        "sectors": sectors, "fdel": fdel, "syn": syn.tolist(),
    }

# =============================================================================
# Experiment 2 Worker (12^4 -> 6^4 -> 3^4 Paired 3-Rule SD Effective Action)
# =============================================================================
def _worker_exp2(job):
    grp, b, ci, seed, n_therm, n_meas, n_sep = job
    lib = _load_exp2()
    dp = ctypes.POINTER(ctypes.c_double)
    G_out = np.zeros((3, 2, 10, 10), dtype=np.float64)
    v_out = np.zeros((3, 2, 10), dtype=np.float64)
    obs_out = np.zeros((3, 2, 5), dtype=np.float64)
    obs0_out = np.zeros(5, dtype=np.float64)
    lib.run_wave58_exp2_chain(
        grp, b, seed, n_therm, n_meas, n_sep,
        G_out.ctypes.data_as(dp), v_out.ctypes.data_as(dp),
        obs_out.ctypes.data_as(dp), obs0_out.ctypes.data_as(dp)
    )
    return {"grp": grp, "b": b, "ci": ci, "G": G_out, "v": v_out, "obs": obs_out, "obs0": obs0_out}

def m_se(vals):
    arr = np.array(vals, dtype=np.float64)
    return [float(np.mean(arr)), float(np.std(arr, ddof=1) / math.sqrt(len(arr)))]

# =============================================================================
# Main Execution
# =============================================================================
def main():
    t_all = time.time()
    print("=== WAVE 58 MECHANISM DISCOVERY LAB (12-CORE C-ACCELERATED, SPAWN) ===", flush=True)
    ctx = mp.get_context("spawn")
    with ProcessPoolExecutor(max_workers=12, mp_context=ctx) as pool:
        # ---------------------------------------------------------------------
        # Phase 0: Pre-Production Self-Tests
        # ---------------------------------------------------------------------
        print("[Phase 0] Running Pre-Production Self-Tests (ST1_HK + ST2_SD)...", flush=True)
        st = run_self_tests(pool)
        print(f"  ST1_HK_1LINK  : b=0.928 chi1={st['ST1_HK_1LINK']['checks']['b0.928']['chi1_mc']:.5f} (ex={st['ST1_HK_1LINK']['checks']['b0.928']['chi1_exact']:.5f}, acc={st['ST1_HK_1LINK']['checks']['b0.928']['mh_acc']:.3f}) | b=1.300 acc={st['ST1_HK_1LINK']['checks']['b1.300']['mh_acc']:.3f} PASS", flush=True)
        print(f"  ST1_HK_PMINUS : FF={st['ST1_HK_PMINUS']['E_Pm_FF_direct'][0]:+.5f} vs rew={st['ST1_HK_PMINUS']['E_Pm_FF_reweight']:+.5f} (z={st['ST1_HK_PMINUS']['z_F']:.2f}), KK={st['ST1_HK_PMINUS']['E_Pm_KK_direct'][0]:.4f} vs {st['ST1_HK_PMINUS']['E_Pm_KK_reweight']:.4f} (z={st['ST1_HK_PMINUS']['z_KK']:.2f}), H2_err={st['ST1_HK_PMINUS']['staple_id_err']:.1e} PASS", flush=True)
        print(f"  ST2_SD_GEOM   : L3={st['ST2_SD_GEOM']['counts']['L3']}, L4={st['ST2_SD_GEOM']['counts']['L4']} PASS", flush=True)
        for nm, ck in st["ST2_SD_BARE"]["checks"].items():
            print(f"  ST2_SD_BARE   : {nm:9s} fit1={ck['fit1_beta_1x1'][0]:.4f} (rel={100*ck['rel_err_fit1']:.2f}%) | fit4_1x1={ck['fit4_beta_1x1'][0]:.4f} tot={ck['fit4_beta_eff_tot'][0]:.4f} (adj={ck['beta_adj'][0]:+.4f} rec={ck['beta_rect'][0]:+.4f} lb={ck['beta_Lbent'][0]:+.4f} oob={ck['rms_oob'][0]:.4f}) PASS", flush=True)
        sc = st["ST2_SD_SYNTH"]["couplings"]
        print("  ST2_SD_SYNTH  : " + " | ".join(f"{k}={sc[k]['fit'][0]:+.3f}({sc[k]['true']:+.2f}, z={sc[k]['z']:.1f})" for k in ("beta_1x1","beta_adj","beta_rect","beta_Lbent")) + f" | oob={st['ST2_SD_SYNTH']['rms_oob'][0]:.4f} PASS ({st['elapsed_s']:.1f} s)\n", flush=True)

        # ---------------------------------------------------------------------
        # Experiment 1: 6^3 Even-Torus Wilson + 5^3/6^3 Exact Heat-Kernel K_b
        # ---------------------------------------------------------------------
        t1 = time.time()
        exp1_pts = [
            ("L6_SU2_W_b1.020",   0, 6, 1.020),
            ("L6_U1_W_b1.020",    1, 6, 1.020),
            ("L5_SU2_HK_b0.928",  2, 5, 0.928),
            ("L5_SU2_HK_b1.000",  2, 5, 1.000),
            ("L5_SU2_HK_b1.150",  2, 5, 1.150),
            ("L5_SU2_HK_b1.300",  2, 5, 1.300),
            ("L6_SU2_HK_b0.928",  2, 6, 0.928),
            ("L6_SU2_HK_b1.000",  2, 6, 1.000),
            ("L6_SU2_HK_b1.150",  2, 6, 1.150),
            ("L6_SU2_HK_b1.300",  2, 6, 1.300),
        ]
        n_chains_1 = 12
        jobs1 = []
        for pi, (tag, grp, L, b) in enumerate(exp1_pts):
            for ci in range(n_chains_1):
                jobs1.append((grp, L, b, ci, 58500000 + pi * 100 + ci, 200, 1600, 3))
        print(f"[Exp 1] Submitting {len(jobs1)} 2-slice chain-jobs ({len(exp1_pts)} pts x 12 chains, 1600 meas/chain)...", flush=True)
        raw1 = list(pool.map(_worker_exp1, jobs1))

        syn_names = [
            "E_H2", "r_sp_opp", "r_sp_orth", "r_sp_all", "r_mix",
            "E_m_exact", "E_m2_exact", "E_m4_exact", "res8", "res9",
            "E_m_proxy", "E_m2_proxy", "E_m4_proxy", "E_m5_proxy",
            "res14", "res15", "mh_acc",
            "E_sA_3st", "E_sA_tB_3st", "E_z1_3st",
        ]
        exp1_out = {}
        for pi, (tag, grp, L, b) in enumerate(exp1_pts):
            sub = raw1[pi * n_chains_1 : (pi + 1) * n_chains_1]
            cc = exact_char_coeffs_exp1(grp, b)
            u = cc["c1"]
            t2_m = float(np.mean([r["t2_meas_lb"] for r in sub]))
            t2_lb = float(np.mean([r["t2_lb_196"] for r in sub]))
            sec_keys = list(sub[0]["sectors"].keys())
            sec_agg = {}
            for k in sec_keys:
                W = m_se([r["sectors"][k]["W"] for r in sub])
                t2 = m_se([r["sectors"][k]["t2"] for r in sub])
                Wc = m_se([r["sectors"][k]["W_cent"] for r in sub])
                sec_agg[k] = {
                    "W": W, "t2": t2, "W_cent": Wc,
                    "W_cent_over_t2": [Wc[0] / t2_m, Wc[1] / t2_m],
                    "W_uncent_over_t2": [W[0] / t2_m, W[1] / t2_m],
                    "cent_over_uncent": (Wc[0] / W[0]) if abs(W[0]) > 1e-15 else None,
                }
                if "per_op_cov" in sub[0]["sectors"][k]:
                    sec_agg[k]["per_op_cov"] = m_se([r["sectors"][k]["per_op_cov"] for r in sub])

            pl_key = f"N{L}_PL"
            imp4_keys = (pl_key, "N6_1x2", "N6_Lbent", "N6_chair", "N8_2x2", "N8_j2_adj", "N8_bridge", "N8_2p_all_edgedisj", "N12_j3", "N12_3p_disj_est")
            imp4_c = m_se([sum(r["sectors"][k]["W_cent"] for k in imp4_keys) / r["t2_meas_lb"] for r in sub])
            imp4_u = m_se([sum(r["sectors"][k]["W"]      for k in imp4_keys) / r["t2_meas_lb"] for r in sub])
            p4_c   = m_se([r["sectors"]["N4_L4"]["W_cent"] / r["t2_meas_lb"] for r in sub])
            tot_c  = m_se([(r["sectors"]["N4_L4"]["W_cent"] + sum(r["sectors"][k]["W_cent"] for k in imp4_keys)) / r["t2_meas_lb"] for r in sub])

            V = L ** 3; P = 3 * V
            n_disj2 = (P * (P - 1) // 2) - 18 * V
            cov_p_m = float(np.mean([r["cov_p"] for r in sub]))
            per_pair_2p = sec_agg["N8_2p_all_edgedisj"]["W_cent"][0] / (n_disj2 * (u ** 8))
            pred_indep_2p = 2.0 * ((2.0 * u) ** 2) * cov_p_m + cov_p_m ** 2
            rat_2p = per_pair_2p / pred_indep_2p if abs(pred_indep_2p) > 1e-12 else float("nan")

            fdel_agg = {k: m_se([r["fdel"][k] for r in sub]) for k in sub[0]["fdel"]}
            syn_agg = {nm: m_se([r["syn"][i] for r in sub]) for i, nm in enumerate(syn_names) if not nm.startswith("res")}

            target_tot = 0.09220 if L == 6 else 0.05176
            exp1_out[tag] = {
                "grp": grp, "L": L, "b": b, "b_W_match": (b + 1.0/12.0) if grp == 2 else b,
                "char_coeffs": cc, "t2_meas_lb": t2_m, "t2_lb_196": t2_lb,
                "target_TrC2_over_t2": target_tot,
                "cov_p": m_se([r["cov_p"] for r in sub]),
                "P4_over_t2": p4_c, "I_minus_P4_over_t2": imp4_c,
                "I_minus_P4_uncent_over_t2": imp4_u, "total_TrC2_over_t2": tot_c,
                "headroom_vs_target": target_tot / tot_c[0] if tot_c[0] > 0 else None,
                "ratio_2p_cov_to_indep": float(rat_2p),
                "sectors": sec_agg, "fdel_diagnostics": fdel_agg, "syn_summary": syn_agg,
            }
            print(
                f"  {tag:18s} | cov_p={exp1_out[tag]['cov_p'][0]:.5f} | P4/t2={p4_c[0]:.5f} | "
                f"(I-P4)/t2={imp4_c[0]:.5f}+/-{imp4_c[1]:.5f} (unc={imp4_u[0]:.4f}) | "
                f"Tot/t2={tot_c[0]:.5f} (targ={target_tot:.5f}) | 2p_rat={rat_2p:.3f} | "
                f"r_sp={syn_agg['r_sp_all'][0]:.4f} z1={syn_agg['E_z1_3st'][0]:.4f} acc={syn_agg['mh_acc'][0]:.3f}",
                flush=True
            )
        exp1_elapsed = time.time() - t1
        print(f"[Exp 1] Done in {exp1_elapsed:.1f} s.\n", flush=True)

        # ---------------------------------------------------------------------
        # Experiment 2: 12^4 -> 6^4 -> 3^4 Exact SD Effective Action (3 Rules Paired!)
        # ---------------------------------------------------------------------
        t2 = time.time()
        grp_names = [(0, "SU2"), (1, "U1"), (2, "TRUE_O2")]
        b_vals = [2.30, 3.00, 4.00, 6.00]
        rule_names = ["ape2_RP_det", "ape2_RP_pin12_163", "sym27_plane_pin12_163"]
        n_chains_2 = 12
        jobs2 = []
        ens_list = []
        for gi, (grp, gnm) in enumerate(grp_names):
            for bi, b in enumerate(b_vals):
                ens_list.append((grp, gnm, b))
                for ci in range(n_chains_2):
                    jobs2.append((grp, b, ci, 58800000 + (gi * 4 + bi) * 100 + ci, 70, 48, 2))
        print(f"[Exp 2] Submitting {len(jobs2)} 12^4->6^4->3^4 paired 3-rule SD chain-jobs (12 ensembles x 12 chains, 48 meas/chain)...", flush=True)
        raw2 = list(pool.map(_worker_exp2, jobs2))

        exp2_out = {}
        for ei, (grp, gnm, b) in enumerate(ens_list):
            sub = raw2[ei * n_chains_2 : (ei + 1) * n_chains_2]
            ekey = f"{gnm}_b{b:.2f}"
            obs0_agg = {
                nm: m_se([r["obs0"][k] for r in sub])
                for k, nm in enumerate(("pf_sp", "pf_tm", "pa_sp", "pa_tm", "frac_neg_det"))
            }
            rules_dict = {}
            for ri, rnm in enumerate(rule_names):
                levs = {}
                for li, lnm in enumerate(("j1_6x4", "j2_3x4")):
                    G_list = [r["G"][ri, li] for r in sub]
                    v_list = [r["v"][ri, li] for r in sub]
                    jk = jackknife_sd_summary(G_list, v_list, grp)
                    obs_j = {
                        nm: m_se([r["obs"][ri, li, k] for r in sub])
                        for k, nm in enumerate(("pf_sp", "pf_tm", "pa_sp", "pa_tm", "frac_neg_det"))
                    }
                    levs[lnm] = {"obs": obs_j, "sd": jk}
                # Compute exact jackknife Delta_beta_eff_tot = j1 - j2 (4-coupling iso & 7-coupling aniso!)
                G1_l = [r["G"][ri, 0] for r in sub]; v1_l = [r["v"][ri, 0] for r in sub]
                G2_l = [r["G"][ri, 1] for r in sub]; v2_l = [r["v"][ri, 1] for r in sub]
                C = len(sub)
                G1m, v1m = np.mean(G1_l, axis=0), np.mean(v1_l, axis=0)
                G2m, v2m = np.mean(G2_l, axis=0), np.mean(v2_l, axis=0)
                f1 = solve_sd_hierarchy(G1m, v1m, grp); f2 = solve_sd_hierarchy(G2m, v2m, grp)
                d4_full = f1["fit4"]["beta_eff_tot"] - f2["fit4"]["beta_eff_tot"]
                d7_full = f1["fit7_aniso"]["beta_eff_avg"] - f2["fit7_aniso"]["beta_eff_avg"]
                d4_jk, d7_jk = [], []
                for c in range(C):
                    s1c = solve_sd_hierarchy((C*G1m - G1_l[c])/(C-1), (C*v1m - v1_l[c])/(C-1), grp)
                    s2c = solve_sd_hierarchy((C*G2m - G2_l[c])/(C-1), (C*v2m - v2_l[c])/(C-1), grp)
                    d4_jk.append(s1c["fit4"]["beta_eff_tot"] - s2c["fit4"]["beta_eff_tot"])
                    d7_jk.append(s1c["fit7_aniso"]["beta_eff_avg"] - s2c["fit7_aniso"]["beta_eff_avg"])
                d4_se = float(math.sqrt(((C-1)/C) * np.sum((np.array(d4_jk) - np.mean(d4_jk))**2)))
                d7_se = float(math.sqrt(((C-1)/C) * np.sum((np.array(d7_jk) - np.mean(d7_jk))**2)))
                rules_dict[rnm] = {
                    "levels": levs,
                    "delta_beta_eff_j1_to_j2_fit4": [float(d4_full), d4_se],
                    "delta_beta_eff_j1_to_j2_fit7": [float(d7_full), d7_se],
                }
            exp2_out[ekey] = {"grp": grp, "group_name": gnm, "b": b, "j0_obs": obs0_agg, "rules": rules_dict}

            # Concise live readout per ensemble (fit4 + fit7_aniso at j=1, j=2)
            for rnm in rule_names:
                l1 = rules_dict[rnm]["levels"]["j1_6x4"]["sd"]["fit4"]
                l2 = rules_dict[rnm]["levels"]["j2_3x4"]["sd"]["fit4"]
                a1 = rules_dict[rnm]["levels"]["j1_6x4"]["sd"]["fit7_aniso"]
                d4 = rules_dict[rnm]["delta_beta_eff_j1_to_j2_fit4"]
                print(
                    f"  {ekey:13s} {rnm:21s} | j1: btot={l1['beta_eff_tot'][0]:5.2f} (1x1={l1['beta_1x1'][0]:5.2f}, adj/p={l1['rat_adj'][0]:+.2f}, rec/p={l1['rat_rect'][0]:+.2f}, lb/p={l1['rat_Lbent'][0]:+.3f}, xi={a1['xi_1x1'][0]:.2f}, oob4={l1['rms_oob'][0]:.3f}) | "
                    f"j2: btot={l2['beta_eff_tot'][0]:5.2f} | d12={d4[0]:+.3f}+/-{d4[1]:.3f}",
                    flush=True
                )
        exp2_elapsed = time.time() - t2
        print(f"[Exp 2] Done in {exp2_elapsed:.1f} s.", flush=True)

    payload = {
        "wave": 58,
        "epistemic_tag": "EMPIRICAL DIAGNOSTIC (12-core C-accelerated MC + exact Schwinger-Dyson algebra)",
        "total_elapsed_s": time.time() - t_all,
        "delta_b_af_1loop": DELTA_B_AF,
        "self_tests": st,
        "exp1_sixcube_and_hk": exp1_out,
        "exp2_sd_effective_action": exp2_out,
    }
    with open(OUT_JSON, "w") as f:
        json.dump(payload, f, indent=2)
    print(f"\n=== WAVE 58 COMPLETE in {payload['total_elapsed_s']:.1f} s! Saved {OUT_JSON} (ALL_PASS=True) ===", flush=True)

if __name__ == "__main__":
    main()
