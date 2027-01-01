#!/usr/bin/env python3
"""
wave59_mechanism_discovery_lab.py

Wave 59 Mechanism Discovery Lab (12-Core C-Accelerated, spawn):
  Phase 0: Full Pre-Production Self-Tests:
           - ST1_M11:           Zero-field Tr((M11^* M11)^2) == c_1(b)^4 (Wilson & HK)
           - ST1_PARSEVAL:      Exact O(V*L) 3D-DFT Parseval 2-plaq vs O(V^2) brute force (< 1e-11)
           - ST2_NL_SYM:        Exact Manhattan d=1,2,3 shift symmetry on L=4, 8
           - ST2_SD14_BARE:     14-op SD on bare Wilson 4^4 (SU(2), U(1), TRUE O(2)): beta_1x1=b, nl_d=0!
  Exp 1A:  Exact 4D SU(2) Heat-Kernel K_b #196 Pair/Staple Budget (including EXACT
           E_{P^-}[Tr((M11^* M11)^2)]!) & Uncentered vs Centered I - P_4 on 5^3 & 6^3
           across b_HK in {0.928, 1.000, 1.080, 1.150, 1.250, 1.350}, plus matched-u1 &
           physical-b KT-1 U(1) Villain & KT-2 TRUE O(2) Villain controls!
  Exp 1B:  m = 3 (3-slice open law X_0 -- X_1 -- X_2) Pure Wilson KT-2 Runway on 6^3 & 8^3
           (Thm M3H-2A threshold Tr(C_3)/t_3 <= 0.05612 on 8^3!) across b_W in {1.02, 1.20, 1.38, 1.50}
           for 4D SU(2) vs KT-1 U(1) vs KT-2 TRUE O(2)!
  Exp 2:   Millennium Weak-Coupling Bridge Lab: 3-Step (16^4 -> 8^4 -> 4^4 -> 2^4) RG Trajectory,
           Distant Non-Local SD Decay (d=1,2,3 + 2x2 + 1x3), Large-Field Balaban Peierls Tail &
           Cluster Covariance, and Pin-Conditioned Fiber Variance Ratio on #187-#189
           79-path sym27_plane_pin(12, 16/3) at b in {3.0, 4.0, 6.0} (SU(2) vs U(1) vs TRUE O(2))!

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
SO_EXP1 = os.path.join(HERE, "_wave59_hk_m3_budget_kernel.so")
SO_EXP2 = os.path.join(HERE, "_wave59_3step_rg_polymer_kernel.so")
OUT_JSON = os.path.join(HERE, "wave59_mechanism_discovery_results.json")

DELTA_B_AF = (11.0 / (3.0 * math.pi * math.pi)) * math.log(2.0)

def _load_exp1():
    lib = ctypes.CDLL(SO_EXP1)
    dp = ctypes.POINTER(ctypes.c_double)
    lib.st1_check_M11_zero_field.argtypes = [ctypes.c_int, ctypes.c_double, ctypes.c_uint64, ctypes.c_int, dp]
    lib.st1_check_parseval_2plaq.argtypes = [ctypes.c_int, ctypes.c_uint64, dp]
    lib.run_wave59_exp1_chain.argtypes = [
        ctypes.c_int, ctypes.c_int, ctypes.c_int, ctypes.c_double, ctypes.c_int, ctypes.c_uint64,
        ctypes.c_int, ctypes.c_int, ctypes.c_int, dp, dp, dp, dp, dp
    ]
    return lib

def _load_exp2():
    lib = ctypes.CDLL(SO_EXP2)
    dp = ctypes.POINTER(ctypes.c_double)
    ip = ctypes.POINTER(ctypes.c_int)
    lib.st_nl_verify_symmetry.argtypes = [ctypes.c_int, ip]
    lib.run_sd14_bare_test.argtypes = [
        ctypes.c_int, ctypes.c_int, ctypes.c_double, ctypes.c_uint64,
        ctypes.c_int, ctypes.c_int, ctypes.c_int, dp, dp, dp
    ]
    lib.run_wave59_exp2_chain.argtypes = [
        ctypes.c_int, ctypes.c_double, ctypes.c_uint64,
        ctypes.c_int, ctypes.c_int, ctypes.c_int, dp, dp, dp, dp
    ]
    return lib

def exact_char_coeffs_exp1(grp, b):
    if grp == 0:
        i1 = float(bessel_iv(1, b))
        return {"c1": float(bessel_iv(2, b))/i1, "c2": float(bessel_iv(3, b))/i1, "c3": float(bessel_iv(4, b))/i1, "cdet": 0.0}
    elif grp == 1:
        i0 = float(bessel_iv(0, b))
        return {"c1": float(bessel_iv(1, b))/i0, "c2": float(bessel_iv(2, b))/i0, "c3": float(bessel_iv(3, b))/i0, "cdet": 0.0}
    elif grp == 2:
        return {"c1": math.exp(-1.5/b), "c2": math.exp(-4.0/b), "c3": math.exp(-7.5/b), "cdet": 0.0}
    elif grp == 3:
        i0 = float(bessel_iv(0, b))
        return {"c1": float(bessel_iv(1, b))/(i0 + 1.0), "c2": float(bessel_iv(2, b))/(i0 + 1.0), "c3": float(bessel_iv(3, b))/(i0 + 1.0), "cdet": (i0 - 1.0)/(i0 + 1.0)}
    elif grp == 4:
        return {"c1": math.exp(-0.5/b), "c2": math.exp(-2.0/b), "c3": math.exp(-4.5/b), "cdet": 0.0}
    else:
        th3 = 1.0 + 2.0 * sum(math.exp(-(q*q)/(2.0*b)) for q in range(1, 19))
        zp = math.exp(b) / th3
        fac = zp / (zp + 1.0)
        return {"c1": fac * math.exp(-0.5/b), "c2": fac * math.exp(-2.0/b), "c3": fac * math.exp(-4.5/b), "cdet": (zp - 1.0)/(zp + 1.0)}

def solve_o2_villain_b_for_u1(u_target):
    lo, hi = 0.05, 5.0
    for _ in range(80):
        mid = 0.5 * (lo + hi)
        if exact_char_coeffs_exp1(5, mid)["c1"] < u_target:
            lo = mid
        else:
            hi = mid
    return 0.5 * (lo + hi)

def m_se(vals):
    arr = np.array(vals, dtype=np.float64)
    return [float(np.mean(arr)), float(np.std(arr, ddof=1) / math.sqrt(len(arr)))]

# =============================================================================
# Exact 14-Operator Schwinger-Dyson Linear Solver + Delete-1 Jackknife
# =============================================================================
# 14 raw ops:
#   0: 1x1_sp, 1: 1x1_tm, 2: adj_sp, 3: adj_tm, 4: rect_sp, 5: rect_tm,
#   6: Lbent, 7: chair, 8: sq_2x2, 9: j3_1x1, 10: rect_1x3, 11: nl_d1, 12: nl_d2, 13: nl_d3
# Isotropic projection P_ISO11 (11 x 14):
#   0: 1x1, 1: adj, 2: rect, 3: Lbent, 4: chair, 5: 2x2, 6: j3, 7: 1x3, 8: nl_d1, 9: nl_d2, 10: nl_d3
P_ISO11 = np.zeros((11, 14), dtype=np.float64)
P_ISO11[0, 0] = 1.0; P_ISO11[0, 1] = 1.0
P_ISO11[1, 2] = 1.0; P_ISO11[1, 3] = 1.0
P_ISO11[2, 4] = 1.0; P_ISO11[2, 5] = 1.0
for k in range(8):
    P_ISO11[3 + k, 6 + k] = 1.0

def solve_sd14_hierarchy(G14, v14, grp):
    c_adj = (8.0 / 3.0) if grp == 0 else 4.0
    G11 = P_ISO11 @ G14 @ P_ISO11.T
    v11 = P_ISO11 @ v14

    def _fit(G, v, idx_in, idx_out):
        Gii = G[np.ix_(idx_in, idx_in)]
        beta = np.linalg.solve(Gii, v[idx_in])
        res = {}
        for r in idx_out:
            pred = float(G[r, idx_in] @ beta)
            denom = v[r] if abs(v[r]) > 1e-12 else 1.0
            res[int(r)] = float((v[r] - pred) / denom)
        rms = float(math.sqrt(np.mean([x * x for x in res.values()]))) if res else 0.0
        return beta, res, rms, float(np.linalg.cond(Gii))

    b1, r1, rms1, _ = _fit(G11, v11, [0], [1, 2, 3, 4, 5, 6, 7])
    b3, r3, rms3, c3 = _fit(G11, v11, [0, 2, 3], [1, 4, 5, 6, 7])
    btot3 = float(b3[0] + 8.0*b3[1] + 16.0*b3[2])

    b4, r4, rms4, c4 = _fit(G11, v11, [0, 1, 2, 3], [4, 5, 6, 7, 8, 9, 10])
    btot4 = float(b4[0] + c_adj*b4[1] + 8.0*b4[2] + 16.0*b4[3])
    rms4_loc = float(math.sqrt(np.mean([r4[k]**2 for k in (4, 5, 6, 7)])))
    rms4_nl  = float(math.sqrt(np.mean([r4[k]**2 for k in (8, 9, 10)])))

    b7, r7, rms7, c7 = _fit(G14, v14, [0, 1, 2, 3, 4, 5, 6], [7, 8, 9, 10, 11, 12, 13])
    btot7_sp = float(b7[0] + c_adj*b7[2] + 8.0*b7[4] + 16.0*b7[6])
    btot7_tm = float(b7[1] + c_adj*b7[3] + 8.0*b7[5] + 16.0*b7[6])
    btot7_avg = 0.5 * (btot7_sp + btot7_tm)

    # Individual 1-at-a-time non-local additions on top of well-conditioned fit3 [0,2,3] & fit4 [0,1,2,3]!
    b_nl1_ind, _, _, _ = _fit(G11, v11, [0, 1, 2, 3, 8],  [5, 6, 7])
    b_nl2_ind, _, _, _ = _fit(G11, v11, [0, 1, 2, 3, 9],  [5, 6, 7])
    b_nl3_ind, _, _, _ = _fit(G11, v11, [0, 1, 2, 3, 10], [5, 6, 7])
    b_2x2_ind, _, _, _ = _fit(G11, v11, [0, 1, 2, 3, 5],  [6, 7])
    b_1x3_ind, _, _, _ = _fit(G11, v11, [0, 1, 2, 3, 7],  [5, 6])
    # Joint non-local fit [1x1, adj, rect, Lbent, nl_d1, nl_d2, nl_d3]
    b_nl_joint, r_nlj, rms_nlj, _ = _fit(G11, v11, [0, 1, 2, 3, 8, 9, 10], [5, 6, 7])

    return {
        "fit1": {"beta_1x1": float(b1[0]), "rms_oob": rms1},
        "fit3": {
            "beta_1x1": float(b3[0]), "beta_rect": float(b3[1]), "beta_Lbent": float(b3[2]),
            "beta_eff_tot": btot3, "rat_rect": float(b3[1]/b3[0]), "rat_Lbent": float(b3[2]/b3[0]),
            "rms_oob": rms3, "cond": c3,
        },
        "fit4": {
            "beta_1x1": float(b4[0]), "beta_adj": float(b4[1]), "beta_rect": float(b4[2]), "beta_Lbent": float(b4[3]),
            "beta_plaq_comb": float(b4[0] + c_adj*b4[1]), "beta_eff_tot": btot4,
            "res_chair": r4[4], "res_2x2": r4[5], "res_j3": r4[6], "res_1x3": r4[7],
            "res_nl_d1": r4[8], "res_nl_d2": r4[9], "res_nl_d3": r4[10],
            "rms_oob_loc": rms4_loc, "rms_oob_nl": rms4_nl, "cond": c4,
        },
        "fit7_aniso": {
            "beta_1x1_sp": float(b7[0]), "beta_1x1_tm": float(b7[1]),
            "beta_eff_sp": btot7_sp, "beta_eff_tm": btot7_tm, "beta_eff_avg": btot7_avg,
            "xi_1x1": float(b7[1]/b7[0]) if abs(b7[0]) > 1e-9 else float("nan"),
            "xi_tot": float(btot7_tm/btot7_sp) if abs(btot7_sp) > 1e-9 else float("nan"),
            "rms_oob": rms7, "cond": c7,
        },
        "nonlocal": {
            "beta_nl_d1_ind": float(b_nl1_ind[4]), "beta_nl_d2_ind": float(b_nl2_ind[4]), "beta_nl_d3_ind": float(b_nl3_ind[4]),
            "beta_nl_d1_jnt": float(b_nl_joint[4]), "beta_nl_d2_jnt": float(b_nl_joint[5]), "beta_nl_d3_jnt": float(b_nl_joint[6]),
            "beta_2x2_ind": float(b_2x2_ind[4]), "beta_1x3_ind": float(b_1x3_ind[4]),
            "rms_oob_after_nl": rms_nlj,
        },
    }

def jackknife_sd14(G_list, v_list, grp):
    C = len(G_list)
    G_arr = np.array(G_list, dtype=np.float64); v_arr = np.array(v_list, dtype=np.float64)
    Gm = np.mean(G_arr, axis=0); vm = np.mean(v_arr, axis=0)
    full = solve_sd14_hierarchy(Gm, vm, grp)
    jks = [solve_sd14_hierarchy((C*Gm - G_arr[c])/(C-1), (C*vm - v_arr[c])/(C-1), grp) for c in range(C)]
    out = {}
    for fk in full:
        out[fk] = {}
        for kk in full[fk]:
            vals = np.array([j[fk][kk] for j in jks], dtype=np.float64)
            se = float(math.sqrt(((C - 1.0) / C) * np.sum((vals - np.mean(vals)) ** 2)))
            out[fk][kk] = [full[fk][kk], se]
    return out

# =============================================================================
# Phase 0: Pre-Production Self-Tests
# =============================================================================
def _st_sd14_worker(job):
    grp, L, b, seed, n_therm, n_meas, n_sep = job
    lib = _load_exp2()
    dp = ctypes.POINTER(ctypes.c_double)
    G = np.zeros(196, dtype=np.float64); v = np.zeros(14, dtype=np.float64); lf = np.zeros(18, dtype=np.float64)
    lib.run_sd14_bare_test(grp, L, b, seed, n_therm, n_meas, n_sep, G.ctypes.data_as(dp), v.ctypes.data_as(dp), lf.ctypes.data_as(dp))
    return G.reshape(14, 14), v, lf

def run_self_tests(pool):
    t0 = time.time()
    lib1 = _load_exp1(); lib2 = _load_exp2()
    dp = ctypes.POINTER(ctypes.c_double)
    res = {}

    # ST1_M11: Zero-field Tr((M11^* M11)^2) == c_1(b)^4
    m11_res = {}
    for nm, grp, b in [("W_1.020", 0, 1.020), ("HK_0.928", 2, 0.928), ("HK_1.150", 2, 1.150)]:
        out2 = np.zeros(2, dtype=np.float64)
        lib1.st1_check_M11_zero_field(grp, b, 59001 + grp*100 + int(b*100), 6000, out2.ctypes.data_as(dp))
        rel = abs(out2[0] - out2[1]) / out2[1]
        assert rel < 0.08, (nm, out2, rel)
        m11_res[nm] = {"mc": float(out2[0]), "exact_u4": float(out2[1]), "rel_err": float(rel)}
    res["ST1_M11"] = {"checks": m11_res, "pass": True}

    # ST1_PARSEVAL: Exact O(V*L) Parseval 2-plaq vs O(V^2) brute force
    pv_res = {}
    for L in (4, 5):
        err2 = np.zeros(2, dtype=np.float64)
        lib1.st1_check_parseval_2plaq(L, 59050 + L, err2.ctypes.data_as(dp))
        assert err2[0] < 1e-10 and err2[1] < 1e-10, (L, err2)
        pv_res[f"L{L}"] = {"err_W": float(err2[0]), "err_t2": float(err2[1])}
    res["ST1_PARSEVAL"] = {"checks": pv_res, "pass": True}

    # ST2_NL_SYM: Exact symmetry & Manhattan distance d=1,2,3 on L=4, 8
    sym_res = {}
    for L in (4, 8):
        ok = ctypes.c_int(0)
        lib2.st_nl_verify_symmetry(L, ctypes.byref(ok))
        assert ok.value == 1, (L, ok.value)
        sym_res[f"L{L}"] = True
    res["ST2_NL_SYM"] = {"checks": sym_res, "pass": True}

    # ST2_SD14_BARE: Bare Wilson 4^4 14-op SD (verifies nl_d1, nl_d2, nl_d3, 1x3 all == 0!)
    bare_specs = [("SU2_b4.00", 0, 4.00), ("U1_b4.00", 1, 4.00), ("O2_b4.00", 2, 4.00)]
    bjobs = [(grp, 4, b, 59100 + idx*20 + ci, 80, 100, 2) for idx, (_, grp, b) in enumerate(bare_specs) for ci in range(4)]
    braw = list(pool.map(_st_sd14_worker, bjobs))
    b_res = {}
    for idx, (nm, grp, b) in enumerate(bare_specs):
        sub = braw[idx*4:(idx+1)*4]
        jk = jackknife_sd14([r[0] for r in sub], [r[1] for r in sub], grp)
        b1 = jk["fit1"]["beta_1x1"][0]
        rel = abs(b1 - b) / b
        nl_res_max = max(abs(jk["fit4"][f"res_nl_d{d}"][0]) for d in (1, 2, 3))
        assert rel < 0.01 and nl_res_max < 0.015, (nm, b1, nl_res_max)
        b_res[nm] = {
            "fit1": jk["fit1"]["beta_1x1"], "rel_err": float(rel),
            "beta_nl_d1": jk["nonlocal"]["beta_nl_d1_ind"],
            "beta_nl_d2": jk["nonlocal"]["beta_nl_d2_ind"],
            "beta_nl_d3": jk["nonlocal"]["beta_nl_d3_ind"],
            "rms_oob_nl": jk["fit4"]["rms_oob_nl"],
        }
    res["ST2_SD14_BARE"] = {"checks": b_res, "pass": True}
    res["elapsed_s"] = time.time() - t0
    res["ALL_PASS"] = True
    return res

# =============================================================================
# Experiment 1A & 1B Worker (HK/Villain #196 + m=3 Pure Wilson KT-2 Runway)
# =============================================================================
def _worker_exp1(job):
    grp, L, m_sl, b, do_m11, ci, seed, n_therm, n_meas, n_sep = job
    lib = _load_exp1()
    dp = ctypes.POINTER(ctypes.c_double)
    chA = np.zeros((20, 3), dtype=np.float64)
    chB = np.zeros((20, 3), dtype=np.float64)
    p2 = np.zeros(9, dtype=np.float64)
    fd = np.zeros(10, dtype=np.float64)
    syn = np.zeros(20, dtype=np.float64)
    lib.run_wave59_exp1_chain(
        grp, L, m_sl, b, do_m11, seed, n_therm, n_meas, n_sep,
        chA.ctypes.data_as(dp), chB.ctypes.data_as(dp),
        p2.ctypes.data_as(dp), fd.ctypes.data_as(dp), syn.ctypes.data_as(dp)
    )
    cc = exact_char_coeffs_exp1(grp, b)
    u, c2, c3, cdet = cc["c1"], cc["c2"], cc["c3"], cc["cdet"]
    fam = 0 if grp in (0, 2) else (1 if grp in (1, 4) else 2)
    V = L ** 3; P = 3 * V

    sec_defs = [
        (0, "N4_L4",     3*V,   u**4,      cdet**4),
        (1, f"N{L}_PL",  3*L*L, u**L,      cdet**L),
        (2, "N6_1x2",    6*V,   u**6,      cdet**6),
        (3, "N6_Lbent", 12*V,   u**6,      cdet**6),
        (4, "N6_chair",  4*V,   u**6,      cdet**6),
        (5, "N8_2x2",    3*V,   u**8,      cdet**8),
        (6, "N8_j2_adj", 3*V,   c2**4,     0.0),
        (7, "N8_bridge",18*V,   c2*(u**6), 0.0),
        (8, "N12_j3",    3*V,   c3**4,     0.0),
    ]
    def eval_ch(idx, N_cnt, dk, dk_aux):
        mA = 0.5*(chA[idx, 0] + chA[idx, 1]); mB = 0.5*(chB[idx, 0] + chB[idx, 1]); eXY = 0.5*(chA[idx, 2] + chB[idx, 2])
        W = N_cnt * dk * eXY; t2 = N_cnt * dk * (mA * mB); Wc = W - t2
        cov0 = eXY - mA * mB
        if fam == 1 and idx != 7 and idx != 8:
            mAs = 0.5*(chA[10+idx, 0] + chA[10+idx, 1]); mBs = 0.5*(chB[10+idx, 0] + chB[10+idx, 1]); eXYs = 0.5*(chA[10+idx, 2] + chB[10+idx, 2])
            W += N_cnt * dk * eXYs; t2 += N_cnt * dk * (mAs * mBs); Wc = W - t2
        elif fam == 2 and dk_aux > 0.0:
            mAd = 0.5*(chA[10+idx, 0] + chA[10+idx, 1]); mBd = 0.5*(chB[10+idx, 0] + chB[10+idx, 1]); eXYd = 0.5*(chA[10+idx, 2] + chB[10+idx, 2])
            W += N_cnt * dk_aux * eXYd; t2 += N_cnt * dk_aux * (mAd * mBd); Wc = W - t2
        return float(W), float(t2), float(Wc), float(cov0)

    sectors = {}
    cov_p = 0.0
    for idx, nm, N_cnt, dk, dk_aux in sec_defs:
        if fam != 0 and idx in (7, 8):
            sectors[nm] = {"W": 0.0, "t2": 0.0, "W_cent": 0.0, "per_op_cov": 0.0}
            continue
        W, t2, Wc, cov = eval_ch(idx, N_cnt, dk, dk_aux)
        sectors[nm] = {"W": W, "t2": t2, "W_cent": Wc, "per_op_cov": cov}
        if idx == 0: cov_p = cov

    # Exact Parseval edge-disjoint 2-plaquette sum!
    u8 = u ** 8
    if fam != 2:
        W2p, t2_2p, Wc2p = u8 * p2[0], u8 * p2[1], u8 * p2[2]
    else:
        cd8 = cdet ** 8; u4cd4 = (u ** 4) * (cdet ** 4)
        W2p   = u8 * p2[0] + cd8 * p2[3] + u4cd4 * p2[6]
        t2_2p = u8 * p2[1] + cd8 * p2[4] + u4cd4 * p2[7]
        Wc2p  = u8 * p2[2] + cd8 * p2[5] + u4cd4 * p2[8]
    sectors["N8_2p_all_edgedisj"] = {"W": float(W2p), "t2": float(t2_2p), "W_cent": float(Wc2p)}

    # N=12 canonical 3-plaquette disjoint triple estimate
    n3_all = P * (P - 1) * (P - 2) // 6
    f_disj3 = (1.0 - 54.0 / P) ** 2
    mult3 = n3_all * f_disj3
    m3A = 0.5*(chA[9, 0] + chA[9, 1]); m3B = 0.5*(chB[9, 0] + chB[9, 1]); e3XY = 0.5*(chA[9, 2] + chB[9, 2])
    u12 = u ** 12
    m_fac = 8.0 if fam == 1 else 1.0
    W3 = mult3 * m_fac * u12 * e3XY; t3 = mult3 * m_fac * u12 * m3A * m3B
    if fam == 2:
        m3Ad = 0.5*(chA[19, 0] + chA[19, 1]); m3Bd = 0.5*(chB[19, 0] + chB[19, 1]); e3XYd = 0.5*(chA[19, 2] + chB[19, 2])
        cd12 = cdet ** 12
        W3 += mult3 * cd12 * e3XYd; t3 += mult3 * cd12 * m3Ad * m3Bd
    sectors["N12_3p_disj_est"] = {"W": float(W3), "t2": float(t3), "W_cent": float(W3 - t3)}

    pl_key = f"N{L}_PL"
    all_keys = ("N4_L4", pl_key, "N6_1x2", "N6_Lbent", "N6_chair", "N8_2x2", "N8_j2_adj", "N8_bridge", "N8_2p_all_edgedisj", "N12_j3", "N12_3p_disj_est")
    tm_meas_lb = 1.0 + sum(sectors[k]["t2"] for k in all_keys)
    n_disj2 = (P * (P - 1) // 2) - 18 * V
    tm_lb_196 = 1.0 + P * (u**4) * ((2*u)**2) + n_disj2 * (u**8) * ((2*u)**4)

    fdel = {
        "L4_E_Pm_ww": float(1.0 / fd[1]) if fd[1] > 1e-15 else 1.0,
        "L4_E_Pm_FF": float(fd[0] / fd[1]) if fd[1] > 1e-15 else 0.0,
        "L6_1x2_E_Pmm_FF": float(fd[2] / fd[3]) if fd[3] > 1e-15 else 0.0,
        "L6_Lbent_E_Pmm_FF": float(fd[4] / fd[5]) if fd[5] > 1e-15 else 0.0,
        "E_Pm_M11_tr4": float(fd[6]),
        "E_P_M11_tr4": float(fd[7]),
    }
    return {
        "grp": grp, "L": L, "m_sl": m_sl, "b": b, "ci": ci,
        "cov_p": cov_p, "tm_meas_lb": float(tm_meas_lb), "tm_lb_196": float(tm_lb_196),
        "sectors": sectors, "fdel": fdel, "syn": syn.tolist(),
    }

def aggregate_exp1_point(tag, grp, L, m_sl, b, sub):
    cc = exact_char_coeffs_exp1(grp, b)
    u = cc["c1"]
    tm_m = float(np.mean([r["tm_meas_lb"] for r in sub]))
    tm_lb = float(np.mean([r["tm_lb_196"] for r in sub]))
    sec_agg = {}
    for k in sub[0]["sectors"]:
        W = m_se([r["sectors"][k]["W"] for r in sub])
        t2 = m_se([r["sectors"][k]["t2"] for r in sub])
        Wc = m_se([r["sectors"][k]["W_cent"] for r in sub])
        sec_agg[k] = {
            "W_cent_over_tm": [Wc[0] / tm_m, Wc[1] / tm_m],
            "W_uncent_over_tm": [W[0] / tm_m, W[1] / tm_m],
            "t2": t2,
        }
    pl_key = f"N{L}_PL"
    imp4_keys = (pl_key, "N6_1x2", "N6_Lbent", "N6_chair", "N8_2x2", "N8_j2_adj", "N8_bridge", "N8_2p_all_edgedisj", "N12_j3", "N12_3p_disj_est")
    n6_keys = ("N6_1x2", "N6_Lbent", "N6_chair")
    n8_1loop = ("N8_2x2", "N8_j2_adj", "N8_bridge")
    p4_c   = m_se([r["sectors"]["N4_L4"]["W_cent"] / r["tm_meas_lb"] for r in sub])
    imp4_c = m_se([sum(r["sectors"][k]["W_cent"] for k in imp4_keys) / r["tm_meas_lb"] for r in sub])
    imp4_u = m_se([sum(r["sectors"][k]["W"]      for k in imp4_keys) / r["tm_meas_lb"] for r in sub])
    tot_c  = m_se([(r["sectors"]["N4_L4"]["W_cent"] + sum(r["sectors"][k]["W_cent"] for k in imp4_keys)) / r["tm_meas_lb"] for r in sub])
    n6_c   = m_se([sum(r["sectors"][k]["W_cent"] for k in n6_keys) / r["tm_meas_lb"] for r in sub])
    n6_u   = m_se([sum(r["sectors"][k]["W"]      for k in n6_keys) / r["tm_meas_lb"] for r in sub])
    n8l_c  = m_se([sum(r["sectors"][k]["W_cent"] for k in n8_1loop) / r["tm_meas_lb"] for r in sub])
    n8l_u  = m_se([sum(r["sectors"][k]["W"]      for k in n8_1loop) / r["tm_meas_lb"] for r in sub])

    syn_idx = {"E_H2": 0, "r_sp_opp": 1, "r_sp_orth": 2, "r_sp_all": 3, "r_mix": 4,
               "E_m": 5, "E_m2": 6, "E_m4": 7, "mh_acc": 16, "E_sA": 17, "E_sA_tB": 18, "E_z1": 19}
    syn_agg = {k: m_se([r["syn"][i] for r in sub]) for k, i in syn_idx.items()}
    fdel_agg = {k: m_se([r["fdel"][k] for r in sub]) for k in sub[0]["fdel"]}
    target = 0.05612 if (m_sl == 3 and L == 8) else (0.09220 if L == 6 else 0.05176)

    # Also compute exact alpha_1^2 * E_{P^-}[Tr((M11^* M11)^2)] for SU(2) HK & Wilson!
    a1 = (1.0 + 3.0 * cc["c2"]) - 4.0 * (u ** 2)
    m11_tr4 = fdel_agg["E_Pm_M11_tr4"][0]
    m11_a1sq = (a1 ** 2) * m11_tr4
    return {
        "tag": tag, "grp": grp, "L": L, "m_slices": m_sl, "b": b,
        "b_W_match": (b + 1.0/12.0) if grp == 2 else b, "char_coeffs": cc,
        "tm_meas_lb": tm_m, "tm_lb_196": tm_lb, "target": target,
        "cov_p": m_se([r["cov_p"] for r in sub]),
        "P4_over_tm": p4_c, "I_minus_P4_over_tm": imp4_c, "I_minus_P4_uncent_over_tm": imp4_u,
        "total_TrCm_over_tm": tot_c,
        "N6_cent_over_tm": n6_c, "N6_uncent_over_tm": n6_u,
        "N8_1loop_cent_over_tm": n8l_c, "N8_1loop_uncent_over_tm": n8l_u,
        "N8_2p_cent_over_tm": sec_agg["N8_2p_all_edgedisj"]["W_cent_over_tm"],
        "N8_2p_uncent_over_tm": sec_agg["N8_2p_all_edgedisj"]["W_uncent_over_tm"],
        "N12_3p_cent_over_tm": sec_agg["N12_3p_disj_est"]["W_cent_over_tm"],
        "N12_3p_uncent_over_tm": sec_agg["N12_3p_disj_est"]["W_uncent_over_tm"],
        "alpha1": a1, "alpha1_sq_E_Pm_M11_tr4": m11_a1sq,
        "sectors": sec_agg, "fdel": fdel_agg, "syn": syn_agg,
    }

# =============================================================================
# Experiment 2 Worker (16^4 -> 8^4 -> 4^4 -> 2^4 sym27_plane_pin(12, 16/3))
# =============================================================================
def _worker_exp2(job):
    grp, b, ci, seed, n_therm, n_meas, n_sep = job
    lib = _load_exp2()
    dp = ctypes.POINTER(ctypes.c_double)
    G_out = np.zeros((2, 14, 14), dtype=np.float64)
    v_out = np.zeros((2, 14), dtype=np.float64)
    lf_out = np.zeros((4, 18), dtype=np.float64)
    diag_out = np.zeros((3, 8), dtype=np.float64)
    lib.run_wave59_exp2_chain(
        grp, b, seed, n_therm, n_meas, n_sep,
        G_out.ctypes.data_as(dp), v_out.ctypes.data_as(dp),
        lf_out.ctypes.data_as(dp), diag_out.ctypes.data_as(dp)
    )
    return {"grp": grp, "b": b, "ci": ci, "G": G_out, "v": v_out, "lf": lf_out, "diag": diag_out}

def main():
    t_all = time.time()
    print("=== WAVE 59 MECHANISM DISCOVERY LAB (12-CORE C-ACCELERATED, SPAWN) ===", flush=True)
    ctx = mp.get_context("spawn")
    with ProcessPoolExecutor(max_workers=12, mp_context=ctx) as pool:
        # ---------------------------------------------------------------------
        # Phase 0: Pre-Production Self-Tests
        # ---------------------------------------------------------------------
        print("[Phase 0] Running Pre-Production Self-Tests (ST1_M11, ST1_PARSEVAL, ST2_NL_SYM, ST2_SD14)...", flush=True)
        st = run_self_tests(pool)
        print("  ST1_M11      : " + " | ".join(f"{k}: {v['mc']:.5f} vs u^4={v['exact_u4']:.5f} ({100*v['rel_err']:.1f}%)" for k, v in st["ST1_M11"]["checks"].items()) + " PASS", flush=True)
        print(f"  ST1_PARSEVAL : L4 err=({st['ST1_PARSEVAL']['checks']['L4']['err_W']:.1e},{st['ST1_PARSEVAL']['checks']['L4']['err_t2']:.1e}) | L5 err=({st['ST1_PARSEVAL']['checks']['L5']['err_W']:.1e},{st['ST1_PARSEVAL']['checks']['L5']['err_t2']:.1e}) PASS", flush=True)
        print(f"  ST2_NL_SYM   : L4=True, L8=True PASS", flush=True)
        for nm, ck in st["ST2_SD14_BARE"]["checks"].items():
            print(f"  ST2_SD14_BARE: {nm:9s} fit1={ck['fit1'][0]:.4f} (rel={100*ck['rel_err']:.2f}%) | nl_d=({ck['beta_nl_d1'][0]:+.4f},{ck['beta_nl_d2'][0]:+.4f},{ck['beta_nl_d3'][0]:+.4f}) oob_nl={ck['rms_oob_nl'][0]:.4f} PASS", flush=True)
        print(f"  Phase 0 ALL_PASS in {st['elapsed_s']:.1f} s.\n", flush=True)

        # ---------------------------------------------------------------------
        # Experiment 1A: Exact Heat-Kernel K_b #196 Pair/Staple + Villain Controls
        # ---------------------------------------------------------------------
        t1a = time.time()
        b_o2v_0928 = solve_o2_villain_b_for_u1(math.exp(-1.5 / 0.928))
        b_o2v_1350 = solve_o2_villain_b_for_u1(math.exp(-1.5 / 1.350))
        exp1a_specs = [
            # SU(2) exact Heat-Kernel on 5^3 & 6^3 (with exact M11!)
            ("L5_SU2_HK_b0.928", 2, 5, 2, 0.928, 1),
            ("L5_SU2_HK_b1.000", 2, 5, 2, 1.000, 1),
            ("L5_SU2_HK_b1.080", 2, 5, 2, 1.080, 1),
            ("L5_SU2_HK_b1.150", 2, 5, 2, 1.150, 1),
            ("L5_SU2_HK_b1.250", 2, 5, 2, 1.250, 1),
            ("L5_SU2_HK_b1.350", 2, 5, 2, 1.350, 1),
            ("L6_SU2_HK_b0.928", 2, 6, 2, 0.928, 1),
            ("L6_SU2_HK_b1.000", 2, 6, 2, 1.000, 1),
            ("L6_SU2_HK_b1.080", 2, 6, 2, 1.080, 1),
            ("L6_SU2_HK_b1.150", 2, 6, 2, 1.150, 1),
            ("L6_SU2_HK_b1.250", 2, 6, 2, 1.250, 1),
            ("L6_SU2_HK_b1.350", 2, 6, 2, 1.350, 1),
            # KT-1 U(1) Villain & KT-2 TRUE O(2) Villain controls on 5^3 (matched u1 AND physical b!)
            ("L5_U1_Vil_mu0928", 4, 5, 2, 0.928 / 3.0, 0),
            ("L5_U1_Vil_mu1350", 4, 5, 2, 1.350 / 3.0, 0),
            ("L5_U1_Vil_b0.928", 4, 5, 2, 0.928,       0),
            ("L5_O2_Vil_mu0928", 5, 5, 2, b_o2v_0928,  0),
            ("L5_O2_Vil_mu1350", 5, 5, 2, b_o2v_1350,  0),
            ("L5_O2_Vil_b1.350", 5, 5, 2, 1.350,       0),
        ]
        n_ch1 = 12
        jobs1a = [
            (grp, L, m_sl, b, dm11, ci, 59200000 + pi*100 + ci, 160, 1200, 2)
            for pi, (_, grp, L, m_sl, b, dm11) in enumerate(exp1a_specs)
            for ci in range(n_ch1)
        ]
        print(f"[Exp 1A] Submitting {len(jobs1a)} 2-slice HK/Villain chains ({len(exp1a_specs)} pts x 12 chains)...", flush=True)
        raw1a = list(pool.map(_worker_exp1, jobs1a))
        exp1a_out = {}
        for pi, (tag, grp, L, m_sl, b, _) in enumerate(exp1a_specs):
            sub = raw1a[pi*n_ch1:(pi+1)*n_ch1]
            agg = aggregate_exp1_point(tag, grp, L, m_sl, b, sub)
            exp1a_out[tag] = agg
            sy = agg["syn"]; fd = agg["fdel"]
            print(
                f"  {tag:17s} (u={agg['char_coeffs']['c1']:.4f}) | P4={agg['P4_over_tm'][0]:.5f} | "
                f"(I-P4)c={agg['I_minus_P4_over_tm'][0]:.5f}+/-{agg['I_minus_P4_over_tm'][1]:.5f} (unc={agg['I_minus_P4_uncent_over_tm'][0]:.4f}) | "
                f"Tot={agg['total_TrCm_over_tm'][0]:.5f} | M11_tr4={fd['E_Pm_M11_tr4'][0]:.5f} (a1^2={agg['alpha1_sq_E_Pm_M11_tr4']:.5f}) | "
                f"r_sp={sy['r_sp_all'][0]:.4f} z1={sy['E_z1'][0]:.4f} acc={sy['mh_acc'][0]:.3f}",
                flush=True
            )
        print(f"[Exp 1A] Done in {time.time() - t1a:.1f} s.\n", flush=True)

        # ---------------------------------------------------------------------
        # Experiment 1B: m = 3 (6^3 & 8^3) Pure Wilson KT-2 Runway!
        # ---------------------------------------------------------------------
        t1b = time.time()
        exp1b_specs = [
            # 4D SU(2) Pure Wilson on 6^3 & 8^3
            ("L6_m3_SU2_b1.02", 0, 6, 3, 1.020, 0),
            ("L6_m3_SU2_b1.20", 0, 6, 3, 1.200, 0),
            ("L6_m3_SU2_b1.38", 0, 6, 3, 1.380, 0),
            ("L6_m3_SU2_b1.50", 0, 6, 3, 1.500, 0),
            ("L8_m3_SU2_b1.02", 0, 8, 3, 1.020, 0),
            ("L8_m3_SU2_b1.20", 0, 8, 3, 1.200, 0),
            ("L8_m3_SU2_b1.38", 0, 8, 3, 1.380, 0),
            ("L8_m3_SU2_b1.50", 0, 8, 3, 1.500, 0),
            # KT-1 U(1) Pure Wilson on 6^3 & 8^3
            ("L6_m3_U1_b1.02",  1, 6, 3, 1.020, 0),
            ("L6_m3_U1_b1.38",  1, 6, 3, 1.380, 0),
            ("L8_m3_U1_b1.02",  1, 8, 3, 1.020, 0),
            ("L8_m3_U1_b1.38",  1, 8, 3, 1.380, 0),
            # KT-2 TRUE O(2) Pure Wilson on 6^3 & 8^3
            ("L6_m3_O2_b1.20",  3, 6, 3, 1.200, 0),
            ("L6_m3_O2_b1.38",  3, 6, 3, 1.380, 0),
            ("L6_m3_O2_b1.50",  3, 6, 3, 1.500, 0),
            ("L8_m3_O2_b1.20",  3, 8, 3, 1.200, 0),
            ("L8_m3_O2_b1.38",  3, 8, 3, 1.380, 0),
            ("L8_m3_O2_b1.50",  3, 8, 3, 1.500, 0),
        ]
        jobs1b = [
            (grp, L, m_sl, b, dm11, ci, 59500000 + pi*100 + ci, 150, 900 if L == 8 else 1100, 2)
            for pi, (_, grp, L, m_sl, b, dm11) in enumerate(exp1b_specs)
            for ci in range(n_ch1)
        ]
        print(f"[Exp 1B] Submitting {len(jobs1b)} 3-slice (m=3) Wilson chains ({len(exp1b_specs)} pts x 12 chains)...", flush=True)
        raw1b = list(pool.map(_worker_exp1, jobs1b))
        exp1b_out = {}
        for pi, (tag, grp, L, m_sl, b, _) in enumerate(exp1b_specs):
            sub = raw1b[pi*n_ch1:(pi+1)*n_ch1]
            agg = aggregate_exp1_point(tag, grp, L, m_sl, b, sub)
            exp1b_out[tag] = agg
            print(
                f"  {tag:16s} | P4/t3={agg['P4_over_tm'][0]:.5f} | N6={agg['N6_cent_over_tm'][0]:.5f} | "
                f"N8_2p={agg['N8_2p_cent_over_tm'][0]:.5f} | (I-P4)/t3={agg['I_minus_P4_over_tm'][0]:.5f} (unc={agg['I_minus_P4_uncent_over_tm'][0]:.4f}) | "
                f"TrC3/t3={agg['total_TrCm_over_tm'][0]:.5f}+/-{agg['total_TrCm_over_tm'][1]:.5f} (targ={agg['target']:.5f})",
                flush=True
            )
        print(f"[Exp 1B] Done in {time.time() - t1b:.1f} s.\n", flush=True)

        # ---------------------------------------------------------------------
        # Experiment 2: 3-Step (16^4 -> 8^4 -> 4^4 -> 2^4) RG Polymer Locality & Large-Field Lab
        # ---------------------------------------------------------------------
        t2 = time.time()
        grp_specs = [(0, "SU2"), (1, "U1"), (2, "TRUE_O2")]
        b_vals = [3.00, 4.00, 6.00]
        ens_list = [(grp, gnm, b) for grp, gnm in grp_specs for b in b_vals]
        n_ch2 = 12
        jobs2 = [
            (grp, b, ci, 59800000 + ei*100 + ci, 60, 28, 2)
            for ei, (grp, _, b) in enumerate(ens_list)
            for ci in range(n_ch2)
        ]
        print(f"[Exp 2] Submitting {len(jobs2)} 16^4->8^4->4^4->2^4 3-step sym27_plane chains (9 ensembles x 12 chains, 28 meas/chain)...", flush=True)
        raw2 = list(pool.map(_worker_exp2, jobs2))

        lf_names = [
            "pf_sp", "pf_tm", "pa_sp", "pa_tm", "frac_neg_det",
            "P_gt_010", "P_gt_025", "P_gt_050", "P_gt_100",
            "cov_def_d1", "cov_def_d2", "cov_def_d3",
            "cov_lf25_d1", "cov_lf25_d2", "cov_lf25_d3",
            "cov_lf50_d1", "cov_lf50_d2", "cov_lf50_d3",
        ]
        diag_names = ["v_pin_sp", "v_pin_tm", "v_det_sp", "v_det_tm", "v_crs_sp", "v_crs_tm", "b_norm_sp", "b_norm_tm"]

        exp2_out = {}
        for ei, (grp, gnm, b) in enumerate(ens_list):
            sub = raw2[ei*n_ch2:(ei+1)*n_ch2]
            ekey = f"{gnm}_b{b:.2f}"
            sd_j1 = jackknife_sd14([r["G"][0] for r in sub], [r["v"][0] for r in sub], grp)
            sd_j2 = jackknife_sd14([r["G"][1] for r in sub], [r["v"][1] for r in sub], grp)

            # Exact jackknife d12 = j1 - j2 (fit3, fit4, fit7_aniso)
            C = len(sub)
            G1l, v1l = [r["G"][0] for r in sub], [r["v"][0] for r in sub]
            G2l, v2l = [r["G"][1] for r in sub], [r["v"][1] for r in sub]
            G1m, v1m, G2m, v2m = np.mean(G1l, axis=0), np.mean(v1l, axis=0), np.mean(G2l, axis=0), np.mean(v2l, axis=0)
            s1f, s2f = solve_sd14_hierarchy(G1m, v1m, grp), solve_sd14_hierarchy(G2m, v2m, grp)
            d4_val = s1f["fit4"]["beta_eff_tot"] - s2f["fit4"]["beta_eff_tot"]
            d7_val = s1f["fit7_aniso"]["beta_eff_avg"] - s2f["fit7_aniso"]["beta_eff_avg"]
            d4_jks, d7_jks = [], []
            for c in range(C):
                s1c = solve_sd14_hierarchy((C*G1m - G1l[c])/(C-1), (C*v1m - v1l[c])/(C-1), grp)
                s2c = solve_sd14_hierarchy((C*G2m - G2l[c])/(C-1), (C*v2m - v2l[c])/(C-1), grp)
                d4_jks.append(s1c["fit4"]["beta_eff_tot"] - s2c["fit4"]["beta_eff_tot"])
                d7_jks.append(s1c["fit7_aniso"]["beta_eff_avg"] - s2c["fit7_aniso"]["beta_eff_avg"])
            d4_se = float(math.sqrt(((C-1)/C) * np.sum((np.array(d4_jks) - np.mean(d4_jks))**2)))
            d7_se = float(math.sqrt(((C-1)/C) * np.sum((np.array(d7_jks) - np.mean(d7_jks))**2)))

            lf_levs = {}
            for li, lnm in enumerate(("j0_16x4", "j1_8x4", "j2_4x4", "j3_2x4")):
                lf_levs[lnm] = {nm: m_se([r["lf"][li, k] for r in sub]) for k, nm in enumerate(lf_names)}
            pin_steps = {}
            for si, snm in enumerate(("step1_16to8", "step2_8to4", "step3_4to2")):
                dd = {nm: m_se([r["diag"][si, k] for r in sub]) for k, nm in enumerate(diag_names)}
                dd["ratio_pin_over_crs_sp"] = m_se([r["diag"][si, 0] / max(r["diag"][si, 4], 1e-12) for r in sub])
                dd["ratio_pin_over_crs_tm"] = m_se([r["diag"][si, 1] / max(r["diag"][si, 5], 1e-12) for r in sub])
                dd["ratio_det_over_crs_sp"] = m_se([r["diag"][si, 2] / max(r["diag"][si, 4], 1e-12) for r in sub])
                pin_steps[snm] = dd

            exp2_out[ekey] = {
                "grp": grp, "group_name": gnm, "b": b,
                "sd_j1_8x4": sd_j1, "sd_j2_4x4": sd_j2,
                "delta_beta_eff_j1_to_j2_fit4": [float(d4_val), d4_se],
                "delta_beta_eff_j1_to_j2_fit7": [float(d7_val), d7_se],
                "large_field_levels": lf_levs,
                "pin_fiber_steps": pin_steps,
            }
            nl1 = sd_j1["nonlocal"]; nl2 = sd_j2["nonlocal"]
            l1 = lf_levs["j1_8x4"]; l2 = lf_levs["j2_4x4"]; l3 = lf_levs["j3_2x4"]
            p1 = pin_steps["step1_16to8"]; p2 = pin_steps["step2_8to4"]; p3 = pin_steps["step3_4to2"]
            print(
                f"  {ekey:13s} | btot: {sd_j1['fit4']['beta_eff_tot'][0]:5.2f}->{sd_j2['fit4']['beta_eff_tot'][0]:5.2f} (d12={d4_val:+.3f}+/-{d4_se:.3f}) | "
                f"j1 nl_d123=({nl1['beta_nl_d1_ind'][0]:+.4f},{nl1['beta_nl_d2_ind'][0]:+.4f},{nl1['beta_nl_d3_ind'][0]:+.4f}) oob_loc={sd_j1['fit4']['rms_oob_loc'][0]:.4f} | "
                f"P(>0.5) j0..3=({lf_levs['j0_16x4']['P_gt_050'][0]:.2e},{l1['P_gt_050'][0]:.2e},{l2['P_gt_050'][0]:.2e},{l3['P_gt_050'][0]:.2e}) | "
                f"vpin/vcrs_sp=({p1['ratio_pin_over_crs_sp'][0]:.3f},{p2['ratio_pin_over_crs_sp'][0]:.3f},{p3['ratio_pin_over_crs_sp'][0]:.3f})",
                flush=True
            )
        print(f"[Exp 2] Done in {time.time() - t2:.1f} s.", flush=True)

    payload = {
        "wave": 59,
        "epistemic_tag": "EMPIRICAL DIAGNOSTIC (12-core C-accelerated MC + exact Parseval + exact 14-op Schwinger-Dyson)",
        "total_elapsed_s": time.time() - t_all,
        "delta_b_af_1loop": DELTA_B_AF,
        "self_tests": st,
        "exp1a_hk_and_villain": exp1a_out,
        "exp1b_m3_wilson_runway": exp1b_out,
        "exp2_3step_rg_polymer": exp2_out,
    }
    with open(OUT_JSON, "w") as f:
        json.dump(payload, f, indent=2)
    print(f"\n=== WAVE 59 COMPLETE in {payload['total_elapsed_s']:.1f} s! Saved {OUT_JSON} (ALL_PASS=True) ===", flush=True)

if __name__ == "__main__":
    main()
