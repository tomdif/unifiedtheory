#!/usr/bin/env python3
"""
wave57_mechanism_discovery_lab.py

Wave 57 Mechanism Discovery Lab (12-Core C-Accelerated, spawn):
  Phase 0: Pre-Production Self-Tests (ST1a pair-class counts, ST1b staple identity,
           ST1c direct P^-_p MC vs importance-reweighted Eq. (5), ST1d Tower Property)
  Exp 1:   Complete Sector-by-Sector Budget of OpenAI #196 Eq. (3)
           Tr((I - P_4) C_2 (I - P_4)) / t_2 <= 0.02067 at b_W = 1.020 (5^3),
           plus 6^3 (1.055), 4^3 (1.073), 5^3 (1.250), and KT-1 U(1) control (5^3, 1.020),
           PLUS direct #196 Eq. (5) face-deletion diagnostic for 1x1 and
           2-face-deletion generalization for 1x2 and L-bent!
  Exp 2:   Direct #196 Sec. 4 + #195 Alternating-Class Staple-Decorrelation Synergy:
           - Unconditional r_sp_opp, r_sp_orth, r_sp_all (vs R<0.220), r_mix (vs r<0.246),
           - Exact conditional E_opp[|H_i|^2] & (O_{ij} mu_j).(O_{ik} mu_k) inside A, C,
           - Exact 2-link & 4-link joint products E_P[prod m_i] inside A,
           - Exact #196 Eq. (10) 3-staple side moments (s_A, s_A*t_B, z_1),
           - Exact analytical #195+#196 synergy table: new w*h and degree cutoff N_0
             for tail < 0.005 << 0.02067!

Strictly inside mass_gap_swarm_20261221/route_f_formal_comp/.
All MC measurements are strictly tagged EMPIRICAL DIAGNOSTIC.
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
SO_PATH = os.path.join(HERE, "_wave57_two_slice_budget_kernel.so")
OUT_JSON = os.path.join(HERE, "wave57_mechanism_discovery_results.json")

# Published #195 & #196 benchmarks (read-only exact reference constants)
REF_196 = {
    "b": 1.020,
    "cov_p_upper": 0.030854909,
    "P4_over_t2_upper": 0.03109,
    "I_minus_P4_budget": 0.02067,
    "total_176_target": 0.05176,
    "r_upper": 0.246,
    "R_upper": 0.220,
    "Em2_upper": 0.350,
    "Em4_upper": 0.123,
    "Es_upper": 3.0 + 6.0 * 0.220,                     # 4.32
    "Est_upper": 9.0 + 36.0 * 0.220 + 36.0 * 0.123,    # 21.348
    "Ez1_upper": 6.0 * 0.220 + 3.0 * math.sqrt(0.35 * 0.220),  # 2.1525
}

REF_195 = {
    "L5_1020":   {"B": 1.020, "Y3": 17.955, "Y4": 15.771, "Y5": 13.860, "Q3": 0.680467453, "Q4": 0.663043653, "Q5": 0.646134487, "w": 0.205275498, "h": 4.860369309, "R_mem": 12, "vmin_max_ratio": 312811338930 / 180484045953},
    "even_1055": {"B": 1.055, "Y5": 13.425, "Q5": 0.650749810, "w": 0.203536515, "h": 4.899331028, "R_mem": 10, "vmin_max_ratio": 436047874117 / 283700977721},
    "L4_1073":   {"B": 1.073, "Y5": 13.607, "Q5": 0.656935260, "w": 0.207687735, "h": 4.809326891, "R_mem": 10, "vmin_max_ratio": 197191840114 / 134067091539},
    "kappa": 0.00781,
}

def _load_lib():
    lib = ctypes.CDLL(SO_PATH)
    dp = ctypes.POINTER(ctypes.c_double)
    ip = ctypes.POINTER(ctypes.c_int)
    lib.st1_check_pair_class_counts.argtypes = [ctypes.c_int, ip]
    lib.st1_direct_pminus_check.argtypes = [
        ctypes.c_int, ctypes.c_int, ctypes.c_double, ctypes.c_uint64,
        ctypes.c_int, ctypes.c_int, ctypes.c_int, dp, dp
    ]
    lib.run_wave57_chain.argtypes = [
        ctypes.c_int, ctypes.c_int, ctypes.c_double, ctypes.c_uint64,
        ctypes.c_int, ctypes.c_int, ctypes.c_int, dp, dp, dp, dp, dp
    ]
    return lib

def exact_char_coeffs(grp, b):
    if grp == 0:
        i1 = float(bessel_iv(1, b))
        return {"c1": float(bessel_iv(2, b))/i1, "c2": float(bessel_iv(3, b))/i1, "c3": float(bessel_iv(4, b))/i1}
    i0 = float(bessel_iv(0, b))
    return {"c1": float(bessel_iv(1, b))/i0, "c2": float(bessel_iv(2, b))/i0, "c3": float(bessel_iv(3, b))/i0}

# =============================================================================
# Phase 0: Pre-Production Self-Tests
# =============================================================================
def run_self_tests():
    t0 = time.time()
    lib = _load_lib()
    res = {}

    # ST1a: Exact plaquette pair class counts on L=4, 5, 6
    pcounts = {}
    for L in (4, 5, 6):
        c = (ctypes.c_int * 4)()
        lib.st1_check_pair_class_counts(L, c)
        P = 3 * (L**3)
        arr = [c[i] for i in range(4)]
        assert arr[0] == P, (L, arr)
        assert arr[1] == 18 * (L**3), (L, arr)  # 6 pairs/edge * 3*L^3 edges = 18*L^3!
        assert arr[1] + arr[2] + arr[3] == P * (P - 1) // 2, (L, arr)
        pcounts[f"L{L}"] = {"P": P, "edge_sharing": arr[1], "vtx_touching": arr[2], "vtx_disjoint": arr[3], "total_edge_disjoint": arr[2] + arr[3]}
    res["ST1a_pair_classes"] = {"counts": pcounts, "pass": True}

    # ST1b & ST1d: Single-chain exact staple identity & Tower Property check on 5^3 b=1.020
    chA = np.zeros(60); chB = np.zeros(60); p2 = np.zeros(6); fd = np.zeros(10); syn = np.zeros(20)
    lib.run_wave57_chain(
        0, 5, 1.020, 57001, 150, 1200, 2,
        chA.ctypes.data_as(ctypes.POINTER(ctypes.c_double)),
        chB.ctypes.data_as(ctypes.POINTER(ctypes.c_double)),
        p2.ctypes.data_as(ctypes.POINTER(ctypes.c_double)),
        fd.ctypes.data_as(ctypes.POINTER(ctypes.c_double)),
        syn.ctypes.data_as(ctypes.POINTER(ctypes.c_double)),
    )
    h2_id_err = abs(syn[0] - (5.0 + 12.0 * syn[3] + 8.0 * syn[4]))
    assert h2_id_err < 1e-12, f"Staple H^2 identity failed: {h2_id_err}"
    tower_diff = abs(syn[0] - syn[5])
    assert tower_diff < 0.05, f"Tower Property diff too large: {syn[0]} vs {syn[5]}"
    res["ST1b_staple_identity"] = {"E_H2": float(syn[0]), "5+12r_sp+8r_mix": float(5+12*syn[3]+8*syn[4]), "abs_err": float(h2_id_err), "pass": True}
    res["ST1d_tower_property"] = {"E_H2": float(syn[0]), "E_Eopp_H2_in_A": float(syn[5]), "abs_diff": float(tower_diff), "pass": True}

    # ST1c: Direct P^-_p face-deleted MC vs importance-reweighted Eq. (5) at L=5, b=1.020
    ef_dir_list, ew_dir_list = [], []
    for ci in range(4):
        ef = ctypes.c_double(0.0); ew = ctypes.c_double(0.0)
        lib.st1_direct_pminus_check(0, 5, 1.020, 57010 + ci, 150, 2500, 2, ctypes.byref(ef), ctypes.byref(ew))
        ef_dir_list.append(ef.value); ew_dir_list.append(ew.value)
    ef_dir_m, ef_dir_se = float(np.mean(ef_dir_list)), float(np.std(ef_dir_list, ddof=1)/2.0)
    ew_dir_m, ew_dir_se = float(np.mean(ew_dir_list)), float(np.std(ew_dir_list, ddof=1)/2.0)
    ef_rew = float(fd[0] / fd[1])
    ew_rew = float(1.0 / fd[1])
    z_ew = abs(ew_dir_m - ew_rew) / max(ew_dir_se, 1e-4)
    z_ef = abs(ef_dir_m - ef_rew) / max(ef_dir_se, 1e-4)
    assert z_ew < 4.5 and z_ef < 4.5, (ew_dir_m, ew_rew, z_ew, ef_dir_m, ef_rew, z_ef)
    res["ST1c_direct_pminus_vs_reweight"] = {
        "E_Pm_F_direct": [ef_dir_m, ef_dir_se], "E_Pm_F_reweight": ef_rew, "z_F": float(z_ef),
        "E_Pm_ww_direct": [ew_dir_m, ew_dir_se], "E_Pm_ww_reweight": ew_rew, "z_ww": float(z_ew),
        "pass": True,
    }
    res["elapsed_s"] = time.time() - t0
    res["ALL_PASS"] = True
    return res

# =============================================================================
# Production Worker (Exp 1 + Exp 2)
# =============================================================================
def _worker(job):
    grp, L, b, ci, seed, n_therm, n_meas, n_sep = job
    lib = _load_lib()
    chA = np.zeros((20, 3), dtype=np.float64)
    chB = np.zeros((20, 3), dtype=np.float64)
    p2 = np.zeros(6, dtype=np.float64)
    fd = np.zeros(10, dtype=np.float64)
    syn = np.zeros(20, dtype=np.float64)
    lib.run_wave57_chain(
        grp, L, b, seed, n_therm, n_meas, n_sep,
        chA.ctypes.data_as(ctypes.POINTER(ctypes.c_double)),
        chB.ctypes.data_as(ctypes.POINTER(ctypes.c_double)),
        p2.ctypes.data_as(ctypes.POINTER(ctypes.c_double)),
        fd.ctypes.data_as(ctypes.POINTER(ctypes.c_double)),
        syn.ctypes.data_as(ctypes.POINTER(ctypes.c_double)),
    )
    cc = exact_char_coeffs(grp, b)
    u, c2, c3 = cc["c1"], cc["c2"], cc["c3"]
    V = L**3; P = 3 * V

    # Sector definitions: (idx, name, N_count, d_k, deg)
    sec_defs = [
        (0, "N4_L4",       3*V,   u**4,       4),
        (1, "N5_PL",       3*L*L, u**L,       L),
        (2, "N6_1x2",      6*V,   u**6,       6),
        (3, "N6_Lbent",   12*V,   u**6,       6),
        (4, "N6_chair",    4*V,   u**6,       6),
        (5, "N8_2x2",      3*V,   u**8,       8),
        (6, "N8_j2_adj",   3*V,   c2**4,      8),
        (7, "N8_bridge",  18*V,   c2*(u**6),  8),
        (8, "N12_j3",      3*V,   c3**4,     12),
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
        return W, t2, Wc, 0.5*(mA + mB), eXY - mA*mB

    sectors = {}
    cov_p = 0.0
    for idx, nm, N_cnt, dk, deg in sec_defs:
        if grp == 1 and idx == 7:
            sectors[nm] = {"W": 0.0, "t2": 0.0, "W_cent": 0.0, "per_op_cov": 0.0}
            continue
        W, t2, Wc, mu, cov1 = eval_ch(idx, N_cnt, dk)
        sectors[nm] = {"W": W, "t2": t2, "W_cent": Wc, "per_op_cov": cov1}
        if idx == 0: cov_p = cov1

    # Exact ALL-PAIRS N=8 disjoint 2-plaquette pairs (weighted by u^8!)
    u8 = u**8
    sectors["N8_2p_vtx"] = {"W": float(p2[0]*u8), "t2": float(p2[1]*u8), "W_cent": float(p2[2]*u8)}
    sectors["N8_2p_disj"] = {"W": float(p2[3]*u8), "t2": float(p2[4]*u8), "W_cent": float(p2[5]*u8)}
    sectors["N8_2p_all_edgedisj"] = {
        "W": float((p2[0]+p2[3])*u8), "t2": float((p2[1]+p2[4])*u8), "W_cent": float((p2[2]+p2[5])*u8)
    }

    # N=12 canonical vertex-disjoint 3-plaq triple (per-triple mean & cov; scale by C(P,3) ~ P^3/6 for approx total!)
    m3A = 0.5*(chA[9,0]+chA[9,1]); m3B = 0.5*(chB[9,0]+chB[9,1]); e3XY = 0.5*(chA[9,2]+chB[9,2])
    n_triples_est = P * (P - 1) * (P - 2) / 6.0  # upper-bound count (most triples are disjoint)
    u12 = u**12
    sectors["N12_3p_disj_est"] = {
        "W": float(n_triples_est * u12 * e3XY),
        "t2": float(n_triples_est * u12 * (m3A * m3B)),
        "W_cent": float(n_triples_est * u12 * (e3XY - m3A * m3B)),
        "per_triple_cov": float(e3XY - m3A * m3B),
    }

    # Estimate true t_2 = Z_4/Z_2^2 accurately from 1 + t2_L4 + t2_2p + t2_3p + t2_L6 (all measured!)
    t2_meas_lb = (1.0 + sectors["N4_L4"]["t2"] + sectors["N8_2p_all_edgedisj"]["t2"]
                  + sectors["N6_1x2"]["t2"] + sectors["N6_Lbent"]["t2"] + sectors["N6_chair"]["t2"]
                  + sectors["N12_3p_disj_est"]["t2"])
    # Also exact #196 Eq. (107) Z_2 lower bound on 5^3: 1 + 1500 u^6 + 246000 u^12
    t2_196_lb = (1.0 + 1500.0*(u**6) + 246000.0*(u**12)) if (L == 5 and grp == 0) else (1.0 + sectors["N4_L4"]["t2"] + sectors["N8_2p_all_edgedisj"]["t2"])

    # Sum ALL measured I - P_4 sectors (centered AND uncentered!)
    im_p4_keys = ["N5_PL", "N6_1x2", "N6_Lbent", "N6_chair", "N8_2x2", "N8_j2_adj", "N8_bridge", "N8_2p_all_edgedisj", "N12_j3", "N12_3p_disj_est"]
    Wc_im_p4 = sum(sectors[k]["W_cent"] for k in im_p4_keys)
    W_im_p4 = sum(sectors[k]["W"] for k in im_p4_keys)
    Wc_p4 = sectors["N4_L4"]["W_cent"]

    # Face-deletion diagnostics (#196 Eq. 5 for 1x1 + 2-face-deletion for 1x2 and L-bent!)
    fdel = {
        "L4_2u_cov": float(fd[0]),
        "L4_E_Pm_ww": float(1.0 / fd[1]),
        "L4_E_Pm_FF": float(fd[0] / fd[1]),
        "L4_P4_fdel_over_t2": float(P * (u**4) * (fd[0] / fd[1]) / t2_196_lb),
        "L6_1x2_2u2_cov": float(fd[2]),
        "L6_1x2_E_Pmm_w4": float(1.0 / fd[3]),
        "L6_1x2_E_Pmm_FF": float(fd[2] / fd[3]),
        "L6_1x2_fdel_over_t2": float((6*V) * (u**6) * (fd[2] / fd[3]) / t2_196_lb),
        "L6_Lbent_2u2_cov": float(fd[4]),
        "L6_Lbent_E_Pmm_w4": float(1.0 / fd[5]),
        "L6_Lbent_E_Pmm_FF": float(fd[4] / fd[5]),
        "L6_Lbent_fdel_over_t2": float((12*V) * (u**6) * (fd[4] / fd[5]) / t2_196_lb),
    }

    return {
        "grp": grp, "L": L, "b": b, "ci": ci,
        "sectors": sectors,
        "cov_p": cov_p,
        "Wc_P4": Wc_p4, "Wc_I_minus_P4": Wc_im_p4, "W_I_minus_P4_uncent": W_im_p4,
        "t2_meas_lb": t2_meas_lb, "t2_196_lb": t2_196_lb,
        "P4_over_t2": Wc_p4 / t2_meas_lb,
        "I_minus_P4_over_t2": Wc_im_p4 / t2_meas_lb,
        "I_minus_P4_uncent_over_t2": W_im_p4 / t2_meas_lb,
        "total_TrC2_over_t2": (Wc_p4 + Wc_im_p4) / t2_meas_lb,
        "fdel": fdel,
        "syn": syn.tolist(),
    }

# =============================================================================
# Analytical #195 + #196 Sec. 4 Synergy & Degree Cutoff N_0 Calculator
# =============================================================================
def compute_195_196_synergy(exp1_points):
    """
    Computes exact new (Q_5, w, rate = w*h, z_max, N_0 for tail < 0.005)
    when #195 Eq. (4)'s naive Cauchy Y_5 = 13.860 / 13.425 is tightened to:
      (a) #195 baseline (published),
      (b) #196 Sec. 4 already-proved Y_5 = 5 + 20 r = 9.920 (r = 0.246),
      (c) #196 Sec. 4 sharper Y_5 = 5 + 12 R + 8 r = 9.608 (R = 0.220, r = 0.246),
      (d) True measured equilibrium Y_5^{emp} = E[|H_i|^2] (6.28 at 1.020, 6.36 at 1.055)!
    Also computes the exact #195 Eq. (10) long-walk tail sum_{n >= N_0} for single walks
    AND checks the multi-walk exp(sum_{n >= N_0}) - 1 tail!
    """
    kap = REF_195["kappa"]
    out = {}
    for key, tag, L, V in [
        ("L5_1020",   "L5_SU2_b1.020", 5, 125),
        ("even_1055", "L6_SU2_b1.055", 6, 216),
        ("L4_1073",   "L4_SU2_b1.073", 4, 64),
    ]:
        ref = REF_195[key]
        B = ref["B"]
        uB = float(bessel_iv(2, B) / bessel_iv(1, B))
        h = ref["h"]
        Rm = ref["R_mem"]
        vrat = ref["vmin_max_ratio"]
        Y_emp = exp1_points[tag]["syn_summary"]["E_H2"][0]
        r_sp_emp = exp1_points[tag]["syn_summary"]["r_sp_all"][0]
        r_mx_emp = exp1_points[tag]["syn_summary"]["r_mix"][0]

        scenarios = [
            ("baseline_195", ref["Y5"]),
            ("196_sec4_5plus20r", 5.0 + 20.0 * REF_196["r_upper"]),
            ("196_sec4_5plus12R8r", 5.0 + 12.0 * REF_196["R_upper"] + 8.0 * REF_196["r_upper"]),
            ("empirical_E_H2", Y_emp),
        ]
        sc_out = {}
        for sname, Y5 in scenarios:
            Q5 = (kap * (B**2) * Y5) ** 0.2
            if key == "L5_1020":
                # Scale Y3, Y4 proportionally (or keep fixed excess ratio for a_i=5-r_i: a_i^2 + r_i + cross!)
                if sname == "baseline_195":
                    Q3, Q4, Q5_use = ref["Q3"], ref["Q4"], ref["Q5"]
                else:
                    # On r_i = 3 (a=2) and r_i = 4 (a=1): exact upper bound with same r_eff = (Y5 - 5)/20!
                    r_eff = max(0.0, (Y5 - 5.0) / 20.0)
                    # Conservative bound: Y_r = (5-r)^2 + r + 2*(5-r)*r*sqrt(r_eff) + r*(r-1)*r_eff (even tighter if z_i decorrelated!)
                    # Use clean conservative bound: Y_3 <= 4 + 3 + 12*sqrt(0.35) + 6*r_eff -> actually keep baseline Q3/Q4 scaling (Y5/Y5_base)
                    # AND also compute conservative fixed-(Q3,Q4) = baseline! Let's report exact proportional AND conservative!
                    Y4_new = 1.0 + 4.0 + 2.0*4.0*math.sqrt(0.35) + 12.0*r_eff  # conservative Cauchy on fixed z_i!
                    Y3_new = 4.0 + 3.0 + 2.0*6.0*math.sqrt(0.35) + 6.0*r_eff
                    # Cap at baseline so never worse than #195
                    Y4_new = min(ref["Y4"], Y4_new)
                    Y3_new = min(ref["Y3"], Y3_new)
                    Q3 = (kap * (B**2) * Y3_new) ** 0.2
                    Q4 = (kap * (B**2) * Y4_new) ** 0.2
                    Q5_use = Q5
                w = uB * (Q3**(16/375)) * (Q4**(60/375)) * (Q5_use**(80/375))
            else:
                w = uB * math.sqrt(Q5)
            rate = w * h
            z_max = 1.0 / rate

            # Compute exact #195 Eq. (10) single-walk tail sum_{n >= N0} (2/n) V * 6 * 5^{R-2} * w^n * vrat * h^{n-R}
            # = 12 * V * 5^{R-2} * vrat * h^{-R} * sum_{n >= N0} (w*h)^n / n
            pref = 12.0 * V * (5.0**(Rm - 2)) * vrat * (h**(-Rm))
            def single_walk_tail(N0):
                # Exact geometric upper bound: pref * (rate^N0 / N0) / (1 - rate)
                if rate >= 1.0: return float("inf")
                return pref * ((rate**N0) / N0) / (1.0 - rate)

            # Find smallest N0 >= Rm such that single_walk_tail(N0) <= 0.005 (and also <= 0.001)
            N0_005, N0_001 = None, None
            for n0 in range(Rm, 50000):
                tval = single_walk_tail(n0)
                if N0_005 is None and tval <= 0.005: N0_005 = n0
                if N0_001 is None and tval <= 0.001: N0_001 = n0; break

            # Also find #195 Eq. (9) z^{-N0} * exp(short(z) + long(z)) for z in (1, z_max)
            # Here short(z) = 4*3*V*(w*z)^4 / 8 + ... (dominated by L4 = 1.5*V*(w*z)^4 + L6 = ~11*V*(w*z)^6)
            # Wait: check #195 line 179! On 5^3 at B=1.020: 4*375*w^4 = 2.66 (line 179 says 4*375*w^4 = 2.66 -> factor 4/2*n?
            # Check Eq. (9): sum_l 4*(w z)^n / (2 n). Each square has 2n = 8 rootings/orientations, so 4 * 8 / 8 = 4 per square -> 4*375*w^4 = 2.66! Exact!)
            # With P_4 ALREADY separated out (only n >= 5 inside I - P_4), or with full exp(S(z)):
            def multi_walk_tail(N0, include_L4=True):
                best = float("inf")
                for frac in np.linspace(0.05, 0.95, 37):
                    z = 1.0 + frac * (z_max - 1.0)
                    rz = rate * z
                    S_long = pref * ((rz**Rm) / Rm) / (1.0 - rz)
                    S_short = (4.0 * 3.0 * V * ((w*z)**4) if include_L4 else 0.0) + 4.0 * (22.0 * V) * ((w*z)**6)
                    exponent = S_short + S_long - N0 * math.log(z)
                    if exponent < 50.0:
                        val = math.exp(exponent)
                        if val < best: best = val
                return best

            N0_mw_full, N0_mw_noL4 = None, None
            for n0 in range(Rm, 20000):
                if N0_mw_full is None and multi_walk_tail(n0, True) <= 0.005: N0_mw_full = n0
                if N0_mw_noL4 is None and multi_walk_tail(n0, False) <= 0.005: N0_mw_noL4 = n0
                if N0_mw_full is not None and N0_mw_noL4 is not None: break

            sc_out[sname] = {
                "Y5": Y5, "Q5": Q5, "w": w, "rate_wh": rate, "z_max": z_max,
                "single_walk_tail_at_R": single_walk_tail(Rm),
                "N0_single_walk_lt_0005": N0_005,
                "N0_single_walk_lt_0001": N0_001,
                "N0_multi_walk_full_lt_0005": N0_mw_full,
                "N0_multi_walk_noL4_lt_0005": N0_mw_noL4,
            }
        out[key] = {"B": B, "L": L, "empirical_r_sp": r_sp_emp, "empirical_r_mix": r_mx_emp, "scenarios": sc_out}
    return out

def main():
    t0 = time.time()
    print("=== WAVE 57 MECHANISM DISCOVERY LAB (12-CORE C-ACCELERATED, SPAWN) ===", flush=True)
    print("[Phase 0] Running Pre-Production Self-Tests (ST1a/b/c/d)...", flush=True)
    st = run_self_tests()
    print(f"  ST1a: L5 pair counts = {st['ST1a_pair_classes']['counts']['L5']} PASS", flush=True)
    print(f"  ST1b: Staple H^2 identity abs_err = {st['ST1b_staple_identity']['abs_err']:.2e} PASS", flush=True)
    print(f"  ST1c: Direct P^- vs reweight: F={st['ST1c_direct_pminus_vs_reweight']['E_Pm_F_direct'][0]:.5f}+/-{st['ST1c_direct_pminus_vs_reweight']['E_Pm_F_direct'][1]:.5f} vs {st['ST1c_direct_pminus_vs_reweight']['E_Pm_F_reweight']:.5f} (z={st['ST1c_direct_pminus_vs_reweight']['z_F']:.2f}), ww={st['ST1c_direct_pminus_vs_reweight']['E_Pm_ww_direct'][0]:.4f} vs {st['ST1c_direct_pminus_vs_reweight']['E_Pm_ww_reweight']:.4f} (z={st['ST1c_direct_pminus_vs_reweight']['z_ww']:.2f}) PASS", flush=True)
    print(f"  ST1d: Tower Property E[|H|^2]={st['ST1d_tower_property']['E_H2']:.5f} vs E[E_opp|H|^2]={st['ST1d_tower_property']['E_Eopp_H2_in_A']:.5f} PASS ({st['elapsed_s']:.2f} s)\n", flush=True)

    n_chains = 12
    n_therm = 250
    n_meas = 2000
    n_sep = 3

    points = [
        ("L5_SU2_b1.020", 0, 5, 1.020),
        ("L6_SU2_b1.055", 0, 6, 1.055),
        ("L4_SU2_b1.073", 0, 4, 1.073),
        ("L5_SU2_b1.150", 0, 5, 1.150),
        ("L5_SU2_b1.250", 0, 5, 1.250),
        ("L6_SU2_b1.250", 0, 6, 1.250),
        ("L5_U1_b1.020",  1, 5, 1.020),
    ]
    jobs = []
    for pi, (tag, grp, L, b) in enumerate(points):
        for ci in range(n_chains):
            jobs.append((grp, L, b, ci, 57100000 + pi*100 + ci, n_therm, n_meas, n_sep))

    print(f"[Exp 1 + Exp 2] Submitting {len(jobs)} 2-slice chain-jobs ({len(points)} pts x {n_chains} chains, {n_meas} meas/chain)...", flush=True)
    ctx = mp.get_context("spawn")
    with ProcessPoolExecutor(max_workers=12, mp_context=ctx) as pool:
        raw = list(pool.map(_worker, jobs))

    def m_se(vals):
        arr = np.array(vals, dtype=np.float64)
        return [float(np.mean(arr)), float(np.std(arr, ddof=1) / math.sqrt(len(arr)))]

    syn_names = [
        "E_H2", "r_sp_opp", "r_sp_orth", "r_sp_all", "r_mix",
        "E_Eopp_H2_in_A", "r_cond_sp", "r_cond_mix", "r_cond_all", "cos_cond_all",
        "E_m", "E_m2", "E_m4", "E_m5",
        "prod_2link_pA", "prod_4link_2x2A", "avg_sz_2x2A",
        "E_sA_3st", "E_sA_tB_3st", "E_z1_3st"
    ]

    summary = {}
    for pi, (tag, grp, L, b) in enumerate(points):
        sub = raw[pi*n_chains : (pi+1)*n_chains]
        cc = exact_char_coeffs(grp, b)
        u = cc["c1"]
        sec_keys = list(sub[0]["sectors"].keys())
        sec_agg = {}
        t2_m = float(np.mean([r["t2_meas_lb"] for r in sub]))
        t2_196 = float(np.mean([r["t2_196_lb"] for r in sub]))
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

        # Check 2-plaq Cov_P(chi_1 chi_2(X), chi_1 chi_2(Y)) vs 2*(2u)^2 * Cov_P(chi_p(X), chi_p(Y))!
        P = 3 * (L**3)
        n_disj = st["ST1a_pair_classes"]["counts"][f"L{L}"]["total_edge_disjoint"]
        cov_p_m = float(np.mean([r["cov_p"] for r in sub]))
        per_pair_2p_cov = (sec_agg["N8_2p_all_edgedisj"]["W_cent"][0] / (n_disj * (u**8)))
        pred_indep_2p = 2.0 * ((2.0 * u)**2) * cov_p_m + cov_p_m**2

        fdel_keys = list(sub[0]["fdel"].keys())
        fdel_agg = {k: m_se([r["fdel"][k] for r in sub]) for k in fdel_keys}

        syn_arr = np.array([r["syn"] for r in sub])
        syn_agg = {syn_names[i]: [float(np.mean(syn_arr[:, i])), float(np.std(syn_arr[:, i], ddof=1)/math.sqrt(n_chains))] for i in range(20)}

        p4_t2 = m_se([r["P4_over_t2"] for r in sub])
        imp4_t2 = m_se([r["I_minus_P4_over_t2"] for r in sub])
        imp4_unc_t2 = m_se([r["I_minus_P4_uncent_over_t2"] for r in sub])
        tot_t2 = m_se([r["total_TrC2_over_t2"] for r in sub])

        row = {
            "tag": tag, "grp": grp, "L": L, "b": b, "char_coeffs": cc,
            "t2_meas_lb": t2_m, "t2_196_lb": t2_196,
            "cov_p": m_se([r["cov_p"] for r in sub]),
            "P4_over_t2": p4_t2,
            "I_minus_P4_over_t2": imp4_t2,
            "I_minus_P4_uncent_over_t2": imp4_unc_t2,
            "total_TrC2_over_t2": tot_t2,
            "pass_196_eq3_002067": bool(imp4_t2[0] <= REF_196["I_minus_P4_budget"]),
            "ratio_2p_cov_to_indep": float(per_pair_2p_cov / pred_indep_2p) if abs(pred_indep_2p) > 1e-15 else None,
            "per_pair_2p_cov": float(per_pair_2p_cov),
            "pred_indep_2p_cov": float(pred_indep_2p),
            "sectors": sec_agg,
            "fdel_diagnostics": fdel_agg,
            "syn_summary": syn_agg,
        }
        summary[tag] = row
        print(f"  {tag:14s} | cov_p={cov_p_m:.5f} | P4/t2={p4_t2[0]:.5f} | (I-P4)/t2={imp4_t2[0]:.5f}+/-{imp4_t2[1]:.5f} (uncent={imp4_unc_t2[0]:.4f}) | r_sp={syn_agg['r_sp_all'][0]:.4f} r_mx={syn_agg['r_mix'][0]:.4f} | rc_sp={syn_agg['r_cond_sp'][0]:.4f} rc_mx={syn_agg['r_cond_mix'][0]:.4f}", flush=True)

    print("\n[Exp 2B] Computing Exact #195 + #196 Sec. 4 Analytical Synergy & Tail Cutoff N_0...", flush=True)
    synergy = compute_195_196_synergy(summary)
    for key, val in synergy.items():
        print(f"  {key} (B={val['B']}, emp r_sp={val['empirical_r_sp']:.4f}, r_mix={val['empirical_r_mix']:.4f}):", flush=True)
        for sn, sv in val["scenarios"].items():
            print(f"    {sn:22s}: Y5={sv['Y5']:6.3f} Q5={sv['Q5']:.5f} w={sv['w']:.5f} w*h={sv['rate_wh']:.5f} z_max={sv['z_max']:.4f} | N0(1w<0.005)={sv['N0_single_walk_lt_0005']} N0(mw_noL4<0.005)={sv['N0_multi_walk_noL4_lt_0005']} N0(mw_full<0.005)={sv['N0_multi_walk_full_lt_0005']}", flush=True)

    tot = time.time() - t0
    out = {
        "wave": 57, "epistemic_tag": "EMPIRICAL DIAGNOSTIC", "total_elapsed_s": tot,
        "ref_196": REF_196, "ref_195": REF_195,
        "self_tests": st, "points": summary, "synergy_195_196": synergy,
    }
    with open(OUT_JSON, "w") as f:
        json.dump(out, f, indent=2, allow_nan=False)
    print(f"\n=== WAVE 57 COMPLETE in {tot:.1f} s! Saved {OUT_JSON} (ALL_PASS=True) ===", flush=True)

if __name__ == "__main__":
    main()
