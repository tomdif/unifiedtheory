#!/usr/bin/env python3
"""
wave56_mechanism_discovery_lab.py

Wave 56 Mechanism Discovery Lab (12-Core C-Accelerated, spawn):
  Phase 0: Pre-Production Self-Tests (ST1a #195 graph/degrees on 4^3/5^3/6^3,
           ST1b 2-slice 3D gauge inv, ST2 smeared-transport gauge inv & U(1) invariance)
  Exp 1:   Direct Calibration of OpenAI #195 (WILSON_ALTERNATING_LINKS.md) Slack
           and 4^3 / 5^3 / 6^3 Centered vs Uncentered Vacuum Cancellation on
           P(X, Y) = D(X, Y) mu^{x2} / Z_2 across b_W in {1.020, 1.055, 1.073, 1.250, 1.400}
           for 4D SU(2) vs KT-1 U(1) vs KT-2 TRUE O(2).
  Exp 2:   APE-Smeared #193 (WILSON_MAXWELL_WINDOW.md) Maxwell-to-Glueball IR Breakaway
           on 12^4 at b in {2.00, 2.30, 3.00, 4.00, 6.00} (SU(2), U(1), TRUE O(2)),
           comparing bare vs RP 3D-APE(2, 5, 10) vs 4D-APE(2, 5) at alpha_APE = 0.5
           on transport paths ONLY (bare measured plaquettes U_{x,12}).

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
SO_EXP1 = os.path.join(HERE, "_wave56_alt_links_2slice_kernel.so")
SO_EXP2 = os.path.join(HERE, "_wave56_smeared_maxwell_kernel.so")
OUT_JSON = os.path.join(HERE, "wave56_mechanism_discovery_results.json")

# Exact OpenAI #195 published benchmark numbers (data/wilson_alternating_links.json)
OPENAI_195_REF = {
    "even_1055": {"B": 1.055, "v": 0.649, "v2": 0.649**2, "Y": 13.425, "Q5": 0.650749810, "w": 0.203536515, "h": 4.899331028},
    "L5_1020":   {"B": 1.020, "v": 0.644, "v2": 0.644**2, "Y": 13.860, "Q5": 0.646134487, "Q4": 0.663043653, "Q3": 0.680467453, "w": 0.205275498, "h": 4.860369309},
    "L4_1073":   {"B": 1.073, "v": 0.656, "v2": 0.656**2, "Y": 13.607, "Q5": 0.656935260, "w": 0.207687735, "h": 4.809326891},
    "eq2_target": 0.0517618585,
    "tan_target": 0.0556776436,
}

VAR_NAMES = ["bare", "3D_APE2", "3D_APE5", "3D_APE10", "4D_APE2", "4D_APE5"]

def _load_exp1_lib():
    lib = ctypes.CDLL(SO_EXP1)
    dp = ctypes.POINTER(ctypes.c_double)
    ip = ctypes.POINTER(ctypes.c_int)
    lib.st1_check_alt_graph.argtypes = [ctypes.c_int, ip]
    lib.st1_2slice_gauge_check.argtypes = [ctypes.c_int, ctypes.c_int, ctypes.c_double, ctypes.c_uint64, dp]
    lib.run_2slice_chain.argtypes = [
        ctypes.c_int, ctypes.c_int, ctypes.c_double, ctypes.c_uint64, ctypes.c_int,
        ctypes.c_int, ctypes.c_int, ctypes.c_int, dp, dp, dp
    ]
    return lib

def _load_exp2_lib():
    lib = ctypes.CDLL(SO_EXP2)
    dp = ctypes.POINTER(ctypes.c_double)
    ip = ctypes.POINTER(ctypes.c_int)
    lib.st2_smeared_gauge_check.argtypes = [
        ctypes.c_int, ctypes.c_int, ctypes.c_int, ctypes.c_double, ctypes.c_double,
        ctypes.c_uint64, ctypes.c_int, ip, dp, dp
    ]
    lib.run_smeared_maxwell_chain.argtypes = [
        ctypes.c_int, ctypes.c_int, ctypes.c_int, ctypes.c_double, ctypes.c_double,
        ctypes.c_uint64, ctypes.c_int, ctypes.c_int, ctypes.c_int, ctypes.c_int,
        ctypes.c_int, ctypes.c_int, ip, dp, dp, dp, dp
    ]
    return lib

def exact_char_coeffs(grp, b):
    if grp == 0:
        i1 = float(bessel_iv(1, b))
        return {"c1": float(bessel_iv(2, b))/i1, "c2": float(bessel_iv(3, b))/i1, "c3": float(bessel_iv(4, b))/i1}
    elif grp == 1:
        i0 = float(bessel_iv(0, b))
        return {"c1": float(bessel_iv(1, b))/i0, "c2": float(bessel_iv(2, b))/i0, "c3": float(bessel_iv(3, b))/i0}
    else:
        i0 = float(bessel_iv(0, b))
        return {
            "cdet": (i0 - 1.0)/(i0 + 1.0),
            "c1": float(bessel_iv(1, b))/(i0 + 1.0),
            "c2": float(bessel_iv(2, b))/(i0 + 1.0),
            "c3": float(bessel_iv(3, b))/(i0 + 1.0),
        }

def exact_lattice_free_maxwell(Ls, Lt, n_list):
    p0 = 2.0 * math.pi * np.arange(Lt) / Lt
    ps = 2.0 * math.pi * np.arange(Ls) / Ls
    P0, P1, P2, P3 = np.meshgrid(p0, ps, ps, ps, indexing="ij")
    d0 = 4.0 * np.sin(0.5 * P0)**2
    d1 = 4.0 * np.sin(0.5 * P1)**2
    d2 = 4.0 * np.sin(0.5 * P2)**2
    d3 = 4.0 * np.sin(0.5 * P3)**2
    denom = d0 + d1 + d2 + d3
    pi12 = np.zeros_like(denom)
    mask = denom > 1e-14
    pi12[mask] = (d1[mask] + d2[mask]) / denom[mask]

    out = {}
    for n in n_list:
        w1d = np.zeros(Ls, dtype=np.float64)
        for ip, p in enumerate(ps):
            w1d[ip] = float(n * n) if abs(p) < 1e-14 else (math.sin(0.5 * n * p) / math.sin(0.5 * p))**2
        w1d /= float(n)
        W3 = w1d[:, None, None] * w1d[None, :, None] * w1d[None, None, :]
        spec = pi12 * W3[None, :, :, :]
        g_loc, g_p0_var = [], []
        for k in range(5):
            ck = np.cos(p0 * k)[:, None, None, None]
            gt = np.mean(spec * ck, axis=0)
            g_loc.append(float(np.mean(gt)))
            g_p0_var.append(float(np.mean(gt * gt) / (Ls**3)))
        c_loc = [(g_loc[k] / g_loc[0])**2 for k in range(5)]
        c_p0 = [g_p0_var[k] / g_p0_var[0] for k in range(5)]
        m_p0 = [math.log(c_p0[k-1] / c_p0[k]) if c_p0[k] > 0 else float("nan") for k in range(1, 5)]
        out[str(n)] = {
            "G0_per_color": g_loc[0], "C_loc": c_loc, "C_p0": c_p0, "m_free_p0": m_p0
        }
    return out

# =============================================================================
# Phase 0: Pre-Production Self-Tests
# =============================================================================
def run_self_tests():
    t0 = time.time()
    lib1 = _load_exp1_lib()
    lib2 = _load_exp2_lib()
    res = {}

    # ST1a: Verify #195 alternating graph & degree counts on 4^3, 5^3, 6^3
    g_info = {}
    for L in (4, 5, 6):
        c = (ctypes.c_int * 8)()
        lib1.st1_check_alt_graph(L, c)
        arr = [c[i] for i in range(8)]
        g_info[f"L{L}"] = {
            "I": arr[0], "J": arr[1], "overlap": arr[2], "conflicts": arr[3],
            "r3": arr[4], "r4": arr[5], "r5": arr[6], "other_r": arr[7],
        }
        assert arr[2] == 0 and arr[3] == 0 and arr[7] == 0, (L, arr)
        if L == 4:
            assert arr[0] == 48 and arr[1] == 48 and arr[6] == 96, arr
        elif L == 5:
            assert arr[0] == 78 and arr[1] == 78 and (arr[4], arr[5], arr[6]) == (16, 60, 80), arr
        elif L == 6:
            assert arr[0] == 162 and arr[1] == 162 and arr[6] == 324, arr
    res["ST1a_alt_graph"] = {"graphs": g_info, "pass": True}

    # ST1b: 2-slice 3D gauge invariance across L=4,5,6 and SU(2), U(1), TRUE O(2)
    gi1 = {}
    for L in (4, 5, 6):
        for grp, nm in ((0, "SU2"), (1, "U1"), (2, "O2")):
            md = ctypes.c_double(0.0)
            lib1.st1_2slice_gauge_check(grp, L, 1.055, 56000 + 10*L + grp, ctypes.byref(md))
            gi1[f"L{L}_{nm}"] = float(md.value)
            assert md.value < 1e-12, (L, nm, md.value)
    res["ST1b_2slice_gauge_inv"] = {"max_errs": gi1, "pass": True}

    # ST2: 4D smeared-transport gauge inv for ALL 6 variants + U(1) exact path invariance
    n_arr4 = (ctypes.c_int * 4)(1, 2, 3, 4)
    gi2 = {}
    u1_diff = 0.0
    for grp, nm in ((0, "SU2"), (1, "U1"), (2, "O2")):
        md = ctypes.c_double(0.0)
        ud = ctypes.c_double(0.0)
        lib2.st2_smeared_gauge_check(grp, 8, 8, 2.30, 0.5, 56100 + grp, 4, n_arr4, ctypes.byref(md), ctypes.byref(ud))
        gi2[nm] = float(md.value)
        assert md.value < 1e-12, (nm, md.value)
        if grp == 1:
            u1_diff = float(ud.value)
            assert u1_diff < 1e-14, u1_diff
    res["ST2_smeared_gauge_inv"] = {"max_errs": gi2, "u1_smear_diff": u1_diff, "pass": True}
    res["elapsed_s"] = time.time() - t0
    res["ALL_PASS"] = True
    return res

# =============================================================================
# Experiment 1 Worker (2-Slice Open Law P(X,Y) on 4^3, 5^3, 6^3)
# =============================================================================
def _exp1_worker(job):
    grp, L, b, chain_idx, seed, start_cold, n_therm, n_meas, n_sep = job
    lib = _load_exp1_lib()
    chA = np.zeros((16, 3), dtype=np.float64)
    chB = np.zeros((16, 3), dtype=np.float64)
    alt = np.zeros(16, dtype=np.float64)
    lib.run_2slice_chain(
        grp, L, b, seed, start_cold, n_therm, n_meas, n_sep,
        chA.ctypes.data_as(ctypes.POINTER(ctypes.c_double)),
        chB.ctypes.data_as(ctypes.POINTER(ctypes.c_double)),
        alt.ctypes.data_as(ctypes.POINTER(ctypes.c_double)),
    )
    cc = exact_char_coeffs(grp, b)
    V = L * L * L
    # Loop counts for the 8 base shells: [L4, L6_1x2, L6_Lbent, L6_chair, L8_2x2, P_L, j2_L4, j3_L4]
    N_base = [3*V, 6*V, 12*V, 4*V, 3*V, 3*L*L, 3*V, 3*V]
    lens_base = [4, 6, 6, 6, 8, L, 4, 4]
    names = ["L4", "L6_1x2", "L6_Lbent", "L6_chair", "L8_2x2", "P_L", "j2_adj", "j3_spin32"]

    def ch_w_t_c(idx, N_cnt, d_k):
        # Zero-bias split-half: eXY = 0.5*(eXY_A + eXY_B), mu2 = m_A * m_B
        mA = 0.5 * (chA[idx, 0] + chA[idx, 1])
        mB = 0.5 * (chB[idx, 0] + chB[idx, 1])
        eXY = 0.5 * (chA[idx, 2] + chB[idx, 2])
        W = N_cnt * d_k * eXY
        t2 = N_cnt * d_k * (mA * mB)
        Wc = W - t2
        return W, t2, Wc, 0.5 * (mA + mB)

    shells = {}
    W_tot, t2_tot, Wc_tot = 0.0, 0.0, 0.0
    mu2_p = 0.0
    d1_p = 0.0
    for k, nm in enumerate(names):
        if grp == 0:
            dk = (cc["c1"] ** lens_base[k]) if k < 6 else ((cc["c2"] ** 4) if k == 6 else (cc["c3"] ** 4))
            W, t2, Wc, mu = ch_w_t_c(k, N_base[k], dk)
            if k == 0: mu2_p, d1_p = mu, dk
        elif grp == 1:
            dk = (cc["c1"] ** lens_base[k]) if k < 6 else ((cc["c2"] ** 4) if k == 6 else (cc["c3"] ** 4))
            W1, t1, Wc1, mu1 = ch_w_t_c(k, N_base[k], dk)
            W2, t2s, Wc2, _ = ch_w_t_c(8 + k, N_base[k], dk)
            W, t2, Wc, mu = W1 + W2, t1 + t2s, Wc1 + Wc2, mu1
            if k == 0: mu2_p, d1_p = mu1, dk
        else:
            # TRUE O(2): sum chi_1 + chi_det for k < 6; chi_2, chi_3 for k=6,7; plus chi_2(P_L) into j2_adj!
            if k < 6:
                d1 = cc["c1"] ** lens_base[k]
                dd = cc["cdet"] ** lens_base[k]
                W1, t1, Wc1, mu1 = ch_w_t_c(k, N_base[k], d1)
                Wd, td, Wcd, _ = ch_w_t_c(8 + k, N_base[k], dd)
                W, t2, Wc, mu = W1 + Wd, t1 + td, Wc1 + Wcd, mu1
                if k == 0: mu2_p, d1_p = mu1, d1
            elif k == 6:
                d2 = cc["c2"] ** 4
                W1, t1, Wc1, _ = ch_w_t_c(6, N_base[6], d2)
                W2, t2p, Wc2, _ = ch_w_t_c(14, 3*L*L, cc["c2"] ** L)
                W, t2, Wc = W1 + W2, t1 + t2p, Wc1 + Wc2
            else:
                W, t2, Wc, _ = ch_w_t_c(7, N_base[7], cc["c3"] ** 4)
        shells[nm] = {"W": W, "t2": t2, "W_cent": Wc}
        W_tot += W; t2_tot += t2; Wc_tot += Wc

    t2_lb1 = 1.0 + t2_tot
    # Single-plaquette product estimate of full t_2
    t2_plq_1 = 1.0 + shells["L4"]["t2"] / (3.0 * V)
    t2_prod = (t2_plq_1 ** (3 * V)) if (3 * V * math.log(max(1.0, t2_plq_1)) < 500.0) else float("inf")
    trc2_over_t2_est = math.expm1(Wc_tot) if Wc_tot < 50.0 else float("inf")

    return {
        "grp": grp, "L": L, "b": b, "chain_idx": chain_idx,
        "alt": alt.tolist(),
        "shells": shells,
        "W_tot": W_tot, "t2_low_sum": t2_tot, "Wc_tot": Wc_tot,
        "t2_lb1": t2_lb1, "t2_prod": t2_prod,
        "TrC2_over_t2_est": trc2_over_t2_est,
        "mu2_p": mu2_p, "d1_p": d1_p,
    }

def run_exp1(pool):
    t0 = time.time()
    n_chains = 12
    n_therm = 250
    n_meas = 1600
    n_sep = 3

    b_grid = [1.020, 1.055, 1.073, 1.250, 1.400]
    points = []
    for L in (4, 5, 6):
        for b in b_grid:
            points.append((f"L{L}_SU2_b{b:.3f}", 0, L, b, 0))
            points.append((f"L{L}_U1_b{b:.3f}",  1, L, b, 0))
            points.append((f"L{L}_O2_b{b:.3f}",  2, L, b, 0))
    # Cold-start O(2) check on 5^3 at b=1.400 to confirm zero hysteresis!
    points.append(("L5_O2_cold_b1.400", 2, 5, 1.400, 1))

    jobs = []
    for pi, (tag, grp, L, b, sc) in enumerate(points):
        for ci in range(n_chains):
            jobs.append((grp, L, b, ci, 56200000 + pi*100 + ci, sc, n_therm, n_meas, n_sep))

    print(f"[Exp 1] Submitting {len(jobs)} 2-slice open chain-jobs ({len(points)} pts x {n_chains} chains)...", flush=True)
    raw = list(pool.map(_exp1_worker, jobs))

    summary = {}
    for pi, (tag, grp, L, b, sc) in enumerate(points):
        sub = raw[pi*n_chains : (pi+1)*n_chains]
        cc = exact_char_coeffs(grp, b)
        u_b = cc["c1"]
        def m_se(vals):
            arr = np.array(vals, dtype=np.float64)
            if not np.all(np.isfinite(arr)): return [None, None]
            return [float(np.mean(arr)), float(np.std(arr, ddof=1) / math.sqrt(len(arr)))]

        alt_arr = np.array([r["alt"] for r in sub])  # [12, 16]
        alt_m = np.mean(alt_arr, axis=0)
        alt_se = np.std(alt_arr, axis=0, ddof=1) / math.sqrt(n_chains)

        q5_emp = float(alt_m[4] ** 0.2)
        q5_A_emp = float(alt_m[14] ** 0.2) if alt_m[14] > 0 else 0.0
        # Reference #195 Q5 (use L-appropriate Q5 at B=1.055/1.020/1.073 for comparison)
        q5_ref = OPENAI_195_REF["L5_1020"]["Q5"] if L == 5 else (OPENAI_195_REF["L4_1073"]["Q5"] if (L == 4 and abs(b - 1.073) < 1e-4) else OPENAI_195_REF["even_1055"]["Q5"])

        # True effective step weights: u(b)*sqrt(E m) and u(b)*sqrt(Q5_emp)
        w_marg = u_b * math.sqrt(max(0.0, alt_m[2]))
        w_q5emp = u_b * math.sqrt(max(0.0, q5_emp))
        w_unif = u_b * math.sqrt(float(bessel_iv(2, 5*b)/bessel_iv(1, 5*b))) if grp == 0 else u_b * math.sqrt(float(bessel_iv(1, 5*b)/bessel_iv(0, 5*b)))

        # Multi-link product ratios (actual vs factorized E[m]^k AND vs Q5_ref^k!)
        em = alt_m[2]
        sz_pA = alt_m[11]; sz_rA = alt_m[12]; sz_lA = alt_m[13]
        alt_summary = {
            "E_H": [float(alt_m[0]), float(alt_se[0])],
            "E_H2": [float(alt_m[1]), float(alt_se[1])],
            "E_m": [float(alt_m[2]), float(alt_se[2])],
            "E_m2": [float(alt_m[3]), float(alt_se[3])],
            "E_m5": [float(alt_m[4]), float(alt_se[4])],
            "Q5_emp": q5_emp,
            "Q5_A_emp": q5_A_emp,
            "Q5_195_ref": q5_ref,
            "w_eff_marg": w_marg,
            "w_eff_Q5emp": w_q5emp,
            "w_unif_5b": w_unif,
            "prod_plaq4": [float(alt_m[5]), float(alt_se[5])],
            "prod_plaq4_over_Em4": float(alt_m[5] / (em**4)) if em > 0 else None,
            "prod_plaq4_over_Q5ref4": float(alt_m[5] / (q5_ref**4)),
            "prod_plaqA": [float(alt_m[6]), float(alt_se[6])],
            "avg_sz_plaqA": float(sz_pA),
            "prod_plaqA_over_Em_sz": float(alt_m[6] / (em**sz_pA)) if em > 0 else None,
            "prod_plaqA_over_Q5ref_sz": float(alt_m[6] / (q5_ref**sz_pA)),
            "prod_1x2_6": [float(alt_m[7]), float(alt_se[7])],
            "prod_1x2_6_over_Em6": float(alt_m[7] / (em**6)) if em > 0 else None,
            "prod_1x2_6_over_Q5ref6": float(alt_m[7] / (q5_ref**6)),
            "prod_1x2A": [float(alt_m[8]), float(alt_se[8])],
            "avg_sz_1x2A": float(sz_rA),
            "prod_1x2A_over_Q5ref_sz": float(alt_m[8] / (q5_ref**sz_rA)),
            "prod_Lbent_6": [float(alt_m[9]), float(alt_se[9])],
            "prod_Lbent_6_over_Em6": float(alt_m[9] / (em**6)) if em > 0 else None,
            "prod_Lbent_6_over_Q5ref6": float(alt_m[9] / (q5_ref**6)),
            "prod_LbentA": [float(alt_m[10]), float(alt_se[10])],
            "avg_sz_LbentA": float(sz_lA),
            "prod_LbentA_over_Q5ref_sz": float(alt_m[10] / (q5_ref**sz_lA)),
            "f_neg": [float(alt_m[15]), float(alt_se[15])],
        }

        sh_names = list(sub[0]["shells"].keys())
        sh_agg = {}
        for nm in sh_names:
            Wm, Wse = m_se([r["shells"][nm]["W"] for r in sub])
            tm, tse = m_se([r["shells"][nm]["t2"] for r in sub])
            cm, cse = m_se([r["shells"][nm]["W_cent"] for r in sub])
            sh_agg[nm] = {
                "W": [Wm, Wse], "t2": [tm, tse], "W_cent": [cm, cse],
                "cent_over_uncent": (cm / Wm) if (Wm is not None and abs(Wm) > 1e-15) else None,
            }

        Wtot = m_se([r["W_tot"] for r in sub])
        t2low = m_se([r["t2_low_sum"] for r in sub])
        Wctot = m_se([r["Wc_tot"] for r in sub])
        trc2 = m_se([r["TrC2_over_t2_est"] for r in sub])
        t2lb1 = m_se([r["t2_lb1"] for r in sub])
        t2pr = m_se([r["t2_prod"] for r in sub])

        row = {
            "tag": tag, "grp": grp, "L": L, "b": b, "start_cold": sc,
            "char_coeffs": cc,
            "alt_slack": alt_summary,
            "shells": sh_agg,
            "W_low_tot": Wtot,
            "t2_low_tot": t2low,
            "W_cent_tot": Wctot,
            "cent_over_uncent_tot": (Wctot[0] / Wtot[0]) if (Wtot[0] and abs(Wtot[0]) > 1e-15) else None,
            "TrC2_over_t2_est": trc2,
            "pass_195_eq2_005176": bool(trc2[0] is not None and trc2[0] <= OPENAI_195_REF["eq2_target"]),
            "t2_lb1": t2lb1[0],
            "t2_prod": t2pr[0],
        }
        summary[tag] = row
        if grp == 0 or (L == 5 and b in (1.020, 1.055, 1.250, 1.400)):
            tr_s = f"{trc2[0]:.5f}" if trc2[0] is not None else "INF"
            print(f"  {tag:17s} | H2={alt_m[1]:5.2f} m2={alt_m[3]:.4f} Q5={q5_emp:.4f} w5={w_q5emp:.5f} | W={Wtot[0]:7.4f} Wc={Wctot[0]:8.5f} (c/W={Wctot[0]/Wtot[0]:.4f}) TrC2/t2={tr_s}", flush=True)

    return {"elapsed_s": time.time() - t0, "openai_195_ref": OPENAI_195_REF, "points": summary}

# =============================================================================
# Experiment 2 Worker (12^4 APE-Smeared #193 Maxwell-to-Glueball IR Breakaway)
# =============================================================================
def _exp2_worker(job):
    grp, Ls, Lt, b, alpha_ape, chain_idx, seed, start_cold, n_therm, n_meas, n_sep, n_or, n_list = job
    lib = _load_exp2_lib()
    n_cnt = len(n_list)
    n_arr = (ctypes.c_int * n_cnt)(*n_list)
    mq = np.zeros(6 * n_cnt, dtype=np.float64)
    lc = np.zeros(6 * n_cnt * 5, dtype=np.float64)
    p0 = np.zeros(6 * n_cnt * 5, dtype=np.float64)
    ps = np.zeros(2, dtype=np.float64)
    lib.run_smeared_maxwell_chain(
        grp, Ls, Lt, b, alpha_ape, seed, start_cold, n_therm, n_meas, n_sep, n_or,
        n_cnt, n_arr,
        mq.ctypes.data_as(ctypes.POINTER(ctypes.c_double)),
        lc.ctypes.data_as(ctypes.POINTER(ctypes.c_double)),
        p0.ctypes.data_as(ctypes.POINTER(ctypes.c_double)),
        ps.ctypes.data_as(ctypes.POINTER(ctypes.c_double)),
    )
    return {
        "grp": grp, "b": b, "chain_idx": chain_idx,
        "mean_Q": mq.reshape(6, n_cnt).tolist(),
        "loc_corr": lc.reshape(6, n_cnt, 5).tolist(),
        "p0_corr": p0.reshape(6, n_cnt, 5).tolist(),
        "re_plaq": float(ps[0]), "f_neg": float(ps[1]),
    }

def run_exp2(pool):
    t0 = time.time()
    Ls, Lt = 12, 12
    n_list = [1, 2, 3, 4, 6]
    alpha_ape = 0.5
    ref_12 = exact_lattice_free_maxwell(Ls, Lt, n_list)

    n_chains = 6
    n_therm = 80
    n_meas = 60
    n_sep = 2
    n_or = 3

    specs = []
    for b in (2.00, 2.30, 3.00, 4.00, 6.00):
        specs.append((f"L12_SU2_b{b:.2f}", 0, b, 0))
        specs.append((f"L12_U1_b{b:.2f}",  1, b, 1))
        specs.append((f"L12_O2_b{b:.2f}",  2, b, 1))

    jobs = []
    for si, (tag, grp, b, sc) in enumerate(specs):
        for ci in range(n_chains):
            jobs.append((grp, Ls, Lt, b, alpha_ape, ci, 56300000 + si*100 + ci, sc, n_therm, n_meas, n_sep, n_or, n_list))

    print(f"\n[Exp 2] Submitting {len(jobs)} 12^4 APE-smeared #193 chain-jobs ({len(specs)} pts x {n_chains} chains, 6 transport variants)...", flush=True)
    raw = list(pool.map(_exp2_worker, jobs))

    points = {}
    for si, (tag, grp, b, sc) in enumerate(specs):
        sub = raw[si*n_chains : (si+1)*n_chains]
        n_col = 3 if grp == 0 else 1
        mq_c = np.array([r["mean_Q"] for r in sub])     # [nc, 6, n_cnt]
        lc_c = np.array([r["loc_corr"] for r in sub])   # [nc, 6, n_cnt, 5]
        p0_c = np.array([r["p0_corr"] for r in sub])    # [nc, 6, n_cnt, 5]
        re_p = [float(np.mean([r["re_plaq"] for r in sub])), float(np.std([r["re_plaq"] for r in sub], ddof=1)/math.sqrt(n_chains))]
        f_neg = [float(np.mean([r["f_neg"] for r in sub])), float(np.std([r["f_neg"] for r in sub], ddof=1)/math.sqrt(n_chains))]

        var_out = {}
        for vi, vname in enumerate(VAR_NAMES):
            win_out = {}
            for i, n in enumerate(n_list):
                rf = ref_12[str(n)]
                def calc(mq_s, lc_s, p0_s):
                    mq = float(np.mean(mq_s))
                    cl = np.mean(lc_s, axis=0) - mq*mq
                    cp = np.mean(p0_s, axis=0) - mq*mq
                    r_f = mq / (n_col * rf["G0_per_color"])
                    r_w = float(cl[0] / (2.0 * mq*mq / n_col)) if mq > 0 else float("nan")
                    c_l = (cl / cl[0]).tolist() if cl[0] > 0 else [float("nan")]*5
                    c_p = (cp / cp[0]).tolist() if cp[0] > 0 else [float("nan")]*5
                    rl = [c_l[k] / rf["C_loc"][k] for k in range(5)]
                    rp = [c_p[k] / rf["C_p0"][k] for k in range(5)]
                    return r_f, r_w, rl, rp

                full = calc(mq_c[:, vi, i], lc_c[:, vi, i, :], p0_c[:, vi, i, :])
                jk = [calc(mq_c[np.arange(n_chains)!=j, vi, i],
                           lc_c[np.arange(n_chains)!=j, vi, i, :],
                           p0_c[np.arange(n_chains)!=j, vi, i, :]) for j in range(n_chains)]
                def jk_se(vals):
                    arr = np.array(vals, dtype=np.float64)
                    if not np.all(np.isfinite(arr)): return None
                    m = float(np.mean(arr))
                    return float(math.sqrt(((n_chains - 1.0)/n_chains) * np.sum((arr - m)**2)))
                def cf(x):
                    return float(x) if (x is not None and math.isfinite(x)) else None

                win_out[str(n)] = {
                    "R_F": [cf(full[0]), jk_se([x[0] for x in jk])],
                    "R_Wick": [cf(full[1]), jk_se([x[1] for x in jk])],
                    "rho_loc": [[cf(full[2][k]), jk_se([x[2][k] for x in jk])] for k in range(5)],
                    "rho_p0":  [[cf(full[3][k]), jk_se([x[3][k] for x in jk])] for k in range(5)],
                }
            var_out[vname] = win_out

        points[tag] = {
            "tag": tag, "grp": grp, "b": b, "re_plaq": re_p, "f_neg": f_neg,
            "variants": var_out,
        }
        if grp == 0:
            print(f"  {tag:13s} (reP={re_p[0]:.4f}):", flush=True)
            for vname in VAR_NAMES:
                vo = var_out[vname]
                s = " ".join(f"n={n}(RF={vo[str(n)]['R_F'][0]:.2f},rL1={vo[str(n)]['rho_loc'][1][0]:.2f},rP1={vo[str(n)]['rho_p0'][1][0]:.2f})" for n in (2, 3, 4, 6))
                print(f"    {vname:9s}: {s}", flush=True)
        else:
            vo = var_out["3D_APE5"]
            s = " ".join(f"n={n}(RF={vo[str(n)]['R_F'][0]:.2f},rL1={vo[str(n)]['rho_loc'][1][0]:.2f})" for n in (2, 3, 4, 6))
            print(f"  {tag:13s} (fneg={f_neg[0]:.4f}) 3D_APE5: {s}", flush=True)

    return {"elapsed_s": time.time() - t0, "alpha_ape": alpha_ape, "exact_free_maxwell_L12": ref_12, "points": points}

def main():
    t0 = time.time()
    print("=== WAVE 56 MECHANISM DISCOVERY LAB (12-CORE C-ACCELERATED, SPAWN) ===", flush=True)
    print("[Phase 0] Running Pre-Production Self-Tests (ST1a, ST1b, ST2)...", flush=True)
    st = run_self_tests()
    print(f"  ST1a: #195 graphs PASS: L4(r5=96), L5(r3,r4,r5=16,60,80), L6(r5=324)", flush=True)
    print(f"  ST1b: 2-slice 3D gauge inv max err = {max(st['ST1b_2slice_gauge_inv']['max_errs'].values()):.2e} PASS", flush=True)
    print(f"  ST2:  6-variant smeared gauge inv max err = {max(st['ST2_smeared_gauge_inv']['max_errs'].values()):.2e}, U(1) smear diff = {st['ST2_smeared_gauge_inv']['u1_smear_diff']:.2e} PASS ({st['elapsed_s']:.2f} s)\n", flush=True)

    ctx = mp.get_context("spawn")
    with ProcessPoolExecutor(max_workers=12, mp_context=ctx) as pool:
        exp1 = run_exp1(pool)
        exp2 = run_exp2(pool)

    tot = time.time() - t0
    out = {
        "wave": 56, "epistemic_tag": "EMPIRICAL DIAGNOSTIC", "total_elapsed_s": tot,
        "self_tests": st, "exp1_195_alt_links_2slice": exp1, "exp2_smeared_maxwell_193": exp2,
    }
    with open(OUT_JSON, "w") as f:
        json.dump(out, f, indent=2, allow_nan=False)
    print(f"\n=== WAVE 56 COMPLETE in {tot:.1f} s! Saved {OUT_JSON} (ALL_PASS=True) ===", flush=True)

if __name__ == "__main__":
    main()
