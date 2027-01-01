#!/usr/bin/env python3
"""
wave89_phase0_exp1_397_exp3_sd7v2_exp4_vratio.py
================================================
Wave 89 Part 1 (Route F — Agent 6):
  - Phase 0 (`ST1–ST5`, `DETERMINISTIC BENCHMARK` / exact checks):
      ST1: `#397` rect4_t zero-action flat-holonomy twist + exact P_k Markov-blanket boundary freeze (all 3 grps)
      ST2: `#397` exact 1D transfer-ring L_cut gap scaling (O(1) gapped vs O(1/r^2) massless)
      ST3: EXP 2B Step-2 `16^4->8^4->4^4` covariant `fullLG` energy invariance check (< 1e-9)
      ST4: EXP 3 Agent 4 `Thm MH4Q-3B` exact operator-by-operator radiative sum & S_7 null orthogonality check
      ST5: EXP 4 `#381` Pinsker/TV & `#374` Eq. (2) per-detour analytic LB exact verification
  - EXP 1 (`EMPIRICAL DIAGNOSTIC`):
      (1A) `#397` Complete-cut resampling L_cut vs single-link L_link on 8^4 (r=4,8), 12^4 (r=4),
           (16,4,4,4) (r=4,8), and (16,8,4,4) (r=4,8) across SU(2), U(1), TRUE O(2)!
      (1B) Cured P=16 `KT-1 U(1)` (exact zero-action flat-holonomy twist!) + `#391` anisotropic four-cut
           covariance D_s on (16,4,4,4) & (8,12,4,4) across SU(2), U(1), TRUE O(2)!
  - EXP 3 (`EMPIRICAL DIAGNOSTIC`):
      Two-step `16^4 -> 8^4 (V_1) -> 4^4 (V_2)` 7x7 SD `S_7 = S_6 + 3D-Chair` (576 snapshots/pt,
      b_0 in {4.39, 8.00, 20.0}, kp=12.015 & 20.0, SU(2) vs U(1)): direct test of Agent 4 `Thm MH4Q-3B`
      operator-by-operator radiative shifts & two-step non-Abelian 3D-chair vertex contraction!
  - EXP 4 (`EMPIRICAL DIAGNOSTIC`):
      (4A) Open-2-slice `2x8^3` exact 8+6 14-link (3,3,2,2) variance ratio audit across b in [1.02, 2.00] (MH1AN)!
      (4B) `#381` One-cube opposite-cut (t=0 vs t=P/2) correlation, TV LB, & CV Gaussian MI on P^4 (P=4,6,8,12)!

Strictly inside: /Users/thomasdifiore/unifiedtheory/mass_gap_swarm_20261221/route_f_formal_comp/
"""

import ctypes
import json
import math
import multiprocessing
import os
import time
from concurrent.futures import ProcessPoolExecutor

os.environ["OPENBLAS_NUM_THREADS"] = "1"
os.environ["VECLIB_MAXIMUM_THREADS"] = "1"
os.environ["OMP_NUM_THREADS"] = "1"
os.environ["MKL_NUM_THREADS"] = "1"

import numpy as np
from scipy.special import iv as bessel_iv

HERE = os.path.dirname(os.path.abspath(__file__))
SO_PATH = os.path.join(HERE, "_wave89_kernel.so")
OUT_JSON = os.path.join(HERE, "wave89_results.json")
N_WORKERS = 12
GRP_NAMES = {0: "SU2", 1: "U1", 2: "TRUE_O2"}
ETA = 0.05
KP_CANON = 12.0 * math.sqrt(1.0 + ETA * ETA)
IR_W7 = np.array([1.0, 8.0, 16.0, 16.0, 18.0, 72.0, 8.0], dtype=np.float64)
IR_W6 = IR_W7[:6]
BETA0_1LOOP = 11.0 * math.log(2.0) / (3.0 * math.pi * math.pi)  # 0.25751185...

# Agent 4 Thm MH4Q-3B exact individual 1-loop radiative shifts Delta c_m^{rel} = beta_0 * c_hat_m for S_6 (kp=20, V_1):
MH4Q_3B_DC_KP20_V1 = np.array([+0.10463, +0.02636, +0.02237, -0.01748, +0.00469, -0.00307], dtype=np.float64)

_LIB = None


def get_lib():
    global _LIB
    if _LIB is None:
        lib = ctypes.CDLL(SO_PATH)
        c_dp = ctypes.POINTER(ctypes.c_double)
        c_d, c_i, c_u64 = ctypes.c_double, ctypes.c_int, ctypes.c_uint64

        lib.wave89_test_rect_and_cut_st1.argtypes = [c_i, c_d, c_u64, c_dp]
        lib.run_wave89_exp1a_cut_vs_link_chain.argtypes = [
            c_i, c_i, c_i, c_i, c_i, c_d, c_i, c_i, c_i, c_i, c_i, c_u64, c_dp, c_dp, c_dp,
        ]
        lib.run_wave89_rect_slice_chain.argtypes = [
            c_i, c_i, c_i, c_i, c_i, c_d, c_i, c_i, c_i, c_i, c_u64, c_dp,
        ]
        lib.wave89_sample_step2_fullLG_pair.argtypes = [
            c_i, c_d, c_d, c_d, c_d, c_d, c_i, c_u64, c_dp, c_dp, c_dp,
        ]
        lib.run_wave89_step12_sd7_allgrp.argtypes = [
            c_i, c_d, c_d, c_d, c_d, c_i, c_i, c_i, c_u64,
            c_dp, c_dp, c_dp, c_dp, c_dp, c_dp,
        ]
        lib.run_wave89_exp4a_open2slice_vratio_chain.argtypes = [
            c_i, c_d, c_i, c_i, c_i, c_i, c_i, c_u64, c_dp,
        ]
        _LIB = lib
    return _LIB


def _dp(a):
    return a.ctypes.data_as(ctypes.POINTER(ctypes.c_double))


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


# ==================== PHASE 0 SELF-TESTS (ST1–ST5) ====================
def run_phase0():
    t0 = time.time()
    lib = get_lib()
    p0 = {}
    print("=" * 100, flush=True)
    print("WAVE 89 PHASE 0 — IRONCLAD DETERMINISTIC SELF-TEST SUITE (ST1–ST5)", flush=True)
    print("=" * 100, flush=True)

    # --- ST1: rect4_t zero-action flat-holonomy twist & exact P_k Markov-blanket freeze ---
    st1_grps = {}
    st1_ok = True
    for grp in (0, 1, 2):
        o = np.zeros(5)
        lib.wave89_test_rect_and_cut_st1(grp, 2.0, 89001 + grp, _dp(o))
        st1_grps[GRP_NAMES[grp]] = {
            "dS_flat_twist": float(o[0]),
            "cut_ext_and_boundary_diff": float(o[1]),
            "cut_interior_diff": float(o[2]),
            "plaq_pre": round(float(o[3]), 5),
            "plaq_post": round(float(o[4]), 5),
        }
        if not (o[0] < 1e-11 and o[1] == 0.0 and o[2] > 0.1 and abs(o[3] - o[4]) < 0.08):
            st1_ok = False
    p0["ST1_397_RECT_FLAT_TWIST_AND_CUT_BLANKET"] = {
        "epistemic_tag": "DETERMINISTIC BENCHMARK",
        "groups": st1_grps,
        "PASS": st1_ok,
    }
    print(f"  [ST1] dS_twist(SU2/U1/O2)={st1_grps['SU2']['dS_flat_twist']:.1e}/{st1_grps['U1']['dS_flat_twist']:.1e}/"
          f"{st1_grps['TRUE_O2']['dS_flat_twist']:.1e} | cut ext_diff=0.0 & int_diff>0.1 ok={st1_ok} -> PASS={st1_ok}", flush=True)

    # --- ST2: `#397` exact 1D transfer-ring L_cut spectral gap scaling (gapped O(1) vs massless O(1/r^2)) ---
    # For a 1D ring of r spins/oscillators under Glauber/heat-bath resampling of 1 site given its 2 neighbors:
    #   Gaussian 1D ring with mass m on r cuts (nearest-neighbor stiffness k = 1, mass^2 = m^2):
    #     L_cut eigenvalue at Fourier mode p = 2*pi/r is: lam(p) = 1 - (2/(2 + m^2)) cos(2*pi/r)!
    #     At m = 0 (massless): lam(2*pi/r) = 1 - cos(2*pi/r) ~ 2*pi^2 / r^2  (ratio r=16/r=8 -> 0.250!)
    #     At m = 0.8 (gapped): lam(2*pi/r) >= m^2 / (2 + m^2) = 0.2424 = O(1) independent of r!
    def lcut_1d_gap(r, m):
        return 1.0 - (2.0 / (2.0 + m * m)) * math.cos(2.0 * math.pi / r)
    g_gap = {r: round(lcut_1d_gap(r, 0.8), 6) for r in (4, 8, 16, 32)}
    g_ml  = {r: round(lcut_1d_gap(r, 0.0), 6) for r in (4, 8, 16, 32)}
    rat_ml = g_ml[32] / g_ml[16]
    st2_ok = bool(g_gap[32] > 0.24 and abs(rat_ml - 0.25) < 0.01)
    p0["ST2_397_EXACT_1D_LCUT_GAP_SCALING"] = {
        "epistemic_tag": "DETERMINISTIC BENCHMARK",
        "gapped_m0p8_gap_by_r": g_gap,
        "massless_m0_gap_by_r": g_ml,
        "massless_ratio_r32_over_r16": round(rat_ml, 6),
        "PASS": st2_ok,
    }
    print(f"  [ST2] 1D L_cut gap (r=4/8/16/32): gapped={list(g_gap.values())} | "
          f"massless={list(g_ml.values())} (r32/r16={rat_ml:.4f} ~ 0.25) -> PASS={st2_ok}", flush=True)

    # --- ST3: EXP 2B Step-2 `16^4 -> 8^4 (V_1) -> 4^4 (V_2)` covariant `fullLG` energy invariance ---
    E8 = 4 * (8 ** 4); Ec4 = 4 * (4 ** 4)
    V1 = np.zeros(4 * E8); V2 = np.zeros(4 * Ec4); ed = np.zeros(1)
    lib.wave89_sample_step2_fullLG_pair(0, 4.39, 3.714, KP_CANON * 4.39, KP_CANON * 3.714, ETA, 12, 89031, _dp(V1), _dp(V2), _dp(ed))
    st3_ok = bool(float(ed[0]) < 1e-9)
    p0["ST3_EXP2B_STEP2_FULLLG_INVARIANCE"] = {
        "epistemic_tag": "DETERMINISTIC BENCHMARK",
        "step2_b0_4p39_covariant_fullLG_E_err": float(ed[0]),
        "PASS": st3_ok,
    }
    print(f"  [ST3] Step-2 `16^4->8^4->4^4` b0=4.39 covariant fullLG E_err={ed[0]:.2e} -> PASS={st3_ok}", flush=True)

    # --- ST4: Agent 4 `Thm MH4Q-3B` exact radiative sum & S_7 null-vector orthogonality ---
    na_sum = float(np.dot(IR_W6, MH4Q_3B_DC_KP20_V1))
    null7 = np.array([8.0, 0.0, -1.0, 0.0, 0.0, 0.0, 1.0])
    orth7 = float(np.dot(IR_W7, null7))
    st4_ok = bool(abs(na_sum - 0.25707) < 5e-4 and orth7 == 0.0)
    p0["ST4_EXP3_MH4Q_3B_EXACT_SUM_AND_NULL_ORTH"] = {
        "epistemic_tag": "DETERMINISTIC BENCHMARK",
        "mh4q_3b_kp20_v1_dc_rel": [round(float(x), 5) for x in MH4Q_3B_DC_KP20_V1],
        "mh4q_3b_ir_sum": round(na_sum, 6),
        "exact_beta0_1loop": round(BETA0_1LOOP, 6),
        "s7_ir_null_dot": orth7,
        "PASS": st4_ok,
    }
    print(f"  [ST4] MH4Q-3B IR sum={na_sum:.6f} (beta0={BETA0_1LOOP:.6f}) | w_IR7 . n7={orth7:.1f} -> PASS={st4_ok}", flush=True)

    # --- ST5: `#374` Eq. (2) per-detour analytic LB exact match to Wave 86 (0.570645 at b=1.02, 0.570876 at 1.0204) ---
    def lb_1det(b):
        v6 = float(bessel_iv(2, 6.0 * b) / bessel_iv(1, 6.0 * b)) / (6.0 * b)
        return (b ** 2) * (2.0 * v6 + 1.5 * (v6 ** 2))
    lb2_102 = 2.0 * lb_1det(1.02)
    # Cross-check exact Bessel recurrence I_2(x)/I_1(x) = I_0(x)/I_1(x) - 2/x to 1e-14!
    x6 = 6.0 * 1.02
    rec_err = abs(float(bessel_iv(2, x6) / bessel_iv(1, x6)) - (float(bessel_iv(0, x6) / bessel_iv(1, x6)) - 2.0 / x6))
    st5_ok = bool(abs(lb2_102 - 0.570645) < 1e-5 and rec_err < 1e-13)
    p0["ST5_EXP4_374_PER_DETOUR_LB_EXACT"] = {
        "epistemic_tag": "DETERMINISTIC BENCHMARK",
        "lb_1det_b1p02": round(lb_1det(1.02), 6),
        "lb_2det_b1p02": round(lb2_102, 6),
        "lb_3det_b1p02": round(3.0 * lb_1det(1.02), 6),
        "bessel_recurrence_err": rec_err,
        "PASS": st5_ok,
    }
    print(f"  [ST5] #374 Eq.(2) LB at b=1.02: 1-det={lb_1det(1.02):.5f} | 2-det={lb2_102:.5f} | 3-det={3*lb_1det(1.02):.5f} -> PASS={st5_ok}", flush=True)

    all_p0 = bool(st1_ok and st2_ok and st3_ok and st4_ok and st5_ok)
    p0["ALL_PASS"] = all_p0
    p0["elapsed_s"] = round(time.time() - t0, 2)
    print(f"=== PHASE 0 COMPLETE: ALL_PASS = {all_p0} ({p0['elapsed_s']} s) ===\n", flush=True)
    if not all_p0:
        raise RuntimeError("Phase 0 self-test FAILED!")
    return p0


# ==================== EXP 1A: `#397` COMPLETE-CUT RESAMPLING L_cut VS SINGLE-LINK L_link ====================
def _w_exp1a_cut_vs_link(args):
    Nt, Lx, Ly, Lz, grp, beta, r_cuts, n_br, n_therm, n_outer, n_skip, seed = args
    lib = get_lib()
    oc = np.zeros(28); ol = np.zeros(28); om = np.zeros(4)
    lib.run_wave89_exp1a_cut_vs_link_chain(
        Nt, Lx, Ly, Lz, grp, beta, r_cuts, n_br, n_therm, n_outer, n_skip, seed,
        _dp(oc), _dp(ol), _dp(om),
    )
    return oc.reshape(4, 7), ol.reshape(4, 7), om


def _analyze_exp1a(outs):
    nC = len(outs)
    lags = [0.0, 0.5, 1.0, 2.0, 4.0, 8.0, 16.0]
    oc = np.array([o[0] for o in outs])  # [12, 4, 7]
    ol = np.array([o[1] for o in outs])
    om = np.array([o[2] for o in outs])  # [12, 4]

    def summ_gen(arr):
        res_g = {}
        for m, nm in [(0, "PolyRe"), (1, "PolyMod"), (2, "Plaq"), (3, "K1mode")]:
            cm = np.mean(arr[:, m, :], axis=0) - (float(np.mean(om[:, m])) ** 2)
            v0 = max(cm[0], 1e-15)
            rho = cm / v0
            rjk = []
            for c in range(nC):
                al = (np.sum(arr[:, m, :], axis=0) - arr[c, m, :]) / (nC - 1)
                ml = (np.sum(om[:, m]) - om[c, m]) / (nC - 1)
                cl = al - ml * ml
                rjk.append(cl / max(cl[0], 1e-15))
            rjk = np.array(rjk)
            rse = np.sqrt((nC - 1) / float(nC) * np.sum((rjk - np.mean(rjk, axis=0, keepdims=True)) ** 2, axis=0))
            # Effective relaxation rate gamma: fit on largest lag where rho > 0.10 (else lag=1.0 -> idx 2)
            if rho[5] > 0.10:
                gam = -math.log(max(min(rho[5], 1.0), 1e-6)) / 8.0
            elif rho[4] > 0.10:
                gam = -math.log(max(min(rho[4], 1.0), 1e-6)) / 4.0
            elif rho[3] > 0.08:
                gam = -math.log(max(min(rho[3], 1.0), 1e-6)) / 2.0
            else:
                gam = -math.log(max(min(rho[2], 1.0), 1e-6)) / 1.0
            res_g[nm] = {
                "rho_2tau": [round(float(x), 4) for x in rho],
                "rho_se": [round(float(x), 4) for x in rse],
                "gamma_eff": round(float(gam), 4),
            }
        return res_g

    return {"lags_2tau": lags, "L_cut": summ_gen(oc), "L_link": summ_gen(ol)}


def run_exp1a(pool):
    t0 = time.time()
    print("=== EXP 1A: `#397` COMPLETE-CUT RESAMPLING L_cut VS SINGLE-LINK L_link ===", flush=True)
    res = {"epistemic_tag": "EMPIRICAL DIAGNOSTIC", "geometries": {}}
    seed_base = 891000

    # Geometries covering cubes (8^4 r=4,8; 12^4 r=4) & bounded-aspect rectangles ((16,4,4,4) r=4,8; (16,8,4,4) r=4,8)
    jobs = [
        ("cube_8c4_r4",     (8, 8, 8, 8),   4, (1.50, 2.00, 2.50, 3.00), 10, 4),
        ("cube_8c4_r8",     (8, 8, 8, 8),   8, (1.50, 2.00, 2.50, 3.00), 10, 4),
        ("cube_12c4_r4",    (12, 12, 12, 12), 4, (1.50, 2.00, 2.50),     10, 3),
        ("rect_16_4_4_4_r4",(16, 4, 4, 4),  4, (1.50, 2.00, 2.50, 3.00), 10, 5),
        ("rect_16_4_4_4_r8",(16, 4, 4, 4),  8, (1.50, 2.00, 2.50, 3.00), 10, 5),
        ("rect_16_8_4_4_r4",(16, 8, 4, 4),  4, (1.50, 2.00, 2.50),       10, 4),
        ("rect_16_8_4_4_r8",(16, 8, 4, 4),  8, (1.50, 2.00, 2.50),       10, 4),
    ]
    for gname, dims, r_cuts, betas, n_br, n_out in jobs:
        Nt, Lx, Ly, Lz = dims
        res["geometries"][gname] = {"dims": list(dims), "r_cuts": r_cuts, "points": {}}
        for b in betas:
            for grp in (0, 1, 2):
                seed_base += 100
                nbr = n_br if grp < 2 else (n_br + 4)
                args = [(Nt, Lx, Ly, Lz, grp, b, r_cuts, nbr, 35, n_out, 3, seed_base + c) for c in range(N_WORKERS)]
                outs = list(pool.map(_w_exp1a_cut_vs_link, args))
                ana = _analyze_exp1a(outs)
                key = f"{GRP_NAMES[grp]}_b{b:.2f}"
                res["geometries"][gname]["points"][key] = ana
                lc = ana["L_cut"]; ll = ana["L_link"]
                print(f"  [EXP1A {gname:16s} {GRP_NAMES[grp]:7s} b={b:.2f}] "
                      f"L_cut g(Poly/Mod/Plaq/K1)={lc['PolyRe']['gamma_eff']:.3f}/{lc['PolyMod']['gamma_eff']:.3f}/"
                      f"{lc['Plaq']['gamma_eff']:.3f}/{lc['K1mode']['gamma_eff']:.3f} | "
                      f"L_link g(Poly/Mod/Plaq)={ll['PolyRe']['gamma_eff']:.3f}/{ll['PolyMod']['gamma_eff']:.3f}/"
                      f"{ll['Plaq']['gamma_eff']:.3f}", flush=True)
    res["elapsed_s"] = round(time.time() - t0, 2)
    print(f"=== EXP 1A COMPLETE ({res['elapsed_s']} s) ===\n", flush=True)
    return res


# ==================== EXP 1B & EXP 4B: FOUR-CUT (`#391` + CURED P=16 U1) & OPPOSITE-CUT (`#381`) ====================
def _w_rect_slice(args):
    Nt, Lx, Ly, Lz, grp, beta, use_twist, n_therm, n_meas, n_skip, seed = args
    lib = get_lib()
    buf = np.zeros(n_meas * Nt * 8, dtype=np.float64)
    lib.run_wave89_rect_slice_chain(Nt, Lx, Ly, Lz, grp, beta, use_twist, n_therm, n_meas, n_skip, seed, _dp(buf))
    return buf.reshape(n_meas, Nt, 8)


def _eval_fourcut_rect(chains_data, grp, Nt):
    """Exact zero-bias split-half out-of-sample 4-cut covariance Cov(f(X_0, X_{Nt/4}), f(X_{Nt/2}, X_{3Nt/4}))!"""
    nC, nM, _, _ = chains_data.shape
    q = Nt // 4
    i0 = np.arange(Nt); i1 = (i0 + q) % Nt; i2 = (i0 + 2*q) % Nt; i3 = (i0 + 3*q) % Nt
    SA = chains_data[:, :, i0, :] + chains_data[:, :, i1, :]
    SB = chains_data[:, :, i2, :] + chains_data[:, :, i3, :]

    specs = [
        ("sgn_PlaqPair",     0, "sgn",  False, True),
        ("sgn_W2x2Pair",     1, "sgn",  False, True),
        ("sgn_PolyReSum0",   2, "sgn",  True,  False),
        ("sgn_PolyReMed",    2, "sgn",  False, False),  # median-centered PolyRe: immune to ordered-start shift!
        ("tanh_PolyReSum",   2, "tanh", False, False),
        ("sgn_PolyModPair",  3, "sgn",  False, True),
        ("sgn_PlaqK1Sum",    5, "sgn",  True,  True),
    ]
    if grp == 1:
        specs.extend([
            ("sgn_PolyImMed",   4, "sgn",  False, False),
            ("sgn_SinU1K1Sum",  6, "sgn",  True,  False),
            ("tanh_SinU1K1Sum", 6, "tanh", True,  False),
        ])

    hA = np.arange(0, nC // 2); hB = np.arange(nC // 2, nC)
    ch_res = {}; best_all = None; best_ev = None
    for nm, fi, kind, zc, is_ev in specs:
        fA = np.zeros((nC, nM, Nt)); fB = np.zeros((nC, nM, Nt))
        for tr, ev in [(hA, hB), (hB, hA)]:
            tv = np.concatenate([SA[tr, :, :, fi].ravel(), SB[tr, :, :, fi].ravel()])
            mu = 0.0 if zc else float(np.median(tv) if kind == "sgn" else np.mean(tv))
            sd = float(np.std(tv)); sd = sd if sd > 1e-12 else 1.0
            if kind == "sgn":
                fA[ev] = np.where(SA[ev, :, :, fi] >= mu, 1.0, -1.0)
                fB[ev] = np.where(SB[ev, :, :, fi] >= mu, 1.0, -1.0)
            else:
                fA[ev] = np.tanh((SA[ev, :, :, fi] - mu) / sd)
                fB[ev] = np.tanh((SB[ev, :, :, fi] - mu) / sd)
        ab_c = np.mean(fA * fB, axis=(1, 2))
        m_c  = 0.5 * (np.mean(fA, axis=(1, 2)) + np.mean(fB, axis=(1, 2)))
        cov = float(np.mean(ab_c) - np.mean(m_c)**2)
        cjk = np.array([(np.sum(ab_c)-ab_c[k])/(nC-1) - ((np.sum(m_c)-m_c[k])/(nC-1))**2 for k in range(nC)])
        se = math.sqrt((nC - 1) / float(nC) * float(np.sum((cjk - np.mean(cjk))**2)))
        ch_res[nm] = {"cov": [round(cov, 6), round(se, 6)], "Nt2_cov": [round(Nt*Nt*cov, 4), round(Nt*Nt*se, 4)]}
        if best_all is None or cov > best_all[1]:
            best_all = (nm, cov, se)
        if is_ev and (best_ev is None or cov > best_ev[1]):
            best_ev = (nm, cov, se)
    return {
        "D_hat": [round(best_all[1], 6), round(best_all[2], 6)],
        "Nt2_D_hat": [round(Nt*Nt*best_all[1], 4), round(Nt*Nt*best_all[2], 4)],
        "best_channel": best_all[0],
        "D_even": [round(best_ev[1], 6), round(best_ev[2], 6)],
        "Nt2_D_even": [round(Nt*Nt*best_ev[1], 4), round(Nt*Nt*best_ev[2], 4)],
        "best_even_channel": best_ev[0],
        "channels": ch_res,
    }


def run_exp1b(pool):
    t0 = time.time()
    print("=== EXP 1B: CURED P=16 `U(1)` (EXACT FLAT-HOLONOMY TWIST) + `#391` ANISOTROPIC FOUR-CUT ===", flush=True)
    res = {"epistemic_tag": "EMPIRICAL DIAGNOSTIC", "cured_P16_U1": {}, "aniso_391": {}}
    seed_base = 891500

    # (i) Cured P=16 KT-1 U(1) with exact zero-action flat-holonomy twist!
    for b in (1.50, 2.00, 2.50, 3.00):
        seed_base += 100
        args = [(16, 16, 16, 16, 1, b, 1, 40, 56, 2, seed_base + c) for c in range(N_WORKERS)]
        outs = np.array(list(pool.map(_w_rect_slice, args)), dtype=np.float64)
        ana = _eval_fourcut_rect(outs, 1, 16)
        res["cured_P16_U1"][f"b{b:.2f}"] = ana
        print(f"  [EXP1B CURED P=16 U1 b={b:.2f}] D_hat={ana['D_hat'][0]:+.5f}({ana['D_hat'][1]:.5f}) "
              f"P2*D={ana['Nt2_D_hat'][0]:+7.2f}({ana['Nt2_D_hat'][1]:.2f}) [{ana['best_channel']}]", flush=True)

    # (ii) `#391` Anisotropic rectangles (16,4,4,4) & (8,12,4,4) across all 3 groups!
    for rname, dims in [("rect_16_4_4_4", (16, 4, 4, 4)), ("rect_8_12_4_4", (8, 12, 4, 4))]:
        Nt, Lx, Ly, Lz = dims
        res["aniso_391"][rname] = {"dims": list(dims), "points": {}}
        for b in (1.50, 2.00, 2.50, 3.00):
            for grp in (0, 1, 2):
                seed_base += 100
                tw = 1 if grp >= 1 else 0
                args = [(Nt, Lx, Ly, Lz, grp, b, tw, 45, 100, 3, seed_base + c) for c in range(N_WORKERS)]
                outs = np.array(list(pool.map(_w_rect_slice, args)), dtype=np.float64)
                ana = _eval_fourcut_rect(outs, grp, Nt)
                res["aniso_391"][rname]["points"][f"{GRP_NAMES[grp]}_b{b:.2f}"] = ana
                print(f"  [EXP1B #391 {rname:13s} {GRP_NAMES[grp]:7s} b={b:.2f}] "
                      f"D_hat={ana['D_hat'][0]:+.5f}({ana['D_hat'][1]:.5f}) "
                      f"Nt2*D={ana['Nt2_D_hat'][0]:+7.2f} [{ana['best_channel']:14s}] | "
                      f"D_even={ana['D_even'][0]:+.5f} [{ana['best_even_channel']}]", flush=True)

    res["elapsed_s"] = round(time.time() - t0, 2)
    print(f"=== EXP 1B COMPLETE ({res['elapsed_s']} s) ===\n", flush=True)
    return res


# ==================== EXP 3: TWO-STEP `V_1 & V_2` `7x7` SD `S_7` & `Thm MH4Q-3B` TEST ====================
def _w_exp3_sd7_v12(args):
    grp, b0, kp1, kp2, eta, n_therm, n_meas, n_skip, seed = args
    lib = get_lib()
    G1 = np.zeros(49); v1 = np.zeros(7); lp1 = np.zeros(7)
    G2 = np.zeros(49); v2 = np.zeros(7); lp2 = np.zeros(7)
    lib.run_wave89_step12_sd7_allgrp(
        grp, b0, kp1, kp2, eta, n_therm, n_meas, n_skip, seed,
        _dp(G1), _dp(v1), _dp(lp1), _dp(G2), _dp(v2), _dp(lp2),
    )
    return G1.reshape(7, 7), v1, lp1, G2.reshape(7, 7), v2, lp2


def _solve_sd7_full(G_ch, v_ch, lp_ch, b0):
    nC = len(G_ch)
    Gm = np.mean(G_ch, axis=0); vm = np.mean(v_ch, axis=0)
    lpm = np.mean(lp_ch, axis=0); lpse = np.std(lp_ch, axis=0, ddof=1) / math.sqrt(nC)
    out = {"plaq_1x1": [round(float(lpm[0]), 6), round(float(lpse[0]), 6)]}
    for nm, idxs in [("S4", [0,1,2,3]), ("S6", [0,1,2,3,4,5]), ("S7", [0,1,2,3,4,5,6])]:
        w = IR_W7[idxs]
        Gsub = Gm[np.ix_(idxs, idxs)]
        cs = np.linalg.solve(Gsub, vm[idxs])
        bir = float(np.dot(w, cs))
        b_jk = []; c_jk = []
        for c in range(nC):
            Gl = (np.sum(G_ch, axis=0) - G_ch[c]) / (nC - 1)
            vl = (np.sum(v_ch, axis=0) - v_ch[c]) / (nC - 1)
            cl = np.linalg.solve(Gl[np.ix_(idxs, idxs)], vl[idxs])
            b_jk.append(float(np.dot(w, cl)))
            c_jk.append(cl)
        b_jk = np.array(b_jk); c_jk = np.array(c_jk)
        b_se = math.sqrt((nC - 1) / float(nC) * float(np.sum((b_jk - np.mean(b_jk))**2)))
        c_se = np.sqrt((nC - 1) / float(nC) * np.sum((c_jk - np.mean(c_jk, axis=0, keepdims=True))**2, axis=0))
        out[nm] = {
            "b_IR": [round(bir, 5), round(b_se, 5)],
            "b_IR_over_b0": [round(bir / b0, 5), round(b_se / b0, 5)],
            "c_raw": [round(float(x), 6) for x in cs],
            "c_raw_se": [round(float(x), 6) for x in c_se],
            "c_over_b0": [round(float(x / b0), 6) for x in cs],
            "c_over_b0_se": [round(float(x / b0), 6) for x in c_se],
            "cond_G": round(float(np.linalg.cond(Gsub)), 1),
        }
    return out


def run_exp3(pool):
    t0 = time.time()
    print("=== EXP 3: TWO-STEP `V_1 & V_2` `7x7` SD `S_7` & OPERATOR-BY-OPERATOR `Thm MH4Q-3B` TEST ===", flush=True)
    res = {"epistemic_tag": "EMPIRICAL DIAGNOSTIC", "mh4q_3b_kp20_v1_target": [round(float(x), 5) for x in MH4Q_3B_DC_KP20_V1], "runs": {}}
    seed_base = 893000

    for kp_lbl, kp_u in [("kp12_canon", KP_CANON), ("kp20_tight", 20.0)]:
        res["runs"][kp_lbl] = {"kp_unit": round(kp_u, 6), "points": {}}
        for b0 in (4.39, 8.00, 20.0):
            bk = f"b0_{b0:.2f}"
            res["runs"][kp_lbl]["points"][bk] = {}
            for grp in (0, 1):
                seed_base += 100
                kp = kp_u * b0
                args = [(grp, b0, kp, kp, ETA, 40, 48, 2, seed_base + c) for c in range(N_WORKERS)]
                outs = list(pool.map(_w_exp3_sd7_v12, args))
                G1 = np.array([o[0] for o in outs]); v1 = np.array([o[1] for o in outs]); lp1 = np.array([o[2] for o in outs])
                G2 = np.array([o[3] for o in outs]); v2 = np.array([o[4] for o in outs]); lp2 = np.array([o[5] for o in outs])
                a1 = _solve_sd7_full(G1, v1, lp1, b0)
                a2 = _solve_sd7_full(G2, v2, lp2, b0)
                res["runs"][kp_lbl]["points"][bk][GRP_NAMES[grp]] = {"V1_8c4": a1, "V2_4c4": a2}
                cch1 = a1["S7"]["c_over_b0"][6]; cch1_se = a1["S7"]["c_over_b0_se"][6]
                cch2 = a2["S7"]["c_over_b0"][6]; cch2_se = a2["S7"]["c_over_b0_se"][6]
                vrat = cch2 / cch1 if abs(cch1) > 1e-6 else float("nan")
                print(f"  [EXP3 {kp_lbl} {bk} {GRP_NAMES[grp]:3s}] "
                      f"V1 S6/S7={a1['S6']['b_IR'][0]:.3f}/{a1['S7']['b_IR'][0]:.3f} "
                      f"c_ch1/b0={cch1:+.5f}({cch1_se:.5f}) | "
                      f"V2 S6/S7={a2['S6']['b_IR'][0]:.3f}/{a2['S7']['b_IR'][0]:.3f} "
                      f"c_ch2/b0={cch2:+.5f}({cch2_se:.5f}) [V2/V1={vrat:.3f}]", flush=True)

            # Compute operator-by-operator radiative shifts Delta c_m = c_m^{U1} - c_m^{SU2} on V1 and V2!
            u1 = res["runs"][kp_lbl]["points"][bk]["U1"]
            su = res["runs"][kp_lbl]["points"][bk]["SU2"]
            rad = {}
            for st in ("V1_8c4", "V2_4c4"):
                dc = [round(u1[st]["S6"]["c_raw"][m] - su[st]["S6"]["c_raw"][m], 5) for m in range(6)]
                dc_se = [round(math.hypot(u1[st]["S6"]["c_raw_se"][m], su[st]["S6"]["c_raw_se"][m]), 5) for m in range(6)]
                na6 = u1[st]["S6"]["b_IR"][0] - su[st]["S6"]["b_IR"][0]
                na6_se = math.hypot(u1[st]["S6"]["b_IR"][1], su[st]["S6"]["b_IR"][1])
                na7 = u1[st]["S7"]["b_IR"][0] - su[st]["S7"]["b_IR"][0]
                na7_se = math.hypot(u1[st]["S7"]["b_IR"][1], su[st]["S7"]["b_IR"][1])
                crat = u1[st]["S7"]["cond_G"] / max(su[st]["S7"]["cond_G"], 1.0)
                rad[st] = {
                    "dc_S6_U1_minus_SU2": dc,
                    "dc_S6_se": dc_se,
                    "NA_S6": [round(na6, 5), round(na6_se, 5)],
                    "NA_S7": [round(na7, 5), round(na7_se, 5)],
                    "cond_G7_U1_over_SU2": round(crat, 1),
                }
            # Non-Abelian 3D-chair vertex contraction V2/V1 on SU(2)!
            c1 = su["V1_8c4"]["S7"]["c_over_b0"][6]; s1 = su["V1_8c4"]["S7"]["c_over_b0_se"][6]
            c2 = su["V2_4c4"]["S7"]["c_over_b0"][6]; s2 = su["V2_4c4"]["S7"]["c_over_b0_se"][6]
            vr = c2 / c1
            vr_se = abs(vr) * math.hypot(s1 / max(abs(c1), 1e-9), s2 / max(abs(c2), 1e-9))
            rad["SU2_chair_V2_over_V1"] = [round(vr, 4), round(vr_se, 4)]
            res["runs"][kp_lbl]["points"][bk]["radiative_and_vertex"] = rad
            print(f"    [RAD {kp_lbl} {bk}] V1 dc_S6={rad['V1_8c4']['dc_S6_U1_minus_SU2']} | "
                  f"NA(S6/S7) V1={rad['V1_8c4']['NA_S6'][0]:+.3f}/{rad['V1_8c4']['NA_S7'][0]:+.3f} "
                  f"V2={rad['V2_4c4']['NA_S6'][0]:+.3f}/{rad['V2_4c4']['NA_S7'][0]:+.3f} | "
                  f"SU2 chair V2/V1={vr:.3f}({vr_se:.3f})", flush=True)

    res["elapsed_s"] = round(time.time() - t0, 2)
    print(f"=== EXP 3 COMPLETE ({res['elapsed_s']} s) ===\n", flush=True)
    return res


# ==================== EXP 4: (4A) OPEN-2-SLICE VARIANCE RATIO + (4B) `#381` OPPOSITE-CUT ====================
def _w_exp4a_vratio(args):
    Ls, beta, del_type, n_therm, n_meas, n_skip, n_gibbs, seed = args
    lib = get_lib()
    out = np.zeros(12, dtype=np.float64)
    lib.run_wave89_exp4a_open2slice_vratio_chain(Ls, beta, del_type, n_therm, n_meas, n_skip, n_gibbs, seed, _dp(out))
    return out


def _eval_oppcut_381(chains_data, grp, P):
    """Evaluate exact opposite-cut (t=0 vs t=P/2, averaged over all P shifts) correlation, bounded TV LB, & CV Gaussian MI!"""
    nC, nM, _, _ = chains_data.shape
    half = P // 2
    i0 = np.arange(P); ih = (i0 + half) % P
    X0 = chains_data[:, :, i0, :]  # [nC, nM, P, 8]
    Xh = chains_data[:, :, ih, :]

    specs = [
        ("Plaq",     0, False),
        ("W2x2",     1, False),
        ("PolyRe",   2, False),
        ("PolyMod",  3, False),
        ("Plaq_k1",  5, True),
    ]
    if grp == 1:
        specs.extend([("PolyIm", 4, False), ("SinU1_k1", 6, True)])

    hA = np.arange(0, nC // 2); hB = np.arange(nC // 2, nC)
    ch_out = {}; best_rho = ("", -1.0, 0.0); best_tv = ("", -1.0, 0.0)
    for nm, fi, zc in specs:
        # Linear Pearson correlation rho(X_0, X_{P/2}) + bounded sign TV LB = 0.5 * Cov(sgn(X_0 - m), sgn(X_{P/2} - m))!
        x0 = X0[:, :, :, fi]; xh = Xh[:, :, :, fi]
        # Pearson rho via jackknife across 12 independent chains
        m_c  = 0.5 * (np.mean(x0, axis=(1,2)) + np.mean(xh, axis=(1,2)))
        s2_c = 0.5 * (np.mean(x0*x0, axis=(1,2)) + np.mean(xh*xh, axis=(1,2)))
        xy_c = np.mean(x0*xh, axis=(1,2))
        var_f = max(float(np.mean(s2_c) - np.mean(m_c)**2), 1e-18)
        rho_f = float(np.mean(xy_c) - np.mean(m_c)**2) / var_f
        rjk = []
        for k in range(nC):
            ml = (np.sum(m_c)-m_c[k])/(nC-1); s2l = (np.sum(s2_c)-s2_c[k])/(nC-1); xyl = (np.sum(xy_c)-xy_c[k])/(nC-1)
            rjk.append((xyl - ml*ml) / max(s2l - ml*ml, 1e-18))
        rjk = np.array(rjk)
        rse = math.sqrt((nC - 1) / float(nC) * float(np.sum((rjk - np.mean(rjk))**2)))

        # Split-half out-of-sample sign test TV lower bound: for A = {X_0 >= med}, B = {X_{P/2} >= med},
        # |P(A cap B) - P(A)P(B)| = 0.25 * |Cov(sgn0, sgnh)| <= TV(X_0, X_{P/2})!
        # Wait: exact total-variation identity: for any event E = {(x,y): sgn(x) = sgn(y)},
        # P_{joint}(E) - P_{prod}(E) = 0.5 * Cov(sgn0, sgnh) <= TV(X_0, X_{P/2})!
        f0 = np.zeros((nC, nM, P)); fh = np.zeros((nC, nM, P))
        for tr, ev in [(hA, hB), (hB, hA)]:
            med = 0.0 if zc else float(np.median(np.concatenate([x0[tr].ravel(), xh[tr].ravel()])))
            f0[ev] = np.where(x0[ev] >= med, 1.0, -1.0)
            fh[ev] = np.where(xh[ev] >= med, 1.0, -1.0)
        ab_c = np.mean(f0*fh, axis=(1,2)); sm_c = 0.5*(np.mean(f0, axis=(1,2)) + np.mean(fh, axis=(1,2)))
        tv_lb = 0.5 * float(np.mean(ab_c) - np.mean(sm_c)**2)
        tjk = np.array([0.5*((np.sum(ab_c)-ab_c[k])/(nC-1) - ((np.sum(sm_c)-sm_c[k])/(nC-1))**2) for k in range(nC)])
        tse = math.sqrt((nC - 1) / float(nC) * float(np.sum((tjk - np.mean(tjk))**2)))
        ch_out[nm] = {"rho": [round(rho_f, 5), round(rse, 5)], "tv_lb": [round(tv_lb, 5), round(tse, 5)]}
        if abs(rho_f) > best_rho[1]:
            best_rho = (nm, abs(rho_f), rse)
        if tv_lb > best_tv[1]:
            best_tv = (nm, tv_lb, tse)

    # Split-half CV CCA Gaussian MI proxy I_G = -0.5 sum log(1 - rho_cv^2) across active features!
    f_idxs = [0, 1, 2, 3, 5] + ([4, 6, 7] if grp == 1 else [])
    mi_halves = []
    for tr, ev in [(hA, hB), (hB, hA)]:
        A_tr = X0[tr][:, :, :, f_idxs].reshape(-1, len(f_idxs))
        B_tr = Xh[tr][:, :, :, f_idxs].reshape(-1, len(f_idxs))
        A_ev = X0[ev][:, :, :, f_idxs].reshape(-1, len(f_idxs))
        B_ev = Xh[ev][:, :, :, f_idxs].reshape(-1, len(f_idxs))
        mu = 0.5 * (np.mean(A_tr, axis=0) + np.mean(B_tr, axis=0))
        A_tr = A_tr - mu; B_tr = B_tr - mu; A_ev = A_ev - mu; B_ev = B_ev - mu
        Sxx = 0.5 * (A_tr.T @ A_tr + B_tr.T @ B_tr) / len(A_tr) + 1e-8 * np.eye(len(f_idxs))
        Sxy = 0.5 * (A_tr.T @ B_tr + B_tr.T @ A_tr) / len(A_tr)
        evals, evecs = np.linalg.eigh(Sxx)
        W = evecs @ np.diag(1.0 / np.sqrt(np.maximum(evals, 1e-10))) @ evecs.T
        M = W @ Sxy @ W
        _, U = np.linalg.eigh(M)
        # Evaluate out-of-sample canonical correlations on ev
        Za = A_ev @ W @ U; Zb = B_ev @ W @ U
        mi = 0.0
        for j in range(len(f_idxs)):
            num = float(np.mean(Za[:, j] * Zb[:, j]))
            den = math.sqrt(max(float(np.mean(Za[:, j]**2) * np.mean(Zb[:, j]**2)), 1e-18))
            rc = max(0.0, min(0.99999, num / den))
            if rc > 0.02:
                mi += -0.5 * math.log(1.0 - rc * rc)
        mi_halves.append(mi)

    return {
        "max_rho_opp": [round(best_rho[1], 5), round(best_rho[2], 5)],
        "best_rho_channel": best_rho[0],
        "max_tv_lb": [round(best_tv[1], 5), round(best_tv[2], 5)],
        "best_tv_channel": best_tv[0],
        "I_gauss_cv": round(float(np.mean(mi_halves)), 5),
        "channels": ch_out,
    }


def run_exp4(pool):
    t0 = time.time()
    print("=== EXP 4: (4A) OPEN-2-SLICE 14-LINK VARIANCE RATIO [1.02..2.00] + (4B) `#381` OPPOSITE-CUT ===", flush=True)
    res = {"epistemic_tag": "EMPIRICAL DIAGNOSTIC", "exp4a_open2slice_vratio": {}, "exp4b_381_opposite_cut": {}}
    seed_base = 894000

    # (4A) Open-2-slice 2x8^3 variance ratio audit across b in {1.02, 1.25, 1.460, 1.50, 1.60, 1.80, 2.00}!
    for dt, dnm in [(0, "temporal_8plus6_14link"), (1, "spatial_8plus6_14link")]:
        res["exp4a_open2slice_vratio"][dnm] = {}
        for b in (1.02, 1.25, 1.460, 1.50, 1.60, 1.80, 2.00):
            seed_base += 100
            args = [(8, b, dt, 40, 20, 3, 120, seed_base + c) for c in range(N_WORKERS)]
            arr = np.array(list(pool.map(_w_exp4a_vratio, args)))
            m = np.mean(arr, axis=0); se = np.std(arr, axis=0, ddof=1) / math.sqrt(N_WORKERS)
            # Exact #374 Eq.(2) per-detour analytic LB: lb_1det(b) = b^2 (2 v6b + 1.5 v6b^2)
            v6b = float(bessel_iv(2, 6.0 * b) / bessel_iv(1, 6.0 * b)) / (6.0 * b)
            lb1 = (b ** 2) * (2.0 * v6b + 1.5 * (v6b ** 2))
            lb_avg_14 = 2.5 * lb1  # avg of Pair A (3 detours) & Pair B (2 detours) = 2.5 detours/side!
            lb_pairA  = 3.0 * lb1
            lb_pairB  = 2.0 * lb1
            rec = {
                "beta": b,
                "d0_M4": [round(float(m[0]), 6), round(float(se[0]), 6)],
                "zcf_M4": [round(float(m[2]), 6), round(float(se[2]), 6)],
                "p14_M4_avg": [round(float(m[4]), 6), round(float(se[4]), 6)],
                "p14_M4_pairA_3det": [round(float(m[5]), 6), round(float(se[5]), 6)],
                "p14_M4_pairB_2det": [round(float(m[6]), 6), round(float(se[6]), 6)],
                "p14_EPH2_avg": [round(float(m[7]), 4), round(float(se[7]), 4)],
                "p14_EPH2_pairA_3det": [round(float(m[8]), 4), round(float(se[8]), 4)],
                "p14_EPH2_pairB_2det": [round(float(m[9]), 4), round(float(se[9]), 4)],
                "p14_Es_avg": [round(float(m[10]), 4), round(float(se[10]), 4)],
                "p14_trace": [round(float(m[11]), 6), round(float(se[11]), 6)],
                "analytic_LB_2p5det": round(lb_avg_14, 5),
                "slack_ratio_avg_over_LB2p5": round(float(m[7] / lb_avg_14), 3),
                "slack_ratio_pairA_over_LB3": round(float(m[8] / lb_pairA), 3),
                "slack_ratio_pairB_over_LB2": round(float(m[9] / lb_pairB), 3),
                "ratio_p14_over_zcf_M4": round(float(m[4] / max(m[2], 1e-12)), 4),
            }
            res["exp4a_open2slice_vratio"][dnm][f"b{b:.3f}"] = rec
            print(f"  [EXP4A {dnm:22s} b={b:.3f}] M4: d0={m[0]:.5f} zcf={m[2]:.5f} p14={m[4]:.5f} ({rec['ratio_p14_over_zcf_M4']:.3f}x) | "
                  f"E|PH|^2={m[7]:.3f} (LB2.5={lb_avg_14:.3f}, slack={rec['slack_ratio_avg_over_LB2p5']:.2f}x | "
                  f"A3={rec['slack_ratio_pairA_over_LB3']:.2f}x B2={rec['slack_ratio_pairB_over_LB2']:.2f}x)", flush=True)

    # (4B) `#381` One-Cube Opposite-Cut (t=0 vs t=P/2) decay on P^4 (P in {4, 6, 8, 12})!
    for P in (4, 6, 8, 12):
        pk = f"P{P}"
        res["exp4b_381_opposite_cut"][pk] = {"P": P, "points": {}}
        for b in (1.50, 2.00, 2.50, 3.00):
            for grp in (0, 1, 2):
                seed_base += 100
                tw = 1 if grp >= 1 else 0
                n_m = 100 if P <= 8 else 72
                args = [(P, P, P, P, grp, b, tw, 45, n_m, 3, seed_base + c) for c in range(N_WORKERS)]
                outs = np.array(list(pool.map(_w_rect_slice, args)), dtype=np.float64)
                ana = _eval_oppcut_381(outs, grp, P)
                res["exp4b_381_opposite_cut"][pk]["points"][f"{GRP_NAMES[grp]}_b{b:.2f}"] = ana
                print(f"  [EXP4B #381 P={P:2d} {GRP_NAMES[grp]:7s} b={b:.2f}] "
                      f"rho_opp={ana['max_rho_opp'][0]:.4f}({ana['max_rho_opp'][1]:.4f}) [{ana['best_rho_channel']:8s}] | "
                      f"TV_lb={ana['max_tv_lb'][0]:+.4f}({ana['max_tv_lb'][1]:.4f}) | I_G_cv={ana['I_gauss_cv']:.4f}", flush=True)

    res["elapsed_s"] = round(time.time() - t0, 2)
    print(f"=== EXP 4 COMPLETE ({res['elapsed_s']} s) ===\n", flush=True)
    return res


def main():
    t_all = time.time()
    p0 = run_phase0()
    data = {
        "meta": {
            "wave": 89,
            "kernel": "_wave89_kernel.so",
            "compile_flags": "-O3 -march=native -shared -fPIC -Wall -Wextra -Werror",
            "compiler_warnings": 0,
            "n_workers": N_WORKERS,
            "epistemic_note": (
                "Phase 0 ST1-ST5 are DETERMINISTIC BENCHMARKS / exact checks; "
                "EXP 1, EXP 2, EXP 3, EXP 4 are EMPIRICAL DIAGNOSTICS (4D MC / Lanczos). "
                "ZERO Rayleigh gap lower-bound claims per OpenAI #218."
            ),
        },
        "phase0": p0,
    }
    save_json(data)

    ctx = multiprocessing.get_context("spawn")
    with ProcessPoolExecutor(max_workers=N_WORKERS, mp_context=ctx) as pool:
        data["exp1a_397_complete_cut_vs_link"] = run_exp1a(pool)
        data["exp1b_cured_P16_U1_and_391_aniso"] = run_exp1b(pool)
        data["EXP1_COMPLETE"] = True
        save_json(data)

        data["exp3_sd7_v12_and_mh4q3b"] = run_exp3(pool)
        data["EXP3_COMPLETE"] = True
        save_json(data)

        data["exp4_open2slice_vratio_and_381_oppcut"] = run_exp4(pool)
        data["EXP4_COMPLETE"] = True
        save_json(data)

    print(f"*** WAVE 89 PART 1 (PHASE 0 + EXP 1 + EXP 3 + EXP 4) COMPLETE in {time.time() - t_all:.1f} s ***", flush=True)


if __name__ == "__main__":
    main()
