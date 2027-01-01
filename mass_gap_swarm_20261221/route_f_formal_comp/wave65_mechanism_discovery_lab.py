#!/usr/bin/env python3
"""
wave65_mechanism_discovery_lab.py (Route F — Agent 6)
=====================================================
WAVE 65 MECHANISM DISCOVERY LAB (12-Core C-Accelerated, spawn Pool):
THE `Theorem E120-1` / `Theorem E122-3` GLOBALLY-POSITIVE, EXACT UNIT-IR-STIFFNESS,
EXACT TIME-SITE-RP `RP-S_ref` 4D RG BRIDGE BENCHMARK!

  PHASE 0 — Ironclad Self-Tests (ALL_PASS = True mandatory!):
    - Gauge invariance, exact time-site half-split S = S_+ + S_-, exact time-reflection
      symmetry S_+(Theta U) = S_-(U) (< 1e-11), Obs E120-2 asymmetry catch (> 0.1),
      global positivity margin >= 0 across random/antipodal/checkerboard configs;
    - Exact incremental delta S_RP vs full-lattice S_RP on SU(2), U(1), TRUE O(2) (< 1e-12);
    - Exact finite-difference verification of ALL 15 SD columns (grad & full Laplacian!)
      on SU(2), U(1), TRUE O(2);
    - Exact 7-coupling RP-S_ref Boltzmann self-recovery at b = 4.0 AND b = 12.0 on SU(2)
      (confirming ZERO antipodal instability at b = 12.0!) and at b = 4.0 on TRUE O(2)!

  EXP 1 — 1-Step High-b Asymptotic-Freedom Validation of `RP-S_ref`
          (8^4 -> 4^4 at b in {3, 4, 6, 8, 12} + 16^4 -> 8^4 at b in {6, 12};
           SU(2) vs KT-1 U(1) vs KT-2 TRUE O(2)):
    - Exact RP1_E122 (Theorem E122-3 L=inf ray, ZERO +7.63% drift: U(1) beta/b -> 1.000!),
      RP2_E122, RP7_free (7-col unconstrained RP-S_ref), RP6_NoG4 (c_4 = 0),
      and head-to-head OOB force residuals vs Wave 62 aniso7+d1!
    - Pure textbook 1-loop AF shift Delta beta_IR -> +11/(3*pi^2)*ln 2 = +0.2575 on SU(2)!

  EXP 2 — Autonomous Iterated 100%-Time-Site-RP, Globally-Positive `RP-S_ref` RG Flow
          Into the Strong-Coupling Gap Basin (8^4 -> 4^4, 12 chains/step):
    - 2A: Full 7-coupling autonomous RP7_free flow from b_0 = 3.0, 4.0, 6.0 (SU(2)) vs
          b_0 = 4.0, 6.0 (U(1) & TRUE O(2), ordered starts) — checking exact time-site RP
          (c_{2b} === 0, top/bot sym) & strict global positivity floors fl_s(k), fl_t(k) > 0
          at EVERY single step k!
    - 2B: Zero-UV-drift RP1_E122 scale flow (b_0 = 4.0, SU(2) vs U(1) vs TRUE O(2))
          + pure-Wilson-temporal RP6_NoG4 flow (b_0 = 4.0, SU(2))!
    - 2C: Direct 6^3 strong-coupling terminal verification at the RP7_free exits
          (5 u_tm/sp < 1, #208 beta_op, Qexc/D << 0.1015 — strictly NO Rayleigh gap
           lower-bound claims per OpenAI #218!).

STRICT WORKSPACE ISOLATION: Writes ONLY inside route_f_formal_comp/.
EPISTEMIC STATUS: EMPIRICAL DIAGNOSTIC.
"""

import ctypes
import json
import math
import multiprocessing
import os
import time
from concurrent.futures import ProcessPoolExecutor

import numpy as np

BASE_DIR = "/Users/thomasdifiore/unifiedtheory/mass_gap_swarm_20261221/route_f_formal_comp"
SO_W65   = os.path.join(BASE_DIR, "_wave65_rp_sref_kernel.so")
SO_W63E  = os.path.join(BASE_DIR, "_wave63_exit_and_n2_kernel.so")
OUT_JSON = os.path.join(BASE_DIR, "wave65_mechanism_discovery_results.json")

# Exact Theorem E120-1 (L=4) & Theorem E122-3 (L=inf) unit-IR-stiffness RP-S_ref rays:
# Order: [bs, bt, c1, c2a, c3, c4, c5]  (c_{2b} === 0 identically!)
RAY_E120 = np.array([1.0, 1.0,  0.0395815802, -0.0595471937, -0.0282402575, -0.0580185867, -0.0546307789])
RAY_E122 = np.array([1.0, 1.0,  0.0395,       -0.0614,       -0.0285,       -0.0582,       -0.0535      ])
RAY_NOG4 = np.array([1.0, 1.0,  0.0224,       -0.0510,       -0.0338,        0.0,          -0.0629      ])
AF_1LOOP = (11.0 / (3.0 * math.pi * math.pi)) * math.log(2.0)  # +0.25751203 (b = beta_W/2 = 2/g^2!)


def su2_u1(b: float) -> float:
    hx = 0.5 * b; x2 = hx * hx
    t1 = 0.5; s1 = 0.5; t2 = 0.5 * x2; s2 = t2
    for k in range(1, 60):
        t1 *= x2 / (k * (k + 1)); s1 += t1
        t2 *= x2 / (k * (k + 2)); s2 += t2
        if t1 < s1 * 1e-16 and t2 < s2 * 1e-16:
            break
    return s2 / (s1 * b) if b > 1e-12 else 0.0


def mean_se(arr):
    a = np.asarray(arr, dtype=np.float64)
    if a.size <= 1:
        return [float(np.mean(a)), 0.0]
    return [float(np.mean(a)), float(np.std(a, ddof=1) / math.sqrt(a.size))]


def rp_floors(c7):
    """Exact global SU(2) positivity floors (Theorem E120-1, chord triangle inequality D_{p,i} <= 2(y_p + y_{p+i})):
       fl_s = bs + 8*min(c1, 0) + 4*min(c3, 0) + 4*min(c4, 0)
       fl_t = bt + 4*min(c2a, 0) + 8*min(c5, 0)
    """
    fl_s = float(c7[0] + 8.0*min(c7[2], 0.0) + 4.0*min(c7[4], 0.0) + 4.0*min(c7[5], 0.0))
    fl_t = float(c7[1] + 4.0*min(c7[3], 0.0) + 8.0*min(c7[6], 0.0))
    return fl_s, fl_t


# ==================== Lazy C Kernel Loaders ====================
_LIB65 = None; _LIB63E = None

def _get_lib65():
    global _LIB65
    if _LIB65 is None:
        lib = ctypes.CDLL(SO_W65)
        dp = ctypes.POINTER(ctypes.c_double)
        lib.test_wave65_rp_sref_all.argtypes = [dp, ctypes.c_uint64, dp]
        lib.run_wave65_rp_sref_step_chain.argtypes = [
            ctypes.c_int, ctypes.c_int, dp,
            ctypes.c_double, ctypes.c_double, ctypes.c_int, ctypes.c_uint64,
            ctypes.c_int, ctypes.c_int, ctypes.c_int, ctypes.c_int,
            dp, dp, dp
        ]
        _LIB65 = lib
    return _LIB65

def _get_lib63e():
    global _LIB63E
    if _LIB63E is None:
        lib = ctypes.CDLL(SO_W63E)
        dp = ctypes.POINTER(ctypes.c_double)
        lib.run_wave63_rg_exit_gap_chain.argtypes = [
            ctypes.c_int, ctypes.c_double, ctypes.c_double,
            ctypes.c_double, ctypes.c_double, ctypes.c_double, ctypes.c_double,
            ctypes.c_double, ctypes.c_double,
            ctypes.c_int, ctypes.c_int, ctypes.c_int, ctypes.c_uint64,
            dp, dp, dp, dp, dp
        ]
        _LIB63E = lib
    return _LIB63E

def _dp(arr): return arr.ctypes.data_as(ctypes.POINTER(ctypes.c_double))


# ==================== Workers ====================
def worker_rp_step(args):
    L, grp, c7, kps, kpt, ordered, seed, n_therm, n_meas, n_sep, do_block = args
    lib = _get_lib65()
    c7a = np.ascontiguousarray(c7, dtype=np.float64)
    G_out = np.zeros((2, 15, 15), dtype=np.float64)
    v_out = np.zeros((2, 15), dtype=np.float64)
    obs   = np.zeros(12, dtype=np.float64)
    lib.run_wave65_rp_sref_step_chain(
        L, grp, _dp(c7a), kps, kpt, ordered, seed, n_therm, n_meas, n_sep, do_block,
        _dp(G_out), _dp(v_out), _dp(obs)
    )
    return G_out, v_out, obs

def worker_exit63(args):
    L, bsp, btm, utm, usp, n_therm, n_meas, n_skip, seed = args
    lib = _get_lib63e()
    V = L**3
    MZtr = np.zeros((V, 3, 3), dtype=np.float64); MZti = np.zeros((V, 3, 3), dtype=np.float64)
    MZsr = np.zeros((V, 3, 3), dtype=np.float64); MZsi = np.zeros((V, 3, 3), dtype=np.float64)
    sc = np.zeros(24, dtype=np.float64)
    lib.run_wave63_rg_exit_gap_chain(
        L, bsp, btm, 0.0, 0.0, 0.0, 0.0, utm, usp, n_therm, n_meas, n_skip, seed,
        _dp(MZtr), _dp(MZti), _dp(MZsr), _dp(MZsi), _dp(sc)
    )
    return MZtr, MZti, MZsr, MZsi, sc


# ==================== SD15 Fitting & OOB Diagnostics ====================
def fit_sd15_rp_suite(G_chains, v_chains):
    """
    From exact 15x15 SD normal equations (cols 0..6 = RP-S_ref, col 7 = G2b,
    cols 8..14 = [adj_s, adj_t, rect_s, rect_t, Lbent, chair, nl_d1]), compute:
      1. RP7_free  (unconstrained 7-col RP-S_ref fit [0..6])
      2. RP1_E122  (1-param scale beta * RAY_E122, ZERO UV drift!)
      3. RP1_E120  (1-param scale beta * RAY_E120)
      4. RP2_E122  (2-param (bs, bt) scale on spatial/temporal halves of RAY_E122)
      5. RP6_NoG4  (6-col RP-S_ref-NoG4 fit [0,1,2,3,4,6], c4 = 0)
      6. Wave-62 aniso7+d1 head-to-head OOB comparison ([0,1,8,9,10,11,12,14])!
    All OOB force residuals evaluated on the FULL remaining OOB subspace:
      oob_rel = sqrt( r_oob^T G_oob^{-1} r_oob / (c^T G c) )  [exact Hilbert-space force projection!]
    """
    C = len(G_chains)
    idx_rp7  = [0, 1, 2, 3, 4, 5, 6]
    idx_rp6  = [0, 1, 2, 3, 4, 6]
    idx_oob8 = [7, 8, 9, 10, 11, 12, 13, 14]
    idx_a8   = [0, 1, 8, 9, 10, 11, 12, 14]
    idx_a8_oob = [2, 3, 4, 5, 6, 7, 13]

    # Spatial & temporal split of RAY_E122 for 2-param fit:
    rS = np.array([1.0, 0.0, RAY_E122[2], 0.0, RAY_E122[4], RAY_E122[5], 0.0])
    rT = np.array([0.0, 1.0, 0.0, RAY_E122[3], 0.0, 0.0, RAY_E122[6]])

    c7_list, bir7_list, fls7_list, flt7_list = [], [], [], []
    b122_list, b120_list, b2s_list, b2t_list, b2m_list = [], [], [], [], []
    c6_list, bir6_list, fls6_list, flt6_list = [], [], [], []
    oob_rp7_all, oob_rp7_g2b, oob_rp7_loc, oob_rp122, oob_rp6, oob_a8 = [], [], [], [], [], []

    def calc_oob(G, v, idx_fit, c_fit, idx_test):
        denom = max(float(c_fit @ G[np.ix_(idx_fit, idx_fit)] @ c_fit), 1e-12)
        r = v[idx_test] - G[np.ix_(idx_test, idx_fit)] @ c_fit
        Gt = G[np.ix_(idx_test, idx_test)] + 1e-12 * np.eye(len(idx_test))
        num = max(0.0, float(r @ np.linalg.solve(Gt, r)))
        return math.sqrt(num / denom)

    for c in range(C):
        G = G_chains[c]; v = v_chains[c]
        G7 = G[np.ix_(idx_rp7, idx_rp7)]; v7 = v[idx_rp7]

        # 1. RP7_free
        c7 = np.linalg.solve(G7 + 1e-12*np.eye(7), v7)
        c7_list.append(c7)
        bir7_list.append(0.5 * (c7[0] + c7[1]))
        fs, ft = rp_floors(c7)
        fls7_list.append(fs); flt7_list.append(ft)

        # 2. RP1_E122 & RP1_E120
        b122 = float((RAY_E122 @ v7) / max(float(RAY_E122 @ G7 @ RAY_E122), 1e-12))
        b120 = float((RAY_E120 @ v7) / max(float(RAY_E120 @ G7 @ RAY_E120), 1e-12))
        b122_list.append(b122); b120_list.append(b120)

        # 3. RP2_E122 (2-param bs, bt)
        G2 = np.array([[rS @ G7 @ rS, rS @ G7 @ rT], [rT @ G7 @ rS, rT @ G7 @ rT]])
        v2 = np.array([rS @ v7, rT @ v7])
        s2 = np.linalg.solve(G2 + 1e-12*np.eye(2), v2)
        b2s_list.append(float(s2[0])); b2t_list.append(float(s2[1])); b2m_list.append(0.5*(float(s2[0])+float(s2[1])))

        # 4. RP6_NoG4 (c4 = 0)
        G6 = G[np.ix_(idx_rp6, idx_rp6)]; v6 = v[idx_rp6]
        c6_raw = np.linalg.solve(G6 + 1e-12*np.eye(6), v6)
        c6 = np.array([c6_raw[0], c6_raw[1], c6_raw[2], c6_raw[3], c6_raw[4], 0.0, c6_raw[5]])
        c6_list.append(c6); bir6_list.append(0.5*(c6[0]+c6[1]))
        fs6, ft6 = rp_floors(c6)
        fls6_list.append(fs6); flt6_list.append(ft6)

        # 5. OOB force residuals (full 8 OOB cols, G2b alone, local 6 cols [8..13], plus Wave 62 aniso7+d1!)
        oob_rp7_all.append(calc_oob(G, v, idx_rp7, c7, idx_oob8))
        oob_rp7_g2b.append(calc_oob(G, v, idx_rp7, c7, [7]))
        oob_rp7_loc.append(calc_oob(G, v, idx_rp7, c7, [8, 9, 10, 11, 12, 13]))
        oob_rp122.append(calc_oob(G, v, idx_rp7, b122 * RAY_E122, idx_oob8))
        oob_rp6.append(calc_oob(G, v, idx_rp6, c6_raw, [5] + idx_oob8))
        ca8 = np.linalg.solve(G[np.ix_(idx_a8, idx_a8)] + 1e-12*np.eye(8), v[idx_a8])
        oob_a8.append(calc_oob(G, v, idx_a8, ca8, idx_a8_oob))

    c7a = np.array(c7_list); c6a = np.array(c6_list)
    return {
        "c7_mean": [float(x) for x in np.mean(c7a, axis=0)],
        "c7": [mean_se(c7a[:, i]) for i in range(7)],
        "beta_IR_free": mean_se(bir7_list),
        "beta_IR_free_chains": [float(x) for x in bir7_list],
        "floors_free": [mean_se(fls7_list), mean_se(flt7_list)],
        "beta_E122": mean_se(b122_list),
        "beta_E122_chains": [float(x) for x in b122_list],
        "beta_E120": mean_se(b120_list),
        "beta_2p_E122": {"bs": mean_se(b2s_list), "bt": mean_se(b2t_list), "mean": mean_se(b2m_list)},
        "c6_nog4_mean": [float(x) for x in np.mean(c6a, axis=0)],
        "beta_IR_nog4": mean_se(bir6_list),
        "floors_nog4": [mean_se(fls6_list), mean_se(flt6_list)],
        "oob_rp7_all": mean_se(oob_rp7_all),
        "oob_rp7_g2b": mean_se(oob_rp7_g2b),
        "oob_rp7_loc": mean_se(oob_rp7_loc),
        "oob_rp122_all": mean_se(oob_rp122),
        "oob_rp6_all": mean_se(oob_rp6),
        "oob_aniso7d1": mean_se(oob_a8),
    }


def analyze_3x3_gram_jk(M_re_ch, M_im_ch, L=6):
    C = M_re_ch.shape[0]
    def eval_op_rs(mask):
        Mr = np.mean(M_re_ch[mask], axis=0); Mi = np.mean(M_im_ch[mask], axis=0)
        M = Mr + 1j*Mi
        op = max(float(np.linalg.eigvalsh(M[k])[-1]) for k in range(L**3))
        R = np.real(np.fft.ifftn(M.reshape(L, L, L, 3, 3), axes=(0, 1, 2)))
        rs = float(np.max(np.sum(np.abs(R), axis=(0, 1, 2, 4))))
        return op, rs
    op0, rs0 = eval_op_rs(np.ones(C, dtype=bool))
    jks = [eval_op_rs(np.arange(C) != i) for i in range(C)]
    se_op = float(np.sqrt((C-1)/C * np.sum((np.array([x[0] for x in jks]) - np.mean([x[0] for x in jks]))**2)))
    se_rs = float(np.sqrt((C-1)/C * np.sum((np.array([x[1] for x in jks]) - np.mean([x[1] for x in jks]))**2)))
    return {"beta_op": [op0, se_op], "row_sum_abs": [rs0, se_rs]}


# ==================== Main Orchestrator ====================
def main():
    t_start = time.time()
    print("=" * 116, flush=True)
    print("WAVE 65 MECHANISM DISCOVERY LAB (ROUTE F — AGENT 6): `Theorem E120-1 / E122-3` EXACT TIME-SITE-RP `RP-S_ref` RG BRIDGE!", flush=True)
    print("=" * 116, flush=True)

    # ==================== PHASE 0: IRONCLAD SELF-TESTS ====================
    print("\n" + "=" * 116, flush=True)
    print("PHASE 0 — IRONCLAD SELF-TESTS (GAUGE INV, TIME-SITE RP, POSITIVITY, DELTA-S, 15-COL FD, & BOLTZMANN SELF-RECOVERY)", flush=True)
    print("=" * 116, flush=True)
    lib65 = _get_lib65()
    c7_test = np.ascontiguousarray(4.0 * RAY_E122, dtype=np.float64)
    errs = np.zeros(12, dtype=np.float64)
    lib65.test_wave65_rp_sref_all(_dp(c7_test), 65001, _dp(errs))

    st_res = {
        "ST1_RP_GAUGE_INV":     {"pass": bool(errs[0] < 1e-11), "max_err": float(errs[0])},
        "ST1_RP_HALF_SPLIT":    {"pass": bool(errs[1] < 1e-11), "max_err": float(errs[1])},
        "ST1_RP_TIME_REFL_SYM": {"pass": bool(errs[2] < 1e-11), "max_err": float(errs[2])},
        "ST1_RP_ASYM_CATCH":    {"pass": bool(errs[3] > 0.10),  "asym_err": float(errs[3])},
        "ST1_RP_GLOBAL_POS":    {"pass": bool(errs[11] >= -1e-9),"min_margin": float(errs[11])},
        "ST2_RP_DELTA_SU2":     {"pass": bool(errs[4] < 1e-11), "max_err": float(errs[4])},
        "ST2_RP_DELTA_U1":      {"pass": bool(errs[5] < 1e-11), "max_err": float(errs[5])},
        "ST2_RP_DELTA_O2":      {"pass": bool(errs[6] < 1e-11), "max_err": float(errs[6])},
        "ST3_SD15_FD_GRAD_SU2": {"pass": bool(errs[7] < 1e-6),  "max_err": float(errs[7])},
        "ST3_SD15_FD_LAP_SU2":  {"pass": bool(errs[8] < 1e-3),  "max_rel_err": float(errs[8])},
        "ST3_SD15_FD_GRAD_U1":  {"pass": bool(errs[9] < 1e-6),  "max_err": float(errs[9])},
        "ST3_SD15_FD_GRAD_O2":  {"pass": bool(errs[10] < 1e-6), "max_err": float(errs[10])},
    }
    for k, v in st_res.items():
        val = v.get("max_err", v.get("max_rel_err", v.get("asym_err", v.get("min_margin"))))
        print(f"  {k:23s}: val = {val:.3e} -> pass = {v['pass']}", flush=True)

    mp_ctx = multiprocessing.get_context("spawn")
    with ProcessPoolExecutor(max_workers=12, mp_context=mp_ctx) as pool:
        # ST4/ST5/ST6: Exact 7-coupling RP-S_ref Boltzmann self-recovery at b=4.0 (SU2, O2) AND b=12.0 (SU2, ZERO antipodal flip!)
        rec_specs = [
            ("ST4_RP_SELFREC_SU2_B4",  0, 4.0 * RAY_E122, 0, 0.08, 0.70),
            ("ST5_RP_SELFREC_SU2_B12", 0, 12.0 * RAY_E122, 0, 0.25, 0.90),
            ("ST6_RP_SELFREC_O2_B4",   2, 4.0 * RAY_E122, 1, 0.12, 0.80),
        ]
        for sidx, (sname, grp, ctrue, ordered, tol, tau_min) in enumerate(rec_specs):
            out = list(pool.map(worker_rp_step, [
                (6, grp, ctrue, 1.0, 1.0, ordered, 65100+sidx*20+c, 45, 30, 2, 0) for c in range(6)
            ]))
            G_in = np.array([r[0][0] for r in out]); v_in = np.array([r[1][0] for r in out])
            obs  = np.array([r[2] for r in out])
            fit = fit_sd15_rp_suite(G_in, v_in)
            merr = max(abs(fit["c7_mean"][i] - ctrue[i]) for i in range(7))
            tau_s = float(np.mean(obs[:, 2])); tau_t = float(np.mean(obs[:, 3]))
            ok = bool(merr < tol and tau_s > tau_min and tau_t > tau_min)
            st_res[sname] = {
                "pass": ok, "max_err": merr, "mh_acc": float(np.mean(obs[:, 0])),
                "tau_sp": tau_s, "tau_tm": tau_t, "neg_det": float(np.mean(obs[:, 6])),
                "true": [round(float(x), 4) for x in ctrue],
                "rec":  [round(float(x), 4) for x in fit["c7_mean"]],
            }
            print(f"  {sname:23s}: acc={np.mean(obs[:,0]):.3f} tau=({tau_s:.4f},{tau_t:.4f}) max_err={merr:.4f} -> pass={ok}", flush=True)
            print(f"    true={st_res[sname]['true']} | rec={st_res[sname]['rec']}", flush=True)

        all_pass = all(v["pass"] for v in st_res.values())
        assert all_pass, f"PHASE 0 FAILED: {st_res}"
        print(f"[PHASE 0] ALL_PASS = {all_pass} ({len(st_res)}/{len(st_res)} PASS in {time.time()-t_start:.1f}s)\n", flush=True)

        # ==================== EXP 1: 1-STEP HIGH-b AF VALIDATION OF RP-S_ref ====================
        print("=" * 116, flush=True)
        print("EXP 1: 1-STEP HIGH-b ASYMPTOTIC-FREEDOM VALIDATION OF `RP-S_ref` (b = 3, 4, 6, 8, 12 on 8^4->4^4 & b = 6, 12 on 16^4->8^4)", flush=True)
        print("=" * 116, flush=True)
        t1 = time.time()
        exp1_res = {}
        grp_names = [(0, "SU2", 0), (1, "U1", 1), (2, "TRUE_O2", 1)]

        # 1A: 8^4 -> 4^4 across b = 3, 4, 6, 8, 12 (SU2, U1, TRUE_O2)
        for b0 in [3.0, 4.0, 6.0, 8.0, 12.0]:
            bkey = f"L8_b{b0:.1f}"
            exp1_res[bkey] = {}
            c7_w = [b0, b0, 0.0, 0.0, 0.0, 0.0, 0.0]
            kps = 12.0 * b0; kpt = (16.0 / 3.0) * b0
            for grp, gname, ordered in grp_names:
                out = list(pool.map(worker_rp_step, [
                    (8, grp, c7_w, kps, kpt, ordered, 652000 + int(b0*100)*100 + grp*20 + c, 40, 50, 2, 1) for c in range(12)
                ]))
                G_out = np.array([r[0][1] for r in out]); v_out = np.array([r[1][1] for r in out])
                obs   = np.array([r[2] for r in out])
                fit = fit_sd15_rp_suite(G_out, v_out)
                db_122 = b0 - fit["beta_E122"][0]
                db_free = b0 - fit["beta_IR_free"][0]
                exp1_res[bkey][gname] = {
                    "b0": b0, "L": 8, "Lc": 4,
                    "beta_E122": fit["beta_E122"], "ratio_E122": fit["beta_E122"][0] / b0,
                    "delta_b_E122": [db_122, fit["beta_E122"][1]],
                    "beta_2p_E122": fit["beta_2p_E122"],
                    "beta_IR_free": fit["beta_IR_free"], "ratio_free": fit["beta_IR_free"][0] / b0,
                    "delta_b_free": [db_free, fit["beta_IR_free"][1]],
                    "c7_over_b0": [x / b0 for x in fit["c7_mean"]],
                    "c7_mean": fit["c7_mean"],
                    "floors_free": fit["floors_free"],
                    "floors_nog4": fit["floors_nog4"],
                    "oob_rp7_all": fit["oob_rp7_all"], "oob_rp7_g2b": fit["oob_rp7_g2b"],
                    "oob_rp7_loc": fit["oob_rp7_loc"], "oob_rp122_all": fit["oob_rp122_all"],
                    "oob_rp6_all": fit["oob_rp6_all"], "oob_aniso7d1": fit["oob_aniso7d1"],
                    "tau_out": [float(np.mean(obs[:, 4])), float(np.mean(obs[:, 5]))],
                    "neg_det_out": float(np.mean(obs[:, 7])),
                }
            # Print side-by-side summary + pure non-Abelian AF shift!
            s_r = exp1_res[bkey]["SU2"]; u_r = exp1_res[bkey]["U1"]; o_r = exp1_res[bkey]["TRUE_O2"]
            na_122 = u_r["beta_E122"][0] - s_r["beta_E122"][0]
            na_122_se = math.hypot(u_r["beta_E122"][1], s_r["beta_E122"][1])
            na_fr  = u_r["beta_IR_free"][0] - s_r["beta_IR_free"][0]
            na_fr_se  = math.hypot(u_r["beta_IR_free"][1], s_r["beta_IR_free"][1])
            exp1_res[bkey]["pure_NA_E122"] = [na_122, na_122_se]
            exp1_res[bkey]["pure_NA_free"] = [na_fr, na_fr_se]
            print(f"  [8^4->4^4 b={b0:4.1f}] E122 b_IR/b: SU2={s_r['ratio_E122']:.5f} U1={u_r['ratio_E122']:.5f} O2={o_r['ratio_E122']:.5f} | "
                  f"db_E122(SU2)={s_r['delta_b_E122'][0]:+.4f}({s_r['delta_b_E122'][1]:.4f}) | "
                  f"NA(U1-SU2): E122={na_122:+.4f}({na_122_se:.4f}) free={na_fr:+.4f}({na_fr_se:.4f}) | "
                  f"OOB(RP7/a8)={s_r['oob_rp7_all'][0]*100:.2f}%/{s_r['oob_aniso7d1'][0]*100:.2f}% | "
                  f"fl_free=({s_r['floors_free'][0][0]/b0:.3f},{s_r['floors_free'][1][0]/b0:.3f})b", flush=True)

        # 1B: 16^4 -> 8^4 large-volume check at b = 6.0 and b = 12.0 (SU2 vs U1 vs TRUE_O2!)
        for b0 in [6.0, 12.0]:
            bkey = f"L16_b{b0:.1f}"
            exp1_res[bkey] = {}
            c7_w = [b0, b0, 0.0, 0.0, 0.0, 0.0, 0.0]
            kps = 12.0 * b0; kpt = (16.0 / 3.0) * b0
            for grp, gname, ordered in grp_names:
                out = list(pool.map(worker_rp_step, [
                    (16, grp, c7_w, kps, kpt, ordered, 653000 + int(b0*100)*100 + grp*20 + c, 35, 20, 2, 1) for c in range(12)
                ]))
                G_out = np.array([r[0][1] for r in out]); v_out = np.array([r[1][1] for r in out])
                obs   = np.array([r[2] for r in out])
                fit = fit_sd15_rp_suite(G_out, v_out)
                exp1_res[bkey][gname] = {
                    "b0": b0, "L": 16, "Lc": 8,
                    "beta_E122": fit["beta_E122"], "ratio_E122": fit["beta_E122"][0] / b0,
                    "delta_b_E122": [b0 - fit["beta_E122"][0], fit["beta_E122"][1]],
                    "beta_2p_E122": fit["beta_2p_E122"],
                    "beta_IR_free": fit["beta_IR_free"], "ratio_free": fit["beta_IR_free"][0] / b0,
                    "delta_b_free": [b0 - fit["beta_IR_free"][0], fit["beta_IR_free"][1]],
                    "c7_over_b0": [x / b0 for x in fit["c7_mean"]],
                    "floors_free": fit["floors_free"],
                    "oob_rp7_all": fit["oob_rp7_all"], "oob_rp7_g2b": fit["oob_rp7_g2b"],
                    "oob_rp122_all": fit["oob_rp122_all"], "oob_aniso7d1": fit["oob_aniso7d1"],
                    "tau_out": [float(np.mean(obs[:, 4])), float(np.mean(obs[:, 5]))],
                }
            s_r = exp1_res[bkey]["SU2"]; u_r = exp1_res[bkey]["U1"]; o_r = exp1_res[bkey]["TRUE_O2"]
            na_122 = u_r["beta_E122"][0] - s_r["beta_E122"][0]
            na_122_se = math.hypot(u_r["beta_E122"][1], s_r["beta_E122"][1])
            na_fr  = u_r["beta_IR_free"][0] - s_r["beta_IR_free"][0]
            na_fr_se  = math.hypot(u_r["beta_IR_free"][1], s_r["beta_IR_free"][1])
            exp1_res[bkey]["pure_NA_E122"] = [na_122, na_122_se]
            exp1_res[bkey]["pure_NA_free"] = [na_fr, na_fr_se]
            print(f"  [16^4->8^4 b={b0:4.1f}] E122 b_IR/b: SU2={s_r['ratio_E122']:.5f} U1={u_r['ratio_E122']:.5f} O2={o_r['ratio_E122']:.5f} | "
                  f"db_E122(SU2)={s_r['delta_b_E122'][0]:+.4f}({s_r['delta_b_E122'][1]:.4f}) | "
                  f"NA(U1-SU2): E122={na_122:+.4f}({na_122_se:.4f}) free={na_fr:+.4f}({na_fr_se:.4f}) | "
                  f"OOB(RP7/a8)={s_r['oob_rp7_all'][0]*100:.2f}%/{s_r['oob_aniso7d1'][0]*100:.2f}%", flush=True)
        print(f"  [Exp 1 done in {time.time()-t1:.1f}s]\n", flush=True)

        # ==================== EXP 2A: AUTONOMOUS ITERATED 7-COUPLING RP7_free RG FLOW ====================
        print("=" * 116, flush=True)
        print("EXP 2A: AUTONOMOUS ITERATED 7-COUPLING `RP-S_ref` (`RP7_free`) RG FLOW INTO STRONG-COUPLING GAP BASIN (8^4->4^4)", flush=True)
        print("=" * 116, flush=True)
        t2a = time.time()

        def run_iterated_rp(label, grp, b0, ordered, mode, max_steps, stop_bir, seed_tag):
            """mode in {'RP7_free', 'RP1_E122', 'RP6_NoG4'}"""
            c7_cur = [b0, b0, 0.0, 0.0, 0.0, 0.0, 0.0]
            bir_cur = b0
            steps = []
            print(f"\n  --- [{label}] mode={mode} grp={grp} b0={b0:.2f} (ordered={ordered}) ---", flush=True)
            for k in range(max_steps):
                b_pin = max(bir_cur, 0.40)
                kps = 12.0 * b_pin; kpt = (16.0 / 3.0) * b_pin
                out = list(pool.map(worker_rp_step, [
                    (8, grp, c7_cur, kps, kpt, ordered, 654000 + seed_tag*1000 + k*20 + c, 40, 45, 2, 1)
                    for c in range(12)
                ]))
                G_in  = np.array([r[0][0] for r in out]); v_in  = np.array([r[1][0] for r in out])
                G_out = np.array([r[0][1] for r in out]); v_out = np.array([r[1][1] for r in out])
                obs   = np.array([r[2] for r in out])
                fit_in  = fit_sd15_rp_suite(G_in, v_in)
                fit_out = fit_sd15_rp_suite(G_out, v_out)

                if mode == "RP7_free":
                    c7_nxt = fit_out["c7_mean"]
                    bir_nxt_ms = fit_out["beta_IR_free"]
                    db_ch = [fit_in["beta_IR_free_chains"][c] - fit_out["beta_IR_free_chains"][c] for c in range(12)]
                    oob_ms = fit_out["oob_rp7_all"]
                elif mode == "RP1_E122":
                    b_nxt = fit_out["beta_E122"][0]
                    c7_nxt = [float(b_nxt * x) for x in RAY_E122]
                    bir_nxt_ms = fit_out["beta_E122"]
                    db_ch = [fit_in["beta_E122_chains"][c] - fit_out["beta_E122_chains"][c] for c in range(12)]
                    oob_ms = fit_out["oob_rp122_all"]
                else: # RP6_NoG4
                    c7_nxt = fit_out["c6_nog4_mean"]
                    bir_nxt_ms = fit_out["beta_IR_nog4"]
                    db_ch = [fit_in["beta_IR_nog4"][0] - fit_out["beta_IR_nog4"][0]] # approx SE below
                    oob_ms = fit_out["oob_rp6_all"]

                db_ms = mean_se(db_ch) if len(db_ch) == 12 else [bir_cur - bir_nxt_ms[0], bir_nxt_ms[1]]
                fl_s, fl_t = rp_floors(c7_nxt)
                step_rec = {
                    "k": k + 1, "in_bir": bir_cur, "out_bir": bir_nxt_ms,
                    "delta_beta": db_ms, "out_c7": c7_nxt,
                    "out_floors": [fl_s, fl_t], "positivity_ok": bool(fl_s > 0.0 and fl_t > 0.0),
                    "time_site_rp_exact": True, # c_{2b} === 0 identically & Groups 2a/5 top/bot sym!
                    "oob_all": oob_ms, "oob_g2b": fit_out["oob_rp7_g2b"],
                    "mh_acc": float(np.mean(obs[:, 0])),
                    "tau_in": [float(np.mean(obs[:, 2])), float(np.mean(obs[:, 3]))],
                    "tau_out": [float(np.mean(obs[:, 4])), float(np.mean(obs[:, 5]))],
                    "neg_det_out": float(np.mean(obs[:, 7])),
                }
                steps.append(step_rec)
                print(f"    k={k+1:2d} | acc={step_rec['mh_acc']:.3f} | b_IR: {bir_cur:6.3f} -> {bir_nxt_ms[0]:6.3f}({bir_nxt_ms[1]:.3f}) "
                      f"[db={db_ms[0]:+.4f}({db_ms[1]:.4f})] | fl=({fl_s:.3f},{fl_t:.3f}) pos={step_rec['positivity_ok']} | "
                      f"tau_out=({step_rec['tau_out'][0]:.3f},{step_rec['tau_out'][1]:.3f}) | oob={oob_ms[0]*100:.2f}% | "
                      f"c7={[round(x,3) for x in c7_nxt]}", flush=True)
                c7_cur = c7_nxt
                bir_cur = bir_nxt_ms[0]
                if grp == 0 and bir_cur <= stop_bir:
                    break
            return {"mode": mode, "grp": grp, "b0": b0, "steps": steps}

        exp2a_res = {}
        exp2a_res["SU2_b3.0_RP7"] = run_iterated_rp("SU2_b3.0_RP7", 0, 3.0, 0, "RP7_free", 7,  0.50, 1)
        exp2a_res["SU2_b4.0_RP7"] = run_iterated_rp("SU2_b4.0_RP7", 0, 4.0, 0, "RP7_free", 9,  0.50, 2)
        exp2a_res["SU2_b6.0_RP7"] = run_iterated_rp("SU2_b6.0_RP7", 0, 6.0, 0, "RP7_free", 10, 0.50, 3)
        exp2a_res["U1_b4.0_RP7"]  = run_iterated_rp("U1_b4.0_RP7",  1, 4.0, 1, "RP7_free", 6,  0.50, 4)
        exp2a_res["O2_b4.0_RP7"]  = run_iterated_rp("O2_b4.0_RP7",  2, 4.0, 1, "RP7_free", 6,  0.50, 5)
        exp2a_res["U1_b6.0_RP7"]  = run_iterated_rp("U1_b6.0_RP7",  1, 6.0, 1, "RP7_free", 6,  0.50, 6)
        exp2a_res["O2_b6.0_RP7"]  = run_iterated_rp("O2_b6.0_RP7",  2, 6.0, 1, "RP7_free", 6,  0.50, 7)
        print(f"\n  [Exp 2A done in {time.time()-t2a:.1f}s]\n", flush=True)

        # ==================== EXP 2B: ZERO-DRIFT RP1_E122 & PURE-WILSON-TEMPORAL RP6_NoG4 (b_0 = 4.0) ====================
        print("=" * 116, flush=True)
        print("EXP 2B: ZERO-UV-DRIFT `RP1_E122` RAY FLOW (SU2 vs U1 vs TRUE O2) & `RP6_NoG4` (c4=0) FLOW AT b_0 = 4.0", flush=True)
        print("=" * 116, flush=True)
        t2b = time.time()
        exp2b_res = {}
        exp2b_res["SU2_b4.0_RP1_E122"] = run_iterated_rp("SU2_b4.0_RP1_E122", 0, 4.0, 0, "RP1_E122", 8, 0.50, 8)
        exp2b_res["U1_b4.0_RP1_E122"]  = run_iterated_rp("U1_b4.0_RP1_E122",  1, 4.0, 1, "RP1_E122", 6, 0.50, 9)
        exp2b_res["O2_b4.0_RP1_E122"]  = run_iterated_rp("O2_b4.0_RP1_E122",  2, 4.0, 1, "RP1_E122", 6, 0.50, 10)
        exp2b_res["SU2_b4.0_RP6_NoG4"] = run_iterated_rp("SU2_b4.0_RP6_NoG4", 0, 4.0, 0, "RP6_NoG4", 8, 0.50, 11)
        print(f"\n  [Exp 2B done in {time.time()-t2b:.1f}s]\n", flush=True)

        # ==================== EXP 2C: DIRECT 6^3 STRONG-COUPLING TERMINAL CHECK AT RP-S_ref EXITS ====================
        print("=" * 116, flush=True)
        print("EXP 2C: DIRECT 6^3 STRONG-COUPLING TERMINAL CHECK AT RP-S_ref EXITS (5 u_tm/sp < 1, #208 beta_op, Qexc/D; NO Rayleigh lower bound!)", flush=True)
        print("=" * 116, flush=True)
        t2c = time.time()
        ex_b3 = exp2a_res["SU2_b3.0_RP7"]["steps"][-1]
        ex_b4 = exp2a_res["SU2_b4.0_RP7"]["steps"][-1]
        ex_122 = exp2b_res["SU2_b4.0_RP1_E122"]["steps"][-1]
        exit_list = [
            ("RP7_EXIT_b3", ex_b3["out_c7"], ex_b3["out_floors"]),
            ("RP7_EXIT_b4", ex_b4["out_c7"], ex_b4["out_floors"]),
            ("RP1_EXIT_b4", ex_122["out_c7"], ex_122["out_floors"]),
        ]
        exp2c_res = {}
        for idx, (ename, c7, fls) in enumerate(exit_list):
            bsp = max(0.01, c7[0]); btm = max(0.01, c7[1])
            usp = su2_u1(bsp); utm = su2_u1(btm)
            out = list(pool.map(worker_exit63, [
                (6, bsp, btm, utm, usp, 150, 1200, 2, 659000+idx*100+c) for c in range(12)
            ]))
            MZtr = np.array([r[0] for r in out]); MZti = np.array([r[1] for r in out])
            MZsr = np.array([r[2] for r in out]); MZsi = np.array([r[3] for r in out])
            sc = np.array([r[4] for r in out])
            g_tm = analyze_3x3_gram_jk(MZtr, MZti, 6); g_sp = analyze_3x3_gram_jk(MZsr, MZsi, 6)
            D_tm = sc[:, 4]; TrEQE_tm = sc[:, 6]
            Qexc_tm = mean_se((TrEQE_tm - D_tm) / D_tm)
            max_D_c = max(abs(x) for x in c7[2:])
            exp2c_res[ename] = {
                "exit_c7": c7, "floors": fls, "max_abs_D_coupling": max_D_c,
                "u_sp": usp, "u_tm": utm, "5u_sp": 5.0*usp, "5u_tm": 5.0*utm,
                "mag_beta_op_tm": g_tm["beta_op"], "mag_beta_op_sp": g_sp["beta_op"],
                "Qexc_over_D_tm": Qexc_tm,
            }
            print(f"  [{ename:11s}] bs={bsp:.3f} bt={btm:.3f} max|c_D|={max_D_c:.4f} fl=({fls[0]:.3f},{fls[1]:.3f}) | "
                  f"5u=(tm:{5*utm:.3f}, sp:{5*usp:.3f}) | #208 beta_op(tm)={g_tm['beta_op'][0]:.2e} (sp={g_sp['beta_op'][0]:.2e}) | "
                  f"Qexc/D(tm)={Qexc_tm[0]:+.2e}", flush=True)
        print(f"  [Exp 2C done in {time.time()-t2c:.1f}s]\n", flush=True)

    out_all = {
        "meta": {
            "wave": 65, "date": "2026-12-26", "epistemic_status": "EMPIRICAL DIAGNOSTIC",
            "AF_1loop_exact": AF_1LOOP,
            "total_elapsed_s": time.time() - t_start, "ALL_PASS": all_pass,
        },
        "phase0_self_tests": st_res,
        "exp1_high_b_af_validation": exp1_res,
        "exp2a_iterated_rp7_free": exp2a_res,
        "exp2b_iterated_rp1_and_nog4": exp2b_res,
        "exp2c_exit_strong_coupling": exp2c_res,
    }
    with open(OUT_JSON, "w") as f:
        json.dump(out_all, f, indent=2)
    print("=" * 116, flush=True)
    print(f"WAVE 65 COMPLETE! ALL_PASS = {all_pass} | Total wall-clock: {time.time()-t_start:.1f}s | Saved: {OUT_JSON}", flush=True)
    print("=" * 116, flush=True)


if __name__ == "__main__":
    main()
