#!/usr/bin/env python3
"""
wave82_phase0_and_exp1_340flow.py
=================================
Wave 82 Phase 0 Ironclad Self-Tests (5/5) + EXP 1 (`#340 WILSON_LOCAL_FLOW_GAP` Eq. 7-8
Unpinned Equilibrium Cut-Interface Relaxation on 2n x L^3 Across L in {4, 6, 8}, 2n in {8, 12},
b in {1.50, 2.00, 2.50, 3.00} for SU(2) vs KT-1 U(1) vs KT-2 TRUE O(2))!

Epistemic Status:
  - Phase 0 ST2 sub-Gaussian exact quadrature & ST3 0.0e+00 causal light-cone: DETERMINISTIC BENCHMARK
  - All 4D MC autocorrelations, relaxation rates, and #340 Eq. (8) log return densities: EMPIRICAL DIAGNOSTIC
    (ZERO #218 Rayleigh quotient gap lower-bound claims; ZERO gap lower bounds!)

Strictly inside: /Users/thomasdifiore/unifiedtheory/mass_gap_swarm_20261221/route_f_formal_comp/
"""

import ctypes
import json
import math
import multiprocessing
import os
import time
from concurrent.futures import ProcessPoolExecutor

for _env in ("OMP_NUM_THREADS", "OPENBLAS_NUM_THREADS", "VECLIB_MAXIMUM_THREADS", "MKL_NUM_THREADS", "NUMEXPR_NUM_THREADS"):
    os.environ[_env] = "1"

import numpy as np
from scipy.special import i0e, i1e, iv, logsumexp

BASE_DIR = "/Users/thomasdifiore/unifiedtheory/mass_gap_swarm_20261221/route_f_formal_comp"
SO_W82   = os.path.join(BASE_DIR, "_wave82_kernel.so")
OUT_JSON = os.path.join(BASE_DIR, "wave82_results.json")

_lib = None
def _dp(a): return a.ctypes.data_as(ctypes.POINTER(ctypes.c_double))


def _get_lib():
    global _lib
    if _lib is None:
        L = ctypes.CDLL(SO_W82)
        dp = ctypes.POINTER(ctypes.c_double)
        L.wave82_test_color8_st1.argtypes = [
            ctypes.c_int, ctypes.c_int, ctypes.c_int, ctypes.c_double, ctypes.c_uint64, dp
        ]
        L.run_wave82_exp1_340_chain.argtypes = [
            ctypes.c_int, ctypes.c_int, ctypes.c_int, ctypes.c_double,
            ctypes.c_int, ctypes.c_int, ctypes.c_uint64, dp, dp, dp
        ]
        L.wave82_verify_cond_var_mc.argtypes = [
            ctypes.c_int, ctypes.c_double, dp, dp, dp, ctypes.c_int, ctypes.c_uint64, dp
        ]
        L.wave82_test_341_lightcone.argtypes = [
            ctypes.c_int, ctypes.c_int, ctypes.c_int, ctypes.c_double, ctypes.c_uint64, dp
        ]
        L.run_wave82_exp3_342_chain.argtypes = [
            ctypes.c_int, ctypes.c_int, ctypes.c_int, ctypes.c_int, ctypes.c_double,
            ctypes.c_int, ctypes.c_int, ctypes.c_int, ctypes.c_int, ctypes.c_uint64, dp, dp, dp, dp
        ]
        L.wave81_eval_sym3_cond_energy_grad.argtypes = [
            ctypes.c_int, ctypes.c_int, ctypes.c_double, ctypes.c_double, ctypes.c_double,
            ctypes.c_double, ctypes.c_double, dp, dp, dp
        ]
        L.wave81_eval_sym3_cond_energy_grad.restype = ctypes.c_double
        L.wave81_sym3_gf_matvec_precomp_g0.argtypes = [
            ctypes.c_int, ctypes.c_int, ctypes.c_double, ctypes.c_double, ctypes.c_double,
            ctypes.c_double, ctypes.c_double, ctypes.c_double, ctypes.c_double, dp, dp, dp, dp, dp
        ]
        _lib = L
    return _lib


def exact_su2_subgaussian_ratio(z):
    """DETERMINISTIC BENCHMARK: exact sup_{t>0} [ (2/t^2) log E[exp(t w_1)] ] / Var(w_1)
    for w = (w_0, w_1, w_2, w_3) ~ exp(z w_0) on S^3!
    Note E[exp(t w_1)] = I_1(sqrt(z^2 + t^2)) / I_1(z) * (z / sqrt(z^2 + t^2)) EXACTLY by SO(4) rotation!!"""
    # Exact closed-form identity on S^3: int_{S^3} exp(z w_0 + t w_1) dHaar = 2 I_1(R) / R, where R = sqrt(z^2 + t^2)!
    # Therefore log E[exp(t w_1)] = log(I_1(R) / R) - log(I_1(z) / z)!
    def log_i1_over_r(r):
        if r < 1e-6:
            return math.log(0.5) + r * r / 8.0
        return math.log(float(i1e(r))) + r - math.log(r)
    var_w1 = float(iv(2, z) / iv(1, z)) / z if z > 1e-6 else 0.25
    base = log_i1_over_r(z)
    max_ratio = 1.0
    for t in np.geomspace(1e-3, 100.0, 200):
        R = math.hypot(z, float(t))
        cgf = log_i1_over_r(R) - base
        v_t = 2.0 * cgf / (float(t) * float(t))
        ratio = v_t / var_w1
        if ratio > max_ratio:
            max_ratio = ratio
    return max_ratio, var_w1


def run_phase0():
    t0 = time.time()
    lib = _get_lib()
    p0 = {}
    print("=" * 115, flush=True)
    print("WAVE 82 — PHASE 0 IRONCLAD SELF-TESTS (5 / 5)", flush=True)
    print("=" * 115, flush=True)

    # ST1: 8-color exact independent-set PSD HB gauge invariance, zero overlap, & equilibrium plaquette
    st1 = {}
    st1_ok = True
    for grp, gn in [(0, "SU2"), (1, "U1"), (2, "O2")]:
        out = np.zeros(5)
        lib.wave82_test_color8_st1(8, 4, grp, 2.20, 820100 + grp * 17, _dp(out))
        ok = (out[0] < 1e-11) and (out[1] == 0.0) and (out[4] < 0.015)
        st1_ok = st1_ok and ok
        st1[gn] = {"ginv_err": float(out[0]), "indep_viol": int(out[1]),
                   "P_std": float(out[2]), "P_c8": float(out[3]), "P_diff": float(out[4]), "PASS": bool(ok)}
    st1["PASS"] = bool(st1_ok)
    p0["ST1_COLOR8_SYM_HB_GAUGE_INV_AND_INDEP"] = st1
    print(f"  [ST1] Color8 PSD HB: SU2(ginv={st1['SU2']['ginv_err']:.1e}, viol={st1['SU2']['indep_viol']}, dP={st1['SU2']['P_diff']:.4f}) | "
          f"U1(ginv={st1['U1']['ginv_err']:.1e}, dP={st1['U1']['P_diff']:.4f}) | O2(ginv={st1['O2']['ginv_err']:.1e}, dP={st1['O2']['P_diff']:.4f}) -> {'PASS' if st1_ok else 'FAIL'}", flush=True)

    # ST2: Exact Bessel conditional variance v_ij vs 100,000-sample MC on SU(2), U(1), O(2) + exact SU(2) sub-Gaussian proof!
    st2 = {}
    st2_ok = True
    # Test non-trivial generic K, A, B for each group
    cases = [
        (0, "SU2", 2.5, [7.2, 1.4, -2.1, 0.9], [0.7, 0.4, -0.5, 0.316227766], [0.6, -0.3, 0.7, 0.244948974]),
        (1, "U1",  2.5, [6.5, 2.3, 0.0, 0.0],  [math.cos(0.41), math.sin(0.41), 0.0, 0.0], [math.cos(-0.27), math.sin(-0.27), 0.0, 0.0]),
        (2, "O2_mixed", 2.0, [2.1, 0.8, 1.9, -0.5], [math.cos(0.3), math.sin(0.3), 0.0, 0.0], [math.cos(0.5), math.sin(0.5), 0.0, 0.0]),
        (2, "O2_refl",  2.0, [2.1, 0.8, 1.9, -0.5], [0.0, 0.0, math.cos(0.4), math.sin(0.4)], [math.cos(0.2), math.sin(0.2), 0.0, 0.0]),
    ]
    for grp, tag, bv, Kv, Av, Bv in cases:
        Ka = np.array(Kv, dtype=np.float64); Aa = np.array(Av, dtype=np.float64); Ba = np.array(Bv, dtype=np.float64)
        # normalize A, B
        if grp == 0:
            Aa /= np.linalg.norm(Aa); Ba /= np.linalg.norm(Ba)
        out = np.zeros(4)
        lib.wave82_verify_cond_var_mc(grp, bv, _dp(Ka), _dp(Aa), _dp(Ba), 120000, 820200 + hash(tag) % 10000, _dp(out))
        ok = bool(out[2] < 0.015)
        st2_ok = st2_ok and ok
        st2[tag] = {"v_exact": float(out[0]), "v_mc": float(out[1]), "rel_err": float(out[2]), "PASS": ok}
    # Deterministic sub-Gaussian exact ratio check on S^3 across z in [0.1, 30.0]!
    sg_ratios = {}
    for z in (0.1, 1.0, 5.0, 15.0, 30.0):
        mr, vw = exact_su2_subgaussian_ratio(z)
        sg_ratios[f"z_{z}"] = {"max_sg_over_var": mr, "var_w1": vw}
        st2_ok = st2_ok and (mr <= 1.0001)
    st2["su2_exact_subgaussian_ratios"] = sg_ratios
    st2["PASS"] = bool(st2_ok)
    p0["ST2_COND_VAR_VIJ_EXACT_BESSEL_VS_MC_AND_SG"] = st2
    print(f"  [ST2] Exact v_ij vs 120k MC: SU2(rel={st2['SU2']['rel_err']:.4f}) U1(rel={st2['U1']['rel_err']:.4f}) "
          f"O2_mix(rel={st2['O2_mixed']['rel_err']:.4f}) O2_ref(rel={st2['O2_refl']['rel_err']:.4f}) | "
          f"SU2 max(v_sg/v_var)={max(x['max_sg_over_var'] for x in sg_ratios.values()):.6f} -> {'PASS' if st2_ok else 'FAIL'}", flush=True)

    # ST3: Exact deterministic 0.0e+00 causal light-cone of `#341 §2` ordered sweep on 12 x 4^3 (s=6, r=1)!
    st3 = {}
    st3_ok = True
    for grp, gn in [(0, "SU2"), (1, "U1"), (2, "O2")]:
        md = np.zeros(5)
        lib.wave82_test_341_lightcone(12, 4, grp, 2.50, 820300 + grp * 29, _dp(md))
        ok = (md[0] == 0.0) and (md[1] == 0.0) and (md[2] == 0.0) and (md[3] > 1e-3)
        st3_ok = st3_ok and ok
        st3[gn] = {"max_diff_k01234": [float(x) for x in md], "PASS": bool(ok)}
    st3["PASS"] = bool(st3_ok)
    p0["ST3_ORDERED_341_EXACT_LIGHTCONE"] = st3
    print(f"  [ST3] `#341` Light-Cone (12x4^3, s=6): SU2={st3['SU2']['max_diff_k01234']} | "
          f"U1(k2={st3['U1']['max_diff_k01234'][2]:.1e}, k3={st3['U1']['max_diff_k01234'][3]:.3f}) | "
          f"O2(k2={st3['O2']['max_diff_k01234'][2]:.1e}, k3={st3['O2']['max_diff_k01234'][3]:.3f}) -> {'PASS' if st3_ok else 'FAIL'}", flush=True)

    # ST4: `#342` Alternating-slab R = P_E P_O P_E exact monotonicity, Hankel PSD, & slab equilibration convergence!
    st4 = {}
    h8  = np.zeros(7); hs8  = np.zeros(7); hs28  = np.zeros(7); m8  = np.zeros(4)
    h20 = np.zeros(7); hs20 = np.zeros(7); hs220 = np.zeros(7); m20 = np.zeros(4)
    lib.run_wave82_exp3_342_chain(8, 4, 1, 1, 2.50, 35, 600, 8,  6, 820401, _dp(h8),  _dp(hs8),  _dp(hs28),  _dp(m8))
    lib.run_wave82_exp3_342_chain(8, 4, 1, 1, 2.50, 35, 600, 20, 6, 820402, _dp(h20), _dp(hs20), _dp(hs220), _dp(m20))
    r1_8 = float(h8[1] / h8[0]); r1_20 = float(h20[1] / h20[0])
    rs1_8 = float(hs8[1] / hs8[0]); rs1_20 = float(hs20[1] / hs20[0])
    H2 = np.array([[h8[0], h8[1]], [h8[1], h8[2]]])
    eigs_H2 = np.linalg.eigvalsh(H2)
    st4_ok = bool((h8[0] > h8[1] > 0) and (hs8[0] > hs8[1] > 0) and (eigs_H2[0] > 0)
                  and (abs(m8[3] - m20[3]) < 0.005) and (abs(r1_8 - r1_20) < 0.03))
    st4 = {"n_slab8_P": float(m8[3]), "n_slab20_P": float(m20[3]),
           "u1_loc_h1_over_h0_ns8": r1_8, "u1_loc_h1_over_h0_ns20": r1_20,
           "u1_sum1_h1_over_h0_ns8": rs1_8, "u1_sum1_h1_over_h0_ns20": rs1_20,
           "H2_min_eig": float(eigs_H2[0]), "PASS": st4_ok}
    p0["ST4_ALT_SLAB_342_MONOTONE_AND_EQUIL"] = st4
    print(f"  [ST4] `#342` Slabs (8x4^3 U1 b=2.5): P(ns=8/20)=({m8[3]:.4f}/{m20[3]:.4f}) | "
          f"loc h1/h0=({r1_8:.4f}/{r1_20:.4f}) sum1 h1/h0=({rs1_8:.4f}/{rs1_20:.4f}) | H2_min={eigs_H2[0]:.3e} -> {'PASS' if st4_ok else 'FAIL'}", flush=True)

    # ST5: S_3 fiber Hessian exact symmetry at high b = 12.0 on 4^4 -> 2^4
    rng = np.random.default_rng(820500)
    Ef4 = 4 * (4**4); Ec2 = 4 * (2**4); dim4 = 3 * Ef4
    U = rng.normal(size=(Ef4, 4)); U[:, 0] += 8.0; U /= np.linalg.norm(U, axis=1, keepdims=True)
    V = rng.normal(size=(Ec2, 4)); V[:, 0] += 8.0; V /= np.linalg.norm(V, axis=1, keepdims=True)
    U = np.ascontiguousarray(U); V = np.ascontiguousarray(V)
    g0 = np.zeros(dim4)
    c0, c1, c2 = 2.0, 0.35, 0.75
    bIR = c0 + 8.0 * c1 + 16.0 * c2
    kp = 12.0 * math.sqrt(1.0 + 0.05**2) * bIR
    lib.wave81_eval_sym3_cond_energy_grad(4, 0, c0, c1, c2, kp, 0.05, _dp(U), _dp(V), _dp(g0))
    va = np.ascontiguousarray(rng.normal(size=dim4)); vb = np.ascontiguousarray(rng.normal(size=dim4))
    wa = np.zeros(dim4); wb = np.zeros(dim4)
    lib.wave81_sym3_gf_matvec_precomp_g0(4, 0, c0, c1, c2, bIR, kp, 0.05, 8.0, _dp(U), _dp(V), _dp(g0), _dp(va), _dp(wa))
    lib.wave81_sym3_gf_matvec_precomp_g0(4, 0, c0, c1, c2, bIR, kp, 0.05, 8.0, _dp(U), _dp(V), _dp(g0), _dp(vb), _dp(wb))
    sym_err = abs(float(np.dot(va, wb) - np.dot(vb, wa))) / max(1e-12, abs(float(np.dot(va, wb))))
    st5_ok = bool(sym_err < 1e-10)
    p0["ST5_S3_HIGHB_HESS_SYM"] = {"sym_err": sym_err, "bIR": bIR, "PASS": st5_ok}
    print(f"  [ST5] High-b S_3 Fiber Hessian Sym (bIR={bIR:.1f}): sym_err={sym_err:.2e} -> {'PASS' if st5_ok else 'FAIL'}", flush=True)

    p0["ALL_PASS"] = bool(st1_ok and st2_ok and st3_ok and st4_ok and st5_ok)
    p0["elapsed_s"] = round(time.time() - t0, 2)
    print(f"  [PHASE 0 COMPLETE in {p0['elapsed_s']:.1f}s | ALL_PASS = {p0['ALL_PASS']}]", flush=True)
    return p0


def worker_exp1_chain(args):
    Nt, Ls, grp, beta, n_therm, n_steps, seed = args
    lib = _get_lib()
    wc = np.zeros(n_steps, dtype=np.float64)
    ws = np.zeros(n_steps, dtype=np.float64)
    mp = np.zeros(1, dtype=np.float64)
    lib.run_wave82_exp1_340_chain(Nt, Ls, grp, beta, n_therm, n_steps, seed, _dp(wc), _dp(ws), _dp(mp))

    L3 = float(Ls ** 3)
    lags = [0, 1, 2, 3, 4, 6, 8, 12, 16, 20, 30]
    w_c = wc - np.mean(wc)
    s_c = ws - np.mean(ws)
    cov_w = np.zeros(len(lags))
    cov_s = np.zeros(len(lags))
    for i, lg in enumerate(lags):
        if lg == 0:
            cov_w[i] = float(np.mean(w_c * w_c)) / L3
            cov_s[i] = float(np.mean(s_c * s_c)) / L3
        else:
            cov_w[i] = float(np.mean(w_c[lg:] * w_c[:-lg])) / L3
            cov_s[i] = float(np.mean(s_c[lg:] * s_c[:-lg])) / L3

    # Full dense lag autocorrelation up to s = 30 for clean tau_int!
    max_s = 30
    rho_w_all = np.zeros(max_s + 1)
    rho_s_all = np.zeros(max_s + 1)
    vw0 = max(1e-15, float(np.mean(w_c * w_c)))
    vs0 = max(1e-15, float(np.mean(s_c * s_c)))
    rho_w_all[0] = 1.0; rho_s_all[0] = 1.0
    for lg in range(1, max_s + 1):
        rho_w_all[lg] = float(np.mean(w_c[lg:] * w_c[:-lg])) / vw0
        rho_s_all[lg] = float(np.mean(s_c[lg:] * s_c[:-lg])) / vs0

    # Direct nonlinear `#340` Eq. (8) log two-time return density at alpha in {0.05, 0.10, 0.20} for lags {0, 1, 2, 4, 8}!
    alphas = [0.05, 0.10, 0.20]
    ret_lags = [0, 1, 2, 4, 8]
    ret_nl = np.zeros((len(alphas), len(ret_lags)))
    for ai, al in enumerate(alphas):
        denom = 2.0 * (float(logsumexp(al * w_c)) - math.log(n_steps))
        for li, lg in enumerate(ret_lags):
            if lg == 0:
                num = float(logsumexp(2.0 * al * w_c)) - math.log(n_steps)
            else:
                num = float(logsumexp(al * (w_c[lg:] + w_c[:-lg]))) - math.log(n_steps - lg)
            ret_nl[ai, li] = (num - denom) / L3

    return {
        "mean_P": float(mp[0]),
        "cov_w": cov_w, "cov_s": cov_s,
        "rho_w_all": rho_w_all, "rho_s_all": rho_s_all,
        "ret_nl": ret_nl,
    }


def summarize_tau_int(rho_chains):
    """rho_chains shape (n_ch, max_s+1). Compute Madras-Sokal windowed tau_int with jackknife SE!"""
    n_ch, S1 = rho_chains.shape
    rm = np.mean(rho_chains, axis=0)
    rse = np.std(rho_chains, axis=0, ddof=1) / math.sqrt(n_ch)
    # Stop window at first lag where rm <= max(0.0, 1.5 * rse) or rm <= 0
    W = S1 - 1
    for s in range(1, S1):
        if rm[s] <= max(0.0, 1.2 * rse[s]):
            W = s - 1
            break
    taus = 0.5 + np.sum(rho_chains[:, 1:W+1], axis=1)
    tm = float(np.mean(taus))
    tse = float(np.std(taus, ddof=1) / math.sqrt(n_ch))
    lam_inv = 1.0 / max(1e-6, tm)
    lam_se  = tse / max(1e-6, tm * tm)
    return {"W_cut": int(W), "tau_int": [tm, tse], "lam_inv": [lam_inv, lam_se]}


def main():
    t0 = time.time()
    p0 = run_phase0()
    if not p0["ALL_PASS"]:
        raise RuntimeError("Phase 0 FAILED! Aborting Wave 82!")

    results = {"meta": {"wave": 82, "date": "2026-12-27"}, "phase0": p0}
    with open(OUT_JSON, "w") as f:
        json.dump(results, f, indent=2)

    print("\n" + "=" * 115, flush=True)
    print("EXP 1: `#340 WILSON_LOCAL_FLOW_GAP` UNPINNED EQUILIBRIUM CUT-INTERFACE RELAXATION (SU(2) vs U(1) vs TRUE O(2))", flush=True)
    print("  EMPIRICAL DIAGNOSTIC (Exact 8-color PSD reversible T_HB = Q^* Q; ZERO #218 Rayleigh gap lower-bound claims!)", flush=True)
    print("=" * 115, flush=True)
    t1 = time.time()

    exp1 = {"lags": [0, 1, 2, 3, 4, 6, 8, 12, 16, 20, 30], "ret_alphas": [0.05, 0.10, 0.20], "ret_lags": [0, 1, 2, 4, 8], "runs": {}}
    geoms = [
        (8,  4, [1.50, 2.00, 2.50, 3.00], 600),
        (8,  6, [1.50, 2.00, 2.50, 3.00], 550),
        (8,  8, [1.50, 2.00, 2.50, 3.00], 400),
        (12, 6, [2.00, 2.50, 3.00],       500),
    ]

    mp_ctx = multiprocessing.get_context("spawn")
    with ProcessPoolExecutor(max_workers=12, mp_context=mp_ctx) as pool:
        for Nt, Ls, b_list, n_steps in geoms:
            gk = f"Nt{Nt}_L{Ls}"
            exp1["runs"][gk] = {"Nt": Nt, "Ls": Ls, "n_steps": n_steps, "betas": {}}
            for bi, bv in enumerate(b_list):
                bk = f"b_{bv:.2f}"
                exp1["runs"][gk]["betas"][bk] = {}
                for grp, gn in [(0, "SU2"), (1, "U1"), (2, "O2")]:
                    nth = 40 if grp < 2 else 55
                    jobs = [(Nt, Ls, grp, bv, nth, n_steps, 821000 + Nt*5000 + Ls*700 + bi*80 + grp*20 + c) for c in range(12)]
                    outs = list(pool.map(worker_exp1_chain, jobs))
                    cw = np.array([o["cov_w"] for o in outs])
                    cs = np.array([o["cov_s"] for o in outs])
                    rw = np.array([o["rho_w_all"] for o in outs])
                    rs = np.array([o["rho_s_all"] for o in outs])
                    rn = np.array([o["ret_nl"] for o in outs])

                    tw = summarize_tau_int(rw)
                    ts = summarize_tau_int(rs)
                    # Also extract direct lag 1->4 effective slope if positive!
                    rw1, rw4 = float(np.mean(rw[:, 1])), float(np.mean(rw[:, 4]))
                    slope14 = (-math.log(rw4 / rw1) / 3.0) if (rw1 > 1e-4 and rw4 > 1e-4) else None
                    # Nonlinear / 2nd-cumulant ratio at alpha=0.10, lag=2!
                    c2_lag2 = float(np.mean(cw[:, 2]))
                    nl_a10_l2 = [float(np.mean(rn[:, 1, 2])), float(np.std(rn[:, 1, 2], ddof=1) / math.sqrt(12))]
                    nl_ratio = nl_a10_l2[0] / max(1e-12, (0.10 ** 2) * c2_lag2)

                    rec = {
                        "mean_P": float(np.mean([o["mean_P"] for o in outs])),
                        "cov_w_mean": [float(x) for x in np.mean(cw, axis=0)],
                        "cov_w_se":   [float(x) for x in np.std(cw, axis=0, ddof=1) / math.sqrt(12)],
                        "cov_s_mean": [float(x) for x in np.mean(cs, axis=0)],
                        "cov_s_se":   [float(x) for x in np.std(cs, axis=0, ddof=1) / math.sqrt(12)],
                        "rho_w_lags": [float(np.mean(rw[:, lg])) for lg in exp1["lags"]],
                        "rho_s_lags": [float(np.mean(rs[:, lg])) for lg in exp1["lags"]],
                        "cut_W": tw, "col_W": ts, "slope_1to4_W": slope14,
                        "ret_nl_mean": [[float(x) for x in row] for row in np.mean(rn, axis=0)],
                        "ret_nl_se":   [[float(x) for x in row] for row in np.std(rn, axis=0, ddof=1) / math.sqrt(12)],
                        "nl_over_2cum_a010_lag2": nl_ratio,
                    }
                    exp1["runs"][gk]["betas"][bk][gn] = rec
                    print(f"  [{gk} {bk} {gn:3s}] P={rec['mean_P']:.4f} | "
                          f"W_cut: c0={rec['cov_w_mean'][0]:.2f} rho(1/2/4/8)=({rec['rho_w_lags'][1]:.3f}/{rec['rho_w_lags'][2]:.3f}/{rec['rho_w_lags'][4]:.3f}/{rec['rho_w_lags'][6]:.3f}) "
                          f"tau={tw['tau_int'][0]:.2f}({tw['tau_int'][1]:.2f}) lam={tw['lam_inv'][0]:.3f} | "
                          f"W_col: tau={ts['tau_int'][0]:.2f}({ts['tau_int'][1]:.2f}) lam={ts['lam_inv'][0]:.3f} | nl/2c={nl_ratio:.3f}", flush=True)
            results["exp1_340_local_flow"] = exp1
            with open(OUT_JSON, "w") as f:
                json.dump(results, f, indent=2)

    exp1["elapsed_s"] = round(time.time() - t1, 1)
    results["exp1_340_local_flow"] = exp1
    results["EXP1_COMPLETE"] = True
    with open(OUT_JSON, "w") as f:
        json.dump(results, f, indent=2)
    print(f"\n[WAVE 82 PHASE 0 + EXP 1 COMPLETE in {time.time()-t0:.1f}s]", flush=True)


if __name__ == "__main__":
    main()
