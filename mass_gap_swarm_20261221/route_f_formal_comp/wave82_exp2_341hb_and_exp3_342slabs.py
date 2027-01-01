#!/usr/bin/env python3
"""
wave82_exp2_341hb_and_exp3_342slabs.py
======================================
Wave 82 EXP 2 (`#341 WILSON_PERIODIC_HEAT_BATH` Eq. 1-6: Exact Bessel Conditional Variance v_ij
& Ordered Distance-to-Sigma Heat-Bath Sweep Contraction) + EXP 3 (`#342 WILSON_ONE_SIDED_RETURN`
Eq. 1-6: Alternating-Slab R = P_E P_O P_E & Exact Hankel Christoffel L_m(omega) — ZERO Effective Action!)

Epistemic Status:
  - Exact single-link Bessel conditional variance formula v_ij(x_{-j}) (verified in Phase 0 ST2): DETERMINISTIC FORMULA
  - All 4D MC equilibrium v_ij distributions, #341 ordered-sweep decays, and #342 slab moments/Christoffel values:
    EMPIRICAL DIAGNOSTIC (ZERO #218 Rayleigh gap lower-bound claims; ZERO gap lower bounds!)

Merges cleanly into `wave82_results.json`.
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
        L.run_wave82_exp2a_cond_var.argtypes = [
            ctypes.c_int, ctypes.c_int, ctypes.c_double,
            ctypes.c_int, ctypes.c_int, ctypes.c_int, ctypes.c_uint64, dp
        ]
        L.run_wave82_exp2b_341_batch.argtypes = [
            ctypes.c_int, ctypes.c_int, ctypes.c_int, ctypes.c_double,
            ctypes.c_int, ctypes.c_int, ctypes.c_int, ctypes.c_uint64, dp, dp
        ]
        L.run_wave82_exp1b_ir_chain.argtypes = [
            ctypes.c_int, ctypes.c_int, ctypes.c_int, ctypes.c_double,
            ctypes.c_int, ctypes.c_int, ctypes.c_uint64, dp, dp
        ]
        L.run_wave82_exp3_342_chain_v2.argtypes = [
            ctypes.c_int, ctypes.c_int, ctypes.c_int, ctypes.c_int, ctypes.c_double,
            ctypes.c_int, ctypes.c_int, ctypes.c_int, ctypes.c_int, ctypes.c_uint64, dp, dp, dp, dp, dp
        ]
        _lib = L
    return _lib


def worker_exp2a(args):
    L, grp, beta, nth, n_snap, n_skip, seed = args
    lib = _get_lib()
    out = np.zeros(12, dtype=np.float64)
    lib.run_wave82_exp2a_cond_var(L, grp, beta, nth, n_snap, n_skip, seed, _dp(out))
    return out


def worker_exp2b(args):
    Nt, Ls, grp, beta, nth, n_trials, K_max, seed = args
    lib = _get_lib()
    seq = np.zeros((K_max + 1) * 6, dtype=np.float64)
    eq  = np.zeros(6, dtype=np.float64)
    lib.run_wave82_exp2b_341_batch(Nt, Ls, grp, beta, nth, n_trials, K_max, seed, _dp(seq), _dp(eq))
    return seq.reshape(K_max + 1, 6), eq


def worker_exp1b_ir(args):
    Nt, Ls, grp, beta, nth, n_steps, seed = args
    lib = _get_lib()
    po = np.zeros(n_steps, dtype=np.float64)
    w2 = np.zeros(n_steps, dtype=np.float64)
    lib.run_wave82_exp1b_ir_chain(Nt, Ls, grp, beta, nth, n_steps, seed, _dp(po), _dp(w2))
    max_s = 30
    def acf(x):
        xc = x - np.mean(x)
        v0 = max(1e-15, float(np.mean(xc * xc)))
        r = np.zeros(max_s + 1); r[0] = 1.0
        for lg in range(1, max_s + 1):
            r[lg] = float(np.mean(xc[lg:] * xc[:-lg])) / v0
        return r, v0, float(np.mean(x))
    rp, vp, mp = acf(po)
    rw, vw, mw = acf(w2)
    return rp, vp, mp, rw, vw, mw


def worker_exp3_chain(args):
    Nt, Ls, ell, grp, beta, nth, n_steps, n_slab, max_lag, seed = args
    lib = _get_lib()
    pl  = np.zeros(max_lag + 1, dtype=np.float64)
    ps1 = np.zeros(max_lag + 1, dtype=np.float64)
    ps2 = np.zeros(max_lag + 1, dtype=np.float64)
    psp = np.zeros(max_lag + 1, dtype=np.float64)
    ms  = np.zeros(5, dtype=np.float64)
    lib.run_wave82_exp3_342_chain_v2(Nt, Ls, ell, grp, beta, nth, n_steps, n_slab, max_lag, seed,
                                     _dp(pl), _dp(ps1), _dp(ps2), _dp(psp), _dp(ms))
    return pl, ps1, ps2, psp, ms


def chebyshev_poly_coeffs(m, c):
    """Exact polynomial coefficients a_0..a_m of p(x) = T_m(2x/c^2 - 1) / T_m(2/c^2 - 1) (`#342` Eq. 6, p(1) = 1)."""
    # Build T_m(u) via recurrence on u = alpha * x - 1 where alpha = 2 / c^2
    al = 2.0 / (c * c)
    p_prev = np.zeros(m + 1); p_prev[0] = 1.0
    if m == 0:
        return p_prev
    p_curr = np.zeros(m + 1); p_curr[0] = -1.0; p_curr[1] = al
    for _ in range(2, m + 1):
        # p_next(x) = 2 * (al*x - 1) * p_curr(x) - p_prev(x)
        p_next = np.zeros(m + 1)
        p_next[:-1] -= 2.0 * p_curr[:-1]
        p_next[1:]  += 2.0 * al * p_curr[:-1]
        p_next      -= p_prev
        p_prev, p_curr = p_curr, p_next
    val1 = float(np.sum(p_curr))
    return p_curr / val1


def compute_christoffel_summary(h_norm):
    """Given normalized return moments h_norm[0..6] (with h_norm[0] = 1.0), compute:
       - Exact Hankel Christoffel L_m / h_0 (m = 1, 2, 3) via 1 / (1^T H^{-1} 1) when H is PD
       - Inversion-free `#342` Eq. (6) Chebyshev upper bound L_m^{Cheb} / h_0 (m = 1, 2, 3)
       - Empirical slab contraction c_1 = sqrt(max(0, h_1)) and c_2 = sqrt(max(0, h_2 / h_1))! """
    res = {}
    h = np.array(h_norm, dtype=np.float64)
    # Enforce monotone nonnegative floor for clean spectral comparison while reporting raw h!
    h_clip = np.maximum(0.0, h)
    for m in (1, 2, 3):
        H = np.array([[h[a + b] for b in range(m + 1)] for a in range(m + 1)], dtype=np.float64)
        eigs = np.linalg.eigvalsh(H)
        ones = np.ones(m + 1)
        if eigs[0] > 1e-10:
            try:
                v = np.linalg.solve(H, ones)
                Lm = float(1.0 / float(np.dot(ones, v)))
            except np.linalg.LinAlgError:
                Lm = None
        else:
            # PSD-clipped Hankel fallback (still exact variational minimum over PSD-projected H)
            vals, vecs = np.linalg.eigh(H)
            vals = np.maximum(vals, 1e-9)
            H_psd = (vecs * vals) @ vecs.T
            v = np.linalg.solve(H_psd, ones)
            Lm = float(1.0 / float(np.dot(ones, v)))
        # Direct inversion-free `#342` Eq. (6) explicit polynomial bound over c in [0.05, 0.99]:
        # Also include simple monomial x^m (p(1) = 1 => a = e_m => h_{2m})!
        best_cheb = float(h_clip[2 * m])
        best_c = 0.0
        for c in np.linspace(0.08, 0.98, 46):
            a = chebyshev_poly_coeffs(m, float(c))
            # Quadratic form a^T H a (only accept if nonnegative and stable)
            val = float(a @ H @ a)
            if val >= 0.0 and val < best_cheb:
                best_cheb = val
                best_c = float(c)
        res[f"L{m}"] = Lm
        res[f"L{m}_H_min_eig"] = float(eigs[0])
        res[f"L{m}_cheb_ub"] = best_cheb
        res[f"L{m}_cheb_c"] = best_c
    res["c1_sqrt_h1"] = math.sqrt(max(0.0, float(h[1])))
    res["c2_sqrt_h2_over_h1"] = math.sqrt(max(0.0, float(h[2]) / float(h[1]))) if h[1] > 5e-4 else 0.0
    return res


def loo_centered_moments(cov_chains, mean_chains, inv_scale):
    """Exact ZERO-CANCELLATION grand-mean-centered moments across M independent chains via the parallel-axis identity:
       h_c[lag] = cov_c[lag] + (mean_c - M_bar)^2 * inv_scale!
       (For loc1x1: inv_scale = 1.0; for sum1x1 / sum2x2: inv_scale = 1.0 / n_loc!)
       Returns (h_mean, h_se, h_norm_mean, h_norm_se, christoffel_summary)."""
    M = cov_chains.shape[0]
    M_bar = float(np.mean(mean_chains))
    h_c = cov_chains + ((mean_chains - M_bar) ** 2)[:, None] * inv_scale
    hm  = np.mean(h_c, axis=0)
    hse = np.std(h_c, axis=0, ddof=1) / math.sqrt(M)
    # Jackknife SE for normalized moments h_j / h_0 AND L_1, L_2, L_3!
    h0 = max(1e-12, float(hm[0]))
    hn = hm / h0
    # Leave-one-out jackknife for normalized moments & L_m
    hn_jk = np.zeros_like(h_c)
    L_jk  = np.zeros((M, 3))
    for c in range(M):
        h_loo = (np.sum(h_c, axis=0) - h_c[c]) / float(M - 1)
        hn_loo = h_loo / max(1e-12, float(h_loo[0]))
        hn_jk[c] = hn_loo
        cs = compute_christoffel_summary(hn_loo)
        for mi, m in enumerate((1, 2, 3)):
            L_jk[c, mi] = cs[f"L{m}"] if cs[f"L{m}"] is not None else np.nan
    hn_se = np.sqrt(float(M - 1) / float(M) * np.sum((hn_jk - np.mean(hn_jk, axis=0))**2, axis=0))
    ch_main = compute_christoffel_summary(hn)
    for mi, m in enumerate((1, 2, 3)):
        arr = L_jk[:, mi]
        ch_main[f"L{m}_jk_se"] = float(np.sqrt(float(M - 1) / float(M) * np.sum((arr - np.mean(arr))**2))) if np.all(np.isfinite(arr)) else None
    return hm, hse, hn, hn_se, ch_main


def main():
    t0 = time.time()
    if os.path.exists(OUT_JSON):
        with open(OUT_JSON) as f:
            results = json.load(f)
    else:
        results = {"meta": {"wave": 82, "date": "2026-12-27"}}
    def save_json():
        with open(OUT_JSON, "w") as f:
            json.dump(results, f, indent=2)

    mp_ctx = multiprocessing.get_context("spawn")
    with ProcessPoolExecutor(max_workers=12, mp_context=mp_ctx) as pool:
        # ==================== EXP 1B: IR-SECTOR COLLAR POLYAKOV & 2x2 RELAXATION UNDER UNPINNED T_HB ====================
        t1b = time.time()
        print("=" * 115, flush=True)
        print("EXP 1B: `#340` IR-SECTOR COLLAR POLYAKOV & 2x2 RELAXATION (L = 4, 6, 8; 2n = 8) UNDER EXACT SAME T_HB!", flush=True)
        print("=" * 115, flush=True)
        exp1b = {"runs": {}}
        for Ls, n_steps in [(4, 500), (6, 400), (8, 300)]:
            lk = f"Nt8_L{Ls}"
            exp1b["runs"][lk] = {}
            for bi, bv in enumerate([1.50, 2.00, 2.50, 3.00]):
                bk = f"b_{bv:.2f}"
                exp1b["runs"][lk][bk] = {}
                for grp, gn in [(0, "SU2"), (1, "U1"), (2, "O2")]:
                    nth = 35 if grp < 2 else 50
                    jobs = [(8, Ls, grp, bv, nth, n_steps, 821800 + Ls*500 + bi*60 + grp*15 + c) for c in range(12)]
                    outs = list(pool.map(worker_exp1b_ir, jobs))
                    rp = np.array([o[0] for o in outs]); rw = np.array([o[3] for o in outs])
                    def _tau(arr):
                        rm = np.mean(arr, axis=0); rse = np.std(arr, axis=0, ddof=1) / math.sqrt(12)
                        W = arr.shape[1] - 1
                        for s in range(1, arr.shape[1]):
                            if rm[s] <= max(0.0, 1.2 * rse[s]): W = s - 1; break
                        taus = 0.5 + np.sum(arr[:, 1:W+1], axis=1)
                        tm = float(np.mean(taus)); tse = float(np.std(taus, ddof=1)/math.sqrt(12))
                        return {"tau_int": [tm, tse], "lam_inv": [1.0/tm, tse/(tm*tm)], "rho_1_4_10_20": [float(rm[1]), float(rm[4]), float(rm[10]), float(rm[20])]}
                    tp = _tau(rp); tw = _tau(rw)
                    exp1b["runs"][lk][bk][gn] = {
                        "poly_col": tp, "w22_col": tw,
                        "mean_poly": float(np.mean([o[2] for o in outs])),
                        "var_poly":  float(np.mean([o[1] for o in outs])),
                    }
                    print(f"  [EXP1B {lk} {bk} {gn:3s}] PolyCol: rho(1/4/10/20)=({tp['rho_1_4_10_20'][0]:.3f}/{tp['rho_1_4_10_20'][1]:.3f}/{tp['rho_1_4_10_20'][2]:.3f}/{tp['rho_1_4_10_20'][3]:.3f}) "
                          f"tau={tp['tau_int'][0]:5.2f}({tp['tau_int'][1]:.2f}) lam={tp['lam_inv'][0]:.3f} | "
                          f"W22Col: tau={tw['tau_int'][0]:4.2f} lam={tw['lam_inv'][0]:.3f}", flush=True)
        exp1b["elapsed_s"] = round(time.time() - t1b, 1)
        results["exp1b_340_ir_collar_relax"] = exp1b
        save_json()
        print(f"  [EXP 1B COMPLETE in {exp1b['elapsed_s']:.1f}s]\n", flush=True)

        # ==================== EXP 2A: `#341` LINE 53 EXACT CONDITIONAL VARIANCE v_ij ====================
        t2a = time.time()
        print("=" * 115, flush=True)
        print("EXP 2A: `#341` LINE 53 EXACT SINGLE-LINK CONDITIONAL VARIANCE v_ij vs DETERMINISTIC C_ij <= 2b (8^4)", flush=True)
        print("=" * 115, flush=True)
        exp2a = {"L": 8, "runs": {}}
        for bi, bv in enumerate([1.02, 1.425, 2.00, 2.50, 3.00]):
            bk = f"b_{bv:.3f}"
            exp2a["runs"][bk] = {"b": bv, "C_det_edge": 2.0 * bv, "M_det_rowsum": 36.0 * bv}
            for grp, gn in [(0, "SU2"), (1, "U1"), (2, "O2")]:
                nth = 30 if grp < 2 else 45
                jobs = [(8, grp, bv, nth, 3, 5, 822000 + bi*100 + grp*20 + c) for c in range(12)]
                outs = np.array(list(pool.map(worker_exp2a, jobs)))
                # Average mean stats across 12 chains, take overall max for max stats!
                m_v    = float(np.mean(outs[:, 0]))
                p95_v  = float(np.mean(outs[:, 1]))
                p99_v  = float(np.mean(outs[:, 2]))
                max_v  = float(np.max(outs[:, 3]))
                m_2sv  = float(np.mean(outs[:, 4]))
                p99_2sv = 2.0 * math.sqrt(p99_v)
                max_2sv = 2.0 * math.sqrt(max_v)
                m_R    = float(np.mean(outs[:, 7]))
                min_R  = float(np.min(outs[:, 8]))
                m_rsum = float(np.mean(outs[:, 9]))
                max_rsum = float(np.max(outs[:, 10]))
                m_P    = float(np.mean(outs[:, 11]))
                boost_typ = (36.0 * bv / m_rsum) ** 2
                boost_max = (36.0 * bv / max_rsum) ** 2
                exp2a["runs"][bk][gn] = {
                    "mean_P": m_P, "mean_R": m_R, "min_R": min_R,
                    "mean_v_ij": m_v, "p95_v_ij": p95_v, "p99_v_ij": p99_v, "max_v_ij": max_v,
                    "mean_v_over_b": m_v / bv,
                    "mean_2sqrtv": m_2sv, "p99_2sqrtv": p99_2sv, "max_2sqrtv": max_2sv,
                    "M_cond_mean_rowsum": m_rsum, "M_cond_max_rowsum": max_rsum,
                    "M_det_over_M_cond_sq_typ": boost_typ, "M_det_over_M_cond_sq_max": boost_max,
                }
                print(f"  [EXP2A {bk} {gn:3s}] P={m_P:.4f} <R>={m_R:.3f} (min={min_R:.3f}) | "
                      f"v_ij(mean/p99/max)=({m_v:.4f}/{p99_v:.4f}/{max_v:.4f}) [v/b={m_v/bv:.3f}] | "
                      f"M_cond(typ/max)=({m_rsum:.2f}/{max_rsum:.2f}) vs M_det={36*bv:.1f} -> rate_boost(typ/max)=({boost_typ:.1f}x/{boost_max:.1f}x)", flush=True)
        exp2a["elapsed_s"] = round(time.time() - t2a, 1)

        # ==================== EXP 2B: `#341 §2` ORDERED DISTANCE-TO-SIGMA HEAT-BATH SWEEPS ====================
        t2b = time.time()
        print("\n" + "=" * 115, flush=True)
        print("EXP 2B: `#341 §2` ORDERED DISTANCE-TO-SIGMA HEAT-BATH SWEEPS S^k f_0 ON 12 x 6^3 (s = 6, k = 0..8)", flush=True)
        print("=" * 115, flush=True)
        Nt2, Ls2, Kmax2 = 12, 6, 8
        exp2b = {"Nt": Nt2, "Ls": Ls2, "s_collar": Nt2 // 2, "K_max": Kmax2, "runs": {}}
        for bi, bv in enumerate([1.02, 1.425, 2.00, 2.50, 3.00]):
            bk = f"b_{bv:.3f}"
            exp2b["runs"][bk] = {"b": bv}
            for grp, gn in [(0, "SU2"), (1, "U1"), (2, "O2")]:
                nth = 30 if grp < 2 else 45
                jobs = [(Nt2, Ls2, grp, bv, nth, 12, Kmax2, 822500 + bi*100 + grp*20 + c) for c in range(12)]
                outs = list(pool.map(worker_exp2b, jobs))
                seqs = np.array([o[0] for o in outs]) # (12, K+1, 6)
                eqs  = np.array([o[1] for o in outs]) # (12, 6)

                dP_cut = eqs[:, None, 0] - seqs[:, :, 0]
                dE_vol = 6.0 * Nt2 * bv * (eqs[:, None, 1] - seqs[:, :, 1])
                dW21   = eqs[:, None, 2] - seqs[:, :, 2]
                # Collar-to-collar covariance (using LOO mean across 12 chains for unbiased Cov(O0, On)!)
                cov_col = np.zeros((12, Kmax2 + 1))
                for k in range(Kmax2 + 1):
                    m0 = seqs[:, k, 3]; mn = seqs[:, k, 4]
                    for c in range(12):
                        m0_l = (np.sum(m0) - m0[c]) / 11.0
                        mn_l = (np.sum(mn) - mn[c]) / 11.0
                        cov_col[c, k] = (Ls2**3) * (seqs[c, k, 5] - 0.5*(m0[c]*mn_l + mn[c]*m0_l))
                cov_eq = np.zeros(12)
                for c in range(12):
                    m0_l = (np.sum(eqs[:, 3]) - eqs[c, 3]) / 11.0
                    mn_l = (np.sum(eqs[:, 4]) - eqs[c, 4]) / 11.0
                    cov_eq[c] = (Ls2**3) * (eqs[c, 5] - 0.5*(eqs[c, 3]*mn_l + eqs[c, 4]*m0_l))

                def ms_list(arr):
                    return [[float(np.mean(arr[:, k])), float(np.std(arr[:, k], ddof=1) / math.sqrt(12))] for k in range(Kmax2 + 1)]
                dPc_ms = ms_list(dP_cut); dEv_ms = ms_list(dE_vol); dW_ms = ms_list(dW21); cc_ms = ms_list(cov_col)
                # Effective single-sweep contraction ratio k=1->2 on dP_cut and k=1->4 on dE_vol!
                kap_cut12 = dPc_ms[2][0] / max(1e-8, dPc_ms[1][0]) if dPc_ms[1][0] > 1e-4 else 0.0
                kap_E14   = (max(1e-8, dEv_ms[4][0]) / max(1e-8, dEv_ms[1][0])) ** (1.0 / 3.0) if (dEv_ms[1][0] > 1e-3 and dEv_ms[4][0] > 1e-4) else 0.0

                exp2b["runs"][bk][gn] = {
                    "P_eq": float(np.mean(eqs[:, 1])), "W21_eq": float(np.mean(eqs[:, 2])),
                    "dP_cut_k": dPc_ms, "dE_vol_k": dEv_ms, "dW21_cut_k": dW_ms,
                    "cov_col_k": cc_ms,
                    "cov_col_eq": [float(np.mean(cov_eq)), float(np.std(cov_eq, ddof=1) / math.sqrt(12))],
                    "kappa_cut_1to2": kap_cut12, "kappa_E_1to4": kap_E14,
                }
                print(f"  [EXP2B {bk} {gn:3s}] dP_cut(k=0/1/2/4/8)=({dPc_ms[0][0]:.4f}/{dPc_ms[1][0]:.4f}/{dPc_ms[2][0]:.4f}/{dPc_ms[4][0]:.4f}/{dPc_ms[8][0]:.4f}) | "
                      f"dE/L^3(0/1/2/4/8)=({dEv_ms[0][0]:.2f}/{dEv_ms[1][0]:.3f}/{dEv_ms[2][0]:.3f}/{dEv_ms[4][0]:.3f}/{dEv_ms[8][0]:.3f}) | "
                      f"kap(cut12/E14)=({kap_cut12:.3f}/{kap_E14:.3f})", flush=True)
        exp2b["elapsed_s"] = round(time.time() - t2b, 1)
        results["exp2_341_heat_bath"] = {"exp2a_cond_var": exp2a, "exp2b_ordered_sweeps": exp2b}
        results["EXP2_COMPLETE"] = True
        save_json()
        print(f"  [EXP 2 COMPLETE in {time.time()-t2a:.1f}s]", flush=True)

        # ==================== EXP 3: `#342` ALTERNATING-SLAB R = P_E P_O P_E & HANKEL L_m ====================
        t3 = time.time()
        print("\n" + "=" * 115, flush=True)
        print("EXP 3: `#342 WILSON_ONE_SIDED_RETURN` ALTERNATING-SLAB R = P_E P_O P_E & EXACT HANKEL CHRISTOFFEL L_m(omega)", flush=True)
        print("  (ZERO EFFECTIVE ACTION! Translation-averaged `loc1x1`, `sum1x1`, & `sum2x2` supported strictly in Block 0!)", flush=True)
        print("=" * 115, flush=True)
        exp3 = {"max_lag": 6, "runs": {}}
        slab_geoms = [
            ("Nt8_L4_ell1",  8,  4, 1, 8,  450, [1.50, 2.00, 2.50, 3.00]),
            ("Nt12_L4_ell1", 12, 4, 1, 8,  400, [2.00, 2.50, 3.00]),
            ("Nt16_L4_ell2", 16, 4, 2, 12, 350, [1.50, 2.00, 2.50, 3.00]),
            ("Nt8_L6_ell1",  8,  6, 1, 8,  300, [1.50, 2.00, 2.50, 3.00]),
            ("Nt16_L6_ell2", 16, 6, 2, 12, 240, [2.00, 2.50, 3.00]),
        ]
        for gname, Nt, Ls, ell, n_slab, n_steps, b_list in slab_geoms:
            exp3["runs"][gname] = {"Nt": Nt, "Ls": Ls, "ell": ell, "two_d": Nt // ell, "n_slab": n_slab, "n_steps": n_steps, "betas": {}}
            n_loc = float(3 * (Ls ** 3))
            for bi, bv in enumerate(b_list):
                bk = f"b_{bv:.2f}"
                exp3["runs"][gname]["betas"][bk] = {}
                for grp, gn in [(0, "SU2"), (1, "U1"), (2, "O2")]:
                    nth = 30 if grp < 2 else 45
                    jobs = [(Nt, Ls, ell, grp, bv, nth, n_steps, n_slab, 6, 823000 + Nt*900 + Ls*170 + ell*40 + bi*25 + grp*7 + c) for c in range(12)]
                    outs = list(pool.map(worker_exp3_chain, jobs))
                    pl  = np.array([o[0] for o in outs])
                    ps1 = np.array([o[1] for o in outs])
                    ps2 = np.array([o[2] for o in outs])
                    psp = np.array([o[3] for o in outs])
                    ms  = np.array([o[4] for o in outs]) # (12, 5): [m_loc, m1, m2, mean_P, m_poly]
                    n_pol = float(3 * (Ls ** 2))

                    rec = {"mean_P": float(np.mean(ms[:, 3]))}
                    for tag, c_arr, m_col, inv_sc in [
                        ("loc1x1", pl,  ms[:, 0], 1.0),
                        ("sum1x1", ps1, ms[:, 1], 1.0 / n_loc),
                        ("sum2x2", ps2, ms[:, 2], 1.0 / n_loc),
                        ("polySp", psp, ms[:, 4], 1.0 / n_pol),
                    ]:
                        hm, hse, hn, hnse, ch = loo_centered_moments(c_arr, m_col, inv_sc)
                        rec[tag] = {
                            "h0": [float(hm[0]), float(hse[0])],
                            "h_norm": [float(x) for x in hn],
                            "h_norm_se": [float(x) for x in hnse],
                            "christoffel": ch,
                        }
                    exp3["runs"][gname]["betas"][bk][gn] = rec
                    s1_c = rec["sum1x1"]["christoffel"]; s2_c = rec["sum2x2"]["christoffel"]; sp_c = rec["polySp"]["christoffel"]
                    print(f"  [EXP3 {gname:12s} {bk} {gn:3s}] "
                          f"sum1x1: h1={rec['sum1x1']['h_norm'][1]:+.3f} L1/L2/L3=({s1_c['L1']:.4f}/{s1_c['L2']:.4f}/{s1_c['L3']:.4f}) | "
                          f"sum2x2: h1={rec['sum2x2']['h_norm'][1]:+.3f} L2={s2_c['L2']:.4f} | "
                          f"polySp: h1/h2=({rec['polySp']['h_norm'][1]:+.3f}/{rec['polySp']['h_norm'][2]:+.3f}) L1/L2/L3=({sp_c['L1']:.4f}/{sp_c['L2']:.4f}/{sp_c['L3']:.4f}) c1={sp_c['c1_sqrt_h1']:.3f}", flush=True)
            results["exp3_342_alternating_slabs"] = exp3
            save_json()
        exp3["elapsed_s"] = round(time.time() - t3, 1)
        results["exp3_342_alternating_slabs"] = exp3
        results["EXP3_COMPLETE"] = True
        save_json()
        print(f"  [EXP 3 COMPLETE in {time.time()-t3:.1f}s]", flush=True)

    print(f"\n[WAVE 82 EXP 2 + EXP 3 COMPLETE in {time.time()-t0:.1f}s]", flush=True)


if __name__ == "__main__":
    main()
