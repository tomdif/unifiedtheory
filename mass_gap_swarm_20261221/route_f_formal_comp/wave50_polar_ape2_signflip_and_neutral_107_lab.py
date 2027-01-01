#!/usr/bin/env python3
"""
wave50_polar_ape2_signflip_and_neutral_107_lab.py

Wave 50 Part 2 — Two High-Leverage 12-Core Pillar-4 Empirical Labs
(EMPIRICAL DIAGNOSTIC, spawn multiprocessing + patched sample_von_mises(r < 0.05)):

  - Mandatory Pre-Production Self-Tests:
      ST1 (Exp A): FD F-gradient & coarse score verification across SU(2), U(1), AND
                   mixed-parity TRUE O(2), exact Landau-gauge score covariance (< 1e-13),
                   and tiny-r sample_vonmises(1e-10, 1e-14, 0.01) stability.
      ST2 (Exp B): Exact action consistency of ALL 5 cluster moves & random local staples
                   across SU(2), U(1), and TRUE O(2) (< 1e-11), zero-action Moves 2 & 3
                   exact (< 1e-13), and live held-out #107 Eq. (1) check (< 1e-13) on
                   BOTH ordinary AND neutral mu_s^{(0)} measures!

  - Exp A: Direct 4^4 -> 2^4 Test of Route B Wave 27 Thm W27-1A/B (polar_ape2(1/4)
      Stiffness Sign-Flip at alpha in {2.5, 20.0, 50.0}, b in {4.0, 8.0, 16.0}):
      * Exp A1 (Full Unconstrained Nishimori Equilibrium mu_c, 250 HB + 2 OR):
          SU(2) (n_V=10, n_c=6), U(1) (n_V=6, n_c=6), TRUE O(2) (n_V=6, n_c=6).
          Measures Landau-gauge M_12 trace average, M_12 top-eigenvalue CV, M_4 Cartan
          toron trace, full 144D C_gk_cv, AND 100% gauge-invariant R(poly_k0), R(plaq_kmin),
          R(poly_kmin), R_iso_avg!
      * Exp A2 (Perturbative Trivial-Toron P_mu ~ I Thermal Basin, 30 local HB sweeps,
          exact setup of Thm W27-1B where all 12 M_12 singular values ~ 0.96-0.99):
          SU(2) (n_V=10, n_c=6) at alpha in {2.5, 20.0, 50.0}, b in {8.0, 16.0}.
          Directly tests Thm W27-1B's exact predictions:
            - M_12 top eigenvalue plunge 8x-19x: +8.92/b -> +1.09/b -> +0.47/b
            - M_12 trace average sign-flip strictly < 4.000: +0.134/b -> -0.688/b -> -0.704/b!

  - Exp B: Direct 4D Test of Wave 85 Thm E85-1 (Zero-Sign-Problem Neutral #107 + #130
      Center-Flip Fusion mu_s^{(0)}) vs Ordinary #107 (mu_s^{ord}) on 10x4^3 (L=5, h=2)
      at b in {2.30 (crossover), 3.00 (small-box electric-winding regime)},
      s in {0.000, 0.114, 0.234, 0.410, 0.650, 1.000}, across SU(2), U(1), and TRUE O(2):
      72 points x 12 chains = 864 chains (n_meas=300, M_REP=6, K_MAX=3, tau=0.75).
      Measures int_0^1 4 C_s^{(0)} ds vs int_0^1 4 C_s^{ord} ds, R=1 Krylov residuals
      (Real_M6, Tele, Kryl_unb), neutral #107 Eq. (1) exact to < 1e-13, spatial Polyakov
      alignment P_align(V_0, V_1), and relative twist fraction Pr(a_0 xor a_1 != 0)!

Strictly confined to /Users/thomasdifiore/unifiedtheory/mass_gap_swarm_20261221/route_f_formal_comp/.
Run with:
  OPENBLAS_NUM_THREADS=1 OMP_NUM_THREADS=1 MKL_NUM_THREADS=1 VECLIB_MAXIMUM_THREADS=1 \
    python3 -u wave50_polar_ape2_signflip_and_neutral_107_lab.py
"""

import ctypes
import json
import math
import multiprocessing as mp
import os
import sys
import time
from concurrent.futures import ProcessPoolExecutor
import numpy as np

os.environ.setdefault("OPENBLAS_NUM_THREADS", "1")
os.environ.setdefault("OMP_NUM_THREADS", "1")
os.environ.setdefault("MKL_NUM_THREADS", "1")
os.environ.setdefault("VECLIB_MAXIMUM_THREADS", "1")

BASE_DIR = "/Users/thomasdifiore/unifiedtheory/mass_gap_swarm_20261221/route_f_formal_comp"
sys.path.insert(0, BASE_DIR)
import wave40_sphaleron_and_score_lab as w40
from wave47_midpoint_and_rayleigh_lab import (
    build_coarse_eigenmode_grads,
    fft_autocorr,
    integrate_acf_w45,
    jackknife_ratio,
    mean_se,
    zero_bias_loo_gk,
)

SO_APE = os.path.join(BASE_DIR, "_wave50_ape2_signflip_kernel.so")
SO_NEU = os.path.join(BASE_DIR, "_wave50_neutral_107_kernel.so")
OUT_JSON = os.path.join(BASE_DIR, "wave50_polar_ape2_signflip_and_neutral_107_results.json")

N_WORKERS = 12
c_dbl_p = ctypes.POINTER(ctypes.c_double)

# Worker-local cached ctypes handles (for clean spawn workers!)
_LIB_APE = None
_LIB_NEU = None


def _get_lib_ape():
    global _LIB_APE
    if _LIB_APE is None:
        lib = ctypes.CDLL(SO_APE)
        lib.wave50_ape2_selftest.argtypes = [c_dbl_p]
        lib.wave50_ape2_run_chain.argtypes = [
            ctypes.c_int, ctypes.c_int, ctypes.c_int,
            ctypes.c_double, ctypes.c_double,
            ctypes.c_double, ctypes.c_int, ctypes.c_int, ctypes.c_int,
            ctypes.c_uint64, ctypes.c_uint64,
            c_dbl_p, c_dbl_p, c_dbl_p,
        ]
        _LIB_APE = lib
    return _LIB_APE


def _get_lib_neu():
    global _LIB_NEU
    if _LIB_NEU is None:
        lib = ctypes.CDLL(SO_NEU)
        lib.wave50_neutral_selftest.argtypes = [c_dbl_p]
        lib.wave50_neutral_run_chain.argtypes = [
            ctypes.c_int, ctypes.c_int,
            ctypes.c_double, ctypes.c_double,
            ctypes.c_int, ctypes.c_int, ctypes.c_int,
            ctypes.c_double, ctypes.c_uint64,
            c_dbl_p, c_dbl_p, c_dbl_p,
        ]
        _LIB_NEU = lib
    return _LIB_NEU


# =============================================================================
# Pre-Production Self-Tests (ST1 + ST2)
# =============================================================================
def run_selftests():
    print("=" * 92, flush=True)
    print("PRE-PRODUCTION SELF-TESTS (ST1 Exp A + ST2 Exp B)", flush=True)
    print("=" * 92, flush=True)

    la = _get_lib_ape()
    o1 = np.zeros(10, dtype=np.float64)
    la.wave50_ape2_selftest(o1.ctypes.data_as(c_dbl_p))
    assert np.all(o1[0:6] < 1e-7), f"ST1 FD grad/score failed: {o1[0:6]}"
    assert np.all(o1[6:9] < 1e-13), f"ST1 LG covariance failed: {o1[6:9]}"
    assert o1[9] == 0.0, f"ST1 sample_vonmises failed: {o1[9]}"
    print(f"  [ST1 Exp A] PASS | FD F-grad={o1[0:3].max():.2e} | FD score={o1[3:6].max():.2e} | "
          f"LG cov={o1[6:9].max():.2e} | vm_bad={o1[9]:.0f}", flush=True)

    ln = _get_lib_neu()
    o2 = np.zeros(4, dtype=np.float64)
    ln.wave50_neutral_selftest(o2.ctypes.data_as(c_dbl_p))
    assert np.all(o2[0:3] < 1e-11), f"ST2 neutral cluster dS failed: {o2[0:3]}"
    assert o2[3] < 1e-13, f"ST2 zero-action moves failed: {o2[3]}"
    print(f"  [ST2 Exp B] PASS | Cluster+staple dS max err={o2[0:3].max():.2e} | "
          f"Zero-action Move2/3 err={o2[3]:.2e}\n", flush=True)

    return {
        "ST1_exp_a_fd_Fgrad_max": [float(x) for x in o1[0:3]],
        "ST1_exp_a_fd_score_max": [float(x) for x in o1[3:6]],
        "ST1_exp_a_lg_cov_max": [float(x) for x in o1[6:9]],
        "ST1_exp_a_vonmises_tiny_bad": int(o1[9]),
        "ST2_exp_b_cluster_staple_dS_max": [float(x) for x in o2[0:3]],
        "ST2_exp_b_zero_action_mv_max": float(o2[3]),
        "all_passed": True,
    }


# =============================================================================
# EXP A: Route B Wave 27 polar_ape2(1/4) Sign-Flip Lab (4^4 -> 2^4)
# =============================================================================
def _worker_exp_a_one_V(args):
    """Runs all n_c parallel MALA chains AND full Landau-gauge M_12 + GI analysis for ONE V_therm."""
    grp, coarse_mode, pin_mode, b, kappa, h, n_burn, spm, n_meas, n_c, cseed, ch_base = args
    lib = _get_lib_ape()
    sdim = 192 if grp == 0 else 64
    vlen = 256 if grp == 0 else 64
    dt = spm * h
    max_lag = min(n_meas // 3, 350)
    k2 = kappa * kappa

    V_lg = np.empty(vlen, dtype=np.float64)
    score_list = []
    accs, p_cs, lgs, n_rfs, n_rcs, n_rfib = [], [], [], [], [], []
    for c in range(n_c):
        Vo = np.empty(vlen, dtype=np.float64)
        sco = np.empty((n_meas, sdim), dtype=np.float64)
        meta = np.empty(8, dtype=np.float64)
        lib.wave50_ape2_run_chain(
            grp, coarse_mode, pin_mode, float(b), float(kappa),
            float(h), n_burn, spm, n_meas, int(cseed), int(ch_base + c * 19),
            Vo.ctypes.data_as(c_dbl_p),
            sco.ctypes.data_as(c_dbl_p),
            meta.ctypes.data_as(c_dbl_p),
        )
        if c == 0:
            V_lg[:] = Vo
        score_list.append(sco)
        accs.append(float(meta[0]))
        p_cs.append(float(meta[2]))
        lgs.append(float(meta[4]))
        n_rfs.append(int(round(meta[5])))
        n_rcs.append(int(round(meta[6])))
        n_rfib.append(int(round(meta[7])))

    g_ab = 0 if grp == 0 else 1

    # 1. Exact 100% gauge-invariant coarse eigenmodes (evaluated on V_lg; identical to raw V!)
    em = build_coarse_eigenmode_grads(g_ab, V_lg)
    mode_out = {}
    for mname in ["plaq_kmin", "poly_kmin", "plaq_k0", "poly_k0"]:
        _, grads = em[mname]
        denom = float(np.sum(grads ** 2))
        projs = [sc @ grads for sc in score_list]
        _, I_sum, _ = zero_bias_loo_gk(projs, dt, max_lag)
        Q_val = float(k2 * I_sum)
        mode_out[mname] = {"Q": Q_val, "D": denom, "R_pt": Q_val / max(denom, 1e-18)}

    # 2. Horizontal space Q_H(V_lg) & Landau-gauge k=0 toron subspace M_12 (SU2) / M_4 (U1, O2)
    Q_H, _ = w40.build_coarse_horiz_basis(g_ab, V_lg)
    d_H = Q_H.shape[1]
    S_H = [sc @ Q_H for sc in score_list]

    # Exact trace-averaged horizontal R_iso_avg
    _, I_tr, _ = zero_bias_loo_gk(S_H, dt, max_lag)
    R_iso = float(k2 * I_tr / d_H)

    # Exact SVD of M_tor = Q_H(V_lg)^T @ B_tor -> ordered by singular value (descending!)
    B_tor = w40.build_k0_toron_basis(g_ab)
    M_tor = Q_H.T @ B_tor
    U_s, svals, _ = np.linalg.svd(M_tor, full_matrices=False)
    keep = svals > 1e-6
    Q_tor = U_s[:, keep]
    n_tor = int(Q_tor.shape[1])
    projs_tor = [s @ Q_tor for s in S_H]

    # 2a. M_12 (or M_4) trace average
    _, I_tor, _ = zero_bias_loo_gk(projs_tor, dt, max_lag)
    M12_tr = float(k2 * I_tor / max(n_tor, 1))

    # 2b. Top-4 highest-sv Cartan torons (always 4D: equals M_4 on U1/O2, Cartan sector on SU2!)
    n_c4 = min(4, n_tor)
    projs_c4 = [p[:, :n_c4] for p in projs_tor]
    _, I_c4, _ = zero_bias_loo_gk(projs_c4, dt, max_lag)
    M4_cartan = float(k2 * I_c4 / max(n_c4, 1))

    # 2c. M_12 (or M_4) top eigenvalue via exact zero-bias cross-chain LOO CV!
    K_w = 25
    mu_tor = np.mean([p.mean(axis=0) for p in projs_tor], axis=0)
    G_tor = np.empty((n_c, n_tor, n_tor), dtype=np.float64)
    for c in range(n_c):
        xc = projs_tor[c] - mu_tor[None, :]
        mat = 0.5 * (xc.T @ xc) / n_meas
        for lag in range(1, K_w + 1):
            w = 1.0 - lag / (K_w + 1.0)
            Cl = (xc[:-lag].T @ xc[lag:]) / (n_meas - lag)
            mat += w * 0.5 * (Cl + Cl.T)
        G_tor[c] = dt * mat
    G_tor_tot = G_tor.sum(axis=0)
    cm_tor = np.array([p.mean(axis=0) for p in projs_tor])
    acfs_top = np.empty((n_c, max_lag + 1), dtype=np.float64)
    for c in range(n_c):
        G_tr = (G_tor_tot - G_tor[c]) / (n_c - 1.0)
        G_tr = 0.5 * (G_tr + G_tr.T)
        _, ev = np.linalg.eigh(G_tr)
        v_top = ev[:, -1]
        trm = np.delete(cm_tor, c, axis=0) @ v_top
        acfs_top[c] = fft_autocorr(projs_tor[c] @ v_top, float(trm.mean()), max_lag) - float(trm.var(ddof=1)) / (n_c - 1.0)
    _, I_top, _ = integrate_acf_w45(acfs_top.mean(axis=0), dt)
    M12_top = float(k2 * I_top)

    # 2d. Full 144D (or 49D) worst-case C_gk_cv (exact Wave 45/47 protocol!)
    mu_all = np.mean([s.mean(axis=0) for s in S_H], axis=0)
    G_w = np.empty((n_c, d_H, d_H), dtype=np.float64)
    for c in range(n_c):
        xc = S_H[c] - mu_all[None, :]
        mat = 0.5 * (xc.T @ xc) / n_meas
        for lag in range(1, K_w + 1):
            w = 1.0 - lag / (K_w + 1.0)
            Cl = (xc[:-lag].T @ xc[lag:]) / (n_meas - lag)
            mat += w * 0.5 * (Cl + Cl.T)
        G_w[c] = dt * mat
    G_tot = G_w.sum(axis=0)
    cm_H = np.array([s.mean(axis=0) for s in S_H])
    acfs_gk = np.empty((n_c, max_lag + 1), dtype=np.float64)
    for c in range(n_c):
        G_tr = (G_tot - G_w[c]) / (n_c - 1.0)
        G_tr = 0.5 * (G_tr + G_tr.T)
        _, ev = np.linalg.eigh(G_tr)
        v_gk = ev[:, -1]
        trm = np.delete(cm_H, c, axis=0) @ v_gk
        acfs_gk[c] = fft_autocorr(S_H[c] @ v_gk, float(trm.mean()), max_lag) - float(trm.var(ddof=1)) / (n_c - 1.0)
    _, I_gk, _ = integrate_acf_w45(acfs_gk.mean(axis=0), dt)
    C_gk_cv = float(k2 * I_gk)

    return {
        "modes": mode_out,
        "R_iso": R_iso,
        "M12_tr": M12_tr,
        "M4_cartan": M4_cartan,
        "M12_top": M12_top,
        "C_gk_cv": C_gk_cv,
        "min_acc": float(min(accs)),
        "mean_P_coarse": float(np.mean(p_cs)),
        "lg_tr": float(lgs[0]),
        "sv_min": float(svals.min()),
        "sv_max": float(svals.max()),
        "n_ref_fine": int(n_rfs[0]),
        "n_ref_coarse": int(n_rcs[0]),
        "n_ref_fiber_acc": int(sum(n_rfib)),
    }


def _fit_1overb_slope(bs, vals, ses):
    """Weighted least-squares fit of val(b) = 4.0 + slope / b (returns slope, se, c1=-slope)."""
    x = np.array([1.0 / b for b in bs], dtype=np.float64)
    y = np.array(vals, dtype=np.float64) - 4.0
    w = 1.0 / np.maximum(np.array(ses, dtype=np.float64) ** 2, 1e-12)
    denom = float(np.sum(w * x * x))
    slope = float(np.sum(w * x * y) / denom)
    se = float(1.0 / math.sqrt(denom))
    return {"slope_over_b": slope, "se": se, "c1_below4": -slope, "z_from_zero": slope / max(se, 1e-12)}


def run_exp_a(pool):
    print("=" * 92, flush=True)
    print("EXP A: ROUTE B WAVE 27 polar_ape2(1/4) SIGN-FLIP LAB (4^4 -> 2^4, alpha = 2.5, 20, 50)", flush=True)
    print("=" * 92, flush=True)
    t0 = time.time()

    # Schedule: Exp A1 (full equilibrium coarse_mode=2) + Exp A2 (perturbative P~I basin coarse_mode=3)
    specs = []
    # Exp A1: Full unconstrained Nishimori equilibrium mu_c (n_V = 12 fills all 12 cores!)
    for grp, gname, n_V in [(0, "SU(2)", 12), (1, "U(1)", 12), (2, "TRUE_O(2)", 12)]:
        for alpha in [2.5, 20.0, 50.0]:
            for b in [4.0, 8.0, 16.0]:
                specs.append(("A1_FULL_EQ", 2, grp, gname, alpha, b, n_V))
    # Exp A2: Perturbative P_mu ~ I thermal basin (exact Thm W27-1B regime!)
    for alpha in [2.5, 20.0, 50.0]:
        for b in [8.0, 16.0]:
            specs.append(("A2_PERT_PI", 3, 0, "SU(2)", alpha, b, 12))

    n_c = 6
    n_meas = 1000
    n_burn = 250
    rows = []
    global_min_acc = 1.0

    for idx, (ens, cmode, grp, gname, alpha, b, n_V) in enumerate(specs):
        tp = time.time()
        kappa = alpha * b
        scale = 2.30 / b
        h_base = 0.00040 if grp == 0 else 0.00060
        # Calibrated for acc ~ 0.990 across alpha=2.5, 20, 50 (zero bias: MALA is exact MH!)
        stiff = 1.0 + (0.044 if grp == 0 else 0.038) * (alpha - 2.5)
        h = h_base * scale / stiff
        dt_target = 0.020 * scale
        spm = max(1, int(round(dt_target / h)))
        dt = spm * h

        tasks = [
            (grp, cmode, 0, b, kappa, h, n_burn, spm, n_meas, n_c,
             50100000 + idx * 1000 + iv * 41,
             50200000 + idx * 10000 + iv * 200)
            for iv in range(n_V)
        ]
        v_res = list(pool.map(_worker_exp_a_one_V, tasks))

        min_acc = float(min(vr["min_acc"] for vr in v_res))
        global_min_acc = min(global_min_acc, min_acc)

        mode_sum = {}
        for mname in ["plaq_kmin", "poly_kmin", "plaq_k0", "poly_k0"]:
            Qs = np.array([vr["modes"][mname]["Q"] for vr in v_res])
            Ds = np.array([vr["modes"][mname]["D"] for vr in v_res])
            R_avg, R_avg_se = jackknife_ratio(Qs, Ds)
            R_pt, R_pt_se = mean_se([vr["modes"][mname]["R_pt"] for vr in v_res])
            mode_sum[mname] = {
                "R_muc_avg": R_avg, "R_muc_avg_se": R_avg_se,
                "R_pt_mean": R_pt, "R_pt_se": R_pt_se,
            }

        m12_tr, m12_tr_se = mean_se([vr["M12_tr"] for vr in v_res])
        m4_c, m4_c_se     = mean_se([vr["M4_cartan"] for vr in v_res])
        m12_top, m12_top_se = mean_se([vr["M12_top"] for vr in v_res])
        cgk, cgk_se       = mean_se([vr["C_gk_cv"] for vr in v_res])
        riso, riso_se     = mean_se([vr["R_iso"] for vr in v_res])

        row = {
            "ensemble": ens, "coarse_mode": cmode, "group": gname, "grp": grp,
            "alpha": alpha, "b": b, "kappa": kappa,
            "n_V": n_V, "n_c": n_c, "n_meas": n_meas, "h": h, "spm": spm, "dt": dt,
            "min_acc": min_acc,
            "mean_P_coarse": float(np.mean([vr["mean_P_coarse"] for vr in v_res])),
            "mean_lg_tr": float(np.mean([vr["lg_tr"] for vr in v_res])),
            "mean_sv_min": float(np.mean([vr["sv_min"] for vr in v_res])),
            "mean_sv_max": float(np.mean([vr["sv_max"] for vr in v_res])),
            "tot_ref_fine": int(sum(vr["n_ref_fine"] for vr in v_res)),
            "tot_ref_coarse": int(sum(vr["n_ref_coarse"] for vr in v_res)),
            "tot_ref_fiber_acc": int(sum(vr["n_ref_fiber_acc"] for vr in v_res)),
            "M12_tr": m12_tr, "M12_tr_se": m12_tr_se,
            "M4_cartan": m4_c, "M4_cartan_se": m4_c_se,
            "M12_top": m12_top, "M12_top_se": m12_top_se,
            "C_gk_cv": cgk, "C_gk_cv_se": cgk_se,
            "R_iso": riso, "R_iso_se": riso_se,
            "modes": mode_sum,
            "elapsed_s": time.time() - tp,
        }
        rows.append(row)
        pk0 = mode_sum["poly_k0"]
        print(
            f"  [{ens:10s}] {gname:9s} a={alpha:4.1f} b={b:4.1f} ({row['elapsed_s']:4.1f}s acc>={min_acc:.4f} lg={row['mean_lg_tr']:.3f} sv>={row['mean_sv_min']:.2f}) | "
            f"M12_tr={m12_tr:.3f}±{m12_tr_se:.3f} M12_top={m12_top:.3f}±{m12_top_se:.3f} "
            f"Cgk={cgk:.3f}±{cgk_se:.3f} | R(po0)={pk0['R_muc_avg']:.3f}±{pk0['R_muc_avg_se']:.3f}",
            flush=True,
        )

    # Fit 1/b slopes per (ensemble, group, alpha)
    fits = {}
    for ens in ["A1_FULL_EQ", "A2_PERT_PI"]:
        for gname in ["SU(2)", "U(1)", "TRUE_O(2)"]:
            for alpha in [2.5, 20.0, 50.0]:
                sub = [r for r in rows if r["ensemble"] == ens and r["group"] == gname and r["alpha"] == alpha]
                if not sub:
                    continue
                bs_s = [r["b"] for r in sub]
                fits[f"{ens}_{gname}_a{alpha:.1f}"] = {
                    "M12_tr": _fit_1overb_slope(bs_s, [r["M12_tr"] for r in sub], [r["M12_tr_se"] for r in sub]),
                    "M12_top": _fit_1overb_slope(bs_s, [r["M12_top"] for r in sub], [r["M12_top_se"] for r in sub]),
                    "C_gk_cv": _fit_1overb_slope(bs_s, [r["C_gk_cv"] for r in sub], [r["C_gk_cv_se"] for r in sub]),
                    "R_poly_k0": _fit_1overb_slope(
                        bs_s,
                        [r["modes"]["poly_k0"]["R_muc_avg"] for r in sub],
                        [r["modes"]["poly_k0"]["R_muc_avg_se"] for r in sub],
                    ),
                }

    el_a = time.time() - t0
    print(f"\nEXP A COMPLETED in {el_a:.1f}s (global min_acc = {global_min_acc:.4f})!\n", flush=True)
    return {
        "elapsed_s": el_a,
        "global_min_acc": global_min_acc,
        "rows": rows,
        "fits_1overb": fits,
    }


# =============================================================================
# EXP B: Wave 85 Thm E85-1 Zero-Sign-Problem Neutral #107 + #130 Fusion Lab
# =============================================================================
def _worker_exp_b_chain(args):
    grp, is_neutral, b, s_seam, n_burn, n_meas, sweeps_per_meas, tau_step, seed = args
    lib = _get_lib_neu()
    M_REP, K_MAX = 6, 3
    h_out = np.empty((n_meas, 2, M_REP, K_MAX + 1), dtype=np.float64)
    diag_out = np.empty((n_meas, 4), dtype=np.float64)
    meta_out = np.empty(4, dtype=np.float64)
    lib.wave50_neutral_run_chain(
        int(grp), int(is_neutral), float(b), float(s_seam),
        int(n_burn), int(n_meas), int(sweeps_per_meas),
        float(tau_step), int(seed),
        h_out.ctypes.data_as(c_dbl_p),
        diag_out.ctypes.data_as(c_dbl_p),
        meta_out.ctypes.data_as(c_dbl_p),
    )
    return h_out, diag_out, meta_out


def analyze_neutral_point(chain_res):
    """
    Exact leave-one-chain-out unbiased analysis of 4 C_s, R = 1 Krylov trials (K = 1, 2, 3),
    exact #107 Eq. (1) identity check, spatial Polyakov alignment, and relative twist fraction!
    """
    C = len(chain_res)
    M_REP, K_MAX = 6, 3
    hs = [r[0] for r in chain_res]       # (n_meas, 2, M_REP, K_MAX+1)
    diags = [r[1] for r in chain_res]    # (n_meas, 4): H0, H1, P_align, rel_tw
    metas = [r[2] for r in chain_res]

    H0s = [d[:, 0] for d in diags]
    H1s = [d[:, 1] for d in diags]
    mH0 = np.array([float(h.mean()) for h in H0s])
    mH1 = np.array([float(h.mean()) for h in H1s])
    EY_m, EY_se = mean_se(mH0 + mH1)

    c_VarX = np.empty(C)
    c_4Cs = np.empty(C)
    for c in range(C):
        mu_tr = 0.5 * float(np.mean(np.delete(mH0, c)) + np.mean(np.delete(mH1, c)))
        Fc = H0s[c] - mu_tr
        Gc = H1s[c] - mu_tr
        c_VarX[c] = float(np.mean((Fc + Gc) ** 2))
        c_4Cs[c] = 4.0 * float(np.mean(Fc * Gc))
    VarX_m, VarX_se = mean_se(c_VarX)
    Cs4_m, Cs4_se = mean_se(c_4Cs)
    Cs4_fr, Cs4_fr_se = jackknife_ratio(c_4Cs, c_VarX)

    # Exact admissible R=1 Krylov increments: delta[c, arc, m, j] = h_j - h_{j+1} (j=0..K_MAX-1)
    # Exact replica average r_bar[c, arc, j] = mean_m delta_j -> E[r_bar | V_0, V_1] = 0 IDENTICALLY!
    r0_bar = [h[:, 0, :, :-1].mean(axis=1) - h[:, 0, :, 1:].mean(axis=1) for h in hs]  # (n_meas, K_MAX)
    r1_bar = [h[:, 1, :, :-1].mean(axis=1) - h[:, 1, :, 1:].mean(axis=1) for h in hs]

    # Exact unbiased quadratic form for inner-LOO Krylov (removing M_REP finite-replica variance!)
    # For each (c, arc): G_unb[c] = sum_{m != m'} (d_m^T d_{m'}) / (n_meas * M*(M-1))
    d0_all = [h[:, 0, :, :-1] - h[:, 0, :, 1:] for h in hs]  # (n_meas, M_REP, K_MAX)
    d1_all = [h[:, 1, :, :-1] - h[:, 1, :, 1:] for h in hs]

    eq1_worst = 0.0
    kryl_out = {}

    for K in [1, 2, 3]:
        # 1. Exact Telescoping trial t = (1, ..., 1): R_arc = H_arc(0) - mean_m H_arc(K*tau)
        c_Tele = np.empty(C)
        c_Unb = np.empty(C)
        c_RealM6 = np.empty(C)

        # Precompute unbiased cross-replica Gram matrices G_unb_c and rhs v_c
        G_unb_c = np.zeros((C, K, K), dtype=np.float64)
        G_real_c = np.zeros((C, K, K), dtype=np.float64)
        for c in range(C):
            s0 = d0_all[c][:, :, :K].sum(axis=1)  # (n_meas, K)
            s1 = d1_all[c][:, :, :K].sum(axis=1)
            # sum_{m != m'} d_m^T d_{m'} = s^T s - sum_m d_m^T d_m
            sq0 = np.einsum("nmk,nml->kl", d0_all[c][:, :, :K], d0_all[c][:, :, :K])
            sq1 = np.einsum("nmk,nml->kl", d1_all[c][:, :, :K], d1_all[c][:, :, :K])
            nm = float(d0_all[c].shape[0])
            # R = R_0 + R_1 -> cross terms (R_0, R_1) are unbiased already from r0_bar, r1_bar!
            c00_u = (s0.T @ s0 - sq0) / (nm * M_REP * (M_REP - 1.0))
            c11_u = (s1.T @ s1 - sq1) / (nm * M_REP * (M_REP - 1.0))
            c01   = (r0_bar[c][:, :K].T @ r1_bar[c][:, :K]) / nm
            G_unb_c[c] = c00_u + c11_u + c01 + c01.T
            Rtot = r0_bar[c][:, :K] + r1_bar[c][:, :K]
            G_real_c[c] = (Rtot.T @ Rtot) / nm

        for c in range(C):
            mu_tr = 0.5 * float(np.mean(np.delete(mH0, c)) + np.mean(np.delete(mH1, c)))
            Fc = H0s[c] - mu_tr
            Gc = H1s[c] - mu_tr
            Xc = Fc + Gc

            # (a) Exact Telescoping t = 1_K
            t_tele = np.ones(K, dtype=np.float64)
            r0_t = r0_bar[c][:, :K] @ t_tele
            r1_t = r1_bar[c][:, :K] @ t_tele
            lhs_t = float(np.mean((Xc - r0_t - r1_t) ** 2))
            rhs_t = 4.0 * float(np.mean((Fc - r0_t) * (Gc - r1_t))) + float(np.mean(((Fc - r0_t) - (Gc - r1_t)) ** 2))
            err_t = abs(lhs_t - rhs_t) / max(lhs_t, 1e-12)
            if err_t > eq1_worst:
                eq1_worst = err_t
            # Exact unbiased Telescoping residual (subtracting 1/M finite-replica variance!)
            v_rep0 = np.var(hs[c][:, 0, :, K], axis=1, ddof=1).mean() / M_REP
            v_rep1 = np.var(hs[c][:, 1, :, K], axis=1, ddof=1).mean() / M_REP
            c_Tele[c] = lhs_t - float(v_rep0 + v_rep1)

            # (b) Exact Realizable M=6 LOO optimal Krylov (no variance subtraction — strict upper bound!)
            G_tr_r = (G_real_c.sum(axis=0) - G_real_c[c]) / (C - 1.0)
            v_tr = np.zeros(K, dtype=np.float64)
            for j in range(C):
                if j == c:
                    continue
                Xj = (H0s[j] - mu_tr) + (H1s[j] - mu_tr)
                Rj = r0_bar[j][:, :K] + r1_bar[j][:, :K]
                v_tr += (Xj[:, None] * Rj).mean(axis=0)
            v_tr /= (C - 1.0)
            # Ridge toward telescoping 1_K for guaranteed numerical stability
            diag_r = np.maximum(np.diag(G_tr_r), 1e-10)
            t_real = np.linalg.solve(G_tr_r + 1e-4 * np.diag(diag_r), v_tr + 1e-4 * np.diag(diag_r) @ t_tele)
            r0_r = r0_bar[c][:, :K] @ t_real
            r1_r = r1_bar[c][:, :K] @ t_real
            lhs_r = float(np.mean((Xc - r0_r - r1_r) ** 2))
            rhs_r = 4.0 * float(np.mean((Fc - r0_r) * (Gc - r1_r))) + float(np.mean(((Fc - r0_r) - (Gc - r1_r)) ** 2))
            err_r = abs(lhs_r - rhs_r) / max(lhs_r, 1e-12)
            if err_r > eq1_worst:
                eq1_worst = err_r
            c_RealM6[c] = lhs_r

            # (c) Unbiased Krylov with gentle inner-LOO shrinkage toward t_tele (exact Wave 49 fix!)
            G_tr_u = (G_unb_c.sum(axis=0) - G_unb_c[c]) / (C - 1.0)
            G_tr_u = 0.5 * (G_tr_u + G_tr_u.T)
            evals, evecs = np.linalg.eigh(G_tr_u)
            floor = max(1e-6, 1e-3 * float(np.max(evals)))
            G_psd = evecs @ np.diag(np.maximum(evals, floor)) @ evecs.T
            lam_sh = 0.05 * float(np.max(evals))
            t_u = np.linalg.solve(G_psd + lam_sh * np.eye(K), v_tr + lam_sh * t_tele)
            # Evaluate unbiased quadratic form on held-out chain c
            v_c = (Xc[:, None] * (r0_bar[c][:, :K] + r1_bar[c][:, :K])).mean(axis=0)
            c_Unb[c] = c_VarX[c] - 2.0 * float(t_u @ v_c) + float(t_u @ G_unb_c[c] @ t_u)

        tm, tse = mean_se(c_Tele)
        tf, tfse = jackknife_ratio(c_Tele, c_VarX)
        rm, rse = mean_se(c_RealM6)
        rf, rfse = jackknife_ratio(c_RealM6, c_VarX)
        um, use = mean_se(c_Unb)
        uf, ufse = jackknife_ratio(c_Unb, c_VarX)
        kryl_out[f"K={K}"] = {
            "Tele_I": tm, "Tele_I_se": tse, "Tele_frac": tf, "Tele_frac_se": tfse,
            "RealM6_I": rm, "RealM6_I_se": rse, "RealM6_frac": rf, "RealM6_frac_se": rfse,
            "Unb_I": um, "Unb_I_se": use, "Unb_frac": uf, "Unb_frac_se": ufse,
            "chain_Tele": c_Tele.tolist(),
            "chain_RealM6": c_RealM6.tolist(),
            "chain_Unb": c_Unb.tolist(),
        }

    p_al_m, p_al_se = mean_se([float(d[:, 2].mean()) for d in diags])
    tw_m, tw_se = mean_se([float(d[:, 3].mean()) for d in diags])
    cl_acc = float(np.mean([m[0] for m in metas]))
    sp_plq = float(np.mean([m[3] for m in metas]))

    return {
        "EY": EY_m, "EY_se": EY_se,
        "VarX": VarX_m, "VarX_se": VarX_se,
        "four_Cs": Cs4_m, "four_Cs_se": Cs4_se,
        "four_Cs_frac": Cs4_fr, "four_Cs_frac_se": Cs4_fr_se,
        "chain_VarX": c_VarX.tolist(),
        "chain_4Cs": c_4Cs.tolist(),
        "eq1_worst_err": eq1_worst,
        "P_align": p_al_m, "P_align_se": p_al_se,
        "rel_twist_frac": tw_m, "rel_twist_frac_se": tw_se,
        "cluster_acc": cl_acc,
        "seam_plaq": sp_plq,
        "krylov": kryl_out,
    }


def run_exp_b(pool):
    print("=" * 92, flush=True)
    print("EXP B: WAVE 85 Thm E85-1 NEUTRAL #107+#130 CENTER-FLIP FUSION vs ORDINARY #107 (10x4^3)", flush=True)
    print("=" * 92, flush=True)
    t0 = time.time()

    s_grid = [0.000, 0.114, 0.234, 0.410, 0.650, 1.000]
    bs = [2.30, 3.00]
    groups = [(0, "SU(2)"), (1, "U(1)"), (2, "TRUE_O(2)")]
    modes = [(0, "ORD"), (1, "NEUT")]
    n_chains = 12
    n_burn = 60
    n_meas = 280
    spm = 4
    tau_step = 0.75

    rows = []
    summaries = {}
    eq1_global_max = 0.0

    for b in bs:
        for grp, gname in groups:
            for is_neut, mname in modes:
                s_rows = []
                for si, s in enumerate(s_grid):
                    tp = time.time()
                    sbase = 50800000 + int(round(b * 100)) * 10000 + grp * 1000 + is_neut * 200 + si * 25
                    tasks = [
                        (grp, is_neut, b, s, n_burn, n_meas, spm, tau_step, sbase + c)
                        for c in range(n_chains)
                    ]
                    res = list(pool.map(_worker_exp_b_chain, tasks))
                    an = analyze_neutral_point(res)
                    eq1_global_max = max(eq1_global_max, an["eq1_worst_err"])
                    assert an["eq1_worst_err"] < 1e-12, f"Eq 1 err too large: {an['eq1_worst_err']}"

                    row = {
                        "b": b, "group": gname, "grp": grp, "mode": mname, "is_neutral": is_neut,
                        "s": s, "n_chains": n_chains, "n_meas": n_meas,
                        "elapsed_s": time.time() - tp,
                        **an,
                    }
                    rows.append(row)
                    s_rows.append(row)

                    k3 = an["krylov"]["K=3"]
                    print(
                        f"  b={b:.2f} {gname:9s} {mname:4s} s={s:.3f} ({row['elapsed_s']:4.1f}s) | "
                        f"4Cs={an['four_Cs']:+7.2f}±{an['four_Cs_se']:5.2f} ({an['four_Cs_frac']:+.4f}) | "
                        f"R1_K3(Real/Tele/Unb)={k3['RealM6_frac']:.4f}/{k3['Tele_frac']:.4f}/{k3['Unb_frac']:.4f} | "
                        f"Pal={an['P_align']:+.3f} tw={an['rel_twist_frac']:.3f}",
                        flush=True,
                    )

                # Trapezoidal integration across s in [0, 1]
                s_arr = np.array(s_grid, dtype=np.float64)
                c_Var = np.array([r["chain_VarX"] for r in s_rows])
                c_4Cs = np.array([r["chain_4Cs"] for r in s_rows])
                int_Var_c = np.trapezoid(c_Var, s_arr, axis=0) if hasattr(np, "trapezoid") else np.trapz(c_Var, s_arr, axis=0)
                int_4Cs_c = np.trapezoid(c_4Cs, s_arr, axis=0) if hasattr(np, "trapezoid") else np.trapz(c_4Cs, s_arr, axis=0)
                iv_m, iv_se = mean_se(int_Var_c)
                ic_m, ic_se = mean_se(int_4Cs_c)
                ic_fr, ic_fr_se = jackknife_ratio(int_4Cs_c, int_Var_c)

                k_int = {}
                for K in [1, 2, 3]:
                    kk = f"K={K}"
                    k_int[kk] = {}
                    for mkey, ckey in [("RealM6", "chain_RealM6"), ("Tele", "chain_Tele"), ("Unb", "chain_Unb")]:
                        arr = np.array([r["krylov"][kk][ckey] for r in s_rows])
                        int_c = np.trapezoid(arr, s_arr, axis=0) if hasattr(np, "trapezoid") else np.trapz(arr, s_arr, axis=0)
                        im, ise = mean_se(int_c)
                        fm, fse = jackknife_ratio(int_c, int_Var_c)
                        k_int[kk][mkey] = {"int_I": im, "int_I_se": ise, "frac": fm, "frac_se": fse}

                skey = f"b{b:.2f}_{gname}_{mname}"
                summaries[skey] = {
                    "b": b, "group": gname, "mode": mname,
                    "int_VarX": iv_m, "int_VarX_se": iv_se,
                    "int_4Cs": ic_m, "int_4Cs_se": ic_se,
                    "int_4Cs_frac": ic_fr, "int_4Cs_frac_se": ic_fr_se,
                    "krylov_int": k_int,
                    "mean_P_align_s0": float(s_rows[0]["P_align"]),
                    "mean_P_align_s1": float(s_rows[-1]["P_align"]),
                    "mean_twist_s0": float(s_rows[0]["rel_twist_frac"]),
                    "mean_twist_s1": float(s_rows[-1]["rel_twist_frac"]),
                }
                k3i = k_int["K=3"]
                print(
                    f"  ==> {skey:20s} | int4Cs={ic_m:+7.2f}±{ic_se:5.2f} ({ic_fr:+.4f}) | "
                    f"int_R1_K3: Real={k3i['RealM6']['int_I']:.2f} ({k3i['RealM6']['frac']:.4f}) "
                    f"Tele={k3i['Tele']['int_I']:.2f} ({k3i['Tele']['frac']:.4f}) "
                    f"Unb={k3i['Unb']['int_I']:.2f} ({k3i['Unb']['frac']:.4f})\n",
                    flush=True,
                )

    # Strip raw per-chain arrays before JSON dump
    for r in rows:
        r.pop("chain_VarX", None)
        r.pop("chain_4Cs", None)
        for kk in r["krylov"]:
            r["krylov"][kk].pop("chain_Tele", None)
            r["krylov"][kk].pop("chain_RealM6", None)
            r["krylov"][kk].pop("chain_Unb", None)

    el_b = time.time() - t0
    print(f"EXP B COMPLETED in {el_b:.1f}s (Eq. 1 worst rel err = {eq1_global_max:.2e})!\n", flush=True)
    return {
        "elapsed_s": el_b,
        "s_grid": s_grid,
        "n_chains": n_chains,
        "n_meas_per_chain": n_meas,
        "eq1_worst_rel_err": eq1_global_max,
        "summaries": summaries,
        "rows": rows,
    }


def main():
    t_all = time.time()
    st = run_selftests()

    ctx = mp.get_context("spawn")
    with ProcessPoolExecutor(max_workers=N_WORKERS, mp_context=ctx) as pool:
        res_a = run_exp_a(pool)
        res_b = run_exp_b(pool)

    total_el = time.time() - t_all
    out = {
        "wave": 50,
        "epistemic_label": "EMPIRICAL DIAGNOSTIC",
        "total_elapsed_s": total_el,
        "selftests": st,
        "exp_a_polar_ape2_signflip": res_a,
        "exp_b_neutral_107_fusion": res_b,
    }
    with open(OUT_JSON, "w") as f:
        json.dump(out, f, indent=2)
    print(f"ALL WAVE 50 PART 2 LABS COMPLETED in {total_el:.1f}s -> {OUT_JSON}", flush=True)


if __name__ == "__main__":
    main()
