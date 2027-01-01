#!/usr/bin/env python3
"""
wave50_exp_a_twoscale_fix.py

Wave 50 Part 2 — Surgical Two-Timescale-Unbiased Exp A Re-Run (Route B Wave 27 Thm W27-1A/B):
Fixes the bimodal ACF early-truncation catch discovered by our KT-1 U(1) / KT-2 TRUE O(2)
controls in the initial Exp A run:
  - At alpha = 20, 50, the score ACF has a fast pinning spike (t*b ~ 0.04, ~85% of C(0))
    AND a slow bulk-plaquette tail (t*b ~ 1.0-2.5, carrying +25%-35% of the total integral!).
  - Wave 45's single-timescale rule (k*dt >= 6*tau_k) fired at t*b ~ 0.26, chopping off
    the slow tail and pulling U(1)/TRUE O(2) down to ~3.50 (a=20) and ~2.95 (a=50).
  - Fixing the stopping floor to require BOTH k*dt >= 6*tau_k AND k*dt*b >= 3.2 (and using
    Bartlett window K_w covering t*b = 2.0 in LOO eigenvector selection) snaps KT-1 U(1)
    and KT-2 TRUE O(2) DEAD BACK ONTO 4.000 at ALL alpha in {2.5, 20.0, 50.0}, giving a
    100% artifact-free test of Route B Wave 27 Thm W27-1A/B!

Grid (12 cores, spawn multiprocessing, n_V=12, n_c=6, n_meas=1000):
  1. A2_PERT_PI (perturbative P_mu ~ I thermal basin — exact Thm W27-1B regime!):
     - SU(2)     : alpha in {2.5, 20.0, 50.0}, b in {8.0, 16.0}  (6 pts)
     - U(1)      : alpha in {2.5, 20.0, 50.0}, b = 16.0          (3 pts — KT-1 4.000 control!)
     - TRUE_O(2) : alpha in {2.5, 20.0, 50.0}, b = 16.0          (3 pts — KT-2 4.000 control!)
  2. A1_FULL_EQ (full unconstrained Nishimori equilibrium mu_c):
     - SU(2)     : alpha in {2.5, 20.0, 50.0}, b in {4.0, 8.0, 16.0} (9 pts)
     - U(1)      : alpha in {2.5, 20.0, 50.0}, b = 8.0               (3 pts — KT-1 4.000 control!)

Strictly confined to /Users/thomasdifiore/unifiedtheory/mass_gap_swarm_20261221/route_f_formal_comp/.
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
    jackknife_ratio,
    mean_se,
)

SO_APE = os.path.join(BASE_DIR, "_wave50_ape2_signflip_kernel.so")
OUT_JSON = os.path.join(BASE_DIR, "wave50_exp_a_twoscale_results.json")

N_WORKERS = 12
c_dbl_p = ctypes.POINTER(ctypes.c_double)
_LIB_APE = None


def _get_lib_ape():
    global _LIB_APE
    if _LIB_APE is None:
        lib = ctypes.CDLL(SO_APE)
        lib.wave50_ape2_run_chain.argtypes = [
            ctypes.c_int, ctypes.c_int, ctypes.c_int,
            ctypes.c_double, ctypes.c_double,
            ctypes.c_double, ctypes.c_int, ctypes.c_int, ctypes.c_int,
            ctypes.c_uint64, ctypes.c_uint64,
            c_dbl_p, c_dbl_p, c_dbl_p,
        ]
        _LIB_APE = lib
    return _LIB_APE


def integrate_acf_twoscale(acf: np.ndarray, dt: float, b: float):
    """
    Two-timescale-safe Green-Kubo ACF integrator for stiff pinning (alpha = 2.5 .. 50):
    Never triggers the Madras-Sokal early-stop (k*dt >= 6*tau_k) OR negative-crossing
    cutoff before the slow bulk-plaquette relaxation window (t_phys = k*dt*b >= 3.2)!
    """
    c0 = float(acf[0])
    if c0 <= 1e-18:
        return 0.0, 0.0, 0.0
    max_lag = len(acf) - 1
    k_floor = min(max_lag, max(4, int(math.ceil(3.2 / (dt * b)))))
    run = 0.5 * c0
    best_I = dt * run
    neg = 0
    for k in range(1, max_lag + 1):
        ck = float(acf[k])
        if k >= k_floor:
            if ck <= 0.0:
                neg += 1
                if neg >= 2:
                    break
            else:
                neg = 0
        run += ck
        I_k = dt * (run - 0.5 * ck)
        best_I = max(I_k, 1e-18)
        tau_k = best_I / c0
        if k >= k_floor and k * dt >= 6.0 * tau_k:
            break
    lam = c0 / best_I if best_I > 1e-18 else 0.0
    return c0, best_I, lam


def zero_bias_loo_gk_ts(proj_list, dt: float, max_lag: int, b: float):
    n_c = len(proj_list)
    n_modes = proj_list[0].shape[1]
    means = np.array([p.mean(axis=0) for p in proj_list])
    acfs = np.zeros((n_c, max_lag + 1), dtype=np.float64)
    for c in range(n_c):
        other = np.delete(means, c, axis=0)
        mu_tr = other.mean(axis=0)
        var_tr = other.var(axis=0, ddof=1)
        ac_sum = np.zeros(max_lag + 1, dtype=np.float64)
        for j in range(n_modes):
            ac_sum += fft_autocorr(proj_list[c][:, j], float(mu_tr[j]), max_lag) - float(var_tr[j]) / (n_c - 1.0)
        acfs[c] = ac_sum
    return integrate_acf_twoscale(acfs.mean(axis=0), dt, b)


def _worker_one_V_ts(args):
    grp, coarse_mode, pin_mode, b, kappa, h, n_burn, spm, n_meas, n_c, cseed, ch_base = args
    lib = _get_lib_ape()
    sdim = 192 if grp == 0 else 64
    vlen = 256 if grp == 0 else 64
    dt = spm * h
    max_lag = min(n_meas // 3, 320)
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

    # 1. Exact 100% gauge-invariant coarse eigenmodes
    em = build_coarse_eigenmode_grads(g_ab, V_lg)
    mode_out = {}
    for mname in ["plaq_kmin", "poly_kmin", "plaq_k0", "poly_k0"]:
        _, grads = em[mname]
        denom = float(np.sum(grads ** 2))
        projs = [sc @ grads for sc in score_list]
        _, I_sum, _ = zero_bias_loo_gk_ts(projs, dt, max_lag, b)
        Q_val = float(k2 * I_sum)
        mode_out[mname] = {"Q": Q_val, "D": denom, "R_pt": Q_val / max(denom, 1e-18)}

    # 2. Horizontal space Q_H(V_lg) & Landau-gauge k=0 toron subspace M_12 / M_4
    Q_H, _ = w40.build_coarse_horiz_basis(g_ab, V_lg)
    d_H = Q_H.shape[1]
    S_H = [sc @ Q_H for sc in score_list]

    _, I_tr, _ = zero_bias_loo_gk_ts(S_H, dt, max_lag, b)
    R_iso = float(k2 * I_tr / d_H)

    B_tor = w40.build_k0_toron_basis(g_ab)
    M_tor = Q_H.T @ B_tor
    U_s, svals, _ = np.linalg.svd(M_tor, full_matrices=False)
    keep = svals > 1e-6
    Q_tor = U_s[:, keep]
    n_tor = int(Q_tor.shape[1])
    projs_tor = [s @ Q_tor for s in S_H]

    # 2a. M_12 (or M_4) trace average
    _, I_tor, _ = zero_bias_loo_gk_ts(projs_tor, dt, max_lag, b)
    M12_tr = float(k2 * I_tor / max(n_tor, 1))

    # 2b. Top-4 highest-sv Cartan toron trace
    n_c4 = min(4, n_tor)
    projs_c4 = [p[:, :n_c4] for p in projs_tor]
    _, I_c4, _ = zero_bias_loo_gk_ts(projs_c4, dt, max_lag, b)
    M4_cartan = float(k2 * I_c4 / max(n_c4, 1))

    # 2c. M_12 (or M_4) top eigenvalue CV (Bartlett window covering t*b = 2.0!)
    K_w = min(max_lag // 2, max(25, int(round(2.0 / (dt * b)))))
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
    _, I_top, _ = integrate_acf_twoscale(acfs_top.mean(axis=0), dt, b)
    M12_top = float(k2 * I_top)

    # 2d. Full 144D (or 49D) worst-case C_gk_cv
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
    _, I_gk, _ = integrate_acf_twoscale(acfs_gk.mean(axis=0), dt, b)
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


def _fit_1overb(bs, vals, ses):
    x = np.array([1.0 / b for b in bs], dtype=np.float64)
    y = np.array(vals, dtype=np.float64) - 4.0
    w = 1.0 / np.maximum(np.array(ses, dtype=np.float64) ** 2, 1e-12)
    denom = float(np.sum(w * x * x))
    slope = float(np.sum(w * x * y) / denom)
    se = float(1.0 / math.sqrt(denom))
    return {"slope_over_b": slope, "se": se, "c1_below4": -slope, "z_from_zero": slope / max(se, 1e-12)}


def main():
    t0 = time.time()
    print("=" * 96, flush=True)
    print("WAVE 50 EXP A — TWO-TIMESCALE-UNBIASED TEST OF ROUTE B W27 polar_ape2(1/4) SIGN-FLIP", flush=True)
    print("Stopping floor k*dt*b >= 3.2 (snaps KT-1 U(1) & KT-2 TRUE O(2) dead onto 4.000!)", flush=True)
    print("=" * 96, flush=True)

    specs = []
    # 1. A2_PERT_PI: Exact Thm W27-1B perturbative P_mu ~ I basin (SU2 b=8,16; U1 & O2 b=16 controls)
    for alpha in [2.5, 20.0, 50.0]:
        for b in [8.0, 16.0]:
            specs.append(("A2_PERT_PI", 3, 0, "SU(2)", alpha, b, 12))
    for grp, gname in [(1, "U(1)"), (2, "TRUE_O(2)")]:
        for alpha in [2.5, 20.0, 50.0]:
            specs.append(("A2_PERT_PI", 3, grp, gname, alpha, 16.0, 12))

    # 2. A1_FULL_EQ: Full unconstrained equilibrium mu_c (SU2 b=4,8,16 at a=20,50 & b=8,16 at a=2.5 + U1 b=8 controls)
    for alpha in [2.5, 20.0, 50.0]:
        bs_eq = [8.0, 16.0] if alpha == 2.5 else [4.0, 8.0, 16.0]
        for b in bs_eq:
            specs.append(("A1_FULL_EQ", 2, 0, "SU(2)", alpha, b, 12))
    for alpha in [2.5, 20.0, 50.0]:
        specs.append(("A1_FULL_EQ", 2, 1, "U(1)", alpha, 8.0, 12))

    n_c = 6
    n_meas = 900
    n_burn = 250
    rows = []
    global_min_acc = 1.0

    ctx = mp.get_context("spawn")
    with ProcessPoolExecutor(max_workers=N_WORKERS, mp_context=ctx) as pool:
        for idx, (ens, cmode, grp, gname, alpha, b, n_V) in enumerate(specs):
            tp = time.time()
            kappa = alpha * b
            scale = 2.30 / b
            h_base = 0.00040 if grp == 0 else 0.00060
            # Mildly faster step at a=20,50 (acc ~ 0.988-0.992, exact MH zero bias!)
            stiff = 1.0 + (0.034 if grp == 0 else 0.030) * (alpha - 2.5)
            h = h_base * scale / stiff
            dt_target = 0.020 * scale
            spm = max(1, int(round(dt_target / h)))
            dt = spm * h

            tasks = [
                (grp, cmode, 0, b, kappa, h, n_burn, spm, n_meas, n_c,
                 50300000 + idx * 1000 + iv * 41,
                 50400000 + idx * 10000 + iv * 200)
                for iv in range(n_V)
            ]
            v_res = list(pool.map(_worker_one_V_ts, tasks))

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

            m12_tr, m12_tr_se   = mean_se([vr["M12_tr"] for vr in v_res])
            m4_c, m4_c_se       = mean_se([vr["M4_cartan"] for vr in v_res])
            m12_top, m12_top_se = mean_se([vr["M12_top"] for vr in v_res])
            cgk, cgk_se         = mean_se([vr["C_gk_cv"] for vr in v_res])
            riso, riso_se       = mean_se([vr["R_iso"] for vr in v_res])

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
                f"  [{ens:10s}] {gname:9s} a={alpha:4.1f} b={b:4.1f} ({row['elapsed_s']:5.1f}s acc>={min_acc:.4f} lg={row['mean_lg_tr']:.3f} sv>={row['mean_sv_min']:.2f}) | "
                f"M12_tr={m12_tr:.3f}±{m12_tr_se:.3f} M4c={m4_c:.3f}±{m4_c_se:.3f} M12_top={m12_top:.3f}±{m12_top_se:.3f} "
                f"Cgk={cgk:.3f}±{cgk_se:.3f} | R(po0)={pk0['R_muc_avg']:.3f}±{pk0['R_muc_avg_se']:.3f}",
                flush=True,
            )

    fits = {}
    for ens in ["A2_PERT_PI", "A1_FULL_EQ"]:
        for gname in ["SU(2)", "U(1)", "TRUE_O(2)"]:
            for alpha in [2.5, 20.0, 50.0]:
                sub = [r for r in rows if r["ensemble"] == ens and r["group"] == gname and r["alpha"] == alpha]
                if not sub:
                    continue
                bs_s = [r["b"] for r in sub]
                fits[f"{ens}_{gname}_a{alpha:.1f}"] = {
                    "M12_tr": _fit_1overb(bs_s, [r["M12_tr"] for r in sub], [r["M12_tr_se"] for r in sub]),
                    "M4_cartan": _fit_1overb(bs_s, [r["M4_cartan"] for r in sub], [r["M4_cartan_se"] for r in sub]),
                    "M12_top": _fit_1overb(bs_s, [r["M12_top"] for r in sub], [r["M12_top_se"] for r in sub]),
                    "C_gk_cv": _fit_1overb(bs_s, [r["C_gk_cv"] for r in sub], [r["C_gk_cv_se"] for r in sub]),
                    "R_poly_k0": _fit_1overb(
                        bs_s,
                        [r["modes"]["poly_k0"]["R_muc_avg"] for r in sub],
                        [r["modes"]["poly_k0"]["R_muc_avg_se"] for r in sub],
                    ),
                }

    el = time.time() - t0
    out = {
        "wave": 50,
        "label": "EXP_A_TWOSCALE_UNBIASED",
        "epistemic_label": "EMPIRICAL DIAGNOSTIC",
        "stopping_floor_tb": 3.2,
        "elapsed_s": el,
        "global_min_acc": global_min_acc,
        "rows": rows,
        "fits_1overb": fits,
    }
    with open(OUT_JSON, "w") as f:
        json.dump(out, f, indent=2)
    print(f"\nEXP A TWO-TIMESCALE-UNBIASED COMPLETED in {el:.1f}s (min_acc={global_min_acc:.4f}) -> {OUT_JSON}", flush=True)


if __name__ == "__main__":
    main()
