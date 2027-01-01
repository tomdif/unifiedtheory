#!/usr/bin/env python3
"""
Wave 3.5 Computational Lattice Laboratory:
  4D O(2) = U(1) \rtimes Z_2 vs. 4D SU(2) vs. 4D U(1) Empirical Discriminator

Runs four C-accelerated parallel Monte Carlo experiments:
  Exp 1A: 4D O(2) bulk phase transition scan on 4^4 & 6^4 (beta in [0.5, 2.5]):
          <W_p>, specific heat C_V = 6 V Var(W_p), Alice-string density <1_{d sigma_p = 1}>,
          hot vs. cold hysteresis check to pin down beta_c(O(2)) vs. beta_c(U(1)) ~ 1.011.
  Exp 1B: 4D SU(2) center-flip winding-sign agreement probabilities s_single and s_avg
          (WILSON_SWAP_COUPLING.md §5) on 6^4 & 8^4 across beta in [1.5, 2.6],
          testing whether s >= 0.6 EVER holds in the confined regime!
  Exp 1C: Exact two-period slab observable D_1 = C_L - (Z_{2L}/Z_L^2)*(C_{2L} + (m_{2L}-m_L)^2)
          (WILSON_SLAB_PERIODS.md Eq. 1) on (4, 4^3) -> (8, 4^3) for spatial plaquette &
          Polyakov loop across 4D SU(2), 4D O(2), and 4D U(1) (with Gauss-Legendre Z_8/Z_4^2).
  Exp 2:  Direct 4D SU(2) staple-unimodality & frustrated-link density diagnostic on 6^4 & 8^4
          at beta in {1.5, 2.0, 2.3, 2.5, 3.0, 3.5, 4.0} (testing Agent 4's Theorem W2-1D!).
"""
import ctypes
import json
import math
import os
import subprocess
import sys
import time
from concurrent.futures import ProcessPoolExecutor, as_completed
from pathlib import Path

import numpy as np

HERE = Path(__file__).resolve().parent
C_SRC = HERE / "_o2_su2_lab_kernel.c"
SO_PATH = HERE / "_o2_su2_lab_kernel.so"
OUT_JSON = HERE / "o2_su2_lab_results.json"

# Standard literature 4D SU(2) string tension sigma * a^2 (Fingberg-Heller-Karsch / Lucini-Teper / Creutz)
# Interpolated smoothly in log(sigma a^2) for L * sqrt(sigma) physical-scale mapping
SU2_SIGMA_REF = [
    (1.50, 0.890),
    (1.80, 0.575),
    (2.00, 0.382),
    (2.10, 0.285),
    (2.20, 0.203),
    (2.25, 0.167),
    (2.30, 0.136),
    (2.35, 0.105),
    (2.40, 0.0708),
    (2.45, 0.0500),
    (2.50, 0.0350),
    (2.55, 0.0252),
    (2.60, 0.0185),
    (3.00, 0.00140),
    (3.50, 0.000095),
    (4.00, 0.0000065),
]

def su2_sigma_ref(beta: float) -> float:
    bs = [x[0] for x in SU2_SIGMA_REF]
    ls = [math.log(x[1]) for x in SU2_SIGMA_REF]
    return float(math.exp(np.interp(beta, bs, ls)))

def ensure_compiled():
    if not SO_PATH.exists() or SO_PATH.stat().st_mtime < C_SRC.stat().st_mtime:
        subprocess.run(
            ["clang", "-O3", "-march=native", "-shared", "-fPIC", str(C_SRC), "-o", str(SO_PATH), "-lm"],
            check=True,
        )

def load_lib():
    lib = ctypes.CDLL(str(SO_PATH))
    dp = ctypes.POINTER(ctypes.c_double)
    lib.run_o2_4d_mc.argtypes = [
        ctypes.c_int, ctypes.c_int, ctypes.c_int, ctypes.c_int, ctypes.c_double,
        ctypes.c_int, ctypes.c_int, ctypes.c_int, ctypes.c_int,
        ctypes.c_int, ctypes.c_int, ctypes.c_uint64, dp
    ]
    lib.run_su2_lab.argtypes = [
        ctypes.c_int, ctypes.c_int, ctypes.c_int, ctypes.c_int, ctypes.c_double,
        ctypes.c_int, ctypes.c_int, ctypes.c_int, ctypes.c_int,
        ctypes.c_int, ctypes.c_int, ctypes.c_int, ctypes.c_int, ctypes.c_uint64,
        dp, dp, dp, dp, dp, dp
    ]
    lib.run_u1_lab.argtypes = [
        ctypes.c_int, ctypes.c_int, ctypes.c_int, ctypes.c_int, ctypes.c_double,
        ctypes.c_int, ctypes.c_int, ctypes.c_int, ctypes.c_int,
        ctypes.c_int, ctypes.c_int, ctypes.c_uint64, dp
    ]
    return lib

# ---------------- Worker functions (top-level for pickle) ----------------
def worker_o2(job):
    lib = load_lib()
    L0, L1, L2, L3 = job["dims"]
    out = (ctypes.c_double * 14)()
    lib.run_o2_4d_mc(
        L0, L1, L2, L3, float(job["beta"]),
        int(job["n_therm"]), int(job["n_meas"]), int(job["n_or"]), int(job["n_blocks"]),
        int(job["cold"]), int(job["do_slab"]), int(job["seed"]), out
    )
    res = dict(job)
    res.update({
        "plaq": out[0], "plaq_se": out[1],
        "cv": out[2], "cv_se": out[3],
        "alice": out[4], "alice_se": out[5],
        "m_fp": out[6], "m_fp_se": out[7],
        "C_fp": out[8], "C_fp_se": out[9],
        "m_fl": out[10], "m_fl_se": out[11],
        "C_fl": out[12], "C_fl_se": out[13],
    })
    return res

def worker_su2(job):
    lib = load_lib()
    L0, L1, L2, L3 = job["dims"]
    out_plaq = (ctypes.c_double * 2)()
    out_sm = (ctypes.c_double * 6)()
    out_ss = (ctypes.c_double * 6)()
    out_stm = (ctypes.c_double * 13)()
    out_sts = (ctypes.c_double * 13)()
    out_slab = (ctypes.c_double * 8)()
    lib.run_su2_lab(
        L0, L1, L2, L3, float(job["beta"]),
        int(job["n_therm"]), int(job["n_meas"]), int(job["n_or"]), int(job["n_blocks"]),
        int(job["cold"]), int(job["do_sign"]), int(job["do_staple"]), int(job["do_slab"]),
        int(job["seed"]), out_plaq, out_sm, out_ss, out_stm, out_sts, out_slab
    )
    res = dict(job)
    res["plaq"] = out_plaq[0]
    res["plaq_se"] = out_plaq[1]
    if job["do_sign"]:
        res["sign"] = {
            "s_single": out_sm[0], "s_single_se": out_ss[0],
            "s_avg": out_sm[1], "s_avg_se": out_ss[1],
            "abs_P": out_sm[2], "abs_P_se": out_ss[2],
            "C_P0": out_sm[3], "C_P0_se": out_ss[3],
            "C_P1": out_sm[4], "C_P1_se": out_ss[4],
            "C_Phalf": out_sm[5], "C_Phalf_se": out_ss[5],
        }
    if job["do_staple"]:
        keys = [
            "mean_S_sp", "mean_S_tm", "mean_H_e",
            "frac_S_sp_lt_1", "frac_S_sp_lt_2", "frac_S_sp_lt_3",
            "frac_H_e_lt_2", "frac_H_e_lt_3", "frac_H_e_lt_4",
            "frac_anti_align", "frac_anti_align_ord_sp",
            "mean_cos_align", "mean_dot_sp_tm"
        ]
        res["staple"] = {k: out_stm[i] for i, k in enumerate(keys)}
        res["staple_se"] = {k: out_sts[i] for i, k in enumerate(keys)}
    if job["do_slab"]:
        res.update({
            "m_fp": out_slab[0], "m_fp_se": out_slab[1],
            "C_fp": out_slab[2], "C_fp_se": out_slab[3],
            "m_fl": out_slab[4], "m_fl_se": out_slab[5],
            "C_fl": out_slab[6], "C_fl_se": out_slab[7],
        })
    return res

def worker_u1(job):
    lib = load_lib()
    L0, L1, L2, L3 = job["dims"]
    out = (ctypes.c_double * 10)()
    lib.run_u1_lab(
        L0, L1, L2, L3, float(job["beta"]),
        int(job["n_therm"]), int(job["n_meas"]), int(job["n_or"]), int(job["n_blocks"]),
        int(job["cold"]), int(job["do_slab"]), int(job["seed"]), out
    )
    res = dict(job)
    res.update({
        "plaq": out[0], "plaq_se": out[1],
        "m_fp": out[2], "m_fp_se": out[3],
        "C_fp": out[4], "C_fp_se": out[5],
        "m_fl": out[6], "m_fl_se": out[7],
        "C_fl": out[8], "C_fl_se": out[9],
    })
    return res

def run_batch(worker, jobs, max_workers=12):
    out = []
    with ProcessPoolExecutor(max_workers=max_workers) as ex:
        futs = [ex.submit(worker, j) for j in jobs]
        for f in as_completed(futs):
            out.append(f.result())
    return out

def gl_nodes_weights(a: float, b: float, n: int):
    x, w = np.polynomial.legendre.leggauss(n)
    nodes = 0.5 * (b - a) * x + 0.5 * (b + a)
    weights = 0.5 * (b - a) * w
    return nodes.tolist(), weights.tolist()

def main():
    t0 = time.time()
    ensure_compiled()
    n_workers = min(12, os.cpu_count() or 4)
    print(f"Compiled kernel OK. Running Wave 3.5 Empirical Lab on {n_workers} CPU workers...", flush=True)

    results = {"meta": {"workers": n_workers}}

    # =========================================================================
    # EXP 1A: 4D O(2) Bulk Transition & Alice-String Density on 4^4 and 6^4
    # =========================================================================
    print("\n=== EXP 1A: 4D O(2) Bulk Phase Transition & Alice-String Scan ===", flush=True)
    betas_o2 = [0.50, 0.80, 1.00, 1.10, 1.15, 1.20, 1.24, 1.28, 1.32, 1.36, 1.40,
                1.45, 1.50, 1.55, 1.60, 1.70, 1.85, 2.00, 2.25, 2.50]
    o2_jobs = []
    seed_ctr = 100000
    for L, nt, nm in [(4, 600, 2400), (6, 500, 1600)]:
        for beta in betas_o2:
            # Hot and cold starts near/across the transition [1.10, 1.60] to test hysteresis!
            starts = [0, 1] if (1.05 <= beta <= 1.65) else [0 if beta < 1.3 else 1]
            for cold in starts:
                seed_ctr += 1
                o2_jobs.append({
                    "tag": "exp1a", "L": L, "dims": [L, L, L, L], "beta": beta,
                    "cold": cold, "n_therm": nt, "n_meas": nm, "n_or": 2, "n_blocks": 20,
                    "do_slab": 0, "seed": seed_ctr
                })
    t_a = time.time()
    o2_res = run_batch(worker_o2, o2_jobs, max_workers=n_workers)
    o2_res.sort(key=lambda r: (r["L"], r["beta"], r["cold"]))
    print(f"Exp 1A done in {time.time()-t_a:.2f}s ({len(o2_res)} jobs).", flush=True)

    # Summarize O(2) transition
    o2_summary = {}
    for L in [4, 6]:
        rows = [r for r in o2_res if r["L"] == L]
        peak_hot = max([r for r in rows if r["cold"] == 0] or rows, key=lambda r: r["cv"])
        peak_all = max(rows, key=lambda r: r["cv"])
        o2_summary[f"L{L}"] = {
            "peak_cv_beta": peak_all["beta"], "peak_cv": peak_all["cv"], "peak_cv_se": peak_all["cv_se"],
            "peak_hot_beta": peak_hot["beta"], "peak_hot_cv": peak_hot["cv"],
            "rows": [
                {
                    "beta": r["beta"], "start": "cold" if r["cold"] else "hot",
                    "plaq": round(r["plaq"], 6), "plaq_se": round(r["plaq_se"], 6),
                    "cv": round(r["cv"], 4), "cv_se": round(r["cv_se"], 4),
                    "alice": round(r["alice"], 6), "alice_se": round(r["alice_se"], 6),
                } for r in rows
            ]
        }
        print(f"  4D O(2) L={L}: peak C_V = {peak_all['cv']:.2f} +/- {peak_all['cv_se']:.2f} at beta = {peak_all['beta']:.2f}", flush=True)
        for r in rows:
            if r["beta"] in (0.50, 1.00, 1.20, 1.24, 1.28, 1.32, 1.36, 1.40, 1.50, 2.00, 2.50):
                st = "C" if r["cold"] else "H"
                print(f"    L={L} beta={r['beta']:4.2f}({st}): <Wp>={r['plaq']:.5f}±{r['plaq_se']:.5f}  "
                      f"CV={r['cv']:6.2f}±{r['cv_se']:4.2f}  <alice>={r['alice']:.5f}±{r['alice_se']:.5f}")
    results["exp1a_o2_bulk"] = o2_summary

    # =========================================================================
    # EXP 1B & EXP 2 COMBINED ON 4D SU(2) (6^4 and 8^4)
    #   - Winding-sign agreement s_single, s_avg across beta in [1.5..2.6]
    #   - Staple unimodality & frustrated-link diagnostics across beta in [1.5..4.0]
    # =========================================================================
    print("\n=== EXP 1B & EXP 2: 4D SU(2) Winding-Sign Agreement & Staple Diagnostics ===", flush=True)
    betas_su2_sign = [1.50, 2.00, 2.10, 2.20, 2.25, 2.30, 2.35, 2.40, 2.45, 2.50, 2.60]
    betas_su2_staple_extra = [3.00, 3.50, 4.00]
    all_su2_betas = betas_su2_sign + betas_su2_staple_extra

    su2_jobs = []
    for L, nt, nm in [(6, 500, 2000), (8, 400, 1200)]:
        for beta in all_su2_betas:
            do_sign = 1 if beta in betas_su2_sign else 0
            do_staple = 1 if beta in (1.50, 2.00, 2.30, 2.50, 3.00, 3.50, 4.00) else 0
            # 2 independent replicas (1 hot + 1 cold) for sign/staple error reliability
            for rep, cold in [(0, 0), (1, 1)]:
                seed_ctr += 1
                su2_jobs.append({
                    "tag": "exp1b_2", "L": L, "dims": [L, L, L, L], "beta": beta,
                    "rep": rep, "cold": cold, "n_therm": nt, "n_meas": nm, "n_or": 3, "n_blocks": 20,
                    "do_sign": do_sign, "do_staple": do_staple, "do_slab": 0, "seed": seed_ctr
                })
    t_b = time.time()
    su2_res = run_batch(worker_su2, su2_jobs, max_workers=n_workers)
    print(f"Exp 1B + Exp 2 done in {time.time()-t_b:.2f}s ({len(su2_res)} jobs).", flush=True)

    # Combine the 2 replicas (hot + cold) per (L, beta)
    def combine_pair(recs, key_fn, se_fn):
        vals = [key_fn(r) for r in recs]
        ses = [se_fn(r) for r in recs]
        mean = float(np.mean(vals))
        # Conservative SE combining internal SE and replica spread
        se_int = math.sqrt(sum(s * s for s in ses)) / len(ses)
        se_rep = float(np.std(vals, ddof=1) / math.sqrt(len(vals))) if len(vals) > 1 else 0.0
        return mean, max(se_int, se_rep)

    sign_table = {}
    print("\n  --- EXP 1B: 4D SU(2) Winding-Sign Agreement (WILSON_SWAP_COUPLING.md §5) ---")
    for L in [6, 8]:
        rows = []
        for beta in betas_su2_sign:
            recs = [r for r in su2_res if r["L"] == L and r["beta"] == beta]
            sig_ref = su2_sigma_ref(beta)
            L_sqrt_sig = L * math.sqrt(sig_ref)
            s_sin, s_sin_se = combine_pair(recs, lambda r: r["sign"]["s_single"], lambda r: r["sign"]["s_single_se"])
            s_avg, s_avg_se = combine_pair(recs, lambda r: r["sign"]["s_avg"], lambda r: r["sign"]["s_avg_se"])
            absP, absP_se = combine_pair(recs, lambda r: r["sign"]["abs_P"], lambda r: r["sign"]["abs_P_se"])
            cp0, _ = combine_pair(recs, lambda r: r["sign"]["C_P0"], lambda r: r["sign"]["C_P0_se"])
            cph, cph_se = combine_pair(recs, lambda r: r["sign"]["C_Phalf"], lambda r: r["sign"]["C_Phalf_se"])
            wp, wp_se = combine_pair(recs, lambda r: r["plaq"], lambda r: r["plaq_se"])
            row = {
                "beta": beta, "L_sqrt_sigma": round(L_sqrt_sig, 3), "sigma_ref": sig_ref,
                "plaq": round(wp, 6), "plaq_se": round(wp_se, 6),
                "s_single": round(s_sin, 5), "s_single_se": round(s_sin_se, 5),
                "s_avg": round(s_avg, 5), "s_avg_se": round(s_avg_se, 5),
                "abs_P": round(absP, 5), "abs_P_se": round(absP_se, 5),
                "C_Phalf_over_C_P0": round(cph / cp0 if cp0 > 0 else 0.0, 5),
                "regime": "confined" if L_sqrt_sig > 2.82 else "deconfined/crossover"
            }
            rows.append(row)
            print(f"    L={L} beta={beta:4.2f} (L*sqrt(sig)={L_sqrt_sig:4.2f} {row['regime']:20s}): "
                  f"s_single={s_sin:.4f}±{s_sin_se:.4f}  s_avg={s_avg:.4f}±{s_avg_se:.4f}  "
                  f"<|P|>={absP:.4f}  C(L/2)/C(0)={row['C_Phalf_over_C_P0']:.4f}")
        sign_table[f"L{L}"] = rows
    results["exp1b_su2_winding_sign"] = sign_table

    staple_table = {}
    staple_betas = [1.50, 2.00, 2.30, 2.50, 3.00, 3.50, 4.00]
    print("\n  --- EXP 2: 4D SU(2) Staple Unimodality & Frustrated-Link Density (Testing W2-1D) ---")
    for L in [6, 8]:
        rows = []
        for beta in staple_betas:
            recs = [r for r in su2_res if r["L"] == L and r["beta"] == beta]
            entry = {"beta": beta, "L": L}
            for k in recs[0]["staple"].keys():
                m, se = combine_pair(recs, lambda r, kk=k: r["staple"][kk], lambda r, kk=k: r["staple_se"][kk])
                entry[k] = m
                entry[k + "_se"] = se
            rows.append(entry)
            print(f"    L={L} beta={beta:3.1f}: <|S_sp|>={entry['mean_S_sp']:.4f} <|H|>={entry['mean_H_e']:.4f} "
                  f"f(|S_sp|<2)={entry['frac_S_sp_lt_2']:.5f} f(|S_sp|<3)={entry['frac_S_sp_lt_3']:.5f} "
                  f"f(S.T<0)={entry['frac_anti_align']:.6f}±{entry['frac_anti_align_se']:.6f} "
                  f"f(S.T<0&|S|>=2)={entry['frac_anti_align_ord_sp']:.6f} <cos>={entry['mean_cos_align']:.4f}")
        # Fit exponential decay rates over beta >= 2.5 (where positive)
        fits = {}
        for metric in ["frac_S_sp_lt_1", "frac_S_sp_lt_2", "frac_S_sp_lt_3",
                       "frac_H_e_lt_3", "frac_anti_align", "frac_anti_align_ord_sp"]:
            pts = [(r["beta"], r[metric]) for r in rows if r["beta"] >= 2.5 and r[metric] > 1e-6]
            if len(pts) >= 2:
                xs = np.array([p[0] for p in pts])
                ys = np.log(np.array([p[1] for p in pts]))
                slope, intercept = np.polyfit(xs, ys, 1)
                fits[metric] = {
                    "decay_rate_c": round(float(-slope), 4),
                    "prefactor_A": round(float(math.exp(intercept)), 4),
                    "n_pts": len(pts),
                    "betas_used": [p[0] for p in pts],
                }
        staple_table[f"L{L}"] = {"rows": rows, "exp_fits_beta_ge_2p5": fits}
        print(f"    L={L} Exponential Decay Fits (beta >= 2.5): " +
              ", ".join(f"{k}: c={v['decay_rate_c']:.3f}" for k, v in fits.items()))
    results["exp2_su2_staple_diagnostic"] = staple_table

    # =========================================================================
    # EXP 1C: Exact Two-Period Slab Observable D_1 (WILSON_SLAB_PERIODS.md Eq. 1)
    #   Spatial torus 4^3, L=4 (4x4^3) vs 2L=8 (8x4^3)
    #   Compare 4D SU(2) vs 4D O(2) vs 4D U(1)
    # =========================================================================
    print("\n=== EXP 1C: Exact Two-Period Slab Observable D_1 on (4, 4^3) -> (8, 4^3) ===", flush=True)
    t_c = time.time()
    slab_specs = {
        "SU2": {
            "targets": [1.00, 1.50, 2.00, 2.20, 2.40],
            "segments": [(0.0, 1.0, 6), (1.0, 1.5, 6), (1.5, 2.0, 6), (2.0, 2.2, 6), (2.2, 2.4, 6)],
            "worker": worker_su2,
        },
        "O2": {
            "targets": [0.80, 1.20, 1.60, 2.00],
            # Extra fine GL nodes across O(2)'s bulk transition!
            "segments": [(0.0, 0.8, 6), (0.8, 1.2, 8), (1.2, 1.6, 12), (1.6, 2.0, 8)],
            "worker": worker_o2,
        },
        "U1": {
            "targets": [0.80, 1.20, 1.50, 2.00],
            # Extra fine GL nodes across U(1)'s bulk transition at beta_c ~ 1.011!
            "segments": [(0.0, 0.8, 6), (0.8, 1.2, 12), (1.2, 1.5, 6), (1.5, 2.0, 6)],
            "worker": worker_u1,
        },
    }

    slab_results = {}
    for grp, spec in slab_specs.items():
        # Build all quadrature jobs + target slab jobs
        q_nodes = []
        for seg_idx, (a, b, ng) in enumerate(spec["segments"]):
            ns, ws = gl_nodes_weights(a, b, ng)
            for k, (bn, bw) in enumerate(zip(ns, ws)):
                q_nodes.append((seg_idx, a, b, k, bn, bw))

        jobs = []
        # Quadrature jobs for (4,4,4,4) and (8,4,4,4)
        for seg_idx, a, b, k, bn, bw in q_nodes:
            for L0 in [4, 8]:
                seed_ctr += 1
                cold = 1 if ((grp == "U1" and bn > 1.01) or (grp == "O2" and bn > 1.30) or (grp == "SU2" and bn > 2.2)) else 0
                j = {
                    "kind": "quad", "grp": grp, "seg_idx": seg_idx, "k": k, "w": bw,
                    "L0": L0, "dims": [L0, 4, 4, 4], "beta": bn, "cold": cold,
                    "n_therm": 500, "n_meas": 2400, "n_or": 2, "n_blocks": 20,
                    "do_slab": 0, "seed": seed_ctr
                }
                if grp == "SU2":
                    j["do_sign"] = 0; j["do_staple"] = 0
                jobs.append(j)

        # High-precision target slab jobs (4 replicas each for clean variance & mean SE!)
        for beta in spec["targets"]:
            for L0 in [4, 8]:
                for rep in range(4):
                    seed_ctr += 1
                    cold = (rep % 2)
                    j = {
                        "kind": "slab", "grp": grp, "rep": rep,
                        "L0": L0, "dims": [L0, 4, 4, 4], "beta": beta, "cold": cold,
                        "n_therm": 600, "n_meas": 4000, "n_or": 2, "n_blocks": 20,
                        "do_slab": 1, "seed": seed_ctr
                    }
                    if grp == "SU2":
                        j["do_sign"] = 0; j["do_staple"] = 0
                    jobs.append(j)

        res = run_batch(spec["worker"], jobs, max_workers=n_workers)

        # Compute cumulative integral log(Z_8 / Z_4^2) = 12 * 4 * 64 * int_0^beta (<Wp>_8 - <Wp>_4) d beta'
        pref = 12.0 * 4.0 * 64.0  # = 3072
        quad_map = {}
        for r in res:
            if r["kind"] == "quad":
                quad_map[(r["seg_idx"], r["k"], r["L0"])] = r

        seg_int = []
        seg_var = []
        for seg_idx, (a, b, ng) in enumerate(spec["segments"]):
            val = 0.0
            var = 0.0
            for k in range(ng):
                r4 = quad_map[(seg_idx, k, 4)]
                r8 = quad_map[(seg_idx, k, 8)]
                w = r4["w"]
                diff = r8["plaq"] - r4["plaq"]
                dse2 = r8["plaq_se"] ** 2 + r4["plaq_se"] ** 2
                val += pref * w * diff
                var += (pref * w) ** 2 * dse2
            seg_int.append(val)
            seg_var.append(var)

        grp_rows = []
        print(f"\n  --- 4D {grp} Two-Period Slab Observable D_1 on (4, 4^3) -> (8, 4^3) ---")
        for t_idx, beta in enumerate(spec["targets"]):
            log_rho = sum(seg_int[:t_idx + 1])
            log_rho_se = math.sqrt(sum(seg_var[:t_idx + 1]))
            rho = math.exp(log_rho)
            rho_se = rho * log_rho_se

            # Combine 4 replicas for L=4 and L=8
            stats = {}
            for L0 in [4, 8]:
                recs = [r for r in res if r["kind"] == "slab" and r["beta"] == beta and r["L0"] == L0]
                for obs in ["m_fp", "C_fp", "m_fl", "C_fl"]:
                    m, se = combine_pair(recs, lambda r, o=obs: r[o], lambda r, o=obs: r[o + "_se"])
                    stats[(L0, obs)] = (m, se)

            def compute_D1(m_key, C_key):
                m4, m4_se = stats[(4, m_key)]
                C4, C4_se = stats[(4, C_key)]
                m8, m8_se = stats[(8, m_key)]
                C8, C8_se = stats[(8, C_key)]
                dm = m8 - m4
                term2 = C8 + dm * dm
                D1 = C4 - rho * term2
                # Error propagation
                d_dm_se = math.sqrt(m8_se**2 + m4_se**2)
                term2_se = math.sqrt(C8_se**2 + (2.0 * abs(dm) * d_dm_se)**2)
                D1_se = math.sqrt(C4_se**2 + (rho_se * term2)**2 + (rho * term2_se)**2)
                ratio = D1 / C4 if C4 > 0 else 0.0
                ratio_se = math.sqrt((D1_se / C4)**2 + (D1 * C4_se / (C4 * C4))**2) if C4 > 0 else 0.0
                return {
                    "m_L": m4, "m_L_se": m4_se, "C_L": C4, "C_L_se": C4_se,
                    "m_2L": m8, "m_2L_se": m8_se, "C_2L": C8, "C_2L_se": C8_se,
                    "D1": D1, "D1_se": D1_se, "D1_over_CL": ratio, "D1_over_CL_se": ratio_se
                }

            fp_d1 = compute_D1("m_fp", "C_fp")
            fl_d1 = compute_D1("m_fl", "C_fl")
            row = {
                "beta": beta,
                "log_rho": round(log_rho, 5), "log_rho_se": round(log_rho_se, 5),
                "rho": round(rho, 6), "rho_se": round(rho_se, 6),
                "spatial_plaq": fp_d1,
                "polyakov_loop": fl_d1,
            }
            grp_rows.append(row)
            print(f"    {grp:3s} beta={beta:4.2f}: rho=Z8/Z4^2={rho:.5f}±{rho_se:.5f} (log={log_rho:+.4f}) | "
                  f"Plaq D1/C4={fp_d1['D1_over_CL']:+.4f}±{fp_d1['D1_over_CL_se']:.4f} | "
                  f"Poly D1/C4={fl_d1['D1_over_CL']:+.4f}±{fl_d1['D1_over_CL_se']:.4f}")
        slab_results[grp] = grp_rows
    print(f"Exp 1C done in {time.time()-t_c:.2f}s.", flush=True)
    results["exp1c_two_period_slab_D1"] = slab_results

    results["meta"]["total_wall_seconds"] = round(time.time() - t0, 2)
    OUT_JSON.write_text(json.dumps(results, indent=2))
    print(f"\nALL DONE in {results['meta']['total_wall_seconds']:.2f}s! Saved to {OUT_JSON}", flush=True)

if __name__ == "__main__":
    main()
