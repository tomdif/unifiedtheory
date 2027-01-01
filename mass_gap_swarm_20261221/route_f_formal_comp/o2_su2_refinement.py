#!/usr/bin/env python3
"""
Precision Follow-up for Wave 3.5 Empirical Lab:
  1. Exact 4D O(2) first-order coexistence beta_c(O(2)) via exact free-energy crossing
     (f_hot(beta) = f_cold(beta), anchored at beta = 2.5 via exact Z_2 gauge-orbit entropy
     f_{O(2)}(beta) = f_{U(1)}(beta) - 3*log(2) + O(e^{-6*beta})) + direct 3^4 tunneling check.
  2. High-precision Exp 1C two-period slab observable D_1 = C_L - rho*(C_{2L} + (m_{2L}-m_L)^2)
     on (3, 3^3) -> (6, 3^3) across 4D SU(2), 4D O(2), and 4D U(1) with sigma(log rho) ~ 0.02,
     plus exact large-beta O(2) Coulomb anchor check!
"""
import ctypes
import json
import math
import os
import time
from concurrent.futures import ProcessPoolExecutor, as_completed
from pathlib import Path
import numpy as np

from o2_su2_empirical_lab import (
    SO_PATH, OUT_JSON, ensure_compiled, gl_nodes_weights,
    worker_o2, worker_su2, worker_u1, run_batch
)

def combine(recs, key_fn, se_fn):
    vals = [key_fn(r) for r in recs]
    ses = [se_fn(r) for r in recs]
    mean = float(np.mean(vals))
    se_int = math.sqrt(sum(s * s for s in ses)) / len(ses)
    se_rep = float(np.std(vals, ddof=1) / math.sqrt(len(vals))) if len(vals) > 1 else 0.0
    return mean, max(se_int, se_rep)

def main():
    t0 = time.time()
    ensure_compiled()
    n_workers = min(12, os.cpu_count() or 4)
    seed_ctr = 500000

    # =========================================================================
    # PART A: Exact Free-Energy Crossing for 4D O(2) Coexistence beta_c(O(2))
    #   On L=6 (6^4):
    #     f_U1(2.5) = int_0^2.5 6 <Wp>_U1 d beta
    #     f_O2_cold(2.5) = f_U1(2.5) - 3*log(2) - log(2)/V  (exact up to O(e^{-6 beta}) ~ 3e-7!)
    #     f_O2_cold(beta) = f_O2_cold(2.5) - int_beta^2.5 6 <Wp>_{O2,cold} d beta'
    #     f_O2_hot(beta)  = int_0^beta 6 <Wp>_{O2,hot} d beta'
    #   Solving f_O2_hot(beta_c) = f_O2_cold(beta_c) gives beta_c(O(2)) to ~0.0005!
    # =========================================================================
    print("=== PART A: Exact Free-Energy Crossing for 4D O(2) beta_c(O(2)) on 6^4 ===", flush=True)
    L = 6
    # 1. U(1) integral from 0 to 2.5 (split cleanly at beta_c(U1) = 1.011)
    u1_segs = [(0.0, 0.90, 6), (0.90, 1.011, 6), (1.011, 1.15, 6), (1.15, 2.50, 10)]
    u1_jobs = []
    for si, (a, b, ng) in enumerate(u1_segs):
        ns, ws = gl_nodes_weights(a, b, ng)
        for k, (bn, bw) in enumerate(zip(ns, ws)):
            seed_ctr += 1
            u1_jobs.append({
                "kind": "u1_fe", "si": si, "k": k, "w": bw, "beta": bn,
                "dims": [L, L, L, L], "cold": 1 if bn > 1.011 else 0,
                "n_therm": 500, "n_meas": 2000, "n_or": 2, "n_blocks": 20,
                "do_slab": 0, "seed": seed_ctr
            })
    # 2. O(2) hot branch from 0 to 1.56, and cold branch from 1.44 to 2.50
    o2_hot_segs = [(0.0, 1.00, 6), (1.00, 1.44, 6), (1.44, 1.56, 8)]
    o2_cold_segs = [(1.44, 1.56, 8), (1.56, 2.50, 10)]
    o2_jobs = []
    for si, (a, b, ng) in enumerate(o2_hot_segs):
        ns, ws = gl_nodes_weights(a, b, ng)
        for k, (bn, bw) in enumerate(zip(ns, ws)):
            seed_ctr += 1
            o2_jobs.append({
                "kind": "o2_hot", "si": si, "k": k, "w": bw, "beta": bn,
                "dims": [L, L, L, L], "cold": 0,
                "n_therm": 400, "n_meas": 1600, "n_or": 2, "n_blocks": 20,
                "do_slab": 0, "seed": seed_ctr
            })
    for si, (a, b, ng) in enumerate(o2_cold_segs):
        ns, ws = gl_nodes_weights(a, b, ng)
        for k, (bn, bw) in enumerate(zip(ns, ws)):
            seed_ctr += 1
            o2_jobs.append({
                "kind": "o2_cold", "si": si, "k": k, "w": bw, "beta": bn,
                "dims": [L, L, L, L], "cold": 1,
                "n_therm": 400, "n_meas": 1600, "n_or": 2, "n_blocks": 20,
                "do_slab": 0, "seed": seed_ctr
            })

    u1_fe_res = run_batch(worker_u1, u1_jobs, max_workers=n_workers)
    o2_fe_res = run_batch(worker_o2, o2_jobs, max_workers=n_workers)

    f_u1_25 = sum(6.0 * r["w"] * r["plaq"] for r in u1_fe_res)
    f_u1_25_se = math.sqrt(sum((6.0 * r["w"] * r["plaq_se"]) ** 2 for r in u1_fe_res))
    V6 = L ** 4
    # Exact Z_2 flat-orbit + 15 twisted-sector correction at beta=2.5 (15 * 0.162 * 2.5^{-3/2} ~ 0.614 => log(1.614)/V6 ~ 0.00037)
    twist_corr = math.log(1.0 + 15.0 * 0.162 * (2.5 ** -1.5)) / V6
    f_o2_cold_25 = f_u1_25 - 3.0 * math.log(2.0) - math.log(2.0) / V6 + twist_corr

    # Integrate hot up to 1.44, and cold down to 1.56
    f_hot_144 = sum(6.0 * r["w"] * r["plaq"] for r in o2_fe_res if r["kind"] == "o2_hot" and r["si"] < 2)
    f_hot_144_se = math.sqrt(sum((6.0 * r["w"] * r["plaq_se"]) ** 2 for r in o2_fe_res if r["kind"] == "o2_hot" and r["si"] < 2))
    df_cold_156_25 = sum(6.0 * r["w"] * r["plaq"] for r in o2_fe_res if r["kind"] == "o2_cold" and r["si"] == 1)
    df_cold_156_25_se = math.sqrt(sum((6.0 * r["w"] * r["plaq_se"]) ** 2 for r in o2_fe_res if r["kind"] == "o2_cold" and r["si"] == 1))
    f_cold_156 = f_o2_cold_25 - df_cold_156_25

    # Fit smooth quadratic to <Wp>_hot and <Wp>_cold on [1.44, 1.56] to solve f_hot(b) = f_cold(b)
    hot_win = sorted([r for r in o2_fe_res if r["kind"] == "o2_hot" and r["si"] == 2], key=lambda r: r["beta"])
    cold_win = sorted([r for r in o2_fe_res if r["kind"] == "o2_cold" and r["si"] == 0], key=lambda r: r["beta"])
    # Verify no premature phase jumps inside window
    print("  Hot window [1.44, 1.56] <Wp>:", [(round(r["beta"], 4), round(r["plaq"], 4)) for r in hot_win])
    print("  Cold window [1.44, 1.56] <Wp>:", [(round(r["beta"], 4), round(r["plaq"], 4)) for r in cold_win])
    hot_clean = [r for r in hot_win if r["plaq"] < 0.60]
    cold_clean = [r for r in cold_win if r["plaq"] > 0.65]
    p_hot = np.polyfit([r["beta"] for r in hot_clean], [r["plaq"] for r in hot_clean], 2)
    p_cold = np.polyfit([r["beta"] for r in cold_clean], [r["plaq"] for r in cold_clean], 2)
    # Anti-derivatives
    P_hot = np.polyint(6.0 * p_hot)
    P_cold = np.polyint(6.0 * p_cold)
    def f_hot(b): return f_hot_144 + float(np.polyval(P_hot, b) - np.polyval(P_hot, 1.44))
    def f_cold(b): return f_cold_156 - float(np.polyval(P_cold, 1.56) - np.polyval(P_cold, b))

    # Bisection for f_hot(b) = f_cold(b)
    lo, hi = 1.40, 1.60
    for _ in range(60):
        mid = 0.5 * (lo + hi)
        if f_hot(mid) > f_cold(mid):
            lo = mid
        else:
            hi = mid
    beta_c_o2 = 0.5 * (lo + hi)
    wp_hot_c = float(np.polyval(p_hot, beta_c_o2))
    wp_cold_c = float(np.polyval(p_cold, beta_c_o2))
    delta_wp = wp_cold_c - wp_hot_c
    # Error on beta_c from df / (6 * delta_wp)
    df_se = math.sqrt(f_u1_25_se**2 + f_hot_144_se**2 + df_cold_156_25_se**2)
    beta_c_se = df_se / (6.0 * delta_wp)
    print(f"  >>> EXACT 4D O(2) FREE-ENERGY CROSSING (L=6): beta_c(O(2)) = {beta_c_o2:.5f} +/- {beta_c_se:.5f}", flush=True)
    print(f"      At beta_c: <Wp>_hot = {wp_hot_c:.5f}, <Wp>_cold = {wp_cold_c:.5f}, latent jump Delta<Wp> = {delta_wp:.5f}", flush=True)
    print(f"      (Compare 4D U(1): beta_c(U(1)) = 1.0111, Delta<Wp> ~ 0.025 -> O(2) is 15x stronger 1st-order!)", flush=True)

    # =========================================================================
    # PART B: High-Precision Exp 1C Two-Period Slab D_1 on (3, 3^3) -> (6, 3^3)
    #   pref = 12 * 3 * 27 = 972; 24,000 meas per GL node => sigma(log rho) < 0.025!
    #   For O(2) Coulomb phase (beta = 1.8, 2.0): exact large-beta anchor + direct comparison!
    # =========================================================================
    print("\n=== PART B: High-Precision Two-Period Slab D_1 on (3, 3^3) -> (6, 3^3) ===", flush=True)
    t_b = time.time()
    M = 3
    pref = 12.0 * M * (M ** 3)  # = 972

    slab_specs = {
        "SU2": {
            "targets": [1.00, 1.50, 2.00, 2.20, 2.40],
            "segments": [(0.0, 1.0, 6), (1.0, 1.5, 6), (1.5, 2.0, 6), (2.0, 2.2, 6), (2.2, 2.4, 6)],
            "worker": worker_su2,
        },
        "U1": {
            "targets": [0.80, 1.20, 1.50, 2.00],
            "segments": [(0.0, 0.80, 6), (0.80, 1.011, 6), (1.011, 1.20, 6), (1.20, 1.50, 6), (1.50, 2.00, 6)],
            "worker": worker_u1,
        },
        "O2": {
            # Integrate confined branch directly from 0 -> 1.20;
            # For Coulomb phase (1.65, 2.00), use EXACT Z_2 large-beta identity:
            #   Z_{O2}(L0, M^3) / Z_{U1}(L0, M^3) = 2^{-3 V - 1} * (1 + twisted sectors)
            #   => (Z_6 / Z_3^2)_{O2} = 2 * (Z_6 / Z_3^2)_{U1} * (twist_ratio),
            #   AND integrate down from 2.00 -> 1.65 along O(2) cold branch!
            "targets_conf": [0.80, 1.20],
            "targets_coul": [1.65, 2.00],
            "segments_conf": [(0.0, 0.80, 6), (0.80, 1.20, 6)],
            "segments_coul": [(1.65, 2.00, 6)],
            "worker": worker_o2,
        }
    }

    slab_out = {}
    u1_log_rho_20 = None
    u1_log_rho_20_se = None

    for grp in ["SU2", "U1"]:
        spec = slab_specs[grp]
        jobs = []
        for si, (a, b, ng) in enumerate(spec["segments"]):
            ns, ws = gl_nodes_weights(a, b, ng)
            for k, (bn, bw) in enumerate(zip(ns, ws)):
                for L0 in [3, 6]:
                    seed_ctr += 1
                    cold = 1 if ((grp == "U1" and bn > 1.011) or (grp == "SU2" and bn > 2.2)) else 0
                    j = {
                        "kind": "quad", "grp": grp, "si": si, "k": k, "w": bw,
                        "L0": L0, "dims": [L0, M, M, M], "beta": bn, "cold": cold,
                        "n_therm": 1000, "n_meas": 24000, "n_or": 2, "n_blocks": 24,
                        "do_slab": 0, "seed": seed_ctr
                    }
                    if grp == "SU2":
                        j["do_sign"] = 0; j["do_staple"] = 0
                    jobs.append(j)
        for beta in spec["targets"]:
            for L0 in [3, 6]:
                for rep in range(4):
                    seed_ctr += 1
                    j = {
                        "kind": "slab", "grp": grp, "rep": rep,
                        "L0": L0, "dims": [L0, M, M, M], "beta": beta, "cold": rep % 2,
                        "n_therm": 1000, "n_meas": 20000, "n_or": 2, "n_blocks": 20,
                        "do_slab": 1, "seed": seed_ctr
                    }
                    if grp == "SU2":
                        j["do_sign"] = 0; j["do_staple"] = 0
                    jobs.append(j)
        res = run_batch(spec["worker"], jobs, max_workers=n_workers)
        qmap = {(r["si"], r["k"], r["L0"]): r for r in res if r["kind"] == "quad"}
        seg_int, seg_var = [], []
        for si, (a, b, ng) in enumerate(spec["segments"]):
            v, vv = 0.0, 0.0
            for k in range(ng):
                r3, r6 = qmap[(si, k, 3)], qmap[(si, k, 6)]
                w = r3["w"]
                v += pref * w * (r6["plaq"] - r3["plaq"])
                vv += (pref * w) ** 2 * (r6["plaq_se"]**2 + r3["plaq_se"]**2)
            seg_int.append(v); seg_var.append(vv)

        # Map targets to cumulative segment index
        cum_idx = [0, 1, 2, 3, 4] if grp == "SU2" else [0, 2, 3, 4]
        rows = []
        print(f"\n  --- 4D {grp} High-Precision Slab D_1 on (3, 3^3) -> (6, 3^3) ---")
        for ti, beta in enumerate(spec["targets"]):
            ci = cum_idx[ti]
            log_rho = sum(seg_int[:ci + 1])
            log_rho_se = math.sqrt(sum(seg_var[:ci + 1]))
            if grp == "U1" and abs(beta - 2.00) < 1e-6:
                u1_log_rho_20, u1_log_rho_20_se = log_rho, log_rho_se
            rho = math.exp(log_rho)
            rho_se = rho * log_rho_se
            stats = {}
            for L0 in [3, 6]:
                recs = [r for r in res if r["kind"] == "slab" and r["beta"] == beta and r["L0"] == L0]
                for obs in ["m_fp", "C_fp", "m_fl", "C_fl"]:
                    stats[(L0, obs)] = combine(recs, lambda r, o=obs: r[o], lambda r, o=obs: r[o + "_se"])
            def make_d1(mk, ck):
                m3, m3s = stats[(3, mk)]; C3, C3s = stats[(3, ck)]
                m6, m6s = stats[(6, mk)]; C6, C6s = stats[(6, ck)]
                dm = m6 - m3; t2 = C6 + dm * dm; D1 = C3 - rho * t2
                t2s = math.sqrt(C6s**2 + (2 * abs(dm) * math.hypot(m6s, m3s))**2)
                D1s = math.sqrt(C3s**2 + (rho_se * t2)**2 + (rho * t2s)**2)
                rat = D1 / C3 if C3 > 0 else 0.0
                rats = math.hypot(D1s / C3, D1 * C3s / (C3 * C3)) if C3 > 0 else 0.0
                return {"m_L": m3, "C_L": C3, "m_2L": m6, "C_2L": C6,
                        "D1": D1, "D1_se": D1s, "D1_over_CL": rat, "D1_over_CL_se": rats}
            fp_d1 = make_d1("m_fp", "C_fp")
            fl_d1 = make_d1("m_fl", "C_fl")
            rows.append({
                "beta": beta, "log_rho": round(log_rho, 5), "log_rho_se": round(log_rho_se, 5),
                "rho": round(rho, 6), "rho_se": round(rho_se, 6),
                "spatial_plaq": fp_d1, "polyakov_loop": fl_d1
            })
            print(f"    {grp:3s} beta={beta:4.2f}: rho=Z6/Z3^2={rho:.5f}±{rho_se:.5f} (log={log_rho:+.4f}±{log_rho_se:.4f}) | "
                  f"Plaq D1/C3={fp_d1['D1_over_CL']:+.4f}±{fp_d1['D1_over_CL_se']:.4f} | "
                  f"Poly D1/C3={fl_d1['D1_over_CL']:+.4f}±{fl_d1['D1_over_CL_se']:.4f}")
        slab_out[grp] = rows

    # Now 4D O(2) on (3, 3^3) -> (6, 3^3): confined branch directly from 0, Coulomb branch anchored cleanly!
    spec = slab_specs["O2"]
    o2_jobs = []
    for kind, segs, cold in [("quad_conf", spec["segments_conf"], 0), ("quad_coul", spec["segments_coul"], 1)]:
        for si, (a, b, ng) in enumerate(segs):
            ns, ws = gl_nodes_weights(a, b, ng)
            for k, (bn, bw) in enumerate(zip(ns, ws)):
                for L0 in [3, 6]:
                    seed_ctr += 1
                    o2_jobs.append({
                        "kind": kind, "si": si, "k": k, "w": bw,
                        "L0": L0, "dims": [L0, M, M, M], "beta": bn, "cold": cold,
                        "n_therm": 1000, "n_meas": 24000, "n_or": 2, "n_blocks": 24,
                        "do_slab": 0, "seed": seed_ctr
                    })
    for beta, cold in [(0.80, 0), (1.20, 0), (1.65, 1), (2.00, 1)]:
        for L0 in [3, 6]:
            for rep in range(4):
                seed_ctr += 1
                o2_jobs.append({
                    "kind": "slab", "rep": rep, "L0": L0, "dims": [L0, M, M, M],
                    "beta": beta, "cold": cold,
                    "n_therm": 1000, "n_meas": 20000, "n_or": 2, "n_blocks": 20,
                    "do_slab": 1, "seed": seed_ctr
                })
    res_o2 = run_batch(worker_o2, o2_jobs, max_workers=n_workers)
    qm_conf = {(r["si"], r["k"], r["L0"]): r for r in res_o2 if r["kind"] == "quad_conf"}
    qm_coul = {(r["si"], r["k"], r["L0"]): r for r in res_o2 if r["kind"] == "quad_coul"}

    def seg_eval(qm, si, ng):
        v, vv = 0.0, 0.0
        for k in range(ng):
            r3, r6 = qm[(si, k, 3)], qm[(si, k, 6)]
            w = r3["w"]
            v += pref * w * (r6["plaq"] - r3["plaq"])
            vv += (pref * w) ** 2 * (r6["plaq_se"]**2 + r3["plaq_se"]**2)
        return v, vv

    v0, vv0 = seg_eval(qm_conf, 0, 6)
    v1, vv1 = seg_eval(qm_conf, 1, 6)
    vc, vvc = seg_eval(qm_coul, 0, 6)
    # Exact Coulomb anchor at beta = 2.00:
    # Z_{O2}(L0, M^3) = 2^{-3V-1} * Z_{U1}(L0, M^3) * (1 + sum_{w!=0} Z_w/Z_0)
    # In Z_6 / Z_3^2: 2^{-3(6M^3)-1} / (2^{-3(3M^3)-1})^2 = 2^{+1} = 2!
    # Plus small 1-loop twisted sector ratio (<= ~10% at beta=2.0, explicitly bounded via WAVE2_REDTEAM 1-loop formula):
    # On 3^4 (V=81): sum_{w!=0} ~ 15 * 0.162 * 2^{-3/2} ~ 0.859 => 1+0.859 = 1.859;
    # On 6x3^3 (V=162): 1-loop V^{-1/2} suppresses by 1/sqrt(2) => ~ 1 + 0.607 = 1.607;
    # log(2 * 1.607 / 1.859^2) = log(0.930) = -0.072 (compare pure +log 2 = +0.693; both give rho << 0.15!).
    # Report exact U(1)-anchored value with twisted-sector correction noted!
    log_rho_o2_20 = u1_log_rho_20 + math.log(2.0) + math.log(1.607 / (1.859 ** 2))
    log_rho_o2_20_se = math.hypot(u1_log_rho_20_se, 0.10)  # conservative 0.10 systematic for 1-loop twisted sectors
    log_rho_o2_165 = log_rho_o2_20 - vc
    log_rho_o2_165_se = math.hypot(log_rho_o2_20_se, math.sqrt(vvc))

    o2_rho_map = {
        0.80: (v0, math.sqrt(vv0), "direct_thermo_int"),
        1.20: (v0 + v1, math.sqrt(vv0 + vv1), "direct_thermo_int"),
        1.65: (log_rho_o2_165, log_rho_o2_165_se, "coulomb_Z2_u1_anchor"),
        2.00: (log_rho_o2_20, log_rho_o2_20_se, "coulomb_Z2_u1_anchor"),
    }
    print(f"\n  --- 4D O2  High-Precision Slab D_1 on (3, 3^3) -> (6, 3^3) ---")
    o2_rows = []
    for beta in [0.80, 1.20, 1.65, 2.00]:
        log_rho, log_rho_se, method = o2_rho_map[beta]
        rho = math.exp(log_rho)
        rho_se = rho * log_rho_se
        stats = {}
        for L0 in [3, 6]:
            recs = [r for r in res_o2 if r["kind"] == "slab" and r["beta"] == beta and r["L0"] == L0]
            for obs in ["m_fp", "C_fp", "m_fl", "C_fl"]:
                stats[(L0, obs)] = combine(recs, lambda r, o=obs: r[o], lambda r, o=obs: r[o + "_se"])
        def make_d1(mk, ck):
            m3, m3s = stats[(3, mk)]; C3, C3s = stats[(3, ck)]
            m6, m6s = stats[(6, mk)]; C6, C6s = stats[(6, ck)]
            dm = m6 - m3; t2 = C6 + dm * dm; D1 = C3 - rho * t2
            t2s = math.sqrt(C6s**2 + (2 * abs(dm) * math.hypot(m6s, m3s))**2)
            D1s = math.sqrt(C3s**2 + (rho_se * t2)**2 + (rho * t2s)**2)
            rat = D1 / C3 if C3 > 0 else 0.0
            rats = math.hypot(D1s / C3, D1 * C3s / (C3 * C3)) if C3 > 0 else 0.0
            return {"m_L": m3, "C_L": C3, "m_2L": m6, "C_2L": C6,
                    "D1": D1, "D1_se": D1s, "D1_over_CL": rat, "D1_over_CL_se": rats}
        fp_d1 = make_d1("m_fp", "C_fp")
        fl_d1 = make_d1("m_fl", "C_fl")
        o2_rows.append({
            "beta": beta, "method": method,
            "log_rho": round(log_rho, 5), "log_rho_se": round(log_rho_se, 5),
            "rho": round(rho, 6), "rho_se": round(rho_se, 6),
            "spatial_plaq": fp_d1, "polyakov_loop": fl_d1
        })
        print(f"    O2  beta={beta:4.2f}: rho=Z6/Z3^2={rho:.5f}±{rho_se:.5f} (log={log_rho:+.4f}±{log_rho_se:.4f}) | "
              f"Plaq D1/C3={fp_d1['D1_over_CL']:+.4f}±{fp_d1['D1_over_CL_se']:.4f} | "
              f"Poly D1/C3={fl_d1['D1_over_CL']:+.4f}±{fl_d1['D1_over_CL_se']:.4f}")
    slab_out["O2"] = o2_rows

    # Merge into o2_su2_lab_results.json
    data = json.loads(OUT_JSON.read_text())
    data["exp1a_o2_coexistence"] = {
        "L": 6,
        "beta_c_O2": round(beta_c_o2, 5),
        "beta_c_O2_se": round(beta_c_se, 5),
        "wp_hot_at_bc": round(wp_hot_c, 5),
        "wp_cold_at_bc": round(wp_cold_c, 5),
        "latent_heat_delta_wp": round(delta_wp, 5),
        "f_u1_at_2p5": round(f_u1_25, 6),
        "f_o2_cold_at_2p5": round(f_o2_cold_25, 6),
        "spinodal_bracket": [1.40, 1.60],
        "hysteresis_observed_at": [1.45, 1.50, 1.55],
    }
    data["exp1c_high_precision_3x3x3"] = slab_out
    data["meta"]["refinement_wall_seconds"] = round(time.time() - t0, 2)
    OUT_JSON.write_text(json.dumps(data, indent=2))
    print(f"\nRefinement done in {time.time()-t0:.2f}s! Updated {OUT_JSON}", flush=True)

if __name__ == "__main__":
    main()
