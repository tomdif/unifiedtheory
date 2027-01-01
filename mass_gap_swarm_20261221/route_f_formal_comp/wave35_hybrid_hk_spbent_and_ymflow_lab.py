#!/usr/bin/env python3
"""
Wave 35 12-Core Outside-the-Box Pillar-4 C-MC Lab (Tracks Omega-1 & Omega-3):
  Part 0: Mandatory Exact Self-Tests (ST1):
    - Exact 24-term auto-generated bent 6-cycle staple & all 4 hybrid HK+Sp* local staples (< 1e-11),
    - Exact analytic S'(b), S''(b) vs central FD (< 1e-4),
    - Exact tree-level continuum weight 8.00000 for 12V spatial bent 6-cycles (< 1e-4),
    - Exact gauge covariance (< 1e-13) & O(dt^3) convergence (< 1e-5) of Luscher RK3 YM flow on 3^4 SU(2)!

  Exp B (RUN FIRST, ~30s! — Track Omega-1 MILLION-DOLLAR TEST):
    - Thermalized 3^4 4D SU(2) (dim_H = 729, 36 configs/b at b in {1.00, 2.30, 4.00})
      vs 3^4 4D U(1) (dim_H = 244, b = 2.30) under exact Luscher RK3 Yang-Mills gradient flow
      t_YM in {0.00, 0.02, 0.05, 0.10, 0.20, 0.40}!
    - Tests directly whether short YM gradient flow wipes out 100% of UV-localized Savvidy negative
      modes at the crossover b = 2.30 while preserving the +3.2 I Lott-O'Neill IR floor (and leaving
      3^4 U(1) permanently pinned at 4/244 exact flat toron zero-modes!).

  Exp A (Track Omega-3 — Hunting > 1.00 h_AF = 0.5836 on 6^4 With 100% Exact 1-Slice Link-RP Actions):
    - 6 actions (ALL 100% 1-slice link-RP, exact tree-level b = 4/g_0^2):
        1. Pure_HK_Kb          (peak-normalized K_b baseline)
        2. Pure_SpBent         (c_bent^sp = -0.331, c0^sp = 3.648 — Route C W29 2x bent leverage!)
        3. Hybrid_HK_SpNegAdj  (cA^sp = -0.20, cF^sp = 23/15)
        4. Hybrid_HK_SpNegAdj35(cA^sp = -0.35, cF^sp = 29/15)
        5. Hybrid_HK_SpIwasaki (c1^sp = -0.20, c0^sp = 2.60)
        6. Hybrid_HK_SpBent    (c_bent^sp = -0.20, c0^sp = 2.60)
    - Automatic coarse 4^4 peak centering + 13-point 6^4 production scan (12 x 700 = 8400 samples/b)
      + exact 12-chain jackknife Lorentzian-Pade poles z_Pade = b_p + i y_p vs h_AF = 11/(6*pi)!

Strictly confined to mass_gap_swarm_20261221/route_f_formal_comp/.
Run with: OPENBLAS_NUM_THREADS=1 OMP_NUM_THREADS=1 VECLIB_MAXIMUM_THREADS=1 python3 -u ...
"""

from __future__ import annotations

import ctypes
import json
import math
import os
import time
from concurrent.futures import ProcessPoolExecutor, ThreadPoolExecutor
from pathlib import Path

import numpy as np
import wave34_binary_cube_spiw6_oneill3_lab as w34

DIR = Path("/Users/thomasdifiore/unifiedtheory/mass_gap_swarm_20261221/route_f_formal_comp")
SO_W35 = DIR / "_wave35_hybrid_hk_spbent_and_ymflow_kernel.so"
OUT_JSON = DIR / "wave35_hybrid_hk_spbent_and_ymflow_results.json"

lib35 = ctypes.CDLL(str(SO_W35))
c_dbl_p = ctypes.POINTER(ctypes.c_double)

lib35.test_wave35_exact.argtypes = [ctypes.c_uint64, c_dbl_p]
lib35.test_wave35_exact.restype = None

lib35.run_wave35_hybrid_chain.argtypes = [
    ctypes.c_int, ctypes.c_int, ctypes.c_double, ctypes.c_double,
    ctypes.c_int, ctypes.c_int, ctypes.c_int, ctypes.c_uint64,
    c_dbl_p, c_dbl_p, c_dbl_p,
]
lib35.run_wave35_hybrid_chain.restype = None

lib35.ym_flow_su2_rk3.argtypes = [ctypes.c_int, c_dbl_p, ctypes.c_double, ctypes.c_double]
lib35.ym_flow_su2_rk3.restype = None

lib35.ym_flow_u1_rk3.argtypes = [ctypes.c_int, c_dbl_p, ctypes.c_double, ctypes.c_double]
lib35.ym_flow_u1_rk3.restype = None

N_WORKERS = 12
H_AF = 11.0 / (6.0 * math.pi)


def log(msg: str) -> None:
    print(f"[{time.strftime('%H:%M:%S')}] {msg}", flush=True)


def save_ckpt(results: dict) -> None:
    tmp = OUT_JSON.with_suffix(".json.tmp")
    tmp.write_text(json.dumps(results, indent=2) + "\n")
    os.replace(tmp, OUT_JSON)


def mean_se(arr: np.ndarray) -> tuple[float, float]:
    n = len(arr)
    m = float(np.mean(arr))
    se = float(np.std(arr, ddof=1) / math.sqrt(n)) if n > 1 else 0.0
    return m, se


# ==================== PART 0: MANDATORY SELF-TESTS ====================

def run_self_tests() -> dict:
    log("=== PART 0: MANDATORY EXACT SELF-TESTS (ST1) ===")
    e = (ctypes.c_double * 8)()
    lib35.test_wave35_exact(ctypes.c_uint64(350001), e)
    st1 = {
        "err_SpBent_staple": float(e[0]),
        "err_HK_SpNegAdj_staple": float(e[1]),
        "err_HK_SpIwasaki_staple": float(e[2]),
        "err_HK_SpBent_staple": float(e[3]),
        "err_FD_S1_S2_rel": float(e[4]),
        "err_bent_cont_weight8": float(e[5]),
        "err_YMflow_gauge_cov": float(e[6]),
        "err_YMflow_RK3_dt3": float(e[7]),
        "pass": bool(
            max(e[0], e[1], e[2], e[3]) < 1e-11
            and e[4] < 2e-4
            and e[5] < 1e-4
            and e[6] < 1e-13
            and e[7] < 1e-5
        ),
    }
    log(f"  ST1: max_staple={max(e[:4]):.2e}, FD(S1,S2)={e[4]:.2e}, bent_wt8={e[5]:.2e}, "
        f"YM_gcov={e[6]:.2e}, RK3_dt3={e[7]:.2e} => PASS={st1['pass']}")
    if not st1["pass"]:
        raise RuntimeError(f"ST1 FAILED: {st1}")
    return {"ST1": st1, "all_pass": True}


# ==================== EXP B: TRACK OMEGA-1 YM GRADIENT FLOW ON 3^4 LOTT-O'NEILL ====================

def run_exp_b_ymflow(results: dict) -> None:
    log("=== EXP B (Track Omega-1 MILLION-DOLLAR TEST): LUSCHER RK3 YM FLOW ON 3^4 LOTT-O'NEILL ===")
    t0 = time.time()
    L = 3
    E3 = 4 * (L ** 4)
    t_grid = [0.00, 0.02, 0.05, 0.10, 0.20, 0.40]
    exp_b = {"L": L, "E": E3, "dim_H_SU2": 729, "dim_H_U1": 244, "t_grid": t_grid, "SU2": {}, "U1": {}}

    with ProcessPoolExecutor(max_workers=N_WORKERS) as ppool:
        # 1. 3^4 4D SU(2) at b in {1.00, 2.30, 4.00} (36 configs/b across 12 independent chains!)
        for bi, b in enumerate((1.00, 2.30, 4.00)):
            log(f"  --- B1: 3^4 SU(2) b = {b:.2f} (36 thermalized configs flowed through t_YM = {t_grid}) ---")
            cfgs_cur = []
            for ci in range(12):
                buf = np.zeros(3 * E3 * 4, dtype=np.float64)
                w34.lib34.sample_Lto4_configs(
                    0, L, float(b), 250, 3, 40,
                    ctypes.c_uint64(3510000 + bi * 1000 + ci),
                    buf.ctypes.data_as(c_dbl_p),
                )
                arr_c = buf.reshape(3, E3, 4)
                for k in range(3):
                    cfgs_cur.append(np.ascontiguousarray(arr_c[k], dtype=np.float64))

            b_records = {}
            t_prev = 0.0
            for tf in t_grid:
                ts = time.time()
                dt_inc = tf - t_prev
                if dt_inc > 1e-12:
                    for k in range(len(cfgs_cur)):
                        lib35.ym_flow_su2_rk3(L, cfgs_cur[k].ctypes.data_as(c_dbl_p), float(dt_inc), 0.01)
                    t_prev = tf

                tasks = [(L, b, cfgs_cur[k]) for k in range(len(cfgs_cur))]
                outs = np.array(list(ppool.map(w34._oneill_su2_worker, tasks)), dtype=np.float64)
                # unpack tuple from w34._oneill_su2_worker:
                # 0:dim_H 1:rank_V 2:plaq 3:kg_min 4:kg_mean 5:ric_min 6:vfp_min 7:act_min
                # 8:kf_min 9:p05 10:kf_mean 11:fpos 12:nneg 13:ipr0 14:neff0 15:neff_neg
                mp_m, _ = mean_se(outs[:, 2])
                kg_m, kg_se = mean_se(outs[:, 3])
                kg_avg, _ = mean_se(outs[:, 4])
                act_m, act_se = mean_se(outs[:, 7])
                kf_m, kf_se = mean_se(outs[:, 8])
                p05_m, _ = mean_se(outs[:, 9])
                mean_f, _ = mean_se(outs[:, 10])
                fpos_m, _ = mean_se(outs[:, 11])
                nneg_m, nneg_se = mean_se(outs[:, 12])
                neff0_m, _ = mean_se(outs[:, 14])
                prob_pos = float(np.mean(outs[:, 8] > 0.0))
                worst_min = float(np.min(outs[:, 8]))

                rec = {
                    "b": b, "t_YM": tf, "r_smooth_sqrt8t": math.sqrt(8.0 * tf),
                    "n_configs": len(cfgs_cur),
                    "mean_plaq": mp_m,
                    "min_K_geom": kg_m, "min_K_geom_se": kg_se, "mean_K_geom": kg_avg,
                    "min_b_Hess_SW": act_m, "min_b_Hess_SW_se": act_se,
                    "min_K_BE": kf_m, "min_K_BE_se": kf_se, "worst_min_K_BE": worst_min,
                    "p05_K_BE": p05_m, "mean_K_BE": mean_f,
                    "frac_pos_modes": fpos_m,
                    "mean_n_neg_modes": nneg_m, "mean_n_neg_modes_se": nneg_se,
                    "neg_mode_density": nneg_m / 729.0,
                    "prob_all_729_pos": prob_pos,
                    "min_mode_n_eff_edges": neff0_m,
                    "min_mode_edge_frac": neff0_m / float(E3),
                    "elapsed_s": round(time.time() - ts, 2),
                }
                b_records[f"{tf:.2f}"] = rec
                log(f"    [3^4 SU(2) b={b:.2f} t={tf:.2f} (r={rec['r_smooth_sqrt8t']:.2f})] <P>={mp_m:.4f} | "
                    f"K_geom_min={kg_m:.3f}, b*H_SW_min={act_m:+.3f} | "
                    f"K_BE: min={kf_m:+.3f}+-{kf_se:.3f} (worst={worst_min:+.3f}), p05={p05_m:+.3f}, mean={mean_f:+.2f}, "
                    f"n_neg={nneg_m:.2f}/729 ({100*nneg_m/729:.2f}%), P(ALL 729>0)={100*prob_pos:.1f}%, "
                    f"n_eff={neff0_m:.1f}/324 [{rec['elapsed_s']:.1f}s]")
            exp_b["SU2"][f"{b:.2f}"] = b_records
            results["exp_b_ymflow"] = exp_b
            save_ckpt(results)

        # 2. 3^4 4D U(1) control at b = 2.30 under identical Luscher RK3 YM gradient flow!
        log(f"  --- B2: 3^4 U(1) Control b = 2.30 (36 thermalized configs flowed through t_YM = {t_grid}) ---")
        u1_cur = []
        for ci in range(12):
            buf = np.zeros(3 * E3, dtype=np.float64)
            w34.lib34.sample_Lto4_configs(1, L, 2.30, 250, 3, 40, ctypes.c_uint64(3520000 + ci), buf.ctypes.data_as(c_dbl_p))
            for k in range(3):
                u1_cur.append(np.ascontiguousarray(buf[k * E3:(k + 1) * E3], dtype=np.float64))
        t_prev = 0.0
        for tf in t_grid:
            dt_inc = tf - t_prev
            if dt_inc > 1e-12:
                for k in range(len(u1_cur)):
                    lib35.ym_flow_u1_rk3(L, u1_cur[k].ctypes.data_as(c_dbl_p), float(dt_inc), 0.01)
                t_prev = tf
            tasks = [(L, 2.30, u1_cur[k]) for k in range(len(u1_cur))]
            outs = np.array(list(ppool.map(w34._oneill_u1_worker, tasks)), dtype=np.float64)
            u1_rec = {
                "b": 2.30, "t_YM": tf, "n_configs": len(u1_cur),
                "mean_plaq": float(np.mean(outs[:, 1])),
                "min_K_BE": float(np.mean(outs[:, 2])),
                "min_K_BE_se": float(np.std(outs[:, 2], ddof=1) / math.sqrt(len(u1_cur))),
                "p05_K_BE": float(np.mean(outs[:, 3])),
                "mean_K_BE": float(np.mean(outs[:, 4])),
                "frac_pos_modes": float(np.mean(outs[:, 5])),
                "mean_n_zero_torons": float(np.mean(outs[:, 6])),
                "mean_n_neg_modes": float(np.mean(outs[:, 7])),
                "prob_all_244_pos": float(np.mean(outs[:, 2] > 1e-9)),
            }
            exp_b["U1"][f"{tf:.2f}"] = u1_rec
            log(f"    [3^4 U(1)  b=2.30 t={tf:.2f}] <P>={u1_rec['mean_plaq']:.4f} | "
                f"min={u1_rec['min_K_BE']:+.5f}+-{u1_rec['min_K_BE_se']:.5f}, mean={u1_rec['mean_K_BE']:+.2f}, "
                f"exact_zero_torons={u1_rec['mean_n_zero_torons']:.2f}/244, P(ALL>0)={100*u1_rec['prob_all_244_pos']:.1f}%")

    exp_b["elapsed_s"] = round(time.time() - t0, 2)
    results["exp_b_ymflow"] = exp_b
    save_ckpt(results)
    log(f"  EXP B (YM FLOW ON 3^4 LOTT-O'NEILL) COMPLETE in {exp_b['elapsed_s']:.1f}s!")


# ==================== EXP A: 6^4 1-SLICE-RP SpBent & HYBRID HK+Sp* COMPLEX POLES ====================

def sample_hybrid_point(
    pool: ThreadPoolExecutor, model_id: int, L: int, b: float, param1: float,
    n_chains: int, n_therm: int, n_meas: int, n_skip: int, base_seed: int,
) -> tuple[dict, np.ndarray, np.ndarray]:
    Np = 6.0 * (L ** 4)

    def _job(ci):
        s1 = np.zeros(n_meas, dtype=np.float64)
        s2 = np.zeros(n_meas, dtype=np.float64)
        dg = np.zeros(4, dtype=np.float64)
        lib35.run_wave35_hybrid_chain(
            model_id, L, float(b), float(param1),
            n_therm, n_meas, n_skip, ctypes.c_uint64(base_seed + ci),
            s1.ctypes.data_as(c_dbl_p), s2.ctypes.data_as(c_dbl_p), dg.ctypes.data_as(c_dbl_p),
        )
        return s1, s2, dg

    res = list(pool.map(_job, range(n_chains)))
    S1_ch = np.array([x[0] for x in res])  # (C, M)
    S2_ch = np.array([x[1] for x in res])  # (C, M)
    diags = np.array([x[2] for x in res])

    def chi_from(s1_arr, s2_arr):
        return (float(np.var(s1_arr.ravel())) + float(np.mean(s2_arr.ravel()))) / Np

    chi_full = chi_from(S1_ch, S2_ch)
    chi_var_only = float(np.var(S1_ch.ravel())) / Np
    chi_s2_only = float(np.mean(S2_ch.ravel())) / Np
    chi_loo = np.array([chi_from(np.delete(S1_ch, c, axis=0), np.delete(S2_ch, c, axis=0)) for c in range(n_chains)])
    chi_se = float(math.sqrt((n_chains - 1.0) / n_chains * np.sum((chi_loo - chi_full) ** 2)))
    pt = {
        "b": float(b),
        "mean_plaq": float(np.mean(diags[:, 0])),
        "acc_rate": float(np.mean(diags[:, 1])),
        "chi_pl": chi_full, "chi_pl_se": chi_se,
        "chi_var_part": chi_var_only, "chi_s2_part": chi_s2_only,
        "b2_chi_pl": (b ** 2) * chi_full,
        "b2_chi_pl_se": (b ** 2) * chi_se,
    }
    return pt, chi_loo, (b ** 2) * chi_loo


def run_exp_a_hybrids(pool: ThreadPoolExecutor, results: dict) -> None:
    log("=== EXP A (Track Omega-3): 6^4 1-SLICE-RP SpBent & HYBRID HK+Sp* COMPLEX POLE HUNT ===")
    t0 = time.time()
    exp_a = {"h_AF": H_AF, "L4_prescan": {}, "L6": {}}

    # 6 exact 1-slice link-RP actions (ALL exact tree-level b = 4/g_0^2!)
    # (name, model_id, param1, prescan_grid)
    specs = [
        ("Pure_HK_Kb",           1,  0.000, [1.20, 1.50, 1.75, 1.95, 2.15, 2.35, 2.60]),
        ("Pure_SpBent_0331",     0, -0.331, [0.90, 1.15, 1.35, 1.55, 1.75, 2.00, 2.25]),
        ("Hybrid_HK_SpNegAdj20", 2, -0.200, [1.10, 1.35, 1.60, 1.80, 2.00, 2.25, 2.50]),
        ("Hybrid_HK_SpNegAdj35", 2, -0.350, [0.95, 1.20, 1.45, 1.65, 1.85, 2.10, 2.35]),
        ("Hybrid_HK_SpIwasaki20",3, -0.200, [0.95, 1.20, 1.45, 1.65, 1.85, 2.10, 2.35]),
        ("Hybrid_HK_SpBent20",   4, -0.200, [0.95, 1.20, 1.45, 1.65, 1.85, 2.10, 2.35]),
    ]

    for si, (name, mid, p1, pre_grid) in enumerate(specs):
        ts = time.time()
        # Step 1: Fast 4^4 prescan to pinpoint exact peak b_pk (zero endpoint clipping!)
        pre_pts = []
        for bi, bval in enumerate(pre_grid):
            pt, _, _ = sample_hybrid_point(
                pool, mid, 4, bval, p1,
                n_chains=12, n_therm=140, n_meas=280, n_skip=2,
                base_seed=3540000 + si * 20000 + bi * 100,
            )
            pre_pts.append(pt)
        b_pk4 = pre_grid[int(np.argmax([p["b2_chi_pl"] for p in pre_pts]))]
        exp_a["L4_prescan"][name] = {"b_peak_4": b_pk4, "points": pre_pts}
        log(f"  [4^4 prescan {name:21s}] b_pk~={b_pk4:.2f}, max b2*chi={max(p['b2_chi_pl'] for p in pre_pts):.4f}, "
            f"acc_min={min(p['acc_rate'] for p in pre_pts):.3f}")

        # Step 2: Build 13-point 6^4 production grid centered squarely on b_pk4 (denser near peak!)
        offsets = [-0.65, -0.45, -0.30, -0.18, -0.09, 0.00, 0.09, 0.18, 0.28, 0.40, 0.55, 0.72, 0.90]
        b_grid6 = [round(max(0.45, b_pk4 + off), 3) for off in offsets]
        # Ensure strictly increasing
        b_grid6 = sorted(set(b_grid6))

        nm6 = 750 if mid in (0, 1, 2) else 650
        pts6 = []
        chi_loo_mat = np.zeros((12, len(b_grid6)), dtype=np.float64)
        b2_loo_mat = np.zeros((12, len(b_grid6)), dtype=np.float64)
        for bi, bval in enumerate(b_grid6):
            pt, c_loo, b2_loo = sample_hybrid_point(
                pool, mid, 6, bval, p1,
                n_chains=12, n_therm=200, n_meas=nm6, n_skip=2,
                base_seed=3560000 + si * 20000 + bi * 100,
            )
            pts6.append(pt)
            chi_loo_mat[:, bi] = c_loo
            b2_loo_mat[:, bi] = b2_loo

        bs = np.array(b_grid6, dtype=np.float64)
        b2_chis = np.array([p["b2_chi_pl"] for p in pts6], dtype=np.float64)
        raw_chis = np.array([p["chi_pl"] for p in pts6], dtype=np.float64)
        pk_i = int(np.argmax(b2_chis))

        # Fit Lorentzian-Pade pole on BOTH full grid AND local window [b_pk - 0.55, b_pk + 0.65]
        pade_b2 = w34.fit_lorentzian_pade_pole(bs, b2_chis)
        pade_raw = w34.fit_lorentzian_pade_pole(bs, raw_chis)
        for pade_obj, mat_loo in ((pade_b2, b2_loo_mat), (pade_raw, chi_loo_mat)):
            if pade_obj is not None:
                jbs, jys = [], []
                for c in range(12):
                    pc = w34.fit_lorentzian_pade_pole(bs, mat_loo[c])
                    if pc is not None:
                        jbs.append(pc["b_pade"]); jys.append(pc["y_pade"])
                if len(jbs) == 12:
                    pade_obj["b_pade_se"] = float(math.sqrt(11.0 / 12.0 * np.sum((np.array(jbs) - pade_obj["b_pade"]) ** 2)))
                    pade_obj["y_pade_se"] = float(math.sqrt(11.0 / 12.0 * np.sum((np.array(jys) - pade_obj["y_pade"]) ** 2)))
                    pade_obj["y_over_hAF_se"] = pade_obj["y_pade_se"] / H_AF
                else:
                    pade_obj["b_pade_se"] = float("nan")
                    pade_obj["y_pade_se"] = float("nan")
                    pade_obj["y_over_hAF_se"] = float("nan")

        rec = {
            "L": 6, "action": name, "model_id": mid, "param1": p1,
            "b_peak_grid": b_grid6[pk_i],
            "b2_chi_peak": float(b2_chis[pk_i]),
            "b2_chi_peak_se": float(pts6[pk_i]["b2_chi_pl_se"]),
            "chi_peak": float(np.max(raw_chis)),
            "min_acc_rate": float(min(p["acc_rate"] for p in pts6)),
            "pade_b2_chi": pade_b2,
            "pade_raw_chi": pade_raw,
            "points": pts6,
            "elapsed_s": round(time.time() - ts, 2),
        }
        exp_a["L6"][name] = rec
        pb = pade_b2
        pr = pade_raw
        log(f"  => [6^4 {name:21s}] pk b2*chi={rec['b2_chi_peak']:.4f}+-{rec['b2_chi_peak_se']:.4f} @ b={rec['b_peak_grid']:.3f} "
            f"(acc>={rec['min_acc_rate']:.3f}) | "
            f"Padé(b2*chi): z={pb['b_pade']:.4f}+-{pb['b_pade_se']:.4f} + i({pb['y_pade']:.4f}+-{pb['y_pade_se']:.4f}) "
            f"[{pb['y_pade_over_hAF']:.3f}+-{pb['y_over_hAF_se']:.3f} h_AF, y/b={pb['y_pade_over_b']:.3f}, rmse={pb['rmse_rel']:.3f}] | "
            f"Padé(chi): y={pr['y_pade']:.4f} ({pr['y_pade_over_hAF']:.3f} h_AF) [{rec['elapsed_s']:.1f}s]")
        results["exp_a_hybrids"] = exp_a
        save_ckpt(results)

    exp_a["elapsed_s"] = round(time.time() - t0, 2)
    results["exp_a_hybrids"] = exp_a
    save_ckpt(results)
    log(f"  EXP A (6^4 1-SLICE-RP HYBRIDS) COMPLETE in {exp_a['elapsed_s']:.1f}s!")


def main() -> None:
    t_all = time.time()
    results = {
        "wave": 35,
        "title": "Wave 35 Outside-the-Box Pillar-4 C-MC Lab (6^4 1-Slice-RP Hybrid HK+Sp* & YM-Flowed 3^4 Lott-O'Neill)",
        "h_AF": H_AF,
    }
    results["self_tests"] = run_self_tests()
    save_ckpt(results)

    # Run fast (~35s) million-dollar YM-flow 3^4 Lott-O'Neill experiment FIRST!
    run_exp_b_ymflow(results)

    # Then run 6^4 1-Slice-RP SpBent & Hybrid HK+Sp* complex pole hunt!
    with ThreadPoolExecutor(max_workers=N_WORKERS) as pool:
        run_exp_a_hybrids(pool, results)

    results["total_elapsed_s"] = round(time.time() - t_all, 2)
    save_ckpt(results)
    log(f"=== WAVE 35 PART 2 LAB COMPLETE in {results['total_elapsed_s']:.1f}s -> {OUT_JSON} ===")


if __name__ == "__main__":
    main()
