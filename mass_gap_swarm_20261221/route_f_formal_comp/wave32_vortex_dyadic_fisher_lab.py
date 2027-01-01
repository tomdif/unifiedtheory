#!/usr/bin/env python3
"""
Wave 32 12-Core Outside-the-Box Pillar-4 C-MC Lab (Tracks Omega-4 & Omega-3):
  Part 0: Mandatory Exact Self-Tests (ST1: vortex staple & 2-seam Z2 gauge invariance;
          ST2: 18-rectangle staple & HK analytic d1,d2 vs FD;
          ST3: exact 2-seam MC Delta F = 0 null test for SU(2), U(1), TRUE O(2)).
  Exp A (Track Omega-4): Exact 4D 't Hooft Magnetic-Twist Vortex Free Energy
          Delta F_twist(r, b) / (s * t) on r x r x 6 x 6 via 9-pt Gauss-Legendre
          seam integration for 4D SU(2) Wilson, 4D SU(2) Heat-Kernel K_b,
          4D U(1) Wilson, and Ordered TRUE 4D O(2) Wilson (tracking trivDet).
  Exp B (Track Omega-4): Direct WILSON_DYADIC_MOMENTUM (#50) Benchmark:
          (B1) Single-cube vacuum pressure above bulk p_3(1/2, 1, 1; b, r)
               (both raw (r/2,r,r,2r) and exact toron-subtracted 2*(r/2,r,r,4r)-(r/2,r,r,2r)!)
               compared against exact discrete lattice & continuum 2-photon Casimir (~6.299);
          (B2) Zero-momentum electric-neutral cube gap G^0_0(1, 1, 1) on (r, r, r, 2r).
  Exp C (Track Omega-3): Action-Space Specific-Heat Peak C_V^max & Effective
          Fisher-Zero Retreat on 6^4 across 4D SU(2) Pure Wilson, Heat-Kernel K_b,
          Iwasaki (c1=-0.331), and DBW2 (c1=-1.4088).
"""

import ctypes
import json
import math
import os
import sys
import time
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path

import numpy as np

DIR = Path("/Users/thomasdifiore/unifiedtheory/mass_gap_swarm_20261221/route_f_formal_comp")
SO_PATH = DIR / "_wave32_vortex_dyadic_fisher_kernel.so"
OUT_JSON = DIR / "wave32_vortex_dyadic_fisher_results.json"

lib = ctypes.CDLL(str(SO_PATH))

c_dbl_p = ctypes.POINTER(ctypes.c_double)

lib.test_wave32_vortex_exact.argtypes = [ctypes.c_uint64, c_dbl_p]
lib.test_wave32_vortex_exact.restype = None

lib.test_wave32_rect_and_hk_deriv.argtypes = [ctypes.c_uint64, c_dbl_p]
lib.test_wave32_rect_and_hk_deriv.restype = None

lib.run_vortex_seam_chain.argtypes = [
    ctypes.c_int, ctypes.c_int, ctypes.c_int, ctypes.c_int,
    ctypes.c_double, ctypes.c_double, ctypes.c_int,
    ctypes.c_int, ctypes.c_int, ctypes.c_int, ctypes.c_uint64, c_dbl_p,
]
lib.run_vortex_seam_chain.restype = None

lib.run_dyadic_plaq_chain.argtypes = [
    ctypes.c_int, ctypes.c_int, ctypes.c_int, ctypes.c_int, ctypes.c_int,
    ctypes.c_double, ctypes.c_int, ctypes.c_int, ctypes.c_int, ctypes.c_uint64, c_dbl_p,
]
lib.run_dyadic_plaq_chain.restype = None

lib.run_dyadic_cube_gap_chain.argtypes = [
    ctypes.c_int, ctypes.c_int, ctypes.c_double,
    ctypes.c_int, ctypes.c_int, ctypes.c_int, ctypes.c_uint64,
    c_dbl_p, c_dbl_p, c_dbl_p,
]
lib.run_dyadic_cube_gap_chain.restype = None

lib.run_action_cv_chain.argtypes = [
    ctypes.c_int, ctypes.c_int, ctypes.c_double,
    ctypes.c_int, ctypes.c_int, ctypes.c_int, ctypes.c_uint64, c_dbl_p,
]
lib.run_action_cv_chain.restype = None

N_WORKERS = 12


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


def gl_01(n: int) -> tuple[np.ndarray, np.ndarray]:
    x, w = np.polynomial.legendre.leggauss(n)
    return 0.5 * (x + 1.0), 0.5 * w


def gl_interval(a: float, b: float, n: int) -> tuple[np.ndarray, np.ndarray]:
    x, w = np.polynomial.legendre.leggauss(n)
    return 0.5 * (b - a) * x + 0.5 * (b + a), 0.5 * (b - a) * w


def discrete_lattice_2photon_casimir(r: int) -> dict:
    """Exact discrete 4D lattice free-photon (2 polarizations) Casimir pressure
    p_3^lat(1/2, 1, 1; r) computed via exact 4D Fourier sum of log det'(-Delta)."""
    def logdet_per_vol(L0, L1, L2, L3):
        k0 = 4.0 * np.sin(np.pi * np.arange(L0) / L0) ** 2
        k1 = 4.0 * np.sin(np.pi * np.arange(L1) / L1) ** 2
        k2 = 4.0 * np.sin(np.pi * np.arange(L2) / L2) ** 2
        k3 = 4.0 * np.sin(np.pi * np.arange(L3) / L3) ** 2
        lam = k0[:, None, None, None] + k1[None, :, None, None] + k2[None, None, :, None] + k3[None, None, None, :]
        # exclude k = 0
        lam_nz = lam.ravel()[1:]
        return float(np.sum(np.log(lam_nz))) / float(L0 * L1 * L2 * L3)

    # 2 polarizations => log Z_phot = -1.0 * sum_{k != 0} log(k^2)
    f_2r = -logdet_per_vol(r // 2, r, r, 2 * r)
    f_4r = -logdet_per_vol(r // 2, r, r, 4 * r)
    f_blk = -logdet_per_vol(2 * r, 2 * r, 2 * r, 2 * r)
    # Also very large bulk proxy (24^4) for exact infinite-volume reference
    f_inf = -logdet_per_vol(24, 24, 24, 24)
    V_2r = (r // 2) * r * r * (2 * r)  # = r^4
    V_4r = (r // 2) * r * r * (4 * r)  # = 2 r^4
    # Exact toron-free pressure: (log Z(4r) - log Z(2r)) - r^4 * f_bulk
    p3_toron_free_vs_2r = float(V_4r * f_4r - V_2r * f_2r - (r ** 4) * f_blk)
    p3_toron_free_vs_inf = float(V_4r * f_4r - V_2r * f_2r - (r ** 4) * f_inf)
    p3_raw_vs_2r = float((r ** 4) * (f_2r - f_blk))
    return {
        "r": r,
        "p3_2photon_toron_free_vs_2r": p3_toron_free_vs_2r,
        "p3_2photon_toron_free_vs_inf": p3_toron_free_vs_inf,
        "p3_2photon_raw_2r_vs_2r": p3_raw_vs_2r,
    }


# ==================== PART 0: MANDATORY EXACT SELF-TESTS ====================

def run_self_tests(pool: ThreadPoolExecutor) -> dict:
    log("=== PART 0: MANDATORY EXACT SELF-TESTS (ST1, ST2, ST3) ===")
    e1 = (ctypes.c_double * 4)()
    lib.test_wave32_vortex_exact(ctypes.c_uint64(320001), e1)
    st1 = {
        "err_su2_staple": float(e1[0]),
        "err_u1_staple": float(e1[1]),
        "err_o2_staple": float(e1[2]),
        "err_2seam_z2_gauge": float(e1[3]),
        "pass": bool(max(e1[0], e1[1], e1[2], e1[3]) < 1e-12),
    }
    log(f"  ST1 (vortex staples & 2-seam Z2 gauge): max_err={max(e1):.3e} PASS={st1['pass']}")

    e2 = (ctypes.c_double * 2)()
    lib.test_wave32_rect_and_hk_deriv(ctypes.c_uint64(320002), e2)
    st2 = {
        "err_18rect_staple": float(e2[0]),
        "err_hk_d12_vs_fd": float(e2[1]),
        "pass": bool(e2[0] < 1e-12 and e2[1] < 1e-6),
    }
    log(f"  ST2 (18-rect staple & HK d1/d2 vs FD): rect={e2[0]:.3e}, hk_d12={e2[1]:.3e} PASS={st2['pass']}")

    # ST3: Exact 2-seam MC Delta F = 0 null check on 4^4 at b = 2.0 (5 GL knots)
    lams, wts = gl_01(5)
    st3_groups = {}
    st3_all_ok = True
    for gname, act_id in [("SU2_Wilson", 0), ("U1_Wilson", 2), ("TRUE_O2_Wilson", 3)]:
        df_mean = 0.0
        df_var = 0.0
        for ki, (lam, wt) in enumerate(zip(lams, wts)):
            def _run(ci):
                out = (ctypes.c_double * 7)()
                seed = 320100 + act_id * 10000 + ki * 100 + ci
                lib.run_vortex_seam_chain(
                    act_id, 4, 4, 4, 2.0, float(lam), 2, 60, 120, 2, ctypes.c_uint64(seed), out
                )
                return float(out[0]), float(out[6])
            res = list(pool.map(_run, range(12)))
            vals = np.array([x[0] for x in res])
            m, se = mean_se(vals)
            df_mean += float(wt) * m
            df_var += (float(wt) * se) ** 2
        df_se = math.sqrt(df_var)
        z = abs(df_mean) / max(df_se, 1e-12)
        ok = bool(z < 4.0 and abs(df_mean) < 0.05)
        st3_all_ok = st3_all_ok and ok
        st3_groups[gname] = {"dF_2seam_per_area": df_mean, "se": df_se, "z_score": z, "pass": ok}
        log(f"  ST3 ({gname}, 2-seam null on 4^4 b=2.0): dF/(st) = {df_mean:+.5f} +- {df_se:.5f} ({z:.2f}sigma) PASS={ok}")

    st3 = {"groups": st3_groups, "pass": st3_all_ok}
    if not (st1["pass"] and st2["pass"] and st3["pass"]):
        raise RuntimeError(f"SELF-TEST FAILED: ST1={st1['pass']} ST2={st2['pass']} ST3={st3['pass']}")
    return {"ST1": st1, "ST2": st2, "ST3": st3, "all_pass": True}


# ==================== EXP A: 't HOOFT MAGNETIC-TWIST FREE ENERGY ====================

def run_vortex_point(
    pool: ThreadPoolExecutor, action_id: int, r: int, s: int, t: int, b: float,
    n_knots: int, n_chains: int, n_therm: int, n_meas: int, n_skip: int, base_seed: int
) -> dict:
    if action_id in (0, 1):
        # Split [0, 0.5] + [0.5, 1.0] (5 + 5 = 10 GL knots) to resolve any sharpness at lam = 0.5
        l1, w1 = gl_interval(0.0, 0.5, 5)
        l2, w2 = gl_interval(0.5, 1.0, 5)
        lams = np.concatenate([l1, l2])
        wts = np.concatenate([w1, w2])
        n_knots = len(lams)
    else:
        lams, wts = gl_01(n_knots)
    tasks = []
    for ki, lam in enumerate(lams):
        for ci in range(n_chains):
            tasks.append((ki, ci, float(lam), base_seed + ki * 1000 + ci))

    def _job(args):
        ki, ci, lam, seed = args
        out = (ctypes.c_double * 7)()
        lib.run_vortex_seam_chain(
            action_id, r, s, t, float(b), lam, 1, n_therm, n_meas, n_skip, ctypes.c_uint64(seed), out
        )
        return ki, [float(out[i]) for i in range(7)]

    raw = list(pool.map(_job, tasks))
    by_k = [[] for _ in range(n_knots)]
    for ki, vals in raw:
        by_k[ki].append(vals)

    dF = 0.0
    dF_var = 0.0
    knot_profile = []
    triv_list = []
    acc_list = []
    pl_list = []
    for ki in range(n_knots):
        arr = np.array(by_k[ki])
        m_df, se_df = mean_se(arr[:, 0])
        m_pl, _ = mean_se(arr[:, 1])
        m_acc = float(np.mean(arr[:, 2]))
        m_triv = float(np.mean(arr[:, 6]))
        dF += float(wts[ki]) * m_df
        dF_var += (float(wts[ki]) * se_df) ** 2
        triv_list.append(m_triv)
        acc_list.append(m_acc)
        pl_list.append(m_pl)
        knot_profile.append({
            "lam": float(lams[ki]), "wt": float(wts[ki]),
            "dF_dlam_area": m_df, "se": se_df, "triv_det_frac": m_triv,
        })
    dF_se = math.sqrt(dF_var)
    coulomb_ref = (math.pi ** 2) * b / (2.0 * (r ** 2))
    return {
        "r": r, "s": s, "t": t, "b": b,
        "dF_per_area": dF, "se": dF_se,
        "dF_total": dF * (s * t), "dF_total_se": dF_se * (s * t),
        "coulomb_pi2_b_over_2r2": coulomb_ref,
        "ratio_to_coulomb": dF / coulomb_ref if coulomb_ref > 0 else 0.0,
        "mean_bulk_plaq": float(np.mean(pl_list)),
        "mean_acc": float(np.mean(acc_list)),
        "min_triv_det_frac": float(np.min(triv_list)),
        "mean_triv_det_frac": float(np.mean(triv_list)),
        "knots": knot_profile,
    }


def run_exp_a(pool: ThreadPoolExecutor, results: dict) -> None:
    log("=== EXP A (Track Omega-4): 4D 't HOOFT MAGNETIC-TWIST FREE ENERGY Delta F/(st) ===")
    t0 = time.time()
    exp_a = {"geometry": "r x r x 6 x 6 (s=t=6, area=36), 9-pt Gauss-Legendre seam integral"}

    # 1. 4D SU(2) Wilson: b in {1.80, 2.10, 2.30, 2.50}, r in {2, 3, 4, 6}
    su2_w = {}
    for bi, b in enumerate([1.80, 2.10, 2.30, 2.50]):
        su2_w[f"{b:.2f}"] = {}
        for ri, r in enumerate([2, 3, 4, 6]):
            rec = run_vortex_point(
                pool, 0, r, 6, 6, b, n_knots=9, n_chains=12, n_therm=140, n_meas=280, n_skip=2,
                base_seed=3210000 + bi * 100000 + ri * 10000,
            )
            su2_w[f"{b:.2f}"][str(r)] = rec
            log(f"  [SU2_Wil] b={b:.2f} r={r}: dF/(st)={rec['dF_per_area']:.5f} +- {rec['se']:.5f} "
                f"(dF_tot={rec['dF_total']:.3f}, ratio_Coul={rec['ratio_to_coulomb']:.4f})")
        # Effective string tension from r=2 -> r=3 -> r=4 -> r=6 ratios where positive
        r2 = su2_w[f"{b:.2f}"]["2"]["dF_per_area"]
        r3 = su2_w[f"{b:.2f}"]["3"]["dF_per_area"]
        r4 = su2_w[f"{b:.2f}"]["4"]["dF_per_area"]
        r6 = su2_w[f"{b:.2f}"]["6"]["dF_per_area"]
        sig_23 = math.log(r2 / r3) / (9 - 4) if (r2 > 0 and r3 > 0) else None
        sig_34 = math.log(r3 / r4) / (16 - 9) if (r3 > 0 and r4 > 0) else None
        sig_46 = math.log(r4 / r6) / (36 - 16) if (r4 > 0 and r6 > 0) else None
        su2_w[f"{b:.2f}"]["sigma_eff_area_law"] = {
            "sigma_2_to_3": sig_23, "sigma_3_to_4": sig_34, "sigma_4_to_6": sig_46
        }
    exp_a["SU2_Wilson"] = su2_w
    results["exp_a"] = exp_a
    save_ckpt(results)

    # 2. 4D SU(2) Heat-Kernel K_b: b in {1.80, 2.10, 2.30}, r in {2, 3, 4}
    su2_hk = {}
    for bi, b in enumerate([1.80, 2.10, 2.30]):
        su2_hk[f"{b:.2f}"] = {}
        for ri, r in enumerate([2, 3, 4]):
            rec = run_vortex_point(
                pool, 1, r, 6, 6, b, n_knots=9, n_chains=12, n_therm=100, n_meas=200, n_skip=2,
                base_seed=3220000 + bi * 100000 + ri * 10000,
            )
            su2_hk[f"{b:.2f}"][str(r)] = rec
            log(f"  [SU2_HK ] b={b:.2f} r={r}: dF/(st)={rec['dF_per_area']:.5f} +- {rec['se']:.5f} "
                f"(acc={rec['mean_acc']:.3f}, ratio_Coul={rec['ratio_to_coulomb']:.4f})")
    exp_a["SU2_HK"] = su2_hk
    results["exp_a"] = exp_a
    save_ckpt(results)

    # 3. 4D U(1) Wilson: b in {2.10, 2.30}, r in {2, 3, 4, 6}
    u1_w = {}
    for bi, b in enumerate([2.10, 2.30]):
        u1_w[f"{b:.2f}"] = {}
        for ri, r in enumerate([2, 3, 4, 6]):
            rec = run_vortex_point(
                pool, 2, r, 6, 6, b, n_knots=9, n_chains=12, n_therm=140, n_meas=280, n_skip=2,
                base_seed=3230000 + bi * 100000 + ri * 10000,
            )
            u1_w[f"{b:.2f}"][str(r)] = rec
            log(f"  [U1_Wil ] b={b:.2f} r={r}: dF/(st)={rec['dF_per_area']:.5f} +- {rec['se']:.5f} "
                f"(Coul={rec['coulomb_pi2_b_over_2r2']:.5f}, ratio={rec['ratio_to_coulomb']:.4f})")
    exp_a["U1_Wilson"] = u1_w
    results["exp_a"] = exp_a
    save_ckpt(results)

    # 4. Ordered TRUE 4D O(2) Wilson: b in {2.10, 2.30}, r in {2, 3, 4, 6}
    o2_w = {}
    for bi, b in enumerate([2.10, 2.30]):
        o2_w[f"{b:.2f}"] = {}
        for ri, r in enumerate([2, 3, 4, 6]):
            rec = run_vortex_point(
                pool, 3, r, 6, 6, b, n_knots=9, n_chains=12, n_therm=140, n_meas=280, n_skip=2,
                base_seed=3240000 + bi * 100000 + ri * 10000,
            )
            o2_w[f"{b:.2f}"][str(r)] = rec
            log(f"  [TRUE_O2] b={b:.2f} r={r}: dF/(st)={rec['dF_per_area']:.5f} +- {rec['se']:.5f} "
                f"(Coul={rec['coulomb_pi2_b_over_2r2']:.5f}, ratio={rec['ratio_to_coulomb']:.4f}, "
                f"minTrivDet={rec['min_triv_det_frac']:.3f})")
    exp_a["TRUE_O2_Wilson"] = o2_w
    exp_a["elapsed_s"] = round(time.time() - t0, 2)
    results["exp_a"] = exp_a
    save_ckpt(results)
    log(f"=== EXP A DONE in {exp_a['elapsed_s']:.1f}s ===")


# ==================== EXP B: WILSON_DYADIC_MOMENTUM (#50) ====================

def measure_plaq_box(
    pool: ThreadPoolExecutor, group_id: int, dims: tuple[int, int, int, int], b: float,
    n_chains: int, n_therm: int, n_meas: int, n_skip: int, base_seed: int
) -> tuple[float, float, float]:
    L0, L1, L2, L3 = dims
    def _job(ci):
        out = (ctypes.c_double * 4)()
        lib.run_dyadic_plaq_chain(
            group_id, L0, L1, L2, L3, float(b), n_therm, n_meas, n_skip,
            ctypes.c_uint64(base_seed + ci), out,
        )
        return float(out[0]), float(out[2])
    res = list(pool.map(_job, range(n_chains)))
    m, se = mean_se(np.array([x[0] for x in res]))
    triv = float(np.mean([x[1] for x in res]))
    return m, se, triv


def integrate_p3_piecewise(
    pool: ThreadPoolExecutor, group_id: int, r: int, b_targets: list[float],
    segments: list[tuple[float, float, int]], n_chains: int, n_therm: int, n_meas: int, n_skip: int,
    include_4r: bool, base_seed: int
) -> dict:
    """Piecewise Gauss-Legendre integration of p_3(1/2, 1, 1; b, r) from 0 up to each b_target.
    segments must be ordered contiguous intervals [a_k, b_k] with endpoints matching b_targets."""
    box_2r = (r // 2, r, r, 2 * r)
    box_4r = (r // 2, r, r, 4 * r)
    box_blk = (2 * r, 2 * r, 2 * r, 2 * r)
    pref = 6.0 * (r ** 4)

    cum_raw = 0.0
    cum_raw_var = 0.0
    cum_tf = 0.0
    cum_tf_var = 0.0
    knot_rows = []
    by_target = {}
    min_triv = 1.0

    k_global = 0
    for seg_idx, (a, b_hi, n_pts) in enumerate(segments):
        bs, ws = gl_interval(a, b_hi, n_pts)
        for bi, (bk, wk) in enumerate(zip(bs, ws)):
            seed_k = base_seed + k_global * 100
            k_global += 1
            p2, se2, tr2 = measure_plaq_box(pool, group_id, box_2r, float(bk), n_chains, n_therm, n_meas, n_skip, seed_k)
            pb, seb, trb = measure_plaq_box(pool, group_id, box_blk, float(bk), n_chains, n_therm, n_meas, n_skip, seed_k + 33)
            diff_raw = p2 - pb
            se_raw = math.hypot(se2, seb)
            cum_raw += float(wk) * pref * diff_raw
            cum_raw_var += (float(wk) * pref * se_raw) ** 2
            min_triv = min(min_triv, tr2, trb)

            row = {
                "b": float(bk), "w": float(wk),
                "plaq_2r": p2, "se_2r": se2,
                "plaq_blk": pb, "se_blk": seb,
                "dp_raw_db": pref * diff_raw, "dp_raw_db_se": pref * se_raw,
            }
            if include_4r:
                p4, se4, tr4 = measure_plaq_box(pool, group_id, box_4r, float(bk), n_chains, n_therm, n_meas, n_skip, seed_k + 66)
                diff_tf = 2.0 * p4 - p2 - pb
                se_tf = math.sqrt(4.0 * se4 * se4 + se2 * se2 + seb * seb)
                cum_tf += float(wk) * pref * diff_tf
                cum_tf_var += (float(wk) * pref * se_tf) ** 2
                min_triv = min(min_triv, tr4)
                row.update({
                    "plaq_4r": p4, "se_4r": se4,
                    "dp_tf_db": pref * diff_tf, "dp_tf_db_se": pref * se_tf,
                })
            knot_rows.append(row)

        for bt in b_targets:
            if abs(b_hi - bt) < 1e-9:
                rec = {
                    "b": bt,
                    "p3_raw_2r": cum_raw, "p3_raw_2r_se": math.sqrt(cum_raw_var),
                    "min_triv_det": min_triv,
                }
                if include_4r:
                    rec.update({
                        "p3_toron_free": cum_tf, "p3_toron_free_se": math.sqrt(cum_tf_var),
                    })
                by_target[f"{bt:.2f}"] = rec
    return {
        "r": r, "box_2r": list(box_2r), "box_4r": list(box_4r) if include_4r else None,
        "box_blk": list(box_blk), "by_b": by_target, "knots": knot_rows,
    }


def run_cube_gap_point(
    pool: ThreadPoolExecutor, group_id: int, r: int, b: float,
    n_chains: int, n_therm: int, n_meas: int, n_skip: int, base_seed: int
) -> dict:
    half = r + 1
    def _job(ci):
        means = (ctypes.c_double * 3)()
        corrs = (ctypes.c_double * (3 * half))()
        diag = (ctypes.c_double * 3)()
        lib.run_dyadic_cube_gap_chain(
            group_id, r, float(b), n_therm, n_meas, n_skip,
            ctypes.c_uint64(base_seed + ci), means, corrs, diag,
        )
        return (
            np.array([means[i] for i in range(3)]),
            np.array([corrs[i] for i in range(3 * half)]).reshape(3, half),
            np.array([diag[i] for i in range(3)]),
        )

    res = list(pool.map(_job, range(n_chains)))
    means_arr = np.array([x[0] for x in res])     # (C, 3)
    corrs_arr = np.array([x[1] for x in res])     # (C, 3, half)
    diag_arr = np.array([x[2] for x in res])      # (C, 3)

    # Pooled connected correlator C_conn(dt) = <O(0) O(dt)> - <O>^2 with leave-one-chain-out jackknife!
    ch_names = ["plaq_0pp", "adj_poly_neutral", "fund_poly_test"]
    channels = {}
    for ch in range(3):
        full_conn = np.mean(corrs_arr[:, ch, :], axis=0) - (np.mean(means_arr[:, ch]) ** 2)
        jk_conn = np.zeros((n_chains, half))
        for j in range(n_chains):
            idx = [i for i in range(n_chains) if i != j]
            jk_conn[j] = np.mean(corrs_arr[idx, ch, :], axis=0) - (np.mean(means_arr[idx, ch]) ** 2)
        se_conn = np.sqrt((n_chains - 1.0) / n_chains * np.sum((jk_conn - full_conn[None, :]) ** 2, axis=0))

        # Effective masses m_log(dt) = log(C(dt)/C(dt+1)) and cosh mass at dt=1..r-1
        m_log = {}
        G0_est = {}
        for dt in range(0, min(4, r)):
            if full_conn[dt] > 0 and full_conn[dt + 1] > 0:
                val = math.log(full_conn[dt] / full_conn[dt + 1])
                jks = []
                for j in range(n_chains):
                    if jk_conn[j, dt] > 0 and jk_conn[j, dt + 1] > 0:
                        jks.append(math.log(jk_conn[j, dt] / jk_conn[j, dt + 1]))
                if len(jks) == n_chains:
                    jk_arr = np.array(jks)
                    se_m = float(math.sqrt((n_chains - 1.0) / n_chains * np.sum((jk_arr - np.mean(jk_arr)) ** 2)))
                else:
                    se_m = float("nan")
                m_log[f"dt_{dt}_to_{dt+1}"] = {"m_eff": val, "se": se_m, "r_m_eff": r * val, "r_m_se": r * se_m}
                if dt == 1:
                    G0_est = {"G0_dt12": r * val, "se": r * se_m}
        # Cosh mass at dt = 1 (exact periodic 2*cosh(m*(r - dt)) ratio for dt=0,1,2 -> uses dt=1: (C(0)+C(2))/(2 C(1)) or dt=2)
        m_cosh = {}
        for dt in range(1, min(3, r)):
            if full_conn[dt] > 0 and (full_conn[dt - 1] + full_conn[dt + 1]) / (2.0 * full_conn[dt]) > 1.0:
                val = math.acosh((full_conn[dt - 1] + full_conn[dt + 1]) / (2.0 * full_conn[dt]))
                jks = []
                for j in range(n_chains):
                    ratio = (jk_conn[j, dt - 1] + jk_conn[j, dt + 1]) / (2.0 * jk_conn[j, dt]) if jk_conn[j, dt] > 0 else 0.0
                    if ratio > 1.0:
                        jks.append(math.acosh(ratio))
                se_m = float(math.sqrt((n_chains - 1.0) / n_chains * np.sum((np.array(jks) - np.mean(jks)) ** 2))) if len(jks) == n_chains else float("nan")
                m_cosh[f"dt_{dt}"] = {"m_cosh": val, "se": se_m, "r_m_cosh": r * val, "r_m_se": r * se_m}

        channels[ch_names[ch]] = {
            "mean_O": float(np.mean(means_arr[:, ch])),
            "C_conn": [float(x) for x in full_conn],
            "C_conn_se": [float(x) for x in se_conn],
            "m_log": m_log,
            "m_cosh": m_cosh,
            "G0_dt12": G0_est,
        }
    return {
        "r": r, "Lt": 2 * r, "b": b,
        "mean_plaq": float(np.mean(diag_arr[:, 0])),
        "triv_det_frac": float(np.mean(diag_arr[:, 1])),
        "channels": channels,
    }


def run_exp_b(pool: ThreadPoolExecutor, results: dict) -> None:
    log("=== EXP B (Track Omega-4): WILSON_DYADIC_MOMENTUM (#50) p_3(1/2,1,1) & G^0_0(1,1,1) ===")
    t0 = time.time()
    cas_r4 = discrete_lattice_2photon_casimir(4)
    cas_r6 = discrete_lattice_2photon_casimir(6)
    log(f"  Exact discrete 2-photon Casimir benchmark: "
        f"r=4 toron-free={cas_r4['p3_2photon_toron_free_vs_2r']:.4f} (vs 24^4: {cas_r4['p3_2photon_toron_free_vs_inf']:.4f}), "
        f"r=6 toron-free={cas_r6['p3_2photon_toron_free_vs_2r']:.4f} (continuum=6.299)")

    exp_b = {
        "continuum_benchmarks": {"free_1scalar_O2_Goldstone": 3.150, "free_2photon_U1_O2_gauge": 6.299},
        "discrete_2photon_benchmarks": {"r4": cas_r4, "r6": cas_r6},
        "B1_pressure_p3": {},
        "B2_neutral_cube_gap": {},
    }

    # B1: r = 4 (both raw (2,4,4,8)-(8,8,8,8) AND exact toron-free 2*(2,4,4,16)-(2,4,4,8)-(8,8,8,8)!)
    # SU(2) smooth across [0, 2.50]: segments [0, 1.5, 5], [1.5, 2.10, 4], [2.10, 2.30, 3], [2.30, 2.50, 3]
    log("  --- B1: r = 4 single-cube vacuum pressure p_3(1/2, 1, 1) ---")
    su2_r4 = integrate_p3_piecewise(
        pool, 0, 4, [2.10, 2.30, 2.50],
        [(0.0, 1.50, 4), (1.50, 2.10, 4), (2.10, 2.30, 3), (2.30, 2.50, 3)],
        n_chains=12, n_therm=100, n_meas=240, n_skip=2, include_4r=True, base_seed=3250000,
    )
    for bt, rec in su2_r4["by_b"].items():
        log(f"    [SU2 r=4] b={bt}: p3_toron_free={rec['p3_toron_free']:+.3f} +- {rec['p3_toron_free_se']:.3f} "
            f"| p3_raw_2r={rec['p3_raw_2r']:+.3f} +- {rec['p3_raw_2r_se']:.3f}")

    # U(1) split across bulk transition b_c ~ 1.01: [0, 0.90, 4], [0.90, 1.15, 5], [1.15, 2.10, 4], [2.10, 2.30, 2]
    u1_r4 = integrate_p3_piecewise(
        pool, 1, 4, [2.10, 2.30],
        [(0.0, 0.90, 4), (0.90, 1.15, 5), (1.15, 2.10, 4), (2.10, 2.30, 2)],
        n_chains=12, n_therm=120, n_meas=280, n_skip=2, include_4r=True, base_seed=3255000,
    )
    for bt, rec in u1_r4["by_b"].items():
        log(f"    [U1  r=4] b={bt}: p3_toron_free={rec['p3_toron_free']:+.3f} +- {rec['p3_toron_free_se']:.3f} "
            f"| p3_raw_2r={rec['p3_raw_2r']:+.3f} +- {rec['p3_raw_2r_se']:.3f}")

    # TRUE O(2) split across bulk transition b_c = 1.5036: [0, 1.40, 4], [1.40, 1.62, 5], [1.62, 2.10, 4], [2.10, 2.30, 2]
    o2_r4 = integrate_p3_piecewise(
        pool, 2, 4, [2.10, 2.30],
        [(0.0, 1.40, 4), (1.40, 1.62, 5), (1.62, 2.10, 4), (2.10, 2.30, 2)],
        n_chains=12, n_therm=120, n_meas=280, n_skip=2, include_4r=True, base_seed=3260000,
    )
    for bt, rec in o2_r4["by_b"].items():
        log(f"    [O2  r=4] b={bt}: p3_toron_free={rec['p3_toron_free']:+.3f} +- {rec['p3_toron_free_se']:.3f} "
            f"| p3_raw_2r={rec['p3_raw_2r']:+.3f} +- {rec['p3_raw_2r_se']:.3f} (minTriv={rec['min_triv_det']:.3f})")

    exp_b["B1_pressure_p3"]["r4"] = {"SU2": su2_r4, "U1": u1_r4, "TRUE_O2": o2_r4}
    results["exp_b"] = exp_b
    save_ckpt(results)

    # B1 at r = 6 ((3,6,6,12) vs (12,12,12,12) — 12^4 has V=20736, fast at 100 meas/chain!)
    log("  --- B1: r = 6 single-cube vacuum pressure p_3(1/2, 1, 1) (raw (3,6,6,12) vs 12^4) ---")
    su2_r6 = integrate_p3_piecewise(
        pool, 0, 6, [2.10, 2.30, 2.50],
        [(0.0, 1.50, 3), (1.50, 2.10, 3), (2.10, 2.30, 2), (2.30, 2.50, 2)],
        n_chains=12, n_therm=70, n_meas=140, n_skip=2, include_4r=False, base_seed=3265000,
    )
    for bt, rec in su2_r6["by_b"].items():
        log(f"    [SU2 r=6] b={bt}: p3_raw_2r={rec['p3_raw_2r']:+.3f} +- {rec['p3_raw_2r_se']:.3f}")

    u1_r6 = integrate_p3_piecewise(
        pool, 1, 6, [2.10, 2.30],
        [(0.0, 0.90, 3), (0.90, 1.15, 4), (1.15, 2.10, 3), (2.10, 2.30, 2)],
        n_chains=12, n_therm=80, n_meas=140, n_skip=2, include_4r=False, base_seed=3268000,
    )
    for bt, rec in u1_r6["by_b"].items():
        log(f"    [U1  r=6] b={bt}: p3_raw_2r={rec['p3_raw_2r']:+.3f} +- {rec['p3_raw_2r_se']:.3f}")

    o2_r6 = integrate_p3_piecewise(
        pool, 2, 6, [2.10, 2.30],
        [(0.0, 1.40, 3), (1.40, 1.62, 4), (1.62, 2.10, 3), (2.10, 2.30, 2)],
        n_chains=12, n_therm=80, n_meas=140, n_skip=2, include_4r=False, base_seed=3271000,
    )
    for bt, rec in o2_r6["by_b"].items():
        log(f"    [O2  r=6] b={bt}: p3_raw_2r={rec['p3_raw_2r']:+.3f} +- {rec['p3_raw_2r_se']:.3f}")

    exp_b["B1_pressure_p3"]["r6"] = {"SU2": su2_r6, "U1": u1_r6, "TRUE_O2": o2_r6}
    results["exp_b"] = exp_b
    save_ckpt(results)

    # B2: Zero-momentum electric-neutral cube gap G^0_0(1, 1, 1) on (r, r, r, 2r) for r in {4, 6}
    log("  --- B2: Zero-momentum electric-neutral cube gap G^0_0(1, 1, 1) on (r, r, r, 2r) ---")
    b2 = {}
    spec_b2 = [
        ("SU2", 0, [2.10, 2.30, 2.50]),
        ("U1", 1, [2.10, 2.30]),
        ("TRUE_O2", 2, [2.10, 2.30]),
    ]
    for gname, gid, blist in spec_b2:
        b2[gname] = {}
        for r in [4, 6]:
            b2[gname][f"r{r}"] = {}
            n_meas = 700 if r == 4 else 450
            for bi, b in enumerate(blist):
                rec = run_cube_gap_point(
                    pool, gid, r, b, n_chains=12, n_therm=180, n_meas=n_meas, n_skip=2,
                    base_seed=3275000 + gid * 50000 + r * 5000 + bi * 500,
                )
                b2[gname][f"r{r}"][f"{b:.2f}"] = rec
                p_ch = rec["channels"]["plaq_0pp"]["m_log"]
                a_ch = rec["channels"]["adj_poly_neutral"]["m_log"]
                s_p = f"r*m(0->1)={p_ch['dt_0_to_1']['r_m_eff']:.3f}+-{p_ch['dt_0_to_1']['r_m_se']:.3f}" if "dt_0_to_1" in p_ch else "N/A"
                s_p1 = f"r*m(1->2)={p_ch['dt_1_to_2']['r_m_eff']:.3f}+-{p_ch['dt_1_to_2']['r_m_se']:.3f}" if "dt_1_to_2" in p_ch else "N/A"
                s_a = f"adj(0->1)={a_ch['dt_0_to_1']['r_m_eff']:.3f}+-{a_ch['dt_0_to_1']['r_m_se']:.3f}" if "dt_0_to_1" in a_ch else "N/A"
                log(f"    [{gname:7s} r={r} b={b:.2f}] 0++: {s_p}, {s_p1} | {s_a} | trivDet={rec['triv_det_frac']:.3f}")

    exp_b["B2_neutral_cube_gap"] = b2
    exp_b["elapsed_s"] = round(time.time() - t0, 2)
    results["exp_b"] = exp_b
    save_ckpt(results)
    log(f"=== EXP B DONE in {exp_b['elapsed_s']:.1f}s ===")


# ==================== EXP C: SPECIFIC-HEAT PEAK & FISHER-ZERO RETREAT ====================

def run_cv_point(
    pool: ThreadPoolExecutor, act_id: int, L: int, b: float,
    n_chains: int, n_therm: int, n_meas: int, n_skip: int, base_seed: int
) -> dict:
    Np = 6.0 * (L ** 4)
    def _job(ci):
        out = (ctypes.c_double * 6)()
        lib.run_action_cv_chain(
            act_id, L, float(b), n_therm, n_meas, n_skip, ctypes.c_uint64(base_seed + ci), out
        )
        return [float(out[i]) for i in range(6)]

    arr = np.array(list(pool.map(_job, range(n_chains))))
    # Pooled exact C_V^tot = Np^2 * (<s1^2> - <s1>^2) + Np * <s2> with leave-one-chain-out jackknife!
    def cv_from_sub(sub):
        ms1 = np.mean(sub[:, 0])
        ms1sq = np.mean(sub[:, 1])
        ms2 = np.mean(sub[:, 2])
        cv_tot = (Np ** 2) * (ms1sq - ms1 * ms1) + Np * ms2
        return float(cv_tot)

    cv_full = cv_from_sub(arr)
    jk = np.array([cv_from_sub(np.delete(arr, j, axis=0)) for j in range(n_chains)])
    cv_se = float(math.sqrt((n_chains - 1.0) / n_chains * np.sum((jk - cv_full) ** 2)))

    chi_pl = cv_full / Np
    chi_se = cv_se / Np
    s1_m, s1_se = mean_se(arr[:, 0])
    s2_m, s2_se = mean_se(arr[:, 2])
    pl_m, pl_se = mean_se(arr[:, 3])
    rc_m, rc_se = mean_se(arr[:, 4])
    acc_m = float(np.mean(arr[:, 5]))

    # Effective Fisher-zero imaginary part from 1-pair Lorentzian peak C_V(b*) = 2 / y1^2 => y1 = sqrt(2 / C_V^tot)
    y1_eff = math.sqrt(2.0 / cv_full) if cv_full > 0 else float("nan")
    y1_se = (0.5 * y1_eff * cv_se / cv_full) if cv_full > 0 else float("nan")
    return {
        "b": float(b),
        "s1": s1_m, "s1_se": s1_se,
        "s2": s2_m, "s2_se": s2_se,
        "plaq_1x1": pl_m, "plaq_se": pl_se,
        "rect_1x2": rc_m, "rect_se": rc_se,
        "C_V_tot": cv_full, "C_V_tot_se": cv_se,
        "chi_pl": chi_pl, "chi_pl_se": chi_se,
        "b2_chi_pl": (b * b) * chi_pl, "b2_chi_pl_se": (b * b) * chi_se,
        "y1_eff": y1_eff, "y1_eff_se": y1_se,
        "y1_over_b": y1_eff / b if b > 0 else float("nan"),
        "acc": acc_m,
    }


def summarize_cv_curve(pts: list[dict]) -> dict:
    # Find peak and parabolic interpolation around peak + central-FD consistency check d<s1>/db vs chi_pl!
    idx_max = int(np.argmax([p["chi_pl"] for p in pts]))
    peak = pts[idx_max]
    # Parabolic fit using idx_max-1, idx_max, idx_max+1 if interior
    b_peak_fit = peak["b"]
    chi_peak_fit = peak["chi_pl"]
    if 0 < idx_max < len(pts) - 1:
        xs = np.array([pts[idx_max - 1]["b"], pts[idx_max]["b"], pts[idx_max + 1]["b"]])
        ys = np.array([pts[idx_max - 1]["chi_pl"], pts[idx_max]["chi_pl"], pts[idx_max + 1]["chi_pl"]])
        c = np.polyfit(xs, ys, 2)
        if c[0] < 0:
            b_peak_fit = float(-c[1] / (2.0 * c[0]))
            chi_peak_fit = float(np.polyval(c, b_peak_fit))

    # FD cross-check at interior points: (s1[i+1] - s1[i-1]) / (b[i+1] - b[i-1]) vs chi_pl[i]
    fd_checks = []
    for i in range(1, len(pts) - 1):
        db = pts[i + 1]["b"] - pts[i - 1]["b"]
        fd = (pts[i + 1]["s1"] - pts[i - 1]["s1"]) / db
        fd_se = math.hypot(pts[i + 1]["s1_se"], pts[i - 1]["s1_se"]) / db
        diff_sig = abs(fd - pts[i]["chi_pl"]) / max(math.hypot(fd_se, pts[i]["chi_pl_se"]), 1e-12)
        fd_checks.append({
            "b": pts[i]["b"], "chi_pl_fluct": pts[i]["chi_pl"],
            "chi_pl_fd": fd, "z_diff": diff_sig,
        })

    # Estimate FWHM above baseline (or absolute half-max)
    half_val = 0.5 * peak["chi_pl"]
    # Count points above half_val and estimate span
    above = [p["b"] for p in pts if p["chi_pl"] >= half_val]
    fwhm_est = float(max(above) - min(above)) if len(above) >= 2 else float("nan")
    return {
        "b_peak_grid": peak["b"],
        "b_peak_parabolic": b_peak_fit,
        "chi_pl_max": peak["chi_pl"],
        "chi_pl_max_se": peak["chi_pl_se"],
        "chi_pl_parabolic": chi_peak_fit,
        "C_V_tot_max": peak["C_V_tot"],
        "C_V_tot_max_se": peak["C_V_tot_se"],
        "b2_chi_pl_max": peak["b2_chi_pl"],
        "b2_chi_pl_max_se": peak["b2_chi_pl_se"],
        "y1_eff_at_peak": peak["y1_eff"],
        "y1_eff_se": peak["y1_eff_se"],
        "y1_over_b_peak": peak["y1_over_b"],
        "fwhm_approx": fwhm_est,
        "fd_consistency": fd_checks,
    }


def run_exp_c(pool: ThreadPoolExecutor, results: dict) -> None:
    log("=== EXP C (Track Omega-3): ACTION-SPACE SPECIFIC-HEAT PEAK C_V^max & FISHER-ZERO RETREAT ON 6^4 ===")
    t0 = time.time()
    L = 6
    actions = [
        ("Pure_Wilson", 0, 0.0,    [1.90, 2.02, 2.12, 2.18, 2.22, 2.26, 2.30, 2.34, 2.40, 2.50], 220, 750),
        ("Heat_Kernel", 1, 0.0,    [1.70, 1.82, 1.92, 1.98, 2.04, 2.10, 2.16, 2.22, 2.30, 2.40], 180, 500),
        ("Iwasaki",     2, -0.331, [0.85, 0.98, 1.08, 1.16, 1.24, 1.32, 1.40, 1.48, 1.56, 1.66], 220, 750),
        ("DBW2",        3, -1.4088,[0.35, 0.45, 0.52, 0.58, 0.64, 0.70, 0.78, 0.86, 0.95, 1.08], 220, 750),
    ]
    exp_c = {"L": L, "Np": 6 * (L ** 4), "actions": {}}
    for aname, act_id, c1, bgrid, n_therm, n_meas in actions:
        pts = []
        for bi, b in enumerate(bgrid):
            rec = run_cv_point(
                pool, act_id, L, b, n_chains=12, n_therm=n_therm, n_meas=n_meas, n_skip=2,
                base_seed=3280000 + act_id * 50000 + bi * 1000,
            )
            pts.append(rec)
            log(f"  [{aname:11s}] b={b:.2f}: chi_pl={rec['chi_pl']:.4f}+-{rec['chi_pl_se']:.4f} "
                f"(b^2*chi={rec['b2_chi_pl']:.3f}, C_V={rec['C_V_tot']:.1f}, y1={rec['y1_eff']:.5f}, "
                f"y1/b={rec['y1_over_b']:.5f}, <P>={rec['plaq_1x1']:.4f})")
        summ = summarize_cv_curve(pts)
        exp_c["actions"][aname] = {"c1": c1, "points": pts, "summary": summ}
        log(f"  >>> [{aname}] PEAK b*={summ['b_peak_parabolic']:.4f} (grid {summ['b_peak_grid']:.2f}): "
            f"chi_pl_max={summ['chi_pl_max']:.4f}+-{summ['chi_pl_max_se']:.4f}, "
            f"b*^2*chi={summ['b2_chi_pl_max']:.3f}, y1_eff={summ['y1_eff_at_peak']:.5f}, "
            f"y1/b*={summ['y1_over_b_peak']:.5f}")
        results["exp_c"] = exp_c
        save_ckpt(results)

    exp_c["elapsed_s"] = round(time.time() - t0, 2)
    results["exp_c"] = exp_c
    save_ckpt(results)
    log(f"=== EXP C DONE in {exp_c['elapsed_s']:.1f}s ===")


def main() -> None:
    t_all = time.time()
    results = {
        "wave": 32,
        "kernel_so": str(SO_PATH),
        "n_workers": N_WORKERS,
    }
    with ThreadPoolExecutor(max_workers=N_WORKERS) as pool:
        results["self_tests"] = run_self_tests(pool)
        save_ckpt(results)

        run_exp_a(pool, results)
        run_exp_b(pool, results)
        run_exp_c(pool, results)

    results["total_elapsed_s"] = round(time.time() - t_all, 2)
    save_ckpt(results)
    log(f"ALL WAVE 32 C-MC EXPERIMENTS COMPLETE in {results['total_elapsed_s']:.1f}s -> {OUT_JSON}")


if __name__ == "__main__":
    main()
