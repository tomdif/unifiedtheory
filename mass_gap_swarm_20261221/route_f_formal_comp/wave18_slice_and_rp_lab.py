#!/usr/bin/env python3
"""
wave18_slice_and_rp_lab.py

12-core C-accelerated Wave 18 Chasm Lab (strictly inside route_f_formal_comp/):
  - Mandatory Self-Tests ST1-ST6 (Bessel ratios, log I0, von Mises, staple identity,
    cut-gauge & spanning-tree invariance, exact b=0 Rao-Blackwellized Haar null).
  - Experiment 1: First-ever nonlinear 4D SU(2) vs. 4D U(1) vs. 4D O(2) measurement of
    OpenAI's WILSON_SLICE_REVEAL.md Eq. (6) (H <= int_0^inf E[C(Y_t)] dt) on 4^3 x 8 (s=4)
    and 6^3 x 12 (s=6) across b in {0.45, 0.82, 1.50, 2.20, 2.30, 2.50}, using exact
    2-independent-chain Rao-Blackwellized cross-estimator with 12-chain jackknife SEs.
  - Experiment 2: Head-to-head comparison of OpenAI's plane-preserving (sym9_spatial, sym27_temporal)
    blocking (WILSON_BLOCK_REFLECTION.md §5) vs. isotropic sym27 vs. Wave 16.5 (sym9_spatial, straight-2)
    on 16^4 -> 8^4 -> 4^4 at b_0 in {2.20, 2.30, 2.50} (4D SU(2)) + b_0 = 2.30 (4D O(2)),
    both hard (alpha=inf) and soft (alpha=18), with exact 3x3 SD force Gram matrix and
    temporal correlation diagnostics.
"""

import ctypes
import json
import math
import os
import time
from concurrent.futures import ThreadPoolExecutor

import numpy as np
from scipy.special import i0e, i1e, ive

DIR = "/Users/thomasdifiore/unifiedtheory/mass_gap_swarm_20261221/route_f_formal_comp"
lib1 = ctypes.CDLL(os.path.join(DIR, "_wave18_slice_reveal_kernel.so"))
lib2 = ctypes.CDLL(os.path.join(DIR, "_wave18_rp_blocking_kernel.so"))

# Bindings for lib1
lib1.exact_log_i0.argtypes = [ctypes.c_double]
lib1.exact_log_i0.restype = ctypes.c_double
lib1.exact_bessel_ratios.argtypes = [
    ctypes.c_double, ctypes.POINTER(ctypes.c_double), ctypes.POINTER(ctypes.c_double)
]
lib1.selftest_staple_identity.argtypes = [ctypes.c_int, ctypes.c_int, ctypes.c_int, ctypes.c_uint64]
lib1.selftest_staple_identity.restype = ctypes.c_double
lib1.selftest_von_mises_mean.argtypes = [ctypes.c_double, ctypes.c_int, ctypes.c_uint64]
lib1.selftest_von_mises_mean.restype = ctypes.c_double
lib1.selftest_cut_gauge_identity.argtypes = [ctypes.c_int, ctypes.c_int, ctypes.c_int, ctypes.c_uint64]
lib1.selftest_cut_gauge_identity.restype = ctypes.c_double
lib1.run_slice_reveal_worker.argtypes = [
    ctypes.c_int, ctypes.c_int, ctypes.c_int, ctypes.c_double,
    ctypes.POINTER(ctypes.c_double), ctypes.c_int,
    ctypes.c_int, ctypes.c_int, ctypes.c_int,
    ctypes.c_int, ctypes.c_int, ctypes.c_int,
    ctypes.c_int, ctypes.c_int, ctypes.c_uint64,
    ctypes.POINTER(ctypes.c_double), ctypes.POINTER(ctypes.c_double),
    ctypes.POINTER(ctypes.c_double), ctypes.POINTER(ctypes.c_double),
    ctypes.POINTER(ctypes.c_double),
]

# Bindings for lib2
lib2.run_rp_blocking_chain.argtypes = [
    ctypes.c_int, ctypes.c_int, ctypes.c_double,
    ctypes.c_int, ctypes.c_int, ctypes.c_int,
    ctypes.c_int, ctypes.c_uint64, ctypes.POINTER(ctypes.c_double),
]

GROUP_NAMES = {0: "SU(2)", 1: "U(1)", 2: "O(2)"}
N_WORKERS = 12


def jackknife_mean_se(samples_1d):
    arr = np.asarray(samples_1d, dtype=np.float64)
    n = len(arr)
    m = float(arr.mean())
    se = float(arr.std(ddof=1) / math.sqrt(n)) if n > 1 else 0.0
    return m, se


def jackknife_func(chain_vecs, fn):
    """Delete-one jackknife on an array of shape (n_chains, ...)."""
    arr = np.asarray(chain_vecs, dtype=np.float64)
    n = arr.shape[0]
    full = fn(arr.mean(axis=0))
    jvals = []
    tot = arr.sum(axis=0)
    for i in range(n):
        loo = (tot - arr[i]) / (n - 1)
        jvals.append(fn(loo))
    jarr = np.asarray(jvals, dtype=np.float64)
    se = float(math.sqrt((n - 1.0) / n * np.sum((jarr - jarr.mean()) ** 2)))
    return float(full), se


def run_selftests():
    print("=" * 78)
    print("MANDATORY SELF-TESTS (ST1-ST6)")
    print("=" * 78)
    res = {}
    # ST1: exact_log_i0 & exact_bessel_ratios
    max_ei0 = max_e10 = max_e21 = 0.0
    for x in [0.0, 1e-6, 0.1, 1.0, 5.0, 15.0, 24.9, 25.1, 34.9, 35.1, 80.0, 500.0]:
        r10, r21 = ctypes.c_double(), ctypes.c_double()
        lib1.exact_bessel_ratios(x, ctypes.byref(r10), ctypes.byref(r21))
        ex_i0 = x + math.log(float(i0e(x)))
        max_ei0 = max(max_ei0, abs(lib1.exact_log_i0(x) - ex_i0))
        if x > 0:
            max_e10 = max(max_e10, abs(r10.value - float(i1e(x) / i0e(x))))
            max_e21 = max(max_e21, abs(r21.value - float(ive(2, x) / i1e(x))))
    assert max_ei0 < 1e-13 and max_e10 < 1e-10 and max_e21 < 1e-10
    res["st1_bessel"] = {"log_i0": max_ei0, "r10": max_e10, "r21": max_e21}
    print(f"  [ST1] log_i0={max_ei0:.2e}  I1/I0={max_e10:.2e}  I2/I1={max_e21:.2e}  PASS")

    # ST2: von Mises mean
    vm_err = 0.0
    for kap in [0.3, 1.5, 5.0, 20.0]:
        mc = lib1.selftest_von_mises_mean(kap, 200000, 20261223)
        ex = float(i1e(kap) / i0e(kap))
        vm_err = max(vm_err, abs(mc - ex))
    assert vm_err < 0.005
    res["st2_von_mises_max_err"] = vm_err
    print(f"  [ST2] von Mises mean max err = {vm_err:.5f}  PASS")

    # ST3: staple identity across SU(2), U(1), O(2)
    st3 = {}
    for g in [0, 1, 2]:
        e = lib1.selftest_staple_identity(g, 4, 8, 9990 + g)
        assert e < 1e-11
        st3[GROUP_NAMES[g]] = e
    res["st3_staple_id"] = st3
    print(f"  [ST3] staple identity: {st3}  PASS")

    # ST4: cut-gauge & spanning-tree invariance across SU(2), U(1), O(2)
    st4 = {}
    for g in [0, 1, 2]:
        e = lib1.selftest_cut_gauge_identity(g, 4, 8, 31415 + g)
        assert e < 1e-12
        st4[GROUP_NAMES[g]] = e
    res["st4_gauge_tree_inv"] = st4
    print(f"  [ST4] cut-gauge & tree-fix inv: {st4}  PASS")

    # ST5: exact b=0 Rao-Blackwellized Haar null test (zero variance!)
    t_test = np.array([0.0, 0.1, 0.5, 2.0, 10.0, 40.0], dtype=np.float64)
    nt = len(t_test)
    st5 = {}
    for g in [0, 1, 2]:
        cu, cn, hc, pd, meta = [np.zeros(nt) for _ in range(4)] + [np.zeros(3)]
        lib1.run_slice_reveal_worker(
            g, 4, 4, 0.0, t_test.ctypes.data_as(ctypes.POINTER(ctypes.c_double)), nt,
            4, 2, 1, 4, 6, 1, 0, 1, 7770 + g,
            cu.ctypes.data_as(ctypes.POINTER(ctypes.c_double)),
            cn.ctypes.data_as(ctypes.POINTER(ctypes.c_double)),
            hc.ctypes.data_as(ctypes.POINTER(ctypes.c_double)),
            pd.ctypes.data_as(ctypes.POINTER(ctypes.c_double)),
            meta.ctypes.data_as(ctypes.POINTER(ctypes.c_double)),
        )
        merr = float(np.abs(cu).max())
        assert merr < 1e-12
        st5[GROUP_NAMES[g]] = merr
    res["st5_b0_haar_null"] = st5
    print(f"  [ST5] exact b=0 Rao-Blackwell Haar null: {st5}  PASS")
    return res


def compute_curve_metrics(t_grid, c_curve):
    """Integrate C(t) on [0, t_max] + analytic 1/t^2 tail [t_max, inf), find t_peak & T_99."""
    t = np.asarray(t_grid, dtype=np.float64)
    c = np.asarray(c_curve, dtype=np.float64)
    # Cumulative trapezoidal integral
    cum = np.zeros(len(t), dtype=np.float64)
    if t[0] > 0.0:
        cum[0] = 0.5 * t[0] * c[0]
    for k in range(len(t) - 1):
        cum[k + 1] = cum[k] + 0.5 * (t[k + 1] - t[k]) * (c[k] + c[k + 1])
    h_trap = float(cum[-1])
    # Analytic 1/t^2 tail from t[-1] to inf using positive part of C(t[-1])
    c_end = max(0.0, float(c[-1]))
    h_tail = float(t[-1] * c_end)
    h_tot = h_trap + h_tail

    # Peak of C(t) and peak of t * C(t) (density in d log t)
    idx_c = int(np.argmax(c))
    t_peak_c = float(t[idx_c])
    tc = t * c
    idx_tc = int(np.argmax(tc))
    t_peak_logt = float(t[idx_tc])

    # 99%-mass cutoff T_99 (computed on positive-clamped cumulative curve so noisy tails don't oscillate)
    c_pos = np.maximum(c, 0.0)
    cum_pos = np.zeros(len(t), dtype=np.float64)
    for k in range(len(t) - 1):
        cum_pos[k + 1] = cum_pos[k] + 0.5 * (t[k + 1] - t[k]) * (c_pos[k] + c_pos[k + 1])
    tot_pos = float(cum_pos[-1] + h_tail)
    t99 = float(t[-1])
    if tot_pos > 1e-9:
        target = 0.99 * tot_pos
        if cum_pos[-1] >= target:
            for k in range(len(t) - 1):
                if cum_pos[k + 1] >= target:
                    denom = max(1e-15, cum_pos[k + 1] - cum_pos[k])
                    frac = (target - cum_pos[k]) / denom
                    t99 = float(t[k] + frac * (t[k + 1] - t[k]))
                    break
        else:
            # Extends into 1/t^2 tail: int_T^inf c_end (t_max/u)^2 du = c_end t_max^2 / T = 0.01 tot_pos
            rem = 0.01 * tot_pos
            t99 = float(c_end * t[-1] * t[-1] / max(1e-15, rem))

    return {
        "H_trap": h_trap,
        "H_tail": h_tail,
        "H_tot": h_tot,
        "t_peak_C": t_peak_c,
        "t_peak_tC": t_peak_logt,
        "T_99": t99,
        "C_max": float(c[idx_c]),
    }


def run_exp1_point(group, N, s_per, b, t_grid, n_outer, outer_warm, outer_skip,
                   inner_warm, inner_meas, inner_skip, tree_fix, seed_base):
    nt = len(t_grid)
    t_arr = np.ascontiguousarray(t_grid, dtype=np.float64)

    def worker(w_id):
        cu = np.zeros(nt, dtype=np.float64)
        cn = np.zeros(nt, dtype=np.float64)
        hc = np.zeros(nt, dtype=np.float64)
        pd = np.zeros(nt, dtype=np.float64)
        meta = np.zeros(3, dtype=np.float64)
        seed = (seed_base + 100003 * (w_id + 1)) & 0xFFFFFFFFFFFFFFFF
        lib1.run_slice_reveal_worker(
            group, N, s_per, float(b),
            t_arr.ctypes.data_as(ctypes.POINTER(ctypes.c_double)), nt,
            n_outer, outer_warm, outer_skip,
            inner_warm, inner_meas, inner_skip,
            w_id % 2, tree_fix, seed,
            cu.ctypes.data_as(ctypes.POINTER(ctypes.c_double)),
            cn.ctypes.data_as(ctypes.POINTER(ctypes.c_double)),
            hc.ctypes.data_as(ctypes.POINTER(ctypes.c_double)),
            pd.ctypes.data_as(ctypes.POINTER(ctypes.c_double)),
            meta.ctypes.data_as(ctypes.POINTER(ctypes.c_double)),
        )
        return cu, cn, hc, pd, meta

    t0 = time.time()
    with ThreadPoolExecutor(max_workers=N_WORKERS) as ex:
        outs = list(ex.map(worker, range(N_WORKERS)))
    elapsed = time.time() - t0

    cu_all = np.array([o[0] for o in outs])
    cn_all = np.array([o[1] for o in outs])
    hc_all = np.array([o[2] for o in outs])
    pd_all = np.array([o[3] for o in outs])
    meta_all = np.array([o[4] for o in outs])

    cu_mean = cu_all.mean(axis=0)
    cu_se = cu_all.std(axis=0, ddof=1) / math.sqrt(N_WORKERS)
    cn_mean = cn_all.mean(axis=0)

    H_trap_m, H_trap_se = jackknife_func(cu_all, lambda c: compute_curve_metrics(t_arr, c)["H_trap"])
    H_tot_m, H_tot_se = jackknife_func(cu_all, lambda c: compute_curve_metrics(t_arr, c)["H_tot"])
    H_tail_m, H_tail_se = jackknife_func(cu_all, lambda c: compute_curve_metrics(t_arr, c)["H_tail"])
    T99_m, T99_se = jackknife_func(cu_all, lambda c: compute_curve_metrics(t_arr, c)["T_99"])
    met = compute_curve_metrics(t_arr, cu_mean)

    plaq_m, plaq_se = jackknife_mean_se(meta_all[:, 0])
    jens_m, jens_se = jackknife_mean_se(meta_all[:, 1])
    # Exact Jensen lower bound H_jens = -2 log E[exp(-0.5 int C dt)]
    H_jens_m, H_jens_se = jackknife_func(
        meta_all[:, 1], lambda v: -2.0 * math.log(max(1e-15, float(v)))
    )

    tag = "TREE" if tree_fix else "UNFX"
    print(
        f"  [{tag} {GROUP_NAMES[group]:5s} {N}^3x{2*s_per:2d} b={b:.2f}] ({elapsed:5.1f}s) "
        f"H_trap={H_trap_m:+.4f}+/-{H_trap_se:.4f}  H_tot={H_tot_m:+.4f}+/-{H_tot_se:.4f} "
        f"(tail={H_tail_m:.4f})  t_pk={met['t_peak_tC']:.2f}  T99={T99_m:.2f}  "
        f"hc={hc_all.mean(axis=0).max():.4f}  pd={pd_all.mean(axis=0).max():.4f}",
        flush=True,
    )
    return {
        "group": GROUP_NAMES[group],
        "N": N,
        "s": s_per,
        "b": float(b),
        "tree_fix": bool(tree_fix),
        "n_chains": N_WORKERS,
        "n_outer_total": N_WORKERS * n_outer,
        "inner_warm": inner_warm,
        "inner_meas": inner_meas,
        "elapsed_s": round(elapsed, 2),
        "t_grid": [float(x) for x in t_arr],
        "C_unb_mean": [float(x) for x in cu_mean],
        "C_unb_se": [float(x) for x in cu_se],
        "C_naive_mean": [float(x) for x in cn_mean],
        "max_hc_diff": float(hc_all.mean(axis=0).max()),
        "max_plaq_diff": float(pd_all.mean(axis=0).max()),
        "outer_plaq": [plaq_m, plaq_se],
        "H_trap": [H_trap_m, H_trap_se],
        "H_tail": [H_tail_m, H_tail_se],
        "H_tot": [H_tot_m, H_tot_se],
        "H_jens_approx": [H_jens_m, H_jens_se],
        "t_peak_C": met["t_peak_C"],
        "t_peak_tC": met["t_peak_tC"],
        "T_99": [T99_m, T99_se],
        "C_max": met["C_max"],
    }


def analyze_rp_row(chain_rows_row, group):
    """Analyze 12-chain array of shape (12, 17) for one blocking level."""
    fac = 9.0 if group == 0 else 3.0
    fac_r = 54.0 if group == 0 else 18.0

    def extract(v):
        pt, ps, rt, rst, rss = v[0], v[1], v[2], v[3], v[4]
        p_all = 0.5 * (pt + ps)
        r_all = (rt + rst + 2.0 * rss) / 4.0
        G00, G01, G02, G11, G12, G22 = v[5], v[6], v[7], v[8], v[9], v[10]
        # Isotropic b_SD
        denom_iso = G00 + 2.0 * G01 + G11
        b_sd = (2.0 * fac * p_all) / denom_iso if abs(denom_iso) > 1e-14 else 0.0
        # 2-plaquette (b_t, b_s) fit
        G2 = np.array([[G00, G01], [G01, G11]])
        c2 = np.array([fac * pt, fac * ps])
        try:
            bt, bs = np.linalg.solve(G2, c2)
        except np.linalg.LinAlgError:
            bt, bs = 0.0, 0.0
        # 3-param (b_t3, b_s3, c_rect) & RMS force error (WILSON_BLOCK_REFLECTION Eq. 2)
        G3 = np.array([[G00, G01, G02], [G01, G11, G12], [G02, G12, G22]])
        c3 = np.array([fac * pt, fac * ps, fac_r * r_all])
        try:
            b3 = np.linalg.solve(G3, c3)
            f2 = max(0.0, float(c3 @ b3) - (2.0 * fac * p_all) * b_sd)
            rms_f = math.sqrt(f2)
        except np.linalg.LinAlgError:
            b3 = np.zeros(3)
            rms_f = 0.0
        rect_res = fac_r * r_all - b_sd * (G02 + G12)
        tv_lb = (2.0 * max(0.0, p_all * p_all - r_all)) / max(1e-12, 4.0 + 4.0 * p_all + r_all)
        # Correlator ratios
        csp_r1 = v[12] / v[11] if abs(v[11]) > 1e-14 else 0.0
        csp_r2 = v[13] / v[11] if abs(v[11]) > 1e-14 else 0.0
        cp_r1 = v[15] / v[14] if abs(v[14]) > 1e-14 else 0.0
        cp_r2 = v[16] / v[14] if abs(v[14]) > 1e-14 else 0.0
        return np.array([
            pt, ps, p_all, rt, rst, rss, r_all,
            pt * pt - rt, ps * ps - rss, p_all * p_all - r_all,
            b_sd, bt, bs, bs - bt,
            b3[0], b3[1], b3[2], rms_f, rect_res, tv_lb,
            v[11], v[12], v[13], csp_r1, csp_r2,
            v[14], v[15], v[16], cp_r1, cp_r2,
        ])

    names = [
        "p_t", "p_s", "p_all", "r_t", "r_st", "r_ss", "r_all",
        "pt2_minus_rt", "ps2_minus_rss", "p2_minus_r",
        "b_SD", "b_t", "b_s", "bs_minus_bt",
        "b_t3", "b_s3", "c_rect", "rms_force_err", "rect_res", "tv_lb_eq1",
        "C_sp_0", "C_sp_1", "C_sp_2", "C_sp_ratio1", "C_sp_ratio2",
        "C_P_0", "C_P_1", "C_P_2", "C_P_ratio1", "C_P_ratio2",
    ]
    arr = np.asarray(chain_rows_row, dtype=np.float64)
    n = arr.shape[0]
    full = extract(arr.mean(axis=0))
    tot = arr.sum(axis=0)
    jvals = np.array([extract((tot - arr[i]) / (n - 1)) for i in range(n)])
    ses = np.sqrt((n - 1.0) / n * np.sum((jvals - jvals.mean(axis=0)) ** 2, axis=0))
    return {names[k]: [float(full[k]), float(ses[k])] for k in range(len(names))}


def run_exp2_point(group, L, b, n_warm, n_meas, n_skip, seed_base):
    def worker(w_id):
        out = np.zeros(13 * 17, dtype=np.float64)
        seed = (seed_base + 200003 * (w_id + 1)) & 0xFFFFFFFFFFFFFFFF
        lib2.run_rp_blocking_chain(
            group, L, float(b), n_warm, n_meas, n_skip, w_id % 2, seed,
            out.ctypes.data_as(ctypes.POINTER(ctypes.c_double)),
        )
        return out.reshape(13, 17)

    t0 = time.time()
    with ThreadPoolExecutor(max_workers=N_WORKERS) as ex:
        chains = np.array(list(ex.map(worker, range(N_WORKERS))))
    elapsed = time.time() - t0

    row_labels = [
        "step0_bare",
        "hard_iso_sym27_step1", "hard_iso_sym27_step2",
        "hard_rp_sym9_sym27_step1", "hard_rp_sym9_sym27_step2",
        "hard_rp_sym9_str2_step1", "hard_rp_sym9_str2_step2",
        "soft18_iso_sym27_step1", "soft18_iso_sym27_step2",
        "soft18_rp_sym9_sym27_step1", "soft18_rp_sym9_sym27_step2",
        "soft18_rp_sym9_str2_step1", "soft18_rp_sym9_str2_step2",
    ]
    out_dict = {
        "group": GROUP_NAMES[group],
        "L": L,
        "b0": float(b),
        "n_chains": N_WORKERS,
        "n_warm": n_warm,
        "n_meas_per_chain": n_meas,
        "total_meas": N_WORKERS * n_meas,
        "elapsed_s": round(elapsed, 2),
        "levels": {},
    }
    print(f"\n  === Exp 2: {GROUP_NAMES[group]} {L}^4 -> {L//2}^4 -> {L//4}^4 at b0={b:.2f} ({elapsed:.1f}s) ===", flush=True)
    for r_idx, r_name in enumerate(row_labels):
        st = analyze_rp_row(chains[:, r_idx, :], group)
        out_dict["levels"][r_name] = st
        if r_idx == 0 or "step2" in r_name or "rp_sym9_sym27_step1" in r_name:
            print(
                f"    {r_name:26s}  pt2-rt={st['pt2_minus_rt'][0]:+.5f}+/-{st['pt2_minus_rt'][1]:.5f}  "
                f"bt={st['b_t'][0]:.4f}+/-{st['b_t'][1]:.4f}  bs={st['b_s'][0]:.4f}+/-{st['b_s'][1]:.4f}  "
                f"bs-bt={st['bs_minus_bt'][0]:+.4f}  bSD={st['b_SD'][0]:.4f}  "
                f"Csp1/0={st['C_sp_ratio1'][0]:+.3f}  CP1/0={st['C_P_ratio1'][0]:+.3f}",
                flush=True,
            )
    return out_dict


def main():
    t_start = time.time()
    all_res = {"date": "2026-12-23", "n_workers": N_WORKERS}
    all_res["selftests"] = run_selftests()

    # ========================================================================
    # EXPERIMENT 1: WILSON_SLICE_REVEAL.md Eq. (6)
    # ========================================================================
    print("\n" + "=" * 78)
    print("EXPERIMENT 1: WILSON_SLICE_REVEAL.md Eq. (6) (4^3 x 8 & 6^3 x 12)")
    print("=" * 78)
    b_list = [0.45, 0.82, 1.50, 2.20, 2.30, 2.50]
    t_grid_4 = [0.0, 0.03, 0.08, 0.16, 0.30, 0.55, 1.0, 1.8, 3.0, 5.0, 8.0, 12.0, 18.0, 27.0, 40.0]
    t_grid_6 = [0.0, 0.04, 0.10, 0.22, 0.45, 0.90, 1.8, 3.2, 5.5, 9.0, 15.0, 25.0, 40.0]

    exp1_4 = []
    print("\n--- Box 1: 4^3 x 8 (s = 4), Spanning-Tree Eq. (6) [SU(2), U(1), O(2)] ---")
    for g in [0, 1, 2]:
        no = 12 if g == 0 else (10 if g == 1 else 8)
        for bi, b in enumerate(b_list):
            exp1_4.append(run_exp1_point(
                g, 4, 4, b, t_grid_4,
                n_outer=no, outer_warm=40, outer_skip=3,
                inner_warm=28, inner_meas=28, inner_skip=1,
                tree_fix=1, seed_base=1000000 + g * 10000 + bi * 100,
            ))

    exp1_4_unfix = []
    print("\n--- Box 1 Control: 4^3 x 8 (s = 4), Literal Unfixed Eq. (6) [SU(2) all b, U(1) 0.82/1.50/2.30] ---")
    for bi, b in enumerate(b_list):
        exp1_4_unfix.append(run_exp1_point(
            0, 4, 4, b, t_grid_4,
            n_outer=10, outer_warm=40, outer_skip=3,
            inner_warm=28, inner_meas=28, inner_skip=1,
            tree_fix=0, seed_base=2000000 + bi * 100,
        ))
    for bi, b in enumerate([0.82, 1.50, 2.30]):
        exp1_4_unfix.append(run_exp1_point(
            1, 4, 4, b, t_grid_4,
            n_outer=8, outer_warm=40, outer_skip=3,
            inner_warm=28, inner_meas=28, inner_skip=1,
            tree_fix=0, seed_base=2100000 + bi * 100,
        ))

    exp1_6 = []
    print("\n--- Box 2: 6^3 x 12 (s = 6), Spanning-Tree Eq. (6) [SU(2), U(1), O(2)] ---")
    for g in [0, 1, 2]:
        no = 4 if g == 0 else 3
        iw = 20 if g == 0 else 18
        im = 20 if g == 0 else 18
        for bi, b in enumerate(b_list):
            exp1_6.append(run_exp1_point(
                g, 6, 6, b, t_grid_6,
                n_outer=no, outer_warm=40, outer_skip=3,
                inner_warm=iw, inner_meas=im, inner_skip=1,
                tree_fix=1, seed_base=3000000 + g * 10000 + bi * 100,
            ))

    all_res["exp1_4x8_tree"] = exp1_4
    all_res["exp1_4x8_unfixed"] = exp1_4_unfix
    all_res["exp1_6x12_tree"] = exp1_6

    # ========================================================================
    # EXPERIMENT 2: PLANE-PRESERVING (sym9_spatial, sym27_temporal) BLOCKING
    # ========================================================================
    print("\n" + "=" * 78)
    print("EXPERIMENT 2: PLANE-PRESERVING (sym9_spatial, sym27_temporal) vs iso_sym27 vs str2 (16^4 -> 8^4 -> 4^4)")
    print("=" * 78)
    exp2 = []
    for bi, b in enumerate([2.20, 2.30, 2.50]):
        exp2.append(run_exp2_point(0, 16, b, n_warm=128, n_meas=160, n_skip=1, seed_base=4000000 + bi * 1000))
    # O(2) control at b_0 = 2.30
    exp2.append(run_exp2_point(2, 16, 2.30, n_warm=128, n_meas=120, n_skip=1, seed_base=4200000))
    all_res["exp2_rp_blocking"] = exp2

    all_res["total_elapsed_s"] = round(time.time() - t_start, 2)
    out_path = os.path.join(DIR, "wave18_slice_and_rp_results.json")
    with open(out_path, "w") as f:
        json.dump(all_res, f, indent=2)
    print(f"\nALL DONE in {all_res['total_elapsed_s']:.1f}s -> {out_path}", flush=True)


if __name__ == "__main__":
    main()
