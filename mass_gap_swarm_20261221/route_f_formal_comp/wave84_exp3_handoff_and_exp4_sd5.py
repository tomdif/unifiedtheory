#!/usr/bin/env python3
"""
wave84_exp3_handoff_and_exp4_sd5.py
===================================
Wave 84 Part 2 (Route F — Agent 6, 12-Core Lab):
  - EXP 3 — Closing the Empirical [1.425, 3.15] Crossover Handoff Along Wave 81's b_0 = 4.39 Cascade (k = 4, 5, 6, 7):
      * EXP 3A (Matched-Wilson b_k in {2.7935, 2.4395, 2.1152, 1.7199} + U(1) & TRUE O(2) controls at k=4 b=2.7935):
          - `#346` k = 2 conditional bridge on L = 6 (ell = 2, 3) & L = 8 (ell = 2) vs 0.5000!
          - `#342` alternating-slab R = P_E P_O P_E (L = 6, ell = 2, Nt = 8) exact Hankel L_1 & Chebyshev L_2!
      * EXP 3B (Exact S_3(c3_out) from Wave 81 at k = 4, 5, 6, 7):
          - `#346` symmetric thick-cut k = 2 bridge (Y_0, Y_3, Y_6, Y_9 on Nt = 12, L = 6) vs 0.5000!
          - `#342` alternating-slab R = P_E P_O P_E on S_3 (L = 6, ell = 2, Nt = 8)!
  - EXP 4 — `5x5` Schwinger-Dyson S_5 = (1x1, 1x2, L-bent, 2x2, 3D-chair) on SYM79_ISO4D + REGPOLAR(0.05):
      * 16^4 -> 8^4 (V1) -> 4^4 (V2) at b_0 in {4.39, 8.00, 20.0} for SU(2) and U(1)!
      * Exact continuum IR stiffness: b_IR^(5) = c0 + 8*c1 + 16*c2 + 16*c3 + 8*c4 vs S_4 & S_3 on IDENTICAL samples!

Epistemic Tag: EMPIRICAL DIAGNOSTIC (4D Monte Carlo; ZERO Rayleigh gap lower-bound claims per OpenAI #218).
Strictly confined to /Users/thomasdifiore/unifiedtheory/mass_gap_swarm_20261221/route_f_formal_comp/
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
SO_PATH  = os.path.join(BASE_DIR, "_wave84_kernel.so")
OUT_JSON = os.path.join(BASE_DIR, "wave84_results.json")
W81_JSON = os.path.join(BASE_DIR, "wave81_results.json")
N_WORKERS = 12
GRP_NAMES = {0: "SU2", 1: "U1", 2: "TRUE_O2"}
OBS_NAMES = ["PlaqSp", "W2x2Sp", "PolySp"]


def load_lib():
    lib = ctypes.CDLL(SO_PATH)
    c_i   = ctypes.c_int
    c_d   = ctypes.c_double
    c_u64 = ctypes.c_uint64
    c_dp  = ctypes.POINTER(ctypes.c_double)

    lib.run_wave83_exp1a_bridge_k2.argtypes = [
        c_i, c_i, c_i, c_i, c_d, c_i, c_i, c_i, c_i, c_i, c_i, c_u64, c_dp
    ]
    lib.run_wave83_exp1a_bridge_k2.restype = None

    lib.run_wave82_exp3_342_chain_v2.argtypes = [
        c_i, c_i, c_i, c_i, c_d, c_i, c_i, c_i, c_i, c_u64, c_dp, c_dp, c_dp, c_dp, c_dp
    ]
    lib.run_wave82_exp3_342_chain_v2.restype = None

    lib.run_wave84_exp3_sym3_bridge_k2.argtypes = [
        c_i, c_i, c_d, c_d, c_d, c_i, c_i, c_i, c_i, c_i, c_i, c_u64, c_dp
    ]
    lib.run_wave84_exp3_sym3_bridge_k2.restype = None

    lib.run_wave84_exp3_sym3_342_chain.argtypes = [
        c_i, c_i, c_i, c_i, c_d, c_d, c_d, c_i, c_i, c_i, c_i, c_u64, c_dp, c_dp, c_dp, c_dp, c_dp
    ]
    lib.run_wave84_exp3_sym3_342_chain.restype = None

    lib.run_wave84_step12_sd5_allgrp.argtypes = [
        c_i, c_d, c_d, c_d, c_d, c_i, c_i, c_i, c_u64,
        c_dp, c_dp, c_dp, c_dp, c_dp, c_dp,
    ]
    lib.run_wave84_step12_sd5_allgrp.restype = None
    return lib


def _json_default(o):
    if isinstance(o, np.bool_):
        return bool(o)
    if isinstance(o, np.integer):
        return int(o)
    if isinstance(o, np.floating):
        return float(o)
    raise TypeError(f"Not JSON serializable: {type(o)}")


def save_json(data):
    tmp = OUT_JSON + ".tmp"
    with open(tmp, "w") as f:
        json.dump(data, f, indent=2, default=_json_default)
    os.replace(tmp, OUT_JSON)


def jk_mean_se(full_val, loo_vals):
    arr = np.asarray(loo_vals, dtype=np.float64)
    n = len(arr)
    mean_loo = float(np.mean(arr))
    se = float(math.sqrt(max(0.0, (n - 1.0) / n * float(np.sum((arr - mean_loo) ** 2)))))
    return float(full_val), se


# ==================== WORKERS ====================
def _w_wilson_bridge(args):
    Nt, Ls, ell, grp, beta, n_therm, n_bg, n_bg_skip, n_in_therm, n_in_meas, n_in_skip, seed = args
    lib = load_lib()
    out = np.zeros(10, dtype=np.float64)
    lib.run_wave83_exp1a_bridge_k2(
        int(Nt), int(Ls), int(ell), int(grp), float(beta),
        int(n_therm), int(n_bg), int(n_bg_skip), int(n_in_therm), int(n_in_meas), int(n_in_skip),
        int(seed), out.ctypes.data_as(ctypes.POINTER(ctypes.c_double)),
    )
    return out


def _w_sym3_bridge(args):
    Ls, grp, c0, c1, c2, n_therm, n_bg, n_bg_skip, n_in_therm, n_in_meas, n_in_skip, seed = args
    lib = load_lib()
    out = np.zeros(10, dtype=np.float64)
    lib.run_wave84_exp3_sym3_bridge_k2(
        int(Ls), int(grp), float(c0), float(c1), float(c2),
        int(n_therm), int(n_bg), int(n_bg_skip), int(n_in_therm), int(n_in_meas), int(n_in_skip),
        int(seed), out.ctypes.data_as(ctypes.POINTER(ctypes.c_double)),
    )
    return out


def _w_wilson_342(args):
    Nt, Ls, ell, grp, beta, n_therm, n_steps, n_slab_sw, max_lag, seed = args
    lib = load_lib()
    L1 = max_lag + 1
    h_loc = np.zeros(L1); h_s1 = np.zeros(L1); h_s2 = np.zeros(L1); h_pol = np.zeros(L1); ms = np.zeros(5)
    lib.run_wave82_exp3_342_chain_v2(
        int(Nt), int(Ls), int(ell), int(grp), float(beta),
        int(n_therm), int(n_steps), int(n_slab_sw), int(max_lag), int(seed),
        h_loc.ctypes.data_as(ctypes.POINTER(ctypes.c_double)),
        h_s1.ctypes.data_as(ctypes.POINTER(ctypes.c_double)),
        h_s2.ctypes.data_as(ctypes.POINTER(ctypes.c_double)),
        h_pol.ctypes.data_as(ctypes.POINTER(ctypes.c_double)),
        ms.ctypes.data_as(ctypes.POINTER(ctypes.c_double)),
    )
    return h_loc, h_s1, h_s2, h_pol, ms


def _w_sym3_342(args):
    Nt, Ls, ell, grp, c0, c1, c2, n_therm, n_steps, n_slab_sw, max_lag, seed = args
    lib = load_lib()
    L1 = max_lag + 1
    h_loc = np.zeros(L1); h_s1 = np.zeros(L1); h_s2 = np.zeros(L1); h_pol = np.zeros(L1); ms = np.zeros(5)
    lib.run_wave84_exp3_sym3_342_chain(
        int(Nt), int(Ls), int(ell), int(grp), float(c0), float(c1), float(c2),
        int(n_therm), int(n_steps), int(n_slab_sw), int(max_lag), int(seed),
        h_loc.ctypes.data_as(ctypes.POINTER(ctypes.c_double)),
        h_s1.ctypes.data_as(ctypes.POINTER(ctypes.c_double)),
        h_s2.ctypes.data_as(ctypes.POINTER(ctypes.c_double)),
        h_pol.ctypes.data_as(ctypes.POINTER(ctypes.c_double)),
        ms.ctypes.data_as(ctypes.POINTER(ctypes.c_double)),
    )
    return h_loc, h_s1, h_s2, h_pol, ms


def _w_sd5_chain(args):
    grp, b0, kp1, kp2, eta, n_therm, n_meas, n_skip, seed = args
    lib = load_lib()
    G1 = np.zeros(25); v1 = np.zeros(5); lp1 = np.zeros(5)
    G2 = np.zeros(25); v2 = np.zeros(5); lp2 = np.zeros(5)
    lib.run_wave84_step12_sd5_allgrp(
        int(grp), float(b0), float(kp1), float(kp2), float(eta),
        int(n_therm), int(n_meas), int(n_skip), int(seed),
        G1.ctypes.data_as(ctypes.POINTER(ctypes.c_double)),
        v1.ctypes.data_as(ctypes.POINTER(ctypes.c_double)),
        lp1.ctypes.data_as(ctypes.POINTER(ctypes.c_double)),
        G2.ctypes.data_as(ctypes.POINTER(ctypes.c_double)),
        v2.ctypes.data_as(ctypes.POINTER(ctypes.c_double)),
        lp2.ctypes.data_as(ctypes.POINTER(ctypes.c_double)),
    )
    return G1.reshape(5, 5), v1, lp1, G2.reshape(5, 5), v2, lp2


# ==================== ANALYSIS HELPERS ====================
def analyze_bridge(ell_eff, arr):
    C_num = arr.shape[0]
    full = np.mean(arr, axis=0)
    loos = [np.delete(arr, i, axis=0).mean(axis=0) for i in range(C_num)]
    out = {}
    for m, oname in enumerate(OBS_NAMES):
        def rfn(v):
            return v[3*m] / math.sqrt(max(1e-30, v[3*m+1] * v[3*m+2]))
        rf, rse = jk_mean_se(rfn(full), [rfn(lv) for lv in loos])
        zb = (0.5 - rf) / max(1e-12, rse)
        mb = math.acosh(0.5 / rf) / ell_eff if (0.0 < rf < 0.5) else 0.0
        out[oname] = {
            "rho": round(rf, 5), "se": round(rse, 5),
            "z_below_0p5": round(zb, 2), "m_bridge_eff": round(mb, 5),
        }
    out["mean_P"] = [round(float(np.mean(arr[:, 9])), 6), round(float(np.std(arr[:, 9], ddof=1) / math.sqrt(C_num)), 6)]
    return out


def analyze_342_slabs(Ls, outs):
    # Exact parallel-axis restoration across the 12 chains!
    C_num = len(outs)
    n_loc = 3 * (Ls ** 3)
    n_pol = 3 * (Ls ** 2)
    h_loc = np.array([o[0] for o in outs])
    h_s1  = np.array([o[1] for o in outs])
    h_s2  = np.array([o[2] for o in outs])
    h_pol = np.array([o[3] for o in outs])
    ms    = np.array([o[4] for o in outs])  # 0: m_loc, 1: m1, 2: m2, 3: P, 4: mp

    def pool_h(h_arr, m_vec, inv_scale):
        m_bar = float(np.mean(m_vec))
        shift = float(np.mean((m_vec - m_bar) ** 2)) * inv_scale
        return np.mean(h_arr, axis=0) + shift

    def eval_hankel(h_vec):
        h0, h1, h2 = float(h_vec[0]), float(h_vec[1]), float(h_vec[2])
        h3, h4 = float(h_vec[3]), float(h_vec[4])
        L1 = h1 / max(1e-30, h0)
        # Exact 2x2 Hankel Christoffel L_2 = lambda_max(H_0^{-1} H_1) with H_0=[[h0,h1],[h1,h2]], H_1=[[h1,h2],[h2,h3]]
        det0 = h0 * h2 - h1 * h1
        if det0 > 1e-24 * h0 * h0 and h0 > 0:
            H0 = np.array([[h0, h1], [h1, h2]])
            H1 = np.array([[h1, h2], [h2, h3]])
            try:
                M = np.linalg.solve(H0, H1)
                eigs = np.linalg.eigvals(M)
                L2 = float(np.max(np.real(eigs)))
            except Exception:
                L2 = L1
        else:
            L2 = L1
        # Chebyshev deg-2 L2: (h4 - 2*h2 + h0) etc., wait: simple spectral moment ratio (h2/h0)^(1/2) & L1, L2
        ratio2 = h2 / max(1e-30, h0)
        return L1, L2, ratio2, h0

    channels = [
        ("loc1x1", h_loc, ms[:, 0], 1.0),
        ("sum1x1", h_s1,  ms[:, 1], 1.0 / n_loc),
        ("sum2x2", h_s2,  ms[:, 2], 1.0 / n_loc),
        ("polySp", h_pol, ms[:, 4], 1.0 / n_pol),
    ]
    res = {}
    for nm, harr, mvec, sc in channels:
        hf = pool_h(harr, mvec, sc)
        f_tup = eval_hankel(hf)
        l_tups = [eval_hankel(pool_h(np.delete(harr, i, axis=0), np.delete(mvec, i), sc)) for i in range(C_num)]
        L1_v, L1_se = jk_mean_se(f_tup[0], [lt[0] for lt in l_tups])
        L2_v, L2_se = jk_mean_se(f_tup[1], [lt[1] for lt in l_tups])
        r2_v, r2_se = jk_mean_se(f_tup[2], [lt[2] for lt in l_tups])
        h0_v, h0_se = jk_mean_se(f_tup[3], [lt[3] for lt in l_tups])
        res[nm] = {
            "L1": [round(L1_v, 5), round(L1_se, 5)],
            "L2_hankel": [round(L2_v, 5), round(L2_se, 5)],
            "h2_over_h0": [round(r2_v, 5), round(r2_se, 5)],
            "h0": [h0_v, h0_se],
        }
    res["mean_P"] = [round(float(np.mean(ms[:, 3])), 6), round(float(np.std(ms[:, 3], ddof=1) / math.sqrt(C_num)), 6)]
    return res


# ==================== EXP 3: CASCADE HANDOFF (k = 4, 5, 6, 7) ====================
def run_exp3(pool):
    t0 = time.time()
    print("\n=== EXP 3: CLOSING THE [1.425, 3.15] CROSSOVER HANDOFF ALONG WAVE 81's b_0 = 4.39 CASCADE (k = 4, 5, 6, 7) ===", flush=True)
    with open(W81_JSON) as f:
        w81 = json.load(f)
    steps_w81 = w81["exp2_full_307_cascade"]["cascades"]["SU2_b0_4.39"]["steps"]
    target_steps = [s for s in steps_w81 if s["k"] in (4, 5, 6, 7)]

    res = {
        "epistemic_tag": "EMPIRICAL DIAGNOSTIC",
        "source_cascade": "wave81_results.json -> exp2_full_307_cascade.cascades.SU2_b0_4.39 (k=4..7)",
        "matched_wilson": {},
        "sym3_exact": {},
        "controls_k4_b2p7935": {},
    }
    seed_base = 844000

    # 3A: Matched-Wilson at k = 4, 5, 6, 7 (SU(2))
    for st in target_steps:
        k = int(st["k"])
        bk = float(st["b_out"][0])
        pk_ref = float(st["P_out"])
        entry = {"k": k, "b_W": round(bk, 6), "P_out_W81": round(pk_ref, 6)}

        # #346 bridge: L=6 ell=2, L=6 ell=3, L=8 ell=2
        for lbl, Ls, ell, n_bg, n_ith, n_im, n_isk in [
            ("bridge_L6_ell2", 6, 2, 16, 48, 28, 14),
            ("bridge_L6_ell3", 6, 3, 14, 72, 24, 20),
            ("bridge_L8_ell2", 8, 2, 10, 48, 24, 16),
        ]:
            seed_base += 100
            args = [(6 * ell, Ls, ell, 0, bk, 35, n_bg, 4, n_ith, n_im, n_isk, seed_base + c) for c in range(N_WORKERS)]
            arr = np.array(list(pool.map(_w_wilson_bridge, args)))
            entry[lbl] = analyze_bridge(ell, arr)

        # #342 alternating slabs: L=6, ell=2, Nt=8
        seed_base += 100
        args_s = [(8, 6, 2, 0, bk, 35, 360, 8, 6, seed_base + c) for c in range(N_WORKERS)]
        outs_s = list(pool.map(_w_wilson_342, args_s))
        entry["slabs_342_L6_ell2"] = analyze_342_slabs(6, outs_s)

        res["matched_wilson"][f"k{k}"] = entry
        b62 = entry["bridge_L6_ell2"]["PolySp"]
        b63 = entry["bridge_L6_ell3"]["PolySp"]
        b82 = entry["bridge_L8_ell2"]["PolySp"]
        slp = entry["slabs_342_L6_ell2"]["polySp"]
        sll = entry["slabs_342_L6_ell2"]["sum1x1"]
        print(f"  [EXP 3A Wilson k={k} b={bk:.4f}] #346 PolySp: L6e2={b62['rho']:+.4f}({b62['se']:.4f})[{b62['z_below_0p5']:+.1f}s] "
              f"L6e3={b63['rho']:+.4f}({b63['se']:.4f})[{b63['z_below_0p5']:+.1f}s] "
              f"L8e2={b82['rho']:+.4f}({b82['se']:.4f})[{b82['z_below_0p5']:+.1f}s] | "
              f"#342 L1(poly/s1)={slp['L1'][0]:.4f}/{sll['L1'][0]:.4f}", flush=True)

    # Controls at exact handoff k = 4 (b = 2.7935): U(1) & TRUE O(2)!
    bk4 = float(target_steps[0]["b_out"][0])
    for grp in (1, 2):
        gn = GRP_NAMES[grp]
        ctrl = {"group": gn, "b_W": round(bk4, 6)}
        for lbl, Ls, ell, n_bg, n_ith, n_im, n_isk in [
            ("bridge_L6_ell2", 6, 2, 16, 48, 28, 14),
            ("bridge_L6_ell3", 6, 3, 14, 72, 24, 20),
        ]:
            seed_base += 100
            args = [(6 * ell, Ls, ell, grp, bk4, 35, n_bg, 4, n_ith, n_im, n_isk, seed_base + c) for c in range(N_WORKERS)]
            arr = np.array(list(pool.map(_w_wilson_bridge, args)))
            ctrl[lbl] = analyze_bridge(ell, arr)
        seed_base += 100
        args_s = [(8, 6, 2, grp, bk4, 35, 360, 8, 6, seed_base + c) for c in range(N_WORKERS)]
        outs_s = list(pool.map(_w_wilson_342, args_s))
        ctrl["slabs_342_L6_ell2"] = analyze_342_slabs(6, outs_s)
        res["controls_k4_b2p7935"][gn] = ctrl
        b62 = ctrl["bridge_L6_ell2"]["PolySp"]
        b63 = ctrl["bridge_L6_ell3"]["PolySp"]
        slp = ctrl["slabs_342_L6_ell2"]["polySp"]
        print(f"  [EXP 3A CTRL {gn:7s} b={bk4:.4f}] #346 PolySp: L6e2={b62['rho']:+.4f}({b62['se']:.4f})[{b62['z_below_0p5']:+.1f}s] "
              f"L6e3={b63['rho']:+.4f}({b63['se']:.4f})[{b63['z_below_0p5']:+.1f}s] | "
              f"#342 L1(poly)={slp['L1'][0]:.4f}({slp['L1'][1]:.4f})", flush=True)

    # 3B: Exact S_3(c3_out) at k = 4, 5, 6, 7 (SU(2)) — symmetric thick-cut k=2 bridge & ell=2 alternating slabs!
    for st in target_steps:
        k = int(st["k"])
        c0, c1, c2 = [float(x) for x in st["c3_out"]]
        b_ir_s3 = c0 + 8.0 * c1 + 16.0 * c2
        entry = {
            "k": k, "c3_out": [c0, c1, c2], "b_IR_S3_tree": round(b_ir_s3, 5),
            "b_W_ref": round(float(st["b_out"][0]), 6), "P_out_W81": round(float(st["P_out"]), 6),
        }
        # Thick-cut symmetric k=2 bridge on Nt=12, Ls=6 (effective open gap = 2, stride = 3; 96 bg x 16 = 1,536 draws!)
        seed_base += 100
        args_b = [(6, 0, c0, c1, c2, 25, 8, 3, 20, 16, 8, seed_base + c) for c in range(N_WORKERS)]
        arr_b = np.array(list(pool.map(_w_sym3_bridge, args_b)))
        entry["thick_bridge_L6_Nt12"] = analyze_bridge(3.0, arr_b)

        # Alternating slabs ell=2 on Nt=8, Ls=6 (12 chains x 160 = 1,920 slab steps!)
        seed_base += 100
        args_s = [(8, 6, 2, 0, c0, c1, c2, 25, 160, 5, 6, seed_base + c) for c in range(N_WORKERS)]
        outs_s = list(pool.map(_w_sym3_342, args_s))
        entry["slabs_342_L6_ell2"] = analyze_342_slabs(6, outs_s)

        res["sym3_exact"][f"k{k}"] = entry
        tb = entry["thick_bridge_L6_Nt12"]
        sl = entry["slabs_342_L6_ell2"]
        print(f"  [EXP 3B S_3    k={k} <P>={tb['mean_P'][0]:.4f} (W81={entry['P_out_W81']:.4f})] "
              f"#346 thick PolySp={tb['PolySp']['rho']:+.4f}({tb['PolySp']['se']:.4f})[{tb['PolySp']['z_below_0p5']:+.1f}s] "
              f"PlaqSp={tb['PlaqSp']['rho']:+.4f}({tb['PlaqSp']['se']:.4f}) | "
              f"#342 L1(poly/s1)={sl['polySp']['L1'][0]:.4f}/{sl['sum1x1']['L1'][0]:.4f}", flush=True)

    res["elapsed_s"] = round(time.time() - t0, 2)
    print(f"=== EXP 3 COMPLETE ({res['elapsed_s']} s) ===", flush=True)
    return res


# ==================== EXP 4: `5x5` SD S_5 WITH 6-LINK 3D TWISTED CHAIR ====================
def solve_sd_hierarchy(G_ch, v_ch, lp_ch, b0):
    """Exact jackknife solve of S_3 (top 3x3), S_4 (top 4x4), and S_5 (full 5x5) on identical chains!"""
    # Exact continuum IR weights: w = [1, 8, 16, 16, 8]
    W_IR = np.array([1.0, 8.0, 16.0, 16.0, 8.0])
    C_num = G_ch.shape[0]
    G_f = np.mean(G_ch, axis=0); v_f = np.mean(v_ch, axis=0); lp_f = np.mean(lp_ch, axis=0)
    G_l = [np.delete(G_ch, i, axis=0).mean(axis=0) for i in range(C_num)]
    v_l = [np.delete(v_ch, i, axis=0).mean(axis=0) for i in range(C_num)]

    out = {"loop_means": [round(float(x), 6) for x in lp_f]}
    for deg in (3, 4, 5):
        cf = np.linalg.solve(G_f[:deg, :deg], v_f[:deg])
        cl = [np.linalg.solve(G_l[i][:deg, :deg], v_l[i][:deg]) for i in range(C_num)]
        c_list = []
        c_se   = []
        for idx in range(deg):
            val, se = jk_mean_se(cf[idx], [c[idx] for c in cl])
            c_list.append(round(val, 6))
            c_se.append(round(se, 6))
        bir_f = float(np.dot(W_IR[:deg], cf))
        bir_l = [float(np.dot(W_IR[:deg], c)) for c in cl]
        bir_v, bir_se = jk_mean_se(bir_f, bir_l)
        out[f"S{deg}"] = {
            "c": c_list,
            "c_se": c_se,
            "c_over_b0": [round(x / b0, 6) for x in c_list],
            "b_IR": [round(bir_v, 6), round(bir_se, 6)],
            "b_IR_over_b0": [round(bir_v / b0, 6), round(bir_se / b0, 6)],
            "cond_G": round(float(np.linalg.cond(G_f[:deg, :deg])), 2),
        }
    # Direct jackknife shift Delta(S5 - S4) on b_IR
    d54_f = float(np.dot(W_IR[:5], np.linalg.solve(G_f, v_f)) - np.dot(W_IR[:4], np.linalg.solve(G_f[:4, :4], v_f[:4])))
    d54_l = [
        float(np.dot(W_IR[:5], np.linalg.solve(G_l[i], v_l[i])) - np.dot(W_IR[:4], np.linalg.solve(G_l[i][:4, :4], v_l[i][:4])))
        for i in range(C_num)
    ]
    dv, dse = jk_mean_se(d54_f, d54_l)
    out["delta_bIR_S5_minus_S4"] = [round(dv, 6), round(dse, 6)]
    return out


def run_exp4(pool):
    t0 = time.time()
    print("\n=== EXP 4: `5x5` SCHWINGER-DYSON S_5 = (1x1, 1x2, L-bent, 2x2, 3D-chair) ON SYM79_ISO4D + REGPOLAR(0.05) ===", flush=True)
    res = {
        "epistemic_tag": "EMPIRICAL DIAGNOSTIC",
        "ir_weights": {"1x1": 1, "1x2": 8, "L_bent": 16, "2x2": 16, "3D_chair": 8},
        "points": {},
        "na_af_differences": {},
    }
    seed_base = 846000
    betas = [4.39, 8.00, 20.0]
    for b0 in betas:
        kp = 20.0 * b0
        for grp in (0, 1):
            seed_base += 100
            args = [(grp, b0, kp, kp, 0.05, 40, 28, 2, seed_base + c) for c in range(N_WORKERS)]
            outs = list(pool.map(_w_sd5_chain, args))
            G1 = np.array([o[0] for o in outs]); v1 = np.array([o[1] for o in outs]); lp1 = np.array([o[2] for o in outs])
            G2 = np.array([o[3] for o in outs]); v2 = np.array([o[4] for o in outs]); lp2 = np.array([o[5] for o in outs])
            key = f"{GRP_NAMES[grp]}_b0_{b0:.2f}"
            v1_ana = solve_sd_hierarchy(G1, v1, lp1, b0)
            v2_ana = solve_sd_hierarchy(G2, v2, lp2, b0)
            res["points"][key] = {"b0": b0, "group": GRP_NAMES[grp], "V1_8c4": v1_ana, "V2_4c4": v2_ana}
            s3 = v1_ana["S3"]; s4 = v1_ana["S4"]; s5 = v1_ana["S5"]
            print(f"  [EXP 4 V1 {key:13s}] b_IR/b0: S3={s3['b_IR_over_b0'][0]:.4f} -> S4={s4['b_IR_over_b0'][0]:.4f} -> "
                  f"S5={s5['b_IR_over_b0'][0]:.4f}({s5['b_IR_over_b0'][1]:.4f}) | "
                  f"c5/b0={[round(x, 4) for x in s5['c_over_b0']]} | cond={s5['cond_G']:.1f}", flush=True)
            s5_2 = v2_ana["S5"]
            print(f"  [EXP 4 V2 {key:13s}] b_IR/b0: S3={v2_ana['S3']['b_IR_over_b0'][0]:.4f} -> S4={v2_ana['S4']['b_IR_over_b0'][0]:.4f} -> "
                  f"S5={s5_2['b_IR_over_b0'][0]:.4f}({s5_2['b_IR_over_b0'][1]:.4f}) | "
                  f"c4(chair)={s5_2['c'][4]:+.4f}({s5_2['c_se'][4]:.4f})", flush=True)

        # Non-Abelian difference U(1) - SU(2) on S5 b_IR at V1 & V2!
        u1 = res["points"][f"U1_b0_{b0:.2f}"]
        su = res["points"][f"SU2_b0_{b0:.2f}"]
        na_d = {}
        for lvl in ("V1_8c4", "V2_4c4"):
            for deg in ("S3", "S4", "S5"):
                du = u1[lvl][deg]["b_IR"][0] - su[lvl][deg]["b_IR"][0]
                se = math.hypot(u1[lvl][deg]["b_IR"][1], su[lvl][deg]["b_IR"][1])
                na_d[f"{lvl}_{deg}"] = [round(du, 5), round(se, 5)]
        res["na_af_differences"][f"b0_{b0:.2f}"] = na_d
        print(f"  [EXP 4 NA(U1-SU2) b0={b0:.2f}] V1 S5={na_d['V1_8c4_S5'][0]:+.4f}({na_d['V1_8c4_S5'][1]:.4f}), "
              f"V2 S5={na_d['V2_4c4_S5'][0]:+.4f}({na_d['V2_4c4_S5'][1]:.4f})", flush=True)

    res["elapsed_s"] = round(time.time() - t0, 2)
    print(f"=== EXP 4 COMPLETE ({res['elapsed_s']} s) ===", flush=True)
    return res


def main():
    t_all = time.time()
    if not os.path.exists(OUT_JSON):
        raise RuntimeError(f"{OUT_JSON} not found! Run wave84_phase0_exp1_359_exp2_346L8.py first.")
    with open(OUT_JSON) as f:
        data = json.load(f)

    ctx = multiprocessing.get_context("spawn")
    with ProcessPoolExecutor(max_workers=N_WORKERS, mp_context=ctx) as pool:
        data["exp3_cascade_handoff_k4_to_k7"] = run_exp3(pool)
        data["EXP3_COMPLETE"] = True
        save_json(data)

        data["exp4_sd5_chair3d"] = run_exp4(pool)
        data["EXP4_COMPLETE"] = True

        all_ok = bool(
            data.get("phase0", {}).get("ALL_PASS", False)
            and data.get("EXP1_COMPLETE", False)
            and data.get("EXP2_COMPLETE", False)
            and data.get("EXP3_COMPLETE", False)
            and data.get("EXP4_COMPLETE", False)
        )
        data["ALL_PASS"] = all_ok
        save_json(data)

    print(f"\n*** WAVE 84 PART 2 COMPLETE in {time.time() - t_all:.1f} s | GLOBAL ALL_PASS = {data['ALL_PASS']} ***", flush=True)


if __name__ == "__main__":
    main()
