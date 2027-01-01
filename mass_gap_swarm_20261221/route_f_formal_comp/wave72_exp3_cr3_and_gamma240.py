#!/usr/bin/env python3
"""
wave72_exp3_cr3_and_gamma240.py
===============================
Wave 72 EXP 3 — `EMPIRICAL DIAGNOSTIC` (STRICTLY NO lower-bound claims on sup_f Gamma(f) or gap per #218/#240!):
  1. EXP 3A (`MH3Q CR-3` Single-Slice 3D Spatial-Smeared Plaquette Ratio eta_0):
     - Pure 4D Wilson on 12 x 12^3 (`SU(2)` at b_W in {1.50, 2.00, 2.25, 2.50, 2.70}; `U(1)` & `TRUE O(2)`
       at b_W in {1.50, 2.00, 2.25, 2.50}) across 12 independent Markov chains!
     - Strictly single-time-slice 3D spatial `sym27` + `REGPOLAR(0.05)` blocking k in {0, 1, 2}
       (BOTH deterministic smooth B_eta(M) AND stochastic pinned V_t ~ T_reg(U_t -> V_t)!)
     - Measures exact connected 1-coarse-step ratio eta_0(k) = <O_k(0), O_k(2^k)>_c / Var(O_k)
       (averaged over all t = 0..11 with exact jackknife SE across 12 chains!).
  2. EXP 3B (OpenAI `#240` Single-Bit Plaquette Sign Covariance Gamma_obs on (4n) x (6n)^3):
     - n = 1 (`4 x 6^3`, time sep 2n = 2): b_W in {1.02, 1.50, 2.00, 2.25} across SU(2), U(1), TRUE O(2)
     - n = 2 (`8 x 12^3`, time sep 2n = 4): b_W in {2.00, 2.25, 2.50} across SU(2), U(1), TRUE O(2)
     - Measures median-centered single-bit sign covariance Gamma_obs(k) = Cov(sign(O_k(0) - m), sign(O_k(2n) - m))
       for bare (k=0), 1-step 3D-smeared (k=1), and 2-step 3D-smeared (k=2 at n=2) single-slice observables!

Merges cleanly into `wave72_mechanism_discovery_results.json`.
Strictly inside: /Users/thomasdifiore/unifiedtheory/mass_gap_swarm_20261221/route_f_formal_comp/
"""

import ctypes
import json
import math
import multiprocessing
import os
import sys
import time
from concurrent.futures import ProcessPoolExecutor

for _env in ("OMP_NUM_THREADS", "OPENBLAS_NUM_THREADS", "VECLIB_MAXIMUM_THREADS", "MKL_NUM_THREADS", "NUMEXPR_NUM_THREADS"):
    os.environ[_env] = "1"

import numpy as np

BASE_DIR = "/Users/thomasdifiore/unifiedtheory/mass_gap_swarm_20261221/route_f_formal_comp"
SO_MC    = os.path.join(BASE_DIR, "_wave72_mc_and_cr3_kernel.so")
OUT_JSON = os.path.join(BASE_DIR, "wave72_mechanism_discovery_results.json")

ETA = 0.05
_lib_mc = None
def _dp(a): return a.ctypes.data_as(ctypes.POINTER(ctypes.c_double))

def _get_mc():
    global _lib_mc
    if _lib_mc is None:
        L = ctypes.CDLL(SO_MC)
        dbl_p = ctypes.POINTER(ctypes.c_double)
        L.run_wave72_wilson_cr3_and_gamma240.argtypes = [
            ctypes.c_int, ctypes.c_int, ctypes.c_int, ctypes.c_double, ctypes.c_double,
            ctypes.c_int, ctypes.c_int, ctypes.c_int, ctypes.c_uint64, dbl_p, dbl_p
        ]
        L.run_wave72_wilson_cr3_and_gamma240.restype = None
        _lib_mc = L
    return _lib_mc

def worker_chain_obs(args):
    Nt, Ls, grp, beta, eta, n_therm, n_meas, n_skip, seed = args
    lib = _get_mc()
    obs = np.zeros((n_meas, 5, Nt), dtype=np.float64)
    pm  = ctypes.c_double(0.0)
    lib.run_wave72_wilson_cr3_and_gamma240(Nt, Ls, grp, beta, eta, n_therm, n_meas, n_skip, seed, _dp(obs), ctypes.byref(pm))
    return obs, float(pm.value)

def eval_eta0_from_obs(obs_all, ch, dt):
    """Exact connected ratio eta_0 = Cov(O(t), O(t+dt)) / Var(O(t)) averaged over all t, with jackknife SE over chains!"""
    # obs_all shape: (n_chains, n_meas, 5, Nt)
    nc = obs_all.shape[0]
    def calc(arr):
        x = arr[:, :, ch, :] # (C, M, Nt)
        mu = float(np.mean(x))
        xc = x - mu
        var = float(np.mean(xc * xc))
        cov = float(np.mean(xc * np.roll(xc, -dt, axis=2)))
        return cov / max(1e-30, var), var, cov
    full, var_f, cov_f = calc(obs_all)
    jk = []
    for i in range(nc):
        mask = [j for j in range(nc) if j != i]
        r_i, _, _ = calc(obs_all[mask])
        jk.append(r_i)
    jk = np.array(jk)
    se = math.sqrt((nc - 1.0) / float(nc) * float(np.sum((jk - np.mean(jk))**2)))
    return [float(full), float(se)], float(var_f), float(cov_f)

def eval_gamma240_from_obs(obs_all, ch, dt):
    """Exact OpenAI #240 median-centered single-bit sign covariance Gamma_obs = Cov(sign(O(t)-m), sign(O(t+dt)-m))!"""
    nc = obs_all.shape[0]
    def calc(arr):
        x = arr[:, :, ch, :]
        med = float(np.median(x))
        s = np.where(x >= med, 1.0, -1.0)
        ms = float(np.mean(s))
        sc = s - ms
        return float(np.mean(sc * np.roll(sc, -dt, axis=2)))
    full = calc(obs_all)
    jk = []
    for i in range(nc):
        mask = [j for j in range(nc) if j != i]
        jk.append(calc(obs_all[mask]))
    jk = np.array(jk)
    se = math.sqrt((nc - 1.0) / float(nc) * float(np.sum((jk - np.mean(jk))**2)))
    return [float(full), float(se)]

def main():
    t0 = time.time()
    print("=" * 118, flush=True)
    print("WAVE 72 EXP 3 — CROSSOVER-CORE `MH3Q CR-3` (eta_0) & OPENAI `#240` SINGLE-BIT SIGN COVARIANCE (Gamma_obs)", flush=True)
    print("  STRICTLY EMPIRICAL DIAGNOSTIC (NO lower-bound claims on sup_f Gamma(f) or gap!)", flush=True)
    print("=" * 118, flush=True)

    if os.path.exists(OUT_JSON):
        with open(OUT_JSON) as f: results = json.load(f)
    else:
        results = {"meta": {"wave": 72, "date": "2026-12-26"}}
    def save_json():
        with open(OUT_JSON, "w") as f: json.dump(results, f, indent=2)

    mp_ctx = multiprocessing.get_context("spawn")
    with ProcessPoolExecutor(max_workers=12, mp_context=mp_ctx) as pool:
        # ==============================================================================
        # EXP 3A: MH3Q CR-3 ON 12 x 12^3 (SINGLE-SLICE 3D SPATIAL SYM27 + REGPOLAR(0.05))
        # ==============================================================================
        print("\n[EXP 3A: `MH3Q CR-3` SINGLE-SLICE 3D SPATIAL-SMEARED PLAQUETTE RATIO eta_0 ON 12 x 12^3]", flush=True)
        t3a = time.time()
        exp3a = {}
        cr3_specs = [
            (0, "SU2", 1.50), (0, "SU2", 2.00), (0, "SU2", 2.25), (0, "SU2", 2.50), (0, "SU2", 2.70),
            (1, "U1",  1.50), (1, "U1",  2.00), (1, "U1",  2.25), (1, "U1",  2.50),
            (2, "O2",  1.50), (2, "O2",  2.00), (2, "O2",  2.25), (2, "O2",  2.50),
        ]
        for idx, (grp, gname, bw) in enumerate(cr3_specs):
            jobs = [(12, 12, grp, bw, ETA, 80, 240, 3, 726000 + idx*100 + c) for c in range(12)]
            outs = list(pool.map(worker_chain_obs, jobs))
            obs_all = np.stack([x[0] for x in outs], axis=0) # (12, 240, 5, 12)
            p_bar = float(np.mean([x[1] for x in outs]))
            # Measure eta_0(k) at time sep n = 2^k for k=0 (dt=1), k=1 (dt=2, det ch=1 & pin ch=3), k=2 (dt=4, det ch=2 & pin ch=4)!
            e0_k0,  v0, _  = eval_eta0_from_obs(obs_all, 0, 1)
            e0_k1d, v1d, _ = eval_eta0_from_obs(obs_all, 1, 2)
            e0_k2d, v2d, _ = eval_eta0_from_obs(obs_all, 2, 4)
            e0_k1p, v1p, _ = eval_eta0_from_obs(obs_all, 3, 2)
            e0_k2p, v2p, _ = eval_eta0_from_obs(obs_all, 4, 4)
            key = f"{gname}_b{bw:.2f}"
            exp3a[key] = {
                "group": gname, "b_W": bw, "Nt": 12, "Ls": 12, "plaq_mean": p_bar,
                "k0_dt1":      {"eta0": e0_k0,  "var": v0},
                "k1_det_dt2":  {"eta0": e0_k1d, "var": v1d},
                "k2_det_dt4":  {"eta0": e0_k2d, "var": v2d},
                "k1_pin_dt2":  {"eta0": e0_k1p, "var": v1p},
                "k2_pin_dt4":  {"eta0": e0_k2p, "var": v2p},
            }
            print(f"  [{key:10s} <P>={p_bar:.4f}] eta_0 DET(k=0,1,2 / dt=1,2,4)=({e0_k0[0]:+.4f}({e0_k0[1]:.4f}), {e0_k1d[0]:+.4f}({e0_k1d[1]:.4f}), {e0_k2d[0]:+.4f}({e0_k2d[1]:.4f})) | "
                  f"PIN(k=1,2)=({e0_k1p[0]:+.4f}({e0_k1p[1]:.4f}), {e0_k2p[0]:+.4f}({e0_k2p[1]:.4f}))", flush=True)
        print(f"  [EXP 3A done in {time.time()-t3a:.1f}s]", flush=True)
        results["exp3a_mh3q_cr3_eta0"] = exp3a
        save_json()

        # ==============================================================================
        # EXP 3B: OPENAI #240 SINGLE-BIT PLAQUETTE SIGN COVARIANCE Gamma_obs ON (4n) x (6n)^3
        # ==============================================================================
        print("\n[EXP 3B: OPENAI `#240` MEDIAN-CENTERED SINGLE-BIT SIGN COVARIANCE Gamma_obs ON 4x6^3 (n=1) & 8x12^3 (n=2)]", flush=True)
        t3b = time.time()
        exp3b = {}
        g240_specs = [
            # n = 1: 4 x 6^3, dt = 2n = 2
            (1, 4,  6, 100, 600, 3, 1.02),
            (1, 4,  6, 100, 600, 3, 1.50),
            (1, 4,  6, 100, 600, 3, 2.00),
            (1, 4,  6, 100, 600, 3, 2.25),
            # n = 2: 8 x 12^3, dt = 2n = 4
            (2, 8, 12,  80, 300, 3, 2.00),
            (2, 8, 12,  80, 300, 3, 2.25),
            (2, 8, 12,  80, 300, 3, 2.50),
        ]
        for sidx, (n_sc, Nt, Ls, nth, nms, nsk, bw) in enumerate(g240_specs):
            dt = 2 * n_sc
            for grp, gname in [(0, "SU2"), (1, "U1"), (2, "O2")]:
                jobs = [(Nt, Ls, grp, bw, ETA, nth, nms, nsk, 728000 + sidx*300 + grp*30 + c) for c in range(12)]
                outs = list(pool.map(worker_chain_obs, jobs))
                obs_all = np.stack([x[0] for x in outs], axis=0)
                p_bar = float(np.mean([x[1] for x in outs]))
                g_k0  = eval_gamma240_from_obs(obs_all, 0, dt)
                g_k1d = eval_gamma240_from_obs(obs_all, 1, dt)
                g_k1p = eval_gamma240_from_obs(obs_all, 3, dt)
                e_k0,  _, _ = eval_eta0_from_obs(obs_all, 0, dt)
                e_k1d, _, _ = eval_eta0_from_obs(obs_all, 1, dt)
                row = {
                    "n": n_sc, "Nt": Nt, "Ls": Ls, "dt": dt, "group": gname, "b_W": bw, "plaq_mean": p_bar,
                    "Gamma_k0_bare": g_k0, "Gamma_k1_det": g_k1d, "Gamma_k1_pin": g_k1p,
                    "eta_k0_dt2n": e_k0, "eta_k1_det_dt2n": e_k1d,
                }
                k2_s = ""
                if Ls % 4 == 0:
                    g_k2d = eval_gamma240_from_obs(obs_all, 2, dt)
                    g_k2p = eval_gamma240_from_obs(obs_all, 4, dt)
                    e_k2d, _, _ = eval_eta0_from_obs(obs_all, 2, dt)
                    row["Gamma_k2_det"] = g_k2d; row["Gamma_k2_pin"] = g_k2p; row["eta_k2_det_dt2n"] = e_k2d
                    k2_s = f" | k2_det={g_k2d[0]:+.4f}({g_k2d[1]:.4f}) pin={g_k2p[0]:+.4f}({g_k2p[1]:.4f})"
                key = f"n{n_sc}_{gname}_b{bw:.2f}"
                exp3b[key] = row
                print(f"  [{key:14s} dt={dt} <P>={p_bar:.4f}] Gamma_obs: bare={g_k0[0]:+.4f}({g_k0[1]:.4f}) | "
                      f"k1_det={g_k1d[0]:+.4f}({g_k1d[1]:.4f}) pin={g_k1p[0]:+.4f}({g_k1p[1]:.4f}){k2_s}", flush=True)
        print(f"  [EXP 3B done in {time.time()-t3b:.1f}s]", flush=True)
        results["exp3b_openai240_sign_cov"] = exp3b
        results["meta"]["exp3_elapsed_s"] = round(time.time() - t0, 2)
        save_json()

    print("=" * 118, flush=True)
    print(f"WAVE 72 EXP 3 COMPLETE in {time.time()-t0:.1f}s -> {OUT_JSON}", flush=True)
    print("=" * 118, flush=True)

if __name__ == "__main__":
    main()
