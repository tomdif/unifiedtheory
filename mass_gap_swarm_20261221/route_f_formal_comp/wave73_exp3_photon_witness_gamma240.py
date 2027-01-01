#!/usr/bin/env python3
"""
wave73_exp3_photon_witness_gamma240.py
======================================
Wave 73 EXP 3 — `EMPIRICAL DIAGNOSTIC` (STRICTLY NO lower-bound claims on sup_f Gamma(f) or gap per #240!):
1^{--} PHOTON-SENSITIVE & CENTER/TORON-SECTOR `#240` ONE-BIT SIGN COVARIANCE WITNESSES
(`SU(2)` vs `KT-1 U(1)` & `KT-2 TRUE O(2)`):

  Tests 10 strictly single-time-slice, 100% locally & globally gauge-invariant channels (verified < 1e-14 in Phase 0!)
  on `4 x 6^3` (n = 1, dt = 2) AND `8 x 12^3` (n = 2, dt = 4) at b_W in {1.50, 2.00, 2.25, 2.50}:
    ch 0/1: Poly0 (bare / k=1 3D-smeared)      — spatial Polyakov loop Re Tr_norm L_x (Z2 center vs massless toron)
    ch 2/3: Poly_k (bare / k=1 3D-smeared)     — lowest transverse momentum k_y = 2pi/Ls Polyakov loop (ZERO toron const!
                                                 couples LINEARLY to single massless transverse photon on BOTH U(1) & O(2)!)
    ch 4/5: B1_k (bare / k=1 3D-smeared)       — U(1): exact local 1^{--} photon cos(2pi x/Ls) sin(theta_Pxy)
                                                 (exact free-Maxwell scale-invariant prediction: +0.1844 at n=1, +0.1633 at n=2!);
                                                 SU(2)/O(2): exact gauge-inv covariant B_z(x).Ad(U_z)B_z(x+z) Fourier mode!
    ch 6/7: B2_tree_k (bare / k=1 3D-smeared)  — U(1)/O(2): exact locally & globally gauge-inv Z2-even single-photon
                                                 mode energy sum_{6 trans} |B_tilde^{tree}(k_min)|^2 (ZERO toron dependence!);
                                                 SU(2): sum_{6 trans} |P_tilde(k_min)|^2!
    ch 8/9: Plaq_k (bare / k=1 3D-smeared)     — 100% identical on all 3 groups: cos(2pi x/Ls) Re Tr_norm P_xy!

Merges cleanly into `wave73_mechanism_discovery_results.json`.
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
SO_MC73  = os.path.join(BASE_DIR, "_wave73_crossover_and_photon_kernel.so")
OUT_JSON = os.path.join(BASE_DIR, "wave73_mechanism_discovery_results.json")

ETA = 0.05
CH_NAMES = [
    "Poly0_bare", "Poly0_k1",
    "Poly_k_bare", "Poly_k_k1",
    "B1_k_bare", "B1_k_k1",
    "B2_tree_k_bare", "B2_tree_k_k1",
    "Plaq_k_bare", "Plaq_k_k1",
]

_lib_mc = None
def _dp(a): return a.ctypes.data_as(ctypes.POINTER(ctypes.c_double))

def _get_mc():
    global _lib_mc
    if _lib_mc is None:
        L = ctypes.CDLL(SO_MC73)
        dp = ctypes.POINTER(ctypes.c_double)
        L.run_wave73_photon_witness_gamma240.argtypes = [
            ctypes.c_int, ctypes.c_int, ctypes.c_int, ctypes.c_double, ctypes.c_double, ctypes.c_int,
            ctypes.c_int, ctypes.c_int, ctypes.c_int, ctypes.c_uint64, dp, dp
        ]
        L.run_wave73_photon_witness_gamma240.restype = None
        _lib_mc = L
    return _lib_mc

def worker_photon_chain(args):
    Nt, Ls, grp, beta, eta, toron_init, n_therm, n_meas, n_skip, seed = args
    lib = _get_mc()
    obs = np.zeros((n_meas, 10, Nt), dtype=np.float64)
    pm  = ctypes.c_double(0.0)
    lib.run_wave73_photon_witness_gamma240(
        Nt, Ls, grp, beta, eta, toron_init, n_therm, n_meas, n_skip, seed, _dp(obs), ctypes.byref(pm)
    )
    return obs, float(pm.value)

def eval_gamma240_and_rho(obs_all, ch, dt):
    """
    Compute exact OpenAI #240 median-centered single-bit sign covariance:
      Gamma_obs = Cov(sign(O(t) - m), sign(O(t + dt) - m))
    AND connected linear correlation ratio:
      rho_lin   = Cov(O(t), O(t + dt)) / Var(O(t))
    with exact jackknife SE across the 12 independent Markov chains!
    Also computes within-chain median-centered Gamma_within (confirming zero between-chain drift!).
    """
    nc = obs_all.shape[0]
    def calc_pool(arr):
        x = arr[:, :, ch, :]  # (C, M, Nt)
        med = float(np.median(x))
        s = np.where(x >= med, 1.0, -1.0)
        sc = s - float(np.mean(s))
        g = float(np.mean(sc * np.roll(sc, -dt, axis=2)))
        xc = x - float(np.mean(x))
        v = float(np.mean(xc * xc))
        rho = float(np.mean(xc * np.roll(xc, -dt, axis=2))) / max(1e-30, v)
        return g, rho

    g_full, r_full = calc_pool(obs_all)
    jk_g = []; jk_r = []
    for i in range(nc):
        mask = [j for j in range(nc) if j != i]
        gi, ri = calc_pool(obs_all[mask])
        jk_g.append(gi); jk_r.append(ri)
    jk_g = np.array(jk_g); jk_r = np.array(jk_r)
    se_g = math.sqrt((nc - 1.0) / float(nc) * float(np.sum((jk_g - np.mean(jk_g))**2)))
    se_r = math.sqrt((nc - 1.0) / float(nc) * float(np.sum((jk_r - np.mean(jk_r))**2)))

    # Within-chain average Gamma (independent of any between-chain toron spread!)
    gw_list = []
    for i in range(nc):
        x = obs_all[i, :, ch, :]  # (M, Nt)
        med = float(np.median(x))
        s = np.where(x >= med, 1.0, -1.0)
        sc = s - float(np.mean(s))
        gw_list.append(float(np.mean(sc * np.roll(sc, -dt, axis=1))))
    gw_arr = np.array(gw_list)
    gw_m = float(np.mean(gw_arr))
    gw_s = float(np.std(gw_arr, ddof=1) / math.sqrt(nc))

    return {
        "Gamma": [float(g_full), float(se_g)],
        "rho_lin": [float(r_full), float(se_r)],
        "Gamma_within": [gw_m, gw_s],
    }

def exact_free_maxwell_ref(Ls, dt):
    """Exact 4D lattice free-Maxwell single-photon predictions at k = (2pi/Ls, 0, 0), separation dt = Nt/2!"""
    w = 2.0 * math.asinh(math.sin(math.pi / float(Ls)))
    rho = 1.0 / math.cosh(w * float(dt))
    g_b1 = (2.0 / math.pi) * math.asin(rho)
    # Exact bivariate exponential |X|^2 correlation = rho^2
    rho2 = rho * rho
    return {"omega_lat": w, "rho_B1": rho, "Gamma_B1_exact": g_b1, "rho_B2_exact": rho2}

def main():
    t0 = time.time()
    print("=" * 118, flush=True)
    print("WAVE 73 EXP 3 — 1^{--} PHOTON-SENSITIVE & POLYAKOV `#240` SINGLE-BIT SIGN COVARIANCE WITNESSES", flush=True)
    print("  STRICTLY EMPIRICAL DIAGNOSTIC (NO lower-bound claims on sup_f Gamma(f) or gap!)", flush=True)
    print("=" * 118, flush=True)

    ref_n1 = exact_free_maxwell_ref(6, 2)
    ref_n2 = exact_free_maxwell_ref(12, 4)
    print(f"  [EXACT FREE-MAXWELL 1^{{--}} PHOTON TARGETS]:", flush=True)
    print(f"    n=1 (4x6^3,  dt=2): omega={ref_n1['omega_lat']:.5f}, rho_B1={ref_n1['rho_B1']:.5f}, Gamma_B1={ref_n1['Gamma_B1_exact']:+.5f}, rho_B2={ref_n1['rho_B2_exact']:.5f}", flush=True)
    print(f"    n=2 (8x12^3, dt=4): omega={ref_n2['omega_lat']:.5f}, rho_B1={ref_n2['rho_B1']:.5f}, Gamma_B1={ref_n2['Gamma_B1_exact']:+.5f}, rho_B2={ref_n2['rho_B2_exact']:.5f}", flush=True)

    if os.path.exists(OUT_JSON):
        with open(OUT_JSON) as f: results = json.load(f)
    else:
        results = {"meta": {"wave": 73, "date": "2026-12-26"}}
    def save_json():
        with open(OUT_JSON, "w") as f: json.dump(results, f, indent=2)

    exp3 = {
        "free_maxwell_ref": {"n1_4x6_3": ref_n1, "n2_8x12_3": ref_n2},
        "runs": {},
    }

    specs = [
        # n = 1: 4 x 6^3, dt = 2
        (1, 4,  6, 100, 600, 3, 1.50),
        (1, 4,  6, 100, 600, 3, 2.00),
        (1, 4,  6, 100, 600, 3, 2.25),
        (1, 4,  6, 100, 600, 3, 2.50),
        # n = 2: 8 x 12^3, dt = 4
        (2, 8, 12,  80, 300, 3, 1.50),
        (2, 8, 12,  80, 300, 3, 2.00),
        (2, 8, 12,  80, 300, 3, 2.25),
        (2, 8, 12,  80, 300, 3, 2.50),
    ]

    mp_ctx = multiprocessing.get_context("spawn")
    with ProcessPoolExecutor(max_workers=12, mp_context=mp_ctx) as pool:
        for sidx, (n_sc, Nt, Ls, nth, nms, nsk, bw) in enumerate(specs):
            dt = 2 * n_sc
            print(f"\n  --- n={n_sc} ({Nt}x{Ls}^3, dt={dt}) b_W = {bw:.2f} ---", flush=True)
            for grp, gname in [(0, "SU2"), (1, "U1"), (2, "O2")]:
                # Use independent uniform flat toron starts on U(1)/O(2) (unbiased exact Coulomb toron ensemble!)
                tor_init = 1 if grp >= 1 else 0
                jobs = [(Nt, Ls, grp, bw, ETA, tor_init, nth, nms, nsk, 738000 + sidx*300 + grp*30 + c) for c in range(12)]
                outs = list(pool.map(worker_photon_chain, jobs))
                obs_all = np.stack([x[0] for x in outs], axis=0)  # (12, n_meas, 10, Nt)
                p_bar = float(np.mean([x[1] for x in outs]))
                ch_res = {}
                for ci, cname in enumerate(CH_NAMES):
                    ch_res[cname] = eval_gamma240_and_rho(obs_all, ci, dt)
                key = f"n{n_sc}_{gname}_b{bw:.2f}"
                exp3["runs"][key] = {
                    "n": n_sc, "Nt": Nt, "Ls": Ls, "dt": dt, "group": gname, "b_W": bw,
                    "toron_init": bool(tor_init), "plaq_mean": p_bar, "channels": ch_res,
                }
                g_p0  = ch_res["Poly0_k1"]["Gamma"]
                g_pk  = ch_res["Poly_k_k1"]["Gamma"]
                g_b1  = ch_res["B1_k_bare"]["Gamma"]
                g_b1s = ch_res["B1_k_k1"]["Gamma"]
                g_b2  = ch_res["B2_tree_k_bare"]["Gamma"]
                g_plk = ch_res["Plaq_k_k1"]["Gamma"]
                print(f"    [{gname:3s} <P>={p_bar:.4f}] Poly0_k1={g_p0[0]:+.4f}({g_p0[1]:.4f}) | "
                      f"Poly_k_k1={g_pk[0]:+.4f}({g_pk[1]:.4f}) | "
                      f"B1_k(bare/k1)=({g_b1[0]:+.4f}({g_b1[1]:.4f}) / {g_b1s[0]:+.4f}({g_b1s[1]:.4f})) | "
                      f"B2_tree={g_b2[0]:+.4f}({g_b2[1]:.4f}) | Plaq_k1={g_plk[0]:+.4f}({g_plk[1]:.4f})", flush=True)
            results["exp3_photon_witness_gamma240"] = exp3
            save_json()

    # Final global ALL_PASS consolidation
    p0_ok  = bool(results.get("phase0_self_tests", {}).get("ALL_PASS", False))
    e1_ok  = bool(results.get("EXP1_ALL_PASS", False))
    e2_ok  = bool(results.get("EXP2_CALIB_OK", False))
    results["ALL_PASS"] = bool(p0_ok and e1_ok and e2_ok)
    save_json()
    print(f"\n[EXP 3 COMPLETE in {time.time()-t0:.1f}s | GLOBAL ALL_PASS={results['ALL_PASS']}]", flush=True)


if __name__ == "__main__":
    main()
