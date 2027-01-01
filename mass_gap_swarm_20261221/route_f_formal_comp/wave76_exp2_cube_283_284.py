#!/usr/bin/env python3
"""
wave76_exp2_cube_283_284.py
===========================
Wave 76 EXP 2 — `EMPIRICAL DIAGNOSTIC` (Direct Empirical Target for OpenAI `#283` / `#284` Wall A Dichotomy!):
  Measures BOTH single-scalar observables of `#283 §5` (`WILSON_PERIODIC_TRACE_LIMIT.md`) & `#284` (`WILSON_SCALE_COMPARISON.md`):
    1. D_B(L) = 2 log Z_B(L/2, L, L, L) - log Z_B(L, L, L, L)  (Target: D_B(L) < c_* = 0.06501317!)
       d/dB D_B(L) = 6 L^4 (<P>_{L/2 x L^3} - <P>_{L^4}),   D_0(L) = 0.
    2. F_B(L) = log Z_B(L, L, L, L) - L^4 f_infty(B)           (Target: F_B(L) < c_*/15 = 0.00433421!)
       d/dB F_B(L) = 6 L^4 (<P>_{L^4} - <P>_{12^4}),        F_0(L) = 0.

  Evaluates L in {4, 6, 8} across dense 21-point grid b in [0, 2.50] (highlighting b in {1.02, 1.40, 2.00, 2.25, 2.50})
  for `SU(2)`, `TRUE O(2)`, and `U(1)`, plus exact 4D free-Maxwell photon Casimir/Stefan-Boltzmann reference!
  Uses CRN-coupled heat-bath TI (`run_wave74_coupled_2cut_ti`) for D_B(L) and matched bulk `12^4` reference for F_B(L).
  ZERO Rayleigh / gap lower-bound claims!

Merges cleanly into `wave76_results.json`.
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
SO_W76   = os.path.join(BASE_DIR, "_wave76_kernel.so")
OUT_JSON = os.path.join(BASE_DIR, "wave76_results.json")

C_STAR_283 = 2.0 * math.log(1.0 + math.exp(-6.785 / 2.0)) - math.log(1.0 + math.exp(-6.785))  # 0.06501316...
F_STAR_284 = C_STAR_283 / 15.0  # 0.00433421...

_lib = None
def _dp(a): return a.ctypes.data_as(ctypes.POINTER(ctypes.c_double))

def _get_lib():
    global _lib
    if _lib is None:
        L = ctypes.CDLL(SO_W76)
        dp = ctypes.POINTER(ctypes.c_double)
        L.run_wave74_coupled_2cut_ti.argtypes = [
            ctypes.c_int, ctypes.c_int, ctypes.c_int, ctypes.c_double,
            ctypes.c_int, ctypes.c_int, ctypes.c_int, ctypes.c_uint64, dp
        ]
        L.run_wave74_coupled_2cut_ti.restype = None
        L.run_wave76_rect_plaq_mean.argtypes = [
            ctypes.c_int, ctypes.c_int, ctypes.c_int, ctypes.c_double,
            ctypes.c_int, ctypes.c_int, ctypes.c_int, ctypes.c_uint64, dp
        ]
        L.run_wave76_rect_plaq_mean.restype = None
        _lib = L
    return _lib


def exact_free_maxwell_DB_FB_osc(L):
    """Exact 2-polarization non-zero-momentum 4D free-Maxwell photon Casimir contribution to D_B(L) and F_B(L)!"""
    # D_B^{osc}(L) = 2 * sum_{q != 0} log((1 + e^{-(L/2)w}) / (1 - e^{-(L/2)w}))  (+ 3-toron 1.5*log 2 = 1.03972!)
    db_osc = 0.0
    for qx in range(L):
        sx = math.sin(math.pi * qx / L) ** 2
        for qy in range(L):
            sy = math.sin(math.pi * qy / L) ** 2
            for qz in range(L):
                if qx == 0 and qy == 0 and qz == 0:
                    continue
                sz = math.sin(math.pi * qz / L) ** 2
                w = 2.0 * math.asinh(math.sqrt(sx + sy + sz))
                e = math.exp(-0.5 * L * w)
                db_osc += 2.0 * math.log((1.0 + e) / (1.0 - e))
    # Continuum 4D Stefan-Boltzmann / Casimir cube excess F_B^{osc}(L) = 2 * (pi^2 / 90) * ... ~ +0.86 (oscillator part via exact lattice zeta)!
    # Exact lattice 2-pol cube free energy excess relative to infinite volume: F_osc(L) = -sum_{k!=0} log(khat^2) + L^4 * int log(khat^2) dk/(2pi)^4!
    ks = 4.0 * (np.sin(np.pi * np.arange(L) / L) ** 2)
    k4 = ks[:, None, None, None] + ks[None, :, None, None] + ks[None, None, :, None] + ks[None, None, None, :]
    # Exact 4D infinite-volume integral int_{[0,2pi)^4} log(sum 4 sin^2(k_mu/2)) dk/(2pi)^4 = 1.999707644517...
    # Compute to 10 digits on L=32 directly once (actually fast: 32^4 is 1M floats -> 0.01s!)
    ks32 = 4.0 * (np.sin(np.pi * np.arange(32) / 32.0) ** 2)
    k4_32 = ks32[:, None, None, None] + ks32[None, :, None, None] + ks32[None, None, :, None] + ks32[None, None, None, :]
    inf_avg = float(np.mean(np.log(k4_32[k4_32 > 1e-14])))  # tiny O(1/32^4) correction
    lp = float(np.sum(np.log(k4[k4 > 1e-14])))
    fb_osc = float((L ** 4) * inf_avg - lp)  # positive Casimir excess!
    return {"D_B_osc_2pol": float(db_osc), "D_B_toron_asymp": 1.5 * math.log(2.0), "D_B_total_asymp": float(db_osc + 1.5 * math.log(2.0)), "F_B_osc_est": fb_osc}


def worker_coupled_db(args):
    Nt_s, Ls, grp, bv, nth, nms, nsk, seed = args
    if bv <= 1e-12:
        return np.array([0.0, 0.0, 0.0, 0.0, 0.0, 1.0], dtype=np.float64)
    lib = _get_lib()
    out = np.zeros(6, dtype=np.float64)
    lib.run_wave74_coupled_2cut_ti(Nt_s, Ls, grp, bv, nth, nms, nsk, seed, _dp(out))
    return out


def worker_bulk_plaq(args):
    L, grp, bv, nth, nms, nsk, seed = args
    if bv <= 1e-12:
        return np.array([0.0, 0.0], dtype=np.float64)
    lib = _get_lib()
    out = np.zeros(2, dtype=np.float64)
    lib.run_wave76_rect_plaq_mean(L, L, grp, bv, nth, nms, nsk, seed, _dp(out))
    return out


def cum_trapz_chains(b_grid, deriv_chains):
    """Exact cumulative trapezoidal integration along b_grid for independent chains [nb, nc]!"""
    nb, nc = deriv_chains.shape
    F_c = np.zeros((nb, nc), dtype=np.float64)
    for i in range(1, nb):
        db = b_grid[i] - b_grid[i - 1]
        F_c[i] = F_c[i - 1] + 0.5 * db * (deriv_chains[i - 1] + deriv_chains[i])
    return F_c


def main():
    t0 = time.time()
    print("=" * 118, flush=True)
    print("WAVE 76 EXP 2 — DIRECT EMPIRICAL TARGET FOR OPENAI `#283/#284` WALL A DICHOTOMY (D_B(L) < 0.06501 & F_B(L) < 0.00433)", flush=True)
    print(f"  Targets: c_* = {C_STAR_283:.8f} | c_*/15 = {F_STAR_284:.8f} | EMPIRICAL DIAGNOSTIC (ZERO gap lower-bound claims!)", flush=True)
    print("=" * 118, flush=True)

    refs = {f"L{L}": exact_free_maxwell_DB_FB_osc(L) for L in (4, 6, 8)}
    for L in (4, 6, 8):
        r = refs[f"L{L}"]
        print(f"  [FREE-MAXWELL REF L={L}]: D_B_osc={r['D_B_osc_2pol']:.4f} + toron={r['D_B_toron_asymp']:.4f} = {r['D_B_total_asymp']:.4f} (>> {C_STAR_283:.4f}!) | F_B_osc={r['F_B_osc_est']:.3f}", flush=True)

    if os.path.exists(OUT_JSON):
        with open(OUT_JSON) as f: results = json.load(f)
    else:
        results = {"meta": {"wave": 76, "date": "2026-12-26"}}
    def save_json():
        with open(OUT_JSON, "w") as f: json.dump(results, f, indent=2)

    b_grid = [0.00, 0.50, 0.90, 0.99, 1.02, 1.08, 1.25, 1.38, 1.40, 1.45, 1.65, 1.80, 1.88, 1.95, 2.00, 2.12, 2.18, 2.25, 2.32, 2.40, 2.50]
    checkpoints = [1.02, 1.40, 2.00, 2.25, 2.50]

    exp2 = {
        "c_star_283": C_STAR_283, "f_star_284": F_STAR_284,
        "b_grid": b_grid, "checkpoints": checkpoints,
        "free_maxwell_refs": refs, "bulk_12c4": {}, "cubes": {},
    }

    mp_ctx = multiprocessing.get_context("spawn")
    with ProcessPoolExecutor(max_workers=12, mp_context=mp_ctx) as pool:
        # 1. Shared bulk 12^4 plaquette baseline across b_grid for SU(2), U(1), TRUE O(2)!
        tb = time.time()
        print("\n  [STEP 1: SHARED BULK 12^4 PLAQUETTE BASELINE FOR F_B(L) (21 b-points x 3 groups)]", flush=True)
        bulk_P = {}  # gname -> array [nb, 12]
        for grp, gn in [(0, "SU2"), (1, "U1"), (2, "O2")]:
            arr = np.zeros((len(b_grid), 12), dtype=np.float64)
            nth = 35 if grp < 2 else 55
            nms = 85 if grp < 2 else 100
            for bi, bv in enumerate(b_grid):
                jobs = [(12, grp, bv, nth, nms, 2, 765000 + grp*10000 + bi*100 + c) for c in range(12)]
                outs = np.array(list(pool.map(worker_bulk_plaq, jobs)))
                arr[bi] = outs[:, 0]
            bulk_P[gn] = arr
            exp2["bulk_12c4"][gn] = [[float(np.mean(arr[i])), float(np.std(arr[i], ddof=1)/math.sqrt(12))] for i in range(len(b_grid))]
            print(f"    [BULK 12^4 {gn:3s}] <P>(1.02 / 1.40 / 2.00 / 2.25 / 2.50) = "
                  + " / ".join(f"{float(np.mean(arr[b_grid.index(bc)])):.5f}" for bc in checkpoints), flush=True)
        print(f"  [Shared bulk 12^4 done in {time.time()-tb:.1f}s]", flush=True)

        # 2. Measure D_B(L) AND F_B(L) for L = 4, 6, 8!
        cube_specs = [
            # (L, nth_su, nms_su, nth_o2, nms_o2, anchor_b0_SU2)
            (4, 60, 1500, 80, 1400, 1.40),
            (6, 50,  500, 70,  480, 1.80),
            (8, 40,  220, 60,  200, 2.00),
        ]
        for L, nth_s, nms_s, nth_o, nms_o, b0_anc in cube_specs:
            tl = time.time()
            lkey = f"L{L}"
            V6 = float(6 * (L ** 4))
            print(f"\n  === CUBE L = {L} ({L//2}x{L}^3 vs {L}^4 vs 12^4, 6*L^4 = {int(V6):,d}) ===", flush=True)
            exp2["cubes"][lkey] = {"L": L, "V6": V6, "anchor_b0_SU2": b0_anc, "groups": {}}
            i_anc = b_grid.index(b0_anc)

            for grp, gn in [(0, "SU2"), (1, "U1"), (2, "O2")]:
                tg = time.time()
                nth = nth_s if grp < 2 else nth_o
                nms = nms_s if grp < 2 else nms_o
                dD_c = np.zeros((len(b_grid), 12), dtype=np.float64)
                dF_c = np.zeros((len(b_grid), 12), dtype=np.float64)
                vrfs = []
                for bi, bv in enumerate(b_grid):
                    jobs = [(L // 2, L, grp, bv, nth, nms, 2, 766000 + L*100000 + grp*10000 + bi*100 + c) for c in range(12)]
                    outs = np.array(list(pool.map(worker_coupled_db, jobs)))  # (12, 6): P_short, P_long(=P_cube), diff, vcrn, vunc, sync
                    dD_c[bi] = V6 * outs[:, 2]                      # 6 L^4 (<P>_{L/2 x L^3} - <P>_{L^4})
                    dF_c[bi] = V6 * (outs[:, 1] - bulk_P[gn][bi])   # 6 L^4 (<P>_{L^4} - <P>_{12^4})
                    vrf = float(np.mean(outs[:, 4])) / max(1e-30, float(np.mean(outs[:, 3]))) if bv > 0 else 1.0
                    vrfs.append(vrf)

                D_c = cum_trapz_chains(b_grid, dD_c)
                F_c = cum_trapz_chains(b_grid, dF_c)
                D_m = np.mean(D_c, axis=1); D_se = np.std(D_c, axis=1, ddof=1) / math.sqrt(12)
                F_m = np.mean(F_c, axis=1); F_se = np.std(F_c, axis=1, ddof=1) / math.sqrt(12)
                # Anchored at b0_anc (eliminates strong-coupling random walk on SU(2)!)
                Da_c = D_c - D_c[i_anc:i_anc+1, :]
                Fa_c = F_c - F_c[i_anc:i_anc+1, :]
                Da_m = np.mean(Da_c, axis=1); Da_se = np.std(Da_c, axis=1, ddof=1) / math.sqrt(12)
                Fa_m = np.mean(Fa_c, axis=1); Fa_se = np.std(Fa_c, axis=1, ddof=1) / math.sqrt(12)

                rows = []
                for bi, bv in enumerate(b_grid):
                    rows.append({
                        "b": bv,
                        "dD_db": [float(np.mean(dD_c[bi])), float(np.std(dD_c[bi], ddof=1)/math.sqrt(12))],
                        "D_B":   [float(D_m[bi]), float(D_se[bi])],
                        "D_B_anc": [float(Da_m[bi]), float(Da_se[bi])],
                        "dF_db": [float(np.mean(dF_c[bi])), float(np.std(dF_c[bi], ddof=1)/math.sqrt(12))],
                        "F_B":   [float(F_m[bi]), float(F_se[bi])],
                        "F_B_anc": [float(Fa_m[bi]), float(Fa_se[bi])],
                        "VRF_DB": float(vrfs[bi]),
                    })
                exp2["cubes"][lkey]["groups"][gn] = {"rows": rows, "elapsed_s": round(time.time() - tg, 1)}
                print(f"    [L={L} {gn:3s} ({time.time()-tg:.1f}s)] Checkpoint table (b = 1.02, 1.40, 2.00, 2.25, 2.50):", flush=True)
                for bc in checkpoints:
                    r = rows[b_grid.index(bc)]
                    print(f"      b={bc:4.2f}: dD/db={r['dD_db'][0]:+8.3f}({r['dD_db'][1]:.3f}) | D_B={r['D_B'][0]:+7.4f}({r['D_B'][1]:.4f}) "
                          f"[anc:{r['D_B_anc'][0]:+7.4f}({r['D_B_anc'][1]:.4f})] | F_B={r['F_B'][0]:+7.4f}({r['F_B'][1]:.4f}) "
                          f"[anc:{r['F_B_anc'][0]:+7.4f}({r['F_B_anc'][1]:.4f})] | VRF={r['VRF_DB']:5.1f}x", flush=True)
                results["exp2_cube_283_284"] = exp2
                save_json()
            print(f"  [Cube L={L} done in {time.time()-tl:.1f}s]", flush=True)

    results["EXP2_COMPLETE"] = True
    save_json()
    print(f"\n[WAVE 76 EXP 2 COMPLETE in {time.time()-t0:.1f}s]", flush=True)


if __name__ == "__main__":
    main()
