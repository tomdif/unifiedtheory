#!/usr/bin/env python3
"""
wave78_exp1_pressure_322.py
===========================
Wave 78 EXP 1 — First 4D Empirical Measurement of OpenAI `#322` Thermodynamic Pressure Density:
    b(u; P) = P^{-3} log( Z(u; P^3)^2 / Z(2u; P^3) ) = 2 u [ p(u, P^3) - p(2u, P^3) ]
    d/db b(u; P) = 12 u ( <P>_{u x P^3} - <P>_{2u x P^3} )   [P^3 cancels identically!]

- Exact DETERMINISTIC 4D free-Maxwell Stefan-Boltzmann benchmark (continuum pi^2/(24 u^3), exact lattice
  oscillator, and exact 1-loop compact U(1)/O(2) including P^{-3} torons)!
- On `P = 8`, measures `u in {2, 4, 6}` across `b in {1.02, 1.40, 2.00, 2.25, 2.50}` for:
    * `SU(2)`: smooth exact CRN-coupled upward b-TI from b = 0 -> 2.50 (ZERO 1st-order transition!)
    * `U(1)` & `TRUE O(2)`: exact zero-hysteresis downward CRN-coupled Coulomb TI anchored at exact
      1-loop b = 20.0 -> 2.50 -> 2.25 -> 2.00 (eliminating cold-start 1st-order superheating hysteresis
      across b_c = 1.011 / 1.39!), PLUS confined-phase check at b = 1.02 for `TRUE O(2)`!
- Plus `P = 12` volume-independence spot-check at `u in {2, 4}` (`SU(2)` vs `U(1)` vs `TRUE O(2)`)!

EMPIRICAL DIAGNOSTIC (ZERO #218 Rayleigh gap lower-bound claims; ZERO gap lower bounds!).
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
SO_W78   = os.path.join(BASE_DIR, "_wave78_kernel.so")
OUT_JSON = os.path.join(BASE_DIR, "wave78_results.json")

_lib = None
def _dp(a): return a.ctypes.data_as(ctypes.POINTER(ctypes.c_double))

def _get_lib():
    global _lib
    if _lib is None:
        L = ctypes.CDLL(SO_W78)
        dp = ctypes.POINTER(ctypes.c_double)
        L.run_wave74_coupled_2cut_ti.argtypes = [
            ctypes.c_int, ctypes.c_int, ctypes.c_int, ctypes.c_double,
            ctypes.c_int, ctypes.c_int, ctypes.c_int, ctypes.c_uint64, dp
        ]
        _lib = L
    return _lib


def exact_b_u1_1loop(u, P, b):
    def logZ(L0, Ls):
        V = float(L0 * Ls**3)
        k0 = 4.0 * np.sin(np.pi * np.arange(L0) / L0)**2
        ks = 4.0 * np.sin(np.pi * np.arange(Ls) / Ls)**2
        k4 = k0[:,None,None,None] + ks[None,:,None,None] + ks[None,None,:,None] + ks[None,None,None,:]
        return -1.5 * (V - 1.0) * math.log(2.0 * math.pi * b) + 0.5 * math.log(V) - float(np.sum(np.log(k4[k4 > 1e-14])))
    return (2.0 * logZ(u, P) - logZ(2 * u, P)) / float(P ** 3)


def exact_b_osc_only(u, P):
    s = 0.0
    for qx in range(P):
        sx = math.sin(math.pi * qx / P) ** 2
        for qy in range(P):
            sy = math.sin(math.pi * qy / P) ** 2
            for qz in range(P):
                if qx == 0 and qy == 0 and qz == 0: continue
                sz = math.sin(math.pi * qz / P) ** 2
                w = 2.0 * math.asinh(math.sqrt(sx + sy + sz))
                e = math.exp(-u * w)
                s += 2.0 * math.log((1.0 + e) / (1.0 - e))
    return s / float(P ** 3)


def worker_coupled(args):
    u, P, grp, b, nth, nms, nsk, seed = args
    if b <= 1e-12:
        return np.array([0.0, 0.0, 0.0, 0.0, 0.0, 1.0], dtype=np.float64)
    lib = _get_lib()
    out = np.zeros(6, dtype=np.float64)
    lib.run_wave74_coupled_2cut_ti(u, P, grp, b, nth, nms, nsk, seed, _dp(out))
    return out


def main():
    t0 = time.time()
    print("=" * 118, flush=True)
    print("WAVE 78 EXP 1 — FIRST 4D EMPIRICAL MEASUREMENT OF OPENAI `#322` THERMODYNAMIC PRESSURE DENSITY b(u; P)", flush=True)
    print("  b(u; P) = P^{-3} log(Z(u;P^3)^2 / Z(2u;P^3)) | P = 8 (u=2,4,6) & P = 12 spot-check (u=2,4)", flush=True)
    print("  DETERMINISTIC FREE-MAXWELL BENCHMARK + EMPIRICAL DIAGNOSTIC (ZERO Rayleigh / gap lower bounds!)", flush=True)
    print("=" * 118, flush=True)

    if os.path.exists(OUT_JSON):
        with open(OUT_JSON) as f: results = json.load(f)
    else:
        results = {"meta": {"wave": 78, "date": "2026-12-26"}}
    def save_json():
        with open(OUT_JSON, "w") as f: json.dump(results, f, indent=2)

    # Exact deterministic Stefan-Boltzmann & lattice 1-loop reference!
    sb_ref = {}
    for P in (8, 12):
        sb_ref[f"P{P}"] = {}
        for u in (2, 4, 6):
            sb_c = (math.pi ** 2 / 24.0) / float(u ** 3)
            sb_ref[f"P{P}"][f"u{u}"] = {
                "SB_cont": sb_c, "lat_osc": exact_b_osc_only(u, P),
                "full_1L_b2p0": exact_b_u1_1loop(u, P, 2.0),
                "full_1L_b2p5": exact_b_u1_1loop(u, P, 2.5),
                "full_1L_b20":  exact_b_u1_1loop(u, P, 20.0),
            }
            r = sb_ref[f"P{P}"][f"u{u}"]
            print(f"  [FREE-MAXWELL P={P:2d} u={u}] SB_cont={r['SB_cont']:.5f} | lat_osc={r['lat_osc']:.5f} | full_1L(2.5/20)=({r['full_1L_b2p5']:.5f}/{r['full_1L_b20']:.5f})", flush=True)

    # Grids:
    # Upward smooth SU(2) grid (dense across N_tau = 2, 4, 6 deconfinement transitions 1.88, 2.30, 2.43!):
    b_up = [0.00, 0.55, 1.02, 1.40, 1.65, 1.80, 1.88, 1.95, 2.00, 2.12, 2.18, 2.25, 2.30, 2.35, 2.40, 2.45, 2.50]
    ckpts = [1.02, 1.40, 2.00, 2.25, 2.50]
    # Zero-hysteresis downward Coulomb grid for U(1) & TRUE O(2) (never crosses b_c = 1.011 / 1.39!):
    b_dn = [2.00, 2.25, 2.50, 3.20, 4.50, 7.00, 12.00, 20.00]
    ckpts_coul = [2.00, 2.25, 2.50]

    exp1 = {"sb_ref": sb_ref, "b_up_grid": b_up, "b_down_grid": b_dn, "volumes": {}}

    mp_ctx = multiprocessing.get_context("spawn")
    with ProcessPoolExecutor(max_workers=12, mp_context=mp_ctx) as pool:
        vol_specs = [
            # (P, [(u, nms_su2, nms_coul, anchor_b_su2), ...])
            (8,  [(2, 260, 240, 1.40), (4, 150, 140, 1.80), (6, 110, 100, 2.00)]),
            (12, [(2,  95,  90, 1.40), (4,  55,  55, 1.80)]),
        ]
        for P, u_specs in vol_specs:
            pkey = f"P{P}"
            exp1["volumes"][pkey] = {"P": P, "clocks": {}}
            print(f"\n  ==================== SPATIAL VOLUME P = {P} ({P}^3 = {P**3}) ====================", flush=True)

            for u, nms_su, nms_co, b_anc in u_specs:
                tu = time.time()
                ukey = f"u{u}"
                fac = 12.0 * float(u)
                exp1["volumes"][pkey]["clocks"][ukey] = {"u": u, "anchor_b_SU2": b_anc, "groups": {}}

                # 1. SU(2) smooth exact upward CRN TI from b = 0 -> 2.50!
                dB_su = np.zeros((len(b_up), 12), dtype=np.float64)
                vrfs_su = []
                nth_su = 35 if P == 8 else 25
                for bi, bv in enumerate(b_up):
                    jobs = [(u, P, 0, bv, nth_su, nms_su, 2, 781000 + P*10000 + u*1000 + bi*20 + c) for c in range(12)]
                    outs = np.array(list(pool.map(worker_coupled, jobs)))
                    dB_su[bi] = fac * outs[:, 2]
                    vrfs_su.append(float(np.mean(outs[:, 4])) / max(1e-30, float(np.mean(outs[:, 3]))) if bv > 0 else 1.0)
                B_su = np.zeros_like(dB_su)
                for i in range(1, len(b_up)):
                    B_su[i] = B_su[i-1] + 0.5 * (b_up[i] - b_up[i-1]) * (dB_su[i-1] + dB_su[i])
                i_anc = b_up.index(b_anc)
                Ba_su = B_su - B_su[i_anc:i_anc+1, :]
                su_rows = {}
                for bc in ckpts:
                    idx = b_up.index(bc)
                    su_rows[f"b_{bc:.2f}"] = {
                        "db_dbeta": [float(np.mean(dB_su[idx])), float(np.std(dB_su[idx], ddof=1)/math.sqrt(12))],
                        "b_u_full": [float(np.mean(B_su[idx])),  float(np.std(B_su[idx],  ddof=1)/math.sqrt(12))],
                        "b_u_anc":  [float(np.mean(Ba_su[idx])), float(np.std(Ba_su[idx], ddof=1)/math.sqrt(12))],
                        "VRF": float(vrfs_su[idx]),
                    }
                exp1["volumes"][pkey]["clocks"][ukey]["groups"]["SU2"] = su_rows
                print(f"    [P={P:2d} u={u} SU2 ({time.time()-tu:.1f}s)] " +
                      " | ".join(f"b={bc:.2f}: {su_rows[f'b_{bc:.2f}']['b_u_anc'][0]:+.5f}({su_rows[f'b_{bc:.2f}']['b_u_anc'][1]:.5f}) [full:{su_rows[f'b_{bc:.2f}']['b_u_full'][0]:+.5f}]"
                                 for bc in (2.00, 2.25, 2.50)), flush=True)

                # 2. U(1) & TRUE O(2): Zero-hysteresis downward Coulomb TI anchored at exact 1-loop b = 20.0!
                b20_ref = sb_ref[pkey][ukey]["full_1L_b20"]
                for grp, gn in [(1, "U1"), (2, "O2")]:
                    tg = time.time()
                    dB_dn = np.zeros((len(b_dn), 12), dtype=np.float64)
                    vrfs_dn = []
                    nth_c = 35 if (grp == 1 and P == 8) else (50 if P == 8 else 30)
                    for bi, bv in enumerate(b_dn):
                        jobs = [(u, P, grp, bv, nth_c, nms_co, 2, 782000 + P*10000 + grp*5000 + u*500 + bi*20 + c) for c in range(12)]
                        outs = np.array(list(pool.map(worker_coupled, jobs)))
                        dB_dn[bi] = fac * outs[:, 2]
                        vrfs_dn.append(float(np.mean(outs[:, 4])) / max(1e-30, float(np.mean(outs[:, 3]))))
                    B_dn = np.zeros_like(dB_dn)
                    B_dn[-1] = b20_ref
                    for i in range(len(b_dn) - 2, -1, -1):
                        B_dn[i] = B_dn[i+1] - 0.5 * (b_dn[i+1] - b_dn[i]) * (dB_dn[i] + dB_dn[i+1])
                    g_rows = {}
                    for bc in ckpts_coul:
                        idx = b_dn.index(bc)
                        g_rows[f"b_{bc:.2f}"] = {
                            "db_dbeta": [float(np.mean(dB_dn[idx])), float(np.std(dB_dn[idx], ddof=1)/math.sqrt(12))],
                            "b_u_zero_hyst": [float(np.mean(B_dn[idx])), float(np.std(B_dn[idx], ddof=1)/math.sqrt(12))],
                            "b_u_1loop": exact_b_u1_1loop(u, P, bc),
                            "VRF": float(vrfs_dn[idx]),
                        }
                    # Also check confined O(2) at b = 1.02 on P = 8 (2-pt check [0, 0.55, 1.02])!
                    if grp == 2 and P == 8:
                        b_conf = [0.00, 0.55, 1.02]
                        dBc = np.zeros((3, 12))
                        for bi, bv in enumerate(b_conf):
                            jobs = [(u, P, 2, bv, 45, nms_co, 2, 782900 + u*100 + bi*20 + c) for c in range(12)]
                            dBc[bi] = fac * np.array(list(pool.map(worker_coupled, jobs)))[:, 2]
                        Bc_c = 0.5 * 0.55 * (dBc[0] + dBc[1]) + 0.5 * 0.47 * (dBc[1] + dBc[2])
                        g_rows["b_1.02_confined"] = [float(np.mean(Bc_c)), float(np.std(Bc_c, ddof=1)/math.sqrt(12))]
                    exp1["volumes"][pkey]["clocks"][ukey]["groups"][gn] = g_rows
                    print(f"    [P={P:2d} u={u} {gn:3s} ({time.time()-tg:.1f}s)] " +
                          " | ".join(f"b={bc:.2f}: {g_rows[f'b_{bc:.2f}']['b_u_zero_hyst'][0]:+.5f}({g_rows[f'b_{bc:.2f}']['b_u_zero_hyst'][1]:.5f}) [1L:{g_rows[f'b_{bc:.2f}']['b_u_1loop']:.5f}, VRF={g_rows[f'b_{bc:.2f}']['VRF']:.0f}x]"
                                     for bc in ckpts_coul), flush=True)
                results["exp1_pressure_density_322"] = exp1
                save_json()

        # Print headline u = 2 -> 4 -> 6 exponential collapse vs SB u^{-3} table on P = 8!
        print("\n  >>> EXP 1 HEADLINE (`#322` P = 8, u = 2 -> 4 -> 6: SU(2) EXPONENTIAL COLLAPSE vs U(1)/O(2) STEFAN-BOLTZMANN):", flush=True)
        cl8 = exp1["volumes"]["P8"]["clocks"]
        for bc in (2.00, 2.25, 2.50):
            bk = f"b_{bc:.2f}"
            su = [cl8[f"u{u}"]["groups"]["SU2"][bk]["b_u_anc"] for u in (2, 4, 6)]
            o2 = [cl8[f"u{u}"]["groups"]["O2"][bk]["b_u_zero_hyst"] for u in (2, 4, 6)]
            u1 = [cl8[f"u{u}"]["groups"]["U1"][bk]["b_u_zero_hyst"] for u in (2, 4, 6)]
            r24_su = (su[0][0] / su[1][0]) if su[1][0] > 5e-4 else float("inf")
            m24_su = (0.5 * math.log(r24_su)) if math.isfinite(r24_su) and r24_su > 1.0 else float("nan")
            r24_o2 = o2[0][0] / max(1e-9, o2[1][0])
            r46_o2 = o2[1][0] / max(1e-9, o2[2][0])
            print(f"    b={bc:.2f} | SU2(u=2/4/6)=({su[0][0]:+.5f}({su[0][1]:.5f}) / {su[1][0]:+.5f}({su[1][1]:.5f}) / {su[2][0]:+.5f}({su[2][1]:.5f})) [b2/b4={r24_su:.1f}x, m24={m24_su:.2f}]", flush=True)
            print(f"           | O2 (u=2/4/6)=({o2[0][0]:+.5f} / {o2[1][0]:+.5f} / {o2[2][0]:+.5f}) [b2/b4={r24_o2:.2f}x, b4/b6={r46_o2:.2f}x] | U1=({u1[0][0]:+.5f} / {u1[1][0]:+.5f} / {u1[2][0]:+.5f})", flush=True)

    results["EXP1_COMPLETE"] = True
    save_json()
    print(f"\n[WAVE 78 EXP 1 COMPLETE in {time.time()-t0:.1f}s]", flush=True)


if __name__ == "__main__":
    main()
