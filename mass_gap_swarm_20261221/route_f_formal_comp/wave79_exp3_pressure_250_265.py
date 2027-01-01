#!/usr/bin/env python3
"""
wave79_exp3_pressure_250_265.py
===============================
Wave 79 EXP 3 — High-Precision OpenAI `#322` Thermodynamic Pressure Density b(u; P) at b = 2.50 & b = 2.65!
    b(u; P) = P^{-3} log( Z(u; P^3)^2 / Z(2u; P^3) ) = 2 u [ p(u, P^3) - p(2u, P^3) ]
    d/db b(u; P) = 12 u ( <P>_{u x P^3} - <P>_{2u x P^3} )

Upgrades over Wave 78 EXP 1:
  - 4x higher statistics on P = 8, u = 6 (nms = 440 on [2.00, 2.65] across 12 chains!)
  - Full extension to b = 2.65 across ALL u in {2, 4, 6} on BOTH P = 8 AND P = 12!
  - SU(2): smooth exact CRN-coupled upward b-TI from b = 0 -> 2.65 (fine 0.05 spacing across [2.25, 2.65])
  - U(1) & TRUE O(2): zero-hysteresis downward CRN-coupled Coulomb TI anchored at exact 1-loop b = 20.0 -> 2.65 -> 2.50!
  - Extracts exact empirical thermodynamic decay rates m_thermo(b) = (1/2) log(b(u)/b(u+2)) for u = 2->4 & 4->6,
    with direct P = 8 vs P = 12 volume-independence z-scores!

Epistemic Status:
  - Free-Maxwell SB & lattice 1-loop reference: DETERMINISTIC BENCHMARK
  - 4D MC b(u; P) & m_thermo(b): EMPIRICAL DIAGNOSTIC (ZERO #218 Rayleigh / gap lower-bound claims!)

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
SO_W79   = os.path.join(BASE_DIR, "_wave79_kernel.so")
OUT_JSON = os.path.join(BASE_DIR, "wave79_results.json")

_lib = None
def _dp(a): return a.ctypes.data_as(ctypes.POINTER(ctypes.c_double))

def _get_lib():
    global _lib
    if _lib is None:
        L = ctypes.CDLL(SO_W79)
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
        k4 = k0[:, None, None, None] + ks[None, :, None, None] + ks[None, None, :, None] + ks[None, None, None, :]
        return -1.5 * (V - 1.0) * math.log(2.0 * math.pi * b) + 0.5 * math.log(V) - float(np.sum(np.log(k4[k4 > 1e-14])))
    return (2.0 * logZ(u, P) - logZ(2 * u, P)) / float(P ** 3)


def exact_b_osc_only(u, P):
    s = 0.0
    for qx in range(P):
        sx = math.sin(math.pi * qx / P) ** 2
        for qy in range(P):
            sy = math.sin(math.pi * qy / P) ** 2
            for qz in range(P):
                if qx == 0 and qy == 0 and qz == 0:
                    continue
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


def compute_m_thermo(b_lo_stat, b_hi_stat):
    """Empirical decay rate m = 0.5 * log(b(u)/b(u+2)) with exact delta-method error & 1-sigma lower bound!"""
    m1, e1 = b_lo_stat
    m2, e2 = b_hi_stat
    if m1 <= 0.0:
        return {"ratio": None, "m_thermo": None, "m_err": None, "m_lo_1sig": None}
    hi_1sig = m2 + e2
    lo_1sig = m1 - e1
    m_lo = 0.5 * math.log(lo_1sig / hi_1sig) if (lo_1sig > 0.0 and hi_1sig > 0.0 and lo_1sig > hi_1sig) else None
    if m2 <= 0.0:
        return {"ratio": float("inf"), "m_thermo": None, "m_err": None, "m_lo_1sig": m_lo}
    rat = m1 / m2
    m_val = 0.5 * math.log(rat)
    m_err = 0.5 * math.sqrt((e1 / m1) ** 2 + (e2 / m2) ** 2)
    return {"ratio": rat, "m_thermo": m_val, "m_err": m_err, "m_lo_1sig": m_lo}


def main():
    t0 = time.time()
    print("=" * 118, flush=True)
    print("WAVE 79 EXP 3 — HIGH-PRECISION `#322` THERMODYNAMIC PRESSURE DENSITY b(u; P) AT b = 2.50 & b = 2.65", flush=True)
    print("  P = 8 (4x boosted u = 6!) & P = 12 across ALL u in {2, 4, 6} | SU(2) vs U(1) vs TRUE O(2)", flush=True)
    print("  DETERMINISTIC FREE-MAXWELL BENCHMARK + EMPIRICAL DIAGNOSTIC (ZERO Rayleigh / gap lower bounds!)", flush=True)
    print("=" * 118, flush=True)

    if os.path.exists(OUT_JSON):
        with open(OUT_JSON) as f:
            results = json.load(f)
    else:
        results = {"meta": {"wave": 79, "date": "2026-12-26"}}

    def save_json():
        with open(OUT_JSON, "w") as f:
            json.dump(results, f, indent=2)

    sb_ref = {}
    for P in (8, 12):
        sb_ref[f"P{P}"] = {}
        for u in (2, 4, 6):
            sb_c = (math.pi ** 2 / 24.0) / float(u ** 3)
            sb_ref[f"P{P}"][f"u{u}"] = {
                "SB_cont": sb_c,
                "lat_osc": exact_b_osc_only(u, P),
                "full_1L_b2p50": exact_b_u1_1loop(u, P, 2.50),
                "full_1L_b2p65": exact_b_u1_1loop(u, P, 2.65),
                "full_1L_b20":   exact_b_u1_1loop(u, P, 20.0),
            }
            r = sb_ref[f"P{P}"][f"u{u}"]
            print(f"  [FREE-MAXWELL P={P:2d} u={u}] SB_cont={r['SB_cont']:.5f} | lat_osc={r['lat_osc']:.5f} | "
                  f"1L(2.50/2.65/20)=({r['full_1L_b2p50']:.5f}/{r['full_1L_b2p65']:.5f}/{r['full_1L_b20']:.5f})", flush=True)

    # Fine SU(2) upward grid across [2.25, 2.65] (covering N_tau = 4, 6, 8, 12 crossovers cleanly!)
    b_up = [0.00, 0.55, 1.02, 1.40, 1.65, 1.80, 1.88, 1.95, 2.00, 2.12, 2.18, 2.25, 2.30, 2.35, 2.40, 2.45, 2.50, 2.55, 2.60, 2.65]
    ckpts_su = [2.25, 2.40, 2.50, 2.55, 2.60, 2.65]
    # Zero-hysteresis downward Coulomb grid for U(1) & TRUE O(2)!
    b_dn = [2.50, 2.65, 3.20, 4.50, 7.00, 12.00, 20.00]
    ckpts_co = [2.50, 2.65]

    exp3 = {"sb_ref": sb_ref, "b_up_grid": b_up, "b_down_grid": b_dn, "volumes": {}}

    mp_ctx = multiprocessing.get_context("spawn")
    with ProcessPoolExecutor(max_workers=12, mp_context=mp_ctx) as pool:
        vol_specs = [
            # (P, [(u, nms_su_lo, nms_su_hi, nms_co, anchor_b_su2), ...])
            (8,  [(2, 180, 300, 260, 1.40), (4, 120, 260, 180, 1.80), (6, 160, 440, 240, 2.00)]),
            (12, [(2,  70, 110,  95, 1.40), (4,  50,  90,  70, 1.80), (6,  40,  95,  70, 2.00)]),
        ]
        for P, u_specs in vol_specs:
            pkey = f"P{P}"
            exp3["volumes"][pkey] = {"P": P, "clocks": {}}
            print(f"\n  ==================== SPATIAL VOLUME P = {P} ({P}^3 = {P**3}) ====================", flush=True)

            for u, nms_lo, nms_hi, nms_co, b_anc in u_specs:
                tu = time.time()
                ukey = f"u{u}"
                fac = 12.0 * float(u)
                exp3["volumes"][pkey]["clocks"][ukey] = {"u": u, "anchor_b_SU2": b_anc, "groups": {}}

                # 1. SU(2) smooth exact CRN upward TI from b = 0 -> 2.65!
                dB_su = np.zeros((len(b_up), 12), dtype=np.float64)
                vrfs_su = []
                nth_su = 35 if P == 8 else 25
                for bi, bv in enumerate(b_up):
                    nms_use = nms_hi if bv >= b_anc - 1e-9 else nms_lo
                    jobs = [(u, P, 0, bv, nth_su, nms_use, 2, 793000 + P*10000 + u*1000 + bi*20 + c) for c in range(12)]
                    outs = np.array(list(pool.map(worker_coupled, jobs)))
                    dB_su[bi] = fac * outs[:, 2]
                    vrfs_su.append(float(np.mean(outs[:, 4])) / max(1e-30, float(np.mean(outs[:, 3]))) if bv > 0 else 1.0)
                B_su = np.zeros_like(dB_su)
                for i in range(1, len(b_up)):
                    B_su[i] = B_su[i-1] + 0.5 * (b_up[i] - b_up[i-1]) * (dB_su[i-1] + dB_su[i])
                i_anc = b_up.index(b_anc)
                Ba_su = B_su - B_su[i_anc:i_anc+1, :]
                su_rows = {}
                for bc in ckpts_su:
                    idx = b_up.index(bc)
                    su_rows[f"b_{bc:.2f}"] = {
                        "db_dbeta": [float(np.mean(dB_su[idx])), float(np.std(dB_su[idx], ddof=1)/math.sqrt(12))],
                        "b_u_full": [float(np.mean(B_su[idx])),  float(np.std(B_su[idx],  ddof=1)/math.sqrt(12))],
                        "b_u_anc":  [float(np.mean(Ba_su[idx])), float(np.std(Ba_su[idx], ddof=1)/math.sqrt(12))],
                        "VRF": float(vrfs_su[idx]),
                    }
                exp3["volumes"][pkey]["clocks"][ukey]["groups"]["SU2"] = su_rows
                print(f"    [P={P:2d} u={u} SU2 ({time.time()-tu:.1f}s)] " +
                      " | ".join(f"b={bc:.2f}: {su_rows[f'b_{bc:.2f}']['b_u_anc'][0]:+.5f}({su_rows[f'b_{bc:.2f}']['b_u_anc'][1]:.5f}) [full:{su_rows[f'b_{bc:.2f}']['b_u_full'][0]:+.5f}]"
                                 for bc in (2.50, 2.60, 2.65)), flush=True)

                # 2. U(1) & TRUE O(2): Zero-hysteresis downward Coulomb TI anchored at exact 1-loop b = 20.0!
                b20_ref = sb_ref[pkey][ukey]["full_1L_b20"]
                for grp, gn in [(1, "U1"), (2, "O2")]:
                    tg = time.time()
                    dB_dn = np.zeros((len(b_dn), 12), dtype=np.float64)
                    vrfs_dn = []
                    nth_c = 35 if (grp == 1 and P == 8) else (50 if P == 8 else 30)
                    for bi, bv in enumerate(b_dn):
                        jobs = [(u, P, grp, bv, nth_c, nms_co, 2, 794000 + P*10000 + grp*5000 + u*500 + bi*20 + c) for c in range(12)]
                        outs = np.array(list(pool.map(worker_coupled, jobs)))
                        dB_dn[bi] = fac * outs[:, 2]
                        vrfs_dn.append(float(np.mean(outs[:, 4])) / max(1e-30, float(np.mean(outs[:, 3]))))
                    B_dn = np.zeros_like(dB_dn)
                    B_dn[-1] = b20_ref
                    for i in range(len(b_dn) - 2, -1, -1):
                        B_dn[i] = B_dn[i+1] - 0.5 * (b_dn[i+1] - b_dn[i]) * (dB_dn[i] + dB_dn[i+1])
                    g_rows = {}
                    for bc in ckpts_co:
                        idx = b_dn.index(bc)
                        g_rows[f"b_{bc:.2f}"] = {
                            "db_dbeta": [float(np.mean(dB_dn[idx])), float(np.std(dB_dn[idx], ddof=1)/math.sqrt(12))],
                            "b_u_zero_hyst": [float(np.mean(B_dn[idx])), float(np.std(B_dn[idx], ddof=1)/math.sqrt(12))],
                            "b_u_1loop": exact_b_u1_1loop(u, P, bc),
                            "VRF": float(vrfs_dn[idx]),
                        }
                    exp3["volumes"][pkey]["clocks"][ukey]["groups"][gn] = g_rows
                    print(f"    [P={P:2d} u={u} {gn:3s} ({time.time()-tg:.1f}s)] " +
                          " | ".join(f"b={bc:.2f}: {g_rows[f'b_{bc:.2f}']['b_u_zero_hyst'][0]:+.5f}({g_rows[f'b_{bc:.2f}']['b_u_zero_hyst'][1]:.5f}) [1L:{g_rows[f'b_{bc:.2f}']['b_u_1loop']:.5f}]"
                                     for bc in ckpts_co), flush=True)

                results["exp3_pressure_250_265"] = exp3
                save_json()

        # Compute & display exact m_thermo(b) decay rates and P=8 vs P=12 volume-independence summary!
        decay_summary = {}
        print("\n  >>> EXP 3 HEADLINE (`#322` HIGH-PRECISION b = 2.50 & 2.65 ON P = 8 & P = 12: m_thermo & VOLUME INDEPENDENCE):", flush=True)
        for P in (8, 12):
            pkey = f"P{P}"
            cl = exp3["volumes"][pkey]["clocks"]
            decay_summary[pkey] = {}
            for bc in (2.50, 2.65):
                bk = f"b_{bc:.2f}"
                su = [cl[f"u{u}"]["groups"]["SU2"][bk]["b_u_anc"] for u in (2, 4, 6)]
                u1 = [cl[f"u{u}"]["groups"]["U1"][bk]["b_u_zero_hyst"] for u in (2, 4, 6)]
                o2 = [cl[f"u{u}"]["groups"]["O2"][bk]["b_u_zero_hyst"] for u in (2, 4, 6)]
                m24_su = compute_m_thermo(su[0], su[1])
                m46_su = compute_m_thermo(su[1], su[2])
                m24_o2 = compute_m_thermo(o2[0], o2[1])
                m46_o2 = compute_m_thermo(o2[1], o2[2])
                decay_summary[pkey][bk] = {
                    "SU2": {"b_u": su, "m_2to4": m24_su, "m_4to6": m46_su},
                    "O2":  {"b_u": o2, "m_2to4": m24_o2, "m_4to6": m46_o2},
                    "U1":  {"b_u": u1, "m_2to4": compute_m_thermo(u1[0], u1[1]), "m_4to6": compute_m_thermo(u1[1], u1[2])},
                }
                def fm(d):
                    if d["m_thermo"] is not None:
                        return f"{d['m_thermo']:.3f}({d['m_err']:.3f})"
                    elif d["m_lo_1sig"] is not None:
                        return f">{d['m_lo_1sig']:.3f}(1sig)"
                    return "n/a"
                print(f"    [P={P:2d} b={bc:.2f}] SU2(u=2/4/6)=({su[0][0]:+.5f}({su[0][1]:.5f}) / {su[1][0]:+.5f}({su[1][1]:.5f}) / {su[2][0]:+.5f}({su[2][1]:.5f})) "
                      f"| m_th(2->4/4->6)=({fm(m24_su)} / {fm(m46_su)})", flush=True)
                print(f"               O2 (u=2/4/6)=({o2[0][0]:+.5f} / {o2[1][0]:+.5f} / {o2[2][0]:+.5f}) [b2/b4={m24_o2['ratio']:.2f}x, b4/b6={m46_o2['ratio']:.2f}x] | "
                      f"U1=({u1[0][0]:+.5f} / {u1[1][0]:+.5f} / {u1[2][0]:+.5f})", flush=True)
        exp3["decay_summary"] = decay_summary

        # P=8 vs P=12 volume independence z-scores!
        vol_z = {}
        print("\n  >>> P = 8 vs P = 12 VOLUME INDEPENDENCE z-SCORES:", flush=True)
        for bc in (2.50, 2.65):
            bk = f"b_{bc:.2f}"
            vol_z[bk] = {}
            for u in (2, 4, 6):
                uk = f"u{u}"
                s8  = exp3["volumes"]["P8"]["clocks"][uk]["groups"]["SU2"][bk]["b_u_anc"]
                s12 = exp3["volumes"]["P12"]["clocks"][uk]["groups"]["SU2"][bk]["b_u_anc"]
                z_su = abs(s8[0] - s12[0]) / max(1e-12, math.hypot(s8[1], s12[1]))
                o8  = exp3["volumes"]["P8"]["clocks"][uk]["groups"]["O2"][bk]["b_u_zero_hyst"]
                o12 = exp3["volumes"]["P12"]["clocks"][uk]["groups"]["O2"][bk]["b_u_zero_hyst"]
                z_o2 = abs(o8[0] - o12[0]) / max(1e-12, math.hypot(o8[1], o12[1]))
                vol_z[bk][uk] = {"SU2_z": z_su, "O2_z": z_o2}
                print(f"    b={bc:.2f} u={u}: SU2 P8={s8[0]:+.5f}({s8[1]:.5f}) vs P12={s12[0]:+.5f}({s12[1]:.5f}) [z={z_su:.2f}sig] | "
                      f"O2 P8={o8[0]:+.5f} vs P12={o12[0]:+.5f} [z={z_o2:.2f}sig]", flush=True)
        exp3["vol_independence_z"] = vol_z

    results["exp3_pressure_250_265"] = exp3
    results["EXP3_COMPLETE"] = True
    save_json()
    print(f"\n[WAVE 79 EXP 3 COMPLETE in {time.time()-t0:.1f}s]", flush=True)


if __name__ == "__main__":
    main()
