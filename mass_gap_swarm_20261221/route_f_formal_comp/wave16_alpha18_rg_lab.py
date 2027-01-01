#!/usr/bin/env python3
"""
wave16_alpha18_rg_lab.py

Wave 16 Part 1: Soft-Pinned alpha = 18 vs. Hard alpha = inf Canonical 79-Path
sym27 Polar RG Flow across 4D SU(2), 4D O(2), and 4D U(1):
  - Exact free-field Gaussian Fourier Z_plaq_free(alpha) & Z_sd_free(alpha)
    verifying OpenAI WILSON_SYM27_SOFT.md Eq. (1) covariance shift (4/alpha * S I).
  - High-beta 1-step asymptotic 1-loop shift on 8^4 -> 4^4 at b_0 in {4, 6, 8, 12, 16}
    head-to-head (alpha=18 vs alpha=inf) across SU(2), O(2), U(1), cross-checking
    Route D Wave 15 Thm W15-1B (SU(2) vs 3*U(1) scheme-vs-AF shift) and pin-cost
    normalization (2*alpha*b_0/d_G * <1 - Re Z> -> 1.000).
  - 3-step crossover turnover 16^4 -> 8^4 -> 4^4 -> 2^4 at b_0 in {2.0, 2.2, 2.3, 2.5, 3.0}
    head-to-head (alpha=18 vs alpha=inf) for SU(2) vs O(2), with matched-volume L=8,4,2
    bare plaquette calibration and WILSON_SYM27_NOISE Eq. (1) defect ratio check!

Strictly confined to /Users/thomasdifiore/unifiedtheory/mass_gap_swarm_20261221/route_f_formal_comp/.
"""

import os
os.environ["VECLIB_MAXIMUM_THREADS"] = "1"
os.environ["OMP_NUM_THREADS"] = "1"
os.environ["OPENBLAS_NUM_THREADS"] = "1"

import ctypes
import itertools
import json
import math
import time
from concurrent.futures import ProcessPoolExecutor, as_completed
import numpy as np

BASE_DIR = os.path.dirname(os.path.abspath(__file__))
N_WORKERS = 12


def load_rg16_lib():
    lib = ctypes.CDLL(os.path.join(BASE_DIR, "_wave16_rg_alpha18_kernel.so"))
    d_p = ctypes.POINTER(ctypes.c_double)
    lib.run_sym27_multistep_soft.argtypes = [
        ctypes.c_int, ctypes.c_int, ctypes.c_int, ctypes.c_double, ctypes.c_double,
        ctypes.c_int, ctypes.c_int, ctypes.c_int, ctypes.c_int, ctypes.c_int,
        ctypes.c_int, ctypes.c_uint64, d_p
    ]
    lib.run_sym27_multistep_soft.restype = ctypes.c_int
    lib.bare_plaq_calib.argtypes = [
        ctypes.c_int, ctypes.c_int, ctypes.c_double, ctypes.c_int,
        ctypes.c_int, ctypes.c_int, ctypes.c_uint64, d_p
    ]
    lib.bare_plaq_calib.restype = ctypes.c_int
    return lib


def exact_free_sym27_Z(L0, alpha_pin=0.0):
    """Exact free-field Gaussian Fourier Z_plaq_free and Z_sd_free for 1-step sym27
    on L0^4 -> (L0/2)^4 at alpha = inf (alpha_pin <= 0) OR finite alpha > 0!
    By WILSON_SYM27_SOFT.md Eq. (1), soft pinning adds independent white noise
    of variance 1/(alpha * b_0) per coarse link."""
    paths = {}
    for mu in range(4):
        tr = [a for a in range(4) if a != mu]
        plist = []
        for d0 in (-1, 0, 1):
            for d1 in (-1, 0, 1):
                for d2 in (-1, 0, 1):
                    ds = [d0, d1, d2]
                    w_off = 1.0
                    for d in ds:
                        w_off *= (0.5 if d == 0 else 0.25)
                    nz = [(tr[k], ds[k]) for k in range(3) if ds[k] != 0]
                    perms = list(itertools.permutations(nz))
                    w = w_off / len(perms)
                    for perm in perms:
                        steps = list(perm) + [(mu, 1), (mu, 1)] + [(ax, -sg) for (ax, sg) in reversed(perm)]
                        plist.append((w, steps))
        paths[mu] = plist

    ks = 2.0 * np.pi * np.arange(L0) / L0
    k0, k1, k2, k3 = np.meshgrid(ks, ks, ks, ks, indexing="ij")
    K = np.stack([k0, k1, k2, k3], axis=-1).reshape(-1, 4)
    V = L0 ** 4
    khat2 = np.sum(4.0 * np.sin(0.5 * K) ** 2, axis=-1)
    M = np.zeros((V, 4, 4), dtype=np.complex128)
    for mu in range(4):
        for w, steps in paths[mu]:
            pos = np.zeros(4, dtype=int)
            for ax, sg in steps:
                if sg == 1:
                    lpos = pos.copy(); pos[ax] += 1
                    M[:, mu, ax] += w * np.exp(1j * (K @ lpos))
                else:
                    pos[ax] -= 1; lpos = pos.copy()
                    M[:, mu, ax] -= w * np.exp(1j * (K @ lpos))

    nz = khat2 > 1e-12
    Knz = K[nz]; inv_k2 = 1.0 / khat2[nz]; Mnz = M[nz]
    d0 = np.exp(1j * Knz[:, 0]) - 1.0
    d1 = np.exp(1j * Knz[:, 1]) - 1.0
    bare_pvar = float(np.sum(inv_k2 * (np.abs(d0) ** 2 + np.abs(d1) ** 2)) / V)

    q0 = np.exp(2j * Knz[:, 0]) - 1.0
    q1 = np.exp(2j * Knz[:, 1]) - 1.0
    vp = q0[:, None] * Mnz[:, 1, :] - q1[:, None] * Mnz[:, 0, :]
    coarse_pvar_inf = float(np.sum(inv_k2 * np.sum(np.abs(vp) ** 2, axis=-1)) / V)

    Q = np.exp(2j * Knz) - 1.0
    F0 = np.zeros((Knz.shape[0], 4), dtype=np.complex128)
    for nu in (1, 2, 3):
        F0 += (np.abs(Q[:, nu]) ** 2)[:, None] * Mnz[:, 0, :] - (np.conj(Q[:, nu]) * Q[:, 0])[:, None] * Mnz[:, nu, :]
    coarse_sd_inf = float(np.sum(inv_k2 * np.sum(np.abs(F0) ** 2, axis=-1)) / V)

    D = np.exp(1j * Knz) - 1.0
    F0_b = np.zeros((Knz.shape[0], 4), dtype=np.complex128)
    for nu in (1, 2, 3):
        F0_b[:, 0] += np.abs(D[:, nu]) ** 2
        F0_b[:, nu] -= np.conj(D[:, nu]) * D[:, 0]
    bare_sd = float(np.sum(inv_k2 * np.sum(np.abs(F0_b) ** 2, axis=-1)) / V)

    # Exact finite-volume coarse-grid white-noise addition for finite alpha!
    Lc = L0 // 2
    kc = 2.0 * np.pi * np.arange(Lc) / Lc
    c0, c1, c2, c3 = np.meshgrid(kc, kc, kc, kc, indexing="ij")
    Kc = np.stack([c0, c1, c2, c3], axis=-1).reshape(-1, 4)
    Qc = np.exp(1j * Kc) - 1.0
    Vc = Lc ** 4
    noise_pvar_unit = float(np.mean(np.abs(Qc[:, 0]) ** 2 + np.abs(Qc[:, 1]) ** 2))
    # Exact white-noise contribution to E[(d_c^* d_c xi)_0^2]:
    sum_nu = np.sum(np.abs(Qc[:, 1:4]) ** 2, axis=-1)
    noise_sd_unit = float(np.mean(sum_nu ** 2 + sum_nu * (np.abs(Qc[:, 0]) ** 2)))

    # Also exact bare plaquette variance on Lc^4 (for matched-volume b_plaq comparison!)
    khat2_c = np.sum(4.0 * np.sin(0.5 * Kc) ** 2, axis=-1)
    nzc = khat2_c > 1e-12
    bare_pvar_Lc = float(np.sum((np.abs(Qc[nzc, 0]) ** 2 + np.abs(Qc[nzc, 1]) ** 2) / khat2_c[nzc]) / Vc)

    if alpha_pin > 0.0:
        coarse_pvar = coarse_pvar_inf + noise_pvar_unit / alpha_pin
        coarse_sd = coarse_sd_inf + noise_sd_unit / alpha_pin
    else:
        coarse_pvar = coarse_pvar_inf
        coarse_sd = coarse_sd_inf

    return {
        "L0": L0, "Lc": Lc, "alpha": ("inf" if alpha_pin <= 0 else alpha_pin),
        "bare_pvar_L0": round(bare_pvar, 8),
        "bare_pvar_Lc": round(bare_pvar_Lc, 8),
        "coarse_pvar_inf": round(coarse_pvar_inf, 8),
        "noise_pvar_unit": round(noise_pvar_unit, 8),
        "coarse_pvar": round(coarse_pvar, 8),
        "bare_sd": round(bare_sd, 8),
        "coarse_sd_inf": round(coarse_sd_inf, 8),
        "noise_sd_unit": round(noise_sd_unit, 8),
        "coarse_sd": round(coarse_sd, 8),
        "Z_plaq_free_L0": round(bare_pvar / coarse_pvar, 6),
        "Z_plaq_free_Lc": round(bare_pvar_Lc / coarse_pvar, 6),
        "Z_sd_free": round(bare_sd / coarse_sd, 6),
        "avg_A1": round(2.0 * coarse_pvar, 6),
    }


def run_rg_task(args):
    (tag, group_id, L0, n_steps, beta, alpha_pin, cold_start,
     n_therm, n_meas, n_skip, n_or, n_blocks, seed) = args
    lib = load_rg16_lib()
    out = np.zeros((n_steps + 1) * 18, dtype=np.float64)
    rc = lib.run_sym27_multistep_soft(
        group_id, L0, n_steps, float(beta), float(alpha_pin), cold_start,
        n_therm, n_meas, n_skip, n_or, n_blocks, ctypes.c_uint64(seed),
        out.ctypes.data_as(ctypes.POINTER(ctypes.c_double))
    )
    assert rc == 0
    gname = {0: "SU2", 1: "O2", 2: "U1"}[group_id]
    names = ["plaq", "b_SD", "rect", "bad_p50", "Bnorm", "RePB", "bad_l75", "bad_v75", "pin_cost"]
    levels = []
    for lev in range(n_steps + 1):
        d = {"L": L0 >> lev}
        for i, nm in enumerate(names):
            d[nm] = float(out[(lev * 9 + i) * 2 + 0])
            d[nm + "_se"] = float(out[(lev * 9 + i) * 2 + 1])
        levels.append(d)
    return {
        "tag": tag, "group": gname, "L0": L0, "n_steps": n_steps,
        "beta": beta, "alpha": ("inf" if alpha_pin <= 0 else alpha_pin),
        "levels": levels,
    }


def run_calib_task(args):
    group_id, L, beta, seed = args
    lib = load_rg16_lib()
    val = ctypes.c_double(0.0)
    cold = 1 if (group_id != 0 and beta >= 1.2) else 0
    n_th = 60 if L <= 4 else 40
    n_m = 200 if L <= 4 else 80
    rc = lib.bare_plaq_calib(group_id, L, float(beta), cold, n_th, n_m, ctypes.c_uint64(seed), ctypes.byref(val))
    assert rc == 0
    return (group_id, L, beta, float(val.value))


def interp_b_plaq(w_val, grid_b, grid_w):
    if w_val <= grid_w[0]:
        return grid_b[0] * (w_val / max(grid_w[0], 1e-9))
    if w_val >= grid_w[-1]:
        b_hi, w_hi = grid_b[-1], grid_w[-1]
        return b_hi * (1.0 - w_hi) / max(1.0 - w_val, 1e-9)
    return float(np.interp(w_val, grid_w, grid_b))


def main():
    t0 = time.time()
    print("=" * 80)
    print("WAVE 16 PART 1: SOFT-PINNED alpha=18 vs HARD alpha=inf SYM27 POLAR RG FLOW")
    print("=" * 80, flush=True)

    # 1. Exact free-field Gaussian Fourier verification
    free_table = {}
    for L0 in (8, 16):
        for ap in (0.0, 18.0, 4.0):
            key = f"L{L0}_a{'inf' if ap <= 0 else int(ap)}"
            free_table[key] = exact_free_sym27_Z(L0, ap)
            ft = free_table[key]
            print(f"  [FREE {key:10s}] Z_plaq(L0)={ft['Z_plaq_free_L0']:.6f}, Z_plaq(Lc)={ft['Z_plaq_free_Lc']:.6f}, "
                  f"Z_sd={ft['Z_sd_free']:.6f}, avg_A1={ft['avg_A1']:.6f} (noise_p={ft['noise_pvar_unit']:.4f}, noise_sd={ft['noise_sd_unit']:.4f})", flush=True)

    # 2. Build all MC tasks (calibration + Part 1A high-beta + Part 1B 3-step crossover)
    calib_betas = [0.05, 0.10, 0.20, 0.35, 0.50, 0.70, 0.90, 1.10, 1.30, 1.50, 1.75, 2.00, 2.25, 2.50, 3.00, 4.00, 6.00, 10.0, 16.0]
    calib_tasks = []
    for gid in (0, 1, 2):
        for L in (2, 4, 8):
            for bi, b in enumerate(calib_betas):
                calib_tasks.append((gid, L, b, 90000 + gid * 1000 + L * 100 + bi))

    rg_tasks = []
    # Part 1A: High-beta 1-step (8^4 -> 4^4), b_0 in {4, 6, 8, 12, 16}, alpha in {18.0, inf}, SU(2), O(2), U(1)
    hi_betas = [4.0, 6.0, 8.0, 12.0, 16.0]
    for ap in (18.0, 0.0):
        for gid in (0, 1, 2):
            for bi, b in enumerate(hi_betas):
                rg_tasks.append((
                    "hi_1step", gid, 8, 1, b, ap, 1,
                    120, 480, 2, 2, 16,
                    100000 + int(ap) * 10000 + gid * 1000 + bi * 37
                ))

    # Part 1B: 3-step crossover turnover (16^4 -> 8^4 -> 4^4 -> 2^4), b_0 in {2.0, 2.2, 2.3, 2.5, 3.0}
    # SU(2) and O(2), head-to-head alpha=18.0 vs alpha=inf!
    xover_betas = [2.0, 2.2, 2.3, 2.5, 3.0]
    for ap in (18.0, 0.0):
        for gid in (0, 1):
            for bi, b in enumerate(xover_betas):
                cold = 1 if (gid == 1 and b >= 1.5) else 0
                rg_tasks.append((
                    "xover_3step", gid, 16, 3, b, ap, cold,
                    80, 160, 2, 2, 16,
                    500000 + int(ap) * 10000 + gid * 1000 + bi * 53
                ))

    print(f"\nDispatching {len(calib_tasks)} calib + {len(rg_tasks)} RG tasks across {N_WORKERS} workers...", flush=True)
    calib_map = {}
    rg_results = []
    with ProcessPoolExecutor(max_workers=N_WORKERS) as ex:
        cfuts = [ex.submit(run_calib_task, t) for t in calib_tasks]
        rfuts = [ex.submit(run_rg_task, t) for t in rg_tasks]
        for fut in as_completed(cfuts):
            gid, L, b, w = fut.result()
            calib_map.setdefault((gid, L), []).append((b, w))
        for fut in as_completed(rfuts):
            rg_results.append(fut.result())

    for k in calib_map:
        calib_map[k].sort()

    def get_b_plaq(gname, L, w_val):
        gid = {"SU2": 0, "O2": 1, "U1": 2}[gname]
        arr = calib_map[(gid, L)]
        return interp_b_plaq(w_val, [x[0] for x in arr], [x[1] for x in arr])

    # ========================================================================
    # Analyze Part 1A: High-beta 1-step (8^4 -> 4^4) alpha=18 vs alpha=inf
    # ========================================================================
    print("\n" + "=" * 80)
    print("PART 1A: HIGH-BETA 1-STEP (8^4 -> 4^4) — VERIFYING WILSON_SYM27_SOFT & THM W15-1B")
    print("=" * 80)
    hi_summary = {}
    for ap_lbl in (18.0, "inf"):
        ft = free_table[f"L8_a{'inf' if ap_lbl == 'inf' else int(ap_lbl)}"]
        Z_sd = ft["Z_sd_free"]
        Z_pl_L0 = ft["Z_plaq_free_L0"]
        Z_pl_Lc = ft["Z_plaq_free_Lc"]
        c_pvar = ft["coarse_pvar"]
        print(f"\n--- alpha = {ap_lbl} | Z_sd_free = {Z_sd:.6f} | Z_plaq_free(L0/Lc) = {Z_pl_L0:.6f} / {Z_pl_Lc:.6f} ---")
        rows_by_g = {}
        for gname in ("SU2", "O2", "U1"):
            dG = 3.0 if gname == "SU2" else 1.0
            pts = sorted([r for r in rg_results if r["tag"] == "hi_1step" and r["alpha"] == ap_lbl and r["group"] == gname],
                         key=lambda x: x["beta"])
            rows_by_g[gname] = pts
            print(f"  [{gname}]")
            for r in pts:
                b0 = r["beta"]
                L0_d, L1_d = r["levels"][0], r["levels"][1]
                # Free-field normalized shift in b_SD and in plaquette variance 1 - W_p:
                # At high b0: b_SD^{(1)} / Z_sd_free = b_0 - dB_SD_free + O(1/b_0)
                dB_sd = b0 - L1_d["b_SD"] / Z_sd
                dB_sd_se = L1_d["b_SD_se"] / Z_sd
                # Plaquette effective coupling: 1 - W_p^{(1)} = (dG/2) * c_pvar / b_eff_plaq
                # => b_eff_plaq = (dG/2) * c_pvar / (1 - W_p^{(1)})
                # => dB_plaq_free = b_0 - b_eff_plaq
                one_m_w1 = max(1e-12, 1.0 - L1_d["plaq"])
                b_eff_pl = (0.5 * dG * c_pvar) / one_m_w1
                b_eff_pl_se = b_eff_pl * (L1_d["plaq_se"] / one_m_w1)
                dB_pl = b0 - b_eff_pl
                pin_ratio = (L1_d["pin_cost"] * (2.0 * ap_lbl * b0 / dG)) if ap_lbl != "inf" else 0.0
                cov_ratio = one_m_w1 / (0.5 * dG * c_pvar / b0)
                print(f"    b0={b0:4.1f}: b_SD={L1_d['b_SD']:7.4f}±{L1_d['b_SD_se']:.4f} (b_SD/b0={L1_d['b_SD']/b0:.4f}) "
                      f"| dB_sd={dB_sd:+.4f}±{dB_sd_se:.4f} | dB_pl={dB_pl:+.4f}±{b_eff_pl_se:.4f} "
                      f"| cov/free={cov_ratio:.4f} | pin_norm={pin_ratio:.4f}")
        # Extract linear-in-1/b0 extrapolated b0 -> inf shifts + SU(2) - 3*U(1) and SU(2) - U(1)!
        ex_out = {}
        for gname in ("SU2", "O2", "U1"):
            dG = 3.0 if gname == "SU2" else 1.0
            pts = rows_by_g[gname]
            bs = np.array([r["beta"] for r in pts])
            ys_sd = np.array([r["beta"] - r["levels"][1]["b_SD"] / Z_sd for r in pts])
            es_sd = np.array([r["levels"][1]["b_SD_se"] / Z_sd for r in pts])
            ys_pl = np.array([r["beta"] - (0.5 * dG * c_pvar) / (1.0 - r["levels"][1]["plaq"]) for r in pts])
            es_pl = np.array([((0.5 * dG * c_pvar) / (1.0 - r["levels"][1]["plaq"]) ** 2) * r["levels"][1]["plaq_se"] for r in pts])
            # Weighted linear fit y = c0 + c1 / b0
            def wfit(ys, es):
                w = 1.0 / np.maximum(es, 1e-5) ** 2
                X = np.column_stack([np.ones_like(bs), 1.0 / bs])
                C = np.linalg.inv(X.T @ (w[:, None] * X))
                coef = C @ (X.T @ (w * ys))
                return float(coef[0]), math.sqrt(float(C[0, 0])), float(ys[-1]), float(es[-1])
            sd0, sd0_se, sd16, sd16_se = wfit(ys_sd, es_sd)
            pl0, pl0_se, pl16, pl16_se = wfit(ys_pl, es_pl)
            ex_out[gname] = {
                "dB_sd_b16": round(sd16, 5), "dB_sd_b16_se": round(sd16_se, 5),
                "dB_sd_extrap": round(sd0, 5), "dB_sd_extrap_se": round(sd0_se, 5),
                "dB_pl_b16": round(pl16, 5), "dB_pl_b16_se": round(pl16_se, 5),
                "dB_pl_extrap": round(pl0, 5), "dB_pl_extrap_se": round(pl0_se, 5),
            }
        # Differences: SU(2) - U(1), SU(2) - 3*U(1), O(2) - U(1)
        su2_m_u1_sd = ex_out["SU2"]["dB_sd_extrap"] - ex_out["U1"]["dB_sd_extrap"]
        su2_m_3u1_pl = ex_out["SU2"]["dB_pl_extrap"] - 3.0 * ex_out["U1"]["dB_pl_extrap"]
        o2_m_u1_pl = ex_out["O2"]["dB_pl_extrap"] - ex_out["U1"]["dB_pl_extrap"]
        o2_m_u1_pl_se = math.hypot(ex_out["O2"]["dB_pl_extrap_se"], ex_out["U1"]["dB_pl_extrap_se"])
        print(f"  >>> EXTRAPOLATED (b0->inf) alpha={ap_lbl}:")
        print(f"      dB_pl: SU2={ex_out['SU2']['dB_pl_extrap']:+.4f}±{ex_out['SU2']['dB_pl_extrap_se']:.4f} "
              f"| U1={ex_out['U1']['dB_pl_extrap']:+.4f}±{ex_out['U1']['dB_pl_extrap_se']:.4f} "
              f"| O2={ex_out['O2']['dB_pl_extrap']:+.4f}±{ex_out['O2']['dB_pl_extrap_se']:.4f} "
              f"| O2-U1={o2_m_u1_pl:+.4f}±{o2_m_u1_pl_se:.4f} | SU2-3*U1={su2_m_3u1_pl:+.4f}")
        print(f"      dB_sd: SU2={ex_out['SU2']['dB_sd_extrap']:+.4f}±{ex_out['SU2']['dB_sd_extrap_se']:.4f} "
              f"| U1={ex_out['U1']['dB_sd_extrap']:+.4f}±{ex_out['U1']['dB_sd_extrap_se']:.4f} "
              f"| O2={ex_out['O2']['dB_sd_extrap']:+.4f}±{ex_out['O2']['dB_sd_extrap_se']:.4f} "
              f"| SU2-U1={su2_m_u1_sd:+.4f}")
        hi_summary[str(ap_lbl)] = ex_out

    # ========================================================================
    # Analyze Part 1B: 3-Step Crossover Turnover (16^4 -> 8^4 -> 4^4 -> 2^4)
    # ========================================================================
    print("\n" + "=" * 80)
    print("PART 1B: 3-STEP CROSSOVER TURNOVER (16^4 -> 8^4 -> 4^4 -> 2^4): alpha=18 vs alpha=inf")
    print("=" * 80)
    xover_summary = []
    for gname in ("SU2", "O2"):
        for ap_lbl in (18.0, "inf"):
            print(f"\n--- {gname} | alpha = {ap_lbl} ---")
            pts = sorted([r for r in rg_results if r["tag"] == "xover_3step" and r["alpha"] == ap_lbl and r["group"] == gname],
                         key=lambda x: x["beta"])
            for r in pts:
                b0 = r["beta"]
                levs = r["levels"]
                b_pls = []
                # Also compute WILSON_SYM27_NOISE ratio: E_3 / (E_0 + 18 * sum_{j<3} W_j)
                # Note per-coarse-cell E_j = 6 * (1 - plaq_j) * (16^j?), wait: per-link normalized sum over lattice:
                # E_j = 6 * V_j * (1 - plaq_j), W_j = 4 * V_{j+1} * pin_cost_{j+1}
                E_tot = [6.0 * (lev["L"] ** 4) * (1.0 - lev["plaq"]) for lev in levs]
                W_tot = [4.0 * (levs[j]["L"] ** 4) * levs[j]["pin_cost"] for j in range(1, 4)]
                noise_ratio = E_tot[3] / max(1e-12, E_tot[0] + 18.0 * sum(W_tot))
                for j in range(4):
                    bp = b0 if j == 0 else get_b_plaq(gname, levs[j]["L"], levs[j]["plaq"])
                    levs[j]["b_plaq"] = round(bp, 5)
                    b_pls.append(bp)
                print(f"  b0={b0:4.2f}: "
                      f"b_SD=[{levs[0]['b_SD']:5.2f} -> {levs[1]['b_SD']:5.2f}±{levs[1]['b_SD_se']:.2f} -> "
                      f"{levs[2]['b_SD']:5.2f}±{levs[2]['b_SD_se']:.2f} -> {levs[3]['b_SD']:5.2f}±{levs[3]['b_SD_se']:.2f}] | "
                      f"b_pl=[{b_pls[0]:4.2f} -> {b_pls[1]:4.2f} -> {b_pls[2]:4.2f} -> {b_pls[3]:4.2f}] | "
                      f"W3={levs[3]['plaq']:.4f} | pin1={levs[1]['pin_cost']:.4f} | E3/(E0+18W)={noise_ratio:.5f}")
                xover_summary.append({
                    "group": gname, "alpha": ap_lbl, "b0": b0,
                    "b_SD": [round(lev["b_SD"], 5) for lev in levs],
                    "b_SD_se": [round(lev["b_SD_se"], 5) for lev in levs],
                    "b_plaq": [round(x, 5) for x in b_pls],
                    "plaq": [round(lev["plaq"], 5) for lev in levs],
                    "rect": [round(lev["rect"], 5) for lev in levs],
                    "RePB": [round(lev["RePB"], 5) for lev in levs],
                    "pin_cost": [round(lev["pin_cost"], 6) for lev in levs],
                    "noise_ratio_E3": round(noise_ratio, 6),
                })

    dt = round(time.time() - t0, 2)
    out = {
        "timestamp": time.strftime("%Y-%m-%d %H:%M:%S %Z"),
        "elapsed_s": dt,
        "free_table": free_table,
        "hi_summary": hi_summary,
        "xover_summary": xover_summary,
        "raw_rg_results": rg_results,
    }
    out_path = os.path.join(BASE_DIR, "wave16_alpha18_rg_results.json")
    with open(out_path, "w") as f:
        json.dump(out, f, indent=2)
    print(f"\nDONE in {dt:.1f}s! Saved -> {out_path}", flush=True)


if __name__ == "__main__":
    main()
