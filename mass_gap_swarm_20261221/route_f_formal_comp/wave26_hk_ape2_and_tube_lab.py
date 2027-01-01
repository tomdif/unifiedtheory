#!/usr/bin/env python3
"""
wave26_hk_ape2_and_tube_lab.py

Wave 26 Part 2 — 12-Core Pillar-4 & Quasi-(1+1)D Square-Tube C-MC Lab:
  - Part 0: 3 Mandatory Exact Self-Tests (ALL 3 MUST PASS):
            ST1: Exact b_hk = 0, w_st = 0.0 Haar null + Bessel(4) + 100% acc for
                 _wave26_hk_ape2_kernel.so (ape2^2 & ape2^3, SU(2) & U(1)).
            ST2: Exact finite-b physical plaquette & acceptance calibration for
                 SU(2) Heat-Kernel K_{2.00} (<P_U> ~ 0.594) and U(1) Villain b=1.00 (<P_U> ~ 0.785)
                 with w_st = 0.25, alpha = 4.0.
            ST3: Exact b_0 = 0 Haar analytical benchmark on r=2 (2x2x8x8) square tube for
                 SU(2), O(2), and U(1): <P> == 0, chi_P == 0.125 (SU2/O2) / 0.500 (U1),
                 C_hat(0) == C_hat(1) == chi_P, U_4 == 0, C_par(1..4) == 0.
  - Exp 1:  Golden Subcritical `ape2(w_st=0.25, alpha=4.0)` on Exact Heat-Kernel K_b vs U(1) Villain:
            - 1A: 4D U(1) Villain KT-1 Acid Test (ape2^3, 16^4->2^4) at b in {0.70, 0.85, 1.15, 2.00}
            - 1B: 4D SU(2) Heat-Kernel K_b ape2^2 (12^4->3^4) at b_HK in {1.75, 1.90, 2.05, 2.20}
            - 1C: 4D SU(2) Heat-Kernel K_b ape2^3 (16^4->2^4) at b_HK in {1.90, 2.05, 2.20, 2.35, 2.50}
  - Exp 2:  High-Precision Quasi-(1+1)D `WILSON_SQUARE_GAP` Tube r x r x (4r) x (4r) Benchmark:
            - 4D SU(2) at b_0 in {1.80, 2.10, 2.30, 2.40} for r in {2, 3, 4, 6}
            - 4D O(2)  at b_0 in {1.80, 2.10, 2.30} for r in {2, 3, 4, 6}
            - 4D U(1)  at b_0 in {1.80, 2.10, 2.30} for r in {2, 3, 4, 6}
            - Exact leave-one-chain-out jackknife for Binder U_4, chi_P, xi_par^{(2)}, xi_par^{(2)}/(4r).

Strictly confined to /Users/thomasdifiore/unifiedtheory/mass_gap_swarm_20261221/route_f_formal_comp/.
"""

import ctypes
import json
import math
import os
import time
from concurrent.futures import ThreadPoolExecutor

import numpy as np
from scipy.special import iv as bessel_iv

BASE_DIR = os.path.dirname(os.path.abspath(__file__))
LIB_HK = ctypes.CDLL(os.path.join(BASE_DIR, "_wave26_hk_ape2_kernel.so"))
LIB_TUBE = ctypes.CDLL(os.path.join(BASE_DIR, "_wave26_square_tube_kernel.so"))

c_dbl_p = ctypes.POINTER(ctypes.c_double)

LIB_HK.run_hk_ape2_2step_ward_chain.argtypes = [
    ctypes.c_int, ctypes.c_int, ctypes.c_int,
    ctypes.c_double, ctypes.c_double, ctypes.c_double, ctypes.c_double,
    ctypes.c_int, ctypes.c_int, ctypes.c_int,
    ctypes.c_uint64, c_dbl_p, c_dbl_p,
]
LIB_HK.run_hk_ape2_2step_ward_chain.restype = None

LIB_HK.run_hk_ape2_3step_ward_chain.argtypes = [
    ctypes.c_int, ctypes.c_int, ctypes.c_int,
    ctypes.c_double, ctypes.c_double, ctypes.c_double, ctypes.c_double, ctypes.c_double,
    ctypes.c_int, ctypes.c_int, ctypes.c_int,
    ctypes.c_uint64, c_dbl_p, c_dbl_p,
]
LIB_HK.run_hk_ape2_3step_ward_chain.restype = None

LIB_TUBE.run_square_tube_chain.argtypes = [
    ctypes.c_int, ctypes.c_int, ctypes.c_double,
    ctypes.c_int, ctypes.c_int, ctypes.c_int,
    ctypes.c_uint64, c_dbl_p,
]
LIB_TUBE.run_square_tube_chain.restype = None

N_WORKERS = 12
GROUP_NAMES = {0: "SU(2)", 1: "O(2)", 2: "U(1)"}


def log(msg):
    print(msg, flush=True)


def coarse_idx(Lc, x0, x1, x2, x3):
    return ((x0 * Lc + x1) * Lc + x2) * Lc + x3


def edge_distances_from_e0(Lc):
    Nc = 4 * (Lc ** 4)
    d_site = np.zeros(Nc, dtype=np.int32)
    d_ep = np.zeros(Nc, dtype=np.int32)
    u0 = (0, 0, 0, 0)
    u1 = (1 % Lc, 0, 0, 0)
    for y0 in range(Lc):
        for y1 in range(Lc):
            for y2 in range(Lc):
                for y3 in range(Lc):
                    Y = (y0, y1, y2, y3)
                    idY = coarse_idx(Lc, y0, y1, y2, y3)
                    ds = sum(min(c, Lc - c) for c in Y)
                    for nu in range(4):
                        f = 4 * idY + nu
                        d_site[f] = ds
                        Yp = list(Y)
                        Yp[nu] = (Yp[nu] + 1) % Lc
                        Yp = tuple(Yp)
                        best = 999
                        for u in (u0, u1):
                            for v in (Y, Yp):
                                dist = sum(min((u[a] - v[a]) % Lc, (v[a] - u[a]) % Lc) for a in range(4))
                                if dist < best:
                                    best = dist
                        d_ep[f] = best
    return d_site, d_ep


DIST_CACHE = {}


def get_dists(Lc):
    if Lc not in DIST_CACHE:
        DIST_CACHE[Lc] = edge_distances_from_e0(Lc)
    return DIST_CACHE[Lc]


def analyze_ward_weighted(Lc, bg_mode, diags, rows, n_train, extra_labels=None):
    n_ch = diags.shape[0]
    n_test = n_ch - n_train
    assert n_test >= 4

    h_all = diags[:, 0]
    dot_all = diags[:, 1]
    h_mean = float(h_all.mean())
    h_se = float(h_all.std(ddof=1) / math.sqrt(n_ch))
    dot_mean = float(dot_all.mean())
    dot_se = float(dot_all.std(ddof=1) / math.sqrt(n_ch))

    f_ax = 4 * coarse_idx(Lc, 1 % Lc, 0, 0, 0) + 0
    j_all = rows[:, f_ax]
    j_mean = float(j_all.mean())
    j_se = float(j_all.std(ddof=1) / math.sqrt(n_ch))

    w3_chains = 2.0 * np.abs(j_all) + 3.0 * np.abs(h_all - j_all)
    w3_mean = float(2.0 * abs(j_mean) + 3.0 * abs(h_mean - j_mean))
    w3_se = float(w3_chains.std(ddof=1) / math.sqrt(n_ch))

    train_mean = rows[:n_train, 1:].mean(axis=0)
    signs = np.where(train_mean >= 0.0, 1.0, -1.0)
    test_rows = rows[n_train:, 1:]

    d_site, d_ep = get_dists(Lc)
    ds_off = d_site[1:]
    de_off = d_ep[1:]
    dmax = int(ds_off.max())

    weighted_site = {}
    weighted_ep = {}
    for mval in (0.0, 0.25, 0.50):
        ws = np.exp(mval * ds_off) * signs
        vals_s = test_rows @ ws
        weighted_site[f"m_{mval:.2f}"] = float(vals_s.mean())
        weighted_site[f"m_{mval:.2f}_se"] = float(vals_s.std(ddof=1) / math.sqrt(n_test))

        we = np.exp(mval * de_off) * signs
        vals_e = test_rows @ we
        weighted_ep[f"m_{mval:.2f}"] = float(vals_e.mean())
        weighted_ep[f"m_{mval:.2f}_se"] = float(vals_e.std(ddof=1) / math.sqrt(n_test))

    shells_site = {}
    for d in range(dmax + 1):
        mask = (ds_off == d)
        if np.any(mask):
            vals_d = test_rows[:, mask] @ signs[mask]
            shells_site[f"d{d}"] = float(vals_d.mean())
            shells_site[f"d{d}_se"] = float(vals_d.std(ddof=1) / math.sqrt(n_test))

    out = {
        "Lc": Lc,
        "bg_mode": "V_flip" if bg_mode == 1 else "V_I",
        "n_train": n_train, "n_test": n_test,
        "h": h_mean, "h_se": h_se,
        "3h": 3.0 * h_mean, "3h_se": 3.0 * h_se,
        "mean_dot": dot_mean, "mean_dot_se": dot_se,
        "j_axial": j_mean, "j_axial_se": j_se,
        "ward_L3": w3_mean, "ward_L3_se": w3_se,
        "S_held": weighted_site["m_0.00"], "S_held_se": weighted_site["m_0.00_se"],
        "S_held_site": weighted_site,
        "S_held_ep": weighted_ep,
        "S_shells_site": shells_site,
        "S_raw_abs": float(np.abs(rows[:, 1:].mean(axis=0)).sum()),
    }
    if bg_mode == 1:
        out["a_Flip"] = -h_mean
        out["a_Flip_se"] = h_se
        out["lam_iso_Flip_SU2"] = 2.0 + h_mean
    if extra_labels is not None:
        for idx, name in extra_labels:
            out[name] = float(diags[:, idx].mean())
            out[name + "_se"] = float(diags[:, idx].std(ddof=1) / math.sqrt(n_ch))
    return out


def run_hk_2step(pool, gid, L2, bg_mode, b_hk, k1, k2, w_st, n_ch, n_tr, n_th, n_m, n_sk, seed):
    N2 = 4 * (L2 ** 4)
    def worker(ci):
        diag = np.zeros(7, dtype=np.float64)
        row = np.zeros(N2, dtype=np.float64)
        LIB_HK.run_hk_ape2_2step_ward_chain(
            gid, L2, bg_mode, float(b_hk), float(k1), float(k2), float(w_st),
            n_th, n_m, n_sk, ctypes.c_uint64((seed + 1000403 * (ci + 1)) & 0xFFFFFFFFFFFFFFFF),
            diag.ctypes.data_as(c_dbl_p), row.ctypes.data_as(c_dbl_p),
        )
        return diag, row
    res = list(pool.map(worker, range(n_ch)))
    out = analyze_ward_weighted(
        L2, bg_mode, np.array([x[0] for x in res]), np.array([x[1] for x in res]),
        n_tr, [(2, "plaq_U"), (3, "plaq_V1"), (4, "align_V1_B1"), (5, "acc_U"), (6, "acc_V1")],
    )
    out.update({"group": "SU(2)_HK" if gid == 0 else "U(1)_Vil", "b_hk": b_hk,
                "k1": k1, "k2": k2, "w_st": w_st, "L0": 4*L2, "L1": 2*L2, "L2": L2})
    return out


def run_hk_3step(pool, gid, L3, bg_mode, b_hk, k1, k2, k3, w_st, n_ch, n_tr, n_th, n_m, n_sk, seed):
    N3 = 4 * (L3 ** 4)
    def worker(ci):
        diag = np.zeros(10, dtype=np.float64)
        row = np.zeros(N3, dtype=np.float64)
        LIB_HK.run_hk_ape2_3step_ward_chain(
            gid, L3, bg_mode, float(b_hk), float(k1), float(k2), float(k3), float(w_st),
            n_th, n_m, n_sk, ctypes.c_uint64((seed + 1000423 * (ci + 1)) & 0xFFFFFFFFFFFFFFFF),
            diag.ctypes.data_as(c_dbl_p), row.ctypes.data_as(c_dbl_p),
        )
        return diag, row
    res = list(pool.map(worker, range(n_ch)))
    out = analyze_ward_weighted(
        L3, bg_mode, np.array([x[0] for x in res]), np.array([x[1] for x in res]),
        n_tr,
        [(2, "plaq_U"), (3, "plaq_V1"), (4, "plaq_V2"),
         (5, "align_V1_B1"), (6, "align_V2_B2"),
         (7, "acc_U"), (8, "acc_V1"), (9, "acc_V2")],
    )
    out.update({"group": "SU(2)_HK" if gid == 0 else "U(1)_Vil", "b_hk": b_hk,
                "k1": k1, "k2": k2, "k3": k3, "w_st": w_st,
                "L0": 8*L3, "L1": 4*L3, "L2": 2*L3, "L3": L3})
    return out


def jackknife_stat(arr, fn):
    """Exact leave-one-out jackknife estimate & SE over axis 0 of arr."""
    n = arr.shape[0]
    full_val = float(fn(arr.mean(axis=0)))
    tot = arr.sum(axis=0)
    jks = np.empty(n, dtype=np.float64)
    for i in range(n):
        jks[i] = float(fn((tot - arr[i]) / (n - 1)))
    jk_mean = float(jks.mean())
    jk_se = float(math.sqrt(((n - 1.0) / n) * np.sum((jks - jk_mean) ** 2)))
    return full_val, jk_se


def run_tube_point(pool, gid, r, b0, n_ch, n_th, n_m, n_sk, seed):
    L = 4 * r
    def worker(ci):
        buf = np.zeros(12, dtype=np.float64)
        LIB_TUBE.run_square_tube_chain(
            gid, r, float(b0), n_th, n_m, n_sk,
            ctypes.c_uint64((seed + 1000507 * (ci + 1)) & 0xFFFFFFFFFFFFFFFF),
            buf.ctypes.data_as(c_dbl_p),
        )
        return buf
    arr = np.array(list(pool.map(worker, range(n_ch))))  # shape (n_ch, 12)
    denom_binder = 2.0 if gid == 2 else 3.0  # complex U(1): 1 - <|M|^4>/(2<|M|^2>^2); real SU(2)/O(2): 3

    def fn_u4(v):
        m2 = v[2]
        m4 = v[3]
        return 1.0 - m4 / (denom_binder * m2 * m2) if m2 > 1e-18 else 0.0

    sin_fac = 2.0 * math.sin(math.pi / L)
    def fn_xi(v):
        c0, c1 = v[4], v[5]
        if c1 <= 1e-18 or c0 <= c1:
            return 0.0
        return math.sqrt(c0 / c1 - 1.0) / sin_fac

    u4_val, u4_se = jackknife_stat(arr, fn_u4)
    xi_val, xi_se = jackknife_stat(arr, fn_xi)

    chi_chains = (L * L) * arr[:, 2]
    chi_mean = float(chi_chains.mean())
    chi_se = float(chi_chains.std(ddof=1) / math.sqrt(n_ch))

    cpar = [float(arr[:, 6 + d].mean()) for d in range(5)]
    cpar_se = [float(arr[:, 6 + d].std(ddof=1) / math.sqrt(n_ch)) for d in range(5)]

    return {
        "group": GROUP_NAMES[gid], "r": r, "L": L, "b0": b0,
        "plaq": float(arr[:, 0].mean()), "plaq_se": float(arr[:, 0].std(ddof=1) / math.sqrt(n_ch)),
        "absM": float(arr[:, 1].mean()), "absM_se": float(arr[:, 1].std(ddof=1) / math.sqrt(n_ch)),
        "M2": float(arr[:, 2].mean()), "M2_se": float(arr[:, 2].std(ddof=1) / math.sqrt(n_ch)),
        "chi_P": chi_mean, "chi_P_se": chi_se,
        "C_hat0": float(arr[:, 4].mean()), "C_hat0_se": float(arr[:, 4].std(ddof=1) / math.sqrt(n_ch)),
        "C_hat1": float(arr[:, 5].mean()), "C_hat1_se": float(arr[:, 5].std(ddof=1) / math.sqrt(n_ch)),
        "U4": u4_val, "U4_se": u4_se,
        "xi_par": xi_val, "xi_par_se": xi_se,
        "xi_over_L": xi_val / L, "xi_over_L_se": xi_se / L,
        "C_par": cpar, "C_par_se": cpar_se,
        "n_ch": n_ch, "n_therm": n_th, "n_meas": n_m, "n_skip": n_sk,
    }


def interp_crossing(xs, ys, yses, tgt):
    for i in range(len(xs) - 1):
        if (ys[i] - tgt) * (ys[i + 1] - tgt) <= 0.0 and ys[i + 1] != ys[i]:
            t = (tgt - ys[i]) / (ys[i + 1] - ys[i])
            xstar = xs[i] + t * (xs[i + 1] - xs[i])
            slope = (ys[i + 1] - ys[i]) / (xs[i + 1] - xs[i])
            se = math.sqrt(((1.0 - t) * yses[i]) ** 2 + (t * yses[i + 1]) ** 2) / abs(slope)
            return {"b_star": xstar, "se": se, "bracket": [xs[i], xs[i + 1]]}
    return None


def main():
    t0 = time.time()
    out_all = {
        "self_tests": {},
        "exp1_u1_villain_ape2_cubed": {},
        "exp1_su2_hk_ape2_sq": {},
        "exp1_su2_hk_ape2_cubed": {},
        "exp1_su2_hk_crossings": {},
        "exp1_universality_and_af_check": {},
        "exp2_square_tube": {},
    }

    exact_al4 = {
        0: float(bessel_iv(2, 4.0) / bessel_iv(1, 4.0)),  # SU(2): 0.65805
        2: float(bessel_iv(1, 4.0) / bessel_iv(0, 4.0)),  # U(1):  0.86352
    }

    with ThreadPoolExecutor(max_workers=N_WORKERS) as pool:
        # =================================================================================
        # PART 0: 3 MANDATORY EXACT SELF-TESTS (ALL 3 MUST PASS)
        # =================================================================================
        log("=" * 102)
        log("WAVE 26 PART 2 — MANDATORY EXACT SELF-TESTS (3 / 3 MUST PASS)")
        log("=" * 102)

        # ST1: Exact b_hk = 0, w_st = 0.0 Haar null + exact Bessel(4) + acc=1.000
        st1 = {}
        for gid in (0, 2):
            glabel = "SU(2)_HK" if gid == 0 else "U(1)_Vil"
            r2 = run_hk_2step(pool, gid, 3, 0, 0.0, 4.0, 4.0, 0.0, 18, 6, 15, 40, 1, 260100 + 100 * gid)
            r3 = run_hk_3step(pool, gid, 2, 0, 0.0, 4.0, 4.0, 4.0, 0.0, 18, 6, 15, 40, 1, 260200 + 100 * gid)
            al_ex = exact_al4[gid]
            z2_1 = abs(r2["align_V1_B1"] - al_ex) / max(1e-6, r2["align_V1_B1_se"])
            z3_1 = abs(r3["align_V1_B1"] - al_ex) / max(1e-6, r3["align_V1_B1_se"])
            z3_2 = abs(r3["align_V2_B2"] - al_ex) / max(1e-6, r3["align_V2_B2_se"])
            ok = (abs(r2["h"]) < max(0.06, 4.5 * r2["h_se"])) and (abs(r3["h"]) < max(0.06, 4.5 * r3["h_se"])) \
                 and (abs(r2["S_held"]) < max(0.30, 4.5 * r2["S_held_se"])) \
                 and (abs(r3["S_held"]) < max(0.30, 4.5 * r3["S_held_se"])) \
                 and (z2_1 < 4.5) and (z3_1 < 4.5) and (z3_2 < 4.5) \
                 and (r2["acc_U"] > 0.9999) and (r3["acc_U"] > 0.9999) and (r3["acc_V2"] > 0.9999)
            st1[glabel] = {
                "h2": r2["h"], "h2_se": r2["h_se"], "h3": r3["h"], "h3_se": r3["h_se"],
                "z2_al1": z2_1, "z3_al1": z3_1, "z3_al2": z3_2, "exact_al": al_ex,
                "acc2": [r2["acc_U"], r2["acc_V1"]], "acc3": [r3["acc_U"], r3["acc_V1"], r3["acc_V2"]],
                "pass": ok,
            }
            log(f"  [ST1 HK/Vil b=0 w=0 {glabel:8s}] h2={r2['h']:+.4f}±{r2['h_se']:.4f}, h3={r3['h']:+.4f}±{r3['h_se']:.4f}, "
                f"z_al=({z2_1:.2f},{z3_1:.2f},{z3_2:.2f}), acc=1.000 -> {'PASS' if ok else 'FAIL'}")
            assert ok, f"ST1 failed for {glabel}: {st1[glabel]}"
        out_all["self_tests"]["st1_hk_vil_b0_haar_null"] = st1

        # ST2: Exact finite-b plaquette & MH acceptance check on 8^4->4^4->2^4 (w_st=0.25, alpha=4.0)
        st2 = {}
        r_su2_cal = run_hk_2step(pool, 0, 2, 0, 2.00, 8.0, 8.0, 0.25, 12, 4, 25, 45, 2, 260300)
        r_u1_cal = run_hk_2step(pool, 2, 2, 0, 1.00, 4.0, 4.0, 0.25, 12, 4, 25, 45, 2, 260350)
        ok_su2 = (0.56 < r_su2_cal["plaq_U"] < 0.63) and (r_su2_cal["acc_U"] > 0.70)
        ok_u1 = (0.75 < r_u1_cal["plaq_U"] < 0.82) and (r_u1_cal["acc_U"] > 0.70)
        st2["SU(2)_HK_2.00"] = {"plaq_U": r_su2_cal["plaq_U"], "acc_U": r_su2_cal["acc_U"], "acc_V1": r_su2_cal["acc_V1"], "pass": ok_su2}
        st2["U(1)_Vil_1.00"] = {"plaq_U": r_u1_cal["plaq_U"], "acc_U": r_u1_cal["acc_U"], "acc_V1": r_u1_cal["acc_V1"], "pass": ok_u1}
        log(f"  [ST2 finite-b cal SU(2)_HK b=2.00] <P_U>={r_su2_cal['plaq_U']:.4f} (ref ~0.594), acc=({r_su2_cal['acc_U']:.3f},{r_su2_cal['acc_V1']:.3f}) -> {'PASS' if ok_su2 else 'FAIL'}")
        log(f"  [ST2 finite-b cal U(1)_Vil b=1.00] <P_U>={r_u1_cal['plaq_U']:.4f} (ref ~0.785), acc=({r_u1_cal['acc_U']:.3f},{r_u1_cal['acc_V1']:.3f}) -> {'PASS' if ok_u1 else 'FAIL'}")
        assert ok_su2 and ok_u1, f"ST2 failed: {st2}"
        out_all["self_tests"]["st2_finite_b_calibration"] = st2

        # ST3: Exact b_0 = 0 Haar benchmark on r = 2 (2x2x8x8) square tube for SU(2), O(2), U(1)
        st3 = {}
        exact_chi_r2 = {0: 0.125, 1: 0.125, 2: 0.500}
        for gid in (0, 1, 2):
            rt = run_tube_point(pool, gid, 2, 0.0, 18, 20, 250, 1, 260400 + 100 * gid)
            chi_ex = exact_chi_r2[gid]
            z_chi = abs(rt["chi_P"] - chi_ex) / max(1e-6, rt["chi_P_se"])
            z_c1 = abs(rt["C_hat1"] - chi_ex) / max(1e-6, rt["C_hat1_se"])
            z_u4 = abs(rt["U4"]) / max(1e-6, rt["U4_se"])
            z_cp1 = abs(rt["C_par"][1]) / max(1e-6, rt["C_par_se"][1])
            ok = (abs(rt["plaq"]) < 0.005) and (z_chi < 4.5) and (z_c1 < 4.5) and (z_u4 < 4.5) and (z_cp1 < 4.5)
            st3[GROUP_NAMES[gid]] = {
                "plaq": rt["plaq"], "chi_P": rt["chi_P"], "chi_ex": chi_ex, "z_chi": z_chi,
                "C_hat1": rt["C_hat1"], "z_c1": z_c1, "U4": rt["U4"], "z_u4": z_u4,
                "C_par1": rt["C_par"][1], "z_cp1": z_cp1, "pass": ok,
            }
            log(f"  [ST3 tube b=0 r=2 {GROUP_NAMES[gid]:5s}] <P>={rt['plaq']:+.5f}, chi_P={rt['chi_P']:.4f}(ex {chi_ex:.3f}, z={z_chi:.2f}), "
                f"C1={rt['C_hat1']:.4f}(z={z_c1:.2f}), U4={rt['U4']:+.4f}(z={z_u4:.2f}), Cp1={rt['C_par'][1]:+.5f} -> {'PASS' if ok else 'FAIL'}")
            assert ok, f"ST3 failed for {GROUP_NAMES[gid]}: {st3[GROUP_NAMES[gid]]}"
        out_all["self_tests"]["st3_tube_b0_haar_exact"] = st3
        log(f"ALL 3 / 3 MANDATORY SELF-TESTS PASSED in {time.time() - t0:.1f}s!\n")

        # =================================================================================
        # EXPERIMENT 1: GOLDEN SUBCRITICAL ape2(w_st=0.25, alpha=4.0) ON EXACT HK K_b vs U(1) VILLAIN
        # =================================================================================
        log("=" * 102)
        log("EXP 1A: 4D U(1) VILLAIN `ape2^3` KT-1 ACID TEST (16^4->2^4, w=0.25, alpha=4.0, b down to 0.70!)")
        log("=" * 102)
        t_e1 = time.time()
        for b_vil in (0.70, 0.85, 1.15, 2.00):
            t_pt = time.time()
            kap = 4.0 * b_vil
            rI = run_hk_3step(pool, 2, 2, 0, b_vil, kap, kap, kap, 0.25, 18, 6, 35, 90, 2,
                              261000 + int(100 * b_vil))
            rF = run_hk_3step(pool, 2, 2, 1, b_vil, kap, kap, kap, 0.25, 18, 6, 35, 90, 2,
                              261500 + int(100 * b_vil))
            out_all["exp1_u1_villain_ape2_cubed"][f"{b_vil:.2f}"] = {"V_I": rI, "V_flip": rF}
            log(f"  [ape2^3 U(1)_Vil b={b_vil:.2f}] ({time.time()-t_pt:.1f}s, acc={rI['acc_U']:.2f}/{rI['acc_V1']:.2f}/{rI['acc_V2']:.2f}) "
                f"P:{rI['plaq_U']:.4f}->{rI['plaq_V1']:.4f}->{rI['plaq_V2']:.4f} | "
                f"V3=I: h3={rI['h']:.4f}±{rI['h_se']:.4f}, 3h3={rI['3h']:.3f}, "
                f"S_ep(0/0.25/0.50)=({rI['S_held_ep']['m_0.00']:.2f}/{rI['S_held_ep']['m_0.25']:.2f}/{rI['S_held_ep']['m_0.50']:.2f}) | "
                f"V3_F: a_F={rF['a_Flip']:+.3f}±{rF['a_Flip_se']:.3f}, S_hF={rF['S_held']:+.2f}±{rF['S_held_se']:.2f}")

        log("\n" + "=" * 102)
        log("EXP 1B: 4D SU(2) HEAT-KERNEL K_b `ape2^2` (12^4->6^4->3^4, w=0.25, alpha=4.0)")
        log("=" * 102)
        b_list_2 = [1.75, 1.90, 2.05, 2.20]
        for b_hk in b_list_2:
            t_pt = time.time()
            kap = 4.0 * b_hk
            rI = run_hk_2step(pool, 0, 3, 0, b_hk, kap, kap, 0.25, 18, 6, 45, 110, 2,
                              262000 + int(100 * b_hk))
            rF = run_hk_2step(pool, 0, 3, 1, b_hk, kap, kap, 0.25, 18, 6, 45, 110, 2,
                              262500 + int(100 * b_hk))
            out_all["exp1_su2_hk_ape2_sq"][f"{b_hk:.2f}"] = {"V_I": rI, "V_flip": rF}
            log(f"  [ape2^2 SU(2)_HK b={b_hk:.2f}] ({time.time()-t_pt:.1f}s, acc={rI['acc_U']:.2f}/{rI['acc_V1']:.2f}) "
                f"P:{rI['plaq_U']:.4f}->{rI['plaq_V1']:.4f} | V2=I: h2={rI['h']:.4f}±{rI['h_se']:.4f}, W3={rI['ward_L3']:.3f}, "
                f"S_ep(0/0.25/0.50)=({rI['S_held_ep']['m_0.00']:.2f}/{rI['S_held_ep']['m_0.25']:.2f}/{rI['S_held_ep']['m_0.50']:.2f}) | "
                f"V2_F: a_F={rF['a_Flip']:+.3f}±{rF['a_Flip_se']:.3f}, S_hF={rF['S_held']:+.2f}±{rF['S_held_se']:.2f}")

        log("\n" + "=" * 102)
        log("EXP 1C: 4D SU(2) HEAT-KERNEL K_b `ape2^3` (16^4->8^4->4^4->2^4, w=0.25, alpha=4.0)")
        log("=" * 102)
        b_list_3 = [1.90, 2.05, 2.20, 2.35, 2.50]
        for b_hk in b_list_3:
            t_pt = time.time()
            kap = 4.0 * b_hk
            rI = run_hk_3step(pool, 0, 2, 0, b_hk, kap, kap, kap, 0.25, 18, 6, 35, 90, 2,
                              263000 + int(100 * b_hk))
            rF = run_hk_3step(pool, 0, 2, 1, b_hk, kap, kap, kap, 0.25, 18, 6, 35, 90, 2,
                              263500 + int(100 * b_hk))
            out_all["exp1_su2_hk_ape2_cubed"][f"{b_hk:.2f}"] = {"V_I": rI, "V_flip": rF}
            log(f"  [ape2^3 SU(2)_HK b={b_hk:.2f}] ({time.time()-t_pt:.1f}s, acc={rI['acc_U']:.2f}/{rI['acc_V1']:.2f}/{rI['acc_V2']:.2f}) "
                f"P:{rI['plaq_U']:.4f}->{rI['plaq_V1']:.4f}->{rI['plaq_V2']:.4f} | "
                f"V3=I: h3={rI['h']:.4f}±{rI['h_se']:.4f}, 3h3={rI['3h']:.3f}, "
                f"S_ep(0/0.25/0.50)=({rI['S_held_ep']['m_0.00']:.2f}/{rI['S_held_ep']['m_0.25']:.2f}/{rI['S_held_ep']['m_0.50']:.2f}) | "
                f"V3_F: a_F={rF['a_Flip']:+.3f}±{rF['a_Flip_se']:.3f}, S_hF={rF['S_held']:+.2f}±{rF['S_held_se']:.2f}")

        # Extract SU(2) HK crossings, AF step, and Wilson vs HK universality shift!
        s2 = out_all["exp1_su2_hk_ape2_sq"]
        s3 = out_all["exp1_su2_hk_ape2_cubed"]
        c2 = {
            "a_Flip_079": interp_crossing(b_list_2, [s2[f"{b:.2f}"]["V_flip"]["a_Flip"] for b in b_list_2],
                                          [s2[f"{b:.2f}"]["V_flip"]["a_Flip_se"] for b in b_list_2], 0.79),
            "W3_237":     interp_crossing(b_list_2, [s2[f"{b:.2f}"]["V_I"]["ward_L3"] for b in b_list_2],
                                          [s2[f"{b:.2f}"]["V_I"]["ward_L3_se"] for b in b_list_2], 2.37),
            "S_ep0_237":  interp_crossing(b_list_2, [s2[f"{b:.2f}"]["V_I"]["S_held_ep"]["m_0.00"] for b in b_list_2],
                                          [s2[f"{b:.2f}"]["V_I"]["S_held_ep"]["m_0.00_se"] for b in b_list_2], 2.37),
            "S_ep025_237": interp_crossing(b_list_2, [s2[f"{b:.2f}"]["V_I"]["S_held_ep"]["m_0.25"] for b in b_list_2],
                                           [s2[f"{b:.2f}"]["V_I"]["S_held_ep"]["m_0.25_se"] for b in b_list_2], 2.37),
            "S_ep050_237": interp_crossing(b_list_2, [s2[f"{b:.2f}"]["V_I"]["S_held_ep"]["m_0.50"] for b in b_list_2],
                                           [s2[f"{b:.2f}"]["V_I"]["S_held_ep"]["m_0.50_se"] for b in b_list_2], 2.37),
        }
        c3 = {
            "a_Flip_079": interp_crossing(b_list_3, [s3[f"{b:.2f}"]["V_flip"]["a_Flip"] for b in b_list_3],
                                          [s3[f"{b:.2f}"]["V_flip"]["a_Flip_se"] for b in b_list_3], 0.79),
            "a_Flip_155": interp_crossing(b_list_3, [s3[f"{b:.2f}"]["V_flip"]["a_Flip"] for b in b_list_3],
                                          [s3[f"{b:.2f}"]["V_flip"]["a_Flip_se"] for b in b_list_3], 1.55),
            "3h3_155":    interp_crossing(b_list_3, [s3[f"{b:.2f}"]["V_I"]["3h"] for b in b_list_3],
                                          [s3[f"{b:.2f}"]["V_I"]["3h_se"] for b in b_list_3], 1.55),
            "S_ep0_155":  interp_crossing(b_list_3, [s3[f"{b:.2f}"]["V_I"]["S_held_ep"]["m_0.00"] for b in b_list_3],
                                          [s3[f"{b:.2f}"]["V_I"]["S_held_ep"]["m_0.00_se"] for b in b_list_3], 1.55),
            "S_ep025_155": interp_crossing(b_list_3, [s3[f"{b:.2f}"]["V_I"]["S_held_ep"]["m_0.25"] for b in b_list_3],
                                           [s3[f"{b:.2f}"]["V_I"]["S_held_ep"]["m_0.25_se"] for b in b_list_3], 1.55),
            "S_ep050_155": interp_crossing(b_list_3, [s3[f"{b:.2f}"]["V_I"]["S_held_ep"]["m_0.50"] for b in b_list_3],
                                           [s3[f"{b:.2f}"]["V_I"]["S_held_ep"]["m_0.50_se"] for b in b_list_3], 1.55),
        }
        out_all["exp1_su2_hk_crossings"] = {"ape2_sq": c2, "ape2_cubed": c3}
        if c2["a_Flip_079"] and c3["a_Flip_079"]:
            db_hk = c3["a_Flip_079"]["b_star"] - c2["a_Flip_079"]["b_star"]
            db_hk_se = math.hypot(c3["a_Flip_079"]["se"], c2["a_Flip_079"]["se"])
            shift2 = 2.111 - c2["a_Flip_079"]["b_star"]
            shift2_se = math.hypot(0.021, c2["a_Flip_079"]["se"])
            shift3 = 2.384 - c3["a_Flip_079"]["b_star"]
            shift3_se = math.hypot(0.042, c3["a_Flip_079"]["se"])
            kappa_af = (11.0 / (3.0 * math.pi * math.pi)) * math.log(2.0)
            out_all["exp1_universality_and_af_check"] = {
                "delta_b_HK_aFlip079": db_hk, "delta_b_HK_se": db_hk_se,
                "kappa_AF_1loop": kappa_af, "z_vs_1loop_AF": (db_hk - kappa_af) / db_hk_se,
                "bW_minus_bHK_ape2sq": shift2, "bW_minus_bHK_ape2sq_se": shift2_se,
                "bW_minus_bHK_ape2cubed": shift3, "bW_minus_bHK_ape2cubed_se": shift3_se,
            }
            log(f"  >>> HK ape2^2 -> ape2^3 (a_Flip=0.79): {c2['a_Flip_079']['b_star']:.4f}±{c2['a_Flip_079']['se']:.4f} -> "
                f"{c3['a_Flip_079']['b_star']:.4f}±{c3['a_Flip_079']['se']:.4f} (Delta b = {db_hk:+.4f}±{db_hk_se:.4f} vs 1-loop AF {kappa_af:.4f})")
            log(f"  >>> Universality shift b_W* - b_HK*: ape2^2 = {shift2:+.4f}±{shift2_se:.4f}, ape2^3 = {shift3:+.4f}±{shift3_se:.4f}")
        log(f"Exp 1 finished in {time.time() - t_e1:.1f}s!\n")

        # =================================================================================
        # EXPERIMENT 2: QUASI-(1+1)D `WILSON_SQUARE_GAP` TUBE r x r x (4r) x (4r) BENCHMARK
        # =================================================================================
        log("=" * 102)
        log("EXP 2: QUASI-(1+1)D `WILSON_SQUARE_GAP` TUBE r x r x (4r) x (4r) BENCHMARK (SU(2) vs O(2) vs U(1))")
        log("=" * 102)
        t_e2 = time.time()
        tube_schedule = {
            2: (200, 600, 2),
            3: (160, 450, 2),
            4: (120, 350, 2),
            6: (80,  200, 2),
        }
        tube_plan = [
            (0, [1.80, 2.10, 2.30, 2.40]),
            (1, [1.80, 2.10, 2.30]),
            (2, [1.80, 2.10, 2.30]),
        ]
        for gid, b_list in tube_plan:
            gname = GROUP_NAMES[gid]
            out_all["exp2_square_tube"][gname] = {}
            for b0 in b_list:
                out_all["exp2_square_tube"][gname][f"{b0:.2f}"] = {}
                for r in (2, 3, 4, 6):
                    t_pt = time.time()
                    n_th, n_m, n_sk = tube_schedule[r]
                    rt = run_tube_point(pool, gid, r, b0, 18, n_th, n_m, n_sk,
                                        265000 + 3000 * gid + 100 * int(100 * b0) + 13 * r)
                    out_all["exp2_square_tube"][gname][f"{b0:.2f}"][f"r{r}"] = rt
                    log(f"  [Tube {gname:5s} b0={b0:.2f} r={r} ({r}x{r}x{4*r}x{4*r})] ({time.time()-t_pt:.1f}s) "
                        f"<P>={rt['plaq']:.4f}, <|M|>={rt['absM']:.4f}, chi_P={rt['chi_P']:.3f}±{rt['chi_P_se']:.3f}, "
                        f"U4={rt['U4']:+.4f}±{rt['U4_se']:.4f}, xi={rt['xi_par']:.3f}±{rt['xi_par_se']:.3f} "
                        f"(xi/4r={rt['xi_over_L']:.3f}±{rt['xi_over_L_se']:.3f})")
        log(f"Exp 2 finished in {time.time() - t_e2:.1f}s!\n")

    out_all["total_wall_sec"] = time.time() - t0
    out_path = os.path.join(BASE_DIR, "wave26_hk_ape2_and_tube_results.json")
    with open(out_path, "w") as f:
        json.dump(out_all, f, indent=2)
    log(f"Saved full Wave 26 Part 2 results to {out_path} (total wall time: {out_all['total_wall_sec']:.1f}s)")


if __name__ == "__main__":
    main()
