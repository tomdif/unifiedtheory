#!/usr/bin/env python3
"""
wave27_tube_power_and_roughness_lab.py

Wave 27 Part 2 — 12-Core Pillar-4 & Tube-Power C-MC Lab:
  - Part 0: 3 Mandatory Exact Self-Tests (ALL 3 MUST PASS):
            ST1: Exact deterministic 2-star verification on 8^4 for sym27 (c=13/20: E=22.26,
                 M_e=-17/1600, S_18=23.9626 < 24) & ape2(1/4) (c=0.40: E=34.56, M_e=-0.008,
                 P > 2.13 > 2), PLUS exact incremental M_c[f] error < 1e-12 after full sweep!
            ST2: Exact b_0 = 0 Haar null on 8^4 for sym27 & ape2(1/4) (<E> = 24576, <P> = 1024,
                 acc_hb = 1.000).
            ST3: Exact b_0 = 0 Haar analytical benchmark on r=2, L=8 tube for SU(2), O(2), U(1)
                 (chi_P = 0.125/0.125/0.500, C_P(1)=0, C_G_conn(1)=0, O(2) <A(X)>=0 & <det=+1>=0.5).
  - Exp A:  Direct Test of OpenAI `WILSON_TUBE_POWER.md` (alpha < 10/23) Gap Criterion &
            `WILSON_COMPACT_TUBE.md` Eq. (5) Surviving O(2) Second Harmonic <A(X)>:
            - Tubes r x r x (s*r) x (s*r) for r in {2, 3, 4, 5, 6} (s = 4) + (r=4, s=2)
              at b_0 in {2.10, 2.30} for 4D SU(2), 4D O(2), and 4D U(1).
            - Extracts direct transfer gaps gamma_Poly (center-odd) and gamma_Plaq (center-even 0++)
              via exact periodic cosh inversion + jackknife SEs, tabulating r^{10/23} * gamma!
            - Measures <A(X)> = <1_{det X=+1} cos(2 arg X)> vs OpenAI Eq. (5) exact lower bound!
  - Exp B:  `WILSON_SYM27_FLIP_ARRAY.md` Roughness Obstruction Head-to-Head:
            sym27 (alpha = 18.0) vs Golden ape2(w = 1/4, alpha = 4.0)
            on 8^4 (4^4 coarse, N = 1 flip cell) at b_0 in {2.3, 4.0, 8.0, 16.0, 64.0}
            and 16x8^3 (8x4^3 coarse, N = 2 flip cells) at b_0 in {2.3, 4.0, 8.0, 16.0},
            comparing Cold-Start (U=I), Pauli-Hedgehog 2-Star Seed, Hot-Start (b_0=8),
            and exact Unflipped V==I Thermal Control!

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
LIB_TUBE = ctypes.CDLL(os.path.join(BASE_DIR, "_wave27_tube_power_kernel.so"))
LIB_FLIP = ctypes.CDLL(os.path.join(BASE_DIR, "_wave27_flip_array_roughness_kernel.so"))

c_dbl_p = ctypes.POINTER(ctypes.c_double)

LIB_TUBE.run_tube_power_chain.argtypes = [
    ctypes.c_int, ctypes.c_int, ctypes.c_int, ctypes.c_double,
    ctypes.c_int, ctypes.c_int, ctypes.c_int,
    ctypes.c_uint64, c_dbl_p,
]
LIB_TUBE.run_tube_power_chain.restype = None

LIB_FLIP.test_wave27_flip_array_exact.argtypes = [c_dbl_p]
LIB_FLIP.test_wave27_flip_array_exact.restype = None

LIB_FLIP.run_flip_array_chain.argtypes = [
    ctypes.c_int,
    ctypes.c_int, ctypes.c_int, ctypes.c_int, ctypes.c_int,
    ctypes.c_int, ctypes.c_int,
    ctypes.c_double, ctypes.c_double,
    ctypes.c_int, ctypes.c_int, ctypes.c_int,
    ctypes.c_uint64, c_dbl_p,
]
LIB_FLIP.run_flip_array_chain.restype = None

N_WORKERS = 12
GROUP_NAMES = {0: "SU(2)", 1: "O(2)", 2: "U(1)"}
SCHEME_NAMES = {0: "ape2(1/4)", 1: "sym27"}
EXP_ALPHA = 10.0 / 23.0


def log(msg):
    print(msg, flush=True)


def solve_cosh_meff(c_t, c_tp1, t, L):
    """Solve cosh(m*(L/2 - t)) / cosh(m*(L/2 - t - 1)) = c_t / c_tp1 for m >= 0."""
    if c_t <= 0.0 or c_tp1 <= 0.0:
        return float("nan")
    ratio = c_t / c_tp1
    if ratio <= 1.0:
        return 0.0
    a = 0.5 * L - t
    b = 0.5 * L - (t + 1)
    if a <= b or b < 0.0:
        return math.log(ratio)
    lo, hi = 0.0, 20.0
    for _ in range(60):
        mid = 0.5 * (lo + hi)
        val = math.cosh(mid * a) / math.cosh(mid * b) if mid * a < 300.0 else math.exp(mid * (a - b))
        if val < ratio:
            lo = mid
        else:
            hi = mid
    return 0.5 * (lo + hi)


def jackknife_stat(arr, fn):
    """Exact leave-one-chain-out jackknife estimate & SE over axis 0."""
    n = arr.shape[0]
    full_val = float(fn(arr.mean(axis=0)))
    tot = arr.sum(axis=0)
    jks = np.empty(n, dtype=np.float64)
    for i in range(n):
        jks[i] = float(fn((tot - arr[i]) / (n - 1)))
    if not np.all(np.isfinite(jks)):
        return full_val, float("nan")
    jk_mean = float(jks.mean())
    jk_se = float(math.sqrt(((n - 1.0) / n) * np.sum((jks - jk_mean) ** 2)))
    return full_val, jk_se


def run_tube_power(pool, gid, r, L, b0, n_ch, n_th, n_m, n_sk, seed):
    def worker(ci):
        buf = np.zeros(28, dtype=np.float64)
        LIB_TUBE.run_tube_power_chain(
            gid, r, L, float(b0), n_th, n_m, n_sk,
            ctypes.c_uint64((seed + 1000609 * (ci + 1)) & 0xFFFFFFFFFFFFFFFF),
            buf.ctypes.data_as(c_dbl_p),
        )
        return buf
    arr = np.array(list(pool.map(worker, range(n_ch))))  # (n_ch, 28)

    denom_b = 2.0 if gid == 2 else 3.0
    u4, u4_se = jackknife_stat(arr, lambda v: 1.0 - v[3] / (denom_b * v[2] * v[2]) if v[2] > 1e-18 else 0.0)
    sin_fac = 2.0 * math.sin(math.pi / L)
    xi, xi_se = jackknife_stat(arr, lambda v: math.sqrt(v[4] / v[5] - 1.0) / sin_fac if (v[5] > 1e-18 and v[4] > v[5]) else 0.0)
    gamma_xi, gamma_xi_se = jackknife_stat(
        arr, lambda v: sin_fac / math.sqrt(v[4] / v[5] - 1.0) if (v[5] > 1e-18 and v[4] > v[5] * (1.0 + 1e-12)) else float("nan")
    )

    chi_ch = (L * L) * arr[:, 2]
    chi_P, chi_P_se = float(chi_ch.mean()), float(chi_ch.std(ddof=1) / math.sqrt(n_ch))

    del_max = min(8, L // 2)
    cp_mean = [float(arr[:, 6 + d].mean()) for d in range(del_max + 1)]
    cp_se   = [float(arr[:, 6 + d].std(ddof=1) / math.sqrt(n_ch)) for d in range(del_max + 1)]

    # Connected 0++ spatial-plaquette correlator C_G_conn(d) = C_G_raw(d) - <S_G>^2 via jackknife
    cg_conn, cg_conn_se = [], []
    for d in range(del_max + 1):
        val, se = jackknife_stat(arr, lambda v, dd=d: v[16 + dd] - v[15] * v[15])
        cg_conn.append(val)
        cg_conn_se.append(se)

    # Effective masses gamma_P(t -> t+1) and gamma_G(t -> t+1) via exact periodic cosh inversion
    meff_P = {}
    for t in range(min(4, del_max)):
        val, se = jackknife_stat(arr, lambda v, tt=t: solve_cosh_meff(v[6 + tt], v[6 + tt + 1], tt, L))
        meff_P[f"t{t}"] = {"gamma": val, "se": se}

    meff_G = {}
    for t in range(min(3, del_max)):
        val, se = jackknife_stat(
            arr, lambda v, tt=t: solve_cosh_meff(v[16 + tt] - v[15]*v[15], v[16 + tt + 1] - v[15]*v[15], tt, L)
        )
        meff_G[f"t{t}"] = {"gamma": val, "se": se}

    # Clean canonical Polyakov gap: prefer t1 (1->2, suppresses excited states) if SNR > 2.5 and finite, else t0
    best_p_key = "t1" if (math.isfinite(meff_P["t1"]["gamma"]) and math.isfinite(meff_P["t1"]["se"])
                          and meff_P["t1"]["se"] < 0.35 * max(0.05, meff_P["t1"]["gamma"])
                          and cp_mean[2] > 2.5 * cp_se[2]) else "t0"
    gP = meff_P[best_p_key]["gamma"]
    gP_se = meff_P[best_p_key]["se"]

    # Clean canonical 0++ plaquette gap: prefer t1 if SNR > 2.0, else t0
    best_g_key = "t1" if (math.isfinite(meff_G["t1"]["gamma"]) and math.isfinite(meff_G["t1"]["se"])
                          and meff_G["t1"]["se"] < 0.40 * max(0.05, meff_G["t1"]["gamma"])
                          and cg_conn[2] > 2.0 * cg_conn_se[2]) else "t0"
    gG = meff_G[best_g_key]["gamma"]
    gG_se = meff_G[best_g_key]["se"]

    r_pow = r ** EXP_ALPHA

    out = {
        "group": GROUP_NAMES[gid], "r": r, "L": L, "s": L // r, "b0": b0,
        "plaq": float(arr[:, 0].mean()), "plaq_se": float(arr[:, 0].std(ddof=1) / math.sqrt(n_ch)),
        "absM": float(arr[:, 1].mean()), "absM_se": float(arr[:, 1].std(ddof=1) / math.sqrt(n_ch)),
        "chi_P": chi_P, "chi_P_se": chi_P_se,
        "U4": u4, "U4_se": u4_se,
        "xi_par": xi, "xi_par_se": xi_se,
        "gamma_xi": gamma_xi, "gamma_xi_se": gamma_xi_se,
        "C_P": cp_mean, "C_P_se": cp_se,
        "SG_mean": float(arr[:, 15].mean()),
        "C_G_conn": cg_conn, "C_G_conn_se": cg_conn_se,
        "meff_P": meff_P, "best_P_key": best_p_key,
        "gamma_Poly": gP, "gamma_Poly_se": gP_se,
        "r10_23_gamma_Poly": r_pow * gP if math.isfinite(gP) else float("nan"),
        "r10_23_gamma_Poly_se": r_pow * gP_se if math.isfinite(gP_se) else float("nan"),
        "meff_G": meff_G, "best_G_key": best_g_key,
        "gamma_Plaq": gG, "gamma_Plaq_se": gG_se,
        "r10_23_gamma_Plaq": r_pow * gG if math.isfinite(gG) else float("nan"),
        "r10_23_gamma_Plaq_se": r_pow * gG_se if math.isfinite(gG_se) else float("nan"),
        "O2_A_harm": float(arr[:, 25].mean()), "O2_A_harm_se": float(arr[:, 25].std(ddof=1) / math.sqrt(n_ch)),
        "O2_detp_frac": float(arr[:, 26].mean()), "O2_detp_frac_se": float(arr[:, 26].std(ddof=1) / math.sqrt(n_ch)),
        "adj_or_cos2": float(arr[:, 27].mean()), "adj_or_cos2_se": float(arr[:, 27].std(ddof=1) / math.sqrt(n_ch)),
    }
    if gid == 1 and b0 > 0.0:
        # Exact OpenAI WILSON_COMPACT_TUBE Eq. (5) lower bound: 2^{-2r^2} e^{-24 b r^2} (e^{-b} I_1(b))^{r^2}
        r2 = r * r
        log10_lb = (-2 * r2 * math.log(2.0) - 24.0 * b0 * r2 + r2 * (-b0 + math.log(float(bessel_iv(1, b0))))) / math.log(10.0)
        out["O2_eq5_log10_lb"] = log10_lb
    return out


def run_flip_ensemble(pool, scheme_id, dims, flip_mode, init_mode, b0, alpha, n_ch, n_th, n_m, n_sk, seed):
    L0, L1, L2, L3 = dims
    def worker(ci):
        buf = np.zeros(12, dtype=np.float64)
        LIB_FLIP.run_flip_array_chain(
            scheme_id, L0, L1, L2, L3, flip_mode, init_mode,
            float(b0), float(alpha), n_th, n_m, n_sk,
            ctypes.c_uint64((seed + 1000711 * (ci + 1)) & 0xFFFFFFFFFFFFFFFF),
            buf.ctypes.data_as(c_dbl_p),
        )
        return buf
    arr = np.array(list(pool.map(worker, range(n_ch))))  # (n_ch, 12)
    keys = ["E", "P", "S_alpha", "r200_frac", "r050_cnt", "r100_cnt", "max_chord",
            "re_Be_flip", "min_norm_c", "acc_hb", "acc_rw", "N_flips"]
    out = {
        "scheme": SCHEME_NAMES[scheme_id], "dims": list(dims),
        "flip_mode": flip_mode, "init_mode": init_mode,
        "b0": b0, "alpha": alpha, "n_ch": n_ch,
    }
    for idx, k in enumerate(keys):
        out[k] = float(arr[:, idx].mean())
        out[k + "_se"] = float(arr[:, idx].std(ddof=1) / math.sqrt(n_ch))
    # Also record fraction of chains that ended in the flipped (Re B_e < 0) vs smooth (Re B_e > 0) basin!
    out["frac_chains_flipped"] = float(np.mean(arr[:, 7] < 0.0))
    return out


def main():
    t0 = time.time()
    out_all = {
        "self_tests": {},
        "expA_tube_power": {},
        "expB_flip_array_roughness": {},
    }

    with ThreadPoolExecutor(max_workers=N_WORKERS) as pool:
        # =================================================================================
        # PART 0: 3 MANDATORY EXACT SELF-TESTS (ALL 3 MUST PASS)
        # =================================================================================
        log("=" * 106)
        log("WAVE 27 PART 2 — MANDATORY EXACT SELF-TESTS (3 / 3 MUST PASS)")
        log("=" * 106)

        # ST1: Deterministic exact 2-star algebra + incremental M_c check on 8^4
        st1_buf = np.zeros(8, dtype=np.float64)
        LIB_FLIP.test_wave27_flip_array_exact(st1_buf.ctypes.data_as(c_dbl_p))
        ex_P_s27 = 12.0 * (1.0 - 361.0 / math.sqrt(132400.0))
        ex_S_s27 = 22.26 + 18.0 * ex_P_s27
        re_a = (0.4 + 0.5 + 0.4) / 2.5
        im_a = math.sqrt(1.0 - 0.16) / 2.5
        ex_P_ape = 12.0 * (1.0 - re_a / math.hypot(re_a, im_a))
        ok_st1 = bool(
            abs(st1_buf[0] - 22.26) < 1e-12
            and abs(st1_buf[1] - (-17.0 / 1600.0)) < 1e-12
            and abs(st1_buf[2] - ex_P_s27) < 1e-12
            and abs(st1_buf[3] - ex_S_s27) < 1e-12
            and abs(st1_buf[4] - 34.56) < 1e-12
            and abs(st1_buf[5] - (-0.008)) < 1e-12
            and abs(st1_buf[6] - ex_P_ape) < 1e-12
            and st1_buf[7] < 1e-12
        )
        out_all["self_tests"]["st1_exact_2star_and_incremental"] = {
            "sym27_E": float(st1_buf[0]), "sym27_Me": float(st1_buf[1]),
            "sym27_P": float(st1_buf[2]), "sym27_S18": float(st1_buf[3]),
            "ape2_E": float(st1_buf[4]), "ape2_Me": float(st1_buf[5]),
            "ape2_P": float(st1_buf[6]), "max_incremental_err": float(st1_buf[7]),
            "pass": ok_st1,
        }
        log(f"  [ST1 2-star & inc] sym27(c=0.65): E={st1_buf[0]:.6f}, Me={st1_buf[1]:.6f}, P={st1_buf[2]:.6f}, S18={st1_buf[3]:.6f} | "
            f"ape2(c=0.40): E={st1_buf[4]:.4f}, Me={st1_buf[5]:.4f}, P={st1_buf[6]:.6f}>2 | max_inc_err={st1_buf[7]:.2e} -> {'PASS' if ok_st1 else 'FAIL'}")
        assert ok_st1, f"ST1 failed: {out_all['self_tests']['st1_exact_2star_and_incremental']}"

        # ST2: Exact b_0 = 0 Haar null on 8^4 for ape2(1/4) and sym27
        st2 = {}
        for sid, alp in ((0, 4.0), (1, 18.0)):
            r0 = run_flip_ensemble(pool, sid, (8, 8, 8, 8), 1, 3, 0.0, alp, 12, 5, 20, 1, 270200 + 50 * sid)
            zE = abs(r0["E"] - 24576.0) / max(1e-6, r0["E_se"])
            zP = abs(r0["P"] - 1024.0) / max(1e-6, r0["P_se"])
            ok = (zE < 4.5) and (zP < 4.5) and (r0["acc_hb"] > 0.9999)
            st2[SCHEME_NAMES[sid]] = {"E": r0["E"], "zE": zE, "P": r0["P"], "zP": zP, "acc_hb": r0["acc_hb"], "pass": ok}
            log(f"  [ST2 b0=0 Haar {SCHEME_NAMES[sid]:9s}] E={r0['E']:.1f}(ex 24576, z={zE:.2f}), P={r0['P']:.2f}(ex 1024, z={zP:.2f}), acc={r0['acc_hb']:.4f} -> {'PASS' if ok else 'FAIL'}")
            assert ok, f"ST2 failed for {SCHEME_NAMES[sid]}: {st2[SCHEME_NAMES[sid]]}"
        out_all["self_tests"]["st2_flip_array_b0_haar"] = st2

        # ST3: Exact b_0 = 0 Haar benchmark on r=2, L=8 tube for SU(2), O(2), U(1)
        st3 = {}
        exact_chi = {0: 0.125, 1: 0.125, 2: 0.500}
        for gid in (0, 1, 2):
            rt = run_tube_power(pool, gid, 2, 8, 0.0, 18, 20, 250, 1, 270300 + 100 * gid)
            z_chi = abs(rt["chi_P"] - exact_chi[gid]) / max(1e-6, rt["chi_P_se"])
            z_cp1 = abs(rt["C_P"][1]) / max(1e-6, rt["C_P_se"][1])
            z_cg1 = abs(rt["C_G_conn"][1]) / max(1e-6, rt["C_G_conn_se"][1])
            ok = (abs(rt["plaq"]) < 0.005) and (z_chi < 4.5) and (z_cp1 < 4.5) and (z_cg1 < 4.5)
            if gid == 1:
                z_a2 = abs(rt["O2_A_harm"]) / max(1e-6, rt["O2_A_harm_se"])
                z_dp = abs(rt["O2_detp_frac"] - 0.5) / max(1e-6, rt["O2_detp_frac_se"])
                ok = ok and (z_a2 < 4.5) and (z_dp < 4.5)
            st3[GROUP_NAMES[gid]] = {
                "plaq": rt["plaq"], "chi_P": rt["chi_P"], "z_chi": z_chi,
                "C_P1": rt["C_P"][1], "C_G1": rt["C_G_conn"][1],
                "O2_A": rt["O2_A_harm"], "O2_detp": rt["O2_detp_frac"], "pass": ok,
            }
            log(f"  [ST3 tube b=0 {GROUP_NAMES[gid]:5s}] chi_P={rt['chi_P']:.4f}(z={z_chi:.2f}), CP1={rt['C_P'][1]:+.5f}, "
                f"CG1={rt['C_G_conn'][1]:+.6f}, O2_A={rt['O2_A_harm']:+.5f}, det+={rt['O2_detp_frac']:.4f} -> {'PASS' if ok else 'FAIL'}")
            assert ok, f"ST3 failed for {GROUP_NAMES[gid]}: {st3[GROUP_NAMES[gid]]}"
        out_all["self_tests"]["st3_tube_b0_haar"] = st3
        log(f"ALL 3 / 3 MANDATORY SELF-TESTS PASSED in {time.time() - t0:.1f}s!\n")

        # =================================================================================
        # EXP A: DIRECT TEST OF `WILSON_TUBE_POWER` (alpha < 10/23) & `WILSON_COMPACT_TUBE` Eq. (5)
        # =================================================================================
        log("=" * 106)
        log("EXP A: `WILSON_TUBE_POWER` (r^{10/23} * gamma) & `WILSON_COMPACT_TUBE` Eq. (5) O(2) HARMONIC")
        log("=" * 106)
        t_ea = time.time()
        # (r, s, n_therm, n_meas, n_skip)
        geom_list = [
            (2, 4, 200, 1100, 2),
            (3, 4, 160,  850, 2),
            (4, 2, 150,  850, 2),  # s = 2 aspect check at r = 4!
            (4, 4, 120,  600, 2),
            (5, 4, 100,  420, 2),
            (6, 4,  80,  280, 2),
        ]
        for gid in (0, 1, 2):
            gname = GROUP_NAMES[gid]
            out_all["expA_tube_power"][gname] = {}
            for b0 in (2.10, 2.30):
                bkey = f"{b0:.2f}"
                out_all["expA_tube_power"][gname][bkey] = {}
                for r, s, n_th, n_m, n_sk in geom_list:
                    L = s * r
                    t_pt = time.time()
                    rt = run_tube_power(
                        pool, gid, r, L, b0, 18, n_th, n_m, n_sk,
                        271000 + 5000 * gid + 300 * int(100 * b0) + 17 * r + 3 * s,
                    )
                    gkey = f"r{r}_s{s}"
                    out_all["expA_tube_power"][gname][bkey][gkey] = rt
                    extra = f" | O2:<A>={rt['O2_A_harm']:+.4f}±{rt['O2_A_harm_se']:.4f}(det+={rt['O2_detp_frac']:.3f})" if gid == 1 else ""
                    log(f"  [TubePwr {gname:5s} b={b0:.2f} {r}x{r}x{L}x{L}] ({time.time()-t_pt:.1f}s) "
                        f"U4={rt['U4']:+.3f} chi={rt['chi_P']:.2f} | "
                        f"gP({rt['best_P_key']})={rt['gamma_Poly']:.3f}±{rt['gamma_Poly_se']:.3f} "
                        f"(r^10/23*gP={rt['r10_23_gamma_Poly']:.3f}±{rt['r10_23_gamma_Poly_se']:.3f}) | "
                        f"gG({rt['best_G_key']})={rt['gamma_Plaq']:.3f}±{rt['gamma_Plaq_se']:.3f}{extra}")
        log(f"Exp A finished in {time.time() - t_ea:.1f}s!\n")

        # =================================================================================
        # EXP B: `WILSON_SYM27_FLIP_ARRAY` ROUGHNESS HEAD-TO-HEAD (sym27 a=18 vs ape2(1/4) a=4)
        # =================================================================================
        log("=" * 106)
        log("EXP B: `WILSON_SYM27_FLIP_ARRAY` ROUGHNESS HEAD-TO-HEAD: sym27 (alpha=18) vs Golden ape2(1/4, alpha=4)")
        log("=" * 106)
        t_eb = time.time()

        expB_plan = [
            # (label, dims, b_list, n_ch, n_th, n_m, n_sk)
            ("8x8x8x8_N1",   (8, 8, 8, 8),  [2.3, 4.0, 8.0, 16.0, 64.0], 12, 45, 65, 2),
            ("16x8x8x8_N2", (16, 8, 8, 8),  [2.3, 4.0, 8.0, 16.0],       12, 35, 50, 2),
        ]
        for lat_lbl, dims, b_list, n_ch, n_th, n_m, n_sk in expB_plan:
            out_all["expB_flip_array_roughness"][lat_lbl] = {}
            N_flips = 1 if lat_lbl.endswith("N1") else 2
            for sid, alp in ((1, 18.0), (0, 4.0)):
                sname = SCHEME_NAMES[sid]
                out_all["expB_flip_array_roughness"][lat_lbl][sname] = {}
                for b0 in b_list:
                    bkey = f"{b0:.1f}"
                    t_pt = time.time()
                    # Run 3 ensembles: unflipped thermal control, flip cold-start (U=I), flip Pauli-2star-seed
                    r_ctrl = run_flip_ensemble(pool, sid, dims, 0, 0, b0, alp, n_ch, n_th, n_m, n_sk,
                                               275000 + 2000*sid + 100*N_flips + int(10*b0))
                    r_cold = run_flip_ensemble(pool, sid, dims, 1, 0, b0, alp, n_ch, n_th, n_m, n_sk,
                                               276000 + 2000*sid + 100*N_flips + int(10*b0))
                    r_seed = run_flip_ensemble(pool, sid, dims, 1, 2, b0, alp, n_ch, n_th, n_m, n_sk,
                                               277000 + 2000*sid + 100*N_flips + int(10*b0))
                    rec = {"unflip_ctrl": r_ctrl, "flip_cold": r_cold, "flip_2star": r_seed}

                    # Also run Hot-Start (Haar) at b_0 = 8.0 on 8^4 to see spontaneous basin selection!
                    if lat_lbl == "8x8x8x8_N1" and abs(b0 - 8.0) < 1e-6:
                        r_hot = run_flip_ensemble(pool, sid, dims, 1, 3, b0, alp, n_ch, 60, 65, 2,
                                                  278000 + 2000*sid + int(10*b0))
                        rec["flip_hot"] = r_hot

                    # Compute excess action per flip cell above unflipped thermal control:
                    for tag in ("flip_cold", "flip_2star", "flip_hot"):
                        if tag in rec:
                            rr = rec[tag]
                            rr["dE_per_N"] = (rr["E"] - r_ctrl["E"]) / N_flips
                            rr["dE_per_N_se"] = math.hypot(rr["E_se"], r_ctrl["E_se"]) / N_flips
                            rr["dP_per_N"] = (rr["P"] - r_ctrl["P"]) / N_flips
                            rr["dS_per_N"] = (rr["S_alpha"] - r_ctrl["S_alpha"]) / N_flips
                            rr["dS_per_N_se"] = math.hypot(rr["S_alpha_se"], r_ctrl["S_alpha_se"]) / N_flips
                            rr["d_r050_per_N"] = (rr["r050_cnt"] - r_ctrl["r050_cnt"]) / N_flips
                            rr["d_r100_per_N"] = (rr["r100_cnt"] - r_ctrl["r100_cnt"]) / N_flips

                    out_all["expB_flip_array_roughness"][lat_lbl][sname][bkey] = rec
                    log(f"  [FlipArr {lat_lbl:11s} {sname:9s} a={alp:4.1f} b0={b0:4.1f}] ({time.time()-t_pt:.1f}s) "
                        f"COLD: dS/N={r_cold['dS_per_N']:+6.2f} dE/N={r_cold['dE_per_N']:+6.2f} dP/N={r_cold['dP_per_N']:+5.2f} "
                        f"ReBe={r_cold['re_Be_flip']:+.3f} maxCh={r_cold['max_chord']:.3f} r200={r_cold['r200_frac']:.4f} d_r050/N={r_cold['d_r050_per_N']:+5.1f} | "
                        f"SEED: dS/N={r_seed['dS_per_N']:+6.2f} dE/N={r_seed['dE_per_N']:+6.2f} dP/N={r_seed['dP_per_N']:+5.2f} "
                        f"ReBe={r_seed['re_Be_flip']:+.3f} maxCh={r_seed['max_chord']:.3f} d_r050/N={r_seed['d_r050_per_N']:+5.1f} "
                        f"acc=({r_seed['acc_hb']:.2f},{r_seed['acc_rw']:.2f})")
                    if "flip_hot" in rec:
                        rh = rec["flip_hot"]
                        log(f"      -> HOT-START (b0=8.0, 12 Haar chains): dS/N={rh['dS_per_N']:+6.2f}, dE/N={rh['dE_per_N']:+6.2f}, "
                            f"dP/N={rh['dP_per_N']:+5.2f}, ReBe={rh['re_Be_flip']:+.3f}, frac_flipped={rh['frac_chains_flipped']:.2f}, maxCh={rh['max_chord']:.3f}")
        log(f"Exp B finished in {time.time() - t_eb:.1f}s!\n")

    out_all["total_wall_sec"] = time.time() - t0
    out_path = os.path.join(BASE_DIR, "wave27_tube_power_and_roughness_results.json")
    with open(out_path, "w") as f:
        json.dump(out_all, f, indent=2)
    log(f"Saved full Wave 27 Part 2 results to {out_path} (total wall time: {out_all['total_wall_sec']:.1f}s)")


if __name__ == "__main__":
    main()
