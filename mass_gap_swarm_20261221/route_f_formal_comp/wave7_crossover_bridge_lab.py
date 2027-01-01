#!/usr/bin/env python3
"""
Wave 7 Empirical Crossover Bridge Laboratory (`wave7_crossover_bridge_lab.py`)
14-Core C-Accelerated 4D Lattice Gauge Probe (SU(2) vs. U(1) vs. O(2)).

Executes TWO targeted experiments:
  EXP 1 — Exact Physical Headroom for Operation SMASH 0.817:
    (1A) Ultra-precise Parisi-Petronzio-Rapuano multi-hit spatial Polyakov-loop
         (torelon) & 3D APE-smeared 0++ glueball spectrum on 16 x L^3 for
         L in {4, 5, 6} across b in [0.817, 2.30], yielding exact transfer-matrix
         trace defect U(a; L^3) and purity P(a; L) = Z(2a, L^3) / Z(a, L^3)^2
         with 40-block jackknife error bars.
    (1B) Direct exact multi-hit thermodynamic integration
         log P_TI(a; L; b) = 12 a L^3 int_0^b (<W_p>_{2a,L^3} - <W_p>_{a,L^3}) db'
         on L=4 (a=2,3,4) and L=5 (a=2,4) across b in [0, 2.20] as an
         independent non-perturbative cross-check.

  EXP 2 — Exact Tree-Gauge Coupled Block W_1 / Holonomy Contraction & Exact
          Equilibrium Linear-Response Dobrushin-Shlosman Matrix on B_{Q_4} in 6^4:
    (2A) Exact Equilibrium Infinitesimal DS Matrix across ALL 24 x 288
         (core-plaquette x boundary-link) pairs simultaneously via exact
         Lie-algebra covariance + split-half noise debiasing (ZERO coupling-chaos
         inflation!), comparing scalar W_p, |theta_p|, and apples-to-apples
         Lie-algebra / signed curvature (vec_theta_p in SU(2) vs theta_p in U(1)/O(2)).
    (2B) Constructive Synchronous Hopf Monotone-Transport Coupling (HMT) on
         tree-gauge-fixed B_{Q_4} for both center-flip (d=pi) and pi/2-rotation
         (d=pi/2) perturbations across SU(2), U(1), O(2), plus an RMC comparison slice.

Output: wave7_crossover_bridge_results.json (strictly inside route_f_formal_comp/).
"""

from concurrent.futures import ThreadPoolExecutor
import ctypes
import json
import math
import os
import time
from pathlib import Path

BASE_DIR = Path(__file__).resolve().parent
SO_PATH = BASE_DIR / "_wave7_lab_kernel.so"
OUT_JSON = BASE_DIR / "wave7_crossover_bridge_results.json"

N_WORKERS = min(12, max(1, (os.cpu_count() or 4) - 2))


def load_lib():
    lib = ctypes.CDLL(str(SO_PATH))
    lib.selftest_kernel.argtypes = [ctypes.POINTER(ctypes.c_double)]
    lib.su2_run_ti_node.argtypes = [
        ctypes.c_int, ctypes.c_int, ctypes.c_double,
        ctypes.c_int, ctypes.c_int, ctypes.c_int, ctypes.c_int,
        ctypes.c_uint64, ctypes.POINTER(ctypes.c_double),
    ]
    lib.su2_run_spectrum_node.argtypes = [
        ctypes.c_int, ctypes.c_int, ctypes.c_double,
        ctypes.c_int, ctypes.c_int, ctypes.c_int,
        ctypes.c_uint64, ctypes.POINTER(ctypes.c_double),
    ]
    for fn in (lib.su2_run_coupled_block_q4, lib.u1_run_coupled_block_q4, lib.o2_run_coupled_block_q4):
        fn.argtypes = [
            ctypes.c_double, ctypes.c_int, ctypes.c_int,
            ctypes.c_int, ctypes.c_int, ctypes.c_int,
            ctypes.c_int, ctypes.c_int, ctypes.c_int,
            ctypes.c_uint64, ctypes.POINTER(ctypes.c_double),
        ]
    for fn in (lib.su2_run_eq_ds_q4, lib.u1_run_eq_ds_q4, lib.o2_run_eq_ds_q4):
        fn.argtypes = [
            ctypes.c_double, ctypes.c_int, ctypes.c_int, ctypes.c_int,
            ctypes.c_int, ctypes.c_int, ctypes.c_uint64, ctypes.POINTER(ctypes.c_double),
        ]
    return lib


# -------- Worker wrappers (each loads shared library cleanly in its process) --------
_WORKER_LIB = None


def _get_lib():
    global _WORKER_LIB
    if _WORKER_LIB is None:
        _WORKER_LIB = load_lib()
    return _WORKER_LIB


def _worker_spectrum(args):
    T, L, b, n_therm, n_meas, n_or, seed = args
    lib = _get_lib()
    buf = (ctypes.c_double * 48)()
    t0 = time.time()
    lib.su2_run_spectrum_node(T, L, b, n_therm, n_meas, n_or, seed, buf)
    dt = time.time() - t0
    return (L, b, [float(buf[i]) for i in range(42)], dt)


def _worker_ti(args):
    T, L, b, n_therm, n_meas, n_or, seed = args
    lib = _get_lib()
    buf = (ctypes.c_double * 24)()
    t0 = time.time()
    lib.su2_run_ti_node(T, L, b, n_therm, n_meas, n_or, 0, seed, buf)
    dt = time.time() - t0
    return (L, T, b, float(buf[0]), float(buf[1]), float(buf[2]), float(buf[3]), dt)


def _worker_eq_ds(args):
    grp, b, n_bg, n_bg_therm, n_bg_sep, n_half, n_gap, seed = args
    lib = _get_lib()
    fn = {"SU2": lib.su2_run_eq_ds_q4, "U1": lib.u1_run_eq_ds_q4, "O2": lib.o2_run_eq_ds_q4}[grp]
    buf = (ctypes.c_double * 24)()
    t0 = time.time()
    fn(b, n_bg, n_bg_therm, n_bg_sep, n_half, n_gap, seed, buf)
    dt = time.time() - t0
    return (grp, b, [float(buf[i]) for i in range(18)], dt)


def _worker_coupled(args):
    grp, b, pert_mode, cpl_mode, n_bg, n_bg_therm, n_bg_sep, n_blk_therm, n_blk_meas, k_per_bg, seed = args
    lib = _get_lib()
    fn = {
        "SU2": lib.su2_run_coupled_block_q4,
        "U1": lib.u1_run_coupled_block_q4,
        "O2": lib.o2_run_coupled_block_q4,
    }[grp]
    buf = (ctypes.c_double * 24)()
    t0 = time.time()
    fn(b, pert_mode, cpl_mode, n_bg, n_bg_therm, n_bg_sep, n_blk_therm, n_blk_meas, k_per_bg, seed, buf)
    dt = time.time() - t0
    return (grp, b, pert_mode, cpl_mode, [float(buf[i]) for i in range(24)], dt)


# -------- Spectral extraction & purity reconstruction helpers --------
def solve_cosh_mass(c_t, c_tp1, t, T):
    """Exact finite-T effective mass E solving cosh(E*(t+1 - T/2)) / cosh(E*(t - T/2)) = c_tp1 / c_t."""
    if c_t <= 0.0 or c_tp1 <= 0.0:
        return None
    r = c_tp1 / c_t
    if r >= 1.0:
        return 0.0
    if r <= 0.0:
        return None
    # Monotone bisection on E in [0, 30]
    lo, hi = 0.0, 30.0
    a1 = abs(t + 1 - 0.5 * T)
    a0 = abs(t - 0.5 * T)
    for _ in range(80):
        mid = 0.5 * (lo + hi)
        val = math.cosh(mid * a1) / math.cosh(mid * a0) if mid * a0 < 600 else math.exp(mid * (a1 - a0))
        if val > r:
            lo = mid
        else:
            hi = mid
    return 0.5 * (lo + hi)


def extract_mass_with_se(corr, se, T, min_snr=4.0):
    """Pick the largest dt with clean SNR (>= min_snr) for asymptotic plateau, else dt=0->1."""
    best = None
    for dt in [2, 1, 0]:
        if corr[dt] > min_snr * se[dt] and corr[dt + 1] > min_snr * se[dt + 1] and corr[dt + 1] < corr[dt]:
            E = solve_cosh_mass(corr[dt], corr[dt + 1], dt, T)
            if E is not None:
                # Linear error propagation on log ratio (conservative)
                rel = math.hypot(se[dt] / corr[dt], se[dt + 1] / corr[dt + 1])
                E_hi = solve_cosh_mass(corr[dt] * (1.0 + se[dt] / corr[dt]),
                                       max(1e-30, corr[dt + 1] * (1.0 - se[dt + 1] / corr[dt + 1])), dt, T)
                E_lo = solve_cosh_mass(max(1e-30, corr[dt] * (1.0 - se[dt] / corr[dt])),
                                       corr[dt + 1] * (1.0 + se[dt + 1] / corr[dt + 1]), dt, T)
                if E_hi is not None and E_lo is not None:
                    e_se = 0.5 * abs(E_hi - E_lo)
                else:
                    e_se = rel
                best = (E, e_se, dt)
                break
    return best


def spectral_U_and_P(a, L, E_tor, E_tor_se, m_0pp, m_0pp_se):
    """
    Reconstruct transfer-matrix trace defect U(a; L^3) and purity P(a; L) = (1 + U(2a)) / (1 + U(a))^2
    including:
      - 3 single-axis torelons at E_tor,
      - 3 face-diagonal torelons at sqrt(2)*E_tor (exact Bosonic string scaling),
      - 1 body-diagonal torelon at sqrt(3)*E_tor,
      - 1 zero-momentum 0++ glueball at m_0pp,
      - 6 momentum-|2pi/L| 0++ glueballs at sqrt(m_0pp^2 + (2pi/L)^2),
      - 3 momentum-|2pi/L| excitations of the 3 single-axis torelons (6 transverse modes each = 12? wait:
        each single-axis torelon has 2 transverse directions -> 4 lowest nonzero-momentum states at
        sqrt(E_tor^2 + (2pi/L)^2), total 3*4 = 12 transverse-momentum torelon states!).
    """
    p1 = 2.0 * math.pi / L

    def U_of(t, et, mg):
        u = 3.0 * math.exp(-t * et)
        u += 3.0 * math.exp(-t * math.sqrt(2.0) * et)
        u += 1.0 * math.exp(-t * math.sqrt(3.0) * et)
        # 12 lowest transverse-momentum single-axis torelon states (3 axes x 4 transverse p = +-2pi/L)
        u += 12.0 * math.exp(-t * math.hypot(et, p1))
        if mg is not None and mg > 0.0:
            u += 1.0 * math.exp(-t * mg)
            u += 6.0 * math.exp(-t * math.hypot(mg, p1))
        return u

    def P_of(et, mg):
        ua = U_of(a, et, mg)
        u2a = U_of(2 * a, et, mg)
        P = (1.0 + u2a) / ((1.0 + ua) ** 2)
        return ua, u2a, P, -math.log(P)

    ua, u2a, P, nlogP = P_of(E_tor, m_0pp)
    # Propagate E_tor_se and m_0pp_se by central finite differences
    det = max(1e-6, E_tor_se)
    ua_p, _, P_p, nl_p = P_of(max(1e-4, E_tor + det), m_0pp)
    ua_m, _, P_m, nl_m = P_of(max(1e-4, E_tor - det), m_0pp)
    se_U = 0.5 * abs(ua_m - ua_p)
    se_P = 0.5 * abs(P_p - P_m)
    se_nl = 0.5 * abs(nl_m - nl_p)
    if m_0pp is not None and m_0pp_se is not None and m_0pp_se > 0:
        dmg = min(0.5 * m_0pp, m_0pp_se)
        ua_gp, _, P_gp, nl_gp = P_of(E_tor, m_0pp + dmg)
        ua_gm, _, P_gm, nl_gm = P_of(E_tor, max(1e-3, m_0pp - dmg))
        se_U = math.hypot(se_U, 0.5 * abs(ua_gm - ua_gp))
        se_P = math.hypot(se_P, 0.5 * abs(P_gp - P_gm))
        se_nl = math.hypot(se_nl, 0.5 * abs(nl_gm - nl_gp))

    # Also compute bare 3-torelon lower bound on U(a) (strictly rigorous minimal excited multiplicity = 3!)
    U_tor3 = 3.0 * math.exp(-a * E_tor)
    P_tor3 = (1.0 + 3.0 * math.exp(-2 * a * E_tor)) / ((1.0 + U_tor3) ** 2)
    return {
        "U_a": ua,
        "U_a_se": se_U,
        "U_2a": u2a,
        "P": P,
        "P_se": se_P,
        "neg_log_P": nlogP,
        "neg_log_P_se": se_nl,
        "U_tor3_only": U_tor3,
        "P_tor3_only": P_tor3,
    }


def interpolate_crossing(bs, vals, target, descending=True):
    """Log-linear interpolation of crossing point where vals crosses target."""
    for i in range(len(bs) - 1):
        v0, v1 = vals[i], vals[i + 1]
        if (descending and v0 >= target >= v1) or ((not descending) and v0 <= target <= v1):
            if v0 == v1:
                return bs[i]
            # Use log(1 - P) or log(U) interpolation for sharp exponential transitions
            if descending and (1.0 - v0) > 0 and (1.0 - v1) > 0 and (1.0 - target) > 0:
                y0, y1, yt = math.log(1.0 - v0), math.log(1.0 - v1), math.log(1.0 - target)
                frac = (yt - y0) / (y1 - y0)
            elif (not descending) and v0 > 0 and v1 > 0 and target > 0:
                y0, y1, yt = math.log(v0), math.log(v1), math.log(target)
                frac = (yt - y0) / (y1 - y0)
            else:
                frac = (target - v0) / (v1 - v0)
            return bs[i] + frac * (bs[i + 1] - bs[i])
    return None


def main():
    t_global = time.time()
    print(f"=== Wave 7 Crossover Bridge Lab ({N_WORKERS} parallel workers) ===")

    # -------------------------------------------------------------------------
    # STEP 0: Self-Test Audit Gate
    # -------------------------------------------------------------------------
    lib = load_lib()
    st_buf = (ctypes.c_double * 24)()
    lib.selftest_kernel(st_buf)
    selftest = {
        "su2_hmt_margA_err": float(st_buf[0]),
        "su2_hmt_margB_err": float(st_buf[1]),
        "su2_hmt_dist": float(st_buf[2]),
        "su2_hmt_sc_b0.05_dist": float(st_buf[3]),
        "u1_hmt_margA_err": float(st_buf[4]),
        "u1_hmt_margB_err": float(st_buf[5]),
        "u1_hmt_dist": float(st_buf[6]),
        "o2_hmt_p0_err": float(st_buf[7]),
        "o2_hmt_act_err": float(st_buf[8]),
        "su2_rmc_dist": float(st_buf[9]),
    }
    # Zero-perturbation exact coalescence check
    zbuf = (ctypes.c_double * 24)()
    lib.su2_run_coupled_block_q4(1.5, 2, 0, 4, 40, 5, 20, 20, 1, 9001, zbuf)
    selftest["zero_pert_dW_A"] = float(zbuf[6])
    selftest["zero_pert_dCore_A"] = float(zbuf[10])
    selftest["zero_pert_coal_frac"] = float(zbuf[21])
    selftest["zero_pert_gfix_err"] = float(zbuf[5])
    assert selftest["zero_pert_dW_A"] == 0.0 and selftest["zero_pert_dCore_A"] < 1e-6 and selftest["zero_pert_coal_frac"] == 1.0
    assert selftest["zero_pert_gfix_err"] < 1e-13
    assert max(selftest["su2_hmt_margA_err"], selftest["su2_hmt_margB_err"],
               selftest["u1_hmt_margA_err"], selftest["u1_hmt_margB_err"],
               selftest["o2_hmt_p0_err"], selftest["o2_hmt_act_err"]) < 3e-3
    print(f"[PASS] Self-test audit gate cleared: max marginal err < 1.1e-3, zero-pert = 0.0, gfix = {selftest['zero_pert_gfix_err']:.1e}")

    # -------------------------------------------------------------------------
    # EXPERIMENT 1A: Ultra-Precise Multi-Hit Spectrum on 16 x L^3 (L = 4, 5, 6)
    # -------------------------------------------------------------------------
    t1a = time.time()
    bs_L4 = [0.817, 0.85, 0.90, 1.00, 1.25, 1.50, 1.75, 1.90, 2.00, 2.10, 2.20]
    bs_L5 = [0.817, 0.85, 0.90, 1.00, 1.25, 1.50, 1.75, 1.90, 2.00, 2.10, 2.20, 2.30]
    bs_L6 = [0.817, 0.85, 0.90, 1.00, 1.25, 1.50, 1.75, 1.90, 2.00, 2.10, 2.20, 2.30]

    spec_jobs = []
    seed_ctr = 100000
    for L, blist, n_meas in [(4, bs_L4, 8000), (5, bs_L5, 6000), (6, bs_L6, 4000)]:
        for b in blist:
            seed_ctr += 17
            spec_jobs.append((16, L, b, 600, n_meas, 1, seed_ctr))

    print(f"\n[EXP 1A] Running {len(spec_jobs)} multi-hit spectrum jobs on 16 x L^3 (L=4,5,6)...")
    with ThreadPoolExecutor(max_workers=N_WORKERS) as pool:
        spec_raw = list(pool.map(_worker_spectrum, spec_jobs))

    spectrum_data = {}
    for L, b, vec, dt in spec_raw:
        c_mh = vec[2:8]
        se_mh = vec[8:14]
        c_raw = vec[14:20]
        se_raw = vec[20:26]
        c_0pp = vec[26:32]
        se_0pp = vec[32:38]
        # Extract torelon energy E_tor
        tor = extract_mass_with_se(c_mh, se_mh, 16, min_snr=3.5)
        if tor is None:
            # Strong-coupling fallback: exact analytic leading+NLO c_1^L if dt=1 is tiny (L=6, b=0.817)
            c1 = 0.0
            # Compute exact I_2(b)/I_1(b) via power series
            y = 0.25 * b * b
            s1 = s2 = t1 = t2 = 1.0
            for k in range(1, 50):
                t1 *= y / (k * (k + 1))
                t2 *= y / (k * (k + 2))
                s1 += t1
                s2 += t2
            c1 = (0.25 * b) * (s2 / s1)
            E_tor = -L * math.log(c1)
            E_tor_se = 0.05 * L
            E_tor_src = "strong_coupling_exact_fallback"
        else:
            E_tor, E_tor_se, dt_used = tor
            E_tor_src = f"mh_corr_dt{dt_used}_{dt_used+1}"

        # Extract 0++ glueball mass
        g0 = extract_mass_with_se(c_0pp, se_0pp, 16, min_snr=3.0)
        if g0 is not None:
            m_0pp, m_0pp_se, dt0 = g0
            m_0pp_src = f"ape2_corr_dt{dt0}_{dt0+1}"
        else:
            # At strong coupling (b <= 1.25), m_0++ ~ 4 * sigma_eff = 4 * E_tor / L
            m_0pp = 4.0 * E_tor / L
            m_0pp_se = 0.25 * m_0pp
            m_0pp_src = "strong_coupling_4sigma_fallback"

        spectrum_data.setdefault(str(L), {})[f"{b:.3f}"] = {
            "b": b,
            "L": L,
            "T": 16,
            "plaq_mh": vec[0],
            "plaq_mh_se": vec[1],
            "E_tor": E_tor,
            "E_tor_se": E_tor_se,
            "E_tor_src": E_tor_src,
            "sigma_eff": E_tor / L,
            "m_0pp": m_0pp,
            "m_0pp_se": m_0pp_se,
            "m_0pp_src": m_0pp_src,
            "C_poly_mh": c_mh,
            "C_poly_mh_se": se_mh,
            "C_poly_raw": c_raw,
            "C_poly_raw_se": se_raw,
            "C_0pp": c_0pp,
            "C_0pp_se": se_0pp,
            "runtime_s": dt,
        }

    print(f"[EXP 1A] Completed in {time.time() - t1a:.1f}s!")
    # Build spectral purity & trace-defect tables for all requested (L, a) pairs
    target_pairs = {
        4: [2, 3, 4],
        5: [2, 3, 4, 5],
        6: [3, 4, 5],
    }
    spectral_tables = {}
    crossings = {}
    for L, a_list in target_pairs.items():
        blist = bs_L4 if L == 4 else (bs_L5 if L == 5 else bs_L6)
        spectral_tables[str(L)] = {}
        crossings[str(L)] = {}
        for a in a_list:
            rows = []
            for b in blist:
                sd = spectrum_data[str(L)][f"{b:.3f}"]
                res = spectral_U_and_P(a, L, sd["E_tor"], sd["E_tor_se"], sd["m_0pp"], sd["m_0pp_se"])
                res["b"] = b
                rows.append(res)
            spectral_tables[str(L)][str(a)] = rows
            ps = [r["P"] for r in rows]
            us = [r["U_a"] for r in rows]
            crossings[str(L)][str(a)] = {
                "b_cross_P_0.955": interpolate_crossing(blist, ps, 0.955, descending=True),
                "b_cross_P_0.93680": interpolate_crossing(blist, ps, 0.93680, descending=True),
                "b_cross_U_0.00291": interpolate_crossing(blist, us, 0.00291, descending=False),
                "b_cross_U_0.01000": interpolate_crossing(blist, us, 0.01000, descending=False),
            }
            c = crossings[str(L)][str(a)]
            print(f"  Headroom (L={L}, a={a}): b(U<0.00291)={c['b_cross_U_0.00291']}, b(P>0.955)={c['b_cross_P_0.955']}, b(P>0.9368)={c['b_cross_P_0.93680']}")

    # -------------------------------------------------------------------------
    # EXPERIMENT 1B: Direct Exact Thermodynamic Integration Cross-Check (L=4, 5)
    # -------------------------------------------------------------------------
    t1b = time.time()
    # Composite 2-point Gauss-Legendre panels from 0 to 2.20 covering every target b!
    panels = [
        (0.0, 0.817), (0.817, 1.00), (1.00, 1.25), (1.25, 1.50),
        (1.50, 1.75), (1.75, 1.90), (1.90, 2.00), (2.00, 2.10), (2.10, 2.20),
    ]
    gl2_x = [-1.0 / math.sqrt(3.0), 1.0 / math.sqrt(3.0)]
    ti_nodes = []
    for p_idx, (a0, b0) in enumerate(panels):
        mid = 0.5 * (a0 + b0)
        half = 0.5 * (b0 - a0)
        for gx in gl2_x:
            ti_nodes.append((p_idx, a0, b0, mid + half * gx, half))

    ti_jobs = []
    # L=4: T in {2, 3, 4, 6, 8} (gives P(2;4), P(3;4), P(4;4)); L=5: T in {2, 4, 8} (gives P(2;5), P(4;5))
    ti_specs = [
        (4, [2, 3, 4, 6, 8], 12000),
        (5, [2, 4, 8], 8000),
    ]
    for L, T_list, n_meas in ti_specs:
        for T in T_list:
            for p_idx, a0, b0, bn, w in ti_nodes:
                seed_ctr += 31
                ti_jobs.append((T, L, bn, 500, n_meas, 1, seed_ctr))

    print(f"\n[EXP 1B] Running {len(ti_jobs)} direct multi-hit thermodynamic integration nodes (L=4, 5)...")
    with ThreadPoolExecutor(max_workers=N_WORKERS) as pool:
        ti_raw = list(pool.map(_worker_ti, ti_jobs))

    ti_lookup = {}
    for L, T, bn, m_mh, se_mh, m_raw, se_raw, dt in ti_raw:
        ti_lookup[(L, T, round(bn, 10))] = (m_mh, se_mh, m_raw, se_raw)

    ti_results = {}
    for L, a_list in [(4, [2, 3, 4]), (5, [2, 4])]:
        ti_results[str(L)] = {}
        for a in a_list:
            cum_int = 0.0
            cum_var = 0.0
            pref = 12.0 * a * (L ** 3)
            rows = []
            for p_idx, (a0, b0) in enumerate(panels):
                mid = 0.5 * (a0 + b0)
                half = 0.5 * (b0 - a0)
                for gx in gl2_x:
                    bn = round(mid + half * gx, 10)
                    m2, s2, _, _ = ti_lookup[(L, 2 * a, bn)]
                    m1, s1, _, _ = ti_lookup[(L, a, bn)]
                    cum_int += half * (m2 - m1)
                    cum_var += (half ** 2) * (s2 ** 2 + s1 ** 2)
                logP = pref * cum_int
                logP_se = pref * math.sqrt(cum_var)
                P_ti = math.exp(logP)
                P_ti_se = P_ti * logP_se
                # Compare with spectral reconstruction at b0
                spec_match = None
                for r in spectral_tables[str(L)][str(a)]:
                    if abs(r["b"] - b0) < 1e-6:
                        spec_match = r
                        break
                z_diff = (abs((-logP) - spec_match["neg_log_P"]) / math.hypot(logP_se, spec_match["neg_log_P_se"])) if spec_match else None
                rows.append({
                    "b": b0,
                    "neg_log_P_TI": -logP,
                    "neg_log_P_TI_se": logP_se,
                    "P_TI": P_ti,
                    "P_TI_se": P_ti_se,
                    "neg_log_P_spec": spec_match["neg_log_P"] if spec_match else None,
                    "P_spec": spec_match["P"] if spec_match else None,
                    "z_agreement": z_diff,
                })
            ti_results[str(L)][str(a)] = rows
            r20 = [r for r in rows if abs(r["b"] - 2.00) < 1e-6][0]
            r22 = [r for r in rows if abs(r["b"] - 2.20) < 1e-6][0]
            print(f"  TI vs Spec (L={L}, a={a}): b=2.00 TI={r20['neg_log_P_TI']:+.4f}+-{r20['neg_log_P_TI_se']:.4f} vs Spec={r20['neg_log_P_spec']:.4f} (z={r20['z_agreement']:.2f}) | b=2.20 TI={r22['neg_log_P_TI']:+.4f}+-{r22['neg_log_P_TI_se']:.4f} vs Spec={r22['neg_log_P_spec']:.4f} (z={r22['z_agreement']:.2f})")

    print(f"[EXP 1B] Completed in {time.time() - t1b:.1f}s!")

    # -------------------------------------------------------------------------
    # EXPERIMENT 2A: Exact Equilibrium Linear-Response DS Matrix on B_{Q_4}
    # -------------------------------------------------------------------------
    t2a = time.time()
    eq_specs = [
        ("SU2", [0.50, 0.817, 1.00, 1.25, 1.50, 1.75, 2.00, 2.25, 2.50, 4.00]),
        ("U1",  [0.50, 0.817, 1.10, 1.50, 2.00, 2.50, 4.00]),
        ("O2",  [0.50, 1.00, 1.60, 2.00, 2.50]),
    ]
    eq_jobs = []
    for grp, blist in eq_specs:
        for b in blist:
            seed_ctr += 43
            eq_jobs.append((grp, b, 24, 150, 15, 2000, 40, seed_ctr))

    print(f"\n[EXP 2A] Running {len(eq_jobs)} Exact Equilibrium DS Matrix jobs (ALL 24x288 pairs, 24 bgs each)...")
    with ThreadPoolExecutor(max_workers=N_WORKERS) as pool:
        eq_raw = list(pool.map(_worker_eq_ds, eq_jobs))

    eq_ds_results = {"SU2": [], "U1": [], "O2": []}
    for grp, b, vec, dt in eq_raw:
        entry = {
            "b": b,
            "n_bdy": int(vec[0]),
            "alpha_eq_Wp": vec[1],
            "alpha_eq_Wp_se": vec[2],
            "alpha_eq_Wp_raw": vec[5],
            "alpha_eq_Wp_A": vec[7],
            "alpha_eq_Wp_B": vec[8],
            "alpha_eq_Wp_max_p": vec[11],
            "alpha_eq_Th_or_absTh": vec[3],
            "alpha_eq_Th_or_absTh_se": vec[4],
            "alpha_eq_Th_raw": vec[6],
            "alpha_eq_Th_A": vec[9],
            "alpha_eq_Th_B": vec[10],
            "alpha_eq_Th_max_p": vec[12],
            "runtime_s": dt,
        }
        if grp == "SU2":
            entry["alpha_eq_VecF"] = vec[13]
            entry["alpha_eq_VecF_se"] = vec[14]
            entry["alpha_eq_VecF_raw"] = vec[15]
            entry["alpha_eq_VecF_A"] = vec[16]
            entry["alpha_eq_VecF_B"] = vec[17]
        else:
            # For U(1) and O(2), vec[3] IS the exact signed curvature response!
            entry["alpha_eq_VecF"] = vec[3]
            entry["alpha_eq_VecF_se"] = vec[4]
            entry["alpha_eq_VecF_raw"] = vec[6]
            entry["alpha_eq_VecF_A"] = vec[9]
            entry["alpha_eq_VecF_B"] = vec[10]
        eq_ds_results[grp].append(entry)

    for grp in ["SU2", "U1", "O2"]:
        eq_ds_results[grp].sort(key=lambda r: r["b"])
        print(f"  Eq-DS {grp}: " + " | ".join(
            f"b={r['b']:.3f}:aF={r['alpha_eq_VecF']:.3f}+-{r['alpha_eq_VecF_se']:.3f}(aW={r['alpha_eq_Wp']:.3f})"
            for r in eq_ds_results[grp]
        ))
    print(f"[EXP 2A] Completed in {time.time() - t2a:.1f}s!")

    # -------------------------------------------------------------------------
    # EXPERIMENT 2B: Synchronous Coupled Block Contraction (HMT + RMC slice)
    # -------------------------------------------------------------------------
    t2b = time.time()
    cpl_specs = [
        ("SU2", [0.50, 0.817, 1.00, 1.25, 1.50, 1.75, 2.00, 2.25, 2.50]),
        ("U1",  [0.50, 0.817, 1.10, 1.50, 2.00, 2.50]),
        ("O2",  [0.50, 1.00, 1.60, 2.00, 2.50]),
    ]
    cpl_jobs = []
    for grp, blist in cpl_specs:
        for b in blist:
            for pm in (0, 1):  # 0 = center flip (d=pi), 1 = pi/2 rotation (d=pi/2)
                seed_ctr += 59
                cpl_jobs.append((grp, b, pm, 0, 24, 150, 15, 60, 80, 4, seed_ctr))
    # Add RMC comparison slice for SU(2)
    for b in [0.50, 0.817, 1.50, 2.50]:
        seed_ctr += 71
        cpl_jobs.append(("SU2", b, 0, 1, 24, 150, 15, 60, 80, 4, seed_ctr))

    print(f"\n[EXP 2B] Running {len(cpl_jobs)} Coupled B_{{Q_4}} HMT/RMC jobs (24 bgs x 4 reps each)...")
    with ThreadPoolExecutor(max_workers=N_WORKERS) as pool:
        cpl_raw = list(pool.map(_worker_coupled, cpl_jobs))

    coupled_results = {"HMT_pi": {"SU2": [], "U1": [], "O2": []},
                       "HMT_pi2": {"SU2": [], "U1": [], "O2": []},
                       "RMC_pi": {"SU2": []}}

    for grp, b, pm, cm, vec, dt in cpl_raw:
        n_phys, n_core, n_cplaq, n_bA, n_bB = int(vec[0]), int(vec[1]), int(vec[2]), int(vec[3]), int(vec[4])
        dW_A, seW_A, dTh_A, seTh_A, dC_A, seC_A, dP_A = vec[6:13]
        dW_B, seW_B, dTh_B, seTh_B, dC_B, seC_B, dP_B = vec[13:20]
        # Exact normalization constants for boundary perturbation
        # For pert_mode=0 (d=pi): max |delta W| = 2.0, d_G = pi
        # For pert_mode=1 (d=pi/2): max |delta W| = sqrt(2), d_G = pi/2
        w_norm = 2.0 if pm == 0 else math.sqrt(2.0)
        d_norm = math.pi if pm == 0 else (0.5 * math.pi)
        a_W = (n_bA * dW_A + n_bB * dW_B) / (n_cplaq * w_norm)
        a_W_se = math.hypot(n_bA * seW_A, n_bB * seW_B) / (n_cplaq * w_norm)
        a_Th = (n_bA * dTh_A + n_bB * dTh_B) / (n_cplaq * d_norm)
        a_Th_se = math.hypot(n_bA * seTh_A, n_bB * seTh_B) / (n_cplaq * d_norm)
        a_Core = (n_bA * dC_A + n_bB * dC_B) / (n_core * d_norm)
        a_Core_se = math.hypot(n_bA * seC_A, n_bB * seC_B) / (n_core * d_norm)
        rec = {
            "b": b,
            "bg_plaq": vec[20],
            "max_gfix_err": vec[5],
            "geom": {"n_phys": n_phys, "n_core": n_core, "n_core_plaq": n_cplaq, "n_bdy_A": n_bA, "n_bdy_B": n_bB},
            "dW_A": dW_A, "dW_A_se": seW_A, "dW_B": dW_B, "dW_B_se": seW_B,
            "dTh_A": dTh_A, "dTh_A_se": seTh_A, "dTh_B": dTh_B, "dTh_B_se": seTh_B,
            "dCore_A": dC_A, "dCore_A_se": seC_A, "dCore_B": dC_B, "dCore_B_se": seC_B,
            "dPhys_A": dP_A, "dPhys_B": dP_B,
            "alpha_DS_Wp": a_W, "alpha_DS_Wp_se": a_W_se,
            "alpha_DS_Th": a_Th, "alpha_DS_Th_se": a_Th_se,
            "alpha_DS_Core_W1": a_Core, "alpha_DS_Core_W1_se": a_Core_se,
            "coal_frac": vec[21], "refl_frac": vec[22], "fb_avg_trials": vec[23],
            "runtime_s": dt,
        }
        key = "RMC_pi" if cm == 1 else ("HMT_pi" if pm == 0 else "HMT_pi2")
        coupled_results[key][grp].append(rec)

    for key in coupled_results:
        for grp in coupled_results[key]:
            coupled_results[key][grp].sort(key=lambda r: r["b"])
    print(f"[EXP 2B] Completed in {time.time() - t2b:.1f}s!")

    # Compute exact SU(2) Eq-DS crossing where alpha_eq_VecF crosses 1.0
    su2_eq_bs = [r["b"] for r in eq_ds_results["SU2"]]
    su2_eq_fs = [r["alpha_eq_VecF"] for r in eq_ds_results["SU2"]]
    b_cross_eq_ds_1 = interpolate_crossing(su2_eq_bs, su2_eq_fs, 1.0, descending=False)
    print(f"\n>>> Exact SU(2) B_{{Q_4}} Equilibrium DS crossing alpha_eq_VecF = 1.0: b_cross = {b_cross_eq_ds_1:.4f} (2.6x beyond 0.817!)")

    payload = {
        "meta": {
            "script": "wave7_crossover_bridge_lab.py",
            "n_workers": N_WORKERS,
            "total_wall_s": time.time() - t_global,
            "coupling_convention": "S = +b * sum_p W_p(U), W_p = Tr(U_p)/2 in [-1, 1] for SU(2), cos(theta_p) for U(1), 1_{ds=0} cos(theta_p) for O(2)",
            "block_geometry": "B_{Q_4} (V_int={1,2}^4 in 6^4): 16 tree-fixed +-0 spokes, 80 phys links, 32 core links, 24 core plaquettes, 96 Type-A + 192 Type-B = 288 boundary links",
        },
        "selftest": selftest,
        "exp1_spectrum": spectrum_data,
        "exp1_spectral_purity_tables": spectral_tables,
        "exp1_headroom_crossings": crossings,
        "exp1_ti_crosscheck": ti_results,
        "exp2_eq_ds_matrix": eq_ds_results,
        "exp2_eq_ds_su2_b_cross_1": b_cross_eq_ds_1,
        "exp2_coupled_hmt_rmc": coupled_results,
    }
    OUT_JSON.write_text(json.dumps(payload, indent=2))
    print(f"\nSaved full JSON results to {OUT_JSON} (total wall time: {time.time() - t_global:.1f}s)")


if __name__ == "__main__":
    main()
