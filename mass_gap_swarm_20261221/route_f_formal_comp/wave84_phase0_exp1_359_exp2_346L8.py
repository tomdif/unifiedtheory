#!/usr/bin/env python3
"""
wave84_phase0_exp1_359_exp2_346L8.py
====================================
Wave 84 Part 1 (Route F — Agent 6, 12-Core Lab):
  - Phase 0 (5 / 5 Ironclad Self-Tests):
      ST1: Deterministic exact binomial spectral filter W_n(E; ell) = [4 e^{-ell E}(1 - e^{-ell E})]^n
           + OpenAI #359 Sec. 4 exact reference spectral laws (1, 3(2x-1)^2, gapped cutoff)!
      ST2: `#358` antipodal pair freeze (cut_diff == 0.0, eq <P> invariance) + exact Q_0 = I split-sample test!
      ST3: Exact S_3 thick-cut bridge freeze (ext_diff == 0.0) & equilibrium invariance on Wave 81 k=4 S_3!
      ST4: Exact 3D twisted chair (16*N Petrie hexagons) continuum IR weight (= 8.000000) & 4th-order FD gradient (< 1e-8)!
      ST5: Exact 5x5 SD top-left 4x4 subblock match against Wave 83 S_4 (max_diff < 1e-13)!
  - EXP 1A (`#355 / #359` Binomial Spectral Filter J_n(A; ell) = 4^n sum (-1)^j C(n,j) C_A((n+j)ell)):
      * 4D periodic cubes P^4 (P in {6, 8, 12}) at b in {1.50, 2.00, 2.50, 3.00} for SU(2), U(1), TRUE O(2)!
      * Wrap-free long-time 4D prisms 32x6^3 (b in {1.50, 2.00, 2.50, 3.00}) & 24x8^3 (b in {2.00, 2.50, 3.00})
        giving 100% wrap-free n = 1, 2, 3, 4 at ell = 1, 2 and n = 1, 2 at ell = 4!
  - EXP 1B (`#358` Antipodal Pair Translation Consistency ||Q_t v_F - v_{tau_t F}||_2^2 & `#359` L = I - 2 Q_t^2):
      * Exact split-sample ZERO-BIAS estimator on P^4 (P in {6, 8, 12}) at b in {2.00, 2.50, 3.00}, t = 1!
  - EXP 2 (`#346` k = 2 Conditional Bridge Large-Volume L = 8, ell in {2, 3, 4} at b in {2.50, 3.00}):
      * SU(2) vs U(1) vs TRUE O(2) (exact intra-branch OR on all 3 groups) on Nt = 6*ell x 8^3!

Epistemic Tags:
  - Phase 0 ST1/ST4/ST5: DETERMINISTIC BENCHMARK
  - EXP 1A, EXP 1B, EXP 2: EMPIRICAL DIAGNOSTIC (4D Monte Carlo; ZERO Rayleigh gap lower-bound claims per #218)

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
N_WORKERS = 12
GRP_NAMES = {0: "SU2", 1: "U1", 2: "TRUE_O2"}
OBS_NAMES = ["PlaqSp", "W2x2Sp", "PolySp"]


def load_lib():
    lib = ctypes.CDLL(SO_PATH)
    c_i   = ctypes.c_int
    c_d   = ctypes.c_double
    c_u64 = ctypes.c_uint64
    c_dp  = ctypes.POINTER(ctypes.c_double)

    lib.run_wave84_exp1a_correlator_chain.argtypes = [c_i, c_i, c_i, c_d, c_i, c_i, c_i, c_u64, c_dp, c_dp, c_dp]
    lib.run_wave84_exp1a_correlator_chain.restype  = None

    lib.wave84_test_antipodal_st2.argtypes = [c_i, c_i, c_d, c_u64, c_dp]
    lib.wave84_test_antipodal_st2.restype  = None

    lib.run_wave84_exp1b_antipodal_Qt.argtypes = [c_i, c_i, c_d, c_i, c_i, c_i, c_i, c_i, c_i, c_i, c_u64, c_dp]
    lib.run_wave84_exp1b_antipodal_Qt.restype  = None

    lib.wave84_test_sym3_thick_bridge_st3.argtypes = [c_i, c_i, c_i, c_d, c_d, c_d, c_u64, c_dp]
    lib.wave84_test_sym3_thick_bridge_st3.restype  = None

    lib.wave84_eval_chair3d_energy_grad.argtypes = [c_i, c_i, c_d, c_dp, c_dp]
    lib.wave84_eval_chair3d_energy_grad.restype  = c_d

    lib.wave83_eval_sq2x2_energy_grad.argtypes = [c_i, c_i, c_d, c_dp, c_dp]
    lib.wave83_eval_sq2x2_energy_grad.restype  = c_d

    lib.run_wave83_step12_sd4_allgrp.argtypes = [
        c_i, c_d, c_d, c_d, c_d, c_i, c_i, c_i, c_u64,
        c_dp, c_dp, c_dp, c_dp, c_dp, c_dp,
    ]
    lib.run_wave83_step12_sd4_allgrp.restype = None

    lib.run_wave84_step12_sd5_allgrp.argtypes = [
        c_i, c_d, c_d, c_d, c_d, c_i, c_i, c_i, c_u64,
        c_dp, c_dp, c_dp, c_dp, c_dp, c_dp,
    ]
    lib.run_wave84_step12_sd5_allgrp.restype = None

    lib.run_wave83_exp1a_bridge_k2.argtypes = [
        c_i, c_i, c_i, c_i, c_d, c_i, c_i, c_i, c_i, c_i, c_i, c_u64, c_dp
    ]
    lib.run_wave83_exp1a_bridge_k2.restype = None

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


def load_or_init_json():
    if os.path.exists(OUT_JSON):
        with open(OUT_JSON) as f:
            return json.load(f)
    return {
        "meta": {
            "wave": 84,
            "kernel": "_wave84_kernel.so",
            "compile_flags": "-O3 -march=native -shared -fPIC -Wall -Wextra -Werror",
            "compiler_warnings": 0,
            "n_workers": N_WORKERS,
            "epistemic_note": (
                "Phase 0 ST1/ST4/ST5 are DETERMINISTIC BENCHMARKS; "
                "EXP 1A/1B, EXP 2, EXP 3, EXP 4 are EMPIRICAL DIAGNOSTICS (4D MC). "
                "ZERO Rayleigh gap lower-bound claims per OpenAI #218."
            ),
        }
    }


def jk_mean_se(full_val, loo_vals):
    arr = np.asarray(loo_vals, dtype=np.float64)
    n = len(arr)
    mean_loo = float(np.mean(arr))
    se = float(math.sqrt(max(0.0, (n - 1.0) / n * float(np.sum((arr - mean_loo) ** 2)))))
    return float(full_val), se


# ==================== WORKER FUNCTIONS ====================
def _w_exp1a_chain(args):
    Nt, Ls, grp, beta, n_therm, n_meas, n_skip, seed = args
    lib = load_lib()
    max_s = Nt // 2
    c_out = np.zeros(3 * (max_s + 1), dtype=np.float64)
    m_out = np.zeros(3, dtype=np.float64)
    p_out = ctypes.c_double(0.0)
    lib.run_wave84_exp1a_correlator_chain(
        int(Nt), int(Ls), int(grp), float(beta),
        int(n_therm), int(n_meas), int(n_skip), int(seed),
        c_out.ctypes.data_as(ctypes.POINTER(ctypes.c_double)),
        m_out.ctypes.data_as(ctypes.POINTER(ctypes.c_double)),
        ctypes.byref(p_out),
    )
    return c_out.reshape(3, max_s + 1), m_out, float(p_out.value)


def _w_exp1b_chain(args):
    P, grp, beta, t_shift, n_therm, n_bg, n_bg_skip, M_out, M_in, n_br_sw, seed = args
    lib = load_lib()
    out = np.zeros(34, dtype=np.float64)
    lib.run_wave84_exp1b_antipodal_Qt(
        int(P), int(grp), float(beta), int(t_shift),
        int(n_therm), int(n_bg), int(n_bg_skip), int(M_out), int(M_in), int(n_br_sw), int(seed),
        out.ctypes.data_as(ctypes.POINTER(ctypes.c_double)),
    )
    return out


def _w_exp2_bridge(args):
    Nt, Ls, ell, grp, beta, n_therm, n_bg, n_bg_skip, n_in_therm, n_in_meas, n_in_skip, seed = args
    lib = load_lib()
    out = np.zeros(10, dtype=np.float64)
    lib.run_wave83_exp1a_bridge_k2(
        int(Nt), int(Ls), int(ell), int(grp), float(beta),
        int(n_therm), int(n_bg), int(n_bg_skip), int(n_in_therm), int(n_in_meas), int(n_in_skip),
        int(seed), out.ctypes.data_as(ctypes.POINTER(ctypes.c_double)),
    )
    return out


# ==================== PHASE 0: 5 / 5 IRONCLAD SELF-TESTS ====================
def run_phase0(pool):
    t0 = time.time()
    lib = load_lib()
    p0 = {}

    # ST1: Deterministic exact binomial spectral filter W_n(E; ell) + #359 Sec. 4 reference laws
    max_alg_err = 0.0
    max_law_err = 0.0
    for ell in (1, 2, 4):
        M_peak = math.log(2.0) / ell
        for E in (0.05, M_peak, 0.5, 1.0, 2.0):
            x = math.exp(-ell * E)
            for n in (1, 2, 3, 4):
                lhs = (4.0 ** n) * sum(((-1.0) ** j) * math.comb(n, j) * math.exp(-(n + j) * ell * E) for j in range(n + 1))
                rhs = (4.0 * x * (1.0 - x)) ** n
                rhs2 = (1.0 - (2.0 * x - 1.0) ** 2) ** n
                max_alg_err = max(max_alg_err, abs(lhs - rhs), abs(lhs - rhs2))
                if abs(E - M_peak) < 1e-12:
                    max_alg_err = max(max_alg_err, abs(lhs - 1.0))
    # #359 Sec. 4 exact reference spectral moments (verified with EXACT rational arithmetic Fraction + float64!):
    # Law 1: f_1(x) = 1 -> moments mu_k = 1/(k+1) -> J_n = 4^n (n!)^2 / (2n+1)!
    # Law 2: f_2(x) = 3(2x-1)^2 -> moments mu_k = 3*(4/(k+3) - 4/(k+2) + 1/(k+1)) -> J_n = 3/(2n+3) * 4^n (n!)^2/(2n+1)!
    from fractions import Fraction
    ref_laws = {}
    exact_rat_ok = True
    for n in (1, 2, 3, 4):
        j1_rat = Fraction(4 ** n, 1) * sum(Fraction((-1) ** j * math.comb(n, j), n + j + 1) for j in range(n + 1))
        j1_ex_rat = Fraction((4 ** n) * (math.factorial(n) ** 2), math.factorial(2 * n + 1))
        def mu2_rat(k):
            return Fraction(3, 1) * (Fraction(4, k + 3) - Fraction(4, k + 2) + Fraction(1, k + 1))
        j2_rat = Fraction(4 ** n, 1) * sum(Fraction((-1) ** j * math.comb(n, j), 1) * mu2_rat(n + j) for j in range(n + 1))
        j2_ex_rat = Fraction(3, 2 * n + 3) * j1_ex_rat
        exact_rat_ok = exact_rat_ok and (j1_rat == j1_ex_rat) and (j2_rat == j2_ex_rat)
        j1_ex = float(j1_ex_rat)
        j2_ex = float(j2_ex_rat)
        j1_sum = (4.0 ** n) * sum(((-1.0) ** j) * math.comb(n, j) / (n + j + 1.0) for j in range(n + 1))
        j2_sum = (4.0 ** n) * sum(((-1.0) ** j) * math.comb(n, j) * float(mu2_rat(n + j)) for j in range(n + 1))
        max_law_err = max(max_law_err, abs(j1_sum - j1_ex), abs(j2_sum - j2_ex))
        ref_laws[f"n={n}"] = {
            "flat_f1": j1_ex, "flat_f1_exact": str(j1_ex_rat),
            "vanish_half_f2": j2_ex, "vanish_half_f2_exact": str(j2_ex_rat),
            "sqrt_n_f1": math.sqrt(n) * j1_ex,
        }
    # Float64 alternating sum amplification is 8^4 = 4096 * eps_mach ~ 9e-13; exact Fraction checks 0 error!
    st1_pass = exact_rat_ok and (max_alg_err < 1e-11) and (max_law_err < 1e-11)
    p0["ST1_355_359_EXACT_BINOMIAL_FILTER_DETERMINISTIC"] = {
        "epistemic_tag": "DETERMINISTIC BENCHMARK",
        "exact_rational_match": exact_rat_ok,
        "max_alg_err_f64": max_alg_err,
        "max_law_err_f64": max_law_err,
        "sqrt_pi_over_2": math.sqrt(math.pi) / 2.0,
        "ref_laws": ref_laws,
        "PASS": st1_pass,
    }
    print(f"[Phase 0 ST1] binomial_err={max_alg_err:.2e}, law_err={max_law_err:.2e} -> {'PASS' if st1_pass else 'FAIL'}", flush=True)

    # ST2: Antipodal pair freeze (cut_diff == 0.0) & exact Q_0 = I identity
    st2_grps = {}
    st2_pass = True
    for grp in (0, 1, 2):
        out = np.zeros(4, dtype=np.float64)
        lib.wave84_test_antipodal_st2(6, grp, 2.0, 84001 + grp, out.ctypes.data_as(ctypes.POINTER(ctypes.c_double)))
        ok = (out[0] == 0.0) and (out[1] > 0.1) and (abs(out[2] - out[3]) < 0.02)
        st2_pass = st2_pass and ok
        st2_grps[GRP_NAMES[grp]] = {
            "cut_diff": float(out[0]), "int_diff": float(out[1]),
            "P_eq": float(out[2]), "P_br": float(out[3]), "PASS": ok,
        }
    # Test t_shift = 0 exact Q_0 = I identity on P=6, b=2.50, SU(2) (checks BOTH PolySp high-SNR & PlaqSp!)
    args_q0 = [(6, 0, 2.50, 0, 35, 16, 4, 5, 5, 16, 84100 + c) for c in range(N_WORKERS)]
    res_q0 = np.array(list(pool.map(_w_exp1b_chain, args_q0)))
    ana_q0 = analyze_antipodal_chains(res_q0)
    ps_q0 = ana_q0["PolySp"]
    pl_q0 = ana_q0["PlaqSp"]
    z_ps_d = abs(ps_q0["delta_trans"][0]) / max(1e-12, ps_q0["delta_trans"][1])
    z_ps_r = abs(ps_q0["rho_pair"][0] - 1.0) / max(1e-12, ps_q0["rho_pair"][1])
    z_pl_d = abs(pl_q0["delta_trans"][0]) / max(1e-12, pl_q0["delta_trans"][1])
    q0_ok = (abs(ps_q0["delta_trans"][0]) < 0.08) and (z_ps_d < 3.5) and (abs(ps_q0["rho_pair"][0] - 1.0) < 0.08) and (z_pl_d < 3.5)
    st2_pass = st2_pass and q0_ok
    p0["ST2_358_ANTIPODAL_FREEZE_AND_Q0_IDENTITY"] = {
        "epistemic_tag": "EMPIRICAL + EXACT FREEZE CHECK",
        "groups": st2_grps,
        "Q0_identity_PolySp": {
            "delta_Q0": ps_q0["delta_trans"][0], "se": ps_q0["delta_trans"][1], "z_from_0": round(z_ps_d, 2),
            "rho_Q0": ps_q0["rho_pair"][0], "rho_se": ps_q0["rho_pair"][1], "z_from_1": round(z_ps_r, 2),
        },
        "Q0_identity_PlaqSp": {
            "delta_Q0": pl_q0["delta_trans"][0], "se": pl_q0["delta_trans"][1], "z_from_0": round(z_pl_d, 2),
            "rho_Q0": pl_q0["rho_pair"][0], "rho_se": pl_q0["rho_pair"][1],
        },
        "PASS": st2_pass,
    }
    print(f"[Phase 0 ST2] cut_diff=0.0 all 3 grps, Q0 PolySp delta={ps_q0['delta_trans'][0]:+.4f}({ps_q0['delta_trans'][1]:.4f}) "
          f"rho={ps_q0['rho_pair'][0]:.4f}({ps_q0['rho_pair'][1]:.4f}), PlaqSp delta={pl_q0['delta_trans'][0]:+.4f}({pl_q0['delta_trans'][1]:.4f}) "
          f"-> {'PASS' if st2_pass else 'FAIL'}", flush=True)

    # ST3: Exact S_3 thick-cut bridge freeze & eq invariance (Wave 81 k=4 S_3 & Wilson limit)
    st3_cases = {}
    st3_pass = True
    for name, c3 in [("W81_k4_S3", (1.050834, 0.077737, 0.232383)), ("Wilson_limit", (2.0, 0.0, 0.0))]:
        out = np.zeros(4, dtype=np.float64)
        lib.wave84_test_sym3_thick_bridge_st3(
            12, 4, 0, c3[0], c3[1], c3[2], 84200 + len(name),
            out.ctypes.data_as(ctypes.POINTER(ctypes.c_double)),
        )
        ok = (out[0] == 0.0) and (out[1] > 0.1) and (abs(out[2] - out[3]) < 0.015)
        st3_pass = st3_pass and ok
        st3_cases[name] = {
            "ext_diff": float(out[0]), "int_diff": float(out[1]),
            "P_eq": float(out[2]), "P_br": float(out[3]), "PASS": ok,
        }
    p0["ST3_SYM3_THICK_CUT_BRIDGE_FREEZE_AND_EQ"] = {
        "epistemic_tag": "EXACT FREEZE + EQ CHECK",
        "cases": st3_cases,
        "PASS": st3_pass,
    }
    print(f"[Phase 0 ST3] S_3 thick-cut ext_diff=0.0, W81_k4 P_eq={st3_cases['W81_k4_S3']['P_eq']:.5f} vs P_br={st3_cases['W81_k4_S3']['P_br']:.5f} -> {'PASS' if st3_pass else 'FAIL'}", flush=True)

    # ST4: Exact 3D-chair plane-wave continuum IR weight (= 8.000000) & 4th-order FD gradient (< 1e-8)
    L_pw = 8
    N_pw = L_pw ** 4
    E_pw = 4 * N_pw
    eps = 1e-4
    pw_res = {}
    st4_pass = True
    for mode in (1, 2):
        U_pw = np.zeros((E_pw, 4), dtype=np.float64)
        U_pw[:, 0] = 1.0
        for t in range(L_pw):
            for x in range(L_pw):
                for y in range(L_pw):
                    for z in range(L_pw):
                        s = ((t * L_pw + x) * L_pw + y) * L_pw + z
                        if mode == 1:
                            a0 = eps * math.sin(2.0 * math.pi * x / L_pw)
                        else:
                            a0 = eps * (math.sin(2.0 * math.pi * x / L_pw) + 0.7 * math.cos(2.0 * math.pi * y / L_pw))
                        U_pw[4 * s + 0, 0] = math.cos(a0)
                        U_pw[4 * s + 0, 1] = math.sin(a0)
        E_chair = lib.wave84_eval_chair3d_energy_grad(
            L_pw, 1, 1.0, U_pw.ctypes.data_as(ctypes.POINTER(ctypes.c_double)), None
        )
        # Exact 1x1 energy on the same U(1) plane wave
        # mode 1: each site has 1 plaq in (0,1) with phi = a0(x+1) - a0(x)
        E_1x1 = 0.0
        for x in range(L_pw):
            for y in range(L_pw):
                if mode == 1:
                    f01 = eps * (math.sin(2.0 * math.pi * ((x + 1) % L_pw) / L_pw) - math.sin(2.0 * math.pi * x / L_pw))
                    f02 = 0.0
                else:
                    f01 = eps * (math.sin(2.0 * math.pi * ((x + 1) % L_pw) / L_pw) - math.sin(2.0 * math.pi * x / L_pw))
                    f02 = eps * 0.7 * (math.cos(2.0 * math.pi * ((y + 1) % L_pw) / L_pw) - math.cos(2.0 * math.pi * y / L_pw))
                E_1x1 += (L_pw * L_pw) * ((1.0 - math.cos(f01)) + (1.0 - math.cos(f02)))
        ratio = E_chair / E_1x1
        err = abs(ratio - 8.0)
        ok = err < 1e-6
        st4_pass = st4_pass and ok
        pw_res[f"mode{mode}"] = {"E_chair": E_chair, "E_1x1": E_1x1, "ratio": ratio, "err_from_8": err, "PASS": ok}

    # 4th-order central FD gradient check on hot 4^4 SU(2) and U(1)
    rng_np = np.random.default_rng(84004)
    fd_res = {}
    for grp in (0, 1):
        L_fd = 4
        E_fd = 4 * (L_fd ** 4)
        dG = 3 if grp == 0 else 1
        U_fd = np.zeros((E_fd, 4), dtype=np.float64)
        if grp == 0:
            q = rng_np.normal(size=(E_fd, 4))
            q /= np.linalg.norm(q, axis=1, keepdims=True)
            U_fd = q
        else:
            th = rng_np.uniform(-math.pi, math.pi, size=E_fd)
            U_fd[:, 0] = np.cos(th)
            U_fd[:, 1] = np.sin(th)
        g_ana = np.zeros(E_fd * dG, dtype=np.float64)
        lib.wave84_eval_chair3d_energy_grad(
            L_fd, grp, 1.0,
            U_fd.ctypes.data_as(ctypes.POINTER(ctypes.c_double)),
            g_ana.ctypes.data_as(ctypes.POINTER(ctypes.c_double)),
        )
        max_err = 0.0
        h = 1e-3
        def exp_left(u_row, dv, g_id):
            if g_id == 0:
                ang = math.sqrt(dv[0]**2 + dv[1]**2 + dv[2]**2)
                if ang < 1e-14:
                    q0 = np.array([1.0, dv[0], dv[1], dv[2]])
                else:
                    s = math.sin(ang) / ang
                    q0 = np.array([math.cos(ang), dv[0]*s, dv[1]*s, dv[2]*s])
                a, b, c, d = q0
                w, x, y, z = u_row
                out = np.array([
                    a*w - b*x - c*y - d*z,
                    a*x + b*w + c*z - d*y,
                    a*y - b*z + c*w + d*x,
                    a*z + b*y - c*x + d*w,
                ])
                return out / np.linalg.norm(out)
            else:
                a = math.cos(dv[0]); b = math.sin(dv[0])
                w, x = u_row[0], u_row[1]
                out = np.array([a*w - b*x, a*x + b*w, 0.0, 0.0])
                n = math.hypot(out[0], out[1])
                return out / n

        for idx_test in rng_np.choice(E_fd * dG, size=24, replace=False):
            e = int(idx_test // dG)
            a = int(idx_test % dG)
            Es = []
            for mult in (-2.0, -1.0, 1.0, 2.0):
                Ut = U_fd.copy()
                dv = [0.0, 0.0, 0.0]
                dv[a] = mult * h
                Ut[e] = exp_left(U_fd[e], dv, grp)
                Es.append(lib.wave84_eval_chair3d_energy_grad(
                    L_fd, grp, 1.0, Ut.ctypes.data_as(ctypes.POINTER(ctypes.c_double)), None
                ))
            g_fd = (Es[0] - 8.0 * Es[1] + 8.0 * Es[2] - Es[3]) / (12.0 * h)
            max_err = max(max_err, abs(g_fd - g_ana[idx_test]))
        ok = max_err < 1e-8
        st4_pass = st4_pass and ok
        fd_res[GRP_NAMES[grp]] = {"max_abs_err": float(max_err), "PASS": ok}

    p0["ST4_CHAIR3D_IR_WEIGHT8_AND_FD_GRAD"] = {
        "epistemic_tag": "DETERMINISTIC BENCHMARK",
        "plane_wave": pw_res,
        "fd_grad_4th_order": fd_res,
        "PASS": st4_pass,
    }
    print(f"[Phase 0 ST4] PW ratio={pw_res['mode1']['ratio']:.8f}/{pw_res['mode2']['ratio']:.8f}, FD err SU2={fd_res['SU2']['max_abs_err']:.2e}, U1={fd_res['U1']['max_abs_err']:.2e} -> {'PASS' if st4_pass else 'FAIL'}", flush=True)

    # ST5: Exact 5x5 SD top-left 4x4 match against Wave 83 S_4 on identical seed!
    G1_4 = np.zeros(16); v1_4 = np.zeros(4); lp1_4 = np.zeros(4)
    G2_4 = np.zeros(16); v2_4 = np.zeros(4); lp2_4 = np.zeros(4)
    lib.run_wave83_step12_sd4_allgrp(
        0, 8.0, 160.0, 160.0, 0.05, 4, 2, 1, 84555,
        G1_4.ctypes.data_as(ctypes.POINTER(ctypes.c_double)),
        v1_4.ctypes.data_as(ctypes.POINTER(ctypes.c_double)),
        lp1_4.ctypes.data_as(ctypes.POINTER(ctypes.c_double)),
        G2_4.ctypes.data_as(ctypes.POINTER(ctypes.c_double)),
        v2_4.ctypes.data_as(ctypes.POINTER(ctypes.c_double)),
        lp2_4.ctypes.data_as(ctypes.POINTER(ctypes.c_double)),
    )
    G1_5 = np.zeros(25); v1_5 = np.zeros(5); lp1_5 = np.zeros(5)
    G2_5 = np.zeros(25); v2_5 = np.zeros(5); lp2_5 = np.zeros(5)
    lib.run_wave84_step12_sd5_allgrp(
        0, 8.0, 160.0, 160.0, 0.05, 4, 2, 1, 84555,
        G1_5.ctypes.data_as(ctypes.POINTER(ctypes.c_double)),
        v1_5.ctypes.data_as(ctypes.POINTER(ctypes.c_double)),
        lp1_5.ctypes.data_as(ctypes.POINTER(ctypes.c_double)),
        G2_5.ctypes.data_as(ctypes.POINTER(ctypes.c_double)),
        v2_5.ctypes.data_as(ctypes.POINTER(ctypes.c_double)),
        lp2_5.ctypes.data_as(ctypes.POINTER(ctypes.c_double)),
    )
    dG1 = float(np.max(np.abs(G1_5.reshape(5, 5)[:4, :4] - G1_4.reshape(4, 4))))
    dG2 = float(np.max(np.abs(G2_5.reshape(5, 5)[:4, :4] - G2_4.reshape(4, 4))))
    dv1 = float(np.max(np.abs(v1_5[:4] - v1_4)))
    dv2 = float(np.max(np.abs(v2_5[:4] - v2_4)))
    dlp = float(max(np.max(np.abs(lp1_5[:4] - lp1_4)), np.max(np.abs(lp2_5[:4] - lp2_4))))
    max_sd_diff = max(dG1, dG2, dv1, dv2, dlp)
    st5_pass = max_sd_diff < 1e-13
    p0["ST5_SD5_TOP4X4_EXACT_MATCH_SD4"] = {
        "epistemic_tag": "DETERMINISTIC BENCHMARK",
        "max_diff_G1": dG1, "max_diff_G2": dG2, "max_diff_v1": dv1, "max_diff_v2": dv2, "max_diff_lp": dlp,
        "PASS": st5_pass,
    }
    print(f"[Phase 0 ST5] SD5 top-4x4 vs SD4 max_diff={max_sd_diff:.2e} -> {'PASS' if st5_pass else 'FAIL'}", flush=True)

    all_pass = bool(st1_pass and st2_pass and st3_pass and st4_pass and st5_pass)
    p0["ALL_PASS"] = all_pass
    p0["elapsed_s"] = round(time.time() - t0, 2)
    print(f"=== PHASE 0 COMPLETE: ALL_PASS = {all_pass} ({p0['elapsed_s']} s) ===", flush=True)
    if not all_pass:
        raise RuntimeError("Phase 0 failed! Aborting.")
    return p0


# ==================== EXP 1A: `#355 / #359` BINOMIAL SPECTRAL FILTER J_n(A; ell) ====================
def analyze_correlator_chains(Nt, c_chains, m_chains):
    """Exact parallel-axis pooled correlator + leave-one-chain-out jackknife for c(s), m_eff, and J_n(A; ell)/C(0)!"""
    # c_chains: shape (C, 3, max_s + 1), m_chains: shape (C, 3)
    C_num = c_chains.shape[0]
    max_s = Nt // 2

    def pool_corr(c_sub, m_sub):
        m_bar = np.mean(m_sub, axis=0)  # (3,)
        shift = np.mean((m_sub - m_bar[None, :]) ** 2, axis=0)  # (3,)
        return np.mean(c_sub, axis=0) + shift[:, None]  # (3, max_s + 1)

    C_full = pool_corr(c_chains, m_chains)
    C_loos = [pool_corr(np.delete(c_chains, i, axis=0), np.delete(m_chains, i, axis=0)) for i in range(C_num)]

    def eval_jn_norm(C_arr, obs_k, ell, n):
        c0 = C_arr[obs_k, 0]
        if c0 <= 1e-30:
            return 0.0
        val = 0.0
        for j in range(n + 1):
            lag = (n + j) * ell
            r = lag % Nt
            idx = r if r <= max_s else (Nt - r)
            val += ((-1.0) ** j) * math.comb(n, j) * C_arr[obs_k, idx]
        return (4.0 ** n) * val / c0

    out = {}
    for k, oname in enumerate(OBS_NAMES):
        c0_full, c0_se = jk_mean_se(C_full[k, 0], [cl[k, 0] for cl in C_loos])
        norm_corr = {}
        for s in range(0, min(max_s, 12) + 1):
            v, se = jk_mean_se(
                C_full[k, s] / max(1e-30, C_full[k, 0]),
                [cl[k, s] / max(1e-30, cl[k, 0]) for cl in C_loos],
            )
            norm_corr[str(s)] = [round(v, 6), round(se, 6)]
        # Effective mass at s = 0->1 and s = 1->2
        meff = {}
        for s in (0, 1, 2):
            if s + 1 <= max_s and C_full[k, s] > 0 and C_full[k, s + 1] > 0:
                m_f = math.log(C_full[k, s] / C_full[k, s + 1])
                loos_m = [
                    math.log(cl[k, s] / cl[k, s + 1]) if (cl[k, s] > 0 and cl[k, s + 1] > 0) else m_f
                    for cl in C_loos
                ]
                mv, mse = jk_mean_se(m_f, loos_m)
                meff[f"{s}_{s+1}"] = [round(mv, 5), round(mse, 5)]
        # Exact binomial filter J_n(A; ell) / C_A(0) for ell in {1, 2, 4} and n in {1, 2, 3, 4}
        jn_dict = {}
        for ell in (1, 2, 4):
            ell_entry = {}
            for n in (1, 2, 3, 4):
                wrap_free = (2 * n * ell <= max_s)
                if 2 * n * ell > Nt and Nt < 24:
                    continue
                v_f = eval_jn_norm(C_full, k, ell, n)
                loos_v = [eval_jn_norm(cl, k, ell, n) for cl in C_loos]
                jv, jse = jk_mean_se(v_f, loos_v)
                ell_entry[f"n={n}"] = {
                    "jn": round(jv, 6), "se": round(jse, 6), "wrap_free": bool(wrap_free),
                    "M_peak": round(math.log(2.0) / ell, 5),
                }
            if ell_entry:
                jn_dict[f"ell={ell}"] = ell_entry
        out[oname] = {
            "C0": [c0_full, c0_se],
            "c_norm": norm_corr,
            "m_eff": meff,
            "J_n_norm": jn_dict,
        }
    return out


def run_exp1a(pool):
    t0 = time.time()
    print("\n=== EXP 1A: `#355 / #359` BINOMIAL SPECTRAL FILTER J_n(A; ell) (CUBES P=6,8,12 & WRAP-FREE PRISMS 32x6^3, 24x8^3) ===", flush=True)
    # Schedule: (label, Nt, Ls, betas, n_therm, n_meas, n_skip)
    configs = [
        ("cube_P6",   6,  6, [1.50, 2.00, 2.50, 3.00], 60, 700, 3),
        ("cube_P8",   8,  8, [1.50, 2.00, 2.50, 3.00], 50, 380, 3),
        ("cube_P12", 12, 12, [1.50, 2.00, 2.50, 3.00], 40, 140, 3),
        ("prism_32x6", 32, 6, [1.50, 2.00, 2.50, 3.00], 50, 300, 3),
        ("prism_24x8", 24, 8, [2.00, 2.50, 3.00],       45, 160, 3),
    ]
    res = {"epistemic_tag": "EMPIRICAL DIAGNOSTIC", "lattices": {}}
    seed_base = 841000
    for lbl, Nt, Ls, betas, n_th, n_m, n_sk in configs:
        lat_d = {"Nt": Nt, "Ls": Ls, "points": {}}
        for b in betas:
            for grp in (0, 1, 2):
                seed_base += 100
                args = [(Nt, Ls, grp, b, n_th, n_m, n_sk, seed_base + c) for c in range(N_WORKERS)]
                outs = list(pool.map(_w_exp1a_chain, args))
                c_ch = np.array([o[0] for o in outs])
                m_ch = np.array([o[1] for o in outs])
                p_ch = np.array([o[2] for o in outs])
                ana = analyze_correlator_chains(Nt, c_ch, m_ch)
                ana["mean_P"] = [round(float(np.mean(p_ch)), 6), round(float(np.std(p_ch, ddof=1) / math.sqrt(N_WORKERS)), 6)]
                key = f"{GRP_NAMES[grp]}_b{b:.2f}"
                lat_d["points"][key] = ana
                # Print concise highlight (PolySp ell=2 n=1,2 and ell=1 n=1,2)
                ps = ana["PolySp"]
                pl = ana["PlaqSp"]
                j1_e1 = ps["J_n_norm"].get("ell=1", {}).get("n=1", {}).get("jn", float("nan"))
                j2_e1 = ps["J_n_norm"].get("ell=1", {}).get("n=2", {}).get("jn", float("nan"))
                j1_e2 = ps["J_n_norm"].get("ell=2", {}).get("n=1", {}).get("jn", float("nan"))
                j2_e2 = ps["J_n_norm"].get("ell=2", {}).get("n=2", {}).get("jn", float("nan"))
                m01_ps = ps["m_eff"].get("0_1", [float("nan")])[0]
                m01_pl = pl["m_eff"].get("0_1", [float("nan")])[0]
                print(f"  [EXP 1A {lbl:10s}] {key:13s} <P>={ana['mean_P'][0]:.4f} | "
                      f"PolySp m01={m01_ps:5.3f} J1(e1)={j1_e1:+.4f} J2(e1)={j2_e1:+.4f} J1(e2)={j1_e2:+.4f} J2(e2)={j2_e2:+.4f} | "
                      f"PlaqSp m01={m01_pl:5.3f}", flush=True)
        res["lattices"][lbl] = lat_d
    res["elapsed_s"] = round(time.time() - t0, 2)
    print(f"=== EXP 1A COMPLETE ({res['elapsed_s']} s) ===", flush=True)
    return res


# ==================== EXP 1B: `#358` ANTIPODAL PAIR TRANSLATION & `#359` L = I - 2 Q_t^2 ====================
def analyze_antipodal_chains(arr):
    # arr: (C, 34) -> 3 obs x 11 slots + slot 33 mean_P
    # Exact ZERO-BIAS cross-chain U-statistic for E[X_A * Y_B] - E[X]*E[Y]:
    #   (1/C) sum_c E_c[X_A Y_B] - (1/(C(C-1))) sum_{c != c'} mean_c(X_A) * mean_{c'}(Y_B)!
    C_num = arr.shape[0]

    def cross_mean(x, y):
        n = len(x)
        return float((np.sum(x) * np.sum(y) - np.sum(x * y)) / (n * (n - 1)))

    def eval_subset(sub, k):
        s = sub[:, 11 * k : 11 * (k + 1)]
        d_tr = float(np.mean(s[:, 0]))
        v0_2 = float(np.mean(s[:, 1])) - cross_mean(s[:, 5], s[:, 6])
        vt_2 = float(np.mean(s[:, 2])) - cross_mean(s[:, 7], s[:, 8])
        qt_2 = float(np.mean(s[:, 3])) - cross_mean(s[:, 9], s[:, 10])
        qv   = float(np.mean(s[:, 4])) - 0.5 * (cross_mean(s[:, 9], s[:, 8]) + cross_mean(s[:, 10], s[:, 7]))
        delta_tr = d_tr / max(1e-18, vt_2)
        rho_pair = qt_2 / max(1e-18, v0_2)
        L_ray    = 1.0 - 2.0 * rho_pair
        R_filt   = 4.0 * rho_pair * (1.0 - rho_pair)
        return d_tr, v0_2, vt_2, qt_2, qv, delta_tr, rho_pair, L_ray, R_filt

    out = {}
    for k, oname in enumerate(OBS_NAMES):
        f_tup = eval_subset(arr, k)
        l_tups = [eval_subset(np.delete(arr, i, axis=0), k) for i in range(C_num)]
        names = ["D_trans_raw", "norm2_vF", "norm2_vtF", "norm2_Qt_vF", "ip_Qt_vtF",
                 "delta_trans", "rho_pair", "L_rayleigh", "R_single_mode"]
        od = {}
        for idx, nm in enumerate(names):
            v, se = jk_mean_se(f_tup[idx], [lt[idx] for lt in l_tups])
            od[nm] = [round(v, 6) if abs(v) >= 1e-4 else v, round(se, 6) if abs(se) >= 1e-4 else se]
        out[oname] = od
    p_m = float(np.mean(arr[:, 33]))
    p_se = float(np.std(arr[:, 33], ddof=1) / math.sqrt(C_num))
    out["mean_P"] = [round(p_m, 6), round(p_se, 6)]
    return out


def run_exp1b(pool):
    t0 = time.time()
    print("\n=== EXP 1B: `#358` ANTIPODAL PAIR TRANSLATION ||Q_1 v_F - v_{tau_1 F}||_2^2 & `#359` L = I - 2 Q_1^2 (P = 6 -> 8 -> 12) ===", flush=True)
    # (P, n_therm, n_bg, n_bg_skip, M_out, M_in, n_br_sw)
    p_cfgs = [
        (6,  40, 24, 4, 6, 6, 14),
        (8,  35, 12, 4, 5, 5, 18),
        (12, 30,  5, 4, 4, 4, 22),
    ]
    res = {"epistemic_tag": "EMPIRICAL DIAGNOSTIC", "t_shift": 1, "points": {}}
    seed_base = 842000
    for P, n_th, n_bg, n_sk, M_out, M_in, n_br in p_cfgs:
        for b in (2.00, 2.50, 3.00):
            for grp in (0, 1, 2):
                seed_base += 100
                args = [(P, grp, b, 1, n_th, n_bg, n_sk, M_out, M_in, n_br, seed_base + c) for c in range(N_WORKERS)]
                arr = np.array(list(pool.map(_w_exp1b_chain, args)))
                ana = analyze_antipodal_chains(arr)
                key = f"{GRP_NAMES[grp]}_P{P}_b{b:.2f}"
                res["points"][key] = ana
                pl = ana["PlaqSp"]
                ps = ana["PolySp"]
                print(f"  [EXP 1B {key:17s}] PlaqSp: delta_tr={pl['delta_trans'][0]:+.4f}({pl['delta_trans'][1]:.4f}) "
                      f"rho={pl['rho_pair'][0]:+.4f} L={pl['L_rayleigh'][0]:+.4f} | "
                      f"PolySp: delta_tr={ps['delta_trans'][0]:+.4f}({ps['delta_trans'][1]:.4f}) "
                      f"rho={ps['rho_pair'][0]:+.4f}({ps['rho_pair'][1]:.4f}) L={ps['L_rayleigh'][0]:+.4f}", flush=True)
    res["elapsed_s"] = round(time.time() - t0, 2)
    print(f"=== EXP 1B COMPLETE ({res['elapsed_s']} s) ===", flush=True)
    return res


# ==================== EXP 2: `#346` k = 2 BRIDGE LARGE VOLUME (L = 8, ell = 2, 3, 4) ====================
def analyze_bridge_chains(ell, arr):
    # arr: (C, 10) -> 3 obs x (cov12, var1, var2) + mean_P
    C_num = arr.shape[0]
    full = np.mean(arr, axis=0)
    loos = [np.delete(arr, i, axis=0).mean(axis=0) for i in range(C_num)]
    out = {}
    for m, oname in enumerate(OBS_NAMES):
        def rho_fn(v):
            c12, v1, v2 = v[3*m], v[3*m+1], v[3*m+2]
            return c12 / math.sqrt(max(1e-30, v1 * v2))
        r_f, r_se = jk_mean_se(rho_fn(full), [rho_fn(lv) for lv in loos])
        z_below_half = (0.5 - r_f) / max(1e-12, r_se)
        # Symmetry check Var1 vs Var2
        dvar_f, dvar_se = jk_mean_se(
            (full[3*m+1] - full[3*m+2]) / max(1e-30, 0.5 * (full[3*m+1] + full[3*m+2])),
            [(lv[3*m+1] - lv[3*m+2]) / max(1e-30, 0.5 * (lv[3*m+1] + lv[3*m+2])) for lv in loos],
        )
        m_br = math.acosh(0.5 / r_f) / ell if (0.0 < r_f < 0.5) else 0.0
        out[oname] = {
            "rho": round(r_f, 5), "se": round(r_se, 5),
            "z_below_0p5": round(z_below_half, 2),
            "m_bridge_eff": round(m_br, 5),
            "sym_rel_diff": [round(dvar_f, 4), round(dvar_se, 4)],
        }
    out["mean_P"] = [round(float(np.mean(arr[:, 9])), 6), round(float(np.std(arr[:, 9], ddof=1) / math.sqrt(C_num)), 6)]
    return out


def run_exp2(pool):
    t0 = time.time()
    print("\n=== EXP 2: `#346` k = 2 CONDITIONAL BRIDGE LARGE-VOLUME (L = 8, ell = 2, 3, 4; b = 2.50, 3.00) ===", flush=True)
    # (ell, Nt, n_therm, n_bg, n_bg_skip, n_in_therm, n_in_meas, n_in_skip)
    ell_cfgs = [
        (2, 12, 40, 12, 4, 48, 28, 16),
        (3, 18, 35, 10, 4, 72, 24, 24),
        (4, 24, 30,  8, 4, 96, 20, 32),
    ]
    res = {"epistemic_tag": "EMPIRICAL DIAGNOSTIC", "Ls": 8, "points": {}}
    seed_base = 843000
    for b in (2.50, 3.00):
        for ell, Nt, n_th, n_bg, n_bg_sk, n_ith, n_im, n_isk in ell_cfgs:
            for grp in (0, 1, 2):
                seed_base += 100
                args = [(Nt, 8, ell, grp, b, n_th, n_bg, n_bg_sk, n_ith, n_im, n_isk, seed_base + c) for c in range(N_WORKERS)]
                arr = np.array(list(pool.map(_w_exp2_bridge, args)))
                ana = analyze_bridge_chains(ell, arr)
                key = f"{GRP_NAMES[grp]}_L8_ell{ell}_b{b:.2f}"
                res["points"][key] = ana
                p1 = ana["PlaqSp"]; p2 = ana["W2x2Sp"]; pp = ana["PolySp"]
                print(f"  [EXP 2 {key:21s}] PlaqSp={p1['rho']:+.4f}({p1['se']:.4f}) [{p1['z_below_0p5']:+.1f}s] | "
                      f"W2x2={p2['rho']:+.4f}({p2['se']:.4f}) | "
                      f"PolySp={pp['rho']:+.4f}({pp['se']:.4f}) [{pp['z_below_0p5']:+.1f}s, m_br={pp['m_bridge_eff']:.3f}]", flush=True)
    res["elapsed_s"] = round(time.time() - t0, 2)
    print(f"=== EXP 2 COMPLETE ({res['elapsed_s']} s) ===", flush=True)
    return res


def main():
    t_all = time.time()
    ctx = multiprocessing.get_context("spawn")
    data = load_or_init_json()
    with ProcessPoolExecutor(max_workers=N_WORKERS, mp_context=ctx) as pool:
        data["phase0"] = run_phase0(pool)
        save_json(data)

        data["exp1a_355_359_binomial_filter"] = run_exp1a(pool)
        data["EXP1A_COMPLETE"] = True
        save_json(data)

        data["exp1b_358_antipodal_Qt"] = run_exp1b(pool)
        data["EXP1B_COMPLETE"] = True
        data["EXP1_COMPLETE"] = True
        save_json(data)

        data["exp2_346_L8_bridge"] = run_exp2(pool)
        data["EXP2_COMPLETE"] = True
        save_json(data)

    print(f"\n*** WAVE 84 PART 1 COMPLETE in {time.time() - t_all:.1f} s -> {OUT_JSON} ***", flush=True)


if __name__ == "__main__":
    main()
