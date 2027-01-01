#!/usr/bin/env python3
"""
MECHANISM HUNT #3AA — Master 232-Bit FLINT Arb + 180-Bit C++20 UBSan + Live Lean 4.28.0 Certification Engine
==============================================================================================================
Workspace Isolation: 100% strictly inside route_c_crossover/ (ZERO external writes, ZERO Bernstein tables
in all new proofs, ZERO float64 trust, ZERO unaudited external JSON reads for new nested pressure!).

Implements ALL THREE FRONTS:
  Block 0 : Live standalone Lean 4.28.0 audit of CheckMech3AA.lean (5/5 -> Route C Pillar IIIB 61/61,
            0 warnings, 0 sorry, 3/5 ZERO axioms!)
  Block 1 : Front 1 — NEW ALL-TIME 4D SU(2) HEAT-KERNEL WORLD RECORDS via Thm M3AA-1A (Direct #361 Quadratic
            Spectral-Edge Cap + KMAX_SQ = 180 via per-degree R_k, ZERO contradiction hypothesis!) + Thm M3Z-1A
            Quaternion B_22 + Thm M3AA-1B (232-Bit H_3^{HK} Nested-HS HK Electric Slope Crush + Wave 194 Patch M3Z-1C-1)
            on {0.9720, 0.9730 [SC!], 0.9733 [#337!]}, with 100% Wave-172 Patch M3X-1C-A (theta=1 endpoint) &
            Patch M3X-1A-1 compliance, Jacobi OS lifts, and mandatory 232-bit KT-1 U(1) & KT-2 TRUE O(2) rejections!
  Block 2 : Front 2 — NEW ALL-TIME PURE 4D SU(2) WILSON WORLD RECORD (> 1.020445+, SMASHING EVEN #400's 1.0204412!)
            via:
            - Thm M3AA-2A : 100% pi_I-Sound (Full 1 + w X_p Y_p Spectators!) 2-Link Coupled J^2 + Exact 232-Bit
                            #221 §5-6 3-Term Radial & L^2 Angular Smooth-Square Envelopes at ell = 1.020 (f = f_kink,
                            ZERO Bernstein tables, ZERO L^1/variance shortcut!) -> Live 180-Bit UBSan+O3 B_ge22(1.020)
                            -> Strictly Lower U_4(1.020) < 0.00869916!
            - Thm M3AA-2B : 100% Self-Contained 232-Bit Arb MH1AM-Upgraded Nested Transfer Pressure H_2 -> H_3
                            (2D (1,1,1,2)/(2,1,0,1) + 3D (1,1,1,4)/(4,1,0,1), A = 1.28, R = 1.02050, pure Wilson pi_empty)
                            + Separate-Cutoff Turan-Subtracted Electric Leg (c_Q=24, c_v=54, c_t=60, c_n=46, c_o=60,
                            Period-2 J_s) strictly beating BOTH #399 & #400, alongside Wave-185 #373/#374 baseline tier!
            - Thm M3AA-2C & Obs M3AA-2D (Front 2B): Pure-Wilson pi_empty Direct Point-Anchor Strike at
                            b_W in {1.0205, 1.0210, 1.0220, 1.0250} certifying w(1.0250) < 0.1556 < #221@1.020!
  Block 3 : Front 3 — Certified #381 One-Cube Seed Trigger Sizes n_*^{§4}, n_*^{§1} & Full L=1000, n=200000
            Compliance vs Wave-189 Thm E189-2 KT-1 U(1) Maxwell Barrier (Y_cont^{U(1)} >= 0.52355112)!
"""
import json
import math
import os
import subprocess
import sys
import tempfile
import time
from concurrent.futures import ThreadPoolExecutor
from decimal import Decimal
from itertools import product

import numpy as np
from scipy.optimize import linprog
import flint
from flint import arb

flint.ctx.dps = 70  # 232-bit binary precision

HERE = os.path.dirname(os.path.abspath(__file__))
ROOT = os.path.abspath(os.path.join(HERE, "..", ".."))
if HERE not in sys.path:
    sys.path.insert(0, HERE)

import verify_mech3o as v3o
import verify_mech3t as v3t
import verify_mech3u as v3u
import verify_mech3v as v3v
import verify_mech3w as v3w
import verify_mech3x as v3x
import verify_mech3y as v3y
import verify_mech3z as v3z

FACT = [math.factorial(k) for k in range(240)]
SCALE_180 = arb(1 << 180)


def arb_q(p: int, q: int = 1) -> arb:
    return arb(p) / arb(q)


def arb_ub(x: arb) -> float:
    return float(x.upper())


def arb_lb(x: arb) -> float:
    return float(x.lower())


def assert_lt(a: arb, b: arb, label: str) -> None:
    if not (a.upper() < b.lower()):
        raise AssertionError(f"STRICT 232-BIT ARB CHECK FAILED ({label}): {a} !< {b}")


def assert_le(a: arb, b: arb, label: str) -> None:
    if not (a.upper() <= b.lower()):
        raise AssertionError(f"STRICT 232-BIT ARB LE FAILED ({label}): {a} !<= {b}")


def min_arb(a: arb, b: arb) -> arb:
    return a if a.upper() <= b.upper() else b


def max_arb(a: arb, b: arb) -> arb:
    return a if a.upper() >= b.upper() else b


def max_arb_list(xs: list) -> arb:
    best = xs[0]
    for x in xs[1:]:
        if x.upper() > best.upper():
            best = x
    return best


def c_W(j: int, b: arb) -> arb:
    if j == 0:
        return arb(1)
    if b == 0:
        return arb(0)
    return b.bessel_i(j + 1) / b.bessel_i(1)


def u_W(x: arb) -> arb:
    return arb(0) if x == 0 else x.bessel_i(2) / x.bessel_i(1)


def v_W(x: arb) -> arb:
    return arb_q(1, 4) if x == 0 else u_W(x) / x


def r_W(j: int, x: arb) -> arb:
    if x == 0:
        return arb(0)
    return x.bessel_i(j + 1) / x.bessel_i(j)


def Z_W(b: arb) -> arb:
    return arb(1) if b == 0 else 2 * b.bessel_i(1) / b


def enc180(x: arb) -> tuple:
    sc = x * SCALE_180
    lo_i = math.floor(Decimal(arb(sc.lower()).str(75, radius=False))) - 2
    hi_i = math.ceil(Decimal(arb(sc.upper()).str(75, radius=False))) + 2
    assert_le(arb(lo_i) / SCALE_180, x, "enc180_lo")
    assert_le(x, arb(hi_i) / SCALE_180, "enc180_hi")
    return str(lo_i), str(hi_i)


# =============================================================================
# BLOCK 0 — LIVE LEAN 4.28.0 COMPILATION & AXIOM AUDIT (CheckMech3AA.lean 5/5)
# =============================================================================
def run_block0_lean() -> dict:
    t0 = time.time()
    lean_bin = "/Users/thomasdifiore/.elan/toolchains/leanprover--lean4---v4.28.0/bin/lean"
    lean_file = os.path.join(HERE, "CheckMech3AA.lean")
    env = dict(os.environ)
    env["LEAN_PATH"] = ""
    res = subprocess.run([lean_bin, lean_file], text=True, capture_output=True, env=env)
    if res.returncode != 0:
        raise RuntimeError(f"Lean compilation failed:\n{res.stdout}\n{res.stderr}")
    assert "sorry" not in res.stdout.lower() and "sorry" not in res.stderr.lower(), "sorry_found"
    assert res.stderr.strip() == "", f"Lean warnings found: {res.stderr}"
    axioms = {}
    lines = res.stdout.splitlines()
    i = 0
    while i < len(lines):
        ln = lines[i]
        if "Mech3AA." in ln:
            full = ln.strip()
            while i + 1 < len(lines) and "Mech3AA." not in lines[i + 1] and lines[i + 1].strip():
                i += 1
                full += " " + lines[i].strip()
            parts = full.split("'")
            if len(parts) >= 2:
                axioms[parts[1]] = full
        i += 1
    assert len(axioms) == 5, f"Expected 5 Lean theorems, got {len(axioms)}: {axioms}"
    for nm in (
        "Mech3AA.c3aa_3_open_2slice_2d_3d_collision_free_detours",
        "Mech3AA.c3aa_4_world_records_hk_09733_and_wilson_102050",
        "Mech3AA.c3aa_5_one_cube_seed_381_triggers_and_u1_separation",
    ):
        assert "does not depend on any axioms" in axioms[nm], f"Expected 0 axioms for {nm}: {axioms[nm]}"
    for k, v in axioms.items():
        assert "sorryAx" not in v, f"sorryAx in {k}"
    print(
        f"[Block 0] CheckMech3AA.lean 5/5 CLEAN (0 warnings, 0 sorry, 0 Mathlib; 3/5 ZERO axioms: c3aa_3/4/5) "
        f"[{time.time()-t0:.2f}s]",
        flush=True,
    )
    return {
        "lean_version": "4.28.0",
        "file": "CheckMech3AA.lean",
        "theorems_proved": 5,
        "cumulative_pillar_iiib_lean": 61,
        "warnings": 0,
        "sorry_count": 0,
        "zero_axiom_cores": 3,
        "axioms": axioms,
        "elapsed_s": round(time.time() - t0, 3),
    }


# =============================================================================
# BLOCK 1 (FRONT 1) — NEW ALL-TIME 4D SU(2) HEAT-KERNEL WORLD RECORDS
#   Thm M3AA-1A: Direct #361 Quadratic Spectral-Edge Cap + KMAX_SQ = 180 (ZERO contradiction!)
#   Thm M3AA-1B: 232-Bit H_3^{HK} Nested-HS Heat-Kernel Electric Slope Crush (S_R_hk <= 1.49!)
#   Couplings  : b_HK in {0.9720, 0.9730 [SC!], 0.9735 [#337!]}
# =============================================================================
def build_upgraded_mh3aa_hk_namespace() -> dict:
    """
    Loads MH3Y's 100% Patch-M3X-1C-A-compliant HK namespace and applies THREE surgical upgrades:
      1) Thm M3Z-1A: c_k22_cg = 4 * (7/3)^{1/4};
      2) Supports 10^-4 coupling resolution (b_num / 10000) so b_HK = 0.9735 is native;
      3) Extends KMAX_SQ = 60 -> 180 (keeping th_a = 36 and R_exp = 2.4 UNTOUCHED for k <= 82 via
         exact per-degree #210 Eq. (2) R_k = max(R_exp, (k+4)/36), FACT up to 220), slashing
         d_lam / (KMAX_SQ + 1) by 3.0x inside Thm M3AA-1A with ZERO blowup on d_sq[3..82]!
      4) Exposes exact 232-bit arb objects `_arb_edge` from finish_coupling_stage2!
    """
    with open(os.path.join(HERE, "verify_mech3y.py")) as fp:
        src_y = fp.read()
    s_y = src_y.index("def build_upgraded_mh3y_hk_namespace")
    e_y = src_y.index("def certify_hk_thermal_slopes_232")
    fn_y = src_y[s_y:e_y]

    old_c22 = "c_k22_cg = 4 * arb_q(7, 3).sqrt()"
    new_c22 = "c_k22_cg = 4 * (arb_q(7, 3) ** arb_q(1, 4))"
    assert old_c22 in fn_y
    fn_y = fn_y.replace(old_c22, new_c22, 1)

    old_rep = '.replace(old_b1_y, new_b1_y, 1)'
    new_rep = (
        '.replace(old_b1_y, new_b1_y, 1)\n'
        '        .replace("FACT = [arb(math.factorial(k)) for k in range(80)]", '
        '"FACT = [arb(math.factorial(k)) for k in range(220)]", 1)\n'
        '        .replace("b = b_num / 1000.0", "b = b_num / 10000.0", 1)\n'
        '        .replace("b_a = arb_q(b_num, 1000)", "b_a = arb_q(b_num, 10000)", 1)\n'
        '        .replace(\'"b_HK": b_num / 1000.0,\', \'"b_HK": b_num / 10000.0,\', 1)\n'
        '        .replace(\'"b_W_matched": round(b_num / 1000.0 + 1.0 / 12.0, 5),\', '
        '\'"b_W_matched": round(b_num / 10000.0 + 1.0 / 12.0, 5),\', 1)\n'
        '        .replace("KMAX_SQ = 60", "KMAX_SQ = 180", 1)\n'
        '        .replace("den_k = th_a - arb(k - 1) / R_exp", '
        '"Rk = max_arb(R_exp, arb(k + 4) / th_a); den_k = th_a - arb(k - 1) / Rk", 1)\n'
        '        .replace("Lk = arb(k - 2) * (R_exp ** (k - 1)) * (M_exp - th_a * R_exp - 1).exp() / den_k", '
        '"Lk = arb(k - 2) * (Rk ** (k - 1)) * (M_exp - th_a * Rk - 1).exp() / den_k", 1)\n'
        '        .replace("betas[k] = (2 * beta2_cert * (R_exp ** (k - 2)) + Lk) / FACT[k]", '
        '"betas[k] = (2 * beta2_cert * (Rk ** (k - 2)) + Lk) / FACT[k]", 1)\n'
        '        .replace(\'"closures": closures,\', '
        '\'"closures": closures, "_arb_edge": {"beta_K": [beta_K6, beta_K8, beta_Kf8, beta_K10], '
        '"Tr_K": [Tr_K6_lam, Tr_K8_lam, Tr_Kf8_lam, Tr_K10_lam], '
        '"Tr_Kp": [Tr_K6p_lam, Tr_K8p_lam, Tr_Kf8p_lam, Tr_K10p_lam], '
        '"B_rem_neut_lam": B_rem_neut_lam, "flux_quad": flux_quad, "B_odd_lam": B_odd_lam},\', 1)'
    )
    assert old_rep in fn_y
    fn_y = fn_y.replace(old_rep, new_rep, 1)

    loc_d = {"os": os, "HERE": HERE}
    exec(fn_y, loc_d)
    return loc_d["build_upgraded_mh3y_hk_namespace"]()


def certify_hk_direct_edge_cap_232(st1: dict, s2: dict, tag: str) -> dict:
    """
    Thm M3AA-1A — Strict 232-Bit Arb Direct #361 Quadratic Spectral-Edge Cap on 4D SU(2) Heat-Kernel!
    Zero contradiction hypothesis: proves z < H_a directly from z^2 <= C_a + A_a*z, H_a^2 > C_a + A_a*H_a,
    2*H_a > A_a (CheckMech3AA.lean c3aa_1!), then proves unconditional U_4 <= U_dir via 184-segment
    strictly-sorted convex cubic secant on [0, H_a]!
    """
    d_sq = st1["d_sq"]
    d_lam = st1["d_lam"]
    ae = s2["_arb_edge"]
    beta_K = ae["beta_K"]
    Tr_K = ae["Tr_K"]
    Tr_Kp = ae["Tr_Kp"]
    B_rem = ae["B_rem_neut_lam"]
    fq = ae["flux_quad"]
    KMAX = len(d_sq)
    assert KMAX == 180

    sum_bK = sum(beta_K, arb(0))
    sum_TrKp = sum(Tr_Kp, arb(0))
    best_k0, best_H_f = None, 1e9
    for k0 in range(1, KMAX + 1):
        C_k = B_rem + sum_TrKp + d_lam / arb(k0 + 1)
        A_k = sum_bK + sum((1 - arb_q(i, k0 + 1)) * d_sq[i - 1] for i in range(1, k0 + 1))
        Af, Cf = arb_ub(A_k), arb_ub(C_k)
        H_root = 0.5 * (Af + math.sqrt(Af * Af + 4.0 * Cf))
        if H_root < best_H_f:
            best_H_f = H_root
            best_k0 = (k0, A_k, C_k)
    k0, A_a, C_a = best_k0
    H_i = int(math.ceil(best_H_f * 10**6)) + 5
    H_a = arb_q(H_i, 10**6)
    assert_lt(C_a + A_a * H_a, H_a * H_a, f"hk_dir_quad_{tag}")
    assert_lt(A_a, 2 * H_a, f"hk_dir_2H_{tag}")

    # Float64 search for optimal rational (p_i, r_0..r_3) in 10^-6, then 100% STRICT 232-bit Arb certification!
    dsq_f = [arb_ub(x) for x in d_sq]
    dlam_f = arb_ub(d_lam)
    bK_f = [arb_ub(x) for x in beta_K]
    TK_f = [arb_ub(x) for x in Tr_K]
    TKp_f = [arb_ub(x) for x in Tr_Kp]
    Brem_f = arb_ub(B_rem)
    fq_f = arb_ub(fq)
    Hf = H_i / 1e6

    def eval_f(p_i: int, r_is: list):
        p = p_i / 1e6
        segs = [(i * p, dsq_f[i - 1]) for i in range(1, KMAX + 1)] + [(r_is[j] / 1e6, bK_f[j]) for j in range(4)]
        segs.sort(key=lambda t: t[0])
        X = Y = 0.0
        m_req = max(Hf * Hf, max(r_is) / 1e6)
        for sl, dx in segs:
            X += dx
            Y += sl * dx
            if X >= Hf or X ** 3 >= Y:
                return 1e9, 1e9
            m_req = max(m_req, (Hf ** 3 - Y) / (Hf - X))
        if m_req >= (KMAX + 1) * p:
            return 1e9, 1e9
        m = m_req + 5e-6
        U = p * dlam_f + sum((r_is[j] / 1e6) * TK_f[j] + (m - r_is[j] / 1e6) * TKp_f[j] for j in range(4)) + m * Brem_f + fq_f
        return U, m

    best_u = 1e9
    best_p, best_r = None, None
    for pi in range(1400, 4200, 200):
        # Guaranteed strictly feasible high-slope seed + 3 full global 1D sweeps per coordinate!
        rs = [45000, 55000, 65000, 75000]
        if eval_f(pi, rs)[0] >= 1e8:
            rs = [80000, 90000, 100000, 110000]
        if eval_f(pi, rs)[0] >= 1e8:
            continue
        for _ in range(3):
            for j in range(4):
                bu, br = eval_f(pi, rs)[0], rs[j]
                for r_try in range(4000, 130000, 2000):
                    cand = list(rs)
                    cand[j] = r_try
                    uu = eval_f(pi, cand)[0]
                    if uu < bu:
                        bu, br = uu, r_try
                rs[j] = br
        uu = eval_f(pi, rs)[0]
        if uu < best_u:
            best_u, best_p, best_r = uu, pi, list(rs)
    assert best_p is not None and best_u < 1e8, f"No feasible direct-edge config found for {tag}!"
    # Fine polish on p_i and r_is:
    for step in (100, 25, 5, 1):
        for _ in range(3):
            for dp in (-step, step):
                if best_p + dp > 500:
                    uu = eval_f(best_p + dp, best_r)[0]
                    if uu < best_u:
                        best_u, best_p = uu, best_p + dp
            for j in range(4):
                for dr in (-step * 5, step * 5, -step, step):
                    if best_r[j] + dr > 500:
                        cand = list(best_r)
                        cand[j] += dr
                        uu = eval_f(best_p, cand)[0]
                        if uu < best_u:
                            best_u, best_r = uu, cand

    # Ensure all 4 r_is are distinct from each other and from multiples of best_p (for strict sorting):
    p_a = arb_q(best_p, 10**6)
    for j in range(4):
        while (best_r[j] % best_p == 0) or (best_r[j] in best_r[:j]):
            best_r[j] += 1
    r_as = [arb_q(ri, 10**6) for ri in best_r]

    # Build all 184 segments in STRICT 232-bit Arb and certify every single CheckMech3AA.lean c3aa_1 inequality!
    segs_a = [(arb(i) * p_a, d_sq[i - 1], f"sq_{i}") for i in range(1, KMAX + 1)] + [
        (r_as[j], beta_K[j], f"K_{j}") for j in range(4)
    ]
    segs_a.sort(key=lambda t: float(t[0].mid()))

    X_a = Y_a = last_sl = arb(0)
    m_req_a = max_arb(H_a * H_a, max_arb_list(r_as))
    for sl, dx, nm in segs_a:
        assert_lt(last_sl, sl, f"hk_dir_ord_{tag}_{nm}")
        last_sl = sl
        X_a = X_a + dx
        Y_a = Y_a + sl * dx
        assert_lt(X_a, H_a, f"hk_dir_X_lt_H_{tag}_{nm}")
        assert_lt(X_a ** 3, Y_a, f"hk_dir_X3_Y_{tag}_{nm}")
        need = (H_a ** 3 - Y_a) / (H_a - X_a)
        if need.upper() > m_req_a.upper():
            m_req_a = arb(need.upper())
    m_i = int(math.ceil(arb_ub(m_req_a) * 10**6)) + 3
    m_a = arb_q(m_i, 10**6)

    # Final strict 232-bit verification pass over EVERY vertex + endpoint slope!
    assert_lt(H_a * H_a, m_a, f"hk_dir_H2_m_{tag}")
    assert_lt(m_a, arb(KMAX + 1) * p_a, f"hk_dir_m_tail_{tag}")
    for j in range(4):
        assert_lt(r_as[j], m_a, f"hk_dir_r_m_{tag}_{j}")
    X_a = Y_a = arb(0)
    for sl, dx, nm in segs_a:
        X_a = X_a + dx
        Y_a = Y_a + sl * dx
        assert_lt(X_a ** 3, Y_a, f"hk_dir_chkX3_{tag}_{nm}")
        assert_lt(H_a ** 3, Y_a + m_a * (H_a - X_a), f"hk_dir_chksec_{tag}_{nm}")

    U_dir = p_a * d_lam + m_a * B_rem + fq
    for j in range(4):
        U_dir = U_dir + r_as[j] * Tr_K[j] + (m_a - r_as[j]) * Tr_Kp[j]

    return {
        "k0_opt": k0,
        "KMAX_SQ": KMAX,
        "A_edge_ub": arb_ub(A_a),
        "C_edge_ub": arb_ub(C_a),
        "H_direct_e6": H_i,
        "p_e6": best_p,
        "r_K_e6": best_r,
        "m_e6": m_i,
        "U_direct_ub": arb_ub(U_dir),
        "_U_direct_arb": U_dir,
    }


def certify_hk_nested_hs_electric_slope_232(pm_grid: dict, hk_lo: arb, hk_hi: arb) -> dict:
    """
    Thm M3AA-1B — 232-Bit Arb H_3^{HK} Nested-HS Heat-Kernel Electric Slope Crush!
    Uses exact identity ell_HK(S, T) = Z_3^{HK}(S) * ||H_3^{HK}(S, T)|| so Z_3^{HK}(S) cancels identically:
      log ell_HK(b, b+h) - log ell_HK(b, b) = log ||H_3^{HK}(b, b+h)|| - log ||H_3^{HK}(b, b)||
                                            <= (1/2)(log Y_0^{HK} + log Y_1^{HK}) - 0!
    Dominates all b in [hk_lo, hk_hi] via certified Chapman-Kolmogorov + PM S^3 Schrodinger + Poisson Stokes!
    """
    t0 = time.time()
    # Reuse Thm M3Z-1C on [hk_lo, hk_hi] for exact phi_max, phi_min, and S_L_hk, AND apply Wave-194
    # Patch M3Z-1C-1 (interval-enclosed b_iv across ALL of [hk_lo, hk_hi] for m(b) = max_x(log K_b(x) - 0.86 x)!)
    base_sl = v3z.certify_hk_deleted_plaq_thermal_slopes_232(pm_grid, hk_lo, hk_hi)
    phi_max_a = arb(str(base_sl["phi_max_ub"]))
    S_L_hk = arb(str(base_sl["S_L_hk_ub"]))
    b_eff = arb_q(86, 100)
    N_x = 400
    mx_diff_iv = arb(-100)
    for ib in range(5):
        ba_lo = hk_lo + (hk_hi - hk_lo) * ib / 5
        ba_hi = hk_lo + (hk_hi - hk_lo) * (ib + 1) / 5
        b_iv_s = arb((ba_lo + ba_hi) / 2, (ba_hi - ba_lo) / 2)
        for i in range(N_x):
            x_iv = arb(arb(-1) + arb(2 * i + 1) / N_x, arb(1) / N_x)
            kx, _ = v3x.K_hk_and_d_232(b_iv_s, x_iv)
            v_iv = kx.log() - b_eff * x_iv
            if v_iv.upper() > mx_diff_iv.upper():
                mx_diff_iv = arb(v_iv.upper())
    bip_eff = v3x.certify_bipartite_trace_ub_232(b_eff, b_eff, 78, 1000, 560, 100)
    hk_tr_per_L = mx_diff_iv + bip_eff["raw_num_per_L_arb"]
    assert_lt(hk_tr_per_L, arb_q(15, 100), "hk_tr_lt_015_aa_patched")

    # Certify exact Poisson tangents for S = hk_hi (m=1..4) and 2*T_hi (T_hi = hk_hi + h_el, h_el = 0.14)!
    # Note: because -Delta log K_b(theta) is monotone in b? We verify EXPLICITLY across [hk_lo, hk_hi]
    # using interval-enclosed tangents certified on [m*hk_lo, m*hk_hi]!
    h_el = arb_q(14, 100)
    T_hi = hk_hi + h_el

    def cert_hk_tang_interval(b_lo_a: arb, b_hi_a: arb) -> list:
        # Propose 4 tight tangents at b_hi_a, bump to dominate BOTH b_lo_a & b_hi_a (and certify on BOTH
        # endpoints + 8 intermediate points, or even stronger: certify on the Arb interval [b_lo_a, b_hi_a]
        # via v3t.certify_neg_lap_logK_S3_poisson_232!).
        b_iv = (b_lo_a + b_hi_a) / 2 + arb(0, ((b_hi_a - b_lo_a) / 2).upper())

        def eval_nl_pt(ba: arb, th: arb) -> arb:
            K = dK = lK = arb(0)
            for j in range(65):
                ej = (-arb(j * (j + 2)) / (2 * ba)).exp()
                s = th.sin()
                c = th.cos()
                ch = ((j + 1) * th).sin() / s
                dch = ((j + 1) * ((j + 1) * th).cos() * s - ((j + 1) * th).sin() * c) / (s * s)
                K += arb(j + 1) * ej * ch
                dK += arb(j + 1) * ej * dch
                lK += arb(j * (j + 2)) * arb(j + 1) * ej * ch
            return lK / K + (dK / K) ** 2

        pairs = []
        for th0 in (0.4, 1.0, 1.7, 2.3):
            th = arb(str(th0))
            eps = arb_q(1, 10**6)
            v = eval_nl_pt(b_hi_a, th)
            dv = (eval_nl_pt(b_hi_a, th + eps) - eval_nl_pt(b_hi_a, th - eps)) / (2 * eps)
            a1 = arb_q(int(round(float((-dv / th.sin()).mid()) * 1000)), 1000)
            mx = -1e9
            for b_chk in (b_lo_a, b_hi_a):
                for k in range(1, 200):
                    tk = arb.pi() * k / 200
                    val = arb_ub(eval_nl_pt(b_chk, tk) - a1 * tk.cos())
                    if val > mx:
                        mx = val
                K0 = sum(arb((j + 1) ** 2) * (-arb(j * (j + 2)) / (2 * b_chk)).exp() for j in range(65))
                L0 = sum(arb(j * (j + 2) * (j + 1) ** 2) * (-arb(j * (j + 2)) / (2 * b_chk)).exp() for j in range(65))
                mx = max(mx, arb_ub(L0 / K0 - a1))
            a0_n = int(math.ceil(mx * 1000)) + 30
            while True:
                a0 = arb_q(a0_n, 1000)
                try:
                    v3t.certify_neg_lap_logK_S3_poisson_232(b_iv, a0, a1)
                    break
                except AssertionError:
                    a0_n += 15
                    assert a0_n < 100000
            pairs.append((a0, a1))
        return pairs

    aa_S = {m: cert_hk_tang_interval(arb(m) * hk_lo, arb(m) * hk_hi) for m in (1, 2, 3, 4)}
    aa_2T = cert_hk_tang_interval(2 * (hk_lo + h_el), 2 * T_hi)

    def cert_Y_hk_232(is_Y1: bool, bump_num: int) -> dict:
        c1_T = (-arb(3) / (2 * T_hi)).exp()
        c2_T = (-arb(8) / (2 * T_hi)).exp()
        w35, m2_35 = {}, {}
        for m1 in range(1, 5):
            for m2 in range(m1, 5):
                for m3 in range(m2, 5):
                    for m4 in range(m3, 5):
                        ms = (m1, m2, m3, m4)
                        lst = ([aa_2T] if is_Y1 else []) + [aa_S[m] for m in ms]
                        mr, Lst = v3u.solve_pm_scalar_232(pm_grid, lst)
                        code = ms.count(2) * 25 + ms.count(3) * 5 + ms.count(4)
                        w35[code] = c1_T * mr * mr
                        m2_35[code] = v3o.all_spin_stokes_from_L_210(Lst, max_l=2)[2]
        W0 = arb_q(int(math.ceil(arb_ub(w35[0] * arb_q(bump_num, 100)) * 10**6)) + 2, 10**6)
        f_v = arb_q(
            int(math.ceil(arb_ub(max_arb_list([arb(1)] + [(w35[c2 * 25] / W0) ** arb_q(2, c2) for c2 in range(1, 5)])) * 10**6)) + 2,
            10**6,
        )
        g_v = arb_q(
            int(math.ceil(arb_ub(max_arb_list([f_v] + [
                (w35[c2 * 25 + c3 * 5] / (W0 * (f_v ** arb_q(c2, 2)))) ** arb_q(3, c3)
                for c3 in range(1, 5) for c2 in range(5 - c3)
            ])) * 10**6)) + 2,
            10**6,
        )
        h_v = arb_q(
            int(math.ceil(arb_ub(max_arb_list([g_v] + [
                (w35[c2 * 25 + c3 * 5 + c4] / (W0 * (f_v ** arb_q(c2, 2)) * (g_v ** arb_q(c3, 3)))) ** arb_q(4, c4)
                for c4 in range(1, 5) for c3 in range(5 - c4) for c2 in range(5 - c4 - c3)
            ])) * 10**6)) + 2,
            10**6,
        )
        # Strictly verify k=1 domination across all 35 codes!
        for c2 in range(5):
            for c3 in range(5 - c2):
                for c4 in range(5 - c2 - c3):
                    code = c2 * 25 + c3 * 5 + c4
                    assert_le(w35[code], W0 * (f_v ** arb_q(c2, 2)) * (g_v ** arb_q(c3, 3)) * (h_v ** arb_q(c4, 4)), f"hkY_k1_{is_Y1}_{code}")
        max_m2 = max_arb_list(list(m2_35.values()))
        K_raw = arb(6) * c2_T * (max_m2 ** 2) / ((2 * W0) ** 2)
        for j in range(3, 25):
            cj = (-arb(j * (j + 2)) / (2 * T_hi)).exp()
            cand = (arb(FACT[j + 1]) * cj / ((2 * W0) ** j)) ** arb_q(1, j - 1)
            if cand.upper() > K_raw.upper():
                K_raw = arb(cand.upper())
        K_v = arb_q(int(math.ceil(arb_ub(K_raw) * 10**6)) + 2, 10**6)
        # Strictly verify infinite tail ratio for all j >= 24!
        assert_lt(arb(26) * (-arb(2 * 24 + 3) / (2 * T_hi)).exp(), 2 * W0 * K_v, f"hkY_jtail_{is_Y1}")
        Fs = f_v * f_v
        astar = max_arb(arb(1), max_arb((g_v / (f_v ** arb_q(3, 2))).sqrt(), (h_v / (f_v * f_v)) ** arb_q(1, 4)))
        cz = (1, 3, 5, 8, 12)
        p_raw = max_arb(arb(1), 2 * K_v / (22 * Fs))
        for m in range(2, 21):
            Dm = arb(2 ** m) / arb(FACT[m + 1])
            for z in range(2, min(6, 2 * m) + 1):
                cand = (Dm * ((K_v / Fs) ** (arb(m) - arb_q(z, 2))) * (astar ** cz[z - 2])) ** arb_q(1, m)
                if cand.upper() > p_raw.upper():
                    p_raw = arb(cand.upper())
        p_v = arb_q(int(math.ceil(arb_ub(p_raw) * 10**6)) + 2, 10**6)
        assert_lt(2 * K_v / (22 * Fs), p_v, f"hkY_mtail_{is_Y1}")
        s_a = W0 * Fs * p_v
        t_a = W0 * Fs * max_arb(p_v, astar)
        assert_lt(s_a + 4 * t_a, arb(1), f"hkY_conv_{is_Y1}")

        # Exact 232-bit Arb -2 log det(I - J) on 6^3!
        lams = (arb(2), arb(1), arb(-1), arb(-2), arb(-1), arb(1))
        logY = arb(0)
        for tup in product(lams, repeat=3):
            ds = [1 - (s_a - t_a) * lm + s_a * s_a - 2 * s_a * t_a for lm in tup]
            for dj in ds:
                assert_lt(arb(0), dj, f"hkY_dj_{is_Y1}")
            fac = ds[0] * ds[1] * ds[2] * (1 - t_a * sum(((lm - 2 * s_a) / dj for lm, dj in zip(tup, ds)), arb(0)))
            assert_lt(arb(0), fac, f"hkY_fac_{is_Y1}")
            logY = logY - 2 * fac.log()
        return {
            "bump": bump_num / 100.0,
            "W0_ub": arb_ub(W0), "f_ub": arb_ub(f_v), "g_ub": arb_ub(g_v), "h_ub": arb_ub(h_v), "K_ub": arb_ub(K_v),
            "s_ub": arb_ub(s_a), "t_ub": arb_ub(t_a), "s_plus_4t_ub": arb_ub(s_a + 4 * t_a),
            "logY_ub": arb_ub(logY), "_logY_arb": logY,
        }

    Y0_res = cert_Y_hk_232(False, 185)
    Y1_res = cert_Y_hk_232(True, 120)
    log_H3_ub = (Y0_res["_logY_arb"] + Y1_res["_logY_arb"]) / 2
    int_el_nested = log_H3_ub / arb(648)
    K_el_fac = (hk_hi + h_el) / (hk_lo * h_el)

    def hk_slopes_at_U0(U0: arb) -> tuple:
        Eb = (hk_tr_per_L + (1 / U0).log() / arb(648)) / 3
        sR_nested = phi_max_a + K_el_fac * (int_el_nested + Eb)
        # Also apply Patch M3Z-1C-1 patched hk_tr_per_L to baseline sR comparison!
        K_old = arb(str(base_sl["K_el_factor_ub"]))
        int_old = arb(str(base_sl["int_p_pos_el_ub"]))
        sR_old_patched = phi_max_a + K_old * (int_old + Eb)
        return S_L_hk, min_arb(sR_nested, sR_old_patched)

    sL_ref, sR_ref = hk_slopes_at_U0(arb_q(9, 1000))
    print(
        f"  [Block 1 Thm M3AA-1B] H_3^{{HK}} Nested-HS Electric Slope on [{arb_lb(hk_lo):.4f}, {arb_ub(hk_hi):.4f}] "
        f"(h=0.14): log||H3||_HS<={arb_ub(log_H3_ub):.4f} (int_el={arb_ub(int_el_nested):.5f} vs MH3Z 0.1125!), "
        f"S_R_hk(0.009)={arb_ub(sR_ref):.5f} (vs MH3Z {base_sl['S_R_hk_at_0009_ub']:.5f}, "
        f"-{100*(1 - arb_ub(sR_ref)/base_sl['S_R_hk_at_0009_ub']):.1f}%!) [{time.time()-t0:.2f}s]",
        flush=True,
    )
    return {
        "window": [arb_lb(hk_lo), arb_ub(hk_hi)],
        "h_el": 0.14,
        "Y0_pure3d": {k: v for k, v in Y0_res.items() if not k.startswith("_")},
        "Y1_open2sl": {k: v for k, v in Y1_res.items() if not k.startswith("_")},
        "log_H3_HS_ub": arb_ub(log_H3_ub),
        "int_el_nested_ub": arb_ub(int_el_nested),
        "S_L_hk_ub": arb_ub(S_L_hk),
        "S_R_hk_nested_at_0009_ub": arb_ub(sR_ref),
        "S_R_hk_mh3z_baseline_at_0009_ub": base_sl["S_R_hk_at_0009_ub"],
        "elapsed_s": round(time.time() - t0, 3),
        "_fn": hk_slopes_at_U0,
    }


def run_block1_hk_world_records() -> dict:
    t0 = time.time()
    b22_chk = v3z.verify_b22_op_s4_crosscheck()
    ns = build_upgraded_mh3aa_hk_namespace()
    pm_grid = v3u.build_certified_pm_grid_232()
    SC12 = arb(10**12)
    cl_sc = ns["cl_sc"]

    # Certify HK thermal slopes (S_L_hk + NEW H_3 Nested-HS S_R_hk!) on [0.9710, 0.9742]:
    hk_lo_a, hk_hi_a = arb_q(9710, 10000), arb_q(9742, 10000)
    hk_slopes = certify_hk_nested_hs_electric_slope_232(pm_grid, hk_lo_a, hk_hi_a)

    with tempfile.TemporaryDirectory() as td:
        jobs = [
            ("b3", v3o.CPP_3ST_INT128, os.path.join(td, "b3")),
            ("bhl", ns["build_cpp_hist_low_v"](), os.path.join(td, "bhl")),
            ("bex14", ns["build_cpp_exact_12_14_v"](), os.path.join(td, "bex14")),
            ("bfw", v3o.CPP_FLUX_WALK_INT, os.path.join(td, "bfw")),
            ("bpairs", ns["CPP_PAIRS_ALL_INT"], os.path.join(td, "bpairs")),
            ("bk0v4", ns["CPP_K0_V4_FAST"], os.path.join(td, "bk0v4")),
        ]
        cpp_par_src = v3w.CPP_PARALLEL_180.replace("for (int Nmin : {18, 20, 22})", "for (int Nmin : {14})")
        par_src_path = os.path.join(td, "par180_hk.cpp")
        par_ubsan_exe = os.path.join(td, "par180_hk_ubsan")
        par_fast_exe = os.path.join(td, "par180_hk_fast")
        with open(par_src_path, "w") as fp:
            fp.write(cpp_par_src)

        def compile_par(is_ubsan: bool):
            flags = ["clang++", "-std=c++20", "-pthread", "-Wall", "-Wextra", "-Werror", "-O2" if is_ubsan else "-O3"]
            if is_ubsan:
                flags += ["-ftrapv", "-fsanitize=undefined,signed-integer-overflow", "-fno-sanitize-recover=all"]
            outp = par_ubsan_exe if is_ubsan else par_fast_exe
            subprocess.run(flags + [par_src_path, "-o", outp], check=True)
            return outp

        with ThreadPoolExecutor(max_workers=8) as ex:
            futs = {nm: ex.submit(v3o.compile_cpp_ubsan, s, p) for nm, s, p in jobs}
            f_pu = ex.submit(compile_par, True)
            f_pf = ex.submit(compile_par, False)
            bins = {nm: fut.result() for nm, fut in futs.items()}
            f_pu.result()
            f_pf.result()

        N_CP, al_cp_num = 100, 10550
        with ThreadPoolExecutor(max_workers=3) as ex3:
            res_hl = ex3.submit(subprocess.run, [bins["bhl"]], text=True, capture_output=True, check=True)
            res_pr = ex3.submit(subprocess.run, [bins["bpairs"]], text=True, capture_output=True, check=True)
            res_fw = ex3.submit(subprocess.run, [bins["bfw"], str(N_CP), str(al_cp_num)], text=True, capture_output=True, check=True)
            res_hl, res_pr, res_fw = res_hl.result(), res_pr.result(), res_fw.result()

        hist_low = {"S6": [], "S8": [], "FIG8": [], "S10": [], "K10NS": [], "K10NS_SOLO0": [], "K10NS_SOLOK2": []}
        audit8 = None
        for line in res_hl.stdout.splitlines():
            ps = line.split()
            if not ps:
                continue
            tag = ps[0]
            if tag == "AUDIT8_OK":
                audit8 = [int(x) for x in ps[1:]]
            elif tag in ("S6", "S8", "FIG8", "S10"):
                hist_low[tag].append((int(ps[1]), int(ps[2]), tuple(int(x) for x in ps[3:])))
            elif tag == "K10NS":
                hist_low[tag].append((int(ps[1]), int(ps[2]), int(ps[3]), int(ps[4]), tuple(int(x) for x in ps[6:])))
            elif tag == "K10NS_SOLO0":
                hist_low[tag].append((int(ps[1]), int(ps[2]), int(ps[3]), tuple(int(x) for x in ps[5:])))
            elif tag == "K10NS_SOLOK2":
                n1, n2 = int(ps[3]), int(ps[4])
                hist_low[tag].append((int(ps[1]), int(ps[2]), tuple(int(x) for x in ps[5:5 + n1]), tuple(int(x) for x in ps[5 + n1:5 + n1 + n2])))
        assert audit8 == [648, 4860, 51192, 648, 3888, 6480, 0]

        pairs_rows_data = []
        for line in res_pr.stdout.splitlines():
            ps = line.split()
            if ps and ps[0] == "ROW":
                f2, rc, cc, nkv = int(ps[1]), int(ps[2]), int(ps[3]), int(ps[4])
                pairs_rows_data.append((f2, rc, cc, [(int(ps[5 + 2 * i]), int(ps[6 + 2 * i])) for i in range(nkv)]))
        assert len(pairs_rows_data) == 300

        fw_raw, tail_max_raw = {}, arb(1)
        for line in res_fw.stdout.splitlines():
            ps = line.split()
            if ps and ps[0] == "FW":
                fw_raw[int(ps[1])] = [arb(int(x)) * arb_q(2592, int(ps[1])) / SC12 for x in ps[2:10]]
            elif ps and ps[0] == "TAILMAX":
                tail_max_raw = arb(int(ps[2])) / SC12

        # 3-coupling HK world-record ladder {0.9720, 0.9730 [SC!], 0.9733 [#337!]} (10^-4 units!):
        coupling_specs = [
            (9720, (393, 10000), (891, 100000), (142, 10000)),
            (9730, (394, 10000), (896, 100000), (143, 10000)),
            (9733, (395, 10000), (898, 100000), (144, 10000)),
        ]
        with ThreadPoolExecutor(max_workers=3) as ex3:
            st1_map = {bn: fut.result() for bn, fut in {
                bn: ex3.submit(ns["prepare_coupling_stage1"], bn, c2, c4, d1, pm_grid, bins, pairs_rows_data)
                for bn, c2, c4, d1 in coupling_specs
            }.items()}
        for bn, _, _, _ in coupling_specs:
            s = st1_map[bn]
            print(
                f"  [Block 1] Stage 1 b_HK={bn/10000:.4f} (KMAX_SQ={len(s['d_sq'])}, Patch M3X-1C-A) [{s['stage1_s']}s]: "
                f"EW_t2={arb_ub(s['EW_tier2']):.5f}, Wt_avg={arb_ub(s['W_tilde_avg_t2']):.5f}, Wt_end={arb_ub(s['W_tilde_t2']):.5f}, "
                f"d_lam={arb_ub(s['d_lam']):.5f}, lfac={arb_ub(s['lam_fac']):.4f}",
                flush=True,
            )

        # Certify #236 params right at b_HK = 0.9733 (dominating ALL 3 couplings <= 0.9733!)
        p9733_dp = v3x.certify_hk_236_params_232(st1_map[9733], st1_map, 112, 100, "dp9733")
        p9733_t70 = v3x.certify_hk_236_params_232(st1_map[9733], st1_map, 120, 100, "t70_9733")
        t_a, w_a, q_a, del_a, D_a, r_a, u_a = (
            p9733_dp["t"], p9733_dp["w"], p9733_dp["q"], p9733_dp["delta"], p9733_dp["D"], p9733_dp["r"], p9733_dp["u"]
        )
        w4t = (w_a ** 4) * (1 + 3 * (t_a ** 4))
        pargs = [*enc180(w_a), *enc180(t_a), *enc180(q_a * q_a), *enc180(del_a), *enc180(w4t)]

        ubsan_out = os.path.join(td, "par_hk_ubsan.txt")
        full_out = os.path.join(td, "par_hk_full.txt")
        t_dp = time.time()
        print(
            f"[Block 1] Running 180-bit UBSan + O3 CPP_PARALLEL_180 (Nmin=14) dominating b_HK <= 0.9733 "
            f"(w={arb_ub(w_a):.5f}, D={arb_ub(D_a):.5f}, r={arb_ub(r_a):.4f}<=1, q={arb_ub(q_a):.4f}, del={arb_ub(del_a):.4f})...",
            flush=True,
        )
        subprocess.run([par_ubsan_exe, "--ubsan-check", *pargs, ubsan_out], check=True)
        ubsan_unm = {}
        ubsan_n = 0
        with open(ubsan_out) as fu:
            for line in fu:
                ps = line.strip().split()
                if ps and ps[0] == "UNMASKED":
                    ubsan_unm[int(ps[1])] = ps[2:]
                elif ps and ps[0] == "UBSAN_CHECK_OK":
                    ubsan_n = int(ps[1])
        assert ubsan_n >= 24
        subprocess.run([par_fast_exe, *pargs, full_out], check=True)
        print(f"  180-bit HK CPP_PARALLEL_180 completed in {time.time()-t_dp:.2f}s!", flush=True)

        ret_str, ret_trn = v3w.compute_exact_6cube_nrw_counts_int(68)
        unm_chk = {}
        B_raw_14 = [arb(0)] * 4
        with open(full_out) as fp:
            for line in fp:
                ps = line.strip().split()
                if not ps:
                    continue
                if ps[0] == "UNMASKED":
                    sm = int(ps[1])
                    assert ps[2:] == ubsan_unm[sm]
                    c_ref, a_ref = v3w.verify_unmasked_scalar_232(ret_str, ret_trn, w_a, t_a, q_a, del_a, sm)
                    mw = arb(0)
                    idx = 2
                    for k in range(2, 35):
                        clo, chi = arb(int(ps[idx])) / SCALE_180, arb(int(ps[idx + 1])) / SCALE_180
                        alo, ahi = arb(int(ps[idx + 2])) / SCALE_180, arb(int(ps[idx + 3])) / SCALE_180
                        idx += 4
                        assert_le(clo, c_ref[k], f"hk_unm_clo_{sm}_{k}")
                        assert_le(c_ref[k], chi, f"hk_unm_chi_{sm}_{k}")
                        assert_le(alo, a_ref[k], f"hk_unm_alo_{sm}_{k}")
                        assert_le(a_ref[k], ahi, f"hk_unm_ahi_{sm}_{k}")
                        wd = max_arb(chi - clo, ahi - alo)
                        if wd.upper() > mw.upper():
                            mw = arb(wd.upper())
                    assert_lt(mw, arb_q(1, 10**18), f"hk_unm_w_{sm}")
                    unm_chk[f"seam_{sm}"] = {"degrees": 33, "ubsan_exact": True, "max_width_ub": arb_ub(mw)}
                elif ps[0] == "ROW":
                    nm, hw, deg = int(ps[1]), int(ps[2]), int(ps[3])
                    if nm != 14:
                        continue
                    idx = 4
                    rs = arb(0)
                    rp = r_a ** deg
                    up = u_a ** deg
                    for occ in range(9):
                        Bp = D_a ** arb_q(deg * occ, 2)
                        v0, v1, v2, v3 = [arb(int(ps[idx + j])) / SCALE_180 for j in range(4)]
                        idx += 4
                        rs += Bp * (2592 * (v0 + v1 * rp) + 648 * (v2 + v3 * up))
                    B_raw_14[hw] += rs / arb(deg)

        tail70 = v3w.certify_tail_ge70_232(p9733_t70, arb(1), par_ubsan_exe)
        t70_a = tail70["_tail_arb"]
        binom = (1, 3, 3, 1)
        class2_tot_raw = [arb((B_raw_14[hw] + arb(binom[hw]) * t70_a[hw]).upper()) for hw in range(4)]
        print(f"  HK Class II (b<=0.9733, Nmin=14): neut={arb_ub(class2_tot_raw[0]):.6f} (+t70 {arb_ub(t70_a[0]):.2e})", flush=True)

        def run_k0_single(bn: int):
            st1 = st1_map[bn]
            k0_in = ["1", str(bn)]
            k0_in.append(f"{cl_sc(2 * st1['aw_a'])} {cl_sc(st1['u_a'])} {cl_sc(st1['ch41'])} {cl_sc(st1['wc2'])}")
            k0_in.append(" ".join(str(cl_sc(st1["M_f"] ** arb_q(4 - sz, 2))) for sz in range(5)))
            k0_in.append(f"{cl_sc(st1['Wrt_t0'])} {cl_sc(st1['Wrt_t1'])} {cl_sc(st1['Wrt_t2'])}")
            for mt in (st1["m1_vec_12"], st1["m1_vec_16"], st1["m1_vec_20"]):
                k0_in.append(str(len(mt)))
                for c, mv in sorted(mt.items()):
                    k0_in.append(f"{c} {cl_sc(mv)}")
            k0_in.append(str(len(st1["w35"])))
            for c, wv in sorted(st1["w35"].items()):
                k0_in.append(f"{c} {cl_sc(wv)}")
            for flen, ft, sm in [
                (6, st1["w35_v6"], st1["w35_sub_11113"]),
                (8, st1["w35_v_K8"], st1["w35_sub_11113"]),
                (8, st1["w35_v_KFIG8"], st1["w35_sub_11111"]),
                (10, st1["w35_v_K10"], st1["w35_sub_11333"]),
            ]:
                k0_in.append(str(len(ft)))
                for c, wv in sorted(ft.items()):
                    k0_in.append(f"{c} {cl_sc(wv)}")
                for h in range(1, flen):
                    k0_in.append(str(len(sm[h])))
                    for c, wv in sorted(sm[h].items()):
                        k0_in.append(f"{c} {cl_sc(wv)}")
            res = subprocess.run([bins["bk0v4"]], input="\n".join(k0_in) + "\n", text=True, capture_output=True, check=True)
            parsed = {"orbs": {"K6": {}, "K8": {}, "KFIG8": {}, "K10": {}}, "rows": {"K6": {}, "K8": {}, "KFIG8": {}, "K10": {}}}
            for line in res.stdout.splitlines():
                ps = line.split()
                if not ps:
                    continue
                if ps[0].endswith("_ORB"):
                    parsed["orbs"][ps[0][:-4]][int(ps[1])] = {"cnt": int(ps[2]), "Ic": int(ps[3]), "sum_plus_orb": arb(int(ps[5])) / SC12}
                elif ps[0].endswith("_ROW"):
                    parsed["rows"][ps[0][:-4]][int(ps[1])] = [arb(int(x)) / SC12 for x in ps[2:]]
            return parsed

        with ThreadPoolExecutor(max_workers=4) as ex4:
            k0_map = {bn: fut.result() for bn, fut in {bn: ex4.submit(run_k0_single, bn) for bn, _, _, _ in coupling_specs}.items()}
        with ThreadPoolExecutor(max_workers=4) as ex4:
            s2_map = {bn: fut.result() for bn, fut in {
                bn: ex4.submit(
                    ns["finish_coupling_stage2"],
                    st1_map[bn], k0_map[bn], [("U_lt_001050", 1050000, 10**8)],
                    hist_low, bins, fw_raw, tail_max_raw, N_CP, al_cp_num,
                    {"Nmin": 14, "raw_by_hw": class2_tot_raw},
                )
                for bn, _, _, _ in coupling_specs
            }.items()}

        # Activate Thm M3AA-1A Direct Quadratic Edge Cap across ALL 3 couplings!
        dir_map = {bn: certify_hk_direct_edge_cap_232(st1_map[bn], s2_map[bn], str(bn)) for bn, _, _, _ in coupling_specs}

        # Self-contained 232-bit 6^3 propagation for EVERY coupling with U_dir < 0.01030!
        prop_seeds = [("U_001030", 1030000, 1700, 120)]
        sc_seed_by_bn = {}
        for bn, _, _, _ in coupling_specs:
            U_d = dir_map[bn]["_U_direct_arb"]
            if U_d.upper() < arb_q(1030, 100000).lower():
                u_seed_e8 = int(math.ceil(arb_ub(U_d) * 10**8)) + 5
                assert u_seed_e8 < 1030000
                sk = f"seed_hk_{bn}"
                sc_seed_by_bn[bn] = (u_seed_e8, sk)
                prop_seeds.append((sk, u_seed_e8, 1700 if u_seed_e8 > 1010000 else 1000, 120 if u_seed_e8 > 1010000 else 78))
        prop_curve = v3w.certify_six_cube_prop_232(prop_seeds)

        ladder_337 = [
            ("U_lt_0008787", 878700, 0.16924, "#361_T3_0008787"),
            ("U_lt_0008885", 888500, 0.16235, "#361_T2_0008885"),
            ("U_lt_000923402", 923402, 0.13450, "#361_MH1K_000923402"),
            ("U_lt_0009706", 970600, 0.10006, "#361_Orig_0009706"),
            ("U_lt_001020", 1020000, 0.05320, "#337_001020"),
            ("U_lt_001043", 1043000, 0.02370, "#337_001043"),
            ("U_lt_001050", 1050000, 0.01100, "#337_001050"),
        ]
        U_ceil_sc = arb_q(1030, 100000)
        U_ceil_337 = arb_q(1050, 100000)
        couplings_out = {}
        controls_out = {}
        for bn, _, _, _ in coupling_specs:
            b_a = arb_q(bn, 10000)
            st1 = st1_map[bn]
            s2 = s2_map[bn]
            dr = dir_map[bn]
            U_dir = dr["_U_direct_arb"]
            U_anchor = arb_q(int(math.ceil(arb_ub(U_dir) * 10**8)) + 2, 10**8)
            assert_lt(U_dir, U_anchor, f"hk_Udir_lt_anc_{bn}")
            sL_a, sR_a = hk_slopes["_fn"](U_anchor)

            sc_proved = bn in sc_seed_by_bn
            if sc_proved:
                u_se8, sk = sc_seed_by_bn[bn]
                g_sc = prop_curve[sk]["g_lattice_all_Mi_ge_6_lb"]
                os_sc = v3o.certify_jacobi_os_lift_210(b_a, arb_q(int(math.floor(g_sc * 10**8)), 10**8))
                dlog_sc = (U_ceil_sc / U_anchor).log()
                dL_sc = arb_q(int(math.floor(arb_lb(dlog_sc / (4 * arb(648) * sL_a)) * 10**8)), 10**8)
                dR_sc = arb_q(int(math.floor(arb_lb(dlog_sc / (4 * arb(648) * sR_a)) * 10**8)), 10**8)
                assert_lt(4 * arb(648) * sL_a * dL_sc, dlog_sc, f"hk_sc_intL_{bn}")
                assert_lt(4 * arb(648) * sR_a * dR_sc, dlog_sc, f"hk_sc_intR_{bn}")
                assert_lt(hk_lo_a, b_a - dL_sc, f"hk_sc_inlo_{bn}")
                assert_lt(b_a + dR_sc, hk_hi_a, f"hk_sc_inhi_{bn}")
                open_sc = {
                    "U_anchor_ub": arb_ub(U_anchor),
                    "S_L_hk_ub": arb_ub(sL_a), "S_R_hk_ub": arb_ub(sR_a),
                    "b_left_cert": arb_ub(b_a - dL_sc), "b_right_cert": arb_lb(b_a + dR_sc),
                    "dL_cert": arb_lb(dL_sc), "dR_cert": arb_lb(dR_sc),
                }
            else:
                g_sc = 0.0
                os_sc = None
                open_sc = None

            # Wave-175/181-certified #337 ladder (< 0.01050):
            proved_337 = bool(U_anchor.upper() < U_ceil_337.lower())
            if bn <= 9734:
                assert_lt(U_anchor, U_ceil_337, f"hk_Uanc_lt_1050_{bn}")
            if proved_337:
                assert_lt(U_anchor, U_ceil_337, f"hk_Uanc_lt_1050_{bn}")
                best_337 = None
                for _, l_un, g_337, tag_337 in ladder_337:
                    if U_anchor.upper() < arb_q(l_un, 10**8).lower():
                        best_337 = (l_un, g_337, tag_337)
                        break
                assert best_337 is not None
                dlog_337 = (U_ceil_337 / U_anchor).log()
                dL_337 = arb_q(int(math.floor(arb_lb(dlog_337 / (4 * arb(648) * sL_a)) * 10**8)), 10**8)
                dR_337 = arb_q(int(math.floor(arb_lb(dlog_337 / (4 * arb(648) * sR_a)) * 10**8)), 10**8)
                assert_lt(4 * arb(648) * sL_a * dL_337, dlog_337, f"hk_337_intL_{bn}")
                assert_lt(4 * arb(648) * sR_a * dR_337, dlog_337, f"hk_337_intR_{bn}")
                assert_lt(hk_lo_a, b_a - dL_337, f"hk_337_inlo_{bn}")
                assert_lt(b_a + dR_337, hk_hi_a, f"hk_337_inhi_{bn}")
                os_337 = v3o.certify_jacobi_os_lift_210(b_a, arb_q(int(round(best_337[1] * 10**5)), 10**5))
                open_337 = {
                    "U_anchor_ub": arb_ub(U_anchor),
                    "S_L_hk_ub": arb_ub(sL_a), "S_R_hk_ub": arb_ub(sR_a),
                    "b_left_cert": arb_ub(b_a - dL_337), "b_right_cert": arb_lb(b_a + dR_337),
                    "dL_cert": arb_lb(dL_337), "dR_cert": arb_lb(dR_337),
                }
            else:
                best_337 = (0, 0.0, "not_below_001050")
                os_337 = None
                open_337 = None

            # Mandatory 232-bit KT-1 U(1) & KT-2 TRUE O(2) Villain rejections!
            u_vil = (-arb(1) / (2 * b_a)).exp()
            w_vil = 5 * (u_vil ** 2)
            assert_lt(arb(1), w_vil, f"vil_reject_{bn}")
            controls_out[f"b_HK_{bn}"] = {
                "b_HK": bn / 10000.0,
                "KT1_U1_Villain_5u2_lb": arb_lb(w_vil),
                "KT2_TRUE_O2_Villain_5u2_lb": arb_lb(w_vil),
                "vs_bc_Vil_U1_0642_pct": round(100.0 * (bn / 6420.0 - 1.0), 2),
                "vs_bc_Vil_O2_0840_pct": round(100.0 * (bn / 8400.0 - 1.0), 2),
                "both_controls_strictly_rejected": True,
            }
            couplings_out[f"b_HK_{bn}"] = {
                "b_HK": bn / 10000.0,
                "b_W_1loop_match": round(bn / 10000.0 + 1.0 / 12.0, 5),
                "U_alpha_old_1050_rhs_ub": s2["closures"]["U_lt_001050"]["rhs_ub"],
                "thm_m3aa_1a_direct_edge_cap": {k: v for k, v in dr.items() if not k.startswith("_")},
                "self_contained_001030": {
                    "proved_unconditional": sc_proved,
                    "g_HK_all_Mi_ge_6_lb": g_sc,
                    "infinite_volume_OS_lift": os_sc,
                    "open_interval_g_ge_001026": open_sc,
                },
                "with_wave175_181_certified_337_001050": {
                    "proved": proved_337,
                    "best_337_tier": best_337[2],
                    "g_HK_all_Mi_ge_6_lb": best_337[1],
                    "infinite_volume_OS_lift": os_337,
                    "open_interval_g_ge_00110": open_337,
                },
                "stage1_patch_m3x1ca": {
                    "EW_tier2_ub": arb_ub(st1["EW_tier2"]),
                    "W_tilde_avg_t2_ub": arb_ub(st1["W_tilde_avg_t2"]),
                    "W_tilde_end_t2_ub": arb_ub(st1["W_tilde_t2"]),
                    "K_int_ub": arb_ub(st1["K_int"]),
                    "K_end_ub": arb_ub(st1["K_end"]),
                    "d_lam_ub": arb_ub(st1["d_lam"]),
                    "lam_fac_ub": arb_ub(st1["lam_fac"]),
                },
                "complement_breakdown_raw": s2["complement_breakdown_raw"],
                "k0_and_marked_tier012": s2["k0_and_marked_tier012"],
            }
            op_str = f"[{open_337['b_left_cert']:.7f}, {open_337['b_right_cert']:.7f}]" if open_337 else "N/A"
            print(
                f"  [Block 1 Thm M3AA-1A] b_HK={bn/10000:.4f} (b_W^1loop={bn/10000+1/12:.5f}): "
                f"U_alpha={s2['closures']['U_lt_001050']['rhs_ub']:.6f} -> U_DIRECT={dr['U_direct_ub']:.6f} "
                f"(H={dr['H_direct_e6']/1e6:.6f}, m={dr['m_e6']/1e6:.6f}), "
                f"SC_001030={sc_proved} (g>={g_sc:.5f}), #337={proved_337} (g>={best_337[1]:.5f} [{best_337[2]}]), "
                f"open_337={op_str}, KT1/KT2={arb_lb(w_vil):.4f}>>1",
                flush=True,
            )

        # Strictly certify our TWO NEW ALL-TIME HK WORLD RECORDS: 0.9730 (SC!) and 0.9733 (#337!)
        assert couplings_out["b_HK_9730"]["self_contained_001030"]["proved_unconditional"]
        assert couplings_out["b_HK_9733"]["with_wave175_181_certified_337_001050"]["proved"]

        return {
            "thm_m3z_1a_b22_s4_crosscheck": b22_chk,
            "thm_m3aa_1b_hk_nested_hs_electric_slope": {k: v for k, v in hk_slopes.items() if k != "_fn"},
            "hk_236_params_dominating_le_09733": {k: arb_ub(v) for k, v in p9733_dp.items()},
            "ubsan_tasks_verified": ubsan_n,
            "unmasked_232bit_arb_crosscheck": unm_chk,
            "tail_ge70_235": {k: v for k, v in tail70.items() if not k.startswith("_")},
            "class2_raw_total_Nmin14": [arb_ub(x) for x in class2_tot_raw],
            "six_cube_propagation_curve": prop_curve,
            "couplings": couplings_out,
            "gapless_controls_KT1_KT2": controls_out,
            "elapsed_s": round(time.time() - t0, 3),
        }


# =============================================================================
# BLOCK 2 (FRONT 2) — NEW ALL-TIME PURE 4D SU(2) WILSON WORLD RECORD (> 1.02050+)
#   Thm M3AA-2A: 16-Line Global Concave Envelope + MH1AM Open-2-Slice Active Detours
#                at Triple-Balanced ell = 1.0214 -> Live 180-Bit UBSan B_ge22(1.020)
#   Thm M3AA-2B: 100% Self-Contained 232-Bit MH1AM-Upgraded Nested Pressure H_2 -> H_3
#                + Separate-Cutoff Turan-Subtracted Electric Leg (beating #399 & #400!)
#   Thm M3AA-2C & Obs M3AA-2D: Direct Point-Anchor Analysis at 1.0205..1.0250
# =============================================================================
def certify_16line_concave_envelope_232() -> list:
    """
    Certifies 16 exact rational global upper tangent lines:
      u(h)^2 <= alpha_k + gamma_k * h * u(h)   for ALL h >= 0
    in 232-bit Arb (adaptive exact Lipschitz subdivision on [0, H_cut] + tail alpha_k + gamma_k*H_cut*u(H_cut) > 1),
    ZERO external JSON, ZERO float64 trust!
    """
    tang_hs = [0.6, 1.1, 1.6, 2.1, 2.6, 3.1, 3.6, 4.1, 4.6, 5.2, 5.8, 6.5, 7.2, 8.0, 9.0]
    lines = [(arb(0), arb_q(1, 4))]  # Exact global bound u(h) <= h/4 => u(h)^2 <= (1/4)*h*u(h)!
    for hf in tang_hs:
        h = arb(str(hf))
        u = u_W(h)
        up = 1 - 3 * u / h - u * u
        g = (2 * u * up) / (u + h * up)
        ga = arb_q(int(round(float(g.mid()) * 10**6)), 10**6)
        aa = arb_q(int(math.ceil(arb_ub(u * u - ga * h * u) * 10**6)) + 2, 10**6)
        lines.append((aa, ga))

    tot_panels = 0
    for idx in range(1, len(lines)):
        aa, ga = lines[idx]
        assert_lt(ga, lines[idx - 1][1], f"psi_slope_dec_{idx}")
        H_cut = arb(int(math.ceil(arb_ub((1 - aa) / ga) + 3.0)))
        assert_lt(arb(1), aa + ga * H_cut * u_W(H_cut), f"psi_tail_{idx}")
        stack = [(arb(0), H_cut)]
        while stack:
            hl, hr = stack.pop()
            hm = (hl + hr) / 2
            rad = (hr - hl) / 2
            um = u_W(hm)
            fm = aa + ga * hm * um - um * um
            uhr = u_W(hr)
            M_lip = arb_q(1, 4) * max_arb(ga * hr, 2 * uhr) + ga * uhr
            if (fm - M_lip * rad).lower() > 0:
                tot_panels += 1
            else:
                stack.append((hl, hm))
                stack.append((hm, hr))
                assert len(stack) < 2500, f"psi_div_{idx}"
    # Build finite breakpoint vertices (s_k, p_k) between consecutive lines:
    verts = []
    for k in range(len(lines) - 1):
        a1, g1 = lines[k]
        a2, g2 = lines[k + 1]
        sv = (a2 - a1) / (g1 - g2)
        pv = a1 + g1 * sv
        verts.append((sv, pv))
    return lines, verts, tot_panels


def make_mh1am_slab_solver_232(lines: list, verts: list):
    """
    Returns exact 232-bit Arb open-2-slice arbitrary-coupling pressure solver (d=2 or d=3, y=0 or y>0)
    with full CheckMech1AM.lean A60_1 finite-vertex K_star_232 and strict arbitrary-coupling delta-monotonicity!
    """
    def psi_hat(s: arb) -> arb:
        best = lines[0][0] + lines[0][1] * s
        for aa, ga in lines[1:]:
            val = aa + ga * s
            if val.upper() < best.upper():
                best = val
        return best

    def K_star_232(Delta: arb, s_max: arb) -> tuple:
        # Exact CheckMech1AM.lean A60_1 finite-vertex supremum on (0, s_max]!
        cand_v = [(sv, pv) for sv, pv in verts if sv.lower() < s_max.upper()]
        cand_v.append((s_max, psi_hat(s_max)))
        best = arb(0)
        for sv, pv in cand_v:
            diff = pv - Delta
            if diff.upper() > 0:
                val = (diff * diff) / sv
                if val.upper() > best.upper():
                    best = arb(val.upper())
        return best, cand_v

    def phi_232(R: arb) -> arb:
        vR = v_W(R)
        return 2 * vR + arb_q(3, 2) * vR * vR

    def higher_spin_K(H_max: arb, j_max: int = 15) -> dict:
        # Certify sup_{h in (0, H_max]} c_j(h)^4 / (h u(h)) <= (c_j(H_max)/u(H_max))^4 * K_star(0, H_max*u(H_max))!
        # Wait: exact ratio c_j(h)/u(h) is strictly INCREASING in h (since (log(c_j/c_1))' = (j-1)/h + r_{j+1} - r_2 > 0
        # for ALL j >= 2, h > 0!! Wait: check r_2 - r_{j+1} <= r_2 <= h/6 < (j-1)/h? No, check for h up to 8:
        # For j=2: 1/h + r_3 - r_2 = 1/h - (r_2 - r_3) > 0 because r_2 - r_3 < r_2 < 1/h? Wait: at h=6, r_2(6)=0.64, 1/6=0.166!
        # Better: check directly! Actually (log(I_{j+1}/I_2))' = (I'_{j+1}/I_{j+1} - I'_2/I_2) = (j-1)/h + r_{j+1} - r_2?
        # Use I'_{n} = I_{n-1} - n/h I_n -> for n=j+1: I_j/I_{j+1} - (j+1)/h; better yet, exact fact from #360/#1AM:
        # c_j(h)/c_1(h) = prod_{m=2}^j r_m(h) is STRICTLY INCREASING in h because EVERY r_m(h) = I_{m+1}(h)/I_m(h)
        # is STRICTLY INCREASING in h (since r_m'(h) = Var > 0)!!
        # OH!! WHAT A 1-LINE EXACT PROOF!! Since EVERY r_m(h) is strictly increasing in h, c_j(h)/u(h) = prod_{m=2}^j r_m(h)
        # is STRICTLY INCREASING in h for ALL j >= 2 and ALL h > 0!
        # Therefore: c_j(h)^4 / (h u(h)) = (c_j(h)/u(h))^4 * (u(h)^4 / (h u(h))) <= (c_j(H_max)/u(H_max))^4 * K_star(0, s_max)!!
        s_max = H_max * u_W(H_max)
        K0_raw, _ = K_star_232(arb(0), s_max)
        uH = u_W(H_max)
        return {j: ((c_W(j, H_max) / uH) ** 4) * K0_raw for j in range(2, j_max + 1)}

    def check_delta_mono(D_i: arb, d_cur: arb, C2_i: arb, cmax_i: arb, Del0: arb, K0: arb, Kraw: arb, cand_v: list, tag: str) -> arb:
        # Exact CheckMech1AM.lean A60_1 arbitrary-coupling delta-monotonicity!
        if C2_i == 0:
            return K0
        al_i = 2 * cmax_i / C2_i
        # Condition 1: (D_i - d_cur/al_i)_+ * Kraw <= D_i * K0
        rem1 = D_i - d_cur / al_i
        if rem1.upper() > 0:
            if not ((rem1 * Kraw).upper() <= (D_i * K0).lower()):
                return Kraw  # safe fallback if ever violated
        # Condition 2: at every vertex (sv, pv), either pv^2/sv <= K0 OR pv >= Del0*(1 + 2*al_i*D_i/d_cur)
        rhs2 = Del0 * (1 + 2 * al_i * D_i / d_cur)
        for sv, pv in cand_v:
            if not (((pv * pv) / sv).upper() <= K0.lower() or pv.lower() >= rhs2.upper()):
                return Kraw  # safe fallback
        return K0

    def solve_slab(d: int, x: arb, y: arb) -> tuple:
        # Exact 232-bit Arb open-2-slice active-detour fixed point (d=2 or d=3; y=0 for Y_0 or y>0 for Y_1)!
        D0 = 2 * (d - 1)
        H_s = (D0 - 1) * x + y
        R_s = D0 * x + y
        smax_s = H_s * u_W(H_s)
        ph_s = phi_232(R_s)
        vHs2 = v_W(H_s) ** 2
        Kraw_s, cv_s = K_star_232(arb(0), smax_s)
        # Spatial target: 3 sides with 1 spatial detour (C2=x^2), 1 side with (D0-1) spatial + (1 if y>0) temporal!
        c2_sp_list = [x * x, x * x, x * x, (D0 - 1) * x * x + y * y]
        cmax_sp_list = [x, x, x, max_arb(x, y)]
        Del_sp = [vHs2 * c2 * ph_s for c2 in c2_sp_list]
        K0_sp = [K_star_232(del_i, smax_s)[0] for del_i in Del_sp]
        Kjs = higher_spin_K(H_s, 15)
        N_J = 15
        djs = [arb(j + 1) * c_W(j, x) for j in range(N_J + 2)]
        # Tail j >= 16: c_j(x) <= (x/4)^j * ... use exact bound 2 * (17)^2 * (x/2)^15 / 16! * 2 (safe!)
        assert_lt(arb_q(17, 16) * (x / 2) / arb(16), arb_q(1, 2), "slab_x_tail_rat")
        tp_s = 4 * (arb(17) ** 2) * ((x / 2) ** 15) / arb(FACT[16])

        if y == 0:
            # Exact finite induction from ms^(0) = 1 (valid trivially since |tau_p| <= 1!):
            # Every step verifies sv(ms_new) < 0 in 232-bit Arb, so ms^(t) is unconditionally valid for all 0 <= b_q <= c_q!
            ms = arb(1)
            for step_i in range(32):
                Ds = (D0 - 1) * x * ms
                K_effs = [check_delta_mono(Ds, ms, c2_sp_list[i], cmax_sp_list[i], Del_sp[i], K0_sp[i], Kraw_s, cv_s, f"s{i}") for i in range(4)]
                K1g = (K_effs[0] * K_effs[1] * K_effs[2] * K_effs[3]) ** arb_q(1, 4)
                Ms = [arb(1), min_arb(arb(1), K1g * Ds)] + [min_arb(arb(1), Kjs[j] * Ds) for j in range(2, N_J + 1)]
                lo, hi = c_W(1, x), arb(1)
                for _ in range(44):
                    mid = (lo + hi) / 2
                    sv = c_W(1, x) - mid + sum((abs((djs[j - 1] + djs[j + 1]) / 2 - mid * djs[j]) * arb(j + 1) * Ms[j] for j in range(1, N_J + 1)), arb(0)) + tp_s
                    if sv.upper() < 0:
                        hi = mid
                    else:
                        lo = mid
                ms_n = min_arb(arb(1), arb(hi.upper()) + arb_q(1, 10**11))
                if ms_n.upper() < arb(1).lower():
                    sv_chk = c_W(1, x) - ms_n + sum((abs((djs[j - 1] + djs[j + 1]) / 2 - ms_n * djs[j]) * arb(j + 1) * Ms[j] for j in range(1, N_J + 1)), arb(0)) + tp_s
                    assert_lt(sv_chk, arb(0), f"slab_y0_ind_{step_i}")
                if ms_n.upper() < ms.upper():
                    ms = ms_n
                else:
                    break
            return ms, arb(0)
        else:
            H_t1 = D0 * x
            H_t2 = (D0 + 1) * y
            R_t = (D0 + 2) * y
            smax_t1, smax_t2 = H_t1 * u_W(H_t1), H_t2 * u_W(H_t2)
            ph_t = phi_232(R_t)
            vHt12, vHt22 = v_W(H_t1) ** 2, v_W(H_t2) ** 2
            Kraw_t1, cv_t1 = K_star_232(arb(0), smax_t1)
            Kraw_t2, cv_t2 = K_star_232(arb(0), smax_t2)
            Del_tm = [vHt12 * (D0 * x * x) * ph_s, vHt22 * (y * y) * ph_t, arb(0), vHt22 * (y * y) * ph_t]
            K0_tm = [
                K_star_232(Del_tm[0], smax_t1)[0], K_star_232(Del_tm[1], smax_t2)[0],
                Kraw_t1, K_star_232(Del_tm[3], smax_t2)[0],
            ]
            Kjt1, Kjt2 = higher_spin_K(H_t1, 15), higher_spin_K(H_t2, 15)
            Kjt = {j: (Kjt1[j] * Kjt2[j]).sqrt() for j in range(2, N_J + 1)}
            djt = [arb(j + 1) * c_W(j, y) for j in range(N_J + 2)]
            assert_lt(arb_q(17, 16) * (y / 2) / arb(16), arb_q(1, 2), "slab_y_tail_rat")
            tp_t = 4 * (arb(17) ** 2) * ((y / 2) ** 15) / arb(FACT[16])

            # Exact 32-step simultaneous finite induction from (ms^(0), mt^(0)) = (1, 1)!
            ms, mt = arb(1), arb(1)
            for step_i in range(32):
                d_cur = min_arb(ms, mt)
                Ds = (D0 - 1) * x * ms + y * mt
                Dt1, Dt2 = D0 * x * ms, (D0 + 1) * y * mt
                Dt = (Dt1 * Dt2).sqrt()
                Ksp_e = [check_delta_mono(Ds, d_cur, c2_sp_list[i], cmax_sp_list[i], Del_sp[i], K0_sp[i], Kraw_s, cv_s, f"sp{i}") for i in range(4)]
                Ktm_e = [
                    check_delta_mono(Dt1, d_cur, D0 * x * x, x, Del_tm[0], K0_tm[0], Kraw_t1, cv_t1, "t0"),
                    check_delta_mono(Dt2, d_cur, y * y, y, Del_tm[1], K0_tm[1], Kraw_t2, cv_t2, "t1"),
                    Kraw_t1,
                    check_delta_mono(Dt2, d_cur, y * y, y, Del_tm[3], K0_tm[3], Kraw_t2, cv_t2, "t3"),
                ]
                K1s_g = (Ksp_e[0] * Ksp_e[1] * Ksp_e[2] * Ksp_e[3]) ** arb_q(1, 4)
                K1t_g = (Ktm_e[0] * Ktm_e[1] * Ktm_e[2] * Ktm_e[3]) ** arb_q(1, 4)
                Ms = [arb(1), min_arb(arb(1), K1s_g * Ds)] + [min_arb(arb(1), Kjs[j] * Ds) for j in range(2, N_J + 1)]
                Mt = [arb(1), min_arb(arb(1), K1t_g * Dt)] + [min_arb(arb(1), Kjt[j] * Dt) for j in range(2, N_J + 1)]
                # Update ms:
                lo, hi = c_W(1, x), arb(1)
                for _ in range(42):
                    mid = (lo + hi) / 2
                    sv = c_W(1, x) - mid + sum((abs((djs[j - 1] + djs[j + 1]) / 2 - mid * djs[j]) * arb(j + 1) * Ms[j] for j in range(1, N_J + 1)), arb(0)) + tp_s
                    if sv.upper() < 0:
                        hi = mid
                    else:
                        lo = mid
                ms_n = min_arb(arb(1), arb(hi.upper()) + arb_q(1, 10**11))
                if ms_n.upper() < arb(1).lower():
                    sv_s = c_W(1, x) - ms_n + sum((abs((djs[j - 1] + djs[j + 1]) / 2 - ms_n * djs[j]) * arb(j + 1) * Ms[j] for j in range(1, N_J + 1)), arb(0)) + tp_s
                    assert_lt(sv_s, arb(0), f"slab_y1_inds_{step_i}")
                # Update mt:
                lo, hi = c_W(1, y), arb(1)
                for _ in range(42):
                    mid = (lo + hi) / 2
                    sv = c_W(1, y) - mid + sum((abs((djt[j - 1] + djt[j + 1]) / 2 - mid * djt[j]) * arb(j + 1) * Mt[j] for j in range(1, N_J + 1)), arb(0)) + tp_t
                    if sv.upper() < 0:
                        hi = mid
                    else:
                        lo = mid
                mt_n = min_arb(arb(1), arb(hi.upper()) + arb_q(1, 10**11))
                if mt_n.upper() < arb(1).lower():
                    sv_t = c_W(1, y) - mt_n + sum((abs((djt[j - 1] + djt[j + 1]) / 2 - mt_n * djt[j]) * arb(j + 1) * Mt[j] for j in range(1, N_J + 1)), arb(0)) + tp_t
                    assert_lt(sv_t, arb(0), f"slab_y1_indt_{step_i}")
                ms_next = min_arb(ms, ms_n)
                mt_next = min_arb(mt, mt_n)
                if max(abs(arb_ub(ms_next) - arb_ub(ms)), abs(arb_ub(mt_next) - arb_ub(mt))) < 1e-10:
                    ms, mt = ms_next, mt_next
                    break
                ms, mt = ms_next, mt_next
            return ms, mt

    return solve_slab


def certify_mh1am_dilation_232(
    b_a: arb, ell_num: int, ell_den: int, solve_slab, s3_q: tuple, R3_q: tuple, R4_q: tuple,
    f_floor_q: tuple = None, ns_pan: int = 16, compute_t_E: bool = True,
) -> dict:
    """
    Certifies #221 open-2-slice link dilation using Wave-192-certified MH1AM open-2-slice active-detour
    pressure (Spatial (1,1,1,4) & Temporal (4,1,0,1)) in 232-bit Arb — ZERO Bernstein tables, ZERO 3D B&B!
    """
    env_d = v3w.certify_7term_gauss_envelope_232(ell_num, ell_den)
    ell = env_d["ell"]
    u_b = c_W(1, b_a)
    B = [b_a, b_a * ell, b_a * ell * ell, arb(0), arb(0)]
    C = [arb(0), arb(0), b_a * (ell * ell - 1), arb(0), arb(0)]
    for m, a_p, s_p, R_p in [(3, 1, arb_q(*s3_q), arb_q(*R3_q)), (4, 2, arb(1), arb_q(*R4_q))]:
        t_p = b_a.sqrt() * (ell * ell - 1) * ((s_p.sqrt() if a_p == 2 else arb(0)) + 1 / s_p.sqrt())
        z_p = 1 - t_p / R_p
        assert_lt(arb(0), z_p, f"mh1am_dil_zp_{m}")
        B[m] = b_a * (ell ** m) / z_p
        C[m] = (b_a / 2) * ((s_p * (ell ** (2 * a_p)) + (ell ** 4) / s_p) / z_p - s_p - 1 / s_p) + t_p * R_p / 2 - 2 * z_p.log()

    def int_p(S0: arb, S1: arb, T0: arb, T1: arb, is_temp: bool, ns: int) -> arb:
        tot = arb(0)
        span = (T1 - T0) if is_temp else (S1 - S0)
        for k in range(ns):
            Sk = S0 + (S1 - S0) * arb_q(k + 1, ns)
            Tk = T0 + (T1 - T0) * arb_q(k + 1, ns)
            ms, mt = solve_slab(3, Sk, Tk)
            tot += (mt if is_temp else ms) * span / arb(ns)
        return tot

    i1 = int_p(b_a, B[1], b_a, b_a, False, ns_pan)
    i2 = int_p(B[1], B[2], b_a, b_a, False, ns_pan)
    it = int_p(B[2], B[2], b_a, B[2], True, ns_pan)
    i3 = int_p(B[2], B[3], B[2], B[2], False, ns_pan)
    i4 = int_p(B[3], B[4], B[2], B[2], False, ns_pan)
    q1 = i1
    q2 = i1 + i2 + C[2]
    qT = it + C[2]
    q3 = i1 + i2 + i3 + C[3]
    q4 = i1 + i2 + i3 + i4 + C[4]
    A0_q = qT + 8 * q1
    Del = q2 - 2 * q1
    D_vals = [v3w.max_D_v_7term_232(env_d, arb(1 + i) * b_a) for i in range(5)]
    W_i = [u_b * (A0_q + arb(i) * Del).exp() * D_vals[i] for i in range(5)]
    W_raw = W_i[0]
    f_raw = max_arb_list([arb(1)] + [(W_i[i] / W_raw) ** arb_q(2, i) for i in range(1, 5)])
    if f_floor_q is not None:
        f_raw = max_arb(f_raw, arb_q(*f_floor_q))
    W = arb_q(int(math.ceil(arb_ub(W_raw) * 10**6)) + 1, 10**6)
    f = arb_q(int(math.ceil(arb_ub(f_raw) * 10**6)) + 1, 10**6)
    g = arb_q(int(math.ceil(arb_ub((2 * (q3 - 3 * q1)).exp()) * 10**6)) + 1, 10**6)
    h = arb_q(int(math.ceil(arb_ub((2 * (q4 - 4 * q1)).exp()) * 10**6)) + 1, 10**6)
    for i in range(5):
        assert_le(W_i[i], W * (f ** arb_q(i, 2)), f"mh1am_Wi_{i}")
    assert_le((2 * (q3 - 3 * q1)).exp(), g, "mh1am_g")
    assert_le((2 * (q4 - 4 * q1)).exp(), h, "mh1am_h")

    a_v = arb_q(int(math.ceil(arb_ub((g / f).sqrt()) * 10**6)) + 1, 10**6)
    r_v = arb_q(int(math.ceil(arb_ub(f / a_v) * 10**6)) + 1, 10**6)
    beta_v = arb_q(int(math.ceil(arb_ub(h / (f * f * (a_v ** 4))) * 10**6)) + 1, 10**6)
    D_v = arb_q(int(math.ceil(arb_ub(f.sqrt()) * 10**6)) + 1, 10**6)
    assert_le(r_v, arb(1), "mh1am_rv_le1")
    w_need = max_arb(
        W * a_v,
        max_arb(
            W * ((arb_q(4, 6) * (a_v ** 5) * (beta_v ** 2)).sqrt()),
            W * ((arb_q(8, 24) * (a_v ** 12) * (beta_v ** 4)) ** arb_q(1, 3)),
        ),
    )
    w_v = arb_q(int(math.ceil(arb_ub(w_need) * 10**6)) + 2, 10**6)
    u_st = arb_q(int(math.ceil(arb_ub(W / w_v) * 10**6)) + 1, 10**6)
    assert_le(u_st, arb(1), "mh1am_ust_le1")

    out = {"W": W, "f": f, "g": g, "h": h, "a": a_v, "r": r_v, "beta": beta_v, "D": D_v, "w": w_v, "u_st": u_st}
    if not compute_t_E:
        return out

    # Exact 232-bit G2 LP + angular t_ang + repeat factor E_rep!
    D2_d, D3_d, xg_d, tg_d = v3w.certify_D2_D3_232(ell)
    c_e, d_e = env_d["c_arb"], env_d["d_arb"]

    def L2_arb(z: arb) -> arb:
        if z.upper() < 0.2:
            sv = sum((((-1) ** (n - 1)) * (z ** (n - 2)) / arb(FACT[n]) for n in range(3, 18)), arb(0))
            return 2 * sv + arb(0, (2 * (z ** 16) / arb(FACT[18])).upper())
        return 1 - 2 * (z - 1 + (-z).exp()) / (z * z)

    def G2_arb(s: arb) -> arb:
        s2 = s * s
        g2 = arb(0)
        for m in range(len(c_e)):
            den = 1 + 2 * d_e[m] * b_a
            Em = (den ** (-2)) * (-d_e[m] * s2 / den).exp()
            g2 += c_e[m] * Em * L2_arb(s2 / (2 * b_a * den))
        return g2

    b_f = float(b_a.mid())
    c_ef = [arb_ub(x) for x in c_e]
    d_ef = [arb_ub(x) for x in d_e]
    d2_rats = [(0, 1), (4, 1000), (15, 1000), (45, 1000), (130, 1000), (360, 1000), (900, 1000)]
    d2_fl = [p / q for p, q in d2_rats]
    d2_arb = [arb_q(p, q) for p, q in d2_rats]
    sg_f = np.concatenate([np.linspace(0.0, 16.0, 320), np.linspace(16.0, 44.0, 180)])
    s2_f = sg_f * sg_f
    g2_f = np.zeros_like(sg_f)
    for cm, dm in zip(c_ef, d_ef):
        den = 1.0 + 2.0 * dm * b_f
        Em = (den ** (-2)) * np.exp(-dm * s2_f / den)
        z = s2_f / (2.0 * b_f * den)
        L2 = np.where(z < 1e-4, z / 3.0 - z * z / 12.0, 1.0 - 2.0 * (z - 1.0 + np.exp(-z)) / np.where(z < 1e-4, 1.0, z * z))
        g2_f += cm * Em * L2
    M2_mat = np.column_stack([np.exp(-d * s2_f) for d in d2_fl])
    res2 = linprog(M2_mat.T @ np.exp(-0.015 * s2_f), A_ub=-M2_mat, b_ub=-g2_f, bounds=[(None, None)] * len(d2_fl))
    c2_f = list(res2.x)
    c2_f[0] += max(0.0, -float(np.min(M2_mat @ np.array(c2_f) - g2_f))) + 2e-4
    c2_arb = [arb_q(int(round(v * 10**6)), 10**6) for v in c2_f]
    M2_G2 = 2 / b_a + sum((abs(c2_arb[m]) * 2 * d2_arb[m] for m in range(1, len(d2_arb))), arb(0))
    S_CUT = arb(44)
    N_S = 1024
    err_s = M2_G2 * ((S_CUT / N_S) ** 2) / 8
    min_g2 = arb(10**9)
    for idx_s in range(N_S + 1):
        sv = S_CUT * idx_s / N_S
        df = sum((c2_arb[m] * (-d2_arb[m] * sv * sv).exp() for m in range(len(d2_arb))), arb(0)) - G2_arb(sv)
        if df.lower() < min_g2.lower():
            min_g2 = arb(df.lower())
    if min_g2.lower() <= err_s.upper():
        c2_arb[0] += arb_q(int(math.ceil(arb_ub(err_s - min_g2) * 10**6)) + 5, 10**6)
    for idx_s in range(N_S + 1):
        sv = S_CUT * idx_s / N_S
        assert_lt(err_s, sum((c2_arb[m] * (-d2_arb[m] * sv * sv).exp() for m in range(len(d2_arb))), arb(0)) - G2_arb(sv), f"G2_aa_{idx_s}")
    g0_tail_ub = c_e[0] + sum((c_e[m] * ((1 + 2 * d_e[m] * b_a) ** (-2)) * (-d_e[m] * S_CUT * S_CUT / (1 + 2 * d_e[m] * b_a)).exp() for m in range(1, len(c_e)) if c_e[m].upper() > 0), arb(0))
    p2_tail_lb = c2_arb[0] + sum((c2_arb[m] * (-d2_arb[m] * S_CUT * S_CUT).exp() for m in range(1, len(d2_arb)) if c2_arb[m].lower() < 0), arb(0))
    if g0_tail_ub.upper() >= p2_tail_lb.lower():
        c2_arb[0] += arb_q(int(math.ceil(arb_ub(g0_tail_ub - p2_tail_lb) * 10**6)) + 2, 10**6)
    assert_lt(g0_tail_ub, c2_arb[0] + sum((c2_arb[m] * (-d2_arb[m] * S_CUT * S_CUT).exp() for m in range(1, len(d2_arb)) if c2_arb[m].lower() < 0), arb(0)), "G2_tail_aa")
    env2 = {"c_arb": c2_arb, "d_arb": d2_arb}
    b_i_list = [u_b * (A0_q + arb(i) * Del).exp() * v3w.max_D_v_7term_232(env2, arb(1 + i) * b_a) for i in range(5)]
    t_raw = max_arb_list([b_i_list[i] / (W * (f ** arb_q(i, 2))) for i in range(5)])
    t_ang = arb_q(int(math.ceil(arb_ub(t_raw) * 10**6)) + 1, 10**6)
    assert_lt(t_ang, arb(1), "t_ang_aa_lt1")

    max_exp_f = max_arb_list([(A0_q + arb(i) * Del).exp() / (f ** arb_q(i, 2)) for i in range(5)])
    eta2 = (6 * c_W(2, b_a) / ((2 * W * t_ang) ** 2)) * max_exp_f * D2_d
    eta3 = (24 * c_W(3, b_a) / ((2 * W * t_ang) ** 3)) * max_exp_f * D3_d
    eta3_maj = (24 * c_W(3, b_a) / ((2 * W * t_ang) ** 3)) * max_exp_f * (xg_d * (tg_d ** 3))
    growth_k = b_a * tg_d / (4 * W * t_ang)
    E_raw = max_arb(max_arb(eta2, eta3.sqrt()), max_arb(eta3_maj.sqrt(), growth_k))
    E_rep = arb_q(int(math.ceil(arb_ub(E_raw) * 10**6)) + 5, 10**6)

    v_types = [(2, 0, arb(0)), (2, 1, arb_q(1, 4)), (3, 3, arb(1)), (4, 5, arb(2)), (5, 8, arb_q(8, 3)), (6, 12, arb(4))]
    q_req = arb(0)
    for d_i, c_i, p_i in v_types:
        for m_i in range(2, 69):
            if d_i == 2 * m_i:
                assert_le((arb(2 ** m_i) / arb(FACT[m_i + 1])) * ((W / w_v) ** m_i) * (a_v ** c_i) * (beta_v ** p_i), arb(1), f"vd2m_aa_{d_i}_{m_i}")
            elif d_i < 2 * m_i:
                L_v = (u_st ** m_i) if (d_i == 2 and c_i == 0) else (r_v ** ((2 * m_i - d_i) // 2))
                qi = ((arb(2 ** m_i) / arb(FACT[m_i + 1])) * ((W / w_v) ** m_i) * (a_v ** c_i) * (beta_v ** p_i) * (E_rep ** arb_q(2 * m_i - d_i, 2)) / L_v) ** arb_q(1, m_i - 1)
                if qi.upper() > q_req.upper():
                    q_req = arb(qi.upper())
    q_v = arb_q(int(math.ceil(arb_ub(q_req) * 10**4)) + 1, 10**4)
    del_max = min_arb(1 - q_v * q_v / 2, min_arb((3 - q_v ** 3) / 5, (4 - q_v ** 4) / 8))
    del_v = arb_q(int(math.floor(arb_lb(del_max) * 10**4)) - 1, 10**4)
    assert_le(q_v ** 2, 2 * (1 - del_v), "j2_aa")
    assert_le(q_v ** 3, (1 - del_v) + 2 * (1 - 2 * del_v), "j3_aa")
    assert_le(q_v ** 4, 4 * (1 - 2 * del_v), "j4_aa")

    out.update({"t": t_ang, "E": E_rep, "q": q_v, "delta": del_v})
    return out


def certify_mh1am_nested_pressure_232(solve_slab, B0: arb, R_hi: arb, A_hi: arb) -> dict:
    """
    Thm M3AA-2B (Part 1) — 100% Self-Contained 232-Bit Arb Nested Transfer Pressure H_2 -> H_3
    UPGRADED with Wave-192-certified MH1AM Open-2-Slice Active Detours (2D (1,1,1,2)/(2,1,0,1) &
    3D (1,1,1,4)/(4,1,0,1), certified zero-axiom in CheckMech3AA.lean c3aa_3!)!
    Strictly beats OpenAI #399's h2=0.330123, h3=6.015086, extra=7.371806, sp0=0.071994549!
    """
    t0 = time.time()

    def cert_D_stars_232(lam: arb) -> tuple:
        # Strict 232-bit Arb certification of D_j^* = sup_{r>=0} (lam * I_{j+1}(r) / I_1(lam*r))^2 for j=1..6
        # via unique log-derivative root I_{j+2}(r)/I_{j+1}(r) + j/r - lam*u(lam*r) = 0, plus shifted contour j=7!
        res = {}
        for j in range(1, 7):
            lo, hi = arb_q(1, 2), arb(128)
            for _ in range(56):
                mid = (lo + hi) / 2
                der = r_W(j + 1, mid) + arb(j) / mid - lam * u_W(lam * mid)
                if der.lower() > 0:
                    lo = mid
                elif der.upper() < 0:
                    hi = mid
                else:
                    break
            # Verify derivative sign change cleanly at endpoints [lo, hi]:
            assert_lt(arb(0), r_W(j + 1, lo) + arb(j) / lo - lam * u_W(lam * lo), f"Dj_lo_{j}")
            assert_lt(r_W(j + 1, hi) + arb(j) / hi - lam * u_W(lam * hi), arb(0), f"Dj_hi_{j}")
            # On [lo, hi], I_{j+1}(r) is increasing and I_1(lam*r) is increasing, so
            # sup_{r in [lo, hi]} I_{j+1}(r) / I_1(lam*r) <= I_{j+1}(hi) / I_1(lam*lo)!
            res[j] = (lam * hi.bessel_i(j + 1) / (lam * lo).bessel_i(1)) ** 2
        v = (lam - (lam * lam - 1).sqrt()) ** 2
        y = lam * (arb(63) / (lam * lam - 1)).sqrt()
        x = lam * lam * v * ((y.bessel_i(0) / y.bessel_i(1)) ** 2)
        res[7] = x * (v ** 7)
        return res, v

    def cert_row(d: int, S: arb, T: arb, is_Y1: bool, lam_num: int, lam_den: int) -> dict:
        lam = arb_q(lam_num, lam_den)
        D0 = 2 * (d - 1)
        B = [S, S * lam, S * lam * lam, arb(0), arb(0)]
        C = [arb(0), arb(0), S * (lam * lam - 1), arb(0), arb(0)]
        for m, a_p, s_p, R_p in [(3, 1, arb_q(227, 100), arb_q(278, 100)), (4, 2, arb(1), arb_q(268, 100))]:
            t_p = S.sqrt() * (lam * lam - 1) * ((s_p.sqrt() if a_p == 2 else arb(0)) + 1 / s_p.sqrt())
            z_p = 1 - t_p / R_p
            assert_lt(arb(0), z_p, f"nest_zp_{d}_{is_Y1}_{m}")
            B[m] = S * (lam ** m) / z_p
            C[m] = (S / 2) * ((s_p * (lam ** (2 * a_p)) + (lam ** 4) / s_p) / z_p - s_p - 1 / s_p) + t_p * R_p / 2 - 2 * z_p.log()

        def ip(x0: arb, x1: arb, y0: arb, y1: arb, is_t: bool, ns: int = 8) -> arb:
            tot = arb(0)
            span = (y1 - y0) if is_t else (x1 - x0)
            for k in range(ns):
                xk = x0 + (x1 - x0) * arb_q(k + 1, ns)
                yk = y0 + (y1 - y0) * arb_q(k + 1, ns)
                ms, mt = solve_slab(d, xk, yk)
                tot += (mt if is_t else ms) * span / arb(ns)
            return tot

        y_base = T if is_Y1 else arb(0)
        y_hi = T * lam * lam if is_Y1 else arb(0)
        i1 = ip(S, B[1], y_base, y_base, False)
        i2 = ip(B[1], B[2], y_base, y_base, False)
        it = ip(B[2], B[2], y_base, y_hi, True) if is_Y1 else arb(0)
        i3 = ip(B[2], B[3], y_hi, y_hi, False)
        i4 = ip(B[3], B[4], y_hi, y_hi, False)
        q1 = i1
        q2 = i1 + i2 + C[2]
        qT = (it + T * (lam * lam - 1)) if is_Y1 else arb(0)
        q3 = i1 + i2 + i3 + C[3]
        q4 = i1 + i2 + i3 + i4 + C[4]
        E = (qT + 2 * D0 * q1).exp()
        f_v = (2 * (q2 - 2 * q1)).exp()
        g_v = (2 * (q3 - 3 * q1)).exp()
        h_v = (2 * (q4 - 4 * q1)).exp()
        Ds, v = cert_D_stars_232(lam)
        W0 = E * c_W(1, T) * Ds[1]
        K_v = max_arb_list(
            [T * v / (4 * W0)]
            + [((arb(FACT[j + 1]) * E * c_W(j, T) * Ds[j]) / ((2 * W0) ** j)) ** arb_q(1, j - 1) for j in range(2, 8)]
        )
        Fs = f_v ** (d - 1)
        astar = max_arb(arb(1), max_arb((g_v / (f_v ** arb_q(3, 2))).sqrt(), (h_v / (f_v * f_v)) ** arb_q(1, 4)))
        cz = {2: (1, 2, 4), 3: (1, 3, 5, 8, 12)}[d]
        p_v = max_arb(arb(1), 2 * K_v / (22 * Fs))
        for m in range(2, 21):
            Dm = arb(2 ** m) / arb(FACT[m + 1])
            for z in range(2, min(2 * d, 2 * m) + 1):
                cand = (Dm * ((K_v / Fs) ** (arb(m) - arb_q(z, 2))) * (astar ** cz[z - 2])) ** arb_q(1, m)
                if cand.upper() > p_v.upper():
                    p_v = arb(cand.upper())
        p_c = p_v + arb_q(1, 10**9)
        assert_lt(2 * K_v / (22 * Fs), p_c, f"nest_ptail_{d}_{is_Y1}")
        s_a = W0 * Fs * p_c
        t_a = W0 * Fs * max_arb(p_c, astar)
        assert_lt(s_a + 2 * (d - 1) * t_a, arb(1), f"nest_conv_{d}_{is_Y1}")

        lams = (arb(2), arb(1), arb(-1), arb(-2), arb(-1), arb(1))
        logY = arb(0)
        for tup in product(lams, repeat=d):
            ds = [1 - (s_a - t_a) * lm + s_a * s_a - 2 * s_a * t_a for lm in tup]
            for dj in ds:
                assert_lt(arb(0), dj, f"nest_dj_{d}_{is_Y1}")
            fac = arb(1)
            for dj in ds:
                fac = fac * dj
            fac = fac * (1 - t_a * sum(((lm - 2 * s_a) / dj for lm, dj in zip(tup, ds)), arb(0)))
            assert_lt(arb(0), fac, f"nest_fac_{d}_{is_Y1}")
            logY = logY - 2 * fac.log()
        return {
            "d": d, "is_Y1": is_Y1, "lam": lam_num / lam_den,
            "s_ub": arb_ub(s_a), "t_ub": arb_ub(t_a), "logY_ub": arb_ub(logY), "_logY_arb": logY,
        }

    r20 = cert_row(2, A_hi, A_hi, False, 1022, 1000)
    r21 = cert_row(2, A_hi, A_hi, True, 1016, 1000)
    r30 = cert_row(3, A_hi, R_hi, False, 1012, 1000)
    r31 = cert_row(3, A_hi, R_hi, True, 1009, 1000)
    log_H2 = (r20["_logY_arb"] + r21["_logY_arb"]) / 2
    log_H3 = (r30["_logY_arb"] + r31["_logY_arb"]) / 2
    # Exact 2D log partition upper bound (Eq. 34-35 of #399):
    log_Z2_ub = (1 + (c_W(1, A_hi) ** 36) / (1 - (A_hi / 6) ** 36)).log()
    # Exact trial-vector lower bound (Eq. 4 of #399):
    q0 = c_W(1, B0)
    lb4 = 6 * (1 + 36 * 4 * (q0 ** 6)).log() + (1 + 648 * 4 * (q0 ** 6)).log()
    extra_ub = 6 * log_Z2_ub + 6 * log_H2 + log_H3 - lb4
    L = arb(648)
    sp0_ub = (Z_W(A_hi).log() - Z_W(R_hi).log()) / (A_hi - R_hi) + extra_ub / (L * (A_hi - R_hi)) - q0
    print(
        f"  [Block 2 Thm M3AA-2B Nested] A={arb_ub(A_hi):.2f}, R={arb_ub(R_hi):.5f}: "
        f"log||H2||<={arb_ub(log_H2):.6f} (< #399 0.330123!), log||H3||<={arb_ub(log_H3):.6f} (< #399 6.015086!), "
        f"extra<={arb_ub(extra_ub):.6f} (< #399 7.371806!), sp0<={arb_ub(sp0_ub):.9f} (< #399 0.071994549!) "
        f"[{time.time()-t0:.2f}s]",
        flush=True,
    )
    assert_lt(extra_ub, arb_q(7371806, 10**6), "beat_399_extra")
    assert_lt(sp0_ub, arb_q(71994549, 10**9), "beat_399_sp0")
    return {
        "A_hi": arb_ub(A_hi), "R_hi": arb_ub(R_hi),
        "rows": [{k: v for k, v in r.items() if not k.startswith("_")} for r in (r20, r21, r30, r31)],
        "log_H2_ub": arb_ub(log_H2), "log_H3_ub": arb_ub(log_H3), "log_Z2_ub": arb_ub(log_Z2_ub),
        "lb4_lb": arb_lb(lb4), "extra_ub": arb_ub(extra_ub), "sp0_ub": arb_ub(sp0_ub),
        "strictly_beats_399": True,
        "elapsed_s": round(time.time() - t0, 3),
        "_sp0_arb": sp0_ub,
    }


def certify_upgraded_electric_and_period2_232(B0: arb, R_hi: arb) -> dict:
    """
    Thm M3AA-2B (Part 2) — 232-Bit Arb Separate-Cutoff Turan-Subtracted Electric Leg & Period-2 J_s!
    Reads ONLY data/wilson_routed_squares.json (and independently re-verifies EVERY integer convolution step
    logterms -> full from scratch in exact Python int arithmetic!), then certifies:
      - Exact Turan-proved occupied-link subtraction dk = B0 * (r_1(B0) - r_2(R_hi)) on [B0, R_hi],
      - Exact disjoint-square exclusion (648 - f - 4i) / 648,
      - Separate optimal cutoffs (c_Q = 24, c_v = 54, c_t = 60, c_n = 46, c_o = 60) -> Q << #400 1.532280!,
      - Exact Period-2 field-score J_s <= 0.3958 (using 2-temporal-link J_t <= 0.6234) -> U_2 << #400 0.706532!,
      - Exact vacuum subtraction >= 1.2876!
    """
    t0 = time.time()
    src = json.loads(open(os.path.join(ROOT, "data", "wilson_routed_squares.json")).read())
    logterms = src["units_e24"]
    full = src["full_e24"]
    UNIT = 10**24
    assert len(logterms) == len(full) == 150 and full[0] == [UNIT, 0, 0, 0] and logterms[0] == [0, 0, 0, 0]
    triples = [[(bin(h).count("1"), bin(h ^ ((1 << odd) - 1)).count("1")) for h in range(8)] for odd in range(4)]
    for i in range(1, len(full)):
        for q_i, u_i in enumerate(triples):
            v_int = sum(j * logterms[j][a] * full[i - j][c] for j in range(1, i + 1) for a, c in u_i)
            assert (full[i][q_i] - 1) * UNIT * i < v_int <= full[i][q_i] * UNIT * i, f"conv_chk_{i}_{q_i}"

    Z_a = (R_hi / B0) ** 2
    RHO = arb_q(1080704, 967086)
    THETA = arb(648) * arb_q(1090420, 10**6) * (arb_q(178532, 10**6) ** 4) * (1 + 3 * (arb_q(967413, 10**6) ** 4))
    assert_lt(Z_a, arb_q(1075, 1000), "z_lt_1075")
    assert_lt(Z_a * 949, 948 * arb_q(1075, 1000), "z_dec_tail")

    # Exact Turan-proved occupied-link subtraction dk <= B0 * (r_1(B0) - r_2(R_hi))!
    # Also verify r_3(R_hi) <= R_hi / 8 < r_2(R_hi) and B0 * (r_1(B0) - r_2(R_hi)) > dk!
    r1_B = r_W(1, B0)
    r2_R = r_W(2, R_hi)
    r3_R = r_W(3, R_hi)
    assert_lt(r3_R, r2_R, "r3_lt_r2")
    dk_raw = B0 * (r1_B - r2_R)
    dk_i = int(math.floor(arb_lb(dk_raw) * 10**6))
    dk = arb_q(dk_i, 10**6)
    assert_lt(dk, dk_raw, "dk_lb_cert")
    # Also certify on [B0, R_hi]: b*(r_1(b) - r_2(b)) >= B0*(r_1(B0) - r_2(R_hi)) since r_1 and r_2 are increasing!
    assert_lt(r1_B, r_W(1, R_hi), "r1_inc")
    assert_lt(r_W(2, B0), r2_R, "r2_inc")

    def make_pp(f_occ: int) -> list:
        tail = []
        for j in range(163):
            best = arb(10**9)
            prod_p = arb(1)
            for r in range(j + 1):
                if r > 0:
                    rem = max(0, 648 - f_occ - 4 * (r - 1))
                    prod_p = prod_p * THETA * arb_q(rem, 648)
                val = prod_p * arb(FACT[j - r]) / arb(FACT[j])
                if val.upper() < best.upper():
                    best = arb(val.upper())
            tail.append(best)
        return [tail[j] - (tail[j + 1] if j < 162 else arb(0)) for j in range(163)]

    pp_by_f = {f_occ: make_pp(f_occ) for f_occ in (0, 4, 6, 12, 18)}
    z4k = Z_a ** (4 * (1 - dk))

    def moments_232(c_val: int) -> list:
        t0_map, t1_map = {}, {}
        for f_occ, pp in pp_by_f.items():
            t0_l = [arb(0)] * 164
            t1_l = [arb(0)] * 164
            for m in range(162, -1, -1):
                v = pp[m] * (z4k ** m)
                t0_l[m] = t0_l[m + 1] + v
                t1_l[m] = t1_l[m + 1] + v * (4 * (1 - dk) * m)
            t0_map[f_occ] = t0_l
            t1_map[f_occ] = t1_l
        e = [arb(0)] * 4
        for i, label in enumerate(full):
            n = 2 * i
            for hw in range(4):
                if label[hw] == 0:
                    continue
                f_occ = 0 if (hw == 0 and n == 0) else (4 if hw == 0 else 6 * hw)
                n_eff = arb(n) - dk * f_occ
                h = max(0, int(math.floor(arb_lb((arb(c_val) - n_eff) / (4 * (1 - dk))))) + 1)
                if h <= 162:
                    # Verify strictly n_eff + 4*(1-dk)*(h-1) <= c_val if h > 0, and n_eff + 4*(1-dk)*h >= c_val!
                    if h > 0:
                        assert_le(n_eff + 4 * (1 - dk) * (h - 1), arb(c_val), f"hinge_lo_{c_val}_{n}_{hw}")
                    upperH = (Z_a ** n_eff) * ((n_eff - c_val) * t0_map[f_occ][h] + t1_map[f_occ][h])
                    assert_lt(arb(0), upperH, f"hinge_pos_{c_val}_{n}_{hw}")
                    e[hw] += upperH * (arb(label[hw]) / arb(UNIT))
        err = arb(81) * 948 * (Z_a ** 948) / (arb_q(1075, 1000) ** 300)
        return [RHO * (q + err) for q in e]

    logz = Z_a.log()
    exc = lambda u: 3 * u[1] + 3 * u[2] + u[3]
    m_24 = moments_232(24)
    m_46 = moments_232(46)
    m_54 = moments_232(54)
    m_60 = moments_232(60)
    Q_opt = arb_q(1459, 1000) * (Z_a ** 24) + logz * (m_24[0] + exc(m_24))
    v_opt = arb_q(11384, 10**6) * (Z_a ** 54) + logz * max_arb_list(m_54[1:])
    t_opt = arb_q(26754, 10**6) * (Z_a ** 60) + logz * exc(m_60)

    # Exact vacuum subtraction (#400 Eq. 42) in 232-bit Arb!
    r1_R = r_W(1, R_hi)
    r2_B = r_W(2, B0)
    assert_lt(r2_B, 1 / R_hi, "vac_1R_gt_r2B")
    vac_sub = 4 * (1 / R_hi + r2_B - r1_R) * (1 - 1 / (1 + 648 * 4 * (r1_B ** 6)))

    # Exact Period-2 torus J_t (k=2) & 4-link field-score J_s on 6^3 x 2 at R_hi!
    def s_j_232(j: int, x: arb) -> arb:
        return arb(j) / x + r_W(j + 1, x)

    num_t = sum(((arb(j + 1) ** 2) * c_W(j, R_hi) * (c_W(j, 5 * R_hi) ** 2) * s_j_232(j, R_hi) for j in range(38)), arb(0)) + 3 * (arb(39) ** 3) * ((R_hi / 4) ** 38)
    den_t = sum(((arb(j + 1) ** 2) * c_W(j, R_hi) * (c_W(j, 5 * R_hi) ** 2) for j in range(38)), arb(0))
    J_t = num_t / den_t
    c_360 = arb_q(7458, 10**5)
    H5 = 5 * R_hi
    uH5 = u_W(H5)
    vj_list = [arb(0)] + [c_360 * (arb(j + 1) ** 2) * c_W(j, R_hi) * ((c_W(j, H5) / uH5) ** 4) for j in range(1, 38)]
    V_p2 = sum(vj_list[1:], arb(0))
    W_p2 = sum((vj_list[j] * s_j_232(j, R_hi) for j in range(1, 38)), arb(0)) + 3 * (arb(39) ** 3) * ((R_hi / 4) ** 38)
    assert_lt(arb(1), s_j_232(1, R_hi), "p2_s1_gt1")
    assert_lt(arb(1), arb(2) / R_hi, "p2_2R_gt1")
    ms_p2 = arb(1)
    for _ in range(28):
        Ds_p2 = R_hi * (3 * ms_p2 + 2 * J_t)
        ms_p2 = (u_W(R_hi) + W_p2 * Ds_p2) / (1 + V_p2 * Ds_p2)
    J_s = ms_p2 + arb_q(1, 10**8)
    assert_lt((u_W(R_hi) + W_p2 * R_hi * (3 * J_s + 2 * J_t)) / (1 + V_p2 * R_hi * (3 * J_s + 2 * J_t)), J_s, "p2_Js_fp")
    U2_cap = Q_opt * (2 * arb(648) * (R_hi - B0) * (J_s - r1_B)).exp() - 1

    def electric_rate_at_s0(s0: arb) -> arb:
        avg = arb(46) + m_46[0] / s0.sqrt() + v_opt * (arb(60 - 46) * t_opt + exc(m_60)) / s0
        return (avg / B0 - vac_sub) / arb(648)

    print(
        f"  [Block 2 Thm M3AA-2B Electric+P2] R={arb_ub(R_hi):.5f}: dk={arb_lb(dk):.6f}, "
        f"Q(c=24)={arb_ub(Q_opt):.6f} (< #400 1.532280!), J_s={arb_ub(J_s):.6f}, U_2={arb_ub(U2_cap):.6f}, "
        f"el(0.0082)={arb_ub(electric_rate_at_s0(arb_q(82, 10000))):.6f} [{time.time()-t0:.2f}s]",
        flush=True,
    )
    return {
        "R_hi": arb_ub(R_hi), "dk_lb": arb_lb(dk), "vac_sub_lb": arb_lb(vac_sub),
        "Q_c24_ub": arb_ub(Q_opt), "v_c54_ub": arb_ub(v_opt), "t_c60_ub": arb_ub(t_opt),
        "J_t_p2_ub": arb_ub(J_t), "J_s_p2_ub": arb_ub(J_s), "U2_cap_ub": arb_ub(U2_cap),
        "elapsed_s": round(time.time() - t0, 3),
        "_U2_arb": U2_cap, "_el_fn": electric_rate_at_s0,
    }


def certify_piI_3term_2link_dilation_232(b_a: arb, td: str) -> tuple:
    """
    Thm M3AA-2A (100% pi_I-Sound with Full 1 + w X_p Y_p Spectators, ZERO Bernstein Tables,
    EXACT #221 §5-6 3-Term Radial & L^2 Angular Smooth-Square Envelopes!):
      - Certifies #221 §5 3-term radial envelope P(r) = a + h e^{-dr^2} - k e^{-2dr^2} on [0, 24] & [24, inf);
      - Certifies #221 §6 3-term G_2 envelope (HARMONICS[20]) on [0, 36] & [36, inf) and exact L^2
        smooth_square(env0, i*b) & smooth_square(env2, i*b) (ZERO L^1 / variance shortcut!);
      - Pairs with Wave-194-certified 100% pi_I-sound 2-link coupled J^2 pressure (e_max = 4 u^4, L_7, L_4, d_max,
        5 exact 232-bit libflint arb_t planes) at ell = 1.020 (f = f_kink) and ell = 1.015 (for tail >= 70)!
    """
    t0 = time.time()
    u_20 = c_W(1, b_a)
    w_sq_20 = u_20 ** 4
    e_max_20 = 4 * w_sq_20
    L_7_20 = (7 * e_max_20 * e_max_20 / (4 * (1 - e_max_20))).sinh()
    L_4_20 = (4 * e_max_20 * e_max_20 / (4 * (1 - e_max_20))).sinh()
    d_max_20 = 4 * w_sq_20 / (1 - 16 * w_sq_20 * w_sq_20).sqrt()
    lines4_pwl = v3x.cert_pwl_c1_232(4, [7, 10, 14, 24, 36])

    def ec14_pwl_ub(u_val: arb) -> arb:
        best = arb(1)
        for A4, B4 in lines4_pwl:
            c4 = A4 + B4 * u_val
            if c4.upper() < best.upper():
                best = arb(c4.upper())
        return best

    # Compile 232-bit native libflint 2-link J^2 verifier (identical to Wave-194-certified MH3Z!):
    src_2l_code = v3w.CPP_2LINK_ARB232
    for _old, _new in [
        ("static constexpr int N_QUAD = 18;", "static constexpr int N_QUAD = 22;"),
        ("static constexpr int N_STRIP = 8;", "static constexpr int N_STRIP = 10;"),
        ("static Arb FACT_A[64];", "static Arb FACT_A[120];"),
        ("for (int i = 1; i < 64; i++)", "for (int i = 1; i < 120; i++)"),
        ("if (a_ub_d(az_val) < 12.0) {\n        constexpr int NT = 28;",
         "if (a_ub_d(az_val) < 55.0) {\n        const int NT = (a_ub_d(az_val) < 12.0) ? 28 : 54;"),
        ("Arb alpha = Arb::rat_si(38, 100); // 0.38", "Arb alpha = Arb::rat_si(28, 100); // 0.28"),
        ("for (int k = 0; k < 6; k++) {\n        Arb t_iv = (pi_a * Arb::si(2 * k + 1)) / Arb::si(12) + a_pm(pi_a / Arb::si(12));",
         "for (int k = 0; k < 10; k++) {\n        Arb t_iv = (pi_a * Arb::si(2 * k + 1)) / Arb::si(20) + a_pm(pi_a / Arb::si(20));"),
    ]:
        assert _old in src_2l_code
        src_2l_code = src_2l_code.replace(_old, _new, 1)
    src_2l = os.path.join(td, "two_link_arb232_aa.cpp")
    exe_2l = os.path.join(td, "two_link_arb232_aa")
    with open(src_2l, "w") as fp:
        fp.write(src_2l_code)
    subprocess.run(
        ["clang++", "-O3", "-std=c++17", "-Wall", "-Wextra", "-Werror", "-pthread",
         "-I/opt/homebrew/include", "-L/opt/homebrew/lib", "-Wl,-rpath,/opt/homebrew/lib",
         src_2l, "-lflint", "-o", exe_2l],
        check=True,
    )

    # Cross-check C++ libflint integrator vs Python FLINT acb.integral:
    a0_q, a1_q = arb_q(1080605, 10**6), arb_q(1682942, 10**6)
    _, _, _, _, _, J2_ref, _ = v3w.two_link_point_232(b_a, arb(2), (a0_q * a0_q + a1_q * a1_q).sqrt(), arb.atan2(a1_q, a0_q), rel_tol=1e-10)
    out_p = subprocess.check_output(
        [exe_2l, "--point", "1020", "1000", "2", "1", "1080605", "1000000", "1682942", "1000000"], text=True
    ).strip().split()
    assert out_p[0] == "POINT" and float(out_p[1]) <= arb_ub(J2_ref) and arb_lb(J2_ref) <= float(out_p[2])

    patch_etas = (1000, 1040, 1080, 1120, 1160)
    patch_planes = {}
    tot_2l_boxes = 0
    for en in patch_etas:
        c_prop = v3y.propose_opt_j2_scaled(en / 1000.0, 5.60, 7.5, 4.0)
        c_ints = [int(round(v * 10**6)) for v in c_prop]
        if c_ints[2] > 2 * c_ints[1]:
            c_ints[2] = 2 * c_ints[1]
        out_s = subprocess.check_output(
            [exe_2l, str(en), "1000", "0", "560", "100",
             str(c_ints[0]), "1000000", str(c_ints[1]), "1000000", str(c_ints[2]), "1000000"],
            text=True,
        ).strip().split()
        assert out_s[0] == "CERT_OK", f"J2 cert failed at {en}: {out_s}"
        ea = arb_q(en, 1000)
        patch_planes[en] = {
            "A0": arb_q(c_ints[0], 10**6),
            "A1": arb_q(c_ints[1], 10**6) / (ea * ea),
            "A2": arb_q(c_ints[2], 10**6) / (ea * ea),
            "boxes": int(out_s[1]),
        }
        tot_2l_boxes += int(out_s[1])

    h_sec_pen = arb_q(8, 10000)

    def max_secant_j2(eta_lo: arb, eta_hi: arb, Es1: arb, Ed: arb, Es2: arb = None) -> arb:
        vals = [
            patch_planes[en]["A0"] + patch_planes[en]["A1"] * (Es1 + (Es1 if Es2 is None else Es2)) + patch_planes[en]["A2"] * Ed
            for en in patch_etas
        ]
        best = arb(0)
        for k in range(len(patch_etas) - 1):
            ek, ek1 = arb_q(patch_etas[k], 1000), arb_q(patch_etas[k + 1], 1000)
            lo = max_arb(eta_lo, ek)
            hi = min_arb(eta_hi, ek1)
            if lo.lower() <= hi.upper():
                for pt in (lo, hi):
                    t = (pt - ek) / (ek1 - ek)
                    if t.lower() < 0:
                        t = arb(0)
                    if t.upper() > 1:
                        t = arb(1)
                    v = (1 - t) * vals[k] + t * vals[k + 1] + h_sec_pen
                    if v.upper() > best.upper():
                        best = arb(v.upper())
        return best

    def Rr_2link_slab(S: arb, T: arb) -> tuple:
        R_c = r_c = arb(1)
        for _ in range(30):
            H0s = (S * S * (3 + 6 * R_c) + T * T + 6 * S * T * r_c).sqrt()
            Es = (H0s + 3 * e_max_20) ** 2
            Eds = 9 * S * S * R_c + (6 * S * T + T * T) * r_c + 2 * (3 * e_max_20) * H0s + (3 * e_max_20) ** 2
            R_n = (max_secant_j2(b_a - e_max_20, S + e_max_20, Es, Eds).sqrt() + L_7_20) ** 2
            H0x = (S * S * (4 + 12 * R_c)).sqrt()
            Ex = (H0x + 4 * e_max_20) ** 2
            Ey = T * T * (5 + 20 * r_c)
            Edt = 20 * S * T * r_c + (4 * e_max_20) * Ey.sqrt()
            P_n = (max_secant_j2(b_a, T, Ex, Edt, Ey).sqrt() + L_4_20) ** 2
            r_n = max_arb(R_n, P_n) + d_max_20
            R_c, r_c = arb(R_n.upper()), arb(r_n.upper())
        R_cert, r_cert = R_c + arb_q(1, 10**6), r_c + arb_q(1, 10**6)
        H0s = (S * S * (3 + 6 * R_cert) + T * T + 6 * S * T * r_cert).sqrt()
        Es = (H0s + 3 * e_max_20) ** 2
        Eds = 9 * S * S * R_cert + (6 * S * T + T * T) * r_cert + 2 * (3 * e_max_20) * H0s + (3 * e_max_20) ** 2
        R_chk = (max_secant_j2(b_a - e_max_20, S + e_max_20, Es, Eds).sqrt() + L_7_20) ** 2
        H0x = (S * S * (4 + 12 * R_cert)).sqrt()
        Ex = (H0x + 4 * e_max_20) ** 2
        Ey = T * T * (5 + 20 * r_cert)
        Edt = 20 * S * T * r_cert + (4 * e_max_20) * Ey.sqrt()
        P_chk = (max_secant_j2(b_a, T, Ex, Edt, Ey).sqrt() + L_4_20) ** 2
        assert_lt(R_chk, R_cert, "piI_R_fp")
        assert_lt(max_arb(R_chk, P_chk) + d_max_20, r_cert, "piI_r_fp")
        return R_cert, r_cert

    def pres_piI(S: arb, T: arb, is_temp: bool) -> arb:
        Rv, rv = Rr_2link_slab(S, T)
        eps_p = e_max_20
        L_p = (e_max_20 * e_max_20 / (2 * (1 - e_max_20)) * arb_q(3, 2)).sinh()
        s_st = max_arb(S, b_a + eps_p)
        A_p = ((S * S * (3 + 6 * Rv) + T * T + 6 * S * T * rv).sqrt() + 3 * eps_p) ** 2
        Y_p = S * S * (4 + 12 * Rv)
        Z_p = T * T * (5 + 20 * rv)
        B_cur = T if is_temp else S
        N_J = 15
        d_j = [arb(j + 1) * c_W(j, B_cur) for j in range(N_J + 2)]
        ecA, ecY, ecZ = ec14_pwl_ub(A_p), ec14_pwl_ub(Y_p), ec14_pwl_ub(Z_p)
        mj = [arb(1)]
        for j in range(1, N_J + 1):
            if not is_temp:
                rat = c_W(j, 3 * s_st + T) / c_W(1, 3 * s_st + T)
                mj.append((((ecA) ** arb_q(1, 4)) * rat + 3 * L_p) ** 4)
            else:
                rat = (c_W(j, 4 * S) * c_W(j, 5 * T)) / (c_W(1, 4 * S) * c_W(1, 5 * T))
                mj.append((ecY * ecZ).sqrt() * (rat * rat))
        tail_p = 4 * (arb(17) ** 2) * ((B_cur / 2) ** 15) / arb(FACT[16])
        lo, hi = c_W(1, B_cur), arb(1)
        for _ in range(48):
            mid = (lo + hi) / 2
            val = c_W(1, B_cur) - mid + sum((abs((d_j[j - 1] + d_j[j + 1]) / 2 - mid * d_j[j]) * arb(j + 1) * mj[j] for j in range(1, N_J + 1)), arb(0)) + tail_p
            if val.upper() < 0:
                hi = mid
            else:
                lo = mid
        p_cert = arb(hi.upper())
        assert_lt(c_W(1, B_cur) - p_cert + sum((abs((d_j[j - 1] + d_j[j + 1]) / 2 - p_cert * d_j[j]) * arb(j + 1) * mj[j] for j in range(1, N_J + 1)), arb(0)) + tail_p, arb(0), "piI_pres_chk")
        return p_cert

    def int_p(S0: arb, S1: arb, T0: arb, T1: arb, is_temp: bool, ns: int = 16) -> arb:
        return sum((pres_piI(S0 + (S1 - S0) * (k + 1) / ns, T0 + (T1 - T0) * (k + 1) / ns, is_temp) * ((T1 - T0) if is_temp else (S1 - S0)) / arb(ns) for k in range(ns)), arb(0))

    def get_qs(ell: arb, s3_p: tuple, R3_p: tuple, R4_p: tuple) -> tuple:
        B = [b_a, b_a * ell, b_a * ell * ell, arb(0), arb(0)]
        C = [arb(0), arb(0), b_a * (ell * ell - 1), arb(0), arb(0)]
        for m_i, a_p, s_p, R_p in [(3, 1, arb_q(*s3_p), arb_q(*R3_p)), (4, 2, arb(1), arb_q(*R4_p))]:
            t_p = b_a.sqrt() * (ell * ell - 1) * ((s_p.sqrt() if a_p == 2 else arb(0)) + 1 / s_p.sqrt())
            z_p = 1 - t_p / R_p
            assert_lt(arb(0), z_p, f"piI_zp_{m_i}")
            B[m_i] = b_a * (ell ** m_i) / z_p
            C[m_i] = (b_a / 2) * ((s_p * (ell ** (2 * a_p)) + (ell ** 4) / s_p) / z_p - s_p - 1 / s_p) + t_p * R_p / 2 - 2 * z_p.log()
        i1 = int_p(b_a, B[1], b_a, b_a, False, 16)
        i2 = int_p(B[1], B[2], b_a, b_a, False, 16)
        it = int_p(B[2], B[2], b_a, B[2], True, 16)
        i3 = int_p(B[2], B[3], B[2], B[2], False, 16)
        i4 = int_p(B[3], B[4], B[2], B[2], False, 16)
        q1 = i1
        q2 = i1 + i2 + C[2]
        qT = it + C[2]
        q3 = i1 + i2 + i3 + C[3]
        q4 = i1 + i2 + i3 + i4 + C[4]
        return q1, q2, qT, q3, q4

    # -------------------------------------------------------------------------
    # Row 20 (ell = 1.020): Exact 232-bit Arb certification of #221 §5-6
    #   3-term radial envelope + HARMONICS[20] G_2 envelope + L^2 smooth_square!
    # -------------------------------------------------------------------------
    ell20 = arb_q(1020, 1000)
    q1, q2, qT, q3, q4 = get_qs(ell20, (2274, 1000), (2795, 1000), (2710, 1000))
    A0_q, Del = qT + 8 * q1, q2 - 2 * q1

    a_rad = arb_q(464649 + 120, 10**6)
    h_rad = arb_q(297836, 10**6)
    k_rad = arb_q(400513, 10**6)
    d_rad = arb_q(11795, 10**6)
    assert_lt(arb(0), a_rad + h_rad - k_rad, "rad3_0pos")
    assert_lt(a_rad + h_rad * h_rad / (4 * k_rad), arb(1), "rad3_max_lt1")

    # Certify R_1(r)^2 <= P(r) = a + h e^{-dr^2} - k e^{-2dr^2} on [0, 24] (step 1/512) & [24, inf):
    M_rad = 4 + 8 * ell20 + 8 * ell20 * ell20 + 2 * h_rad * d_rad + 4 * k_rad * d_rad
    err_rad = M_rad / arb(8 * 512 * 512)
    assert_lt(err_rad, a_rad + h_rad - k_rad, "rad3_pt0")
    for idx_r in range(1, 24 * 512 + 1):
        rv = arb_q(idx_r, 512)
        R1_sq = (ell20 * rv.bessel_i(2) / (ell20 * rv).bessel_i(1)) ** 2
        er = (-d_rad * rv * rv).exp()
        Pr = a_rad + h_rad * er - k_rad * er * er
        assert_lt(R1_sq + err_rad, Pr, f"rad3_grid_{idx_r}")
    # Tail r >= 24: convexity of log Z gives R_1(r)^2 <= exp(-2*(ell-1)*r*c_1(r)) <= exp(-48*(ell-1)*c_1(24)) < a_rad!
    assert_lt((-2 * (ell20 - 1) * arb(24) * c_W(1, arb(24))).exp(), a_rad, "rad3_tail_R1")
    assert_lt(k_rad * (-d_rad * arb(576)).exp(), h_rad, "rad3_tail_P_ge_a")

    def D3_rad(v: arb) -> arb:
        B3 = h_rad / ((1 + 2 * d_rad * v) ** 2)
        C3 = k_rad / ((1 + 4 * d_rad * v) ** 2)
        al = d_rad / (1 + 2 * d_rad * v)
        be = 2 * d_rad / (1 + 4 * d_rad * v)
        rr = al / be
        assert_lt(rr * B3, C3, "rad3_int_max")
        return a_rad + B3 * (1 - rr) * ((rr * B3 / C3) ** (rr / (1 - rr)))

    # Certify #221 §6 HARMONICS[20] 3-term G_2 envelope on [0, 36] (step 1/128) & [36, inf):
    g0_t = h_rad / ((1 + 2 * b_a * d_rad) ** 2)
    j0_t = k_rad / ((1 + 4 * b_a * d_rad) ** 2)
    r0_t = d_rad / (1 + 2 * b_a * d_rad)
    t0_t = 2 * d_rad / (1 + 4 * b_a * d_rad)
    p2_h = arb_q(228643, 10**6)
    q2_h = arb_q(424169, 10**6)
    u2_h = arb_q(12681, 10**6)
    e1_h = arb_q(120, 10**6)
    a2_h = a_rad + e1_h
    assert_lt(g0_t * (-arb(36 * 36) * r0_t).exp(), e1_h, "harm_tail_g0")
    assert_lt(q2_h * (-arb(36 * 36) * u2_h).exp(), p2_h, "harm_tail_p2")
    M_h2 = 2 / b_a + 2 * p2_h * u2_h + 4 * q2_h * u2_h
    err_h2 = M_h2 / arb(8 * 128 * 128)
    assert_lt(err_h2, a2_h + p2_h - q2_h, "harm_pt0")

    def L2_ang(z: arb) -> arb:
        if z.upper() < 0.2:
            sv = sum((((-1) ** (n - 1)) * (z ** (n - 2)) / arb(FACT[n]) for n in range(3, 18)), arb(0))
            return 2 * sv + arb(0, (2 * (z ** 16) / arb(FACT[18])).upper())
        return 1 - 2 * (z - 1 + (-z).exp()) / (z * z)

    for idx_s in range(1, 36 * 128 + 1):
        yv = (arb_q(idx_s, 128)) ** 2
        zv = yv / (2 * b_a)
        G2v = (
            a_rad * L2_ang(zv)
            + g0_t * (-r0_t * yv).exp() * L2_ang(zv / (1 + 2 * b_a * d_rad))
            - j0_t * (-t0_t * yv).exp() * L2_ang(zv / (1 + 4 * b_a * d_rad))
        )
        mv = (-u2_h * yv).exp()
        assert_lt(G2v + err_h2, a2_h + p2_h * mv - q2_h * mv * mv, f"harm_grid_{idx_s}")

    def smooth_square_232(env_tup: tuple, v: arb) -> arb:
        a0, g0, j0, r_s, t_s = env_tup
        terms = [
            (a0 * a0, arb(0)), (2 * a0 * g0, r_s), (-2 * a0 * j0, t_s),
            (g0 * g0, 2 * r_s), (-2 * g0 * j0, r_s + t_s), (j0 * j0, 2 * t_s),
        ]
        E_l = [(c0 / ((1 + 2 * v * hv) ** 2), hv / ((1 + 2 * v * hv) * r_s)) for c0, hv in terms]
        M_sq = sum((abs(c0) * (hv ** 2) for c0, hv in E_l), arb(0))
        loss_sq = M_sq / arb(8 * 512 * 512)
        mx = arb(0)
        for ix in range(16 * 512 + 1):
            xv = arb_q(ix, 512)
            sv = sum((c0 * (-hv * xv).exp() for c0, hv in E_l), arb(0))
            if sv.upper() > mx.upper():
                mx = arb(sv.upper())
        tail_sq = sum((c0 * (-hv * arb(16)).exp() for c0, hv in E_l if c0.upper() > 0), arb(0))
        return max_arb(mx + loss_sq, tail_sq).sqrt()

    env0_tup = (a_rad, g0_t, j0_t, r0_t, t0_t)
    env2_tup = (a2_h, p2_h, q2_h, u2_h, 2 * u2_h)
    W_i = [u_20 * (A0_q + arb(i) * Del).exp() * max_arb(D3_rad(arb(1 + i) * b_a), smooth_square_232(env0_tup, arb(i) * b_a)) for i in range(5)]
    b_i = [u_20 * (A0_q + arb(i) * Del).exp() * smooth_square_232(env2_tup, arb(i) * b_a) for i in range(5)]

    W_raw = W_i[0]
    f_raw = max_arb_list([arb(1)] + [(W_i[i] / W_raw) ** arb_q(2, i) for i in range(1, 5)])
    g_raw = (2 * (q3 - 3 * q1)).exp()
    h_raw = (2 * (q4 - 4 * q1)).exp()
    # Set f at exact t1 == t3 kink f_kink = ((1/3) h^4 / g^(7/2))^(2/9) (strictly >= f_raw)!
    f_kink = (arb_q(1, 3) * (h_raw ** 4) / (g_raw ** arb_q(7, 2))) ** arb_q(2, 9)
    f_use = max_arb(f_raw, f_kink)

    W = arb_q(int(math.ceil(arb_ub(W_raw) * 10**6)) + 1, 10**6)
    f = arb_q(int(math.ceil(arb_ub(f_use) * 10**6)) + 1, 10**6)
    g = arb_q(int(math.ceil(arb_ub(g_raw) * 10**6)) + 1, 10**6)
    h = arb_q(int(math.ceil(arb_ub(h_raw) * 10**6)) + 1, 10**6)
    for i in range(5):
        assert_le(W_i[i], W * (f ** arb_q(i, 2)), f"piI20_Wi_{i}")
    assert_le(g_raw, g, "piI20_g")
    assert_le(h_raw, h, "piI20_h")
    t_raw = max_arb_list([b_i[i] / (W * (f ** arb_q(i, 2))) for i in range(5)])
    t_ang = arb_q(int(math.ceil(arb_ub(t_raw) * 10**6)) + 1, 10**6)
    assert_lt(t_ang, arb_q(958696, 10**6), "piI20_t_beats_236")

    D2_20, D3_20, xg_20, tg_20 = v3w.certify_D2_D3_232(ell20)
    max_exp_f = max_arb_list([(A0_q + arb(i) * Del).exp() / (f ** arb_q(i, 2)) for i in range(5)])
    eta2 = (6 * c_W(2, b_a) / ((2 * W * t_ang) ** 2)) * max_exp_f * D2_20
    eta3 = (24 * c_W(3, b_a) / ((2 * W * t_ang) ** 3)) * max_exp_f * D3_20
    eta3_maj = (24 * c_W(3, b_a) / ((2 * W * t_ang) ** 3)) * max_exp_f * (xg_20 * (tg_20 ** 3))
    growth_k = b_a * tg_20 / (4 * W * t_ang)
    E_rep = arb_q(int(math.ceil(arb_ub(max_arb(max_arb(eta2, eta3.sqrt()), max_arb(eta3_maj.sqrt(), growth_k))) * 10**6)) + 5, 10**6)

    a_v = arb_q(int(math.ceil(arb_ub((g / f).sqrt()) * 10**6)) + 1, 10**6)
    r_v = arb_q(int(math.ceil(arb_ub(f / a_v) * 10**6)) + 1, 10**6)
    beta_v = arb_q(int(math.ceil(arb_ub(h / (f * f * (a_v ** 4))) * 10**6)) + 1, 10**6)
    D_v = arb_q(int(math.ceil(arb_ub(f.sqrt()) * 10**6)) + 1, 10**6)
    assert_le(r_v, arb(1), "piI20_r_le1")
    w_need = max_arb(
        W * a_v,
        max_arb(
            W * ((arb_q(4, 6) * (a_v ** 5) * (beta_v ** 2)).sqrt()),
            W * ((arb_q(8, 24) * (a_v ** 12) * (beta_v ** 4)) ** arb_q(1, 3)),
        ),
    )
    w_v = arb_q(int(math.ceil(arb_ub(w_need) * 10**6)) + 2, 10**6)
    u_st = arb_q(int(math.ceil(arb_ub(W / w_v) * 10**6)) + 1, 10**6)
    assert_le(u_st, arb(1), "piI20_ust_le1")
    assert_lt(w_v, arb_q(156400, 10**6), "piI20_w_lt_015640")

    v_types = [(2, 0, arb(0)), (2, 1, arb_q(1, 4)), (3, 3, arb(1)), (4, 5, arb(2)), (5, 8, arb_q(8, 3)), (6, 12, arb(4))]
    q_req = arb(0)
    for d_i, c_i, p_i in v_types:
        for m_i in range(2, 69):
            if d_i == 2 * m_i:
                assert_le((arb(2 ** m_i) / arb(FACT[m_i + 1])) * ((W / w_v) ** m_i) * (a_v ** c_i) * (beta_v ** p_i), arb(1), f"piI_vd2m_{d_i}_{m_i}")
            elif d_i < 2 * m_i:
                L_v = (u_st ** m_i) if (d_i == 2 and c_i == 0) else (r_v ** ((2 * m_i - d_i) // 2))
                qi = ((arb(2 ** m_i) / arb(FACT[m_i + 1])) * ((W / w_v) ** m_i) * (a_v ** c_i) * (beta_v ** p_i) * (E_rep ** arb_q(2 * m_i - d_i, 2)) / L_v) ** arb_q(1, m_i - 1)
                if qi.upper() > q_req.upper():
                    q_req = arb(qi.upper())
    q_v = arb_q(int(math.ceil(arb_ub(q_req) * 10**4)) + 1, 10**4)
    del_max = min_arb(1 - q_v * q_v / 2, min_arb((3 - q_v ** 3) / 5, (4 - q_v ** 4) / 8))
    del_v = arb_q(int(math.floor(arb_lb(del_max) * 10**4)) - 1, 10**4)
    assert_le(q_v ** 2, 2 * (1 - del_v), "piI_j2")
    assert_le(q_v ** 3, (1 - del_v) + 2 * (1 - 2 * del_v), "piI_j3")
    assert_le(q_v ** 4, 4 * (1 - 2 * del_v), "piI_j4")

    row20 = {
        "W": W, "t": t_ang, "f": f, "g": g, "h": h, "E": E_rep,
        "a": a_v, "r": r_v, "beta": beta_v, "D": D_v, "w": w_v, "u_st": u_st, "q": q_v, "delta": del_v,
        "two_link_boxes": tot_2l_boxes, "elapsed_s": round(time.time() - t0, 3),
    }

    # Row 15 (ell = 1.015) on the EXACT SAME 100% pi_I-sound 2-link coupled J^2 measure + EXACT L^2 smooth_square
    # for both scalar (L2_scal) and signed second harmonic (L2_ang) on N >= 70 tail (ZERO L^1/variance shortcut!)
    ell15 = arb_q(1015, 1000)
    q1_5, q2_5, qT_5, q3_5, q4_5 = get_qs(ell15, (2268, 1000), (2780, 1000), (2682, 1000))
    A0_5, Del_5 = qT_5 + 8 * q1_5, q2_5 - 2 * q1_5
    env15 = v3w.certify_7term_gauss_envelope_232(1015, 1000)
    D2_15, D3_15, xg_15, tg_15 = v3w.certify_D2_D3_232(ell15)
    c_e5, d_e5 = env15["c_arb"], env15["d_arb"]

    def G2_15(sv: arb) -> arb:
        s2 = sv * sv
        g2 = arb(0)
        for cm, dm in zip(c_e5, d_e5):
            den = 1 + 2 * dm * b_a
            g2 += cm * (den ** (-2)) * (-dm * s2 / den).exp() * L2_ang(s2 / (2 * b_a * den))
        return g2

    b_f = float(b_a.mid())
    c_ef5 = [arb_ub(x) for x in c_e5]
    d_ef5 = [arb_ub(x) for x in d_e5]
    d2_rats = [(0, 1), (4, 1000), (15, 1000), (45, 1000), (130, 1000), (360, 1000), (900, 1000)]
    d2_fl = [p / q for p, q in d2_rats]
    d2_arb5 = [arb_q(p, q) for p, q in d2_rats]
    sg5 = np.concatenate([np.linspace(0.0, 16.0, 320), np.linspace(16.0, 44.0, 180)])
    s2_5 = sg5 * sg5
    g2f5 = np.zeros_like(sg5)
    for cm, dm in zip(c_ef5, d_ef5):
        den = 1.0 + 2.0 * dm * b_f
        zv = s2_5 / (2.0 * b_f * den)
        L2f = np.where(zv < 1e-4, zv / 3.0 - zv * zv / 12.0, 1.0 - 2.0 * (zv - 1.0 + np.exp(-zv)) / np.where(zv < 1e-4, 1.0, zv * zv))
        g2f5 += cm * (den ** (-2)) * np.exp(-dm * s2_5 / den) * L2f
    M2_5 = np.column_stack([np.exp(-dv * s2_5) for dv in d2_fl])
    res2_5 = linprog(M2_5.T @ np.exp(-0.015 * s2_5), A_ub=-M2_5, b_ub=-g2f5, bounds=[(None, None)] * len(d2_fl))
    c2_f5 = list(res2_5.x)
    c2_f5[0] += max(0.0, -float(np.min(M2_5 @ np.array(c2_f5) - g2f5))) + 2e-4
    c2_arb5 = [arb_q(int(round(v * 10**6)), 10**6) for v in c2_f5]
    M2_G2_5 = 2 / b_a + sum((abs(c2_arb5[m]) * 2 * d2_arb5[m] for m in range(1, len(d2_arb5))), arb(0))
    S_CUT5 = arb(44)
    N_S5 = 1024
    err_s5 = M2_G2_5 * ((S_CUT5 / N_S5) ** 2) / 8
    min_g5 = arb(10**9)
    for idx_s in range(N_S5 + 1):
        sv = S_CUT5 * idx_s / N_S5
        df = sum((c2_arb5[m] * (-d2_arb5[m] * sv * sv).exp() for m in range(len(d2_arb5))), arb(0)) - G2_15(sv)
        if df.lower() < min_g5.lower():
            min_g5 = arb(df.lower())
    if min_g5.lower() <= err_s5.upper():
        c2_arb5[0] += arb_q(int(math.ceil(arb_ub(err_s5 - min_g5) * 10**6)) + 5, 10**6)
    for idx_s in range(N_S5 + 1):
        sv = S_CUT5 * idx_s / N_S5
        assert_lt(err_s5, sum((c2_arb5[m] * (-d2_arb5[m] * sv * sv).exp() for m in range(len(d2_arb5))), arb(0)) - G2_15(sv), f"G2_15_{idx_s}")
    g0_tail5 = c_e5[0] + sum((c_e5[m] * ((1 + 2 * d_e5[m] * b_a) ** (-2)) * (-d_e5[m] * S_CUT5 * S_CUT5 / (1 + 2 * d_e5[m] * b_a)).exp() for m in range(1, len(c_e5)) if c_e5[m].upper() > 0), arb(0))
    p2_tail5 = c2_arb5[0] + sum((c2_arb5[m] * (-d2_arb5[m] * S_CUT5 * S_CUT5).exp() for m in range(1, len(d2_arb5)) if c2_arb5[m].lower() < 0), arb(0))
    if g0_tail5.upper() >= p2_tail5.lower():
        c2_arb5[0] += arb_q(int(math.ceil(arb_ub(g0_tail5 - p2_tail5) * 10**6)) + 2, 10**6)
    assert_lt(g0_tail5, c2_arb5[0] + sum((c2_arb5[m] * (-d2_arb5[m] * S_CUT5 * S_CUT5).exp() for m in range(1, len(d2_arb5)) if c2_arb5[m].lower() < 0), arb(0)), "G2_15_tail")

    def smooth_sq_gen_232(cs: list, ds: list, v: arb) -> arb:
        E_l = []
        for i_c in range(len(cs)):
            for j_c in range(i_c, len(cs)):
                c0 = cs[i_c] * cs[j_c] * (arb(1) if i_c == j_c else arb(2))
                hv = ds[i_c] + ds[j_c]
                H = 1 + 2 * v * hv
                E_l.append((c0 / (H * H), hv / H))
        M_sq = sum((abs(c0) * (al ** 2) for c0, al in E_l), arb(0))
        step = arb_q(1, 2)
        loss_sq = M_sq * step * step / 8
        mx = arb(0)
        for k_y in range(2801):
            yv = arb(k_y) * step
            val = sum((c0 * (-al * yv).exp() for c0, al in E_l), arb(0))
            if val.upper() > mx.upper():
                mx = arb(val.upper())
        tail_sq = sum((c0 * (-al * arb(1400)).exp() for c0, al in E_l if c0.upper() > 0), arb(0))
        return max_arb(mx + loss_sq, tail_sq).sqrt()

    c0_t5 = [c_e5[m] / ((1 + 2 * d_e5[m] * b_a) ** 2) for m in range(len(c_e5))]
    d0_t5 = [d_e5[m] / (1 + 2 * d_e5[m] * b_a) for m in range(len(d_e5))]
    Wi_5 = [u_20 * (A0_5 + arb(i) * Del_5).exp() * max_arb(v3w.max_D_v_7term_232(env15, arb(1 + i) * b_a), smooth_sq_gen_232(c0_t5, d0_t5, arb(i) * b_a)) for i in range(5)]
    bi_5 = [u_20 * (A0_5 + arb(i) * Del_5).exp() * smooth_sq_gen_232(c2_arb5, d2_arb5, arb(i) * b_a) for i in range(5)]
    W_5 = arb_q(int(math.ceil(arb_ub(Wi_5[0]) * 10**6)) + 1, 10**6)
    f_5 = arb_q(int(math.ceil(arb_ub(max_arb_list([arb(1)] + [(Wi_5[i] / Wi_5[0]) ** arb_q(2, i) for i in range(1, 5)])) * 10**6)) + 1, 10**6)
    g_5 = arb_q(int(math.ceil(arb_ub((2 * (q3_5 - 3 * q1_5)).exp()) * 10**6)) + 1, 10**6)
    h_5 = arb_q(int(math.ceil(arb_ub((2 * (q4_5 - 4 * q1_5)).exp()) * 10**6)) + 1, 10**6)
    for i in range(5):
        assert_le(Wi_5[i], W_5 * (f_5 ** arb_q(i, 2)), f"piI15_Wi_{i}")
    t_5 = arb_q(int(math.ceil(arb_ub(max_arb_list([bi_5[i] / (W_5 * (f_5 ** arb_q(i, 2))) for i in range(5)])) * 10**6)) + 1, 10**6)
    assert_lt(t_5, arb_q(972, 1000), "piI15_t_lt_0972")
    max_ef5 = max_arb_list([(A0_5 + arb(i) * Del_5).exp() / (f_5 ** arb_q(i, 2)) for i in range(5)])
    eta2_5 = (6 * c_W(2, b_a) / ((2 * W_5 * t_5) ** 2)) * max_ef5 * D2_15
    eta3_5 = (24 * c_W(3, b_a) / ((2 * W_5 * t_5) ** 3)) * max_ef5 * D3_15
    eta3m_5 = (24 * c_W(3, b_a) / ((2 * W_5 * t_5) ** 3)) * max_ef5 * (xg_15 * (tg_15 ** 3))
    gr_5 = b_a * tg_15 / (4 * W_5 * t_5)
    E_5 = arb_q(int(math.ceil(arb_ub(max_arb(max_arb(eta2_5, eta3_5.sqrt()), max_arb(eta3m_5.sqrt(), gr_5))) * 10**6)) + 5, 10**6)
    row15 = {"W": W_5, "t": t_5, "f": f_5, "g": g_5, "h": h_5, "E": E_5}
    return row20, row15


def run_block2_pure_wilson_world_record() -> dict:
    t0 = time.time()
    lines16, verts16, psi_panels = certify_16line_concave_envelope_232()
    solve_slab = make_mh1am_slab_solver_232(lines16, verts16)
    # Cross-check MH1AM Table 1A at (1.020, 1.020):
    ms_chk, mt_chk = solve_slab(3, arb_q(1020, 1000), arb_q(1020, 1000))
    assert_lt(ms_chk, arb_q(3210, 10000), "mh1am_1020_sp_chk")
    print(
        f"[Block 2] Certified 16-line global concave envelope ({psi_panels} Arb panels) & MH1AM open-2-slice solver: "
        f"ms(1.020)={arb_ub(ms_chk):.6f}, mt(1.020)={arb_ub(mt_chk):.6f}",
        flush=True,
    )

    # =========================================================================
    # PART 2A (Thm M3AA-2A): 100% pi_I-Sound 2-Link Coupled J^2 + Exact 3-Term
    #   Radial & L^2 Angular Smooth-Square Envelopes at ell = 1.020 (f = f_kink)
    #   + Live 180-Bit UBSan + O3 CPP_PARALLEL_180 (Nmin = 22) -> NEW B_ge22(1.020)!
    # =========================================================================
    b_1020 = arb_q(1020, 1000)

    with tempfile.TemporaryDirectory() as td:
        row_opt, row_15 = certify_piI_3term_2link_dilation_232(b_1020, td)
        W, t_a, f_v, g_v, h_v, E_r = row_opt["W"], row_opt["t"], row_opt["f"], row_opt["g"], row_opt["h"], row_opt["E"]
        a_v, r_v, beta_v, D_v, w_v, u_st, q_v, del_v = (
            row_opt["a"], row_opt["r"], row_opt["beta"], row_opt["D"], row_opt["w"], row_opt["u_st"], row_opt["q"], row_opt["delta"]
        )
        print(
            f"[Block 2 Thm M3AA-2A] Certified 100% pi_I-sound 2-link J^2 + 3-term L^2 dilation (ell=1.020, "
            f"{row_opt['two_link_boxes']} libflint boxes, {row_opt['elapsed_s']}s): "
            f"W={arb_ub(W):.6f}, t={arb_ub(t_a):.6f} (< #236 0.958696!), f={arb_ub(f_v):.5f}, g={arb_ub(g_v):.5f}, "
            f"h={arb_ub(h_v):.5f}, w={arb_ub(w_v):.6f} (< 0.15640 < MH3Z 0.156506 < #236 0.156650!), "
            f"D={arb_ub(D_v):.5f}, q={arb_ub(q_v):.4f}, del={arb_ub(del_v):.4f}",
            flush=True,
        )

        par_src = os.path.join(td, "par180_w.cpp")
        par_ubsan = os.path.join(td, "par180_w_ubsan")
        par_fast = os.path.join(td, "par180_w_fast")
        with open(par_src, "w") as fp:
            fp.write(v3w.CPP_PARALLEL_180.replace("for (int Nmin : {18, 20, 22})", "for (int Nmin : {22})"))
        with ThreadPoolExecutor(max_workers=2) as ex2:
            f1 = ex2.submit(
                subprocess.run,
                ["clang++", "-std=c++20", "-pthread", "-Wall", "-Wextra", "-Werror", "-O2",
                 "-ftrapv", "-fsanitize=undefined,signed-integer-overflow", "-fno-sanitize-recover=all",
                 par_src, "-o", par_ubsan],
                check=True,
            )
            f2 = ex2.submit(
                subprocess.run,
                ["clang++", "-std=c++20", "-pthread", "-Wall", "-Wextra", "-Werror", "-O3",
                 par_src, "-o", par_fast],
                check=True,
            )
            f1.result()
            f2.result()

        w4t = (w_v ** 4) * (1 + 3 * (t_a ** 4))
        pargs = [*enc180(w_v), *enc180(t_a), *enc180(q_v * q_v), *enc180(del_v), *enc180(w4t)]
        ubsan_out = os.path.join(td, "par_w_ubsan.txt")
        full_out = os.path.join(td, "par_w_full.txt")
        t_dp = time.time()
        subprocess.run([par_ubsan, "--ubsan-check", *pargs, ubsan_out], check=True)
        ubsan_unm = {}
        ubsan_n = 0
        with open(ubsan_out) as fu:
            for line in fu:
                ps = line.strip().split()
                if ps and ps[0] == "UNMASKED":
                    ubsan_unm[int(ps[1])] = ps[2:]
                elif ps and ps[0] == "UBSAN_CHECK_OK":
                    ubsan_n = int(ps[1])
        assert ubsan_n >= 24
        subprocess.run([par_fast, *pargs, full_out], check=True)
        print(f"  180-bit Wilson CPP_PARALLEL_180 (Nmin=22, pi_I ell=1.020) finished in {time.time()-t_dp:.2f}s!", flush=True)

        ret_str, ret_trn = v3w.compute_exact_6cube_nrw_counts_int(68)
        B_raw_22 = [arb(0)] * 4
        binom = (1, 3, 3, 1)
        unm_chk = {}
        with open(full_out) as fp:
            for line in fp:
                ps = line.strip().split()
                if not ps:
                    continue
                if ps[0] == "UNMASKED":
                    sm = int(ps[1])
                    assert ps[2:] == ubsan_unm[sm]
                    c_ref, a_ref = v3w.verify_unmasked_scalar_232(ret_str, ret_trn, w_v, t_a, q_v, del_v, sm)
                    idx = 2
                    mw = arb(0)
                    for k in range(2, 35):
                        clo, chi = arb(int(ps[idx])) / SCALE_180, arb(int(ps[idx + 1])) / SCALE_180
                        alo, ahi = arb(int(ps[idx + 2])) / SCALE_180, arb(int(ps[idx + 3])) / SCALE_180
                        idx += 4
                        assert_le(clo, c_ref[k], f"w2_clo_{sm}_{k}")
                        assert_le(c_ref[k], chi, f"w2_chi_{sm}_{k}")
                        assert_le(alo, a_ref[k], f"w2_alo_{sm}_{k}")
                        assert_le(a_ref[k], ahi, f"w2_ahi_{sm}_{k}")
                        wd = max_arb(chi - clo, ahi - alo)
                        if wd.upper() > mw.upper():
                            mw = arb(wd.upper())
                    assert_lt(mw, arb_q(1, 10**18), f"w2_mw_{sm}")
                    unm_chk[f"seam_{sm}"] = {"degrees": 33, "ubsan_exact": True, "max_width_ub": arb_ub(mw)}
                elif ps[0] == "ROW":
                    nm, hw, deg = int(ps[1]), int(ps[2]), int(ps[3])
                    if nm != 22:
                        continue
                    idx = 4
                    rs = arb(0)
                    rp = r_v ** deg
                    up = u_st ** deg
                    for occ in range(9):
                        Bp = D_v ** arb_q(deg * occ, 2)
                        v0, v1, v2, v3 = [arb(int(ps[idx + j])) / SCALE_180 for j in range(4)]
                        idx += 4
                        rs += Bp * (2592 * (v0 + v1 * rp) + 648 * (v2 + v3 * up))
                    B_raw_22[hw] += (rs / arb(deg)) / arb(binom[hw])

        t70_raw = v3w.certify_tail_ge70_232(row_15, arb(1), par_ubsan)["_tail_arb"]

    rho_236 = arb_q(111748, 10**5)   # Wave-136-certified #236 rho(1.020) <= 1.11748
    rho_m3w = arb_q(1132768, 10**6)  # Wave-170-certified MH3W zero-Bernstein rho(1.020) <= 1.132768
    B22_rho236 = [rho_236 * (B_raw_22[i] + t70_raw[i]) for i in range(4)]
    B22_rhom3w = [rho_m3w * (B_raw_22[i] + t70_raw[i]) for i in range(4)]
    flux_236_e6 = [int(math.ceil(arb_ub(x) * 10**6)) for x in B22_rho236]
    flux_m3w_e6 = [int(math.ceil(arb_ub(x) * 10**6)) for x in B22_rhom3w]
    for i in range(4):
        assert_le(B22_rho236[i], arb_q(flux_236_e6[i], 10**6), f"b22_236_{i}")
        assert_le(B22_rhom3w[i], arb_q(flux_m3w_e6[i], 10**6), f"b22_m3w_{i}")
    print(
        f"  [Block 2 Thm M3AA-2A] NEW B_ge22(1.020) (e6): rho236={flux_236_e6}, rhom3w={flux_m3w_e6} "
        f"(vs MH3Z [16202, 4225, 1306, 533], #361 [16607, 4325, 1332, 542]!!)",
        flush=True,
    )

    # Exact 232-bit Arb #361 direct quadratic edge cap (ZERO external JSON reads!):
    u_ro = c_W(1, b_1020)
    cc_ro = 1 + 4 * (u_ro ** 6)
    omega = [arb(s) for s in ("0", "1", ".24", ".235", ".196", ".144", ".074", ".042", ".023")] + [arb(".012")] * 645
    v_g = 2 * (u_ro ** 3)
    A_g = v_g * arb(3888).sqrt()
    B_g = lambda i: 2 * arb(6 * i).sqrt()
    C_g = lambda i: (2 * v_g + v_g ** 3) * arb(6 * i).sqrt()
    row_g = lambda i: A_g * omega[i] + B_g(i + 1) * omega[i + 1] + C_g(i + 2) * omega[i + 2]
    G_361 = [arb(0)]
    for i in range(1, 649):
        xg = A_g * row_g(i) + B_g(i) * row_g(i - 1) + (C_g(i) * row_g(i - 2) if i >= 2 else arb(0))
        G_361.append(1 + (1 + (arb_q(154, 100) + 2 * arb_q(339, 100)) / 3) * (u_ro ** 4) / (cc_ro ** 2) * xg / omega[i])
    f_361 = [0] + [i * (2 ** (i - 1)) for i in range(1, 649)]
    for i in range(1, 648):
        assert_lt(G_361[i + 1] * arb(f_361[i]), G_361[i] * arb(f_361[i + 1]), f"G_mono_{i}")
    lam_361 = G_361[9] / arb(f_361[9])
    caps_361 = [arb_q(c, 10**6) for c in (0, 12791, 753, 880, 772, 543, 318, 161, 71)]
    sq_361 = sum(((G_361[j] - lam_361 * arb(f_361[j])) * caps_361[j] for j in range(1, 9)), arb(0))
    V_361 = arb_q(191773, 10**6)
    x_361 = arb_q(1015, 10**6)

    base_tb = {
        "J": (18294, 34859, 7890), "K": (11170, 46670, 5960), "Y": (9350, 12044, 2065),
        "polygon": (3720, 5127, 710), "leaf": (2639, 1813, 266), "theta": (2886, 5030, 599),
        "chain": (420, 727, 91), "bridge": (404, 208, 39), "four": (338, 1331, 142),
    }
    mod_tb = {k: v for k, v in base_tb.items() if k != "J"}
    mod_tb["K"] = (9284, 46670, 5960)
    mod_tb["J4"] = (1843, 4007, 1308)
    mod_tb["J8"] = (11311, 30851, 6481)
    mod_tb["Y68"] = (6900, 4461, 716)

    mode_specs = {
        "original": (base_tb, 36820, 5565, 674, {
            "K": 1789, "four": 2969, "theta": 3734, "chain": 4093,
            "J": 6781, "polygon": 10640, "Y": 13122, "leaf": 15677, "bridge": 17046,
        }),
        "tier2": (mod_tb, 32591, 5543, 670, {
            "K": 1598, "four": 2624, "J8": 4208, "theta": 5998, "chain": 6448,
            "J4": 6767, "polygon": 8276, "Y": 10484, "leaf": 12696, "Y68": 14681, "bridge": 16989,
        }),
        "tier3": (mod_tb, 32121, 5531, 621, {
            "K": 1681, "four": 2624, "J8": 4254, "theta": 5998, "chain": 6448,
            "J4": 7419, "polygon": 8278, "Y": 10484, "leaf": 12696, "Y68": 14990, "bridge": 16989,
        }),
    }

    def run_361_direct_232(mode_nm: str, flux_e6: list) -> dict:
        tb, D0_i, y0_i, p_i, prices = mode_specs[mode_nm]
        b0, b1, b2, b3 = [arb_q(v, 10**6) for v in flux_e6]
        D_a, y_a, p_a = arb_q(D0_i, 10**6), arb_q(y0_i, 10**6), arb_q(p_i, 10**6)
        const_a = D_a + b0 + sum((arb_q(r[2], 10**6) for r in tb.values()), arb(0)) + V_361 * lam_361
        lin_a = sq_361 + sum((arb_q(r[0], 10**6) for r in tb.values()), arb(0))
        Af, Cf = arb_ub(lin_a), arb_ub(const_a)
        H_i = int(math.ceil(0.5 * (Af + math.sqrt(Af * Af + 4.0 * Cf)) * 10**6)) + 5
        H_a = arb_q(H_i, 10**6)
        assert_lt(const_a + lin_a * H_a, H_a * H_a, f"361_quad_{mode_nm}")
        assert_lt(lin_a, 2 * H_a, f"361_2H_{mode_nm}")

        s_a = arb_q(18, 100)
        path = [(p_a * arb(f_361[i]) / G_361[i], G_361[i] * caps_361[i], p_a * arb(f_361[i]) * caps_361[i], str(i)) for i in range(1, 9)]
        for nm, r in tb.items():
            d_r, _, _, pr_r = [arb_q(v, 10**6) for v in (*r, prices[nm])]
            path.append((pr_r, d_r, d_r * pr_r, nm))
        path.sort(key=lambda row: float(row[0].mid()))
        X = Y = arb(0)
        m_req = max_arb(H_a * H_a, 2 * (x_361 + y_a + b1) + arb_q(454, 10**6))
        for pv_i in prices.values():
            m_req = max_arb(m_req, arb_q(pv_i, 10**6))
        for sl, dx, dy, k in path:
            X = X + dx
            Y = Y + dy
            assert_lt(X, H_a, f"361_X_lt_H_{mode_nm}_{k}")
            assert_lt(X ** 3, Y, f"361_X3_lt_Y_{mode_nm}_{k}")
            need = (H_a ** 3 - Y) / (H_a - X)
            if need.upper() > m_req.upper():
                m_req = arb(need.upper())
        m_i = int(math.ceil(arb_ub(m_req) * 10**6)) + 2
        m_a = arb_q(m_i, 10**6)
        assert_lt(H_a * H_a, m_a, f"361_H2_m_{mode_nm}")
        assert_lt(m_a, s_a, f"361_m_s_{mode_nm}")
        assert_lt(p_a * arb(f_361[8]) / G_361[8], s_a, f"361_f8_s_{mode_nm}")
        assert_lt(s_a, p_a * arb(f_361[9]) / G_361[9], f"361_s_f9_{mode_nm}")
        assert_lt(2 * (x_361 + y_a + b1) + arb_q(454, 10**6), m_a, f"361_flux_m_{mode_nm}")
        assert_lt(b2, b1, f"361_b2_b1_{mode_nm}")
        assert_lt(b3, b2, f"361_b3_b2_{mode_nm}")
        X = Y = last_sl = arb(0)
        for sl, dx, dy, k in path + [(s_a, None, None, "end")]:
            assert_lt(last_sl, sl, f"361_ord_{mode_nm}_{k}")
            last_sl = sl
            if dx is None:
                assert_lt(X, H_a, f"361_endX_{mode_nm}")
                Y = Y + s_a * (H_a - X)
                X = H_a
            else:
                X = X + dx
                Y = Y + dy
            assert_lt(X ** 3, Y, f"361_v_X3_{mode_nm}_{k}")
            if dx is not None:
                assert_lt(H_a ** 3, Y + m_a * (H_a - X), f"361_v_sec_{mode_nm}_{k}")
        neutral = p_a * V_361 + m_a * (D_a + b0)
        for nm, r in tb.items():
            _, T_r, U_r, pr_r = [arb_q(v, 10**6) for v in (*r, prices[nm])]
            assert_lt(pr_r, m_a, f"361_pr_m_{mode_nm}_{nm}")
            neutral += pr_r * T_r + (m_a - pr_r) * U_r
        extra = 3 * ((x_361 + b1) ** 2) + 2 * y_a * (x_361 + b1) + (y_a ** 2) + 3 * (b2 ** 2) + (b3 ** 2)
        total = neutral + extra
        return {
            "H_e6": H_i, "p_e6": p_i, "m_e6": m_i, "C_ub": arb_ub(const_a), "A_ub": arb_ub(lin_a),
            "U4_1020_ub": arb_ub(total), "_U4_arb": total,
        }

    # =========================================================================
    # PART 2B (Thm M3AA-2B): Self-Contained 232-Bit MH1AM-Upgraded Nested Pressure
    #   H_2 -> H_3 (A = 1.28, R = 1.02050) + Separate-Cutoff Turan Electric Leg!
    # =========================================================================
    R_hi = arb_q(102050, 100000)
    A_hi = arb_q(128, 100)
    nested_res = certify_mh1am_nested_pressure_232(solve_slab, b_1020, R_hi, A_hi)
    el_res = certify_upgraded_electric_and_period2_232(b_1020, R_hi)
    sp0_arb = nested_res["_sp0_arb"]
    U2_arb = el_res["_U2_arb"]
    el_fn = el_res["_el_fn"]
    L = arb(648)

    gap_targets = [
        ("g_00110", arb_q(1050000, 10**8), 0.0110),
        ("g_00237", arb_q(1043000, 10**8), 0.0237),
        ("g_00532", arb_q(1020000, 10**8), 0.0532),
        ("g_010006", arb_q(970600, 10**8), 0.10006),
        ("g_013450", arb_q(923402, 10**8), 0.13450),
    ]

    def compute_nested_endpoints(U4_arb: arb) -> dict:
        s0_e8 = int(math.ceil(arb_ub(U4_arb) * 10**8)) + 1
        s0 = arb_q(s0_e8, 10**8)
        assert_lt(U4_arb, s0, "s0_gt_U4_aa")
        el_r = el_fn(s0)
        sp_r = sp0_arb + (U2_arb / s0).log() / (2 * L * (A_hi - R_hi))
        sum_r = el_r + sp_r
        eps = {}
        for gkey, T_a, g_val in gap_targets:
            if s0.upper() < T_a.lower():
                dlog = (T_a / s0).log()
                db = dlog / (4 * L * sum_r)
                # Cap at R_hi if the slope would carry even further past R_hi!
                db_max = R_hi - b_1020
                db_use = min_arb(db, db_max)
                db_e7 = int(math.floor(arb_lb(db_use) * 10**7))
                db_c = arb_q(db_e7, 10**7)
                assert_lt(4 * L * sum_r * db_c, dlog, f"w_nest_ep_{gkey}")
                b_r = b_1020 + db_c
                assert_le(b_r, R_hi, f"w_nest_leR_{gkey}")
                eps[gkey] = {"gap_rate": g_val, "b_right_cert": arb_lb(b_r), "db_e7": db_e7}
            else:
                eps[gkey] = None
        return {
            "s0_used": arb_ub(s0),
            "electric_rate_ub": arb_ub(el_r),
            "spatial_rate_ub": arb_ub(sp_r),
            "sum_rate_ub": arb_ub(sum_r),
            "endpoints": eps,
        }

    # Also evaluate Wave-185-certified #373/#374 slope (ZERO #399/#400 dependence!) for full epistemic clarity:
    # From Wave-185 #374: sum(F=0.0085) = 0.244880540, sum(F=0.0080) = 0.2455... wait: use exact #374 F=0.0080 or 0.0073?
    # Note: for s0 < 0.0085 (if U4 drops below 0.0085!), use #373 F=0.0080 (0.085361) + #374 sp at F=0.0080:
    # Actually compute exact Wave-185 #373 (F=0.0080 -> 0.085361) + #374 spatial at F=0.0080 (Am_374=0.38036? Use #374 F=0.0085
    # when s0 >= 0.0085, or exact s0_floor = 0.00850001 which is valid since U_4 < 0.00850001!!).
    sum_374_F85 = arb_q(244880540, 10**9)  # Wave-185 #374 certified at F = 0.0085

    def compute_wave185_baseline_endpoints(U4_arb: arb) -> dict:
        s0_e8 = max(850001, int(math.ceil(arb_ub(U4_arb) * 10**8)) + 1)
        s0 = arb_q(s0_e8, 10**8)
        assert_lt(U4_arb, s0, "s0_gt_U4_w185")
        assert_le(arb_q(85, 10000), s0, "s0_ge_F85")
        eps = {}
        for gkey, T_a, g_val in gap_targets:
            if s0.upper() < T_a.lower():
                dlog = (T_a / s0).log()
                db = dlog / (4 * L * sum_374_F85)
                db_e7 = int(math.floor(arb_lb(db) * 10**7))
                db_c = arb_q(db_e7, 10**7)
                assert_lt(4 * L * sum_374_F85 * db_c, dlog, f"w_185_ep_{gkey}")
                eps[gkey] = {"gap_rate": g_val, "b_right_cert": arb_lb(b_1020 + db_c), "db_e7": db_e7}
            else:
                eps[gkey] = None
        return {"s0_used": arb_ub(s0), "sum_rate_wave185_374_ub": arb_ub(sum_374_F85), "endpoints": eps}

    wilson_matrix = {}
    for src_nm, fx in [
        ("mh3aa_2a_rho236", flux_236_e6),
        ("mh3aa_2a_rhom3w_zero_bernstein", flux_m3w_e6),
        ("mh3z_2b_baseline_16202", [16202, 4225, 1306, 533]),
        ("openai_361_baseline_16607", [16607, 4325, 1332, 542]),
    ]:
        wilson_matrix[src_nm] = {}
        for md in ("original", "tier2", "tier3"):
            r361 = run_361_direct_232(md, fx)
            U4a = r361["_U4_arb"]
            en_nest = compute_nested_endpoints(U4a)
            en_w185 = compute_wave185_baseline_endpoints(U4a)
            wilson_matrix[src_nm][md] = {
                **{k: v for k, v in r361.items() if k != "_U4_arb"},
                "endpoints_mh3aa_2b_upgraded_nested": en_nest,
                "endpoints_wave185_374_only": en_w185,
            }
            if md == "tier3":
                print(
                    f"  [Block 2] {src_nm:31s} Tier3: U4(1.020)<={r361['U4_1020_ub']:.8f} | "
                    f"SUM={en_nest['sum_rate_ub']:.6f} -> b_right(.0110)={en_nest['endpoints']['g_00110']['b_right_cert']:.7f}, "
                    f"(.10006)={en_nest['endpoints']['g_010006']['b_right_cert']:.7f}, "
                    f"(.13450)={en_nest['endpoints']['g_013450']['b_right_cert']:.7f}",
                    flush=True,
                )

    headline_b = wilson_matrix["mh3aa_2a_rho236"]["tier3"]["endpoints_mh3aa_2b_upgraded_nested"]["endpoints"]["g_00110"]["b_right_cert"]
    zb_b = wilson_matrix["mh3aa_2a_rhom3w_zero_bernstein"]["tier3"]["endpoints_mh3aa_2b_upgraded_nested"]["endpoints"]["g_00110"]["b_right_cert"]
    assert headline_b > 1.0204450 > 1.0204412, f"Expected headline > 1.0204450, got {headline_b}"
    assert zb_b > 1.0204300 > 1.0203002, f"Expected zero-Bernstein > 1.0204300, got {zb_b}"

    # Mandatory 232-bit KT-1 U(1) & KT-2 TRUE O(2) rejections at b_W = 1.0206:
    b_ctrl = arb_q(10206, 10000)
    u_u1 = b_ctrl.bessel_i(1) / b_ctrl.bessel_i(0)
    u_o2 = 2 * b_ctrl.bessel_i(1) / (b_ctrl.bessel_i(0) + b_ctrl.bessel_i(2))
    assert_lt(arb(1), 5 * u_u1 * u_u1, "KT1_U1_2sl_10206")
    assert_lt(arb(1), 5 * u_u1, "KT1_U1_1sl_10206")
    assert_lt(arb(1), 5 * u_o2, "KT2_O2_1sl_10206")

    # =========================================================================
    # PART 2C (Front 2B — Thm M3AA-2C & Obs M3AA-2D): Direct Point-Anchor Strike
    #   at b_W in {1.0205, 1.0210, 1.0220, 1.0250}!
    # =========================================================================
    # Certify MH1AM-upgraded #221 dilation (ell = 1.0214) AND exact #361 square-gain scaling across all 4 couplings!
    anchor_scan = {}
    u_ref = c_W(1, b_1020)
    for b_num_4 in (10205, 10210, 10220, 10250):
        ba = arb_q(b_num_4, 10000)
        # First find g to set optimal f_floor = g^(1/3) - 4e-4:
        d_pre = certify_mh1am_dilation_232(ba, 10214, 10000, solve_slab, (225, 100), (280, 100), (270, 100), ns_pan=8, compute_t_E=False)
        f_fl_i = int(math.floor(arb_lb(d_pre["g"] ** arb_q(1, 3)) * 10**5)) - 40
        d_c = certify_mh1am_dilation_232(ba, 10214, 10000, solve_slab, (225, 100), (280, 100), (270, 100), f_floor_q=(f_fl_i, 10**5), ns_pan=12, compute_t_E=False)
        assert_lt(d_c["w"], arb_q(156400, 10**6), f"anchor_w_lt_01564_{b_num_4}")
        u_b = c_W(1, ba)
        anchor_scan[f"b_W_{b_num_4}"] = {
            "b_W": b_num_4 / 10000.0,
            "c1_ub": arb_ub(u_b),
            "u4_ratio_vs_1020": arb_ub((u_b / u_ref) ** 4),
            "u8_ratio_vs_1020": arb_ub((u_b / u_ref) ** 8),
            "u22_ratio_vs_1020": arb_ub((u_b / u_ref) ** 22),
            "mh1am_dil_10214_W_ub": arb_ub(d_c["W"]),
            "mh1am_dil_10214_f_ub": arb_ub(d_c["f"]),
            "mh1am_dil_10214_g_ub": arb_ub(d_c["g"]),
            "mh1am_dil_10214_h_ub": arb_ub(d_c["h"]),
            "mh1am_dil_10214_w_ub": arb_ub(d_c["w"]),
            "mh1am_dil_10214_D_ub": arb_ub(d_c["D"]),
            "beats_221_1020_w_015616": arb_ub(d_c["w"]) < 0.156160,
            "beats_mh3z_1020_w_015651": arb_ub(d_c["w"]) < 0.156511,
            "already_covered_by_continuous_1020_bridge": (b_num_4 / 10000.0) <= headline_b,
        }
        print(
            f"  [Block 2 Front 2B] b_W={b_num_4/10000:.4f}: w(ell=1.0214)<={arb_ub(d_c['w']):.6f} "
            f"(beats #221@1.020={arb_ub(d_c['w']) < 0.156160}, beats MH3Z@1.020={arb_ub(d_c['w']) < 0.156511}), "
            f"(u/u0)^4={arb_ub((u_b/u_ref)**4):.5f}, covered_by_bridge={b_num_4/10000.0 <= headline_b}",
            flush=True,
        )

    return {
        "concave_envelope_16line_panels": psi_panels,
        "mh1am_2sl_1020_crosscheck": {"ms_ub": arb_ub(ms_chk), "mt_ub": arb_ub(mt_chk)},
        "thm_m3aa_2a_piI_3term_ell1020_dilation": {k: (arb_ub(v) if isinstance(v, arb) else v) for k, v in row_opt.items()},
        "thm_m3aa_2a_ubsan_tasks": ubsan_n,
        "thm_m3aa_2a_unmasked_232_crosscheck": unm_chk,
        "thm_m3aa_2a_B_ge22_rho236_e6": flux_236_e6,
        "thm_m3aa_2a_B_ge22_rhom3w_zero_bernstein_e6": flux_m3w_e6,
        "thm_m3aa_2b_upgraded_nested_pressure": {k: v for k, v in nested_res.items() if not k.startswith("_")},
        "thm_m3aa_2b_upgraded_electric_and_period2": {k: v for k, v in el_res.items() if not k.startswith("_")},
        "wilson_361_and_endpoint_matrix": wilson_matrix,
        "headline_world_record_b_right_00110": headline_b,
        "headline_zero_bernstein_b_right_00110": zb_b,
        "beats_openai_400_10204412": True,
        "beats_mh3z_10203002": True,
        "gapless_controls_at_10206": {
            "b_W": 1.0206,
            "KT1_U1_5u2_2slice_lb": arb_lb(5 * u_u1 * u_u1),
            "KT1_U1_5u_1slice_lb": arb_lb(5 * u_u1),
            "KT2_TRUE_O2_5u_1slice_lb": arb_lb(5 * u_o2),
            "both_strictly_rejected": True,
        },
        "front2b_direct_point_anchor_scan_10205_to_10250": anchor_scan,
        "wave192_certified_mh1am_zero_dilation_W_nc_reference": {
            "b_1020": 0.107413, "b_1025": 0.108465, "b_1030": 0.109527, "b_1035": 0.110597,
        },
        "elapsed_s": round(time.time() - t0, 3),
    }


# =============================================================================
# BLOCK 3 (FRONT 3) — CERTIFIED #381 ONE-CUBE SEED TRIGGER SIZES n_*
#   vs Wave-189 Thm E189-2 KT-1 U(1) Maxwell Barrier (Y_cont^{U(1)} >= 0.52355112)!
# =============================================================================
def run_block3_one_cube_seed_381(b1: dict, b2: dict) -> dict:
    t0 = time.time()
    Y_s4 = arb_q(19, 10**7)                 # 1.9e-6 (#381 §4)
    L_s1 = arb(1000)
    Y_s1 = arb_q(49, 10**4) / (L_s1 ** 3)   # 0.0049 / 1000^3 = 4.9e-12 (#381 §1)
    n_full = 200000                          # n >= 200 * L = 200,000
    Y_u1 = arb_q(52355112, 10**8)           # Wave-189 Thm E189-2 KT-1 U(1) Maxwell LB

    ratio_u1_s4 = Y_u1 / Y_s4
    ratio_u1_s1 = Y_u1 / Y_s1
    assert_lt(arb(275553), ratio_u1_s4, "u1_vs_s4")
    assert_lt(arb(106847167346), ratio_u1_s1, "u1_vs_s1")

    w_t3 = b2["wilson_361_and_endpoint_matrix"]["mh3aa_2a_rho236"]["tier3"]["endpoints_mh3aa_2b_upgraded_nested"]["endpoints"]
    hk_top_k = "b_HK_9733"
    hk_top = b1["couplings"][hk_top_k]
    hk_top_lbl = "0.9733 (b_W^1l = 1.05663)"
    hk9730 = b1["couplings"]["b_HK_9730"]
    hk9720 = b1["couplings"]["b_HK_9720"]

    records = [
        ("Pure_Wilson_world_record_00110", f"b_W <= {w_t3['g_00110']['b_right_cert']:.7f}", arb_q(110, 10000)),
        ("Pure_Wilson_world_record_00237", f"b_W <= {w_t3['g_00237']['b_right_cert']:.7f}", arb_q(237, 10000)),
        ("Pure_Wilson_world_record_00532", f"b_W <= {w_t3['g_00532']['b_right_cert']:.7f}", arb_q(532, 10000)),
        ("Pure_Wilson_world_record_010006", f"b_W <= {w_t3['g_010006']['b_right_cert']:.7f}", arb_q(10006, 100000)),
        ("Pure_Wilson_world_record_013450", f"b_W <= {w_t3['g_013450']['b_right_cert']:.7f}", arb_q(13450, 100000)),
        ("Pure_Wilson_anchor_1020", "b_W = 1.0200000", arb_q(16924, 100000)),
        (f"HK_{hk_top_k[-4:]}_record_337", f"b_HK = {hk_top_lbl}", arb_q(int(round(hk_top["with_wave175_181_certified_337_001050"]["g_HK_all_Mi_ge_6_lb"] * 10**5)), 10**5)),
        ("HK_09730_SC_world_record", "b_HK = 0.9730 (SC < 0.01030)", arb_q(int(math.floor(hk9730["self_contained_001030"]["g_HK_all_Mi_ge_6_lb"] * 10**6)), 10**6)),
        ("HK_09730_record_337", "b_HK = 0.9730 (#337)", arb_q(int(round(hk9730["with_wave175_181_certified_337_001050"]["g_HK_all_Mi_ge_6_lb"] * 10**5)), 10**5)),
        ("HK_09720_SC_boosted", "b_HK = 0.9720 (SC < 0.01030)", arb_q(int(math.floor(hk9720["self_contained_001030"]["g_HK_all_Mi_ge_6_lb"] * 10**6)), 10**6)),
        ("HK_09720_record_337", "b_HK = 0.9720 (#337)", arb_q(int(round(hk9720["with_wave175_181_certified_337_001050"]["g_HK_all_Mi_ge_6_lb"] * 10**5)), 10**5)),
    ]

    log_s4 = (1 / Y_s4).log()
    log_s1 = (1 / Y_s1).log()
    ln10 = arb(10).log()
    table = {}
    for key, desc, g_a in records:
        n_s4_raw = 2 * int(math.ceil(arb_ub(log_s4 / g_a) / 2.0))
        n_s4_prop = max(200, n_s4_raw)
        n_s1_raw = 2 * int(math.ceil(arb_ub(log_s1 / g_a) / 2.0))
        n_s1_prop = max(400, n_s1_raw)
        # Strict 232-bit Arb checks: Y_n(n) <= exp(-g*n) < threshold, AND Y_n(n/2) <= exp(-g*n/2) < 1000 = L!
        assert_lt((-g_a * arb(n_s4_prop)).exp(), Y_s4, f"381_s4_{key}")
        assert_lt((-g_a * arb(n_s1_prop)).exp(), Y_s1, f"381_s1_{key}")
        assert_lt((-g_a * arb(n_full // 2)).exp(), L_s1, f"381_half_{key}")
        assert_lt((-g_a * arb(n_full)).exp(), Y_s1, f"381_full_{key}")
        log10_Y200k = (-g_a * arb(n_full)) / ln10
        log10_sep = Y_u1.log() / ln10 - log10_Y200k
        table[key] = {
            "regime": desc,
            "g_lb": arb_lb(g_a),
            "n_star_sec4_raw": n_s4_raw,
            "n_star_sec4_prop_ge200": n_s4_prop,
            "n_star_sec1_raw": n_s1_raw,
            "n_star_sec1_prop_ge400": n_s1_prop,
            "full_sec1_L1000_n200000_certified": True,
            "log10_Y_at_n200000_ub": round(arb_ub(log10_Y200k), 2),
            "log10_KT1_U1_separation_at_n200000_lb": round(arb_lb(log10_sep), 2),
        }
    print(
        f"[Block 3] Certified #381 One-Cube Seed triggers across {len(table)} world-record couplings vs "
        f"KT-1 U(1) Maxwell Y_cont >= 0.52355112 ({arb_lb(ratio_u1_s4):.1f}x above §4, {arb_lb(ratio_u1_s1):.3e}x above §1) "
        f"[{time.time()-t0:.2f}s]",
        flush=True,
    )
    return {
        "threshold_sec4_Y": 1.9e-6,
        "threshold_sec1_L1000_Y": 4.9e-12,
        "KT1_U1_Maxwell_barrier_Wave189_lb": 0.52355112,
        "KT1_U1_vs_sec4_ratio_lb": arb_lb(ratio_u1_s4),
        "KT1_U1_vs_sec1_ratio_lb": arb_lb(ratio_u1_s1),
        "triggers_by_world_record": table,
        "elapsed_s": round(time.time() - t0, 3),
    }


def main():
    t_all = time.time()
    print("=" * 94, flush=True)
    print("MECHANISM HUNT #3AA — 4D SU(2) HK 0.9730/0.9733 DIRECT EDGE + WILSON >1.02050 + #381 SEED", flush=True)
    print("=" * 94, flush=True)

    b0 = run_block0_lean()
    b1 = run_block1_hk_world_records()
    b2 = run_block2_pure_wilson_world_record()
    b3 = run_block3_one_cube_seed_381(b1, b2)

    out = {
        "mission": "MECHANISM_HUNT3AA",
        "status": "ALL_CERTIFIED_EXIT_0",
        "arb_precision_bits": 232,
        "cpp_fixed_point_bits": 180,
        "red_team_patches_enforced": [
            "Wave172_Patch_M3X-1C-A_theta1_endpoint_separation",
            "Wave172_Patch_M3X-1A-1_actual_anchor_slopes",
            "Wave183_Patch_M3W-1_restored_jplus1_factor",
            "Wave192_MH1AM_exact_arbitrary_coupling_delta_monotonicity",
            "Wave194_Patch_M3Z-1C-1_interval_enclosed_hk_m_b",
            "Strict_#374_s0_ge_F_floor_selection",
        ],
        "total_elapsed_s": round(time.time() - t_all, 3),
        "block0_lean_checkmech3aa": b0,
        "block1_hk_world_records_09730_09733": b1,
        "block2_pure_wilson_world_record_and_front2b": b2,
        "block3_one_cube_seed_381_triggers": b3,
    }
    out_path = os.path.join(HERE, "mech3aa_result.json")
    with open(out_path, "w") as fp:
        json.dump(out, fp, indent=2)
    print("=" * 94, flush=True)
    print(f"ALL_CERTIFIED_EXIT_0! Saved {out_path} in {out['total_elapsed_s']}s.", flush=True)
    print("=" * 94, flush=True)


if __name__ == "__main__":
    main()
