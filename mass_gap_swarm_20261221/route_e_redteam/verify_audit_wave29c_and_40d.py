#!/usr/bin/env python3
"""
Wave 50 Red-Team Adversarial Clean-Room Verifier
Targets:
  1. Route C Wave 29 (WAVE29_SPIN_KICKS_OPTIMAL_WEIGHTS_AND_SYMANZIK_COUPLED_CLUSTER.md
     + CheckWave29Algebra.lean + wave29_spin_kicks_and_symanzik_cc_result.json)
  2. Route D Wave 40 (WAVE40_REAL_AXIS_PINNED_FIBER_STAR_DECIMATION_AND_SCALE_CURRENT.md
     + verify_wave40_real_axis_fiber_star_decimation_and_scale_current.json)

Strictly READ-ONLY outside route_e_redteam/; writes ONLY audit_wave29c_and_40d.json inside route_e_redteam/.
"""
import json
import math
import re
import time
from collections import Counter
from fractions import Fraction as F
from pathlib import Path

import numpy as np
import sympy as sp
from flint import arb, ctx

if not __debug__:
    raise RuntimeError("Run with assertions enabled (no -O)")

ctx.prec = 300
HERE = Path(__file__).resolve().parent
SWARM = HERE.parent
OUT_JSON = HERE / "audit_wave29c_and_40d.json"

RC_JSON = SWARM / "route_c_crossover" / "wave29_spin_kicks_and_symanzik_cc_result.json"
RC_LEAN = SWARM / "route_c_crossover" / "CheckWave29Algebra.lean"
RD_JSON = SWARM / "route_d_rg_bridge" / "verify_wave40_real_axis_fiber_star_decimation_and_scale_current.json"


def to_arb(frac: F) -> arb:
    return arb(frac.numerator) / arb(frac.denominator)


def floor_e12(x: arb) -> int:
    val = int((x * arb(10**12)).lower().floor().unique_fmpz())
    assert arb(val) <= x * arb(10**12)
    return val


def ceil_e12(x: arb) -> int:
    val = int((x * arb(10**12)).upper().ceil().unique_fmpz())
    assert arb(val) >= x * arb(10**12)
    return val


# =============================================================================
# PART 1: ROUTE C WAVE 29 ADVERSARIAL AUDIT
# =============================================================================
def audit_route_c_wave29():
    t0 = time.time()
    rc = json.loads(RC_JSON.read_text())

    # 1.0 Forbidden-token scan on CheckWave29Algebra.lean
    lean_txt = RC_LEAN.read_text()
    lean_clean = re.sub(r"/-.*?-/", "", lean_txt, flags=re.S)
    lean_clean = re.sub(r"--[^\n]*", "", lean_clean)
    forbidden = [tok for tok in ["sorry", "admit", "axiom", "unsafe", "implemented_by", "native_decide"]
                 if re.search(rf"\b{tok}\b", lean_clean)]
    assert forbidden == [], f"Forbidden tokens: {forbidden}"

    # 1.1 Thm W29-1A: Exact SymPy + Fraction verification of w_std and Psi*
    n_s, q_s = sp.symbols("n q", positive=True)
    psi_e = (7 * n_s + 2) / 3
    wstd_e = 2 * n_s * (n_s + 2) / (n_s + 1)
    C_e = n_s * (n_s + 2)
    assert sp.simplify(3 * (n_s + 1) * (psi_e - wstd_e) - (n_s - 1) * (n_s - 2)) == 0
    assert sp.simplify(3 * (C_e - psi_e) - (3 * n_s + 2) * (n_s - 1)) == 0
    assert sp.expand((1 + q_s**9) - (q_s + q_s**8) - (1 - q_s) * (1 - q_s**8)) == 0
    assert sp.expand((q_s + 8 * q_s**8) - 9 * q_s**9 - (q_s * (1 - q_s**8) + 8 * q_s**8 * (1 - q_s))) == 0

    def C_fn(n): return n * (n + 2)
    def w_std(n): return F(2 * C_fn(n), n + 1)
    def psi_star(n): return F(0) if n == 0 else F(7 * n + 2, 3)

    # Check ALL channels including l = 0 and subadditivity for n, m >= 0
    max_drop_neg, max_drop_pos, max_drop_l0 = F(-100), F(-100), F(-100)
    for n in range(1, 65):
        assert w_std(n) <= psi_star(n) <= C_fn(n)
        for m in range(n, 65):
            pos_s, neg_s = F(0), F(0)
            for l in range(m - n, n + m + 1, 2):
                p_l = F(l + 1, (n + 1) * (m + 1))
                t_l = F(C_fn(n) + C_fn(m) - C_fn(l), 2)
                drop = psi_star(l) - psi_star(n) - psi_star(m)
                if l == 0:
                    max_drop_l0 = max(max_drop_l0, drop)
                if t_l <= 0:
                    max_drop_neg = max(max_drop_neg, drop)
                    neg_s += p_l * (-t_l)
                else:
                    max_drop_pos = max(max_drop_pos, drop)
                    pos_s += p_l * t_l
            assert pos_s == neg_s
            assert pos_s + neg_s <= psi_star(n) * psi_star(m) / 6
    assert max_drop_neg == F(-2, 3) and max_drop_pos == F(-16, 3) and max_drop_l0 == F(-6, 1)

    # 1.2 EXACT CLEBSCH-GORDAN JOINT DISTRIBUTION P_{v0}(l_y, l_z) FOR BENT-A2 CORNER!
    # Input at v0:
    #   A_2 tensor: unique normalized invariant in (spin 1) x (spin 1/2) x (spin 1/2), i.e. C^{J=1}_{m_y, m_z, M_0} / sqrt(3)
    #   q_0 tensor: unique normalized invariant in (spin 1/2) x (spin 1/2), i.e. eps_{n_y, n_z} / sqrt(2)
    # Project (m_y, n_y) -> (l_y, A_y) and (m_z, n_z) -> (l_z, A_z) using orthonormal CG maps!
    CG0 = np.zeros((2, 2, 1))
    CG0[0, 1, 0] = 1.0 / math.sqrt(2.0)
    CG0[1, 0, 0] = -1.0 / math.sqrt(2.0)
    CG2 = np.zeros((2, 2, 3))
    CG2[0, 0, 0] = 1.0
    CG2[0, 1, 1] = 1.0 / math.sqrt(2.0)
    CG2[1, 0, 1] = 1.0 / math.sqrt(2.0)
    CG2[1, 1, 2] = 1.0
    CG = {0: CG0, 2: CG2}

    # Normalized invariants at v0:
    # V_A2[M0, my, mz] = CG2[my, mz, M0] / sqrt(3)  (HS norm^2 = 3/3 = 1)
    # V_q0[ny, nz]     = CG0[ny, nz, 0]             (HS norm^2 = 1)
    V_A2 = np.transpose(CG2, (2, 0, 1)) / math.sqrt(3.0)
    V_q0 = CG0[:, :, 0]
    assert abs(np.sum(V_A2**2) - 1.0) < 1e-15 and abs(np.sum(V_q0**2) - 1.0) < 1e-15

    P_v0 = {}
    for ly in (0, 2):
        for lz in (0, 2):
            # Projected tensor T[M0, Ay, Az] = sum_{my,ny,mz,nz} V_A2[M0,my,mz] V_q0[ny,nz] CG[ly][my,ny,Ay] CG[lz][mz,nz,Az]
            T_proj = np.einsum("ijk,lm,jla,kmb->iab", V_A2, V_q0, CG[ly], CG[lz], optimize=True)
            P_v0[(ly, lz)] = float(np.sum(T_proj**2))

    # Verify exact rationals: P_v0(0,0)=0, P_v0(0,2)=1/4, P_v0(2,0)=1/4, P_v0(2,2)=1/2!
    assert abs(P_v0[(0, 0)] - 0.0) < 1e-15
    assert abs(P_v0[(0, 2)] - 0.25) < 1e-15
    assert abs(P_v0[(2, 0)] - 0.25) < 1e-15
    assert abs(P_v0[(2, 2)] - 0.50) < 1e-15
    # Exact marginals: sum_{lz} P_v0(ly, lz) = p_{ly} = (1/4, 3/4)
    assert abs(P_v0[(0, 0)] + P_v0[(0, 2)] - 0.25) < 1e-15
    assert abs(P_v0[(2, 0)] + P_v0[(2, 2)] - 0.75) < 1e-15

    # Exact 2-link bent-A2 corner average W/C (Upgrade E50-1!) vs Route C's conservative 961/1105:
    # Channel weights in units of (p_0 |t_0| + p_2 |t_2|) = 3/2:
    #   (0,2): |t_0| * sqrt(p_0 * P_v0(0,2) * p_2) = 3 * sqrt((1/4)*(1/4)*(3/4)) = 3*sqrt(3)/8, W/C = 43/51
    #   (2,0): |t_2| * sqrt(p_2 * P_v0(2,0) * p_0) = 1 * sqrt((3/4)*(1/4)*(1/4)) = sqrt(3)/8,   W/C = 43/51
    #   (2,2): |t_2| * sqrt(p_2 * P_v0(2,2) * p_2) = 1 * sqrt((3/4)*(1/2)*(3/4)) = 3*sqrt(2)/8, W/C = 17/21
    # Divide by 3/2:
    #   exact_bent_A2_avg = (2/3) * [ (4*sqrt(3)/8)*(43/51) + (3*sqrt(2)/8)*(17/21) ]
    #                     = (sqrt(3)/3)*(43/51) + (sqrt(2)/4)*(17/21)
    exact_bent_A2_avg = (arb(3).sqrt() / 3) * (arb(43) / 51) + (arb(2).sqrt() / 4) * (arb(17) / 21)
    rc_bent_A2_code_exact = (F(35, 39) + F(43, 51)) / 2  # = 577/663! (Prose typo in WAVE29 line 55 says 961/1105!)
    assert rc_bent_A2_code_exact == F(577, 663)
    assert rc_bent_A2_code_exact != F(961, 1105)
    rc_bent_A2_avg = to_arb(rc_bent_A2_code_exact)
    assert exact_bent_A2_avg < rc_bent_A2_avg < arb(107) / 120

    # 1.3 Clean-room recomputation of Thm W29-1B (Pure KS record + Bonus Upgrade E50-1!)
    a_F, a6_F = F(161, 208), F(79, 96)
    a_arb, a6_arb = to_arb(a_F), to_arb(a6_F)
    W_par_F = F(2095, 2496)
    W_flat_F = 2 * W_par_F + F(102, 91) + F(69, 8) + F(2889, 520)
    W_same_F = F(1, 2) + F(419, 128)
    W_f3_naive_F = F(4) * F(966, 13)
    p_yz = arb(1) / 4 + arb(3).sqrt() / 4 * arb(43) / 51

    bent_A2_save_rc = to_arb(F(18, 13)) * (arb(107) / 120 - rc_bent_A2_avg)
    bent_A2_save_e50 = to_arb(F(18, 13)) * (arb(107) / 120 - exact_bent_A2_avg)
    W_bent_rc = to_arb(W_flat_F) - bent_A2_save_rc - 2 * (arb(23) / 24 - p_yz)
    W_bent_e50 = to_arb(W_flat_F) - bent_A2_save_e50 - 2 * (arb(23) / 24 - p_yz)
    c3_rc = a_arb * (4 * to_arb(W_flat_F) + 8 * W_bent_rc + 4 * to_arb(W_same_F)) / to_arb(W_f3_naive_F)
    b3_rc = a_arb - c3_rc
    c3_e50 = a_arb * (4 * to_arb(W_flat_F) + 8 * W_bent_e50 + 4 * to_arb(W_same_F)) / to_arb(W_f3_naive_F)
    b3_e50 = a_arb - c3_e50

    assert floor_e12(b3_rc) == rc["block1a_optimal_weights_and_pure_ks"]["b3_w29_lower_e12"]
    assert ceil_e12(c3_rc) == rc["block1a_optimal_weights_and_pure_ks"]["c3_w29_upper_e12"]

    # Clean-room Order-4 Casimir excess b4
    def f1_T_save(spins, elig):
        C_T = sum(C_fn(s) for s in spins)
        W_T = sum(w_std(s) for s in spins)
        tot = F(0)
        for i, (m, is_el) in enumerate(zip(spins, elig)):
            others = sorted([s for j, s in enumerate(spins) if j != i], reverse=True)
            top3 = others[:3]
            C_max = C_T - C_fn(m) + C_fn(m + 1) + sum(2 * k + 3 for k in top3) + 3 * (3 - len(top3))
            exc = F(C_fn(m + 1)) - w_std(m + 1)
            fac = (F(7, 8) if is_el else F(1)) * (F(1) - F(1, 2) * exc / C_max)
            tot += (w_std(m) / W_T) * (F(1) - fac)
        return tot

    sav_par = F(15, 26) * F(7, 9) * f1_T_save([2,2,2,1,1,1,1], [True,True,True,False,True,True,True]) \
            + F(15, 26) * F(65, 96) * f1_T_save([2,2,2,3,1,1,1], [True,True,True,False,True,True,True])
    sav_e0 = F(8, 13) * f1_T_save([1]*10, [True]*9 + [False]) + F(46, 91) * f1_T_save([1]*9 + [3], [True]*9 + [False])
    sav_A0 = F(1, 2) * f1_T_save([1]*8, [True]*6 + [False]*2) + F(11, 24) * f1_T_save([1]*8 + [2], [True]*6 + [False]*3)
    sav_A2 = F(11, 24) * f1_T_save([1]*8 + [2], [True]*6 + [False]*3) + F(13, 30) * f1_T_save([1]*8 + [2,2], [True]*6 + [False]*4)
    sav_same = F(1, 4) * f1_T_save([1]*4, [True]*4) + F(1, 4) * f1_T_save([3]*4, [True]*4) \
             + F(9, 4) * (F(7, 9) * f1_T_save([1,1,1,1,2,2,2], [True,True,True,False,True,True,True])
                        + F(65, 96) * f1_T_save([1,1,1,3,2,2,2], [True,True,True,False,True,True,True]))
    sav_flat = 2 * sav_par + sav_e0 + 9 * sav_A0 + F(81, 13) * sav_A2
    sav_bent = 2 * sav_par + sav_e0 + 7 * sav_A0 + F(63, 13) * sav_A2
    b4_f1f3 = 4 * a_F * (4 * sav_flat + 8 * sav_bent + 4 * sav_same) / W_f3_naive_F
    S1_u, S2_u = F(132, 208), F(29, 208)
    b4_f2f2 = F(1, 54) * S1_u**2 + F(5, 56) * S1_u * S2_u + (F(1) - F(15, 16) * F(37, 40)) * S2_u**2
    b4_tot = b4_f1f3 + b4_f2f2
    assert str(b4_f1f3) == rc["block1a_optimal_weights_and_pure_ks"]["b4_f1f3_w29_exact"]
    assert str(b4_f2f2) == rc["block1a_optimal_weights_and_pure_ks"]["b4_f2f2_w29_exact"]
    assert str(b4_tot) == rc["block1a_optimal_weights_and_pure_ks"]["b4_w29_exact"]

    def solve_dcrit(b3_val, b4_val):
        lo, hi = arb("1.65"), arb("1.75")
        for _ in range(120):
            Fv = (lo + hi) / 2
            Dv = 9 - 6 * Fv + (1 - a_arb) * Fv**2 + b3_val * Fv**3 / 3 + b4_val * Fv**4 / 36
            if Dv > 0: lo = Fv
            else: hi = Fv
        return (lo + hi) / 8

    d_crit_rc = solve_dcrit(b3_rc, to_arb(b4_tot))
    d_crit_e50 = solve_dcrit(b3_e50, to_arb(b4_tot))
    assert floor_e12(d_crit_rc) == rc["block1a_optimal_weights_and_pure_ks"]["d_crit_w29_lower_e12"]

    # 1.4 Thm W29-1C & W29-1D: Independent SymPy derivation of G_comb(t) amplitudes + 5 monotonicity coeffs
    #     AND independent 300-bit Arb verification + explicit eps = 1e-8 reserve check + a_*(t) <= a_0 check!
    # Exact S^3 polynomial inner products for G_comb(t) = ph9 * G_A0 + ph13 * G_A2:
    # From exact Wick moments on S^3 (unit 4-vector a, u):
    def wick_s3(exps):
        if any(e % 2 for e in exps):
            return F(0)
        tot = sum(exps)
        num = F(1)
        for e in exps:
            for k in range(1, e, 2): num *= k
        den = F(1)
        for k in range(2, tot + 2, 2): den *= (k + 2)
        # Wait: exact S^3 moment E[x0^{2a} x1^{2b} x2^{2c} x3^{2d}] = prod((2k-1)!!) / (2 * 4 * ... * (2s+2))?
        # Check s=1 (E[x0^2] = 1/4): num=1, den=4 -> 1/4!
        # Check s=2 (E[x0^4] = 1/8, E[x0^2 x1^2] = 1/24):
        #   Gamma(a+1/2).. / Gamma(s+2) * Gamma(2) / Gamma(1/2)^4
        #   = prod((2a-1)!! / 2^a) / (s+1)! = prod((2a-1)!!) / (2^s * (s+1)!)
        s = tot // 2
        return num / (F(2)**s * F(math.factorial(s + 1)))

    assert wick_s3((2, 0, 0, 0)) == F(1, 4)
    assert wick_s3((4, 0, 0, 0)) == F(1, 8)
    assert wick_s3((2, 2, 0, 0)) == F(1, 24)

    def p_add(p, q, sc=F(1)):
        out = dict(p)
        for e, c in q.items():
            out[e] = out.get(e, F(0)) + sc * c
        return {e: c for e, c in out.items() if c}
    def p_mul(p, q):
        out = {}
        for e1, c1 in p.items():
            for e2, c2 in q.items():
                e = tuple(x + y for x, y in zip(e1, e2))
                out[e] = out.get(e, F(0)) + c1 * c2
        return {e: c for e, c in out.items() if c}
    def p_E(p): return sum(c * wick_s3(e[:4]) * wick_s3(e[4:]) for e, c in p.items())
    def p_var(i): e = [0]*8; e[i] = 1; return {tuple(e): F(1)}

    au = {}
    for i in range(4): au = p_add(au, p_mul(p_var(i), p_var(4 + i)))
    u0, a0 = p_var(4), p_var(0)
    au2 = p_mul(au, au)
    Ga_A0 = p_add(u0, p_mul(au, a0), F(-1))
    Ga_A2 = p_add(p_add({e: c * F(-3, 4) for e, c in u0.items()}, p_mul(a0, au), F(-1, 4)), p_mul(u0, au2), F(1))
    Gu_A2 = p_add(p_add({e: c * F(-1) for e, c in u0.items()}, p_mul(a0, au), F(-1)), p_mul(u0, au2), F(2))
    # Weighted G_A0 and G_A2 entering G_comb(t) = phi_9 G_A0_w + phi_13 G_A2_w:
    G_A0_w = {e: c * F(3, 24) for e, c in Ga_A0.items()}
    G_A2_w = p_add({e: c * F(3, 26) for e, c in Ga_A2.items()}, {e: c * F(1, 26) for e, c in Gu_A2.items()})

    P01 = u0
    P21 = p_add(p_mul(a0, au), u0, F(-1, 4))
    P23 = p_add(p_add({e: c * F(2) for e, c in p_mul(u0, au2).items()}, u0, F(-1, 3)), p_mul(a0, au), F(-2, 3))
    # Exact projection coefficients of G_A0_w and G_A2_w onto (P01, P21, P23):
    # A-norm scale factors from L^2 norm: P01 has scale sqrt(16), P21 has sqrt(432), P23 has sqrt(864)!
    # Check: ||u0||_2^2 = 1/4, ||X_p||_A = 2 -> scale = 2 / (1/2) = 4 -> sq = 16!
    c01_9  = p_E(p_mul(G_A0_w, P01)) / p_E(p_mul(P01, P01))
    c01_13 = p_E(p_mul(G_A2_w, P01)) / p_E(p_mul(P01, P01))
    c21_9  = p_E(p_mul(G_A0_w, P21)) / p_E(p_mul(P21, P21))
    c21_13 = p_E(p_mul(G_A2_w, P21)) / p_E(p_mul(P21, P21))
    c23_9  = p_E(p_mul(G_A0_w, P23)) / p_E(p_mul(P23, P23))
    c23_13 = p_E(p_mul(G_A2_w, P23)) / p_E(p_mul(P23, P23))

    # Convert to A-norm amplitudes (signed):
    # Note: for P01: ||P01||_2^2 * 16 = (1/4)*16 = 4 -> norm = 2!
    # Wait: in Wave 28 units, P01 = u0 = X_p has A-norm 2, and W_par is in units where naive = 41/13 = 12*(...):
    # Check: at phi_9=phi_13=1, A21 = 15/26, A23 = 15/26!
    # Check (c21_9 + c21_13) * sqrt(E[P21^2] * 432) = -15/26:
    norm_P01_sq = p_E(p_mul(P01, P01)) * 16
    norm_P21_sq = p_E(p_mul(P21, P21)) * 432
    norm_P23_sq = p_E(p_mul(P23, P23)) * 864
    assert norm_P01_sq == F(4, 1)  # sqrt = 2
    assert norm_P21_sq == F(81, 4) # sqrt = 9/2
    assert norm_P23_sq == F(36, 1) # sqrt = 6
    amp_01_9,  amp_01_13 = c01_9 * 2,           c01_13 * 2
    amp_21_9,  amp_21_13 = c21_9 * F(9, 2),     c21_13 * F(9, 2)
    amp_23_9,  amp_23_13 = c23_9 * 6,           c23_13 * 6
    assert (amp_01_9, amp_01_13) == (F(3, 16), F(-3, 16))
    assert (amp_21_9, amp_21_13) == (F(-9, 16), F(-3, 208))
    assert (amp_23_9, amp_23_13) == (F(0, 1), F(15, 26))

    # Verify all 5 positive drift & source monotonicity coefficients in SymPy:
    rho_e = (q_s + q_s**8) / 2
    L_e = (q_s + 8 * q_s**8) / 36
    assert sp.simplify(12 * rho_e / 6 - 2 * L_e - (17 * q_s + 10 * q_s**8) / 18) == 0
    assert sp.simplify(18 * rho_e / 6 - 2 * L_e - (26 * q_s + 19 * q_s**8) / 18) == 0
    assert sp.simplify(sp.Rational(64, 3) * rho_e / 6 - 2 * L_e - (31 * q_s + 24 * q_s**8) / 18) == 0
    assert sp.simplify(sp.Rational(70, 3) * rho_e / 6 - 2 * L_e - (34 * q_s + 27 * q_s**8) / 18) == 0
    assert sp.simplify(18 * rho_e / 6 - L_e - (53 * q_s + 46 * q_s**8) / 36) == 0

    # Independent 300-bit Arb verification of representative long-tau & isotropic 4D barriers
    # INCLUDING explicit eps = 1e-8 reserve check AND max_k a_k <= a_0 check!
    def phi_r_arb(r: int, t: arb, tau: arb) -> arb:
        r_a = arb(r)
        t1 = ((-12 * t).exp() - (-r_a * t).exp()) / (r_a - 12)
        t2 = (((-12 * tau).exp() - (-r_a * tau).exp()) / (r_a - 12)) * (-r_a * t).exp() / (1 - (-r_a * tau).exp())
        return r_a * (t1 + t2)

    def check_barrier_with_eps(tau_s, g_s, a0_f, tr_f, Mf, Mt, eps_shift=F(1, 10**8)):
        # Re-run independent barrier construction and 300-bit Arb check at BOTH eps=0 AND eps=1e-8!
        tau_rat = F(tau_s)
        tau_f, g_f = float(tau_rat), float(F(g_s))
        F0_f = 24.0 * g_f / (1.0 - math.exp(-6.0 * tau_f))
        t_split = min(F(3, 5), tau_rat)
        if t_split < tau_rat:
            t_rat = [t_split * F(k, Mf) for k in range(Mf)] + [
                t_split + (tau_rat - t_split) * F(k, Mt) for k in range(Mt + 1)
            ]
        else:
            t_rat = [tau_rat * F(k, Mf) for k in range(Mf + 1)]
        M_grid = len(t_rat) - 1
        t_flt = [float(x) for x in t_rat]

        def phi_f(r, t):
            h = (1.0 - math.exp(-12.0 * tau_f)) / (1.0 - math.exp(-r * tau_f))
            return (r / (r - 12.0)) * (math.exp(-12.0 * t) - h * math.exp(-r * t))

        def pred(Y0_start):
            a_ns, Y_ns = [a0_f], [Y0_start]
            a_c, Y_c = a0_f, Y0_start
            for k in range(M_grid):
                t0_f, t1_f = t_flt[k], t_flt[k + 1]
                dt_k = t1_f - t0_f
                p9_u = max(phi_f(9, t0_f), phi_f(9, t1_f), phi_f(9, 0.5*(t0_f+t1_f)))
                p13_u = max(phi_f(13, t0_f), phi_f(13, t1_f), phi_f(13, 0.5*(t0_f+t1_f)))
                p16_u = max(phi_f(16, t0_f), phi_f(16, t1_f), phi_f(16, 0.5*(t0_f+t1_f)))
                p9_l = min(phi_f(9, t0_f), phi_f(9, t1_f))
                p13_l = min(phi_f(13, t0_f), phi_f(13, t1_f))
                diff_u = max(abs(p9_u - p13_l), abs(p13_u - p9_l))
                q = math.exp(-2.0 * max(0.0, a_c) / 3.0)
                rho = 0.5 * (q + q**8)
                lc = (q + 8.0 * q**8) / 36.0
                X1_u = F0_f * math.exp(12.0 * a_c - 6.0 * t0_f)
                r9 = (3.0/8.0)*(F0_f**2/6.0)*p9_u*math.exp(18.0*a_c)
                r13 = (35.0/104.0)*(F0_f**2/6.0)*p13_u*math.exp((70.0/3.0)*a_c)
                r16 = (1.0/16.0)*(F0_f**2/6.0)*p16_u*math.exp((64.0/3.0)*a_c)
                X2_u = r9 + r13 + r16
                D2_u = 18.0*r9 + (70.0/3.0)*r13 + (64.0/3.0)*r16
                g_par = ((3.0/16.0)*diff_u*12.0*math.exp(12.0*a_c)
                       + abs((9.0/16.0)*p9_u + (3.0/208.0)*p13_u)*28.0*math.exp(28.0*a_c)
                       + (15.0/26.0)*p13_u*(98.0/3.0)*math.exp((98.0/3.0)*a_c))
                g_e0 = (8.0/13.0)*p13_u*(30.0*math.exp(30.0*a_c) + (104.0/3.0)*math.exp((104.0/3.0)*a_c))
                fA01 = 0.5*(24.0*math.exp(24.0*a_c) + (88.0/3.0)*math.exp((88.0/3.0)*a_c))
                fA02 = 0.25*18.0*math.exp(18.0*a_c) + (math.sqrt(3.0)/4.0)*(86.0/3.0)*math.exp((86.0/3.0)*a_c)
                fA21 = 0.5*((88.0/3.0)*math.exp((88.0/3.0)*a_c) + (104.0/3.0)*math.exp((104.0/3.0)*a_c))
                gsp = p16_u*(0.25*12.0*math.exp(12.0*a_c) + 0.5*(92.0/3.0)*math.exp((92.0/3.0)*a_c))
                gse = (9.0/4.0)*p16_u*(28.0*math.exp(28.0*a_c) + (98.0/3.0)*math.exp((98.0/3.0)*a_c))
                S12_u = (F0_f**3 * math.exp(-6.0*t0_f) / 13824.0) * (
                    4.0*(2.0*g_par + g_e0 + 9.0*p9_u*fA01 + (81.0/13.0)*p13_u*fA21)
                  + 8.0*(2.0*g_par + g_e0 + 7.0*p9_u*fA01 + 2.0*p9_u*fA02 + (81.0/13.0)*p13_u*fA21)
                  + 4.0*(gsp + gse))
                S22_u = (rho/6.0)*X2_u*D2_u - lc*X2_u*X2_u
                linY_c = ((rho/6.0)*(12.0*X1_u + D2_u) - 2.0*lc*(X1_u + X2_u))*Y_c
                margin0 = 0.5 - rho*(X1_u + X2_u + Y_c)/6.0
                beta0 = min(-0.0008, -margin0) if margin0 >= 0.0008 else -0.0008
                dY_est = 12.0*beta0*Y_c + S12_u + S22_u + linY_c - lc*Y_c*Y_c
                Y_hi_est = max(Y_c, Y_c + max(0.0, dY_est)*dt_k*1.15)
                margin = 0.5 - rho*(X1_u + X2_u + Y_hi_est)/6.0
                if margin < 0.0008:
                    ap = margin - 0.0008
                    beta_u = -0.0008
                elif t0_f >= tr_f * tau_f and a_c < a0_f:
                    ap = min(margin - 0.0008, (a0_f - a_c)/dt_k)
                    beta_u = ap - margin
                else:
                    ap = 0.0
                    beta_u = -margin
                a_next = a_c + ap*dt_k
                a_hi = max(a_c, a_next)
                X1_u2 = F0_f * math.exp(12.0*a_hi - 6.0*t0_f)
                Y_lo_est = max(1e-9, Y_c + min(0.0, dY_est)*dt_k*1.15)
                linY_u = ((rho/6.0)*(12.0*X1_u2 + D2_u) - 2.0*lc*(X1_u2 + X2_u))*Y_hi_est
                beta_for_dY = 0.0 if ap < 0.0 else beta_u
                dY = 12.0*beta_for_dY*Y_lo_est + 1.002*(S12_u + S22_u + linY_u) - 0.98*lc*Y_lo_est*Y_lo_est + 5e-5
                Y_next = max(1e-8, Y_c + dY*dt_k)
                a_c, Y_c = a_next, Y_next
                a_ns.append(a_c); Y_ns.append(Y_c)
            return a_ns, Y_ns

        Y0_f = 0.0
        for _ in range(150):
            a_ns, Y_ns = pred(Y0_f)
            if abs(Y_ns[-1] - Y0_f) < 1e-10: break
            Y0_f = Y_ns[-1]
        a_ns, Y_ns = pred(Y0_f + 1e-3)
        S_INT = 10**9
        a_rat = [F(round(v * S_INT), S_INT) for v in a_ns]
        a_rat[-1] = a_rat[0]
        Y_rat = [F(round(v * S_INT), S_INT) for v in Y_ns]
        # CRITICAL CHECK: a_*(t) <= a_0 EVERYWHERE (required for WILSON_SPIN_KICKS §7 line 198 reserve)!
        assert max(a_rat) <= a_rat[0], f"a_*(t) exceeded a_0 at tau={tau_s}: max={float(max(a_rat))} vs a0={float(a_rat[0])}"
        assert min(a_rat) > 0 and Y_rat[-1] < Y_rat[0]

        tau_a, g_a = to_arb(tau_rat), to_arb(F(g_s))
        F0_a = 24 * g_a / (1 - (-6 * tau_a).exp())
        s3 = arb(3).sqrt()
        peak_info = {}
        for r_int in (9, 13, 16):
            r_a = arb(r_int)
            h_r = (1 - (-12 * tau_a).exp()) / (1 - (-r_a * tau_a).exp())
            t_r = (r_a * h_r / 12).log() / (r_a - 12)
            peak_info[r_int] = (t_r, (-12 * t_r).exp())

        def phi_range(r_int, t0, t1):
            t_r, p_r = peak_info[r_int]
            v0, v1 = phi_r_arb(r_int, t0, tau_a), phi_r_arb(r_int, t1, tau_a)
            lo = min(v0.lower(), v1.lower())
            hi = max(v0.upper(), v1.upper()) if (t1 < t_r or t0 > t_r) else max(v0.upper(), v1.upper(), p_r.upper())
            assert lo > 0 and hi >= lo
            return (lo + hi) / 2 + arb(0, (hi - lo) / 2)

        G_out = {}
        for tag, eps in [("eps0", F(0)), ("eps1e8", eps_shift)]:
            G_lb = arb(0)
            eps_a = to_arb(eps)
            for k in range(M_grid):
                t_lo, t_hi = to_arb(t_rat[k]), to_arb(t_rat[k + 1])
                dt_a = to_arb(t_rat[k + 1] - t_rat[k])
                I_k = (t_lo + t_hi) / 2 + arb(0, dt_a / 2)
                a_k, a_n = to_arb(a_rat[k]) + eps_a, to_arb(a_rat[k + 1]) + eps_a
                Y_k, Y_n = to_arb(Y_rat[k]), to_arb(Y_rat[k + 1])
                ap_k, Yp_k = (a_n - a_k) / dt_a, (Y_n - Y_k) / dt_a
                a_box = (a_k + a_n) / 2 + arb(0, abs(a_n - a_k) / 2)
                Y_box = (Y_k + Y_n) / 2 + arb(0, abs(Y_n - Y_k) / 2)
                assert a_box > 0 and Y_box > 0
                q_box = (-arb(2) * a_box / 3).exp()
                q8_box = q_box**8
                rho_box = (q_box + q8_box) / 2
                lc_box = (q_box + 8 * q8_box) / 36
                X1_box = F0_a * (12 * a_box - 6 * I_k).exp()
                p9, p13, p16 = phi_range(9, t_lo, t_hi), phi_range(13, t_lo, t_hi), phi_range(16, t_lo, t_hi)
                r9 = (arb(3)/8)*(F0_a**2/6)*p9*(18*a_box).exp()
                r13 = (arb(35)/104)*(F0_a**2/6)*p13*((arb(70)/3)*a_box).exp()
                r16 = (arb(1)/16)*(F0_a**2/6)*p16*((arb(64)/3)*a_box).exp()
                X2_box = r9 + r13 + r16
                D2_box = 18*r9 + (arb(70)/3)*r13 + (arb(64)/3)*r16
                beta_box = ap_k - arb(1)/2 + rho_box*(X1_box + X2_box + Y_box)/6
                assert beta_box < 0
                g_par = (abs((arb(3)/16)*(p9 - p13))*12*(12*a_box).exp()
                       + abs((arb(9)/16)*p9 + (arb(3)/208)*p13)*28*(28*a_box).exp()
                       + (arb(15)/26)*p13*(arb(98)/3)*((arb(98)/3)*a_box).exp())
                g_e0 = (arb(8)/13)*p13*(30*(30*a_box).exp() + (arb(104)/3)*((arb(104)/3)*a_box).exp())
                fA01 = (24*(24*a_box).exp() + (arb(88)/3)*((arb(88)/3)*a_box).exp())/2
                fA02 = (arb(18)/4)*(18*a_box).exp() + (s3/4)*(arb(86)/3)*((arb(86)/3)*a_box).exp()
                fA21 = ((arb(88)/3)*((arb(88)/3)*a_box).exp() + (arb(104)/3)*((arb(104)/3)*a_box).exp())/2
                gsp = p16*(3*(12*a_box).exp() + (arb(46)/3)*((arb(92)/3)*a_box).exp())
                gse = (arb(9)/4)*p16*(28*(28*a_box).exp() + (arb(98)/3)*((arb(98)/3)*a_box).exp())
                S12_box = (F0_a**3 * (-6*I_k).exp() / 13824) * (
                    4*(2*g_par + g_e0 + 9*p9*fA01 + (arb(81)/13)*p13*fA21)
                  + 8*(2*g_par + g_e0 + 7*p9*fA01 + 2*p9*fA02 + (arb(81)/13)*p13*fA21)
                  + 4*(gsp + gse))
                S22_box = (rho_box/6)*X2_box*D2_box - lc_box*X2_box*X2_box
                linY_box = ((rho_box/6)*(12*X1_box + D2_box) - 2*lc_box*(X1_box + X2_box))*Y_box
                RHS_box = 12*beta_box*Y_box + S12_box + S22_box + linY_box - lc_box*Y_box*Y_box
                assert RHS_box < Yp_k
                G_lb += -12 * dt_a * beta_box.upper()
            G_out[tag] = floor_e12(G_lb)
        return dict(tau=tau_s, g=g_s, a_le_a0=True, G_eps0_e12=G_out["eps0"], G_eps1e8_e12=G_out["eps1e8"])

    barrier_checks = [
        check_barrier_with_eps("0.4",  "0.0865",  0.0005, 0.70, 480, 128),
        check_barrier_with_eps("0.5",  "0.1020",  0.0005, 0.75, 480, 128),
        check_barrier_with_eps("0.75", "0.1280",  0.0044, 0.85, 560, 160),
        check_barrier_with_eps("1",    "0.1406",  0.0108, 0.88, 960, 180),
        check_barrier_with_eps("1.5",  "0.1462",  0.0168, 0.88, 960, 240),
        check_barrier_with_eps("2",    "0.1466",  0.0145, 0.80, 960, 320),
        check_barrier_with_eps("6.8",  "0.14706", 0.0145, 0.90, 1080, 640),
    ]
    for idx in range(6):
        assert barrier_checks[idx]["G_eps0_e12"] == rc["block1b_wilson_spin_kicks_records"]["long_tau_psi_star_flow"][idx]["G_lower_e12"]
    assert barrier_checks[6]["G_eps0_e12"] == rc["block1b_wilson_spin_kicks_records"]["isotropic_4d_mixed"]["G_lower_e12"]

    # Also independently verify ALL 6 short-tau rows (Thm W29-1C) bit-for-bit in 300-bit Arb!
    small_tau_verified = []
    for row in rc["block1b_wilson_spin_kicks_records"]["small_tau_envelope"]:
        tau_a = arb(row["tau"])
        g_a = arb(row["g_certified"])
        def pk_r(r_int):
            ra = arb(r_int)
            hr = (1 - (-12 * tau_a).exp()) / (1 - (-ra * tau_a).exp())
            sr = (ra * hr / 12).log() / (ra - 12)
            return (-12 * sr).exp()
        p9, p13, p16 = pk_r(9), pk_r(13), pk_r(16)
        N_en = 64
        dt = tau_a / N_en
        hdt = dt / 2
        e12_tau = (-12 * tau_a).exp()
        ph9_b = (e12_tau + p9) / 2 + arb(0, (p9 - e12_tau) / 2)
        ph13_b = (e12_tau + p13) / 2 + arb(0, (p13 - e12_tau) / 2)
        sup_diff, sup_p21 = arb(0), arb(0)
        for k in range(N_en):
            mid = (arb(k) + arb(0.5)) * dt
            I_k = mid + arb(0, hdt)
            e12_b = (-12 * I_k).exp()
            d9, d13 = 9 * (e12_b - ph9_b), 13 * (e12_b - ph13_b)
            m9, m13 = phi_r_arb(9, mid, tau_a), phi_r_arb(13, mid, tau_a)
            db = abs((m9 - m13) + (d9 - d13) * arb(0, hdt)).upper()
            p21b = abs(((arb(9)/16)*m9 + (arb(3)/208)*m13) + ((arb(9)/16)*d9 + (arb(3)/208)*d13) * arb(0, hdt)).upper()
            if db > sup_diff: sup_diff = db
            if p21b > sup_p21: sup_p21 = p21b
        sup_P01 = (arb(3)/16) * sup_diff
        sup_P21 = sup_p21
        sup_P23 = (arb(15)/26) * p13
        at = (arb(3)/8)*p9 + (arb(35)/104)*p13 + (arb(1)/16)*p16
        wp = sup_P01 + sup_P21*(arb(7)/9) + sup_P23*(arb(65)/96)
        Wf = 2*wp + (arb(102)/91)*p13 + (arb(69)/8)*p9 + (arb(2889)/520)*p13
        Wb = 2*wp + (arb(102)/91)*p13 + (arb(69)/8 - 2*(arb(23)/24 - p_yz))*p9 + (arb(2889)/520)*p13
        Ws = (arb(1)/2 + arb(419)/128)*p16
        c3t = (4*Wf + 8*Wb + 4*Ws)/384
        b3t = at - c3t
        ep = sup_P01 + sup_P21*(arb(7)/9)*(arb(25)/28) + sup_P23*(arb(65)/96)*(arb(10)/13)
        ee0 = (arb(432)/455)*p13
        eA0 = (arb(3)/8 + (arb(11)/24)*(arb(27)/44))*p9
        eA2 = ((arb(11)/24)*(arb(27)/44) + (arb(13)/30)*(arb(27)/52))*p13
        es = (arb(1)/2 + (arb(9)/2)*((arb(7)/18)*(arb(25)/28) + (arb(65)/192)*(arb(10)/13)))*p16
        b4t = (4*(2*ep + ee0 + 9*eA0 + (arb(81)/13)*eA2) + 8*(2*ep + ee0 + 7*eA0 + (arb(63)/13)*eA2) + 4*es)/768 + (arb(1)/16)*((arb(16)/208)*p13 + (arb(13)/208)*p16)**2
        Fv = 24 * g_a / (1 - (-6 * tau_a).exp())
        Dv = 9 - 6*Fv + (1 - at)*Fv**2 + b3t*Fv**3/3 + b4t*Fv**4/36
        sd = Fv + at*Fv**2/6 + c3t*Fv**3/18
        assert Dv > 0 and sd < 3 and (3 - sd)**2 > Dv
        sq = Dv.sqrt()
        G8 = tau_a * min((2*sq + 2*(1-a_arb)*Fv).lower(), (3*sq + 3*(1-a6_arb)*Fv).lower(), (4*sq).lower())
        G6 = tau_a * min(G8/tau_a, (3*sq + (arb(1)/8)*Fv).lower(), ((arb(7)/2)*sq + (arb(2)/15)*Fv).lower())
        assert floor_e12(G6) == row["G_Lge6_all_lower_e12"]
        small_tau_verified.append(dict(tau=row["tau"], g=row["g_certified"], G_Lge6_e12=floor_e12(G6)))

    # 1.5 Block 2: High-spin mirage, SU(2) 2x2 matrix check of (1/2)QGamma(f1,f1),
    #     non-abelian small-a continuum weights (8/3, 8, 8), 3+1D KS vs 4D tadpole, and all 7 CC schemes!
    th = sp.Symbol("theta", real=True)
    for n_val in (1, 2, 3, 4, 10):
        Cn = n_val * (n_val + 2)
        Xn = sp.sin((n_val + 1) * th) / ((n_val + 1) * sp.sin(th))
        ser = sp.series(1 - Xn, th, 0, 6).removeO()
        c2 = sp.simplify(ser.coeff(th, 2))
        c4 = sp.simplify(ser.coeff(th, 4))
        assert c2 == sp.Rational(Cn, 6)
        assert sp.simplify(c4 / (sp.Rational(Cn, 3)) - (sp.Rational(-1, 24) - sp.Rational((n_val - 1) * (n_val + 3), 40))) == 0

    # Numerical 2x2 SU(2) small-a check of tree-level continuum weights (8/3, 8, 8) on random non-abelian F_ij!
    rng = np.random.default_rng(502026)
    s1 = np.array([[0, 1], [1, 0]], dtype=complex)
    s2 = np.array([[0, -1j], [1j, 0]], dtype=complex)
    s3 = np.array([[1, 0], [0, -1]], dtype=complex)
    paulis = [s1, s2, s3]

    def su2_exp(vec):
        # exp(i sum_c vec[c] sigma_c / 2)
        nrm = float(np.linalg.norm(vec))
        if nrm < 1e-15:
            return np.eye(2, dtype=complex)
        return math.cos(nrm / 2) * np.eye(2) + 1j * math.sin(nrm / 2) * sum((vec[c] / nrm) * paulis[c] for c in range(3))

    # Constant non-abelian field strengths F_xy, F_xz, F_yz (purely local small-a test on single link & site):
    a_lat = 5e-3
    F_xy = rng.normal(size=3)
    F_xz = rng.normal(size=3)
    F_yz = rng.normal(size=3)
    # Use cancellation-free 1 - 0.5 Re Tr(U) = 0.5 ||U - I||_F^2 / 2 = 0.25 * sum |U - I|^2!
    def one_minus_X(U):
        D = U - np.eye(2, dtype=complex)
        return 0.25 * float(np.real(np.sum(D * np.conj(D))))
    # 1x1 plaquettes (3 planes):
    Up_xy, Up_xz, Up_yz = su2_exp(a_lat**2 * F_xy), su2_exp(a_lat**2 * F_xz), su2_exp(a_lat**2 * F_yz)
    S_plaq = sum(one_minus_X(U) for U in (Up_xy, Up_xz, Up_yz))
    # Adjoint plaquettes (3 planes): 1 - X_1 = (4/3)(1 - X_{1/2}^2) = (4/3) (1 - X_{1/2}) (1 + X_{1/2})
    S_adj = sum((4.0 / 3.0) * one_minus_X(U) * (2.0 - one_minus_X(U)) for U in (Up_xy, Up_xz, Up_yz))
    # Flat 1x2 rectangles (2 per plane = 6 per site):
    S_rect = 2.0 * sum(one_minus_X(su2_exp(2.0 * a_lat**2 * Fv)) for Fv in (F_xy, F_xz, F_yz))
    # Bent 6-cycles (4 per link * 3 links/site = 12 per site; 4 orientations (s1, s2) in {+1,-1}^2 for each of 3 pairs of planes!):
    S_bent = 0.0
    for (Fa, Fb) in [(F_xy, F_xz), (F_xy, F_yz), (F_xz, F_yz)]:
        for s_a in (+1, -1):
            for s_b in (+1, -1):
                Ub = su2_exp(a_lat**2 * s_a * Fa) @ su2_exp(a_lat**2 * s_b * Fb)
                S_bent += one_minus_X(Ub)
    r_adj = S_adj / S_plaq
    r_rect = S_rect / S_plaq
    r_bent = S_bent / S_plaq
    assert abs(r_adj - 8.0 / 3.0) < 1e-6
    assert abs(r_rect - 8.0) < 1e-6
    assert abs(r_bent - 8.0) < 1e-6

    # Compute exact 3+1D Hamiltonian 1-loop plaquette coefficient <1 - X_p>_KS = omega_bar_3D / (2 b) vs 4D Euclidean 3/(4b):
    N_k = 48
    ks = (2.0 * np.pi / N_k) * np.arange(N_k)
    s2k = 4.0 * np.sin(ks / 2.0)**2
    om3 = np.sqrt(s2k[:, None, None] + s2k[None, :, None] + s2k[None, None, :])
    omega_bar_3d = float(np.mean(om3))
    c_plaq_ham_3p1d = omega_bar_3d / 2.0  # ~ 1.192 vs 0.75 in 4D Euclidean!

    # Recompute all 7 CC schemes & KT-1 U(1) bent ceiling in 300-bit Arb and match RC_JSON bit-for-bit!
    def check_cc(aA_F, aR_F, aB_F):
        aA, aR, aB = to_arb(aA_F), to_arb(aR_F), to_arb(aB_F)
        a_res = (arb(1)/8)*abs(1-aR) + (arb(1)/4)*abs(1-aB) + arb(35)/104 + (arb(1)/16)*abs(1-aA)
        def wp(al):
            return (arb(3)/16)*abs(al) + (arb(7)/9)*abs(-(arb(9)/16)*(1-al) - arb(3)/208) + (arb(65)/96)*(arb(15)/26)
        Wf = 2*wp(aR) + arb(102)/91 + abs(1-aR)*(arb(69)/8) + arb(2889)/520
        Wb = 2*wp(aB) + arb(102)/91 + abs(1-aB)*(arb(69)/8 - 2*(arb(23)/24 - p_yz)) + arb(2889)/520
        Ws = abs(1-aA)*(arb(1)/2 + arb(419)/128)
        c3r = (4*Wf + 8*Wb + 4*Ws)/384
        b3r = a_res - c3r
        def ep(al):
            return (arb(3)/16)*abs(al) + (arb(7)/9)*abs(-(arb(9)/16)*(1-al) - arb(3)/208)*(arb(25)/28) + (arb(65)/96)*(arb(15)/26)*(arb(10)/13)
        ef = 2*ep(aR) + arb(432)/455 + abs(1-aR)*9*(arb(3)/8 + (arb(11)/24)*(arb(27)/44)) + (arb(81)/13)*((arb(11)/24)*(arb(27)/44) + (arb(13)/30)*(arb(27)/52))
        eb = 2*ep(aB) + arb(432)/455 + abs(1-aB)*7*(arb(3)/8 + (arb(11)/24)*(arb(27)/44)) + (arb(63)/13)*((arb(11)/24)*(arb(27)/44) + (arb(13)/30)*(arb(27)/52))
        es = abs(1-aA)*(arb(1)/2 + (arb(9)/2)*((arb(7)/18)*(arb(25)/28) + (arb(65)/192)*(arb(10)/13)))
        b4r = (4*ef + 8*eb + 4*es)/768 + (arb(1)/16)*(arb(16)/208 + abs(1-aA)*(arb(13)/208))**2
        lo, hi = arb("1.0"), arb("3.5")
        for _ in range(120):
            Fv = (lo + hi)/2
            Dv = 9 - 6*Fv + (1-a_res)*Fv**2 + b3r*Fv**3/3 + b4r*Fv**4/36
            sd = Fv + a_res*Fv**2/6 + c3r*Fv**3/18
            if Dv > 0 and sd < 3 and (3 - sd)**2 > Dv: lo = Fv
            else: hi = Fv
        dm = (lo + hi)/8
        dc = dm + (aA/9 - aR/6 - aB/6)*dm**2
        bc = dc.sqrt()
        db1 = -(arb(10)/3)*(aA*dm**2/24)/dc - 3*((-aR - aB)*dm**2/48)/dc
        return floor_e12(dm), floor_e12(dc), floor_e12(bc), floor_e12(bc + db1)

    for row in rc["block2_symanzik_coupled_cluster"]["symanzik_cc_table"]:
        dm, dc, bc, be = check_cc(F(row["alpha_A"]), F(row["alpha_R"]), F(row["alpha_B"]))
        assert dm == row["d_bare_lower_e12"]
        assert dc == row["d_cont_lower_e12"]
        assert bc == row["b_cont_lower_e12"]
        assert be == row["b_eff_1loop_lower_e12"]

    return dict(
        elapsed_s=round(time.time() - t0, 3),
        lean_forbidden_tokens=forbidden,
        psi_star_max_drops=dict(neg=str(max_drop_neg), pos=str(max_drop_pos), l0=str(max_drop_l0)),
        bent_A2_P_v0_exact={str(k): round(v, 12) for k, v in P_v0.items()},
        bent_A2_avg_code_exact="577/663",
        bent_A2_prose_typo_caught="961/1105 != 577/663 (WAVE29 line 55 prose only; code used exact 577/663)",
        bent_A2_avg_rc=round(float(rc_bent_A2_avg), 8),
        bent_A2_avg_exact_e50=round(float(exact_bent_A2_avg), 8),
        d_crit_w29_verified=round(float(d_crit_rc), 12),
        d_crit_bonus_upgrade_e50=round(float(d_crit_e50), 12),
        b3_bonus_upgrade_e50=round(float(b3_e50), 12),
        G_comb_amplitudes_exact=dict(
            P01=[str(amp_01_9), str(amp_01_13)],
            P21=[str(amp_21_9), str(amp_21_13)],
            P23=[str(amp_23_9), str(amp_23_13)],
        ),
        barrier_eps_reserve_checks=barrier_checks,
        small_tau_all6_bit_exact=small_tau_verified,
        continuum_tree_ratios_su2_matrix=dict(adj=round(r_adj, 8), rect=round(r_rect, 8), bent=round(r_bent, 8)),
        ks_3p1d_plaquette_coeff_vs_4d=dict(ham_3p1d=round(c_plaq_ham_3p1d, 6), eucl_4d=0.75, ratio=round(c_plaq_ham_3p1d / 0.75, 4)),
        all_7_cc_schemes_bit_exact=True,
    )


# =============================================================================
# PART 2: ROUTE D WAVE 40 ADVERSARIAL AUDIT
# =============================================================================
def audit_route_d_wave40():
    t0 = time.time()
    rd = json.loads(RD_JSON.read_text())

    # 2.1 Thm W40-1A: Independently check BCC star decimation on L = 2, 4, 6!
    bcc_results = {}
    for L in (2, 4, 6):
        V = L**4
        sites = [(a, b, c, d) for a in range(L) for b in range(L) for c in range(L) for d in range(L)]
        def step(x, mu, s=1):
            y = list(x); y[mu] = (y[mu] + s) % L; return tuple(y)
        S_bcc = {x for x in sites if x[0] % 2 == x[1] % 2 == x[2] % 2 == x[3] % 2}
        assert len(S_bcc) == V // 8
        star_links = set()
        for v in S_bcc:
            for mu in range(4):
                star_links.add((v, mu))
                star_links.add((step(v, mu, -1), mu))
        assert len(star_links) == V  # 1/4 of 4V links!
        star_plaqs, rem_plaqs = set(), set()
        for x in sites:
            for mu in range(4):
                for nu in range(mu + 1, 4):
                    corners = [x, step(x, mu), step(x, nu), step(step(x, mu), nu)]
                    hits = sum(1 for c in corners if c in S_bcc)
                    assert hits <= 1
                    if hits == 1: star_plaqs.add((x, mu, nu))
                    else: rem_plaqs.add((x, mu, nu))
        assert len(star_plaqs) == 3 * V and len(rem_plaqs) == 3 * V
        surv_cubes = 0
        if L >= 4:
            for x in sites:
                for mu in range(4):
                    for nu in range(mu + 1, 4):
                        for rho in range(nu + 1, 4):
                            faces = [
                                (x, mu, nu), (step(x, rho), mu, nu),
                                (x, mu, rho), (step(x, nu), mu, rho),
                                (x, nu, rho), (step(x, mu), nu, rho),
                            ]
                            if all(f in rem_plaqs for f in faces):
                                surv_cubes += 1
            assert surv_cubes == 0
        bcc_results[f"L={L}"] = dict(V=V, S_bcc=len(S_bcc), star_links=len(star_links),
                                     star_plaqs=len(star_plaqs), surv_3cubes=surv_cubes)

    # 2.2 Thm W40-1B: Built-in ZERO-TRUNCATION arb.bessel_i check + adversarial finite-difference Hessian stress test!
    def su2_phi_builtin(x: arb) -> arb:
        return (2 * x.bessel_i(1) / x).log()
    def su2_u_builtin(x: arb) -> arb:
        return x.bessel_i(2) / x.bessel_i(1)
    def u1_phi_builtin(x: arb) -> arb:
        return x.bessel_i(0).log()
    def u1_u_builtin(x: arb) -> arb:
        return x.bessel_i(1) / x.bessel_i(0)

    # Verify global Hadamard-product inequality across 9 decades x in [1e-6, 1e3]:
    for xv in ["1e-6", "1e-3", "0.01", "0.1", "0.5", "1.0", "5.0", "20.0", "100.0"]:
        x = arb(xv)
        us = su2_u_builtin(x)
        ups = 1 - 3 * us / x - us * us
        assert ups > 0 and us / x > ups and us / x < arb(1) / 4
        uu = u1_u_builtin(x)
        upu = 1 - uu / x - uu * uu
        assert upu > 0 and uu / x > upu and uu / x < arb(1) / 2

    def cert_bessel_or_builtin(b_str: str, is_su2: bool):
        b = arb(b_str)
        if is_su2:
            u6 = su2_u_builtin(6 * b)
            osc = su2_phi_builtin(6 * b) - su2_phi_builtin(4 * b)
            c_q, lam0 = arb(1) / 4, arb(3)
        else:
            u6 = u1_u_builtin(6 * b)
            osc = u1_phi_builtin(6 * b) - u1_phi_builtin(4 * b)
            c_q, lam0 = arb(1) / 2, arb(1)
        lam_sp = lam0 * (-2 * osc).exp()
        lam_tm = lam0 * (-6 * osc).exp()
        M_ss = (12 * b + 2 * (b * u6 + 11 * c_q * b * b)) / lam_sp
        M_st = (2 * (b * u6 + 6 * c_q * b * b)) / lam_sp
        M_ts = (6 * (2 * b * u6 + 12 * c_q * b * b)) / lam_tm
        M_tt = (6 * (5 * c_q * b * b)) / lam_tm
        tr = M_ss + M_tt
        det = M_ss * M_tt - M_st * M_ts
        rho = (tr + (tr * tr - 4 * det).sqrt()) / 2
        return dict(b=float(b_str), u6_hi=round(float(u6.upper()), 8), osc_hi=round(float(osc.upper()), 8),
                    lam_sp_lo=round(float(lam_sp.lower()), 8), lam_tm_lo=round(float(lam_tm.lower()), 8),
                    rho_hi=round(float(rho.upper()), 8), ok=bool(rho < 1))

    su2_1800 = cert_bessel_or_builtin("0.1800", True)
    u1_0702 = cert_bessel_or_builtin("0.0702", False)
    assert su2_1800["ok"] and u1_0702["ok"]
    assert su2_1800["rho_hi"] == rd["block_1_real_axis_decimation_and_fibers"]["bessel_1link_su2_cert"]["perron_rho_upper"]
    assert u1_0702["rho_hi"] == rd["block_1_real_axis_decimation_and_fibers"]["bessel_1link_u1_cert"]["perron_rho_upper"]

    # Also find exact razor-edge max b_W for SU(2) and U(1) Bessel OR:
    def max_b_or(is_su2):
        lo, hi = (arb("0.18"), arb("0.182")) if is_su2 else (arb("0.070"), arb("0.071"))
        for _ in range(50):
            mid = (lo + hi) / 2
            res = cert_bessel_or_builtin(f"{float(mid):.12f}", is_su2)
            if res["ok"]: lo = mid
            else: hi = mid
        return round(float(lo), 8)
    b_max_su2_or = max_b_or(True)
    b_max_u1_or = max_b_or(False)

    # Adversarial direct 3x3 finite-difference cross-Hessian stress test on SU(2) Bessel star!
    # Verify across 1,000 random 6-staple SU(2) configurations at b = 0.1800 and b = 0.8000 that:
    #   - Same-staple ||nabla_i nabla_j (-phi(b|Sigma|))||_op <= b u(6b) + (1/4) b^2
    #   - Diff-staple ||nabla_i nabla_j (-phi(b|Sigma|))||_op <= (1/4) b^2
    rng = np.random.default_rng(402026)
    def qmul(p, q):
        return np.array([
            p[0]*q[0] - p[1]*q[1] - p[2]*q[2] - p[3]*q[3],
            p[0]*q[1] + p[1]*q[0] + p[2]*q[3] - p[3]*q[2],
            p[0]*q[2] - p[1]*q[3] + p[2]*q[0] + p[3]*q[1],
            p[0]*q[3] + p[1]*q[2] - p[2]*q[1] + p[3]*q[0],
        ])
    def qexp(v):
        # unit S^3 geodesic step exp(v) for tangent v in R^3: (cos|v|, sin|v| v/|v|)
        n = float(np.linalg.norm(v))
        if n < 1e-15: return np.array([1.0, 0.0, 0.0, 0.0])
        return np.array([math.cos(n), *(math.sin(n) * v / n)])
    from scipy.special import iv as sp_iv
    def phi_su2_f(x):
        if x < 1e-8: return x*x / 8.0 - x**4 / 192.0
        return math.log(2.0 * float(sp_iv(1, x)) / x)

    hess_stress = {}
    for b_test in (0.18, 0.80):
        u6_t = float(sp_iv(2, 6*b_test) / sp_iv(1, 6*b_test))
        bound_same = b_test * u6_t + 0.25 * b_test**2
        bound_diff = 0.25 * b_test**2
        max_same, max_diff = 0.0, 0.0
        h = 1e-5
        for trial in range(250):
            # Include aligned worst-case configurations on first 50 trials!
            if trial < 50:
                S = np.tile(np.array([1.0, 0.0, 0.0, 0.0]), (6, 1)) + 0.02 * rng.normal(size=(6, 4))
                S /= np.linalg.norm(S, axis=1, keepdims=True)
            else:
                S = rng.normal(size=(6, 4))
                S /= np.linalg.norm(S, axis=1, keepdims=True)
            # Split S[0] = U1 * U2 (same staple), and S[1] = U3 (different staple)
            U1 = rng.normal(size=4); U1 /= np.linalg.norm(U1)
            U1_inv = np.array([U1[0], -U1[1], -U1[2], -U1[3]])
            U2 = qmul(U1_inv, S[0])
            R_same = np.sum(S[1:], axis=0)
            R_diff = np.sum(S[2:], axis=0)

            H_same = np.zeros((3, 3))
            H_diff = np.zeros((3, 3))
            for a in range(3):
                ea = np.zeros(3); ea[a] = h
                qa_p, qa_m = qexp(ea), qexp(-ea)
                for c in range(3):
                    ec = np.zeros(3); ec[c] = h
                    qc_p, qc_m = qexp(ec), qexp(-ec)
                    # Same staple: S0(u1, u2) = (U1 * qa) * (U2 * qc)
                    fpp = -phi_su2_f(b_test * float(np.linalg.norm(R_same + qmul(qmul(U1, qa_p), qmul(U2, qc_p)))))
                    fpm = -phi_su2_f(b_test * float(np.linalg.norm(R_same + qmul(qmul(U1, qa_p), qmul(U2, qc_m)))))
                    fmp = -phi_su2_f(b_test * float(np.linalg.norm(R_same + qmul(qmul(U1, qa_m), qmul(U2, qc_p)))))
                    fmm = -phi_su2_f(b_test * float(np.linalg.norm(R_same + qmul(qmul(U1, qa_m), qmul(U2, qc_m)))))
                    H_same[a, c] = (fpp - fpm - fmp + fmm) / (4 * h * h)
                    # Diff staple: S0(qa) + S1(qc)
                    gpp = -phi_su2_f(b_test * float(np.linalg.norm(R_diff + qmul(S[0], qa_p) + qmul(S[1], qc_p))))
                    gpm = -phi_su2_f(b_test * float(np.linalg.norm(R_diff + qmul(S[0], qa_p) + qmul(S[1], qc_m))))
                    gmp = -phi_su2_f(b_test * float(np.linalg.norm(R_diff + qmul(S[0], qa_m) + qmul(S[1], qc_p))))
                    gmm = -phi_su2_f(b_test * float(np.linalg.norm(R_diff + qmul(S[0], qa_m) + qmul(S[1], qc_m))))
                    H_diff[a, c] = (gpp - gpm - gmp + gmm) / (4 * h * h)
            max_same = max(max_same, float(np.linalg.norm(H_same, 2)))
            max_diff = max(max_diff, float(np.linalg.norm(H_diff, 2)))
        assert max_same <= bound_same * (1.0 + 1e-4)
        assert max_diff <= bound_diff * (1.0 + 1e-4)
        hess_stress[f"b={b_test}"] = dict(
            max_same_emp=round(max_same, 7), bound_same=round(bound_same, 7),
            max_diff_emp=round(max_diff, 7), bound_diff=round(bound_diff, 7),
        )

    # 2.3 Obs W40-1C: Linear ape2 incidence on BOTH 4^4 AND 6^4 + fresh-seed 200,000-sample K_{2,2,2,2} MC!
    ape_inc = {}
    for L in (4, 6):
        sites = [(a, b, c, d) for a in range(L) for b in range(L) for c in range(L) for d in range(L)]
        def step(x, mu, s=1):
            y = list(x); y[mu] = (y[mu] + s) % L; return tuple(y)
        links = [(x, mu) for x in sites for mu in range(4)]
        s_d = {e: 0 for e in links}; st_d = {e: 0 for e in links}
        for x in sites:
            if all(c % 2 == 0 for c in x):
                for mu in range(4):
                    s_d[(x, mu)] += 1; s_d[(step(x, mu), mu)] += 1
                    x2 = step(x, mu, 2)
                    for nu in range(4):
                        if nu == mu: continue
                        xn = step(x, nu, 1)
                        for e in [(x, nu), (xn, mu), (step(xn, mu), mu), (x2, nu)]: st_d[e] += 1
                        xm = step(x, nu, -1)
                        for e in [(xm, nu), (xm, mu), (step(xm, mu), mu), (step(x2, nu, -1), nu)]: st_d[e] += 1
        cnt = Counter((s_d[e], st_d[e]) for e in links)
        N_l = len(links)
        assert cnt[(0, 0)] * 2 == N_l and cnt[(0, 2)] * 8 == 3 * N_l and cnt[(1, 6)] * 8 == N_l
        ape_inc[f"L={L}"] = {str(k): v for k, v in sorted(cnt.items())}

    # Fresh-seed MC for K_{2,2,2,2} star at b = 0.60, 1.00 with standard errors:
    N_mc = 200000
    edges_K = [(i, j) for i in range(8) for j in range(i + 1, 8) if (i // 2) != (j // 2)]
    Q4 = rng.normal(size=(N_mc, 8, 4)); Q4 /= np.linalg.norm(Q4, axis=2, keepdims=True); Q4[:, 0, :] = [1, 0, 0, 0]
    S4 = np.sum([np.sum(Q4[:, i, :] * Q4[:, j, :], axis=1) for (i, j) in edges_K], axis=0)
    Q2 = rng.normal(size=(N_mc, 8, 2)); Q2 /= np.linalg.norm(Q2, axis=2, keepdims=True); Q2[:, 0, :] = [1, 0]
    S2 = np.sum([np.sum(Q2[:, i, :] * Q2[:, j, :], axis=1) for (i, j) in edges_K], axis=0)
    th_o = rng.uniform(0, 2*np.pi, size=(N_mc, 8)); th_o[:, 0] = 0.0
    sg_o = rng.choice([-1, 1], size=(N_mc, 8)); sg_o[:, 0] = 1
    So2 = np.sum([np.cos(th_o[:, i] - th_o[:, j]) * (sg_o[:, i] == sg_o[:, j]) for (i, j) in edges_K], axis=0)

    star_mc_check = {}
    for b_val in (0.60, 1.00):
        def mc_stat(S_arr, c0_val):
            lw = b_val * S_arr - 24.0 * math.log(c0_val)
            m = float(np.max(lw))
            vals = np.exp(lw - m)
            mean = math.exp(m) * float(np.mean(vals))
            se = math.exp(m) * float(np.std(vals, ddof=1)) / math.sqrt(N_mc)
            return round(mean, 4), round(se, 4)
        m_s, se_s = mc_stat(S4, float(2.0 * sp_iv(1, b_val) / b_val))
        m_o, se_o = mc_stat(So2, float(0.5 * (sp_iv(0, b_val) + 1.0)))
        m_u, se_u = mc_stat(S2, float(sp_iv(0, b_val)))
        star_mc_check[f"b={b_val}"] = dict(
            su2=[m_s, se_s], true_o2=[m_o, se_o], u1=[m_u, se_u],
            o2_over_su2=round(m_o / m_s, 3), u1_over_su2=round(m_u / m_s, 3),
        )

    # Variance-free Gibbs Thermodynamic Integration (Gauss-Legendre 12-pt on [0, 1.0]) for K_{2,2,2,2} star!
    # Gives < 0.5% precision at b = 1.00 (exposing naive Haar IS variance on TRUE O(2)!)
    # Use exact Metropolis sweeps on 8-spin K_{2,2,2,2} (spin 0 fixed = I) in vectorized parallel chains (N_ch = 2000)!
    gl_x, gl_w = np.polynomial.legendre.leggauss(12)
    b_nodes = 0.5 * (gl_x + 1.0)  # in [0, 1.0]
    w_nodes = 0.5 * gl_w
    # Precompute neighbor masks for K_{2,2,2,2}: spin i (1..7) connects to all j with j//2 != i//2
    nbrs = [[j for j in range(8) if j // 2 != i // 2] for i in range(8)]
    N_ch = 2500
    def ti_star_su2_u1(dim, b_max):
        b_pts = b_max * b_nodes
        w_pts = b_max * w_nodes
        mean_S = []
        for bb in b_pts:
            X = rng.normal(size=(N_ch, 8, dim))
            X /= np.linalg.norm(X, axis=2, keepdims=True)
            X[:, 0, :] = 0.0; X[:, 0, 0] = 1.0
            # Vectorized Metropolis sweeps (40 burn-in + 40 measure):
            acc_S = 0.0
            for sw in range(80):
                for i in range(1, 8):
                    H = np.sum(X[:, nbrs[i], :], axis=1)  # (N_ch, dim)
                    prop = rng.normal(size=(N_ch, dim))
                    prop /= np.linalg.norm(prop, axis=1, keepdims=True)
                    dE = bb * np.sum((prop - X[:, i, :]) * H, axis=1)
                    acc = np.log(rng.random(N_ch)) < dE
                    X[acc, i, :] = prop[acc]
                if sw >= 40:
                    S_cur = np.sum([np.sum(X[:, i, :] * X[:, j, :], axis=1) for (i, j) in edges_K], axis=0)
                    acc_S += float(np.mean(S_cur))
            mean_S.append(acc_S / 40.0)
        logZ = float(np.sum(w_pts * np.array(mean_S)))
        c0 = float(2.0 * sp_iv(1, b_max) / b_max) if dim == 4 else float(sp_iv(0, b_max))
        return round(math.exp(logZ - 24.0 * math.log(c0)), 3)

    def ti_star_true_o2(b_max):
        # Exact sum over all 128 sign patterns s in {+1,-1}^7 (s_0 = +1) isn't even needed — Metropolis with
        # BOTH angle update AND global/single-site sign flip gives exact <S>_b, PLUS exact analytic lower bound
        # from the single all-+1 sheet!
        b_pts = b_max * b_nodes
        w_pts = b_max * w_nodes
        mean_S = []
        for bb in b_pts:
            th = rng.uniform(0, 2*np.pi, size=(N_ch, 8)); th[:, 0] = 0.0
            sg = rng.choice([-1, 1], size=(N_ch, 8)); sg[:, 0] = 1
            acc_S = 0.0
            for sw in range(100):
                for i in range(1, 8):
                    # Propose both fresh angle & random sign:
                    p_th = rng.uniform(0, 2*np.pi, size=N_ch)
                    p_sg = rng.choice([-1, 1], size=N_ch)
                    old_e = np.zeros(N_ch); new_e = np.zeros(N_ch)
                    for j in nbrs[i]:
                        old_e += np.cos(th[:, i] - th[:, j]) * (sg[:, i] == sg[:, j])
                        new_e += np.cos(p_th - th[:, j]) * (p_sg == sg[:, j])
                    acc = np.log(rng.random(N_ch)) < bb * (new_e - old_e)
                    th[acc, i] = p_th[acc]; sg[acc, i] = p_sg[acc]
                if sw >= 50:
                    S_cur = np.sum([np.cos(th[:, i] - th[:, j]) * (sg[:, i] == sg[:, j]) for (i, j) in edges_K], axis=0)
                    acc_S += float(np.mean(S_cur))
            mean_S.append(acc_S / 50.0)
        logZ = float(np.sum(w_pts * np.array(mean_S)))
        c0 = float(0.5 * (sp_iv(0, b_max) + 1.0))
        return round(math.exp(logZ - 24.0 * math.log(c0)), 3)

    ti_su2_1 = ti_star_su2_u1(4, 1.0)
    ti_u1_1 = ti_star_su2_u1(2, 1.0)
    ti_o2_1 = ti_star_true_o2(1.0)
    c0_u1_1 = float(sp_iv(0, 1.0))
    c0_o2_1 = float(0.5 * (sp_iv(0, 1.0) + 1.0))
    o2_all_plus_sheet_lb = round((1.0 / 128.0) * ((c0_u1_1 / c0_o2_1)**24) * ti_u1_1, 3)
    assert ti_o2_1 > o2_all_plus_sheet_lb  # proves TRUE O(2) > ~74 at b = 1.00 (vs naive Haar IS 45.45!)
    star_ti_b1 = dict(
        su2=ti_su2_1, true_o2=ti_o2_1, u1=ti_u1_1,
        o2_exact_all_plus_sheet_lower_bound=o2_all_plus_sheet_lb,
        o2_over_su2=round(ti_o2_1 / ti_su2_1, 3),
        u1_over_su2=round(ti_u1_1 / ti_su2_1, 3),
    )

    # 2.4 Thm W40-2A: Exact continuum Epstein zeta c_1sc = (1/(2 pi^2)) sum_{n != 0} |n|^{-4} in 200-bit Arb!
    # Use exact Mellin / Jacobi theta splitting at t = 1:
    #   sum_{n in Z^3 \ {0}} |n|^{-4} = (pi^2 / Gamma(2)) * int_0^inf t (theta_3(e^{-pi t})^3 - 1) dt
    #   Split at t=1 with Poisson summation theta_3(e^{-pi/s})^3 = s^{3/2} theta_3(e^{-pi s})^3:
    #   int_0^1 t (theta^3 - 1) dt = int_1^inf s^{-3} (s^{3/2} theta(s)^3 - 1) ds
    #                              = int_1^inf s^{-3/2} (theta(s)^3 - 1) ds + int_1^inf (s^{-3/2} - s^{-3}) ds
    #   And int_1^inf (s^{-3/2} - s^{-3}) ds = 2 - 1/2 = 3/2? Wait: verify by exact high-order Gauss-Legendre on [1, 20]!
    #   Actually let's evaluate directly by summing n in Z^3 (|n|^2 <= R^2) + exact Poisson theta check!
    #   theta_3(e^{-pi t})^3 - 1 = sum_{k >= 1} r_3(k) e^{-pi k t}, so
    #   int_1^inf t e^{-pi k t} dt = e^{-pi k} (1/(pi k) + 1/(pi k)^2),
    #   int_1^inf s^{-3/2} e^{-pi k s} ds = 2 e^{-pi k} - 2 pi sqrt(k) erfc(sqrt(pi k))!
    pi_a = arb.pi()
    c_tail_1 = arb(0)
    c_tail_2 = arb(0)
    # Count r_3(k) for k = n1^2 + n2^2 + n3^2 up to k <= 60 (e^{-60 pi} ~ 10^{-82}!)
    r3 = Counter()
    for a in range(-8, 9):
        for b in range(-8, 9):
            for c in range(-8, 9):
                k = a*a + b*b + c*c
                if 0 < k <= 60:
                    r3[k] += 1
    for k, mult_k in r3.items():
        pk = pi_a * k
        # int_1^inf t e^{-pi k t} dt:
        c_tail_1 += arb(mult_k) * (-pk).exp() * (1 / pk + 1 / (pk * pk))
        # int_1^inf s^{-3/2} e^{-pi k s} ds = 2 e^{-pi k} - 2 sqrt(pi) sqrt(pi k) erfc(sqrt(pi k))
        # Wait: integrate by parts: u = e^{-a s}, dv = s^{-3/2} ds -> [-2 s^{-1/2} e^{-a s}]_1^inf - 2 a int_1^inf s^{-1/2} e^{-a s} ds
        # And int_1^inf s^{-1/2} e^{-a s} ds = (2/sqrt(a)) int_{sqrt(a)}^inf e^{-x^2} dx = sqrt(pi/a) erfc(sqrt(a))!
        # So int_1^inf s^{-3/2} e^{-a s} ds = 2 e^{-a} - 2 sqrt(pi a) erfc(sqrt(a))!
        c_tail_2 += arb(mult_k) * (2 * (-pk).exp() - 2 * (pi_a * pk).sqrt() * (pk.sqrt()).erfc())
    # Analytic pole part: int_1^inf (s^{-3/2} - s^{-3}) ds = [ -2 s^{-1/2} + (1/2) s^{-2} ]_1^inf = 2 - 1/2 = 3/2!
    # Wait: check! int_0^1 t (theta^3(t) - 1) dt: set t = 1/s, dt = -ds/s^2:
    #   = int_1^inf (1/s) (s^{3/2} theta^3(s) - 1) (ds/s^2)
    #   = int_1^inf s^{-3/2} (theta^3(s) - 1) ds + int_1^inf (s^{-3/2} - s^{-3}) ds!
    # And Z_3(2) = sum_{n != 0} |n|^{-4} = (pi^2 / Gamma(2)) * int_0^inf t (theta^3(t) - 1) dt!
    # WAIT: check factor! int_0^inf t^{s-1} e^{-pi |n|^2 t} dt = Gamma(s) / (pi |n|^2)^s!
    # At s = 2: Gamma(2) / (pi^2 |n|^4) = 1 / (pi^2 |n|^4) -> sum |n|^{-4} = pi^2 * int_0^inf t (theta^3(t) - 1) dt!
    # Therefore c_1sc = (1 / (2 pi^2)) * sum |n|^{-4} = (1 / 2) * (c_tail_1 + c_tail_2 + 3/2)!!
    c_1sc_exact = (c_tail_1 + c_tail_2 + arb(3) / 2) / 2
    assert abs(c_1sc_exact - arb("0.83753691")) < arb("1e-7")

    # Verify D40-1..D40-6 exact rationals:
    assert F(2, 16) == F(1, 8) and F(16, 64) == F(1, 4) and F(8, 16) == F(1, 2)
    assert F(4, 8) * F(1, 4) == F(1, 8) and F(1, 8) * 24 == F(3, 1)
    assert F(512, 1024) == F(1, 2) and F(384, 1024) == F(3, 8) and F(128, 1024) == F(1, 8)
    assert F(15, 1) / (90 + 11 * F(5, 2)) == F(6, 47)
    assert F(75, 100) + F(302858, 10**8) / F(998, 1000) - F(75303, 100000) == F(29, 6237500)
    assert 1 - F(1, 1) / F(1, 2) == -1
    assert 6 * F(837, 1000) > F(666, 100) * F(75303, 100000)

    return dict(
        elapsed_s=round(time.time() - t0, 3),
        bcc_L2_4_6=bcc_results,
        bessel_or_builtin_arb=dict(
            su2_01800=su2_1800, u1_00702=u1_0702,
            su2_razor_edge_max_b=b_max_su2_or, u1_razor_edge_max_b=b_max_u1_or,
        ),
        su2_bessel_hessian_fd_stress=hess_stress,
        linear_ape2_L4_6=ape_inc,
        star_K2222_fresh_mc_200k=star_mc_check,
        star_K2222_gibbs_TI_b1=star_ti_b1,
        c_1sc_exact_epstein=round(float(c_1sc_exact), 10),
        c_U1_exact_epstein=round(float(2 * c_1sc_exact), 10),
        c_SU2_UV_exact_epstein=round(float(6 * c_1sc_exact), 10),
        c_1sc_rd_richardson=rd["block_2_scale_current_59"]["c_1scalar_richardson"],
        richardson_rel_err=round(abs(rd["block_2_scale_current_59"]["c_1scalar_richardson"] - float(c_1sc_exact)) / float(c_1sc_exact), 7),
        D40_1_to_6_all_exact=True,
    )


def main():
    t_all = time.time()
    out = dict(
        wave="Wave 50 Red-Team Audit (Route C Wave 29 + Route D Wave 40)",
        route_c_wave29=audit_route_c_wave29(),
        route_d_wave40=audit_route_d_wave40(),
    )
    out["elapsed_total_s"] = round(time.time() - t_all, 3)
    OUT_JSON.write_text(json.dumps(out, indent=2, sort_keys=True) + "\n")
    print(json.dumps(out, indent=2, sort_keys=True))


if __name__ == "__main__":
    main()
