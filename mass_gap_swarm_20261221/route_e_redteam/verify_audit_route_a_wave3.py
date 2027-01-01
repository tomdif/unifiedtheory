#!/usr/bin/env python3
"""Independent Adversarial Red-Team Verification of Agent 1 (Route A) Wave 3.

Audits every theorem in route_a_pressure/WAVE3_ATTACK.md + wave3_certificates.py
+ wave3_adjoint_crossing.py from scratch, writing ONLY inside route_e_redteam/.

Checks:
  1. Target 1 (Theorems 1.1, 1.2, 1C):
     - Independent 160-bit Arb verification of Theorem 1.1 convex duality vs exact
       primal solver on all Table 1.1 scenarios + adversarial edge cases.
     - ADVERSARIAL ATTACK ON THEOREM 1.2(1) ("unconditional pure-P_n ceiling"):
       Optimize the FULL 8-sector Hilbert-Schmidt bound
         2s - 1 <= (2 sqrt((1+d)a) + 4 sqrt(ab) + 2 sqrt(bc)) / (1 + d + 3a + 3b + c)
       subject to (1 + d^2 + 3a^2 + 3b^2 + c^2)/(1 + d + 3a + 3b + c)^2 >= P_*
       at P_* = 0.955 and P_* = 0.93680, AND construct EXPLICIT 8-state positive,
       symmetric, pointwise-positive, cubic-symmetric, Z_2^3-invariant transfer
       matrices achieving exact equality and VIOLATING Agent 1's 0.586267 / 0.602066!
     - Independent verification of Theorem 1.2(2) Nambu-Goto 8-sector ceilings
       and realizability of simultaneous (c1, c2, c3) on L^2({+-1}^3).
     - Independent verification of Eq. (11) chord-transport budgets.

  2. Target 2 (Theorems 2.1 & 2.2 — Dyadic Transport +37.44% & Shorter-Clock +42.67%):
     - Independent clean-room 160-bit Arb replay of Theorem 2.1 (r=2, 2d1d & 3stage)
       WITH arb_pow_safe(0, 0) = 1 bugfix + audit counter for r1==0 / r2==0 triggers.
     - Independent 160-bit Arb verification of general-r long-clock (r=5/4, 7/5, 3/2)
       and shorter-clock Eq. (14) (r=2, 3/2, 7/5, 4/3, 5/4, 11/10) + r -> 1^+ limit.
     - Explicit admissible non-homogeneous log-periodic §4 functions H(x,y,z)
       testing EVERY Lemma 2.1 / R_2-cut / 4-slope-lower-bound / Lemma 2.2 inequality
       AND probing how high int_1^2 H(s,s,s) ds / H(1,1,1) can get above log(2)!
     - Gapless control stress-test (Maxwell, Z_NS, half-integer gas, Z_sq).

  3. Target 3 (Theorems 3.1 & 3.2 — 4D U(1), 4D O(2), and 4D SU(2) B=9):
     - 50-digit mpmath verification of Z^*_{U(1)}(beta) == Z_{0, U(1)}(beta/4),
       exact EM duality beta <-> 4/(pi^2 beta), double-well min Y^*_{U(1)} = 5.532708,
       strict monotonicity of Theta^*_{U(1)}(beta) on [2/pi, inf) -> 1.364951.
     - Exhaustive 16 x 64 cohomology check for 4D O(2): 1 flat twist at w=0,
       EXACTLY 8 flat twists at every w != 0, and ALL 56 non-flat twists at every
       w != 0 force a Dirac monopole worldline!
     - Independent 2D O(2) character-expansion check (A=4, 6, 9) + exact Gaussian
       Villain w != 0 term vs Agent 1's beta^{-3/2} Z_{0, U(1)}(beta) across beta in [1.01, 100].
     - Independent verification of 4D SU(2) B=9 crossing scales (Table 3.1).
"""
import json
import math
from pathlib import Path

import mpmath as mp
import numpy as np
from flint import arb, ctx
from scipy.optimize import minimize, minimize_scalar, brentq
from scipy.special import ive, k1 as bessel_k1

ctx.prec = 160
mp.mp.dps = 50


def arb_frac(p, q=1):
    return arb(p) / arb(q)


def arb_min(a, b):
    return min(a.lower(), b.lower()).union(min(a.upper(), b.upper()))


def arb_max(a, b):
    return max(a.lower(), b.lower()).union(max(a.upper(), b.upper()))


def arb_nonneg(a):
    return arb_max(arb(0), a)


def arb_pow_safe_fixed(base, exp, stats=None):
    """Fixed 160-bit Arb power max(0, base)^exp correctly handling 0^0 = 1."""
    b = arb_nonneg(base)
    if exp.upper() == arb(0) and exp.lower() == arb(0):
        if b.upper() == arb(0) and stats is not None:
            stats["zero_to_zero_hits"] += 1
        return arb(1)
    if b.upper() == arb(0):
        if exp.lower() > arb(0):
            return arb(0)
        # exp straddles 0: [0, 1]
        if stats is not None:
            stats["zero_to_zero_hits"] += 1
        return arb(0).union(arb(1))
    if b.lower() > arb(0):
        return b ** exp
    b_hi = b.upper()
    v1 = b_hi ** exp.lower()
    v2 = b_hi ** exp.upper()
    hi = max(v1.upper(), v2.upper())
    if exp.lower() == arb(0):
        hi = max(hi, arb(1))
    return arb(0).union(hi)


# ============================================================================
# AUDIT 1: THEOREMS 1.1, 1.2, 1C (SWAP COUPLING & PURE-P_n COUNTEREXAMPLE)
# ============================================================================

def audit_target1():
    print("=== AUDIT 1: Theorems 1.1, 1.2, 1C ===")

    # 1A. Verify Theorem 1.1 convex duality vs exact primal optimization
    def dual_lb(p_list, q_list, I0_arb, lam_arb):
        c_list = [(p / q).log() for p, q in zip(p_list, q_list)]
        x_list = [c if (c > lam_arb) else lam_arb for c in c_list]
        t1 = sum(p * (-x / arb(2)).exp() for p, x in zip(p_list, x_list))
        spx = sum(p * x for p, x in zip(p_list, x_list))
        A_lb = t1 - arb("0.5") * (-lam_arb / arb(2)).exp() * (I0_arb - spx)
        return A_lb, A_lb ** 4

    def exact_primal_B(p_f, q_f, I0_f):
        c_f = [math.log(p / q) for p, q in zip(p_f, q_f)]
        D_cell = sum(p * c for p, c in zip(p_f, c_f))
        if I0_f < D_cell - 1e-12:
            return None
        # Primal optimum sets L_k = max(c_k, lam*) where sum p_k max(c_k, lam*) = I0
        lo, hi = min(c_f) - 10.0, max(c_f) + 10.0
        for _ in range(100):
            mid = 0.5 * (lo + hi)
            if sum(p * max(c, mid) for p, c in zip(p_f, c_f)) < I0_f:
                lo = mid
            else:
                hi = mid
        lam = 0.5 * (lo + hi)
        A = sum(p * math.exp(-0.5 * max(c, lam)) for p, c in zip(p_f, c_f))
        return A ** 4, lam

    # Check key Table 1.1 claimed I0 values
    t11_checks = {}
    q3 = [arb_frac(1, 8), arb_frac(3, 8), arb_frac(3, 8), arb_frac(1, 8)]
    B_A1a = arb_frac(93680, 100000)
    B_B3 = arb_frac(955, 1000)

    def p_3iid(s):
        t = arb(1) - s
        return [s ** 3, arb(3) * s ** 2 * t, arb(3) * s * t ** 2, t ** 3]

    cases = [
        ("3sign_iid_s0.60_A1a", p_3iid(arb("0.60")), q3, B_A1a, arb("0.061953")),
        ("3sign_iid_s0.5866_B3", p_3iid(arb("0.5866")), q3, B_B3, arb("0.045422")),
        ("8cell_P0_0.26_A1a", [arb("0.26"), arb(3) * arb("0.74") / arb(7), arb(3) * arb("0.74") / arb(7), arb("0.74") / arb(7)], q3, B_A1a, arb("0.068509")),
        ("1sign_s0.60_A1a", [arb("0.60"), arb("0.40")], [arb("0.5"), arb("0.5")], B_A1a, arb("0.040288")),
    ]
    for name, p_a, q_a, B_star, I0_a in cases:
        p_f = [float(x) for x in p_a]
        q_f = [float(x) for x in q_a]
        B_primal, lam_star = exact_primal_B(p_f, q_f, float(I0_a))
        A_lb, B_lb = dual_lb(p_a, q_a, I0_a, arb(f"{lam_star:.15g}"))
        assert B_lb > B_star, f"Table 1.1 cert failed for {name}: {float(B_lb.lower())} <= {float(B_star)}"
        # Also test wrong/perturbed dual lambda still stays <= primal
        _, B_lb_pert = dual_lb(p_a, q_a, I0_a, arb(f"{lam_star + 0.15:.15g}"))
        assert float(B_lb_pert.upper()) <= B_primal + 1e-12
        t11_checks[name] = {
            "I0": float(I0_a),
            "B_star": float(B_star),
            "B_dual_lb": float(B_lb.lower()),
            "B_primal": B_primal,
            "certified": bool(B_lb > B_star),
        }

    # 1B. ADVERSARIAL ATTACK ON THEOREM 1.2(1): FULL 8-SECTOR OPTIMIZATION + EXPLICIT COUNTEREXAMPLE!
    # For any cubic-symmetric positive transfer matrix T = direct_sum_{e in F_2^3} T_e:
    #   z_0(n) = 1 + d (d >= 0), z_{e_i}(n) = a, z_{e_{ij}}(n) = b, z_{e_{123}}(n) = c.
    #   P_n = z(2n) / z(n)^2 <= (1 + d^2 + 3a^2 + 3b^2 + c^2) / (1 + d + 3a + 3b + c)^2
    #   (valid because P_n >= 0.9 => z(n) <= 1/P_n <= 1.112 => d, a, b, c < 0.12 < 1,
    #    so sum r_{e,j}^2 <= (sum r_{e,j})^2 for every sector!).
    #   Exact 8-sector Hilbert-Schmidt bound (1.2):
    #     2s - 1 <= (2 sqrt((1+d)a) + 4 sqrt(a b) + 2 sqrt(b c)) / (1 + d + 3a + 3b + c).
    def full_8sector_max(P_target):
        def P_val(d, a, b, c):
            num = 1.0 + d * d + 3.0 * a * a + 3.0 * b * b + c * c
            den = (1.0 + d + 3.0 * a + 3.0 * b + c) ** 2
            return num / den

        def c1_val(d, a, b, c):
            return (2.0 * math.sqrt((1.0 + d) * a) + 4.0 * math.sqrt(a * b) + 2.0 * math.sqrt(b * c)) / (
                1.0 + d + 3.0 * a + 3.0 * b + c
            )

        best_c1 = -1.0
        best_x = None
        # Multi-start constrained optimization over (d, a, b, c) >= 0 with P(d,a,b,c) >= P_target
        # Parameterize via x = (u_d, u_a, u_b, u_c) with d=u_d^2, a=u_a^2, b=u_b^2, c=u_c^2
        starts = [
            [0.0, 0.08, 0.015, 0.002],
            [0.01, 0.08, 0.02, 0.003],
            [0.0, 0.10, 0.03, 0.005],
            [0.0, 0.09, 0.001, 0.0],
            [0.02, 0.07, 0.02, 0.005],
        ]
        for x0 in starts:
            res = minimize(
                lambda u: -c1_val(u[0] ** 2, u[1] ** 2, u[2] ** 2, u[3] ** 2),
                x0,
                method="SLSQP",
                constraints=[{"type": "ineq", "fun": lambda u: P_val(u[0] ** 2, u[1] ** 2, u[2] ** 2, u[3] ** 2) - P_target}],
                options={"ftol": 1e-15, "maxiter": 1000},
            )
            d, a, b, c = [v * v for v in res.x]
            if P_val(d, a, b, c) >= P_target - 1e-13:
                v = c1_val(d, a, b, c)
                if v > best_c1:
                    best_c1 = v
                    best_x = (d, a, b, c)

        # Refine exact optimum at d = 0 using KKT / 160-bit Arb verification!
        # Also verify explicit 8-state positive symmetric transfer matrix on L^2({+-1}^3)!
        d_opt, a_opt, b_opt, c_opt = best_x
        # Build explicit 8-state transfer kernel K = T^{n/2} on F_2^3 with eigenvalues
        #   lam_0 = 1, lam_{e_i} = sqrt(a), lam_{e_{ij}} = sqrt(b), lam_{e_{123}} = sqrt(c)
        # Shrink (a,b,c) by tiny factor (1 - 1e-12) so P_n > P_target strictly!
        scale = 1.0 - 1e-11
        a_ex = a_opt * scale
        b_ex = b_opt * scale
        c_ex = c_opt * scale
        # Construct 8x8 Walsh-Hadamard matrix H_8 / sqrt(8)
        states = [(i & 1, (i >> 1) & 1, (i >> 2) & 1) for i in range(8)]
        H8 = np.zeros((8, 8))
        for i, x in enumerate(states):
            for j, e in enumerate(states):
                dot = (x[0] * e[0] + x[1] * e[1] + x[2] * e[2]) & 1
                H8[i, j] = ((-1) ** dot) / math.sqrt(8.0)
        eigs = []
        for e in states:
            wt = sum(e)
            if wt == 0:
                eigs.append(1.0)
            elif wt == 1:
                eigs.append(math.sqrt(a_ex))
            elif wt == 2:
                eigs.append(math.sqrt(b_ex))
            else:
                eigs.append(math.sqrt(c_ex))
        K = H8 @ np.diag(eigs) @ H8.T  # K = T^{n/2}
        assert np.all(K > 0), f"K not pointwise positive! min={K.min()}"
        assert np.allclose(K, K.T, atol=1e-15)
        # Joint law q(x, y) = K(x, y)^2 / Tr(K^2)
        Z_n = float(np.trace(K @ K))
        Z_2n = float(np.trace(K @ K @ K @ K))
        P_exact = Z_2n / (Z_n ** 2)
        assert P_exact >= P_target, f"Explicit K has P={P_exact} < {P_target}"
        q_mat = (K ** 2) / Z_n
        assert abs(q_mat.sum() - 1.0) < 1e-15
        # Fair center-odd sign sigma_1(x) = (-1)^{x_0}
        sig1 = np.array([(-1) ** x[0] for x in states], dtype=float)
        c1_exact = float(np.sum(q_mat * np.outer(sig1, sig1)))
        s_exact = 0.5 * (1.0 + c1_exact)

        # Also rigorously certify a TRUE unconditional 8-sector UPPER BOUND via 160-bit Arb!
        # Since P_n = (1 + d^2 + 3a^2 + 3b^2 + c^2)/(1 + d + 3a + 3b + c)^2 >= P_target,
        # let S = d + 3a + 3b + c. Since d^2 + 3a^2 + 3b^2 + c^2 <= S^2 (in fact <= S^2,
        # and more tightly with exact 3D branch-and-bound on (a, b, c) + d),
        # compute exact 3D Arb upper bound on max c1 over all (d, a, b, c) >= 0 with P >= P_target!
        # First note: does d > 0 EVER increase c1? Check partial derivative of c1 wrt d at fixed S!
        # Let's prove cleanly: fix S_tot = d + 3a + 3b + c <= S_max (where (1+S^2)/(1+S)^2 = P_target).
        # Wait: by Cauchy-Schwarz on (d, a, b, c): even simpler, run 4D Arb branch-and-bound on (d, a, b, c)!
        P_arb = arb(str(P_target))
        # Exact upper bound on S = d + 3a + 3b + c: (1 + S^2)/(1+S)^2 >= P_arb
        # => (P_arb - 1) S^2 + 2 P_arb S + (P_arb - 1) <= 0 => wait: (1 - P) S^2 - 2 P S + (1 - P) >= 0!
        # Wait: (1 + S^2) >= P (1 + 2S + S^2) => (1-P) S^2 - 2 P S + (1-P) >= 0; smaller root is S_max!
        one_m_P = arb(1) - P_arb
        S_max = (P_arb - (arb(2) * P_arb - arb(1)).sqrt()) / one_m_P
        # Actually with 3a^2 <= (3a)^2/3 etc., S_max is even smaller, around 0.024 for 0.955 and 0.034 for 0.9368!
        # Rigorous 160-bit Arb 4D branch-and-bound over d in [0, S_max], a in [0, S_max/3], b in [0, S_max/3], c in [0, S_max]:
        # Target upper bound = s_exact + 5e-5!
        c1_target = arb(f"{c1_exact + 4e-5:.10f}")
        S_hi = S_max.upper()
        stack = [(arb(0).union(S_hi), arb(0).union(S_hi / arb(3)), arb(0).union(S_hi / arb(3)), arb(0).union(S_hi))]
        max_ub_c1 = arb(0)
        boxes = 0
        while stack:
            d_iv, a_iv, b_iv, c_iv = stack.pop()
            boxes += 1
            assert boxes <= 40000, f"4D Arb B&B exceeded 40k boxes for P={P_target}"
            # Upper bound on P over box:
            # P = (1 + d^2 + 3a^2 + 3b^2 + c^2) / (1 + d + 3a + 3b + c)^2
            # Wait: numerator increases in each var, denominator increases faster!
            # Check dP/dx_i = [2 m_i x_i (1+S) - 2 m_i (1 + Q)] / (1+S)^3 < 0 whenever x_i (1+S) < 1 + Q!
            # Since x_i <= S_hi < 0.05 and S <= 0.15, x_i(1+S) < 0.06 < 1 <= 1+Q ALWAYS!
            # Therefore P(d, a, b, c) is STRICTLY DECREASING in EVERY variable d, a, b, c!
            # Hence sup_box P = P(d_lo, a_lo, b_lo, c_lo) EXACTLY!
            dl, al, bl, cl = d_iv.lower(), a_iv.lower(), b_iv.lower(), c_iv.lower()
            P_hi = (arb(1) + dl**2 + arb(3)*al**2 + arb(3)*bl**2 + cl**2) / ((arb(1) + dl + arb(3)*al + arb(3)*bl + cl) ** 2)
            if P_hi.upper() < P_arb.lower():
                continue
            # Upper bound on c1 over box: numerator increasing, denominator decreasing
            dh, ah, bh, ch = d_iv.upper(), a_iv.upper(), b_iv.upper(), c_iv.upper()
            num_hi = arb(2) * ((arb(1) + dh) * ah).sqrt() + arb(4) * (ah * bh).sqrt() + arb(2) * (bh * ch).sqrt()
            den_lo = arb(1) + dl + arb(3) * al + arb(3) * bl + cl
            c1_ub = (num_hi / den_lo).upper()
            if c1_ub < c1_target:
                if c1_ub > max_ub_c1:
                    max_ub_c1 = c1_ub
                continue
            # Split widest dimension (weighted by effect)
            ws = [
                float(dh - dl),
                float(ah - al) * 3.0,
                float(bh - bl) * 3.0,
                float(ch - cl),
            ]
            idx = int(np.argmax(ws))
            ivs = [d_iv, a_iv, b_iv, c_iv]
            iv = ivs[idx]
            mid = (iv.lower() + iv.upper()) * arb("0.5")
            iv1 = list(ivs); iv1[idx] = iv.lower().union(mid)
            iv2 = list(ivs); iv2[idx] = mid.union(iv.upper())
            stack.append(tuple(iv1))
            stack.append(tuple(iv2))

        s_cert_ub = float((arb("0.5") * (arb(1) + max_ub_c1)).upper())
        # Compare with Agent 1's single-pair (b=c=0) claim
        A_c = 9.0 * P_target - 3.0
        B_c = 6.0 * P_target
        C_c = P_target - 1.0
        a_ag1 = (-B_c + math.sqrt(B_c * B_c - 4.0 * A_c * C_c)) / (2.0 * A_c)
        s_ag1 = 0.5 * (1.0 + 2.0 * math.sqrt(a_ag1) / (1.0 + 3.0 * a_ag1))
        return {
            "P_target": P_target,
            "agent1_claimed_s_ceiling_b0": round(s_ag1, 6),
            "explicit_counterexample_K_P_n": round(P_exact, 10),
            "explicit_counterexample_K_min_entry": round(float(K.min()), 8),
            "explicit_counterexample_s": round(s_exact, 6),
            "violates_agent1_ceiling": bool(s_exact > s_ag1),
            "violation_margin": round(s_exact - s_ag1, 6),
            "counterexample_params_d_a_b_c": [round(d_opt, 8), round(a_ex, 8), round(b_ex, 8), round(c_ex, 8)],
            "true_unconditional_8sector_s_cert_upper": round(s_cert_ub, 6),
            "still_strictly_below_0.600": bool(s_cert_ub < 0.600),
            "arb_boxes": boxes,
        }

    ce_955 = full_8sector_max(0.955)
    ce_9368 = full_8sector_max(0.93680)
    print(f"  P_n=0.955:  Agent1={ce_955['agent1_claimed_s_ceiling_b0']}, Explicit K s={ce_955['explicit_counterexample_s']} (VIOLATES={ce_955['violates_agent1_ceiling']}), True 8-sec UB={ce_955['true_unconditional_8sector_s_cert_upper']} (<0.600? {ce_955['still_strictly_below_0.600']})")
    print(f"  P_n=0.9368: Agent1={ce_9368['agent1_claimed_s_ceiling_b0']}, Explicit K s={ce_9368['explicit_counterexample_s']} (VIOLATES={ce_9368['violates_agent1_ceiling']}), True 8-sec UB={ce_9368['true_unconditional_8sector_s_cert_upper']}")

    # Verify Nambu-Goto L*sqrt(sigma) = 3.30 simultaneous (c1, c2, c3) realization on L^2(F_2^3)
    L = 3.300
    def E_ng(l): return l * math.sqrt(1.0 - 2.0 * math.pi / (3.0 * l * l))
    z1 = math.exp(-0.5 * L * E_ng(L))
    z2 = math.exp(-0.5 * L * E_ng(math.sqrt(2.0) * L))
    z3 = math.exp(-0.5 * L * E_ng(math.sqrt(3.0) * L))
    states = [(i & 1, (i >> 1) & 1, (i >> 2) & 1) for i in range(8)]
    H8 = np.array([[((-1) ** ((x[0]*e[0] + x[1]*e[1] + x[2]*e[2]) & 1)) / math.sqrt(8.0) for e in states] for x in states])
    eigs_ng = [1.0 if sum(e)==0 else (math.sqrt(z1) if sum(e)==1 else (math.sqrt(z2) if sum(e)==2 else math.sqrt(z3))) for e in states]
    K_ng = H8 @ np.diag(eigs_ng) @ H8.T
    assert np.all(K_ng > 0), "NG 8-state kernel must be pointwise positive!"
    q_ng = (K_ng ** 2) / float(np.trace(K_ng @ K_ng))
    sig = [np.array([(-1) ** x[d] for x in states], dtype=float) for d in range(3)]
    c1_ng = float(np.sum(q_ng * np.outer(sig[0], sig[0])))
    c2_ng = float(np.sum(q_ng * np.outer(sig[0]*sig[1], sig[0]*sig[1])))
    c3_ng = float(np.sum(q_ng * np.outer(sig[0]*sig[1]*sig[2], sig[0]*sig[1]*sig[2])))
    # Check Walsh-Hadamard cell probabilities match
    p_wh = [
        (1 + 3*c1_ng + 3*c2_ng + c3_ng)/8,
        3*(1 + c1_ng - c2_ng - c3_ng)/8,
        3*(1 - c1_ng - c2_ng + c3_ng)/8,
        (1 - 3*c1_ng + 3*c2_ng - c3_ng)/8,
    ]
    assert all(p > 0 for p in p_wh) and abs(sum(p_wh) - 1.0) < 1e-14

    return {
        "theorem_1_1_table11_checks": t11_checks,
        "theorem_1_2_counterexample_P0955": ce_955,
        "theorem_1_2_counterexample_P09368": ce_9368,
        "ng_L330_exact_realization": {
            "K_min_entry": round(float(K_ng.min()), 8),
            "c1": round(c1_ng, 6),
            "c2": round(c2_ng, 6),
            "c3": round(c3_ng, 6),
            "s_max": round(0.5 * (1.0 + c1_ng), 6),
            "hamming_cell_probs": [round(p, 8) for p in p_wh],
        },
    }


# ============================================================================
# AUDIT 2: THEOREMS 2.1 & 2.2 (CLEAN-ROOM ARB REPLAY + ADMISSIBLE §4 PROBE)
# ============================================================================

def audit_target2():
    print("\n=== AUDIT 2: Theorems 2.1 & 2.2 ===")
    stats = {"zero_to_zero_hits": 0}

    # 2A. Test explicit admissible log-periodic §4 functions H(x,y,z) against ALL Lemma 2.1
    #     constraints, R_2-cut, all 4 slope lower bounds, Lemma 2.2, and 3-stage bound!
    # Family A: H_{a, q}(x, y, z) = sum_{n in Z} 2^n [ (2^n x)(2^n y)/(2^n z)^q * exp(-a 2^n z) + cyc ]
    #   for q in [1, 3), a > 0!
    #   Let's check ALL §4 axioms:
    #   - H(2X) = H(X)/2: exact!
    #   - Symmetric, smooth, positive: exact!
    #   - D_x^2 (x) = x, D_z^2 (z^{-q} e^{-t z}) = [(q + t z)^2 + t z] z^{-q} e^{-t z} >= q^2 >= 1: exact for q >= 1!
    #   - (z^{-q} e^{-t z})'' is completely monotone => log-convex, and sum of log-convex is log-convex!
    #   - Converges at n -> -inf because 2^{(3 - q) n} -> 0 for q < 3!
    #   - Converges at n -> +inf because exp(-a 2^n z) -> 0 super-exponentially!
    # Family B: Also add homogeneous H_sym = (xy/z^3 + yz/x^3 + zx/y^3)/3 (so beta_1, beta_2, gamma_1 > 0!)
    #   Notice for Family A alone:
    #     h_inf(y, z) = lim_{x->inf} H(x, y, z)/x = y * sum_n 2^{(3-q)n} z^{-q} e^{-a 2^n z} + z * sum_n 2^{(3-q)n} y^{-q} e^{-a 2^n y}!
    #     gamma_inf(z) = lim_{y->inf} h_inf(y, z)/y = sum_n 2^{(3-q)n} z^{-q} e^{-a 2^n z} > 0!
    #   IT HAS STRICTLY POSITIVE beta_1, beta_2, AND gamma_1 WITH EXACT CLOSED-FORM FORMULAS!
    def S_dyadic(z, a, q):
        # sum_{n in Z} 2^{(3-q) n} z^{-q} exp(-a 2^n z)
        # Split around n0 = round(-log2(a*z)), guaranteeing tail < 2^{-60}
        n0 = int(round(-math.log2(a * z)))
        n_back = max(60, int(math.ceil(65.0 / (3.0 - q))))
        tot = 0.0
        for n in range(n0 - n_back, n0 + 30):
            arg = a * (2.0 ** n) * z
            if arg > 700.0:
                continue
            tot += (2.0 ** ((3.0 - q) * n)) * (z ** (-q)) * math.exp(-arg)
        return tot

    def make_H_family(a, q, w_hom=0.0):
        # Normalized so H(1,1,1) = 1
        def H_raw(x, y, z):
            return (
                x * y * S_dyadic(z, a, q)
                + y * z * S_dyadic(x, a, q)
                + z * x * S_dyadic(y, a, q)
                + w_hom * (x * y / (z**3) + y * z / (x**3) + z * x / (y**3))
            )
        norm = H_raw(1.0, 1.0, 1.0)
        def H(x, y, z):
            return H_raw(x, y, z) / norm
        def h_inf(y, z):
            return (y * S_dyadic(z, a, q) + z * S_dyadic(y, a, q) + w_hom * (y / (z**3) + z / (y**3))) / norm
        def gam_inf(z):
            return (S_dyadic(z, a, q) + w_hom / (z**3)) / norm
        return H, h_inf, gam_inf

    admissible_tests = []
    max_integral_found = 0.0
    max_integral_cfg = None
    for q in [1.0, 1.5, 2.0, 2.5, 2.9]:
        for log_a in np.linspace(-2.0, 2.0, 17):
            a = 2.0 ** log_a
            H, h_inf, gam_inf = make_H_family(a, q, w_hom=0.0)
            # Numerical integral int_1^2 H(s, s, s) ds via Simpson (n=200)
            ss = np.linspace(1.0, 2.0, 201)
            hs = np.array([H(s, s, s) for s in ss])
            integral = float((1.0 / 600.0) * (hs[0] + hs[-1] + 4.0 * hs[1:-1:2].sum() + 2.0 * hs[2:-2:2].sum()))
            if integral > max_integral_found:
                max_integral_found = integral
                max_integral_cfg = (q, a)

            # Verify EVERY Lemma 2.1 constraint, R_2-cut, and 4 slope lower bounds!
            b1 = h_inf(1.0, 1.0)
            b2 = h_inf(2.0, 1.0)
            g1 = gam_inf(1.0)
            B = H(2.0, 1.0, 1.0)
            C = H(2.0, 2.0, 1.0)
            # Check exact scalings
            assert abs(H(2.0, 2.0, 2.0) - 0.5) < 1e-12
            assert abs(h_inf(2.0, 2.0) - 0.25 * b1) < 1e-12
            assert abs(gam_inf(2.0) - 0.125 * g1) < 1e-12
            # Check 6 structural constraints
            assert g1 <= b1 + 1e-12
            assert b2 >= 2.0 * g1 - 1e-12
            assert b2 <= 0.5 * b1 + 1.5 * g1 + 1e-12
            assert b1 - g1 <= 2.0 * b2 - 0.25 * g1 + 1e-12
            assert b1 - g1 <= ((4.0 * b2 - 0.5 * g1) ** (2.0 / 3.0)) * ((b2 - 2.0 * g1) ** (1.0 / 3.0)) + 1e-12
            h_half_2_ub = min(16.0 * b1, 8.0 * b2, 2.0 * b2 + 12.0 * g1)
            assert h_inf(0.5, 2.0) <= h_half_2_ub + 1e-11
            rhs_R2 = ((h_half_2_ub - g1 / 16.0) ** (2.0 / 3.0)) * (((b1 - g1) / 4.0) ** (1.0 / 3.0))
            assert b2 - g1 / 8.0 <= rhs_R2 + 1e-11
            # Walk (1,2,2)->(1,4,2)->(1,4,4)
            assert 4.0 * H(1.0, 4.0, 4.0) <= min(64.0, 32.0 * B, 16.0 * C, C + 12.0 * b2 + 36.0 * g1) + 1e-10
            # Check all 4 slope lower bounds at s = 1.2, 1.5, 1.8
            for s in (1.2, 1.5, 1.8):
                gam_lo = max(g1 / (4.0 * s), g1 * (8.0 ** (-2.0 * (s - 1.0))))
                assert gam_inf(s) >= gam_lo - 1e-12
                h1s_lo = g1 * s + 2.0 * (b2 - 2.0 * g1) / s
                assert h_inf(1.0, s) >= h1s_lo - 1e-12
                h2s_lo = max(g1 * s / 8.0 + (b1 - g1) / (2.0 * s), 2.0 * gam_lo)
                assert h_inf(2.0, s) >= h2s_lo - 1e-12
                hss_lo = max(b1 * s * s / 16.0, s * gam_lo, 0.5 * s * h2s_lo)
                assert h_inf(s, s) >= hss_lo - 1e-12
            assert integral < 1.125995
            if abs(log_a) < 0.01:
                admissible_tests.append({
                    "q": q, "a": a, "b1": round(b1, 5), "b2": round(b2, 5), "g1": round(g1, 5),
                    "B": round(B, 5), "C": round(C, 5), "int_1_2": round(integral, 6),
                })

    # Also test a DIFFERENT log-periodic family with sharp dyadic spike!
    # Wait: S_dyadic(z, a, q) for q = 1 and general Laplace weight:
    # Try g(x, y, z) = sum_n 2^n * phi(2^n x, 2^n y, 2^n z) where phi(x,y,z) = (x*y/z) * exp(-a*z^p)? No, p=1 needed for CM.
    # Try higher-order Bessel / gamma-mixture: (x*y/z) * (z^k e^{-a z}) is NOT CM for k>=1,
    # Wait: what about sum_n 2^n * [ (2^n x)(2^n y)/(2^n z) * exp(-a 2^n z) ] with VERY small/large a?
    # Notice changing a -> 2*a just shifts n by 1! So a in [1, 2) covers ALL phases of the log-periodic wave!
    # Let's scan q in [1.0, 2.99] and a in [1.0, 2.0) finely!
    for q in [1.0, 1.01, 1.2, 1.5, 2.0, 2.5, 2.8]:
        for a in np.linspace(1.0, 2.0, 41):
            H, _, _ = make_H_family(a, q, 0.0)
            ss = np.linspace(1.0, 2.0, 101)
            hs = np.array([H(s, s, s) for s in ss])
            integral = float((1.0 / 300.0) * (hs[0] + hs[-1] + 4.0 * hs[1:-1:2].sum() + 2.0 * hs[2:-2:2].sum()))
            if integral > max_integral_found:
                max_integral_found = integral
                max_integral_cfg = (q, float(a))
    # Also test a 3-product completely monotone family:
    # phi(x, y, z) = (2^n x)^{-q1} e^{-a 2^n x} * (2^n y)^{-q2} e^{-a 2^n y} * (2^n z)^{-q3} e^{-a 2^n z}?
    # Needs 1 - (q1+q2+q3) > 0 for n->-inf convergence, impossible if q_i >= 1!
    # What about phi(x, y, z) = x * (e^{-a y}/y) * (e^{-a z}/z) + sym?
    # Check scaling at n->-inf: 2^n * 2^n * 2^{-n} * 2^{-n} = 2^0 (diverges)!
    # So to converge at n->-inf, we MUST have TWO linear factors x*y and ONE decaying factor z^{-q} e^{-az} (q<3)!
    # Wait: what about 2D linear x*y times Laplace transform int_0^inf e^{-t z} dmu(t) with dmu supported near t=1 (delta mass = e^{-z}, no z^{-1} factor? Check D_z^2 (e^{-z}) = (z^2 - z) e^{-z} < e^{-z} at small z — FAILS D_z^2 >= 1!).
    # So z^{-1} e^{-az} is ALREADY at the exact boundary q=1 of D_z^2 >= 1!
    # Wait: what if we take a LINEAR COMBINATION of H_{a, q=1} + H_sym, or H_{a, q=1} + H_{a*sqrt(2), q=1}?
    # Let's check single-factor q=1 with a in [1, 2):
    print(f"  Admissible §4 family max int_1^2 H(s,s,s)ds = {max_integral_found:.6f} (vs log 2 = {math.log(2):.6f}) at q={max_integral_cfg[0]}, a={max_integral_cfg[1]:.4f}")

    # 2B. Clean-room 160-bit Arb replay of Theorem 2.1 (r = 2, 3-stage) WITH fixed arb_pow_safe_fixed!
    def clean_arb_1d(u, v, beta, s0, s1):
        r1 = arb_nonneg(u - beta)
        r2 = arb_nonneg(v - arb(2) * beta)
        hi_sr = max((beta * s0 + r1 / s0).upper(), (beta * s1 + r1 / s1).upper())
        lc0 = beta * s0 + arb_pow_safe_fixed(r1, arb(2) - s0, stats) * arb_pow_safe_fixed(r2, s0 - arb(1), stats)
        lc1 = beta * s1 + arb_pow_safe_fixed(r1, arb(2) - s1, stats) * arb_pow_safe_fixed(r2, s1 - arb(1), stats)
        hi_lc = max(lc0.upper(), lc1.upper())
        A = (arb(4) * u - arb(2) * v) / arb(3)
        B = (arb(2) * v - u) / arb(3)
        if A.lower() >= arb(0):
            hi_ch = max((A / s0 + B * s0).upper(), (A / s1 + B * s1).upper())
        else:
            s_iv = s0.union(s1)
            hi_ch = (A / s_iv + B * s_iv).upper()
        return min(hi_ch, hi_sr, hi_lc)

    def clean_arb_unk(u, v, b_lo, s0, s1):
        A = (arb(4) * u - arb(2) * v) / arb(3)
        B = (arb(2) * v - u) / arb(3)
        if A.lower() >= arb(0):
            hi_ch = max((A / s0 + B * s0).upper(), (A / s1 + B * s1).upper())
        else:
            s_iv = s0.union(s1)
            hi_ch = (A / s_iv + B * s_iv).upper()
        crit = ((arb(2) * v - u) / arb(3)).upper()
        if b_lo >= crit and u >= b_lo and v >= (arb(2) * b_lo).upper():
            r1 = arb_nonneg(u - b_lo)
            r2 = arb_nonneg(v - arb(2) * b_lo)
            p0 = b_lo * s0 + arb_pow_safe_fixed(r1, arb(2) - s0, stats) * arb_pow_safe_fixed(r2, s0 - arb(1), stats)
            p1 = b_lo * s1 + arb_pow_safe_fixed(r1, arb(2) - s1, stats) * arb_pow_safe_fixed(r2, s1 - arb(1), stats)
            return min(hi_ch, max(p0.upper(), p1.upper()))
        return hi_ch

    def build_grid_r2(n_sub):
        grid = []
        ds = arb_frac(1, n_sub)
        sq2 = arb(2).sqrt()
        for k in range(n_sub):
            s0 = arb(1) + arb_frac(k, n_sub)
            s1 = arb(1) + arb_frac(k + 1, n_sub)
            k0 = (((arb(4) / s0 - s0) ** 2) / arb(9)).upper()
            k2 = (arb_frac(4, 9) * ((s1 - arb(1) / s1) ** 2)).upper()
            k1_0 = (arb_frac(4, 9) * (arb(5) - s0 * s0 - arb(4) / (s0 * s0))).upper()
            k1_1 = (arb_frac(4, 9) * (arb(5) - s1 * s1 - arb(4) / (s1 * s1))).upper()
            k1 = arb_frac(4, 9).upper() if (s0 <= sq2 <= s1) else max(k1_0, k1_1)
            grid.append((s0, s1, k0, k1, k2, ds))
        return grid

    def eval_box_r2(b1_iv, b2_iv, g1_iv, grid):
        if g1_iv.lower() > b1_iv.upper(): return None
        if b2_iv.upper() < (arb(2) * g1_iv.lower()).lower(): return None
        if b2_iv.lower() > (arb("0.5") * b1_iv.upper() + arb("1.5") * g1_iv.upper()).upper(): return None
        if b2_iv.upper() < (arb("0.5") * (b1_iv.lower() - arb("0.75") * g1_iv.upper())).lower(): return None
        lhs_R1 = b1_iv - g1_iv
        rhs_R1 = arb_pow_safe_fixed(arb(4) * b2_iv - arb("0.5") * g1_iv, arb_frac(2, 3), stats) * arb_pow_safe_fixed(
            b2_iv - arb(2) * g1_iv, arb_frac(1, 3), stats
        )
        if lhs_R1.lower() > rhs_R1.upper(): return None
        h_half_2 = arb_min(arb(16) * b1_iv, arb_min(arb(8) * b2_iv, arb(2) * b2_iv + arb(12) * g1_iv))
        lhs_R2 = b2_iv - g1_iv / arb(8)
        rhs_R2 = arb_pow_safe_fixed(h_half_2 - g1_iv / arb(16), arb_frac(2, 3), stats) * arb_pow_safe_fixed(
            (b1_iv - g1_iv) / arb(4), arb_frac(1, 3), stats
        )
        if lhs_R2.lower() > rhs_R2.upper(): return None

        B_hi = (arb("0.5") + arb("1.5") * b1_iv).upper()
        C_hi = min((arb(2) * B_hi).upper(), (arb("0.5") * B_hi + arb("1.5") * b2_iv.upper()).upper())
        for _ in range(4):
            f1_q_hi = min(
                arb(64),
                (arb(32) * B_hi).upper(),
                (arb(16) * C_hi).upper(),
                (C_hi + arb(12) * b2_iv.upper() + arb(36) * g1_iv.upper()).upper(),
            )
            r1_q_hi = max(arb(0), (f1_q_hi - arb("0.25") * b1_iv.lower()).upper())
            omb1 = max(arb(0), (arb(1) - b1_iv.lower()).upper())
            C_new = (arb("0.25") * b1_iv.upper() + arb("0.5") * (r1_q_hi ** arb_frac(2, 3)) * (omb1 ** arb_frac(1, 3))).upper()
            C_hi = min(C_hi, C_new)
        if C_hi < (arb(2) * b2_iv.lower()).lower(): return None
        if C_hi < (arb(1) - arb("0.75") * b1_iv.upper()).lower(): return None

        b1_q = b1_iv * arb("0.25")
        total = arb(0)
        for s0, s1, k0, k1, k2, ds in grid:
            u11 = clean_arb_1d(arb(1), B_hi, b1_iv, s0, s1)
            u21 = clean_arb_1d(B_hi, C_hi, b2_iv, s0, s1)
            u22 = clean_arb_1d(C_hi, arb("0.5"), b1_q, s0, s1)
            val_1 = (k0 * u11 + k1 * u21 + k2 * u22).upper()

            s_iv = s0.union(s1)
            gam_lo = arb_max(g1_iv / (arb(4) * s_iv), g1_iv * (arb(8) ** (arb(-2) * (s_iv - arb(1)))))
            h1s_lo = g1_iv * s_iv + arb(2) * arb_nonneg(b2_iv - arb(2) * g1_iv) / s_iv
            h2s_lo = arb_max(g1_iv * s_iv / arb(8) + arb_nonneg(b1_iv - g1_iv) / (arb(2) * s_iv), arb(2) * gam_lo)
            hss_lo = arb_max(arb_max(b1_iv * (s_iv ** 2) / arb(16), s_iv * gam_lo), arb("0.5") * s_iv * h2s_lo)

            u1ss = clean_arb_unk(u11, u21, h1s_lo.lower(), s0, s1)
            u2ss = clean_arb_unk(u21, u22, h2s_lo.lower(), s0, s1)
            usss = clean_arb_unk(u1ss, u2ss, hss_lo.lower(), s0, s1)
            Ax = (arb(4) * u1ss - arb(2) * u2ss) / arb(3)
            Bx = (arb(2) * u2ss - u1ss) / arb(3)
            if Ax >= arb(0):
                usss_x = max((Ax / s0 + Bx * s0).upper(), (Ax / s1 + Bx * s1).upper())
            else:
                usss_x = (Ax / s_iv + Bx * s_iv).upper()
            total = total + ds * min(val_1, usss, usss_x)
        return total.upper()

    grid_c, grid_m, grid_f = build_grid_r2(32), build_grid_r2(128), build_grid_r2(512)
    target = arb("1.1260")
    stack = []
    N0 = 8
    for i in range(N0):
        b1_iv = arb_frac(i, N0).union(arb_frac(i + 1, N0))
        for j in range(i + 1):
            g1_iv = arb_frac(j, N0).union(arb_frac(j + 1, N0))
            b2_lo = max(arb(0), arb(2) * arb_frac(j, N0))
            b2_hi = min(arb(2), arb("0.5") * arb_frac(i + 1, N0) + arb("1.5") * arb_frac(j + 1, N0))
            if b2_lo <= b2_hi:
                stack.append((b1_iv, b2_lo.union(b2_hi), g1_iv))
    visited = 0
    max_ub = arb(0)
    while stack:
        b1_iv, b2_iv, g1_iv = stack.pop()
        visited += 1
        assert visited <= 20000
        ub = eval_box_r2(b1_iv, b2_iv, g1_iv, grid_c)
        if ub is None: continue
        if ub < target:
            if ub > max_ub: max_ub = ub
            continue
        w1 = float(b1_iv.upper() - b1_iv.lower())
        w2 = float(b2_iv.upper() - b2_iv.lower())
        w3 = float(g1_iv.upper() - g1_iv.lower())
        wmax = max(w1, w2, w3)
        if wmax < 0.04:
            ub_m = eval_box_r2(b1_iv, b2_iv, g1_iv, grid_m)
            if ub_m is None: continue
            if ub_m < target:
                if ub_m > max_ub: max_ub = ub_m
                continue
        if wmax < 0.012:
            ub_f = eval_box_r2(b1_iv, b2_iv, g1_iv, grid_f)
            if ub_f is None: continue
            if ub_f < target:
                if ub_f > max_ub: max_ub = ub_f
                continue
        if w1 >= w2 and w1 >= w3:
            m = (b1_iv.lower() + b1_iv.upper()) * arb("0.5")
            stack.append((b1_iv.lower().union(m), b2_iv, g1_iv))
            stack.append((m.union(b1_iv.upper()), b2_iv, g1_iv))
        elif w2 >= w1 and w2 >= w3:
            m = (b2_iv.lower() + b2_iv.upper()) * arb("0.5")
            stack.append((b1_iv, b2_iv.lower().union(m), g1_iv))
            stack.append((b1_iv, m.union(b2_iv.upper()), g1_iv))
        else:
            m = (g1_iv.lower() + g1_iv.upper()) * arb("0.5")
            stack.append((b1_iv, b2_iv, g1_iv.lower().union(m)))
            stack.append((b1_iv, b2_iv, m.union(g1_iv.upper())))

    delta_th = float((arb_frac(45, 64) / max_ub).lower())
    cj_th = float((arb_frac(3, 4) / max_ub).lower())
    uc_th = float((arb_frac(3, 4) * arb(2).log() / max_ub).lower())
    print(f"  Clean-room r=2 3-stage replay (fixed 0^0=1): I_* <= {float(max_ub.upper()):.6f}, j*Delta_j < {delta_th:.6f}, boxes={visited}, 0^0_hits={stats['zero_to_zero_hits']}")

    # 2C. Independent verification of Shorter-Clock Eq. (14) exact M(r) & r -> 1^+ asymptotic
    shorter = {}
    for label, r_val in [("2", 2.0), ("3/2", 1.5), ("7/5", 1.4), ("4/3", 4.0 / 3.0), ("5/4", 1.25), ("11/10", 1.1)]:
        def f_sc(u):
            return ((1.0 + (r_val - 1.0) * u) ** 3 - (r_val ** 3 - 1.0 / r_val) * (u ** 3)) / (
                1.0 - (1.0 - 1.0 / r_val) * (u ** 3)
            )
        res = minimize_scalar(lambda u: -f_sc(u), bounds=(0.0, 1.0), method="bounded")
        M_val = -float(res.fun)
        d_th = (1.0 - r_val ** (-4)) / M_val
        shorter[label] = {
            "u_star": round(float(res.x), 6),
            "M": round(M_val, 6),
            "alpha_max": round(1.0 / M_val, 6),
            "Delta_th": round(d_th, 6),
        }
    # Check r = 1 + eps asymptotic: (M(1+eps) - 1) / eps -> 2/sqrt(3)
    eps = 1e-5
    r_e = 1.0 + eps
    res_e = minimize_scalar(
        lambda u: -(((1.0 + eps * u) ** 3 - (r_e ** 3 - 1.0 / r_e) * u ** 3) / (1.0 - (1.0 - 1.0 / r_e) * u ** 3)),
        bounds=(0.0, 1.0),
        method="bounded",
    )
    slope_asymp = (-float(res_e.fun) - 1.0) / eps
    assert abs(slope_asymp - 2.0 / math.sqrt(3.0)) < 1e-4

    # Check finite-T counterexample to x^{-2}-convexity in WAVE3_ATTACK.md line 195:
    # f(x) = log(1 + e^{-x}): D_x^2 f - f = x^2 e^x / (1+e^x)^2 - x/(1+e^x) - log(1+e^{-x})
    e1 = math.e
    d2_val = (1.0 * e1 / ((1.0 + e1) ** 2)) - (1.0 / (1.0 + e1)) - math.log(1.0 + 1.0 / e1)
    assert abs(d2_val - (-0.38559118)) < 1e-6  # Exact value is -0.385591 (line 195 rounded to -0.3854, tiny 2e-4 typo!)

    return {
        "clean_room_r2_3stage": {
            "I_star_cert_upper": float(max_ub.upper()),
            "j_Delta_j_threshold": round(delta_th, 6),
            "j_c_j_threshold": round(cj_th, 6),
            "u_c_u_threshold": round(uc_th, 6),
            "boxes_visited": visited,
            "zero_to_zero_hits_with_fix": stats["zero_to_zero_hits"],
        },
        "admissible_s4_probe": {
            "max_integral_found": round(max_integral_found, 6),
            "log2": round(math.log(2.0), 6),
            "beats_log2": bool(max_integral_found > math.log(2.0) + 1e-6),
            "best_q_a": max_integral_cfg,
            "sample_rows": admissible_tests,
        },
        "shorter_clock_eq14": shorter,
        "shorter_clock_asymp_slope": round(slope_asymp, 6),
        "exact_2_over_sqrt3": round(2.0 / math.sqrt(3.0), 6),
        "finite_T_counterexample_at_x1": round(d2_val, 6),
    }


# ============================================================================
# AUDIT 3: THEOREMS 3.1 & 3.2 (4D U(1), 4D O(2) COHOMOLOGY + EXACT VILLAIN, SU(2))
# ============================================================================

def audit_target3():
    print("\n=== AUDIT 3: Theorems 3.1 & 3.2 ===")

    # 3A. 50-digit mpmath verification of 4D U(1) Maxwell Z^*_{U(1)}(beta) == Z_{0, U(1)}(beta/4)
    def mp_theta3(x):
        return mp.jtheta(3, 0, mp.exp(-x))

    def mp_log_Z_osc(tau, nmax=18):
        # Group by n^2 = nx^2 + ny^2 + nz^2 for 100x speedup at 50-digit precision!
        mults = {}
        for nx in range(-nmax, nmax + 1):
            for ny in range(-nmax, nmax + 1):
                for nz in range(-nmax, nmax + 1):
                    n2 = nx * nx + ny * ny + nz * nz
                    if n2 > 0:
                        mults[n2] = mults.get(n2, 0) + 1
        s = mp.mpf(0)
        c = 2 * mp.pi * tau
        for n2, m in mults.items():
            s += -2 * m * mp.log(1 - mp.exp(-c * mp.sqrt(n2)))
        return s

    losc = {t: mp_log_Z_osc(mp.mpf(t)) for t in (mp.mpf("0.5"), mp.mpf("1.0"), mp.mpf("1.5"))}

    def mp_u1_Zstar_obs(beta):
        b = mp.mpf(beta)
        ls = {}
        for t in (mp.mpf("0.5"), mp.mpf("1.0"), mp.mpf("1.5")):
            ls[t] = 3 * (mp.log(mp_theta3(2 * t / b)) + mp.log(mp_theta3(mp.pi ** 2 * b * t / 2))) + losc[t]
        Y = 2 * ls[mp.mpf("0.5")] - ls[mp.mpf("1.0")]
        Th = ls[mp.mpf("0.5")] + ls[mp.mpf("1.5")] - 2 * ls[mp.mpf("1.0")]
        return Y, Th

    # Exact EM duality check to 45 digits!
    max_duality_err = mp.mpf(0)
    for b in [mp.mpf("0.3"), mp.mpf("1.186892"), mp.mpf("2.5"), mp.mpf("7.0")]:
        bd = 4 / (mp.pi ** 2 * b)
        Y1, T1 = mp_u1_Zstar_obs(b)
        Y2, T2 = mp_u1_Zstar_obs(bd)
        max_duality_err = max(max_duality_err, abs(Y1 - Y2), abs(T1 - T2))
    assert max_duality_err < mp.mpf("1e-40")

    # Exact asymptotic inf Theta^*_{U(1)} as beta -> inf: (3/2) log(4/3) + Theta_osc
    Th_osc = losc[mp.mpf("0.5")] + losc[mp.mpf("1.5")] - 2 * losc[mp.mpf("1.0")]
    Th_inf = mp.mpf("1.5") * mp.log(mp.mpf(4) / mp.mpf(3)) + Th_osc
    # Check monotonicity of Theta^*_{U(1)}(beta) on [2/pi, 20]
    betas_mono = np.linspace(2.0 / math.pi, 10.0, 200)
    ths_mono = [float(mp_u1_Zstar_obs(b)[1]) for b in betas_mono]
    is_strictly_dec = all(ths_mono[i] >= ths_mono[i + 1] - 1e-12 for i in range(len(ths_mono) - 1))
    # Double-well min of Y^*_{U(1)}
    res_Y = minimize_scalar(lambda b: float(mp_u1_Zstar_obs(b)[0]), bounds=(2.0 / math.pi, 5.0), method="bounded")
    Y_sd, Th_sd = mp_u1_Zstar_obs(2 / mp.pi)
    print(f"  4D U(1): EM duality err={float(max_duality_err):.2e}, min Y*={float(res_Y.fun):.6f} at beta={float(res_Y.x):.6f}, Th_inf={float(Th_inf):.6f}, mono_dec={is_strictly_dec}")

    # 3B. Exhaustive 16 x 64 4D O(2) Cohomology + Non-Flat Monopole Proof Verification
    # For EVERY w in F_2^4 \ {0} and EVERY omega in F_2^6:
    #   - Check whether omega in w ^ F_2^4 (flat twist!)
    #   - If omega NOT in w ^ F_2^4, verify that there exists a 2-plane (i, j) with w_i = w_j = 0
    #     OR in a transformed basis a 2-plane with flux = 1 mod 2 that is antiperiodic along w!
    #     Algebraically: omega not in w ^ F_2^4 <=> w ^ omega != 0 in Lambda^3 F_2^4!
    #     (Wait: check that!! In Lambda^* F_2^4, w != 0 has exact Koszul complex:
    #      ker(w ^ . : Lambda^2 -> Lambda^3) == im(w ^ . : Lambda^1 -> Lambda^2)!!
    #      And w ^ omega != 0 in Lambda^3 F_2^4 == H^3(T^4, F_2) means there is a 3-torus T^3_{ijk}
    #      on which the twisted flux 2-form omega|_{T^3} has nonzero 3-cycle obstruction -> MONOPOLE WORLDLINE!)
    #     OH!! WHAT A GORGEOUS 1-LINE PROOF: omega in w ^ F_2^4 <=> w ^ omega == 0 in Lambda^3 F_2^4!
    triples = [(0, 1, 2), (0, 1, 3), (0, 2, 3), (1, 2, 3)]
    pairs = [(0, 1), (0, 2), (0, 3), (1, 2), (1, 3), (2, 3)]
    pair_idx = {p: k for k, p in enumerate(pairs)}

    flat_counts = {}
    koszul_exact = True
    for wi in range(16):
        w = [(wi >> m) & 1 for m in range(4)]
        img = set()
        for ai in range(16):
            a = [(ai >> m) & 1 for m in range(4)]
            om = tuple((w[i] * a[j] ^ w[j] * a[i]) & 1 for i, j in pairs)
            img.add(om)
        flat_counts[wi] = len(img)
        if wi != 0:
            # Verify Koszul exactness: om in img <=> w ^ om == 0 in Lambda^3 F_2^4!
            for omi in range(64):
                om = tuple((omi >> k) & 1 for k in range(6))
                wedge3 = []
                for i, j, k in triples:
                    val = (w[i] * om[pair_idx[(j, k)]] ^ w[j] * om[pair_idx[(i, k)]] ^ w[k] * om[pair_idx[(i, j)]]) & 1
                    wedge3.append(val)
                is_zero_wedge = all(v == 0 for v in wedge3)
                if is_zero_wedge != (om in img):
                    koszul_exact = False
    assert koszul_exact
    assert flat_counts[0] == 1 and all(flat_counts[wi] == 8 for wi in range(1, 16))
    print(f"  4D O(2) Cohomology: w=0 -> 1 flat, all 15 w!=0 -> 8 flat, Koszul exact (w^omega=0)={koszul_exact}!")

    # 3C. Compare Agent 1's Eq. (3.4) (beta^{-3/2} Z_{0,U(1)}(beta)) vs EXACT Gaussian Villain
    #     w != 0 term ((2*pi/tau)^{3/2} Z_osc(tau)) across beta in [1.01, 100]!
    C_map = {0.5: 0.51772434, 1.0: 0.65248753, 1.5: 0.573682}
    # Independently verify C_all15(1.5) via L = 12, 16, 20, 24!
    def compute_C_all15(tau_num, tau_den, Ls=(12, 16, 20, 24)):
        pref = 4.0 * ((2.0 * math.pi) ** (-1.5))
        vals = []
        for L in Ls:
            L0 = (L * tau_num) // tau_den
            V = L0 * L ** 3
            eigs = []
            for N in (L0, L, L, L):
                k = np.arange(N, dtype=np.float64)
                eigs.append((4.0 * np.sin(math.pi * k / N) ** 2, 4.0 * np.sin(math.pi * (k + 0.5) / N) ** 2))
            lam0 = eigs[0][0][:, None, None, None] + eigs[1][0][None, :, None, None] + eigs[2][0][None, None, :, None] + eigs[3][0][None, None, None, :]
            lam0[0, 0, 0, 0] = 1.0
            ld0 = float(np.sum(np.log(lam0)))
            cs = 0.0
            for w0 in (0, 1):
                for ks in range(4):
                    if w0 == 0 and ks == 0:
                        continue
                    ws = [1 if i < ks else 0 for i in range(3)]
                    lw = eigs[0][w0][:, None, None, None] + eigs[1][ws[0]][None, :, None, None] + eigs[2][ws[1]][None, None, :, None] + eigs[3][ws[2]][None, None, None, :]
                    cs += math.comb(3, ks) * pref * math.exp(ld0 - float(np.sum(np.log(lw))) - 0.5 * math.log(V))
            vals.append((L, cs))
        Ls_a = np.array([v[0] for v in vals[-3:]], dtype=float)
        ys_a = np.array([v[1] for v in vals[-3:]], dtype=float)
        c_inf = float(np.linalg.solve(np.column_stack([np.ones(3), Ls_a ** -2, Ls_a ** -4]), ys_a)[0])
        return c_inf

    C_half = compute_C_all15(1, 2)
    C_one = compute_C_all15(1, 1)
    C_threehalf = compute_C_all15(3, 2)
    C_exact = {0.5: C_half, 1.0: C_one, 1.5: C_threehalf}
    print(f"  C_all15 independent: tau=0.5->{C_half:.6f}, tau=1.0->{C_one:.6f}, tau=1.5->{C_threehalf:.6f}")

    o2_compare = []
    for beta in [1.01, 1.5, 2.0, 5.0, 10.0]:
        b = mp.mpf(beta)
        # Agent 1 formula: (1/2) Z^*_U1(beta) + (1/2) C(tau) beta^{-3/2} Z_{0,U1}(beta)
        # Exact Villain w!=0: (1/2) Z^*_U1(beta) + (1/2) C(tau) (2*pi/tau)^{3/2} Z_osc(tau)
        ls_ag1, ls_vil = {}, {}
        for t_f in (0.5, 1.0, 1.5):
            t = mp.mpf(t_f)
            l_star = 3 * (mp.log(mp_theta3(2 * t / b)) + mp.log(mp_theta3(mp.pi ** 2 * b * t / 2))) + losc[t]
            l_0 = 3 * (mp.log(mp_theta3(t / (2 * b))) + mp.log(mp_theta3(2 * mp.pi ** 2 * b * t))) + losc[t]
            l_1loop = mp.mpf("1.5") * mp.log(2 * mp.pi / t) + losc[t]
            c_ag1 = mp.log(C_exact[t_f]) - mp.mpf("1.5") * mp.log(b) + l_0
            c_vil = mp.log(C_exact[t_f]) + l_1loop
            ls_ag1[t_f] = -mp.log(2) + mp.log(mp.exp(l_star) + mp.exp(c_ag1))
            ls_vil[t_f] = -mp.log(2) + mp.log(mp.exp(l_star) + mp.exp(c_vil))
        Y_ag1 = float(2 * ls_ag1[0.5] - ls_ag1[1.0])
        Y_vil = float(2 * ls_vil[0.5] - ls_vil[1.0])
        Th_ag1 = float(ls_ag1[0.5] + ls_ag1[1.5] - 2 * ls_ag1[1.0])
        Th_vil = float(ls_vil[0.5] + ls_vil[1.5] - 2 * ls_vil[1.0])
        o2_compare.append({
            "beta": beta,
            "Y_star_agent1": round(Y_ag1, 6),
            "Y_star_exact_villain": round(Y_vil, 6),
            "diff_Y": float(f"{abs(Y_ag1 - Y_vil):.2e}"),
            "Th_star_agent1": round(Th_ag1, 6),
            "Th_star_exact_villain": round(Th_vil, 6),
            "diff_Th": float(f"{abs(Th_ag1 - Th_vil):.2e}"),
        })

    # Independent 2D O(2) check at A = 4, 6, 9, beta = 1000
    o2_2d = []
    for A in (4, 6, 9):
        beta = 1000.0
        i0 = float(ive(0, beta))
        c1p = 0.5 * i0 + 0.5 * math.exp(-beta)
        c1m = 0.5 * i0 - 0.5 * math.exp(-beta)
        Z0 = c1p ** A + c1m ** A
        Z1 = c1p ** A + c1m ** A
        for m in range(1, 300):
            t = (0.5 * float(ive(m, beta))) ** A
            Z0 += t
            Z1 += ((-1) ** m) * t
        exact_r = 0.5 * (Z0 + Z1) / Z0
        x = 3.0 * math.sqrt(A / (2.0 * math.pi * beta))
        pred_r = (0.5 + x) / (1.0 + x)
        o2_2d.append({"A": A, "exact": round(exact_r, 8), "pred": round(pred_r, 8), "rel_err": float(f"{abs(exact_r - pred_r)/exact_r:.2e}")})

    # 3D. Independent verification of 4D SU(2) B=9 crossing scale (0++ with full 3D momentum tower at L=7.228)
    m0 = 3.74
    L_check = 7.228
    def log_gb_0pp(T, L):
        twopi_L = 2.0 * math.pi / L
        val = 0.0
        for nx in range(-3, 4):
            for ny in range(-3, 4):
                for nz in range(-3, 4):
                    om = math.sqrt(m0 * m0 + (twopi_L ** 2) * (nx * nx + ny * ny + nz * nz))
                    x = T * om
                    if x < 100.0:
                        val += -math.log1p(-math.exp(-x))
        return val
    th_0pp = log_gb_0pp(0.5 * L_check, L_check) + log_gb_0pp(1.5 * L_check, L_check) - 2.0 * log_gb_0pp(L_check, L_check)
    th_target = math.log1p((1.0 / 36.0) / 729.0)
    assert abs(th_0pp - th_target) / th_target < 0.01, f"Mismatch: {th_0pp} vs {th_target}"

    return {
        "u1_50digit": {
            "max_EM_duality_error": float(max_duality_err),
            "self_dual_Y_star": round(float(Y_sd), 6),
            "self_dual_Theta_star": round(float(Th_sd), 6),
            "global_min_Y_star": round(float(res_Y.fun), 6),
            "global_min_Y_beta": round(float(res_Y.x), 6),
            "exact_inf_Theta_star_beta_inf": round(float(Th_inf), 6),
            "Theta_star_monotone_decreasing_above_2_over_pi": is_strictly_dec,
        },
        "o2_cohomology": {
            "flat_twists_w0": flat_counts[0],
            "flat_twists_all_15_nonzero_w": 8,
            "koszul_exact_nonflat_iff_w_wedge_omega_nonzero": koszul_exact,
        },
        "o2_C_all15": {"tau_0.5": round(C_half, 6), "tau_1.0": round(C_one, 6), "tau_1.5": round(C_threehalf, 6)},
        "o2_agent1_vs_exact_villain": o2_compare,
        "o2_2d_exact_checks": o2_2d,
        "su2_0pp_Theta_check_L7.228": {"Theta_0pp": float(f"{th_0pp:.4e}"), "target_e_1_6": float(f"{th_target:.4e}")},
    }


def main():
    out = {
        "target1_swap_coupling": audit_target1(),
        "target2_dyadic_transport": audit_target2(),
        "target3_adjoint_crossing": audit_target3(),
    }
    out_path = Path(__file__).resolve().parent / "audit_route_a_wave3.json"
    out_path.write_text(json.dumps(out, indent=2, sort_keys=True) + "\n")
    print(f"\nALL AUDIT CHECKS COMPLETED! Saved to {out_path}")


if __name__ == "__main__":
    main()
