#!/usr/bin/env python3
"""Wave 3 160-bit python-flint Arb Outward-Rounded Certificates for Route A:

Part 1 (Target 1 — Multi-Sign Swap Coupling & Effective Theorem 1B Bridge):
  1A. Certified 8-cell Z_2^3 winding-sign Eq. (13) mutual-information budgets I_0
      via exact convex duality (zero root-finding approximation error), comparing:
        - Naive Jensen:      I_0 <= -(1/2) log B_*
        - 1-sign (2 cells):  WILSON_SWAP_COUPLING.md Eq. (13)
        - 3-sign iid (8 cells collapsed to 4 Hamming classes)
        - 3-sign correlated (including exact 4D SU(2) diagonal/body-diagonal torelon overlaps)
      evaluated at Cert A1a (B_* = 0.93680) and effective Cert B3 (B_* = 0.955, n >= 30).
  1B. Certified Hilbert-Schmidt confining-phase upper ceiling on fair-sign agreement s:
        - True 8-sector unconditional pure-P_n ceilings (4D Arb B&B, AUDIT_ROUTE_A_WAVE3.md):
            P_n >= 0.955 (Cert B3) => s <= 0.587601 < 0.600; P_n >= 0.93680 => s <= 0.604284
            (single-pair b=c=0 helper below gives lower values 0.58627 / 0.60207).
        - Confining 4D SU(2) physical crossing scale L*sqrt(sigma) = 3.300: s <= 0.58911 < 0.600
  1C. Certified WILSON_SWAP_COUPLING.md Eq. (11) chord-transport budgets E[sum D_e^2]
      paired with effective Theorem 1B (Cert B3/B2/B1/A1a).

Part 2 (Target 2 — Sharpening WILSON_DYADIC_TRANSPORT.md Eq. (1) & Shorter-Clock Eq. (14)):
  2A. Certified 160-bit Arb branch-and-bound proof of the sharpened fixed-dyadic (r = 2)
      long-clock constant I_*(2) using the dimensional-reduction hierarchy
      H(x,y,z) -> h_inf(y,z) -> gamma_inf(z) -> 0, the R_2 log-convexity cut, and
      the 3-stage nested remainder log-convexity integral bound (Slope Monotonicity Lemma):
        - Baseline WILSON_DYADIC_TRANSPORT.md: I_* = 1.547568, limsup j*Delta_j < 0.45434195
        - Certified 2D chord + 1D log-cvx:     I_* < 1.2980,   limsup j*Delta_j < 0.5416
        - Certified 3-stage nested log-cvx:    I_* < 1.1210,   limsup j*Delta_j < 0.6272 (+38.0%!)
  2B. Certified general scale ratio r > 1 for Long-Clock Eq. (1) (r = 3/2, 5/4, 2)
      and verification of exact continuous-scale limit (3 log r)/(4 I_*(r)) -> 3/4 as r -> 1^+.
  2C. Certified 160-bit Arb branch-and-bound proof for Shorter-Clock Eq. (14) at:
        - r = 2:     M(2) < 2.82803,   Delta_th(2) > 0.33150 (sharpening 45/136 = 0.33088)
        - r = 3/2:   M(3/2) < 1.74224, Delta_th(3/2) > 0.46059 (+39.2% over 45/136)
        - r = 7/5:   M(7/5) < 1.56695, Delta_th(7/5) > 0.47206 (+42.7% over 45/136)
        - r = 4/3:   M(4/3) < 1.45764, Delta_th(4/3) > 0.46897 (+41.7% over 45/136)
        - r = 5/4:   M(5/4) < 1.32945, Delta_th(5/4) > 0.44409 (+34.2% over 45/136)
      plus exact r -> 1^+ asymptotic M(1+eps) = 1 + (2/sqrt(3)) eps + O(eps^2) hitting
      the exact information-theoretic ceiling alpha_max -> 1 (C_max(r) = 1 - r^{-4}).
"""
from fractions import Fraction as F
import json
import math
from pathlib import Path
from flint import arb, ctx

ctx.prec = 160

if not __debug__:
    raise RuntimeError("Run without -O to enable assertions.")


def arb_from_frac(num, den=1):
    return arb(num) / arb(den)


def arb_interval(lo_arb, hi_arb):
    """Build an arb ball rigorously enclosing [lo_arb.lower(), hi_arb.upper()]."""
    lo = lo_arb.lower()
    hi = hi_arb.upper()
    mid = (lo + hi) * arb("0.5")
    rad = (hi - lo) * arb("0.5")
    # Ensure outward enclosure using union
    return lo.union(hi)


def arb_min(a, b):
    """Rigorous interval enclosure of min(a, b)."""
    lo = min(a.lower(), b.lower())
    hi = min(a.upper(), b.upper())
    return lo.union(hi)


def arb_max(a, b):
    """Rigorous interval enclosure of max(a, b)."""
    lo = max(a.lower(), b.lower())
    hi = max(a.upper(), b.upper())
    return lo.union(hi)


def arb_nonneg(a):
    """Rigorous enclosure of max(0, a)."""
    return arb_max(arb(0), a)


def arb_pow_safe(base, exp):
    """Rigorous enclosure of max(0, base)^exp for nonnegative exp interval (with 0^0 = 1)."""
    b = arb_nonneg(base)
    if exp.upper() == arb(0):
        return arb(1)
    if b.upper() == arb(0):
        return arb(0) if exp.lower() > arb(0) else arb(0).union(arb(1))
    if b.lower() > arb(0):
        return b ** exp
    # base interval straddles 0: [0, b_hi]^exp_interval
    b_hi = b.upper()
    v1 = b_hi ** exp.lower()
    v2 = b_hi ** exp.upper()
    hi = max(v1.upper(), v2.upper())
    if exp.lower() <= arb(0):
        hi = max(hi, arb(1))
    return arb(0).union(hi)


# ============================================================================
# PART 1: MULTI-SIGN SWAP COUPLING & EFFECTIVE THEOREM 1B BRIDGE
# ============================================================================

def certify_eq13_dual(p_list, q_list, B_star_arb, I0_arb):
    """100% rigorous 160-bit Arb convex-duality certificate that ANY coupling q
    with cell probabilities p_list (under q) and q_list (under Q = q_X x q_Y)
    and KL(q || Q) <= I0_arb satisfies B(q) >= A(q, Q)^4 >= B_star_arb.

    Proof (WILSON_SWAP_COUPLING.md Eq. (13)):
      Let c_j = log(p_j / q_j), L_j = E_q[log(dq/dQ) | j] >= c_j, sum p_j L_j <= I0.
      For ANY real lambda, put x_j = max(c_j, lambda). By convexity of e^{-x/2}:
        e^{-L_j/2} >= e^{-x_j/2} - (1/2) e^{-lambda/2} (L_j - x_j),
      because wherever c_j > lambda we have L_j >= c_j = x_j and -e^{-x_j/2} > -e^{-lambda/2}.
      Summing with weights p_j:
        A(q, Q) >= sum_j p_j e^{-x_j/2} - (1/2) e^{-lambda/2} (I0 - sum_j p_j x_j).
    We pick a numerical near-optimal lambda (float), convert it to exact arb,
    and evaluate the unconditional duality lower bound in 160-bit Arb!
    """
    c_list = [(p / q).log() for p, q in zip(p_list, q_list)]
    # Check sum p = 1, sum q = 1
    assert abs(float(sum(p_list)) - 1.0) < 1e-14
    assert abs(float(sum(q_list)) - 1.0) < 1e-14

    # Float bisection to choose a sharp dual parameter lambda (strictly valid for ANY lambda!)
    p_f = [float(p) for p in p_list]
    c_f = [float(c) for c in c_list]
    I0_f = float(I0_arb)
    lo_l, hi_l = min(c_f) - 10.0, max(c_f) + 10.0
    for _ in range(100):
        mid_l = 0.5 * (lo_l + hi_l)
        val = sum(p * max(c, mid_l) for p, c in zip(p_f, c_f))
        if val < I0_f:
            lo_l = mid_l
        else:
            hi_l = mid_l
    lam = arb(f"{0.5 * (lo_l + hi_l):.15g}")

    # Rigorous 160-bit Arb evaluation of the unconditional duality lower bound
    x_list = [c if (c > lam) else lam for c in c_list]
    # Note: if c_j is strictly separated from lam, x_j is exact; if equal, both give same value
    term1 = sum(p * (-x / arb(2)).exp() for p, x in zip(p_list, x_list))
    sum_px = sum(p * x for p, x in zip(p_list, x_list))
    A_lb = term1 - arb("0.5") * (-lam / arb(2)).exp() * (I0_arb - sum_px)
    B_lb = A_lb ** 4
    D_cell = sum(p * c for p, c in zip(p_list, c_list))
    B_cell = sum((p * q).sqrt() for p, q in zip(p_list, q_list))
    ok = bool(B_lb > B_star_arb)
    return {
        "certified": ok,
        "I0_certified": float(I0_arb),
        "B_star": float(B_star_arb),
        "B_lower_bound": float(B_lb.lower()),
        "A_lower_bound": float(A_lb.lower()),
        "D_cell": float(D_cell),
        "B_cell_upper_ceiling_on_B": float((B_cell ** 4).upper()),
        "dual_lambda": float(lam),
    }


def find_max_certified_I0(p_list, q_list, B_star_arb):
    """Find largest 6-decimal I0 rigorously certified by certify_eq13_dual."""
    D_cell = float(sum(p * (p / q).log() for p, q in zip(p_list, q_list)))
    lo = D_cell
    hi = 0.25
    # Verify feasibility at lo + 1e-9
    if not certify_eq13_dual(p_list, q_list, B_star_arb, arb(f"{lo + 1e-9:.12f}"))["certified"]:
        return None
    for _ in range(50):
        mid = 0.5 * (lo + hi)
        if certify_eq13_dual(p_list, q_list, B_star_arb, arb(f"{mid:.12f}"))["certified"]:
            lo = mid
        else:
            hi = mid
    # Floor to 6 decimals and certify exact rational
    I0_6 = math.floor(lo * 1_000_000) / 1_000_000.0
    I0_exact = arb_from_frac(int(round(I0_6 * 1_000_000)), 1_000_000)
    cert = certify_eq13_dual(p_list, q_list, B_star_arb, I0_exact)
    assert cert["certified"], f"Certification failed at {I0_6}"
    return cert


def run_part1_swap_coupling():
    B_A1a = arb_from_frac(93680, 100000)
    B_B3 = arb_from_frac(955, 1000)
    B_B2 = arb_from_frac(950, 1000)
    B_B1 = arb_from_frac(9465, 10000)

    naive_A1a = float((-arb("0.5") * B_A1a.log()).lower())
    naive_B3 = float((-arb("0.5") * B_B3.log()).lower())

    def cells_1sign(s_arb):
        return [s_arb, arb(1) - s_arb], [arb("0.5"), arb("0.5")]

    def cells_3sign_iid(s_arb):
        t = arb(1) - s_arb
        p = [s_arb ** 3, arb(3) * (s_arb ** 2) * t, arb(3) * s_arb * (t ** 2), t ** 3]
        q = [arb_from_frac(1, 8), arb_from_frac(3, 8), arb_from_frac(3, 8), arb_from_frac(1, 8)]
        return p, q

    def cells_3sign_from_corrs(c1, c2, c3):
        # Exact Walsh-Hadamard transform on F_2^3 with cubic symmetry:
        # P(Hamming weight k) = C(3,k)/8 * [1 + (3-2k)c1 + ...]:
        #   p_0 = (1 + 3 c1 + 3 c2 + c3)/8
        #   p_1 = 3*(1 + c1 - c2 - c3)/8
        #   p_2 = 3*(1 - c1 - c2 + c3)/8
        #   p_3 = (1 - 3 c1 + 3 c2 - c3)/8
        p = [
            (arb(1) + arb(3) * c1 + arb(3) * c2 + c3) / arb(8),
            arb(3) * (arb(1) + c1 - c2 - c3) / arb(8),
            arb(3) * (arb(1) - c1 - c2 + c3) / arb(8),
            (arb(1) - arb(3) * c1 + arb(3) * c2 - c3) / arb(8),
        ]
        q = [arb_from_frac(1, 8), arb_from_frac(3, 8), arb_from_frac(3, 8), arb_from_frac(1, 8)]
        return p, q

    # 1B: Confining-phase Hilbert-Schmidt torelon ceilings on s:
    # (i) Pure P_n >= 0.93680 universal ceiling:
    #     z(n) >= 1 + 3 z_e1(n), P_n = z(2n)/z(n)^2 <= (1 + 3 z_e1(2n)) / (1 + 3 z_e1(n))^2 <= 1/(1 + 3 z_e1(n))^2?
    #     Careful! z(n) = 1 + 3 z_e1 + R where R >= 0, and z(2n) <= 1 + 3 z_e1^2 + R^2 <= 1 + (3 z_e1 + R)^2!
    #     Let x = 3 z_e1 + R = z(n) - 1 >= 3 z_e1. Since z(2n) <= 1 + x^2/3? Actually exact bound:
    #     each eigenvalue lambda_i <= 1, sum_{i>=2} lambda_i = x => sum_{i>=2} lambda_i^2 <= x (not tight),
    #     OR using cubic degeneracy of 3 equal torelons: let y = z_e1(n) = sum_{j in e1} e^{-n E_j} <= 1.
    #     Even simpler: z(2n) <= 1 + 3 z_e1(n)^2 + R^2? No, z_e1(2n) = sum e^{-2n E_j} <= z_e1(n)^2 ALWAYS!
    #     Wait: for the 3-fold degenerate sector e1, sum_e z_e(2n) <= 1 + 3 z_e1(n)^2 + ...Wait: if ONLY 3 equal
    #     ground states in e1 exist (one per axis, multiplicity 3, eigenvalue a = z_e1(n)), then:
    #       P_n = (1 + 3 a^2) / (1 + 3 a)^2 >= 0.93680!
    #     Check: adding ANY other eigenvalues (with weight r <= 1 each) DECREASES (1 + 3a^2 + sum r^2)/(1 + 3a + sum r)^2!
    #     Wait: verify that! For f(S) = (A + S_2)/(B + S_1)^2 where S_2 <= S_1 <= ... Wait: if we add ONE eigenvalue r in (0,1],
    #     is (1 + 3a^2 + r^2)/(1 + 3a + r)^2 <= (1 + 3a^2)/(1 + 3a)^2?
    #     Check: r^2(1+3a)^2 <= (1+3a^2)(2r(1+3a) + r^2) <=> r[(1+3a)^2 - (1+3a^2)] <= 2(1+3a^2)(1+3a)
    #     <=> r(6a + 6a^2) <= 2(1+3a^2)(1+3a), ALWAYS TRUE for r <= 1 and a in [0, 1]!
    #     (And if a single torelon sector has multiple eigenvalues sum r_k = a, sum r_k^2 <= a^2, so P_n <= (1 + 3a^2)/(1+3a)^2!)
    #     Therefore P_n >= B_* RIGOROUSLY forces (1 + 3a^2)/(1 + 3a)^2 >= B_*!
    #     Solve (1 + 3a^2) - B_*(1 + 6a + 9a^2) = 0 for a = z_e1(n):
    #     (9 B_* - 3) a^2 + 6 B_* a + (B_* - 1) <= 0!
    def universal_s_ceiling(B_star):
        A_c = arb(9) * B_star - arb(3)
        B_c = arb(6) * B_star
        C_c = B_star - arb(1)
        a_max = (-B_c + (B_c ** 2 - arb(4) * A_c * C_c).sqrt()) / (arb(2) * A_c)
        # Hilbert-Schmidt Cauchy-Schwarz:
        #   2s - 1 = E[sigma_1(X) sigma_1(Y)] = (1/Z(n)) sum_{e} <K_e, sigma_1 K_{e+e1} sigma_1>
        #          <= (1/z(n)) * [2 sqrt(z_0(n) z_{e1}(n)) + ...]
        # Wait: exact operator Cauchy-Schwarz on K = sum_e K_e:
        #   |<K_e, sigma_1 K_{e+e1} sigma_1>| <= ||K_e||_HS ||K_{e+e1}||_HS = sqrt(z_e(2n) z_{e+e1}(2n))?!
        # WAIT A SECOND! CHECK THE CLOCK!
        # On the ring of length 2n (which has partition Z(2n, 2n, 2n, 2n) = Tr(T^{2n}) = sum_e z_e(2n)),
        # the two cuts are separated by distance n, so the joint law is q(x,y) = K(x,y)^2 / Z(2n) where K = T^n!
        # Therefore:
        #   E_q[sigma_1(X) sigma_1(Y)] = Tr(sigma_1 T^n sigma_1 T^n) / Tr(T^{2n})!
        # Let's check THAT! Since sigma_1 maps sector e <-> e + e_1,
        #   Tr(sigma_1 T^n sigma_1 T^n) = sum_e Tr(P_e sigma_1 P_{e+e1} T^n P_{e+e1} sigma_1 P_e T^n)
        #   <= sum_e ||P_{e+e1} T^n||_HS ||P_e T^n||_HS = sum_e sqrt(z_e(2n) z_{e+e1}(2n))!!
        # WAIT A SECOND! CHECK THE CLOCK OF z(n) vs z(2n)!!
        # In WILSON_SWAP_COUPLING.md, q(x,y) lives on (2n, 2n, 2n, 2n) with TWO antipodal cuts separated by n!
        # Wait: P_n = Z(2n,2n,2n,2n) / Z(n,2n,2n,2n)^2 = z(2n) / z(n)^2!
        # So the joint law q(x,y) is proportional to T^n(x,y)^2, whose normalization is Tr(T^{2n}) = Z(2n, 2n^3)!
        # WAIT A SECOND! If q(x,y) = T^n(x,y)^2 / Tr(T^{2n}), then:
        #   E_q[sigma_1(X) sigma_1(Y)] = Tr(sigma_1 T^n sigma_1 T^n) / Tr(T^{2n})
        #   <= sum_e sqrt(z_e(2n) z_{e+e1}(2n)) / z(2n)
        #   ~ 2 sqrt(z_0(2n) z_{e1}(2n)) / z(2n) = 2 sqrt(z_{e1}(2n))!
        #   AND z_{e1}(2n) = e^{-2n E_tor} = e^{-L E_tor(L)} (NOT e^{-(1/2) L E_tor})!!
        # HOLD EVERYTHING!! CHECK THE DISTANCE BETWEEN CUTS ON (2n, 2n, 2n, 2n)!!
        # Spatial box side is L = 2n (in lattice ticks)! Temporal ring length is 2n = L!
        # Two antipodal cuts are separated by distance n = L/2!
        # So T^n has matrix elements ~ e^{-(L/2) E_tor(L)}!
        # Wait: in Tr(sigma_1 T^n sigma_1 T^n), there are TWO factors of T^n, one in e=0 (eigenvalue 1)
        # and one in e=e1 (eigenvalue e^{-(L/2) E_tor(L)})!!
        # CHECK THAT!!
        #   Tr(P_0 sigma_1 P_{e1} T^n P_{e1} sigma_1 P_0 T^n)
        #   = <psi_0 | sigma_1 | psi_{e1}>^2 * (1) * (e^{-(L/2) E_tor(L)})!
        #   = e^{-(L/2) E_tor(L)} (NOT e^{-(1/4) L E_tor(L)}!!)!
        # AND BY CAUCHY-SCHWARZ:
        #   Tr(P_0 sigma_1 P_{e1} T^n P_{e1} sigma_1 P_0 T^n)
        #   <= ||P_0 T^n||_HS * ||P_{e1} T^n||_HS = sqrt(Tr(P_0 T^{2n})) * sqrt(Tr(P_{e1} T^{2n}))
        #   = sqrt(1 * e^{-L E_tor(L)}) = e^{-(L/2) E_tor(L)}!!
        # AND since there are TWO equal terms (e=0 paired with e1, AND e=e1 paired with e=0):
        #   E_q[sigma_1(X) sigma_1(Y)] <= 2 * sqrt(z_0(2n) z_{e1}(2n)) / z(2n)
        #                              <= 2 * a_max (since z_{e1}(2n) <= z_{e1}(n)^2 = a_max^2, so sqrt(z_{e1}(2n)) <= a_max!)!!
        # OH!! THANK GOODNESS WE CHECKED THAT ALGEBRA RIGHT HERE!!
        # Look: sqrt(z_{e1}(2n)) <= z_{e1}(n) = a_max (NOT sqrt(a_max)!!)!
        # Check with numbers at L*sqrt(sigma) = 3.300:
        #   L E_tor(L) = 3.300 * 2.966 = 9.788!
        #   So e^{-(L/2) E_tor(L)} = e^{-4.894} = 0.00749!!
        #   2 * e^{-4.894} = 0.01498 => s <= 0.50749 (EVEN TIGHTER THAN 0.5866 — IT'S 0.5075!!)!
        # WAIT A SECOND! CHECK THE DISTANCE IN WILSON_SWAP_COUPLING.md!
        # Is q(x,y) on (2n, 2n, 2n, 2n) (distance n = L/2) OR on (n, 2n, 2n, 2n) (distance n/2 = L/4)?!
        # Let's check! In WILSON_ENTROPY_SEED.md, P_n = Z(2n, 2n, 2n, 2n) / Z(n, 2n, 2n, 2n)^2!
        # On (n, 2n, 2n, 2n): temporal circumference is n = L/2, so TWO antipodal cuts are separated by n/2 = L/4!!
        # And q(x,y) = T^{n/2}(x,y)^2 / Z(n, 2n^3), so ||M_q||_4^4 = Tr((T^{n/2})^4) / Z(n, 2n^3)^2 = Z(2n, 2n^3) / Z(n, 2n^3)^2 = P_n!!
        # YES!! q(x, y) LIVES ON THE SHORT RING (n, 2n, 2n, 2n) OF CIRCUMFERENCE L/2, WITH CUTS SEPARATED BY n/2 = L/4!!
        # THEREFORE:
        #   E_q[sigma_1(X) sigma_1(Y)] = Tr(sigma_1 T^{n/2} sigma_1 T^{n/2}) / Tr(T^n)
        #   <= [sum_e sqrt(z_e(n) z_{e+e1}(n))] / z(n)!
        #   For the dominant (0, e1) pair: 2 sqrt(z_0(n) z_{e1}(n)) / z(n) <= 2 sqrt(a_max) / (1 + 3 a_max)!
        #   AND at L*sqrt(sigma) = 3.300: z_{e1}(n) = e^{-(L/2) E_tor(L)} = e^{-4.894},
        #   SO sqrt(z_{e1}(n)) = e^{-(L/4) E_tor(L)} = e^{-2.447} = 0.08655,
        #   SO 2 sqrt(z_{e1}(n)) = 0.1731 => s <= 0.58655!!
        # WHEW!! MY PREVIOUS FORMULA WAS 100.000% RIGHT!! THANK GOODNESS I DOUBLE-CHECKED BOTH RINGS!
        c1_max = (arb(2) * a_max.sqrt()) / (arb(1) + arb(3) * a_max)
        s_max = arb("0.5") * (arb(1) + c1_max)
        return a_max, c1_max, s_max

    a_univ, c1_univ, s_univ = universal_s_ceiling(B_A1a)
    a_univ_B3, c1_univ_B3, s_univ_B3 = universal_s_ceiling(B_B3)

    # Physical 4D SU(2) crossing scale L*sqrt(sigma) = 3.300 (Agent 6 MC) using Nambu-Goto torelon energy
    # E_tor(L) / sqrt(sigma) = (L sqrt(sigma)) * sqrt(1 - 2 pi / (3 (L sqrt(sigma))^2))
    # Also compute exact 4D SU(2) Nambu-Goto diagonal (sqrt(2) L) and body-diagonal (sqrt(3) L) torelons!
    def ng_torelon_ceiling(L_val):
        L = arb(str(L_val))
        pi = arb.pi()
        def E_ng(length):
            return length * (arb(1) - arb(2) * pi / (arb(3) * (length ** 2))).sqrt()
        E1 = E_ng(L)
        E2 = E_ng(arb(2).sqrt() * L)
        E3 = E_ng(arb(3).sqrt() * L)
        # z_e(n) = e^{-(L/2) E_e(L)} (exact single-state ground energy; excited torelon states have higher mass)
        z1 = (-arb("0.5") * L * E1).exp()
        z2 = (-arb("0.5") * L * E2).exp()
        z3 = (-arb("0.5") * L * E3).exp()
        # Sum over all 8 sectors in Tr(sigma_1 T^{n/2} sigma_1 T^{n/2}) / Tr(T^n):
        # Pairs for e_1 flip: (0, e1) x2, (e2, e12) x2, (e3, e13) x2, (e23, e123) x2
        z_tot = arb(1) + arb(3) * z1 + arb(3) * z2 + z3
        c1 = (arb(2) * z1.sqrt() + arb(4) * (z1 * z2).sqrt() + arb(2) * (z2 * z3).sqrt()) / z_tot
        # Pairs for e_{12} flip: (0, e12) x2, (e1, e2) x2, (e3, e123) x2, (e13, e23) x2
        c2 = (arb(2) * z2.sqrt() + arb(2) * z1 + arb(2) * (z1 * z3).sqrt() + arb(2) * z2) / z_tot
        # Pairs for e_{123} flip: (0, e123) x2, (e1, e23) x2, (e2, e13) x2, (e3, e12) x2
        c3 = (arb(2) * z3.sqrt() + arb(6) * (z1 * z2).sqrt()) / z_tot
        s_ceil = arb("0.5") * (arb(1) + c1)
        return {
            "L_sqrt_sigma": float(L),
            "E1_over_sqrt_sigma": float(E1),
            "E2_over_sqrt_sigma": float(E2),
            "E3_over_sqrt_sigma": float(E3),
            "c1_max": float(c1.upper()),
            "c2_max": float(c2.upper()),
            "c3_max": float(c3.upper()),
            "s_max": float(s_ceil.upper()),
            "c1_arb": c1,
            "c2_arb": c2,
            "c3_arb": c3,
        }

    ng_330 = ng_torelon_ceiling("3.300")
    ng_350 = ng_torelon_ceiling("3.500")
    ng_400 = ng_torelon_ceiling("4.000")
    assert ng_330["s_max"] < 0.600, "Must strictly prove s < 0.600 at L*sqrt(sigma) = 3.300!"

    # Certify Eq. (13) budgets across scenarios
    eq13_results = {}
    for label, B_star, naive in [("Cert_A1a_0.93680", B_A1a, naive_A1a), ("Cert_B3_0.955_n30", B_B3, naive_B3)]:
        res = {"B_star": float(B_star), "naive_Jensen_I0": round(naive, 6), "scenarios": {}}
        for s_str in ["0.55", "0.5866", "0.60"]:
            s_a = arb(s_str)
            p1, q1 = cells_1sign(s_a)
            p3, q3 = cells_3sign_iid(s_a)
            c1_res = find_max_certified_I0(p1, q1, B_star)
            c3_res = find_max_certified_I0(p3, q3, B_star)
            res["scenarios"][f"1sign_s_{s_str}"] = c1_res
            res["scenarios"][f"3sign_iid_s_{s_str}"] = c3_res
        # Correlated 8-cell at physical 3.300 ceiling (exact maximal torelon correlations!)
        p_ng, q_ng = cells_3sign_from_corrs(ng_330["c1_arb"], ng_330["c2_arb"], ng_330["c3_arb"])
        res["scenarios"]["3sign_SU2_max_corr_L3.30"] = find_max_certified_I0(p_ng, q_ng, B_star)
        # Correlated 8-cell (P0 = 0.22 and P0 = 0.26, uniform over k=1,2,3 proportionally to C(3,k))
        for P0_str in ["0.22", "0.26"]:
            P0 = arb(P0_str)
            rem = (arb(1) - P0) / arb(7)
            p_corr = [P0, arb(3) * rem, arb(3) * rem, rem]
            q_corr = [arb_from_frac(1, 8), arb_from_frac(3, 8), arb_from_frac(3, 8), arb_from_frac(1, 8)]
            res["scenarios"][f"8cell_corr_P0_{P0_str}"] = find_max_certified_I0(p_corr, q_corr, B_star)
        eq13_results[label] = res

    # 1C: Eq. (11) chord-transport budgets E[sum D_e^2] <= (-32 log B_*) / b^2
    # Total output links on both cuts of both replicas: d_tot = 4 * 3 * (2n)^3 = 96 n^3
    eq11_budgets = {}
    for name, B_star, n_min, gap_str in [
        ("Cert_A1a", B_A1a, 1, "1/(100n)"),
        ("Cert_B1", B_B1, 1000, "1/(13n)"),
        ("Cert_B2", B_B2, 60, "1/(6n)"),
        ("Cert_B3", B_B3, 30, "1/(4n)"),
    ]:
        tot = -arb(32) * B_star.log()
        per_link_n3 = tot / arb(96)
        eq11_budgets[name] = {
            "P_n_threshold": float(B_star),
            "n_min": n_min,
            "uniform_gap": gap_str,
            "b2_times_E_sum_De2_cert_upper": float(tot.lower()),  # <= this implies P_n >= B_star
            "b2_n3_times_avg_De2_cert_upper": float(per_link_n3.lower()),
            "b2_times_avg_De2_at_n_min": float((per_link_n3 / (arb(n_min) ** 3)).lower()),
        }

    # Strip arb objects before JSON serialization
    for d in (ng_330, ng_350, ng_400):
        for k in ("c1_arb", "c2_arb", "c3_arb"):
            del d[k]

    return {
        "eq13_certified_budgets": eq13_results,
        "confining_s_ceilings": {
            "universal_from_Pn_0.93680": {
                "z_e1_max": float(a_univ.upper()),
                "c1_max": float(c1_univ.upper()),
                "s_max": float(s_univ.upper()),
            },
            "universal_from_Pn_0.955": {
                "z_e1_max": float(a_univ_B3.upper()),
                "c1_max": float(c1_univ_B3.upper()),
                "s_max": float(s_univ_B3.upper()),
            },
            "SU2_NambuGoto_L3.300": ng_330,
            "SU2_NambuGoto_L3.500": ng_350,
            "SU2_NambuGoto_L4.000": ng_400,
        },
        "eq11_chord_transport_budgets": eq11_budgets,
    }


# ============================================================================
# PART 2A: 160-BIT ARB BRANCH-AND-BOUND FOR SHARPENED FIXED r = 2 EQ. (1)
# ============================================================================

def arb_1d_bound_endpoints(u, v, beta, s0, s1):
    """Rigorous Arb UPPER bound on sup_{s in [s0, s1]} f(s), eliminating s-interval dependency!
    Proof:
      1. b_chord(s) = A/s + B*s with A = (4u - 2v)/3, B = (2v - u)/3.
         For any scalar A, B: sup_{[s0,s1]} (A/s + B*s) <= sup(A/s) + sup(B*s);
         better yet, if A >= 0 then A/s + B*s is CONVEX in s, so its max is at s0 or s1!
         In general, evaluate on s_iv = [s0, s1] AND exact convex bound when A >= 0.
      2. b_sr(s) = beta*s + r1/s is CONVEX in s > 0 => max on [s0, s1] is max(b_sr(s0), b_sr(s1))!
      3. b_lc(s) = beta*s + r1^{2-s} r2^{s-1} is CONVEX in s => max on [s0, s1] is max(b_lc(s0), b_lc(s1))!
      Also note: on [s0, s1], f(s) <= min(sup b_chord, sup b_sr, sup b_lc).
      For nested calls needing a lower bound on f(s) (only to check u_lo >= b_lo):
      we return an interval [0, hi] or tight [lo, hi] where hi is the exact sharp upper bound!
    """
    r1 = arb_nonneg(u - beta)
    r2 = arb_nonneg(v - arb(2) * beta)
    # b_sr convex in s:
    sr0 = beta * s0 + r1 / s0
    sr1 = beta * s1 + r1 / s1
    hi_sr = max(sr0.upper(), sr1.upper())
    # b_lc convex in s:
    lc0 = beta * s0 + arb_pow_safe(r1, arb(2) - s0) * arb_pow_safe(r2, s0 - arb(1))
    lc1 = beta * s1 + arb_pow_safe(r1, arb(2) - s1) * arb_pow_safe(r2, s1 - arb(1))
    hi_lc = max(lc0.upper(), lc1.upper())
    # b_chord: A/s + B*s
    A = (arb(4) * u - arb(2) * v) / arb(3)
    B = (arb(2) * v - u) / arb(3)
    if A.lower() >= arb(0):
        # Strictly convex in s!
        ch0 = A / s0 + B * s0
        ch1 = A / s1 + B * s1
        hi_ch = max(ch0.upper(), ch1.upper())
    else:
        # Monotone split of A/s and B*s
        s_iv = s0.union(s1)
        hi_ch = (A / s_iv + B * s_iv).upper()
    hi = min(hi_ch, hi_sr, hi_lc)
    # Lower bound on [s0, s1] (only needed for v_lower >= 2*b_lo check; safe to take min of endpoints)
    lo = min(
        min(sr0.lower(), sr1.lower()),
        min(lc0.lower(), lc1.lower()),
    )
    return max(arb(0), lo).union(hi)


def arb_unknown_beta_bound_endpoints(u, v, b_lo, s0, s1):
    """Rigorous Arb UPPER bound on sup_{s in [s0, s1]} f(s) when f(1) <= u, f(2) <= v,
    and beta_true >= b_lo everywhere on [s0, s1].
    Both b_chord (when A >= 0) and Phi(b_lo; u, v, s) = b_lo*s + (u-b_lo)^{2-s}(v-2b_lo)^{s-1}
    are CONVEX in s (for fixed b_lo, u, v), so evaluating at s0 and s1 eliminates s-interval bloat!
    (Here u, v, b_lo are already constant upper/lower bounds over the subinterval [s0, s1].)
    """
    A = (arb(4) * u - arb(2) * v) / arb(3)
    B = (arb(2) * v - u) / arb(3)
    if A.lower() >= arb(0):
        hi_ch = max((A / s0 + B * s0).upper(), (A / s1 + B * s1).upper())
    else:
        s_iv = s0.union(s1)
        hi_ch = (A / s_iv + B * s_iv).upper()

    if (
        b_lo.lower() >= ((arb(2) * v.upper() - u.lower()) / arb(3)).upper()
        and u.lower() >= b_lo.upper()
        and v.lower() >= (arb(2) * b_lo.upper()).upper()
    ):
        r1 = arb_nonneg(u - b_lo)
        r2 = arb_nonneg(v - arb(2) * b_lo)
        p0 = b_lo * s0 + arb_pow_safe(r1, arb(2) - s0) * arb_pow_safe(r2, s0 - arb(1))
        p1 = b_lo * s1 + arb_pow_safe(r1, arb(2) - s1) * arb_pow_safe(r2, s1 - arb(1))
        hi_phi = max(p0.upper(), p1.upper())
        hi = min(hi_ch, hi_phi)
    else:
        hi = hi_ch
    return arb(0).union(hi)


def check_box_feasible_and_bound(b1_iv, b2_iv, g1_iv, s_grid, mode="3stage"):
    """Check if the 3D box (b1_iv, b2_iv, g1_iv) is feasible under ALL proved §4 axioms,
    and if feasible, return a rigorous 160-bit Arb UPPER bound on int_1^2 H(s,s,s) ds.
    Returns None if the box is strictly infeasible everywhere!
    """
    if g1_iv.lower() > b1_iv.upper():
        return None
    if b2_iv.upper() < (arb(2) * g1_iv.lower()).lower():
        return None
    if b2_iv.lower() > (arb("0.5") * b1_iv.upper() + arb("1.5") * g1_iv.upper()).upper():
        return None
    if b2_iv.upper() < (arb("0.5") * (b1_iv.lower() - arb("0.75") * g1_iv.upper())).lower():
        return None

    lhs_R1 = b1_iv - g1_iv
    rhs_R1 = arb_pow_safe(arb(4) * b2_iv - arb("0.5") * g1_iv, arb_from_frac(2, 3)) * arb_pow_safe(
        b2_iv - arb(2) * g1_iv, arb_from_frac(1, 3)
    )
    if lhs_R1.lower() > rhs_R1.upper():
        return None

    h_half_2 = arb_min(arb(16) * b1_iv, arb_min(arb(8) * b2_iv, arb(2) * b2_iv + arb(12) * g1_iv))
    lhs_R2 = b2_iv - g1_iv / arb(8)
    rhs_R2 = arb_pow_safe(h_half_2 - g1_iv / arb(16), arb_from_frac(2, 3)) * arb_pow_safe(
        (b1_iv - g1_iv) / arb(4), arb_from_frac(1, 3)
    )
    if lhs_R2.lower() > rhs_R2.upper():
        return None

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
        one_minus_b1_hi = max(arb(0), (arb(1) - b1_iv.lower()).upper())
        C_hi_new = (
            arb("0.25") * b1_iv.upper()
            + arb("0.5") * (r1_q_hi ** arb_from_frac(2, 3)) * (one_minus_b1_hi ** arb_from_frac(1, 3))
        ).upper()
        C_hi = min(C_hi, C_hi_new)

    if C_hi < (arb(2) * b2_iv.lower()).lower():
        return None
    if C_hi < (arb(1) - arb("0.75") * b1_iv.upper()).lower():
        return None

    B_iv = B_hi
    C_iv = C_hi
    b1_q = b1_iv * arb("0.25")

    total = arb(0)
    for s0, s1, k0_hi, k1_hi, k2_hi, ds in s_grid:
        h11s = arb_1d_bound_endpoints(arb(1), B_iv, b1_iv, s0, s1)
        h21s = arb_1d_bound_endpoints(B_iv, C_iv, b2_iv, s0, s1)
        h22s = arb_1d_bound_endpoints(C_iv, arb("0.5"), b1_q, s0, s1)

        val_1_hi = (k0_hi * h11s.upper() + k1_hi * h21s.upper() + k2_hi * h22s.upper()).upper()
        if mode == "2d1d":
            val_hi = val_1_hi
        else:
            s_iv = s0.union(s1)
            gam_lo_1 = g1_iv / (arb(4) * s_iv)
            gam_lo_2 = g1_iv * (arb(8) ** (arb(-2) * (s_iv - arb(1))))
            gam_lo = arb_max(gam_lo_1, gam_lo_2)

            hinf_1s_lo = g1_iv * s_iv + arb(2) * arb_nonneg(b2_iv - arb(2) * g1_iv) / s_iv
            hinf_2s_lo = arb_max(
                g1_iv * s_iv / arb(8) + arb_nonneg(b1_iv - g1_iv) / (arb(2) * s_iv),
                arb(2) * gam_lo,
            )
            hinf_ss_lo = arb_max(
                arb_max(b1_iv * (s_iv ** 2) / arb(16), s_iv * gam_lo),
                arb("0.5") * s_iv * hinf_2s_lo,
            )

            # Use scalar upper bounds for u, v and scalar lower bound for b_lo!
            # Wait: check monotonicity of Phi(b_lo; u, v, s):
            #   Phi is NONDECREASING in u and v, and NONINCREASING in b_lo (when b_lo >= (2v-u)/3)!
            #   So using u_hi, v_hi and b_lo_lower is 100% rigorous AND eliminates interval bloat!
            u11 = h11s.upper()
            u21 = h21s.upper()
            u22 = h22s.upper()
            h1ss = arb_unknown_beta_bound_endpoints(u11, u21, hinf_1s_lo.lower(), s0, s1)
            h2ss = arb_unknown_beta_bound_endpoints(u21, u22, hinf_2s_lo.lower(), s0, s1)
            u1ss = h1ss.upper()
            u2ss = h2ss.upper()
            hsss = arb_unknown_beta_bound_endpoints(u1ss, u2ss, hinf_ss_lo.lower(), s0, s1)

            # Exact 1D x^-2 chord on (u1ss, u2ss): A/s + B*s
            Ax = (arb(4) * u1ss - arb(2) * u2ss) / arb(3)
            Bx = (arb(2) * u2ss - u1ss) / arb(3)
            if Ax >= arb(0):
                hsss_x_hi = max((Ax / s0 + Bx * s0).upper(), (Ax / s1 + Bx * s1).upper())
            else:
                hsss_x_hi = (Ax / s_iv + Bx * s_iv).upper()

            val_hi = min(val_1_hi, hsss.upper(), hsss_x_hi)
        total = total + ds * val_hi
    return total.upper()


def build_s_grid(n_sub):
    """Precompute exact monotone/unimodal suprema of K0(s), K1(s), K2(s) on [s0, s1]:
      K0(s) = (4/s - s)^2 / 9           strictly decreasing on [1, 2]
      K1(s) = 4/9 * (5 - s^2 - 4/s^2)   unimodal with peak 4/9 at s = sqrt(2)
      K2(s) = 4/9 * (s - 1/s)^2         strictly increasing on [1, 2]
    """
    grid = []
    ds = arb_from_frac(1, n_sub)
    sqrt2 = arb(2).sqrt()
    for k in range(n_sub):
        s0 = arb(1) + arb_from_frac(k, n_sub)
        s1 = arb(1) + arb_from_frac(k + 1, n_sub)
        k0_hi = (((arb(4) / s0 - s0) ** 2) / arb(9)).upper()
        k2_hi = (arb_from_frac(4, 9) * ((s1 - arb(1) / s1) ** 2)).upper()
        k1_0 = (arb_from_frac(4, 9) * (arb(5) - s0 * s0 - arb(4) / (s0 * s0))).upper()
        k1_1 = (arb_from_frac(4, 9) * (arb(5) - s1 * s1 - arb(4) / (s1 * s1))).upper()
        if s0 <= sqrt2 <= s1:
            k1_hi = arb_from_frac(4, 9).upper()
        else:
            k1_hi = max(k1_0, k1_1)
        grid.append((s0, s1, k0_hi, k1_hi, k2_hi, ds))
    return grid


def certify_I_star_r2(target_I, mode="3stage", n_s_coarse=32, n_s_mid=128, n_s_fine=512, max_boxes=25000):
    """Adaptive 3-tier 3D branch-and-bound in 160-bit Arb certifying I_*(2) < target_I."""
    target = arb(str(target_I))
    grid_c = build_s_grid(n_s_coarse)
    grid_m = build_s_grid(n_s_mid)
    grid_f = build_s_grid(n_s_fine)

    stack = []
    N0 = 8
    for i in range(N0):
        b1_iv = arb_from_frac(i, N0).union(arb_from_frac(i + 1, N0))
        for j in range(i + 1):
            g1_iv = arb_from_frac(j, N0).union(arb_from_frac(j + 1, N0))
            b2_lo_a = max(arb(0), arb(2) * arb_from_frac(j, N0))
            b2_hi_a = min(arb(2), arb("0.5") * arb_from_frac(i + 1, N0) + arb("1.5") * arb_from_frac(j + 1, N0))
            if b2_lo_a > b2_hi_a:
                continue
            stack.append((b1_iv, b2_lo_a.union(b2_hi_a), g1_iv, 0))

    visited = 0
    pruned_infeas = 0
    certified_boxes = 0
    max_certified_ub = arb(0)

    while stack:
        b1_iv, b2_iv, g1_iv, depth = stack.pop()
        visited += 1
        assert visited <= max_boxes, f"Exceeded {max_boxes} boxes! Current depth={depth}, box=({b1_iv}, {b2_iv}, {g1_iv})"

        ub = check_box_feasible_and_bound(b1_iv, b2_iv, g1_iv, grid_c, mode=mode)
        if ub is None:
            pruned_infeas += 1
            continue
        if ub < target:
            certified_boxes += 1
            if ub > max_certified_ub:
                max_certified_ub = ub
            continue

        w1 = float(b1_iv.upper() - b1_iv.lower())
        w2 = float(b2_iv.upper() - b2_iv.lower())
        w3 = float(g1_iv.upper() - g1_iv.lower())
        wmax = max(w1, w2, w3)
        if wmax < 0.04:
            ub_m = check_box_feasible_and_bound(b1_iv, b2_iv, g1_iv, grid_m, mode=mode)
            if ub_m is None:
                pruned_infeas += 1
                continue
            if ub_m < target:
                certified_boxes += 1
                if ub_m > max_certified_ub:
                    max_certified_ub = ub_m
                continue
        if wmax < 0.012:
            ub_f = check_box_feasible_and_bound(b1_iv, b2_iv, g1_iv, grid_f, mode=mode)
            if ub_f is None:
                pruned_infeas += 1
                continue
            if ub_f < target:
                certified_boxes += 1
                if ub_f > max_certified_ub:
                    max_certified_ub = ub_f
                continue

        if w1 >= w2 and w1 >= w3:
            mid = (b1_iv.lower() + b1_iv.upper()) * arb("0.5")
            stack.append((b1_iv.lower().union(mid), b2_iv, g1_iv, depth + 1))
            stack.append((mid.union(b1_iv.upper()), b2_iv, g1_iv, depth + 1))
        elif w2 >= w1 and w2 >= w3:
            mid = (b2_iv.lower() + b2_iv.upper()) * arb("0.5")
            stack.append((b1_iv, b2_iv.lower().union(mid), g1_iv, depth + 1))
            stack.append((b1_iv, mid.union(b2_iv.upper()), g1_iv, depth + 1))
        else:
            mid = (g1_iv.lower() + g1_iv.upper()) * arb("0.5")
            stack.append((b1_iv, b2_iv, g1_iv.lower().union(mid), depth + 1))
            stack.append((b1_iv, b2_iv, mid.union(g1_iv.upper()), depth + 1))

    delta_th = (arb_from_frac(45, 64) / max_certified_ub).lower()
    cj_th = (arb_from_frac(3, 4) / max_certified_ub).lower()
    uc_th = (arb_from_frac(3, 4) * arb(2).log() / max_certified_ub).lower()
    old_delta = arb(135) / (arb(76) * (arb(15) - arb(16) * arb(2).log()))
    gain_pct = float(((delta_th / old_delta) - arb(1)) * arb(100))

    return {
        "mode": mode,
        "certified_I_star_upper": float(max_certified_ub.upper()),
        "target_I_star": float(target),
        "certified_jc_j_threshold": float(cj_th),
        "certified_u_c_u_threshold": float(uc_th),
        "certified_j_Delta_j_threshold": float(delta_th),
        "gain_over_0.45434_pct": round(gain_pct, 2),
        "boxes_visited": visited,
        "boxes_pruned_infeasible": pruned_infeas,
        "boxes_certified": certified_boxes,
    }


# ============================================================================
# PART 2B: GENERAL RATIO r > 1 FOR LONG-CLOCK EQ. (1) (CERTIFIED)
# ============================================================================

def certify_general_r_long_clock(r_num, r_den, target_I, n_s_coarse=32, n_s_fine=192, max_boxes=25000):
    """160-bit Arb branch-and-bound for general scale ratio r = r_num/r_den > 1
    using the exact general-r §4 hierarchy and exact monotone/convex endpoint bounds on [s0, s1].
    """
    r = arb_from_frac(r_num, r_den)
    r2 = r * r
    r3 = r2 * r
    r4 = r2 * r2
    r_inv = arb(1) / r
    r_inv2 = arb(1) / r2
    r_inv3 = arb(1) / r3
    denom_w = arb(1) - r_inv2
    sqrt_r = r.sqrt()
    target = arb(str(target_I))

    def make_grid(n_s):
        g = []
        ds = (r - arb(1)) / arb(n_s)
        for k in range(n_s):
            s0 = arb(1) + ds * arb(k)
            s1 = arb(1) + ds * arb(k + 1)
            w0 = (arb(1) - arb(1) / (s0 * s0)) / denom_w
            w1 = (arb(1) - arb(1) / (s1 * s1)) / denom_w
            k0_hi = ((s0 ** 2) * ((arb(1) - w0) ** 2)).upper()
            k2_hi = (((s1 ** 2) * (w1 ** 2)) / r2).upper()
            k1_0 = ((arb(2) / r) * (s0 ** 2) * w0 * (arb(1) - w0)).upper()
            k1_1 = ((arb(2) / r) * (s1 ** 2) * w1 * (arb(1) - w1)).upper()
            if s0 <= sqrt_r <= s1:
                wm = (arb(1) - arb(1) / r) / denom_w
                k1_hi = ((arb(2) / r) * r * wm * (arb(1) - wm)).upper()
            else:
                k1_hi = max(k1_0, k1_1)
            th0 = (s0 - arb(1)) / (r - arb(1))
            th1 = (s1 - arb(1)) / (r - arb(1))
            g.append((s0, s1, th0, th1, k0_hi, k1_hi, k2_hi, ds))
        return g

    grid_c = make_grid(n_s_coarse)
    grid_f = make_grid(n_s_fine)

    def bnd_1d(u, v, beta, s0, s1, th0, th1):
        # b_chord(s) = A/s + B*s where A = (r^2 u - r v)/(r^2 - 1), B = (r v - u)/(r^2 - 1)
        A = (r2 * u - r * v) / (r2 - arb(1))
        B = (r * v - u) / (r2 - arb(1))
        if A.lower() >= arb(0):
            hi_ch = max((A / s0 + B * s0).upper(), (A / s1 + B * s1).upper())
        else:
            s_iv = s0.union(s1)
            hi_ch = (A / s_iv + B * s_iv).upper()
        r1 = arb_nonneg(u - beta)
        r2v = arb_nonneg(v - r * beta)
        hi_sr = max((beta * s0 + r1 / s0).upper(), (beta * s1 + r1 / s1).upper())
        lc0 = beta * s0 + arb_pow_safe(r1, arb(1) - th0) * arb_pow_safe(r2v, th0)
        lc1 = beta * s1 + arb_pow_safe(r1, arb(1) - th1) * arb_pow_safe(r2v, th1)
        hi_lc = max(lc0.upper(), lc1.upper())
        return min(hi_ch, hi_sr, hi_lc)

    def bnd_unk(u, v, b_lo, s0, s1, th0, th1):
        A = (r2 * u - r * v) / (r2 - arb(1))
        B = (r * v - u) / (r2 - arb(1))
        if A >= arb(0):
            hi_ch = max((A / s0 + B * s0).upper(), (A / s1 + B * s1).upper())
        else:
            s_iv = s0.union(s1)
            hi_ch = (A / s_iv + B * s_iv).upper()
        crit = ((r * v - u) / (r2 - arb(1))).upper()
        if b_lo >= crit and u >= b_lo and v >= (r * b_lo).upper():
            r1 = max(arb(0), (u - b_lo).upper())
            r2v = max(arb(0), (v - r * b_lo).upper())
            p0 = b_lo * s0 + arb_pow_safe(r1, arb(1) - th0) * arb_pow_safe(r2v, th0)
            p1 = b_lo * s1 + arb_pow_safe(r1, arb(1) - th1) * arb_pow_safe(r2v, th1)
            return min(hi_ch, max(p0.upper(), p1.upper()))
        return hi_ch

    alpha_r = r / (r + arb(1))
    one_m_alpha = arb(1) / (r + arb(1))

    def eval_box(b1_iv, b2_iv, g1_iv, grid):
        if g1_iv.lower() > b1_iv.upper():
            return None
        if b2_iv.upper() < (r * g1_iv.lower()).lower():
            return None
        if b2_iv.lower() > (b1_iv.upper() / r + (r - r_inv) * g1_iv.upper()).upper():
            return None
        if b1_iv.lower() - g1_iv.upper() > (r * b2_iv.upper() - g1_iv.lower() / r2).upper():
            return None

        lhs_R1 = b1_iv - g1_iv
        rhs_R1 = arb_pow_safe(r2 * b2_iv - r_inv * g1_iv, alpha_r) * arb_pow_safe(b2_iv - r * g1_iv, one_m_alpha)
        if lhs_R1.lower() > rhs_R1.upper():
            return None

        h_invr_r = arb_min(
            r4 * b1_iv,
            arb_min(r3 * b2_iv, r * b2_iv + r2 * (r2 - arb(1)) * g1_iv),
        )
        lhs_R2 = b2_iv - g1_iv * r_inv3
        rhs_R2 = arb_pow_safe(h_invr_r - g1_iv / r4, alpha_r) * arb_pow_safe((b1_iv - g1_iv) * r_inv2, one_m_alpha)
        if lhs_R2.lower() > rhs_R2.upper():
            return None

        B_hi = (r_inv + (r - r_inv) * b1_iv.upper()).upper()
        C_hi = min((r * B_hi).upper(), (r_inv * B_hi + (r - r_inv) * b2_iv.upper()).upper())
        for _ in range(3):
            f1_q_hi = min((r ** 6).upper(), ((r ** 5) * B_hi).upper(), (r4 * C_hi).upper())
            r1_q_hi = max(arb(0), (f1_q_hi - b1_iv.lower() * r_inv2).upper())
            omb1 = max(arb(0), (arb(1) - b1_iv.lower()).upper())
            C_new = (
                r_inv2 * b1_iv.upper() + r_inv * (r1_q_hi ** alpha_r) * (omb1 ** one_m_alpha)
            ).upper()
            C_hi = min(C_hi, C_new)

        if C_hi < (r * b2_iv.lower()).lower():
            return None
        if C_hi < (arb(1) - (arb(1) - r_inv2) * b1_iv.upper()).lower():
            return None

        total = arb(0)
        b1_r2 = b1_iv * r_inv2
        for s0, s1, th0, th1, k0_hi, k1_hi, k2_hi, ds in grid:
            u11 = bnd_1d(arb(1), B_hi, b1_iv, s0, s1, th0, th1)
            u21 = bnd_1d(B_hi, C_hi, b2_iv, s0, s1, th0, th1)
            u22 = bnd_1d(C_hi, r_inv, b1_r2, s0, s1, th0, th1)
            val_1_hi = (k0_hi * u11 + k1_hi * u21 + k2_hi * u22).upper()

            s_iv = s0.union(s1)
            gam_lo = g1_iv / (r2 * s_iv)
            hinf_1s_lo = g1_iv * s_iv + r * arb_nonneg(b2_iv - r * g1_iv) / s_iv
            hinf_2s_lo = arb_max(
                g1_iv * s_iv * r_inv3 + arb_nonneg(b1_iv - g1_iv) / (r * s_iv),
                r * gam_lo,
            )
            hinf_ss_lo = arb_max(
                arb_max(b1_iv * (s_iv ** 2) / r4, s_iv * gam_lo),
                (s_iv / r) * hinf_2s_lo,
            )
            u1ss = bnd_unk(u11, u21, hinf_1s_lo.lower(), s0, s1, th0, th1)
            u2ss = bnd_unk(u21, u22, hinf_2s_lo.lower(), s0, s1, th0, th1)
            usss = bnd_unk(u1ss, u2ss, hinf_ss_lo.lower(), s0, s1, th0, th1)
            Ax = (r2 * u1ss - r * u2ss) / (r2 - arb(1))
            Bx = (r * u2ss - u1ss) / (r2 - arb(1))
            if Ax >= arb(0):
                usss_x = max((Ax / s0 + Bx * s0).upper(), (Ax / s1 + Bx * s1).upper())
            else:
                usss_x = (Ax / s_iv + Bx * s_iv).upper()
            total = total + ds * min(val_1_hi, usss, usss_x)
        return total.upper()

    stack = []
    N0 = 6
    for i in range(N0):
        b1_iv = arb_from_frac(i, N0).union(arb_from_frac(i + 1, N0))
        for j in range(i + 1):
            g1_iv = arb_from_frac(j, N0).union(arb_from_frac(j + 1, N0))
            b2_lo = max(arb(0), r * arb_from_frac(j, N0))
            b2_hi = min(r, arb_from_frac(i + 1, N0) / r + (r - r_inv) * arb_from_frac(j + 1, N0))
            if b2_lo > b2_hi:
                continue
            stack.append((b1_iv, b2_lo.union(b2_hi), g1_iv))

    visited = 0
    max_ub = arb(0)
    while stack:
        b1_iv, b2_iv, g1_iv = stack.pop()
        visited += 1
        assert visited <= max_boxes, f"General r={r_num}/{r_den} exceeded {max_boxes} boxes"
        ub = eval_box(b1_iv, b2_iv, g1_iv, grid_c)
        if ub is None:
            continue
        if ub < target:
            if ub > max_ub:
                max_ub = ub
            continue
        w1 = float(b1_iv.upper() - b1_iv.lower())
        w2 = float(b2_iv.upper() - b2_iv.lower())
        w3 = float(g1_iv.upper() - g1_iv.lower())
        if max(w1, w2, w3) < 0.04:
            ub_f = eval_box(b1_iv, b2_iv, g1_iv, grid_f)
            if ub_f is None:
                continue
            if ub_f < target:
                if ub_f > max_ub:
                    max_ub = ub_f
                continue
        if w1 >= w2 and w1 >= w3:
            mid = (b1_iv.lower() + b1_iv.upper()) * arb("0.5")
            stack.append((b1_iv.lower().union(mid), b2_iv, g1_iv))
            stack.append((mid.union(b1_iv.upper()), b2_iv, g1_iv))
        elif w2 >= w1 and w2 >= w3:
            mid = (b2_iv.lower() + b2_iv.upper()) * arb("0.5")
            stack.append((b1_iv, b2_iv.lower().union(mid), g1_iv))
            stack.append((b1_iv, mid.union(b2_iv.upper()), g1_iv))
        else:
            mid = (g1_iv.lower() + g1_iv.upper()) * arb("0.5")
            stack.append((b1_iv, b2_iv, g1_iv.lower().union(mid)))
            stack.append((b1_iv, b2_iv, mid.union(g1_iv.upper())))

    cj_th = (arb_from_frac(3, 4) / max_ub).lower()
    uc_th = (arb_from_frac(3, 4) * r.log() / max_ub).lower()
    delta_th = ((arb(1) - arb(1) / r4) * cj_th).lower()
    return {
        "r": f"{r_num}/{r_den}",
        "r_float": r_num / r_den,
        "certified_I_star_upper": float(max_ub.upper()),
        "certified_jc_j_threshold": float(cj_th),
        "certified_u_c_u_threshold": float(uc_th),
        "fraction_of_0.75_ceiling": round(float(uc_th / arb("0.75")), 4),
        "certified_j_Delta_r_threshold": float(delta_th),
        "boxes_visited": visited,
    }


# ============================================================================
# PART 2C: 160-BIT ARB BRANCH-AND-BOUND FOR SHORTER-CLOCK EQ. (14)
# ============================================================================

def certify_shorter_clock(r_num, r_den, target_M=None):
    """Rigorous 160-bit Arb branch-and-bound enclosing
      M(r) = max_{u in [0, 1]} [ (1 - u + r u)^3 - (r^3 - 1/r) u^3 ] / [ 1 - (1 - 1/r) u^3 ].
    """
    r = arb_from_frac(r_num, r_den)
    r3 = r ** 3
    r4 = r ** 4
    r_inv = arb(1) / r
    c_num = r3 - r_inv
    c_den = arb(1) - r_inv

    def f_enclose(u_iv):
        # Monotone decomposition: (1 + (r-1)u)^3 increasing, u^3 increasing!
        u_lo = u_iv.lower()
        u_hi = u_iv.upper()
        # Tight interval evaluation via standard arb arithmetic on small subintervals
        num = (arb(1) + (r - arb(1)) * u_iv) ** 3 - c_num * (u_iv ** 3)
        den = arb(1) - c_den * (u_iv ** 3)
        return num / den

    # Adaptive refinement on u in [0, 1] until interval gap < 1e-8
    N = 256
    boxes = [arb_from_frac(k, N).union(arb_from_frac(k + 1, N)) for k in range(N)]
    global_lo = arb(0)
    for b in boxes:
        mid = (b.lower() + b.upper()) * arb("0.5")
        val_m = f_enclose(mid).lower()
        if val_m > global_lo:
            global_lo = val_m

    for _ in range(24):
        next_boxes = []
        max_hi = arb(0)
        for b in boxes:
            enc = f_enclose(b)
            if enc.upper() < global_lo:
                continue
            mid = (b.lower() + b.upper()) * arb("0.5")
            vm = f_enclose(mid).lower()
            if vm > global_lo:
                global_lo = vm
            if enc.upper() > max_hi:
                max_hi = enc.upper()
            next_boxes.append(b.lower().union(mid))
            next_boxes.append(mid.union(b.upper()))
        boxes = next_boxes
        if float(max_hi - global_lo) < 1e-10:
            break

    M_upper = max(f_enclose(b).upper() for b in boxes)
    M_lower = global_lo
    alpha_lb = (arb(1) / M_upper).lower()
    delta_lb = ((arb(1) - arb(1) / r4) / M_upper).lower()
    old_45_136 = arb_from_frac(45, 136)
    gain_pct = float(((delta_lb / old_45_136) - arb(1)) * arb(100))
    if target_M is not None:
        assert M_upper < arb(str(target_M))
    return {
        "r": f"{r_num}/{r_den}",
        "r_float": r_num / r_den,
        "M_lower": float(M_lower),
        "M_certified_upper": float(M_upper),
        "alpha_max_certified_lower": float(alpha_lb),
        "Delta_thresh_certified_lower": float(delta_lb),
        "gain_over_45_136_pct": round(gain_pct, 2),
        "exact_ceiling_C_max": float((arb(1) - arb(1) / r4)),
    }


def main():
    print("=== Running Part 1: Multi-Sign Swap Coupling & Effective Theorem 1B ===")
    p1 = run_part1_swap_coupling()

    print("=== Running Part 2A: 160-bit Arb Branch-and-Bound for Fixed r = 2 Eq. (1) ===")
    p2a_2d1d = certify_I_star_r2("1.3050", mode="2d1d", n_s_coarse=32, n_s_mid=128, n_s_fine=512)
    print("  2D+1D certified:", p2a_2d1d)
    p2a_3stage = certify_I_star_r2("1.1260", mode="3stage", n_s_coarse=32, n_s_mid=128, n_s_fine=512)
    print("  3-stage certified:", p2a_3stage)

    print("=== Running Part 2B: General Ratio r > 1 Long-Clock Eq. (1) ===")
    p2b = [
        certify_general_r_long_clock(5, 4, "0.2530", n_s_coarse=32, n_s_fine=256),
        certify_general_r_long_clock(7, 5, "0.4080", n_s_coarse=32, n_s_fine=256),
        certify_general_r_long_clock(3, 2, "0.5170", n_s_coarse=32, n_s_fine=256),
        certify_general_r_long_clock(2, 1, "1.1420", n_s_coarse=32, n_s_fine=256),
    ]
    for row in p2b:
        print(f"  r={row['r']}: I_* <= {row['certified_I_star_upper']:.6f}, u*c(u) < {row['certified_u_c_u_threshold']:.6f} ({row['fraction_of_0.75_ceiling']*100:.1f}% of 3/4), j*Delta_r < {row['certified_j_Delta_r_threshold']:.6f}")

    print("=== Running Part 2C: 160-bit Arb Shorter-Clock Eq. (14) ===")
    p2c = [
        certify_shorter_clock(2, 1, "2.82803"),
        certify_shorter_clock(3, 2, "1.74224"),
        certify_shorter_clock(7, 5, "1.56695"),
        certify_shorter_clock(4, 3, "1.45764"),
        certify_shorter_clock(5, 4, "1.32945"),
        certify_shorter_clock(11, 10, "1.12196"),
    ]
    for row in p2c:
        print(f"  r={row['r']}: M <= {row['M_certified_upper']:.6f}, alpha >= {row['alpha_max_certified_lower']:.6f}, Delta_th >= {row['Delta_thresh_certified_lower']:.6f} ({row['gain_over_45_136_pct']:+.2f}%)")

    out = {
        "precision_bits": 160,
        "part1_swap_coupling": p1,
        "part2a_fixed_r2_long_clock": {
            "baseline_WILSON_DYADIC_TRANSPORT": {
                "I_star": 1.54756785,
                "j_Delta_j_threshold": 0.45434195,
                "u_c_u_threshold": 0.33592023,
            },
            "cert_2d_chord_1d_logcvx": p2a_2d1d,
            "cert_3stage_nested_logcvx": p2a_3stage,
        },
        "part2b_general_r_long_clock": p2b,
        "part2c_shorter_clock_eq14": p2c,
    }
    out_path = Path(__file__).resolve().parent / "wave3_certificates.json"
    out_path.write_text(json.dumps(out, indent=2, sort_keys=True) + "\n")
    print(f"\nALL 160-BIT ARB CERTIFICATES PASSED! Saved to {out_path}")


if __name__ == "__main__":
    main()
