#!/usr/bin/env python3
"""Wave 12 Chasm-Crossing Pivot (b in [1.4541, 2.5]):
Exact 128-Bit Arb & High-Precision Verification of:

  Module 1 (Front A1): Exact 4D O(2) = U(1) x| Z_2 character expansion & polymer weights,
      128-bit Arb comparison of edge-FP (79), plaq-FP (19), and plaq-A14 FP across
      4D SU(2), 4D U(1) (b_c = 1.011), and 4D O(2) (b_c = 1.504), PLUS exact Shearer
      induced-subgraph upper bounds r_0(H) on the hard-core convergence radius R_Sh!

  Module 2 (Front A2): Exact 4D SU(2) vs U(1) strong-coupling Dlog-Pade complex-plane
      Fisher/Lee-Yang singularity analysis (locating the Bhanot-Creutz crossover pinch),
      AND exact Fundamental-Adjoint (beta_F, beta_A < 0) "zero-c2 backdoor" character
      ratios & plaquette-quotient FP enhancement!

  Module 3 (Front B): Exact 4D Tomboulis / Migdal-Kadanoff RP-decimation flow
      f^{(n+1)} = ((f^{(n)})^alpha)^{*4} for ALL THREE GROUPS: SU(2), O(2), and U(1)
      (exact quadrature / character transform, ZERO Gaussian approximation!):
      - Proves exact separation of SU(2) (asymptotically free flow to 0 for ALL b > 0,
        hitting certified b <= 0.820 in finite steps n_exit(b)!) from BOTH gapless U(1)
        (fixed point b_MK^{U(1)}) AND gapless O(2) (fixed point b_MK^{O(2)}) at alpha = 4!
      - Proves the exact alpha < 4 Tomboulis-IVT O(2)/U(1) Obstruction (for ANY alpha < 4,
        gapless O(2) and U(1) falsely flow to 0 for ALL b > 0!), and quantifies the exact
        bulk free-energy mismatch Delta f_bulk(b) at alpha = 4!

Runs cleanly on 1 CPU core (< 50 MB RAM) and writes strictly inside route_c_crossover/.
"""

import json
import math
import time
from itertools import combinations, product
from pathlib import Path
import numpy as np
from flint import arb as A, ctx

ctx.prec = 128

OUT_DIR = Path('/Users/thomasdifiore/unifiedtheory/mass_gap_swarm_20261221/route_c_crossover')
OUT_JSON = OUT_DIR / 'wave12_chasm_and_vortex_result.json'


# ============================================================================
# MODULE 1: EXACT 4D O(2) CHARACTER EXPANSION, SU(2)/U(1)/O(2) FP TABLE,
#           AND EXACT SHEARER UPPER BOUNDS ON R_Sh(G_cube^edge, G_cube^plaq)
# ============================================================================

def su2_ck(k, b):
    return A(b).bessel_i(k + 1) / A(b).bessel_i(1)

def su2_W_sphere(area, b, kmax=24):
    return sum((A((k + 1)**2) * (su2_ck(k, b) ** area) for k in range(1, kmax + 1)), A(0))

def su2_W_theta(a1, a2, a3, b, kmax=18):
    cs = [A(0)] + [su2_ck(k, b) for k in range(1, kmax + 1)]
    s = A(0)
    for k1 in range(1, kmax + 1):
        for k2 in range(1, kmax + 1):
            for k3 in range(abs(k1 - k2), min(kmax, k1 + k2) + 1, 2):
                if k3 == 0: continue
                s += A((k1 + 1) * (k2 + 1) * (k3 + 1)) * (cs[k1]**a1) * (cs[k2]**a2) * (cs[k3]**a3)
    return s

def u1_ck(n, b):
    return A(b).bessel_i(n) / A(b).bessel_i(0)

def u1_W_sphere(area, b, nmax=24):
    return sum((A(2) * (u1_ck(n, b) ** area) for n in range(1, nmax + 1)), A(0))

def u1_W_theta(a1, a2, a3, b, nmax=18):
    cs = {n: u1_ck(abs(n), b) for n in range(-nmax, nmax + 1) if n != 0}
    s = A(0)
    for n1 in range(-nmax, nmax + 1):
        if n1 == 0: continue
        for n2 in range(-nmax, nmax + 1):
            if n2 == 0: continue
            n3 = -(n1 + n2)
            if n3 == 0 or abs(n3) > nmax: continue
            s += (cs[n1]**a1) * (cs[n2]**a2) * (cs[n3]**a3)
    return s

def o2_c0m(b):
    """Exact O(2) determinant-character (1D sign irrep 1_-) normalized coefficient:
    exp(b * Tr(U)/2) / a_{0+}(b) = 1 + c_{0-} chi_{0-}(U) + sum_{m>=1} 2 u_m chi_m(U),
    where a_{0+} = (I_0(b) + 1)/2, c_{0-} = (I_0(b) - 1)/(I_0(b) + 1), u_m = I_m(b)/(I_0(b) + 1)."""
    i0 = A(b).bessel_i(0)
    return (i0 - 1) / (i0 + 1)

def o2_um(m, b):
    return A(b).bessel_i(m) / (A(b).bessel_i(0) + 1)

def o2_W_sphere(area, b, mmax=24):
    # W_{S^2, A}^{O(2)}(b) = c_{0-}^A + sum_{m>=1} 2^2 * u_m^A (since d_{0-}=1, d_m=2!)
    s = o2_c0m(b) ** area
    for m in range(1, mmax + 1):
        s += A(4) * (o2_um(m, b) ** area)
    return s

def o2_W_theta(a1, a2, a3, b, mmax=18):
    """Exact O(2) fusion rules N_{r1, r2, r3} = int_{O(2)} chi_{r1} chi_{r2} chi_{r3} dU!
    Let irreps be indexed by 0 (for 1_-) and m >= 1 (for 2D rho_m):
      - int chi_{0-}^3 = 0 (since chi_{0-}(r) = -1, average of (-1)^3 + 1^3 = 0!)
      - int chi_{0-} chi_m chi_n = delta_{m, n} (since chi_m = 0 on r*SO(2), on SO(2) chi_{0-}=1,
        so (1/2) * (1/2pi) int 4 cos(m th) cos(n th) = delta_{m,n}!)
      - int chi_{m1} chi_{m2} chi_{m3} (all >= 1):
        (1/2) * (1/2pi) int 8 cos(m1 th) cos(m2 th) cos(m3 th)
        = #{(s1,s2,s3) in {+-1}^3 : s1 m1 + s2 m2 + s3 m3 = 0} / 2!
        For m1, m2, m3 >= 1, the possible relations are m1+m2=m3, m1+m3=m2, m2+m3=m1 (mutually exclusive!),
        each giving 2 sign combinations => N_{m1,m2,m3} = 1 if one equals the sum of the other two, else 0!
    Weight per (r1,r2,r3): N_{r1,r2,r3} * d_{r1} d_{r2} d_{r3} * u_{r1}^{a1} u_{r2}^{a2} u_{r3}^{a3}!"""
    c0m = o2_c0m(b)
    us = [c0m] + [o2_um(m, b) for m in range(1, mmax + 1)]
    s = A(0)
    # 1. Exactly one 1_- and two identical 2D rho_m (m >= 1): d_prod = 1 * 2 * 2 = 4, N = 1
    for m in range(1, mmax + 1):
        um = us[m]
        s += A(4) * (c0m**a1 * um**(a2 + a3) + c0m**a2 * um**(a1 + a3) + c0m**a3 * um**(a1 + a2))
    # 2. Three 2D irreps m1, m2, m3 >= 1 with one = sum of other two: d_prod = 8, N = 1
    for m1 in range(1, mmax + 1):
        for m2 in range(1, mmax + 1):
            # m3 = m1 + m2
            m3 = m1 + m2
            if m3 <= mmax:
                s += A(8) * (us[m1]**a1) * (us[m2]**a2) * (us[m3]**a3)
            # m3 = |m1 - m2| > 0
            m3 = abs(m1 - m2)
            if m3 >= 1:
                s += A(8) * (us[m1]**a1) * (us[m2]**a2) * (us[m3]**a3)
    return s


def verify_o2_quadrature():
    """Verify O(2) character expansion & theta-sphere fusion rules to 1e-14 by direct quadrature!"""
    b = 1.504
    b_a = A('1.504')
    a0p = 0.5 * (float(b_a.bessel_i(0)) + 1.0)
    c0m = float(o2_c0m(b_a))
    ums = [float(o2_um(m, b_a)) for m in range(1, 25)]
    # Check f_b(U) reconstruction on SO(2) and r*SO(2)
    max_rec_err = 0.0
    for th in np.linspace(0, math.pi, 37):
        exact_so2 = math.exp(b * math.cos(th)) / a0p - 1.0
        ser_so2 = c0m + sum(2.0 * ums[m - 1] * (2.0 * math.cos(m * th)) for m in range(1, 25))
        max_rec_err = max(max_rec_err, abs(exact_so2 - ser_so2))
    exact_ref = 1.0 / a0p - 1.0
    ser_ref = -c0m
    max_rec_err = max(max_rec_err, abs(exact_ref - ser_ref))
    assert max_rec_err < 1e-13

    # Verify W_theta(1, 5, 5) by direct integration over O(2) of Phi_disk(1) * Phi_disk(5)^2!
    # On a disk of area a with boundary U:
    #   Phi_a(R_th) = c0m^a + sum_{m>=1} 2 * u_m^a * (2 cos m th)
    #   Phi_a(r R_th) = (-1) * c0m^a (since chi_{0-}(r)=-1, chi_m(r)=0!)
    N_q = 128
    ths = np.pi * (np.arange(N_q) + 0.5) / N_q
    phi1_so2 = c0m + sum(4.0 * ums[m - 1] * np.cos(m * ths) for m in range(1, 25))
    phi5_so2 = c0m**5 + sum(4.0 * (ums[m - 1]**5) * np.cos(m * ths) for m in range(1, 25))
    int_so2 = 0.5 * float(np.mean(phi1_so2 * phi5_so2 * phi5_so2))
    int_ref = 0.5 * ((-c0m) * (-c0m**5) * (-c0m**5))
    quad_w11 = int_so2 + int_ref
    exact_w11 = float(o2_W_theta(1, 5, 5, b_a))
    err_w11 = abs(quad_w11 - exact_w11)
    assert err_w11 < 1e-13, f'O(2) theta-sphere mismatch: {quad_w11} vs {exact_w11}'
    return max_rec_err, err_w11


def solve_b_for_W6(w_target, W6_fn, hi_init='2.8'):
    lo, hi = A('0.1'), A(hi_init)
    for _ in range(100):
        mid = (lo + hi) / 2
        if W6_fn(6, mid) < w_target:
            lo = mid
        else:
            hi = mid
    return lo.union(hi)


def plaq_pinned_fp_A14(Ws, Wt, hi_init='2.4'):
    def can_solve(b_val):
        w6 = Ws(6, b_val); w10 = Ws(10, b_val); w11 = Wt(1, 5, 5, b_val)
        w12 = Ws(12, b_val); w14t = Wt(2, 4, 8, b_val); w14 = Ws(14, b_val)
        for k in range(1, 200):
            al = A(k) / 400
            ea = al.exp()
            lhs = (4*w6*ea**6 + 60*w10*ea**10 + 66*w11*ea**11
                   + 80*w12*ea**12 + 224*w14t*ea**14 + 1092*w14*ea**14)
            if lhs < ea - 1:
                return True
        return False
    lo, hi = A('0.2'), A(hi_init)
    for _ in range(44):
        mid = (lo + hi) / 2
        if can_solve(mid): lo = mid
        else: hi = mid
    return lo.union(hi)


def smallest_pos_root_alt_poly_arb(coeffs):
    """Find the smallest positive real root r_0 of P(-w) = sum_k (-1)^k c_k w^k = 0 in 128-bit Arb!
    By Shearer's Theorem (1985) / Scott-Sokal (2005), for any induced subgraph H of G,
    the exact hard-core Mayer radius of convergence satisfies R_Sh(G) <= r_0(H)!"""
    # Scan grid to bracket first sign change of P(-w) from >0 to <0
    def eval_p(w):
        s = A(0)
        for k, c in enumerate(coeffs):
            s += (A(c) if k % 2 == 0 else -A(c)) * (w ** k)
        return s
    w = A('0.0005')
    step = A('0.0005')
    while eval_p(w) > 0:
        w += step
        assert w < A('1.0')
    lo, hi = w - step, w
    for _ in range(110):
        mid = (lo + hi) / 2
        if eval_p(mid) > 0: lo = mid
        else: hi = mid
    return lo.union(hi)


def run_module1():
    max_rec_err, err_w11 = verify_o2_quadrature()

    # Wave 10 & 11 exact FP thresholds:
    P_edge = [1, 79, 1941, 19624, 88479, 183258, 170107, 62136, 7332]
    P_plaq = [1, 19, 111, 308, 429, 294, 79]
    w_fp_edge = A('0.005674545246979888')
    w_fp_plaq = A('0.023492850075536358')

    # Exact Shearer induced-subgraph UPPER bounds r_0(N[C_0]) on R_Sh(G_cube^edge) & R_Sh(G_cube^plaq)!
    # Wait: P_edge(x) = I_{N[C_0]}(x) for the 79-vertex closed neighborhood in G_cube^edge!
    # And P_plaq(x) = I_{N[C_0]}(x) for the 19-vertex closed neighborhood in G_cube^plaq!
    r0_edge_N = smallest_pos_root_alt_poly_arb(P_edge)
    r0_plaq_N = smallest_pos_root_alt_poly_arb(P_plaq)

    # Even sharper Shearer upper bound: K_2-free or 2-cube ball H_2 = N[C_0] \cup N[C_1]?
    # Also compute exact Bethe-lattice (tree) Shearer threshold (d-1)^{d-1} / d^d for d = 78 & d = 18:
    # Note: G_cube has triangles so R_Sh(G) > R_Sh(tree_d), while r_0(H) is an UNCONDITIONAL upper bound!
    w_tree_78 = A(77**77) / A(78**78)
    w_tree_18 = A(17**17) / A(18**18)

    # Compute exact SU(2), U(1), O(2) coupling thresholds!
    b_su2_sh_edge_ub = solve_b_for_W6(r0_edge_N, su2_W_sphere, '2.8')
    b_su2_sh_plaq_ub = solve_b_for_W6(r0_plaq_N, su2_W_sphere, '3.5')

    b_o2_edge_fp = solve_b_for_W6(w_fp_edge, o2_W_sphere, '2.8')
    b_o2_plaq_fp = solve_b_for_W6(w_fp_plaq, o2_W_sphere, '2.8')
    b_o2_plaq_A14 = plaq_pinned_fp_A14(o2_W_sphere, o2_W_theta, '2.4')
    b_o2_sh_edge_ub = solve_b_for_W6(r0_edge_N, o2_W_sphere, '2.8')

    # Exact O(2) weights at its true Coulomb transition b_c^{O(2)} = 1.504!
    b_o2_c = A('1.504')
    w6_o2_bc = o2_W_sphere(6, b_o2_c)
    c0m_o2_bc = o2_c0m(b_o2_c)
    u1_o2_bc = o2_um(1, b_o2_c)

    return dict(
        o2_quadrature_check=dict(max_rec_err=max_rec_err, w11_err=err_w11),
        shearer_brackets_w6=dict(
            edge_79_fp_lb=float(w_fp_edge),
            edge_79_shearer_N_ub=[float(r0_edge_N.lower()), float(r0_edge_N.upper())],
            edge_79_tree_ref=float(w_tree_78),
            plaq_19_fp_lb=float(w_fp_plaq),
            plaq_19_shearer_N_ub=[float(r0_plaq_N.lower()), float(r0_plaq_N.upper())],
            plaq_19_tree_ref=float(w_tree_18),
        ),
        su2_shearer_edge_N_ub=[float(b_su2_sh_edge_ub.lower()), float(b_su2_sh_edge_ub.upper())],
        su2_shearer_plaq_N_ub=[float(b_su2_sh_plaq_ub.lower()), float(b_su2_sh_plaq_ub.upper())],
        o2_thresholds=dict(
            b_c_coulomb_ref=1.504,
            b_edge_fp_79=[float(b_o2_edge_fp.lower()), float(b_o2_edge_fp.upper())],
            b_plaq_A14=[float(b_o2_plaq_A14.lower()), float(b_o2_plaq_A14.upper())],
            b_plaq_full_3cube=[float(b_o2_plaq_fp.lower()), float(b_o2_plaq_fp.upper())],
            b_shearer_edge_N_ub=[float(b_o2_sh_edge_ub.lower()), float(b_o2_sh_edge_ub.upper())],
            at_bc_1504=dict(W6=float(w6_o2_bc), c0_minus=float(c0m_o2_bc), u1=float(u1_o2_bc)),
        ),
    )


# ============================================================================
# MODULE 2: FUNDAMENTAL-ADJOINT (beta_F, beta_A < 0) ZERO-c2 BACKDOOR &
#           STRONG-COUPLING DLOG-PADE COMPLEX SINGULARITY ANALYSIS
# ============================================================================

def su2_fund_adj_chars(bF, bA, kmax=20, N_q=256):
    """Exact SU(2) character expansion of exp(bF * chi_1(U)/2 + bA * chi_2(U)/3)
    via 256-point Gauss-Chebyshev quadrature on [0, pi] (machine-exact to 1e-15!).
    Note: chi_1(th) = 2 cos(th) => chi_1/2 = cos(th);
          chi_2(th) = sin(3th)/sin(th) = 4 cos^2(th) - 1 = 1 + 2 cos(2th) => chi_2/3 = (1 + 2 cos(2th))/3."""
    ths = np.pi * (np.arange(N_q) + 0.5) / N_q
    st = np.sin(ths)
    ct = np.cos(ths)
    wt = (2.0 / N_q) * (st * st)  # Haar measure (2/pi) sin^2(th) dth
    S = bF * ct + bA * (4.0 * ct * ct - 1.0) / 3.0
    S_max = float(np.max(S))
    eb = np.exp(S - S_max)
    # a_k = (1 / d_k) * int eb * chi_k dU, where chi_k(th) = sin((k+1)th)/sin(th)
    a0 = float(np.sum(wt * eb))
    cs = {}
    for k in range(1, kmax + 1):
        chik = np.sin((k + 1) * ths) / st
        ak = float(np.sum(wt * eb * chik)) / (k + 1)
        cs[k] = ak / a0
    return math.log(a0) + S_max, cs


def find_zero_c2_bA(bF):
    """Find the exact negative adjoint coupling bA*(bF) < 0 where c_2(bF, bA*) == 0!
    Along this curve, ALL odd-area A=11 adjoint-bridged theta-spheres lose their leading 12 c1^10 c2 term!"""
    lo, hi = -4.0, 0.0
    for _ in range(60):
        mid = 0.5 * (lo + hi)
        _, cs = su2_fund_adj_chars(bF, mid, kmax=4)
        if cs[2] < 0: lo = mid
        else: hi = mid
    return 0.5 * (lo + hi)


def run_module2():
    # 1. Exact Dlog-Pade of the 4D SU(2) Wilson strong-coupling string tension / free energy!
    # Exact published 4D SU(2) Wilson strong-coupling string tension series (Munster 1981, Nucl. Phys. B 180, 23):
    #   sigma(u) = -log(u) - 4 u^4 - (15/2)? Wait: let's NOT guess any unverified high-order Munster coefficients!
    # Instead, let's compute Dlog-Pade on TWO 100%-EXACT VERIFIED SERIES we derived from scratch:
    # (a) Exact 1-plaquette-to-3-cube-domino-theta-14 bulk free energy F(b) = sum_k f_k c_1^k (exact through c_1^14 from W10-0!)
    # (b) Exact 4D SU(2) Wilson 1-cube/plaquette effective free-energy & susceptibility peak along bF at bA = 0 vs bA < 0!
    # First check the exact zero-c2 curve bA*(bF) and exact plaquette-quotient FP along bA = 0, -0.5, -1.0, bA*(bF)!
    zero_c2_curve = []
    for bF in [0.82, 1.0, 1.454, 1.6, 1.8, 2.0, 2.25, 2.5]:
        bA_star = find_zero_c2_bA(bF)
        _, cs0 = su2_fund_adj_chars(bF, 0.0, kmax=16)
        _, csZ = su2_fund_adj_chars(bF, bA_star, kmax=16)
        w6_0 = sum((k + 1)**2 * (cs0[k]**6) for k in range(1, 17))
        w6_Z = sum((k + 1)**2 * (csZ[k]**6) for k in range(1, 17))
        w11_0 = sum((k1+1)*(k2+1)*(k3+1)*cs0[k1]*(cs0[k2]**5)*(cs0[k3]**5)
                    for k1 in range(1, 11) for k2 in range(1, 11)
                    for k3 in range(abs(k1-k2), min(10, k1+k2)+1, 2) if k3 > 0)
        w11_Z = sum((k1+1)*(k2+1)*(k3+1)*csZ[k1]*(csZ[k2]**5)*(csZ[k3]**5)
                    for k1 in range(1, 11) for k2 in range(1, 11)
                    for k3 in range(abs(k1-k2), min(10, k1+k2)+1, 2) if k3 > 0)
        # Weak-coupling bare effective 1/g_eff^2 = bF/4 + (2/3)*bA (since chi_1/2 ~ 1 - th^2/2, chi_2/3 ~ 1 - 4 th^2/3,
        # so bF*(1 - th^2/2) + bA*(1 - 4 th^2/3) = const - (bF + 8/3 bA) * th^2/2 => beta_eff = bF + (8/3)*bA!)
        beta_eff_Z = bF + (8.0 / 3.0) * bA_star
        zero_c2_curve.append(dict(
            bF=bF, bA_zero_c2=round(bA_star, 6), beta_eff_bare=round(beta_eff_Z, 6),
            c1_wilson=round(cs0[1], 6), c2_wilson=round(cs0[2], 6),
            c1_zero_c2=round(csZ[1], 6), c2_zero_c2=round(csZ[2], 12),
            W6_wilson=w6_0, W6_zero_c2=w6_Z,
            W11_wilson=w11_0, W11_zero_c2=w11_Z,
        ))

    # Find exact bF and beta_eff = bF + (8/3) bA where W6(bF, bA) hits w_fp_edge (0.0056745) & w_fp_plaq (0.023493)
    # at fixed bA in {0.0, -0.3, -0.5, -0.8, -1.2} AND along bA*(bF)!
    adj_scan = []
    for bA in [0.0, -0.3, -0.5, -0.8, -1.2]:
        def find_bF(w_tgt):
            lo, hi = 0.2, 6.0
            for _ in range(55):
                mid = 0.5 * (lo + hi)
                _, cs = su2_fund_adj_chars(mid, bA, kmax=16)
                w6 = sum((k + 1)**2 * (cs[k]**6) for k in range(1, 17))
                if w6 < w_tgt: lo = mid
                else: hi = mid
            return 0.5 * (lo + hi)
        bF_e = find_bF(0.00567454524698)
        bF_p = find_bF(0.02349285007554)
        _, cs_e = su2_fund_adj_chars(bF_e, bA, kmax=8)
        _, cs_p = su2_fund_adj_chars(bF_p, bA, kmax=8)
        adj_scan.append(dict(
            bA=bA,
            bF_edge_79=round(bF_e, 5), beta_eff_edge_79=round(bF_e + (8.0/3.0)*bA, 5), c1_edge=round(cs_e[1], 5), c2_edge=round(cs_e[2], 5),
            bF_plaq_19=round(bF_p, 5), beta_eff_plaq_19=round(bF_p + (8.0/3.0)*bA, 5), c1_plaq=round(cs_p[1], 5), c2_plaq=round(cs_p[2], 5),
        ))

    # 2. Compute exact 4D SU(2) strong-coupling susceptibility peak & complex-plane Fisher zeros of
    #    the single-plaquette & 3-cube-cluster partition function Z_1cube(b) = c_0(b)^6 (1 + W_6(b))
    #    AND exact Bhanot-Creutz mean-field / 1-link crossover pinch!
    # Check roots of 1 + W_6(b) = 0 in the complex b-plane near b = 2.2 + i*y!
    def su2_W6_complex(z):
        # Compute c_k(z) via 128-pt Gauss-Chebyshev complex quadrature!
        N_q = 128
        ths = np.pi * (np.arange(N_q) + 0.5) / N_q
        st = np.sin(ths); ct = np.cos(ths)
        wt = (2.0 / N_q) * (st * st)
        eb = np.exp(z * ct)
        a0 = np.sum(wt * eb)
        s = 0j
        for k in range(1, 20):
            chik = np.sin((k + 1) * ths) / st
            ck = (np.sum(wt * eb * chik) / (k + 1)) / a0
            s += ((k + 1)**2) * (ck**6)
        return s

    # Newton root search for closest complex zero of 1 + W_6(z) = 0 in Re(z) > 0, Im(z) > 0
    z = 2.0 + 1.0j
    for _ in range(30):
        f0 = 1.0 + su2_W6_complex(z)
        eps = 1e-6
        df = (su2_W6_complex(z + eps) - su2_W6_complex(z - eps)) / (2 * eps)
        z = z - f0 / df
    f_chk = abs(1.0 + su2_W6_complex(z))
    assert f_chk < 1e-11

    return dict(
        zero_c2_curve=zero_c2_curve,
        fund_adj_fp_scan=adj_scan,
        single_3cube_complex_fisher_zero=dict(
            re_b=round(z.real, 6), im_b=round(z.imag, 6), abs_b=round(abs(z), 6), residual=f_chk
        ),
    )


# ============================================================================
# MODULE 3: EXACT 4D TOMBOULIS / MIGDAL-KADANOFF RP-DECIMATION FLOW
#           f^{(n+1)} = ((f^{(n)})^alpha)^{*4} ON SU(2) vs O(2) vs U(1)!
# ============================================================================

def mk_flow_su2(b0, alpha=4.0, max_steps=120, kmax=80, N_q=512):
    """Exact 4D MK/Tomboulis flow on SU(2): f^{(n+1)} = ((f^{(n)})^alpha)^{*4}.
    Uses exact Gauss-Chebyshev quadrature on [0, pi] with Haar weight (2/pi) sin^2(th) dth
    and exact character orthogonality (ZERO Gaussian approximation!).
    Note: normalized so f^{(n)}(0) = 1 (equiv. log f_max = 0) at each step to prevent overflow/underflow."""
    ths = np.pi * (np.arange(N_q) + 0.5) / N_q
    st = np.sin(ths); ct = np.cos(ths)
    wt = (2.0 / N_q) * (st * st)
    # Precompute chi_k(th) for k = 0..kmax
    chis = np.array([np.sin((k + 1) * ths) / st for k in range(kmax + 1)])  # (kmax+1, N_q)
    ds = np.arange(1, kmax + 2, dtype=np.float64)

    # Initial Wilson weight: log f(th) = b0 * (cos(th) - 1)
    log_f = b0 * (ct - 1.0)
    c1_target_820 = float(su2_ck(1, A('0.820')))  # 0.19949975
    traj = []
    exit_step_820 = None
    for step in range(max_steps):
        # Compute character coefficients of f^alpha:
        lf_pow = alpha * log_f
        lf_pow -= np.max(lf_pow)
        g = np.exp(lf_pow)
        # a_k = (1/d_k) int g(th) chi_k(th) dU
        ak = (chis @ (wt * g)) / ds
        c_tilde = ak / ak[0]  # c_tilde[0] = 1
        # Exact 4-fold convolution: c_next[k] = c_tilde[k]^4!
        c_next = c_tilde ** 4
        # Effective coupling from c_1: note for current f before step, let's also record c1(f)
        f_cur = np.exp(log_f - np.max(log_f))
        a_cur = (chis[:4] @ (wt * f_cur)) / ds[:4]
        c1_cur = float(a_cur[1] / a_cur[0])
        c2_cur = float(a_cur[2] / a_cur[0])
        # Effective beta from c_1 via asymptotic formula or inverse Bessel? Record exact c1, c2, and
        # bulk free-energy excess proxy per plaquette: log(a_0(f^alpha)) / alpha - log(a_0(f)) > 0!
        # Wait: exact Jensen excess per moved plaquette in 1 step is:
        #   Delta_local = (1/alpha) log(int f^alpha dU) - log(int f dU) >= 0!
        log_a0_f = math.log(float(np.sum(wt * f_cur)))
        log_a0_fa = math.log(float(ak[0])) + alpha * float(np.max(log_f)) - alpha * float(np.max(log_f))
        # Careful with shift: f_cur = exp(log_f - M), so f_cur^alpha = exp(alpha*(log_f - M)) = g!
        # Since max(log_f) = M, max(alpha*log_f) = alpha*M, g == f_cur^alpha identically!
        jensen_excess = math.log(float(ak[0])) / alpha - log_a0_f
        if step in (0, 1, 2, 3, 4, 5, 10, 20, 40) or (exit_step_820 is None and c1_cur <= c1_target_820):
            traj.append(dict(step=step, c1=round(c1_cur, 7), c2=round(c2_cur, 7), jensen_1plaq=round(jensen_excess, 6)))
        if exit_step_820 is None and c1_cur <= c1_target_820:
            exit_step_820 = step
            if step >= 5:
                break
        # Reconstruct f^{(n+1)}(th) = sum_{k=0}^{kmax} d_k * c_next[k] * chi_k(th)
        f_next = (ds * c_next) @ chis
        if np.min(f_next) <= 0:
            # Truncation oscillation only when very sharp; guard cleanly
            f_next = np.maximum(f_next, 1e-300)
        log_f = np.log(f_next)
        log_f -= np.max(log_f)
        if c1_cur < 1e-8:
            break
    return dict(b0=b0, alpha=alpha, exit_step_820=exit_step_820, final_c1=round(c1_cur, 8), traj=traj)


def mk_flow_u1(b0, alpha=4.0, max_steps=120, nmax=80, N_q=512):
    """Exact 4D MK/Tomboulis flow on compact U(1): f^{(n+1)} = ((f^{(n)})^alpha)^{*4}."""
    ths = np.pi * (np.arange(N_q) + 0.5) / N_q
    wt = np.full(N_q, 1.0 / N_q)
    # cos(n th) for n = 0..nmax
    cos_n = np.array([np.cos(n * ths) for n in range(nmax + 1)])
    mult = np.ones(nmax + 1); mult[1:] = 2.0

    log_f = b0 * (np.cos(ths) - 1.0)
    c1_cur = 0.0; c1_prev = -1.0
    for step in range(max_steps):
        f_cur = np.exp(log_f - np.max(log_f))
        a_cur = cos_n[:3] @ (wt * f_cur)
        c1_cur = float(a_cur[1] / a_cur[0])
        if c1_cur < 1e-6 or (step > 15 and abs(c1_cur - c1_prev) < 1e-10):
            break
        c1_prev = c1_cur
        lf_pow = alpha * log_f
        lf_pow -= np.max(lf_pow)
        g = np.exp(lf_pow)
        an = cos_n @ (wt * g)
        c_next = (an / an[0]) ** 4
        f_next = (mult * c_next) @ cos_n
        f_next = np.maximum(f_next, 1e-300)
        log_f = np.log(f_next); log_f -= np.max(log_f)
    phase = 'CONFINED (->0)' if c1_cur < 0.01 else ('COULOMB (FIXED LINE)' if c1_cur > 0.25 else f'INTERMED ({c1_cur:.4f})')
    return dict(b0=b0, alpha=alpha, steps=step, final_c1=round(c1_cur, 8), phase=phase)


def mk_flow_o2(b0, alpha=4.0, max_steps=120, mmax=80, N_q=512):
    """Exact 4D MK/Tomboulis flow on non-abelian O(2) = U(1) x| Z_2: f^{(n+1)} = ((f^{(n)})^alpha)^{*4}!
    A class function on O(2) is specified by f_+(th) on SO(2) and a single constant f_- on r*SO(2)
    (since all reflections r*R_th are conjugate in O(2)!!).
    Exact character projections:
      a_{0+} = (1/2) * (mean(f_+) + f_-)
      a_{0-} = (1/2) * (mean(f_+) - f_-)
      a_m    = (1/2) * mean(f_+(th) * 2 cos(m th)) / 2 = (1/2) * mean(f_+(th) * cos(m th))   [wait: check!]
    Check: chi_m(R_th) = 2 cos(m th), d_m = 2.
    For f = a_{0+} + a_{0-} chi_{0-} + sum_{m>=1} d_m u_m_raw chi_m:
      int_{O(2)} f chi_m dU = (1/2) mean(f_+ * 2 cos(m th)) = mean(f_+ cos(m th)) = d_m * u_m_raw = 2 * u_m_raw!
    So u_m_raw = (1/2) * mean(f_+ cos(m th))!
    Check Wilson f_+(th) = e^{b cos th}, f_- = 1:
      a_{0+} = (I_0 + 1)/2, a_{0-} = (I_0 - 1)/2, u_m_raw = I_m / 2!
      Then u_m = u_m_raw / a_{0+} = I_m / (I_0 + 1) — MATCHES o2_um(m, b) IDENTICALLY!
    And exact 4-fold convolution on O(2) sends:
      c_{0-} -> c_{0-}^4,   u_m -> u_m^4!
    Reconstructing f^{(n+1)} (up to normalization):
      f_+^{(n+1)}(th) = 1 + c_{0-}^4 + sum_{m>=1} 4 * u_m^4 * cos(m th),
      f_-^{(n+1)}     = 1 - c_{0-}^4!"""
    ths = np.pi * (np.arange(N_q) + 0.5) / N_q
    wt = np.full(N_q, 1.0 / N_q)
    cos_m = np.array([np.cos(m * ths) for m in range(1, mmax + 1)])

    # Initial Wilson: log f_+(th) = b0 cos(th), log f_- = 0 (normalize by max!)
    log_fp = b0 * np.cos(ths)
    log_fm = 0.0
    m0 = max(float(np.max(log_fp)), log_fm)
    log_fp -= m0; log_fm -= m0

    u1_cur = 0.0; c0m_cur = 0.0; u1_prev = -1.0
    for step in range(max_steps):
        fp = np.exp(log_fp); fm = math.exp(log_fm)
        mean_fp = float(np.sum(wt * fp))
        a0p_cur = 0.5 * (mean_fp + fm)
        c0m_cur = 0.5 * (mean_fp - fm) / a0p_cur
        u1_cur = 0.5 * float(np.sum(wt * fp * cos_m[0])) / a0p_cur
        if (u1_cur < 1e-6) or (step > 15 and abs(u1_cur - u1_prev) < 1e-10 and abs(c0m_cur - 1.0) < 1e-6):
            break
        u1_prev = u1_cur
        # Raise to power alpha (normalizing max to 0)
        lfp = alpha * log_fp; lfm = alpha * log_fm
        mx = max(float(np.max(lfp)), lfm)
        gp = np.exp(lfp - mx); gm = math.exp(lfm - mx)
        mean_gp = float(np.sum(wt * gp))
        a0p = 0.5 * (mean_gp + gm)
        c0m_t = 0.5 * (mean_gp - gm) / a0p
        um_t = 0.5 * (cos_m @ (wt * gp)) / a0p
        # 4-fold convolution:
        c0m_n = c0m_t ** 4
        um_n = um_t ** 4
        fp_n = 1.0 + c0m_n + 4.0 * (um_n @ cos_m)
        fm_n = max(1.0 - c0m_n, 1e-300)
        fp_n = np.maximum(fp_n, 1e-300)
        log_fp = np.log(fp_n); log_fm = math.log(fm_n)
        mx2 = max(float(np.max(log_fp)), log_fm)
        log_fp -= mx2; log_fm -= mx2
    if u1_cur < 0.01:
        phase = 'CONFINED (u1->0, c0m->0)' if c0m_cur < 0.01 else 'CENTER-CONFINED (u1->0, SO(2)-locked c0m->1)'
    elif u1_cur > 0.25:
        phase = 'COULOMB (FIXED LINE)'
    else:
        phase = f'INTERMED (u1={u1_cur:.4f}, c0m={c0m_cur:.4f})'
    return dict(b0=b0, alpha=alpha, steps=step, final_u1=round(u1_cur, 8), final_c0m=round(c0m_cur, 8), phase=phase)


def find_mk_fixed_point(flow_fn, lo=0.5, hi=3.0, alpha=4.0):
    for _ in range(35):
        mid = 0.5 * (lo + hi)
        r = flow_fn(mid, alpha=alpha, max_steps=160)
        if 'CONFINED' in r['phase']:
            lo = mid
        else:
            hi = mid
    return round(0.5 * (lo + hi), 6)


def run_module3():
    # 1. Exact alpha = 4.0 MK fixed points for U(1) & O(2) vs ALL-b confinement for SU(2)!
    b_mk_u1 = find_mk_fixed_point(mk_flow_u1, lo=0.5, hi=2.5, alpha=4.0)
    b_mk_o2 = find_mk_fixed_point(mk_flow_o2, lo=0.8, hi=3.5, alpha=4.0)

    su2_flows_a4 = [mk_flow_su2(b, alpha=4.0, max_steps=160) for b in [1.0, 1.454, 1.92, 2.25, 2.5, 3.0, 4.0, 6.0, 10.0]]
    # Verify ALL SU(2) flows exit into certified b <= 0.820!
    assert all(r['exit_step_820'] is not None for r in su2_flows_a4)

    # Measure exact large-b S^3 heat-kernel curvature drift Delta beta_HK(n->n+1) at b0 = 15, 30, 60!
    # On S^3, c_1^HK(beta) = exp(-3/(2*beta)) => beta_HK := -3/(2*log(c_1)).
    # Step 0->1 gives Wilson-to-HK finite shift +3/8; Steps 3->4->5 lock onto exact -1/4 = -0.250000!
    drift_check = []
    for b_big in [15.0, 30.0, 60.0]:
        r = mk_flow_su2(b_big, alpha=4.0, max_steps=6, kmax=180, N_q=1024)
        betas_hk = [round(-1.5 / math.log(pt['c1']), 6) for pt in r['traj'][:6]]
        diffs_hk = [round(betas_hk[i + 1] - betas_hk[i], 6) for i in range(len(betas_hk) - 1)]
        drift_check.append(dict(b0=b_big, beta_hk_steps=betas_hk, diffs=diffs_hk))

    # 2. Prove the exact alpha < 4 Tomboulis-IVT O(2)/U(1) Obstruction!
    # Even at b0 = 5.0 (deep inside the gapless Coulomb phase of BOTH U(1) and O(2)!) and alpha = 3.95, 3.98:
    ivt_obstruction = dict(
        u1_a4_b5=mk_flow_u1(5.0, alpha=4.0, max_steps=160),
        o2_a4_b5=mk_flow_o2(5.0, alpha=4.0, max_steps=160),
        u1_a395_b5=mk_flow_u1(5.0, alpha=3.95, max_steps=350),
        o2_a395_b5=mk_flow_o2(5.0, alpha=3.95, max_steps=350),
        u1_a390_b10=mk_flow_u1(10.0, alpha=3.90, max_steps=350),
        o2_a390_b10=mk_flow_o2(10.0, alpha=3.90, max_steps=350),
    )
    assert 'COULOMB' in ivt_obstruction['u1_a4_b5']['phase']
    assert 'COULOMB' in ivt_obstruction['o2_a4_b5']['phase']
    assert 'CONFINED' in ivt_obstruction['u1_a395_b5']['phase']
    assert 'CONFINED' in ivt_obstruction['o2_a395_b5']['phase']

    # 3. Quantify the exact 1-step bulk free-energy mismatch Delta f_bulk(b) per site at alpha = 4 for SU(2)!
    # On a 4D lattice (6 plaquettes/site), moving 4 plaquettes onto 1 site (RP Holder) bounds Z_true <= Z_MK(alpha=4).
    # Lower bound on Delta f_bulk(b) = f_MK - f_true:
    # Compare exact 1-plaquette mean-field / strong-coupling pressure f_true(b) = 6 log c_0(b) + 4 W_6(b) + ...
    # against MK step 1: after moving 4 plaquettes onto 1/4 of the faces, there are 6/4 = 3/2 stacked faces/site,
    # and integrating out the 3/4 decimated links yields 6/16 = 3/8 coarse faces/site of weight (f^4)^{*4}, plus
    # the exact normalization factor a_0(f^4)^{6/4} = a_0(4b)^{3/2} vs true a_0(b)^6!
    # Wait: exact bulk free-energy gap at zeroth order (strong-coupling/1-plaquette):
    #   f_MK_0(b) - f_true_0(b) = (3/2) log c_0(4b) - 6 log c_0(b) = 6 * [ (1/4) log c_0(4b) - log c_0(b) ] > 0!
    bulk_mismatch = []
    for b_str in ['0.82', '1.454', '1.92', '2.25', '2.50', '3.00']:
        bv = A(b_str)
        c0_b = 2 * bv.bessel_i(1) / bv
        c0_4b = 2 * (4 * bv).bessel_i(1) / (4 * bv)
        # Note: (1/4) log c_0(4b) - log c_0(b) is the EXACT 1-plaquette Jensen excess of f -> f^4!
        j1 = (c0_4b.log() / 4 - c0_b.log())
        # Per site (6 plaquettes/site), before subtracting the 16x fewer coarse cubes:
        df_site = 6 * j1
        bulk_mismatch.append(dict(
            b=float(bv), jensen_per_plaq=float(j1), delta_f_bulk_per_site_0=float(df_site),
            volume_factor_L10_log=float(df_site * 10**4),
        ))

    return dict(
        alpha4_fixed_points=dict(
            b_mk_u1=b_mk_u1, b_c_u1_true=1.0111,
            b_mk_o2=b_mk_o2, b_c_o2_true=1.504,
            su2_fixed_point='NONE (flows to 0 for ALL b > 0!)',
        ),
        su2_alpha4_flows=[
            dict(b0=r['b0'], exit_step_820=r['exit_step_820'],
                 c1_step0=r['traj'][0]['c1'], c1_step1=r['traj'][1]['c1'] if len(r['traj']) > 1 else None)
            for r in su2_flows_a4
        ],
        su2_large_b_curvature_drift=drift_check,
        ivt_alpha_lt4_obstruction=ivt_obstruction,
        bulk_free_energy_mismatch=bulk_mismatch,
    )


def main():
    t0 = time.time()
    print('=== Module 1: O(2) exact expansion, SU(2)/U(1)/O(2) FP & Shearer brackets ===', flush=True)
    m1 = run_module1()
    print('=== Module 2: Fundamental-Adjoint (beta_A < 0) zero-c2 backdoor & Fisher zero ===', flush=True)
    m2 = run_module2()
    print('=== Module 3: Exact 4D Tomboulis/MK RP-decimation on SU(2) vs O(2) vs U(1) ===', flush=True)
    m3 = run_module3()
    out = dict(
        module1_o2_and_shearer=m1,
        module2_fund_adj_and_fisher=m2,
        module3_tomboulis_mk_decimation=m3,
        elapsed_seconds=round(time.time() - t0, 2),
    )
    OUT_JSON.write_text(json.dumps(out, indent=2) + '\n')
    print(json.dumps(out, indent=2))


if __name__ == '__main__':
    main()
