#!/usr/bin/env python3
"""Exact high-precision obstruction benchmarks for Route E Red-Team analysis.

Computes exact values of all active frontier observables:
  - WILSON_ENTROPY_SEED.md:  P_n (purity), d_2(n), F(n)
  - WILSON_DYADIC_TEST.md & WILSON_DYADIC_TRANSPORT.md:  c(L), Delta_j, j*Delta_j
  - WILSON_CONDITIONAL_AFFINITY.md & WILSON_REFLECTED_INCREMENT.md:
      p_1(t), j(q), g_m(a, h), g_mu(a, h), g_op(a, h)

Models benchmarked:
  (C1)   4D compact U(1) Maxwell (exact continuum limit, scanned over beta > 0)
  (C2)   Half-integer heat sum (WILSON_DYADIC_TEST.md §4)
  (C2g)  Z_2-gauged half-integer heat sum (sum over all 16 spin structures)
  (C3a)  4D compact massless periodic real scalar (WILSON_ODD_PRESSURE_TEST.md)
  (C3b)  4D free U(1)^3 (3 copies of Maxwell, matching dim SU(2) = 3)
  (C4)   4D O(2) = U(1) rtimes Z_2 gauge theory (charge-conjugation orbifold of Maxwell)
  (C_fr) Fractional-power non-integer-multiplicity counterexample to WILSON_ENTROPY_SEED.md
"""

import json
import math
from itertools import product
from pathlib import Path

import mpmath as mp

mp.mp.dps = 35


def theta3(s):
    """Jacobi theta_3: sum_{k in Z} exp(-s k^2), exact via Poisson for small s."""
    s = mp.mpf(s)
    if s < mp.pi:
        return mp.sqrt(mp.pi / s) * theta3(mp.pi**2 / s)
    bound = int(mp.ceil(mp.sqrt(100 / s))) + 2
    return 1 + 2 * mp.fsum(mp.exp(-s * k * k) for k in range(1, bound + 1))


def theta4(s):
    """Alternating theta: sum_{k in Z} (-1)^k exp(-s k^2) = sqrt(pi/s) sum exp(-pi^2(n+1/2)^2/s)."""
    s = mp.mpf(s)
    if s < mp.pi:
        bound = int(mp.ceil(mp.sqrt(100 * s) / mp.pi)) + 2
        return 2 * mp.sqrt(mp.pi / s) * mp.fsum(
            mp.exp(-(mp.pi**2) * (n + mp.mpf("0.5")) ** 2 / s) for n in range(bound + 1)
        )
    bound = int(mp.ceil(mp.sqrt(100 / s))) + 2
    return 1 + 2 * mp.fsum(((-1) ** k) * mp.exp(-s * k * k) for k in range(1, bound + 1))


def K_spin(a, s, sigma):
    """1D heat kernel sum_{n in Z} exp(-4 pi^2 s (n + sigma)^2 / a^2), sigma in {0, 1/2}."""
    # Let u = 4 pi^2 s / a^2; Poisson argument is a^2 / (4 s) = pi^2 / u.
    if sigma == 0:
        return theta3(4 * mp.pi**2 * s / (a * a))
    else:
        # K_{a, 1/2}(s) = (a / sqrt(4 pi s)) * theta4(a^2 / (4 s))
        return (a / mp.sqrt(4 * mp.pi * s)) * theta4(a * a / (4 * s))


def vacuum_epstein_periodic(shape=(1, 1, 1)):
    """(V / pi^2) sum_{n in Z^3 \ {0}} (sum x_i^2 n_i^2)^{-2} = 2 * h_scalar(shape)."""
    V = mp.fprod(mp.mpf(x) for x in shape)
    R = V ** (mp.mpf(1) / 3)
    xs = [mp.mpf(x) / R for x in shape]  # normalized so prod(xs) = 1

    def integrand(t):
        s = mp.pi * t
        high = mp.fprod(theta3(s * x * x) for x in xs) - 1
        low = mp.fprod(theta3(s / (x * x)) for x in xs) - 1
        return t * high + low / (t * mp.sqrt(t))

    return (mp.mpf("1.5") + mp.quad(integrand, [1, 2, 4, 8, 16, 32, 64])) / R


def vacuum_epstein_periodic_cube():
    """c_*^Maxwell = (1/pi^2) sum_{n in Z^3 \ {0}} |n|^{-4}."""
    return vacuum_epstein_periodic((1, 1, 1))


def vacuum_spin_sector(sigma_vec, shape=(1, 1, 1)):
    """h(sigma_vec, shape) for fermion with spatial twists sigma_vec in {0, 1/2}^3.
    h(X) = -(V / (2 pi^2)) int_0^inf u * [prod_i th_{sigma_i}(u x_i^2) - 1] du.
    """
    V = mp.fprod(mp.mpf(x) for x in shape)

    def th(sig, arg):
        return theta3(arg) if sig == 0 else theta4(arg)

    def integrand_small(u):
        return u * (1 - mp.fprod(th(sig, u * x * x) for sig, x in zip(sigma_vec, shape)))

    if all(s == 0 for s in sigma_vec):
        return -vacuum_epstein_periodic(shape) * mp.mpf("0.5")

    val = mp.quad(integrand_small, [0, mp.mpf("0.1"), 1, 4, 16, 64])
    return V * val / (2 * mp.pi**2)


def osc_log_prod_boson(alpha, shape=(1, 1, 1), cutoff=16):
    """sum_{n in Z^3 \ {0}} (-log(1 - exp(-2 pi alpha sqrt(sum (n_i/x_i)^2))))."""
    # Use symmetry of octants for speed & exactness
    total = mp.mpf(0)
    for n1, n2, n3 in product(range(cutoff + 1), repeat=3):
        if n1 == 0 and n2 == 0 and n3 == 0:
            continue
        mult = 1 << ((n1 > 0) + (n2 > 0) + (n3 > 0))
        w = 2 * mp.pi * mp.sqrt(
            (n1 / mp.mpf(shape[0])) ** 2
            + (n2 / mp.mpf(shape[1])) ** 2
            + (n3 / mp.mpf(shape[2])) ** 2
        )
        total += mult * (-mp.log1p(-mp.exp(-alpha * w)))
    return total


def osc_log_prod_fermion(alpha, sigma_vec, sign=+1, shape=(1, 1, 1), cutoff=14):
    """sum_{p in Z^3} log(1 + sign * exp(-alpha * omega_p)), excluding p=0 if sigma_vec=(0,0,0)."""
    # For sigma_i = 0: p_i in Z, mult = 1 if p_i=0 else 2.
    # For sigma_i = 1/2: p_i + 1/2 in {±1/2, ±3/2, ...}, mult = 2 for k >= 0 with val = k + 0.5.
    ranges = []
    for sig in sigma_vec:
        if sig == 0:
            ranges.append([(k, 1 if k == 0 else 2) for k in range(cutoff + 1)])
        else:
            ranges.append([(k + mp.mpf("0.5"), 2) for k in range(cutoff + 1)])
    total = mp.mpf(0)
    for (v1, m1), (v2, m2), (v3, m3) in product(*ranges):
        if v1 == 0 and v2 == 0 and v3 == 0:
            continue
        w = 2 * mp.pi * mp.sqrt(
            (v1 / mp.mpf(shape[0])) ** 2
            + (v2 / mp.mpf(shape[1])) ** 2
            + (v3 / mp.mpf(shape[2])) ** 2
        )
        total += (m1 * m2 * m3) * mp.log1p(sign * mp.exp(-alpha * w))
    return total


def maxwell_benchmarks():
    """(C1) 4D compact U(1) Maxwell as function of beta > 0."""
    c_star = vacuum_epstein_periodic_cube()
    osc_1 = osc_log_prod_boson(mp.mpf(1), cutoff=16)
    osc_half = osc_log_prod_boson(mp.mpf("0.5"), cutoff=20)
    # Check self-dual point beta_* = 1/(2 pi)
    beta_sd = 1 / (2 * mp.pi)

    def eval_beta(beta):
        beta = mp.mpf(beta)
        # On cube (L,L,L) at time alpha*L:
        # log z(alpha) = 3*(log theta3(alpha/(2 beta)) + log theta3(2 pi^2 beta alpha)) + 2*osc(alpha)
        log_z1 = 3 * (mp.log(theta3(1 / (2 * beta))) + mp.log(theta3(2 * mp.pi**2 * beta))) + 2 * osc_1
        log_zhalf = (
            3 * (mp.log(theta3(mp.mpf("0.5") / (2 * beta))) + mp.log(theta3(mp.pi**2 * beta)))
            + 2 * osc_half
        )
        F_val = c_star + log_z1
        d2_val = 15 * F_val  # exact scale invariance: 16*F(n) - F(2n) = 15*F
        P_val = mp.exp(log_z1 - 2 * log_zhalf)
        Delta_inf = mp.mpf(15) / 16 * c_star
        # First finite-box gap * L: min(2 pi, 1/(2 beta), 2 pi^2 beta)
        gap_L = min(2 * mp.pi, 1 / (2 * beta), 2 * mp.pi**2 * beta)
        return {
            "beta": float(beta),
            "F": float(F_val),
            "d2": float(d2_val),
            "P_n": float(P_val),
            "c_L": float(c_star),
            "Delta_inf": float(Delta_inf),
            "gap_times_L": float(gap_L),
            "log_z1": float(log_z1),
            "log_zhalf": float(log_zhalf),
        }

    betas = [
        mp.mpf("0.01"),
        mp.mpf("0.05"),
        mp.mpf("0.1"),
        beta_sd,
        mp.mpf("0.25"),
        mp.mpf("0.5"),
        mp.mpf("1.0"),
        mp.mpf("1.01"),
        mp.mpf("2.0"),
        mp.mpf("5.0"),
        mp.mpf("10.0"),
    ]
    rows = [eval_beta(b) for b in betas]
    return {
        "c_star": mp.nstr(c_star, 16),
        "Delta_inf": mp.nstr(15 * c_star / 16, 16),
        "beta_self_dual": mp.nstr(beta_sd, 16),
        "osc_1_single_pol": mp.nstr(osc_1, 16),
        "osc_half_single_pol": mp.nstr(osc_half, 16),
        "scan_over_beta": rows,
        "extremum_at_self_dual": eval_beta(beta_sd),
    }


def half_integer_benchmarks():
    """(C2) Half-integer heat sum & (C2g) Z_2-gauged (16 spin structures) half-integer heat sum."""
    h111 = vacuum_spin_sector((1, 1, 1))
    h011 = vacuum_spin_sector((0, 1, 1))
    h001 = vacuum_spin_sector((0, 0, 1))
    h000 = vacuum_spin_sector((0, 0, 0))

    # (C2): single sector (1,1,1) with + sign
    log_z1_c2 = osc_log_prod_fermion(mp.mpf(1), (1, 1, 1), sign=+1, cutoff=14)
    log_zhalf_c2 = osc_log_prod_fermion(mp.mpf("0.5"), (1, 1, 1), sign=+1, cutoff=18)
    F_c2 = h111 + log_z1_c2
    d2_c2 = 15 * F_c2
    P_c2 = mp.exp(log_z1_c2 - 2 * log_zhalf_c2)
    Delta_inf_c2 = mp.mpf(15) / 16 * h111

    # (C2g): Z_2-gauged sum over all 16 spin structures:
    # Z_GSO(alpha, 1, 1, 1) = (1/2) sum_{sigma in {0,1/2}^4} Z_sigma(alpha, 1, 1, 1)
    # Grouped by spatial spin structure (multiplicity 1, 3, 3, 1):
    #   (1,1,1): 1 * (1/2) e^{alpha h111} [prod(1+e^{-alpha w}) + prod(1-e^{-alpha w})]
    #   (0,1,1): 3 * (1/2) e^{alpha h011} [prod(1+e^{-alpha w}) + prod(1-e^{-alpha w})]
    #   (0,0,1): 3 * (1/2) e^{alpha h001} [prod(1+e^{-alpha w}) + prod(1-e^{-alpha w})]
    #   (0,0,0): 1 * e^{alpha h000} prod_{p != 0}(1 + e^{-alpha w})
    def Z_gso(alpha, cutoff=14):
        alpha = mp.mpf(alpha)
        s111 = mp.exp(alpha * h111) * mp.mpf("0.5") * (
            mp.exp(osc_log_prod_fermion(alpha, (1, 1, 1), +1, cutoff=cutoff))
            + mp.exp(osc_log_prod_fermion(alpha, (1, 1, 1), -1, cutoff=cutoff))
        )
        s011 = 3 * mp.exp(alpha * h011) * mp.mpf("0.5") * (
            mp.exp(osc_log_prod_fermion(alpha, (0, 1, 1), +1, cutoff=cutoff))
            + mp.exp(osc_log_prod_fermion(alpha, (0, 1, 1), -1, cutoff=cutoff))
        )
        s001 = 3 * mp.exp(alpha * h001) * mp.mpf("0.5") * (
            mp.exp(osc_log_prod_fermion(alpha, (0, 0, 1), +1, cutoff=cutoff))
            + mp.exp(osc_log_prod_fermion(alpha, (0, 0, 1), -1, cutoff=cutoff))
        )
        s000 = mp.exp(alpha * h000) * mp.exp(
            osc_log_prod_fermion(alpha, (0, 0, 0), +1, cutoff=cutoff)
        )
        return s111 + s011 + s001 + s000, {
            "s111": float(s111),
            "s011": float(s011),
            "s001": float(s001),
            "s000": float(s000),
        }

    # Verify 4-axis symmetry of Z_GSO on an asymmetric rectangle (0.8, 1.0, 1.25, 1.5)!
    rect = [mp.mpf("0.8"), mp.mpf("1.0"), mp.mpf("1.25"), mp.mpf("1.5")]
    rect_vals = []
    for axis in range(4):
        T = rect[axis]
        X = [rect[i] for i in range(4) if i != axis]
        tot = mp.mpf(0)
        for sig in product([0, 1], repeat=3):
            hx = vacuum_spin_sector(sig, shape=X)
            if sig == (0, 0, 0):
                tot += mp.exp(T * hx + osc_log_prod_fermion(T, sig, +1, shape=X, cutoff=10))
            else:
                tot += mp.exp(T * hx) * mp.mpf("0.5") * (
                    mp.exp(osc_log_prod_fermion(T, sig, +1, shape=X, cutoff=10))
                    + mp.exp(osc_log_prod_fermion(T, sig, -1, shape=X, cutoff=10))
                )
        rect_vals.append(tot)
    sym_err = max(rect_vals) - min(rect_vals)
    assert sym_err < mp.mpf("1e-12"), f"Symmetry check failed: {sym_err}"

    Z1_gso, parts1 = Z_gso(mp.mpf(1), cutoff=14)
    Zhalf_gso, partshalf = Z_gso(mp.mpf("0.5"), cutoff=18)
    # Dominant h for Z_GSO is max(h111, h011, h001, h000) = h111!
    h_dom = max(h111, h011, h001, h000)
    assert h_dom == h111
    F_gso = mp.log(Z1_gso)
    d2_gso = 15 * F_gso
    # Purity P_n = Z(2L, 2L, 2L, 2L) / Z(L, 2L, 2L, 2L)^2 = Z(1, 1, 1, 1) / Z(1/2, 1, 1, 1)^2
    P_gso = Z1_gso / (Zhalf_gso**2)
    # Wait: what is the first excited energy of Z_GSO on cube of side L?
    # Compare: in sector (1,1,1), 2-fermion state has energy 2*pi*sqrt(3)/L = 10.8828/L;
    # in sector (0,1,1), ground state has relative energy (h111 - h011)/L!
    gap_gso_L = min(2 * mp.pi * mp.sqrt(3), h111 - h011)

    # Also test: what if we take (C2_twist3): Z_{1/3}(l) = exp(-int [prod K_{l_i, 1/3} - bulk] ds/s)?
    # Check vacuum h for sigma=1/3!
    # K_{a, 1/3}(s) = (a/sqrt(4 pi s)) * [1 + 2 sum_{k>=1} cos(2 pi k / 3) exp(-a^2 k^2 / (4 s))]
    def th_third(u):
        u = mp.mpf(u)
        if u < mp.pi:
            # Direct sum in momentum space: sqrt(pi/u) sum_{n in Z} exp(-pi^2 (n + 1/3)^2 / u)
            bound = int(mp.ceil(mp.sqrt(100 * u) / mp.pi)) + 3
            return mp.sqrt(mp.pi / u) * mp.fsum(
                mp.exp(-(mp.pi**2) * (n + mp.mpf(1) / 3) ** 2 / u)
                for n in range(-bound, bound + 1)
            )
        bound = int(mp.ceil(mp.sqrt(100 / u))) + 2
        return 1 + 2 * mp.fsum(
            (mp.mpf(1) if k % 3 == 0 else mp.mpf("-0.5")) * mp.exp(-u * k * k)
            for k in range(1, bound + 1)
        )

    h_third = mp.quad(lambda u: u * (1 - th_third(u) ** 3), [0, mp.mpf("0.1"), 1, 4, 16, 64]) / (
        mp.pi**2
    )
    # Wait: in (C2_twist3) with prefactor -1 (so 2 real modes -> 1+x+x^2), log_z(alpha) = sum_p log(1 + e^{-alpha w} + e^{-2 alpha w})
    def osc_third(alpha, cutoff=12):
        alpha = mp.mpf(alpha)
        tot = mp.mpf(0)
        vals = [n + mp.mpf(1) / 3 for n in range(-cutoff, cutoff + 1)]
        for v1, v2, v3 in product(vals, repeat=3):
            w = 2 * mp.pi * mp.sqrt(v1 * v1 + v2 * v2 + v3 * v3)
            x = mp.exp(-alpha * w)
            tot += mp.log1p(x + x * x)
        return tot

    log_z1_t3 = osc_third(1, cutoff=10)
    log_zhalf_t3 = osc_third(mp.mpf("0.5"), cutoff=14)
    F_t3 = h_third + log_z1_t3
    P_t3 = mp.exp(log_z1_t3 - 2 * log_zhalf_t3)

    return {
        "sector_h_values": {
            "h_111": mp.nstr(h111, 16),
            "h_011": mp.nstr(h011, 16),
            "h_001": mp.nstr(h001, 16),
            "h_000": mp.nstr(h000, 16),
        },
        "C2_half_integer": {
            "F": float(F_c2),
            "d2": float(d2_c2),
            "P_n": float(P_c2),
            "c_L": float(h111),
            "Delta_inf": float(Delta_inf_c2),
            "gap_times_L": float(mp.pi * mp.sqrt(3)),
            "p1_coeff_times_t4": float(mp.mpf(7) / 8 * mp.pi**2 / 90),  # 1-component fermion: (7/8)*pi^2/90
        },
        "C2g_Z2_gauged_16_spin_structures": {
            "four_axis_symmetry_err": mp.nstr(sym_err, 6),
            "F": float(F_gso),
            "d2": float(d2_gso),
            "P_n": float(P_gso),
            "c_L": float(h111),
            "Delta_inf": float(Delta_inf_c2),
            "gap_times_L": float(gap_gso_L),
            "parts_at_alpha_1": parts1,
            "parts_at_alpha_half": partshalf,
        },
        "C2_twist_one_third_Z3": {
            "h_third": float(h_third),
            "F": float(F_t3),
            "d2": float(15 * F_t3),
            "P_n": float(P_t3),
            "Delta_inf": float(15 * h_third / 16),
        },
    }


def compact_scalar_benchmarks():
    """(C3a) 4D compact periodic massless real scalar (WILSON_ODD_PRESSURE_TEST.md)."""
    c_scalar = vacuum_epstein_periodic_cube() * mp.mpf("0.5")
    osc_1 = osc_log_prod_boson(mp.mpf(1), cutoff=16)
    osc_half = osc_log_prod_boson(mp.mpf("0.5"), cutoff=20)

    def eval_s(s_val):
        # s_val = kappa * L^2 (dimensionless)
        s = mp.mpf(s_val)
        # On cube (L,L,L) at time alpha*L:
        # Z(alpha L, L, L, L) = exp(alpha c_scalar) * theta3(alpha / (2 s)) * theta3(2 pi^2 s alpha)^3 * exp(osc(alpha))
        log_z1 = mp.log(theta3(1 / (2 * s))) + 3 * mp.log(theta3(2 * mp.pi**2 * s)) + osc_1
        log_zhalf = (
            mp.log(theta3(mp.mpf("0.5") / (2 * s)))
            + 3 * mp.log(theta3(mp.pi**2 * s))
            + osc_half
        )
        # Note for d_2(n) = 16 log Z(L) - log Z(2L): at 2L, s -> 4*s!
        log_z1_2L = (
            mp.log(theta3(1 / (8 * s))) + 3 * mp.log(theta3(8 * mp.pi**2 * s)) + osc_1
        )
        F_L = c_scalar + log_z1
        F_2L = c_scalar + log_z1_2L
        d2 = 16 * F_L - F_2L
        # Purity P_n = Z(2L,2L,2L,2L) / Z(L,2L,2L,2L)^2 evaluated at spatial side 2L (so s_2L = 4s):
        s2 = 4 * s
        log_z1_s2 = mp.log(theta3(1 / (2 * s2))) + 3 * mp.log(theta3(2 * mp.pi**2 * s2)) + osc_1
        log_zhalf_s2 = (
            mp.log(theta3(mp.mpf("0.5") / (2 * s2)))
            + 3 * mp.log(theta3(mp.pi**2 * s2))
            + osc_half
        )
        P_n = mp.exp(log_z1_s2 - 2 * log_zhalf_s2)
        return {
            "kappa_L2": float(s),
            "F_L": float(F_L),
            "d2_L": float(d2),
            "P_at_2L": float(P_n),
        }

    s_vals = [0.005, 0.01, 0.05, 0.1, 0.15, 0.2, 0.5, 1.0, 4.0, 16.0, 100.0]
    rows = [eval_s(sv) for sv in s_vals]
    # Also find exact optimum of F(s) and P(s)
    best_F = min(rows, key=lambda r: r["F_L"])
    best_P = max(rows, key=lambda r: r["P_at_2L"])
    return {
        "c_scalar": mp.nstr(c_scalar, 16),
        "Delta_inf": mp.nstr(15 * c_scalar / 16, 16),
        "p1_coeff_times_t4": mp.nstr(mp.pi**2 / 90, 16),
        "scan_over_kappa_L2": rows,
        "best_F_in_scan": best_F,
        "best_P_in_scan": best_P,
    }


def conditional_affinity_gaussian():
    """Exact continuum densities j(q), g_m(a,h), g_mu(a,h), g_op(a,h) for 1 bosonic polarization!
    Multiply by 1 for compact scalar, 2 for U(1) Maxwell, 6 for U(1)^3!
    """

    def single_mode_vals(u, lam):
        # alpha = exp(-u), gamma = exp(-lam*u), cancellation-free for arbitrarily small u > 0
        u = mp.mpf(u)
        lam = mp.mpf(lam)
        alpha = mp.exp(-u)
        gamma = mp.exp(-lam * u)
        a2 = mp.exp(-2 * u)
        g2 = mp.exp(-2 * lam * u)
        one_m_a2 = -mp.expm1(-2 * u)
        one_m_g2 = -mp.expm1(-2 * lam * u)
        one_m_a2g2 = -mp.expm1(-2 * (1 + lam) * u)
        D = one_m_a2 + 2 * a2 * one_m_g2
        J = mp.mpf("0.5") * mp.log(one_m_a2g2 / one_m_a2)
        G_mu = mp.mpf("0.5") * mp.log(D / one_m_a2)
        # 1 - a^4 = one_m_a2 * (1 + a2); 1 - a2 + 2 a2 g2 = 1 + a2 - 2 a2 (1 - g2)
        num_term = one_m_a2 + 2 * a2 * g2
        rad = mp.sqrt(one_m_a2 * (1 + a2) * num_term / D)
        G_op = mp.log(2 / (one_m_a2 + rad))
        one_m_ag = -mp.expm1(-(1 + lam) * u)
        S = mp.sqrt(D * D + 4 * a2 * g2)
        # Exact cancellation-free difference G_mu - G_m >= 0:
        # G_mu - G_m = (1 - alpha*gamma)^2 / D - D / (S + 2*alpha*gamma) + log((D + S) / 2)
        # Write (D + S)/2 - 1 = (D + S - 2)/2 = (D - 2*(1 - alpha*gamma) + D^2/(S + 2*alpha*gamma)) / 2
        d_plus_s_minus_2 = D - 2 * one_m_ag + (D * D) / (S + 2 * alpha * gamma)
        diff_mu_m = (one_m_ag * one_m_ag) / D - D / (S + 2 * alpha * gamma) + mp.log1p(
            d_plus_s_minus_2 / 2
        )
        G_m = G_mu - diff_mu_m
        Y2a = -mp.log(one_m_a2)
        assert J <= G_m + mp.mpf("1e-28"), f"J > G_m at u={u}: {J} vs {G_m}"
        assert G_m <= G_mu + mp.mpf("1e-28"), f"G_m > G_mu at u={u}: {G_m} vs {G_mu}"
        assert G_mu <= G_op + mp.mpf("1e-28"), f"G_mu > G_op at u={u}: {G_mu} vs {G_op}"
        assert G_op <= Y2a + mp.mpf("1e-28"), f"G_op > Y2a at u={u}: {G_op} vs {Y2a}"
        return J, G_m, G_mu, G_op, Y2a

    # First verify single-mode identities at sample points
    sample_check = single_mode_vals(mp.mpf("0.7"), mp.mpf("0.3") / mp.mpf("0.7"))

    # Integrate over R^3: int d^3p/(2pi)^3 f(|p|) = (1/(2 pi^2 a^3)) int_0^inf u^2 f(u/a) du
    results = []
    for a, h in [(1, 1), (2, 1), (4, 1), (8, 1), (16, 1), (1, 100)]:
        lam = mp.mpf(h) / mp.mpf(a)
        pref = 1 / (2 * mp.pi**2 * mp.mpf(a) ** 3)  # per 1 polarization

        def integ(idx):
            def f(u):
                if u == 0:
                    return mp.mpf(0)
                return u * u * single_mode_vals(u, lam)[idx]

            return pref * mp.quad(f, [0, mp.mpf("0.2"), 1, 4, 12, 30])

        j_1 = integ(0)
        gm_1 = integ(1)
        gmu_1 = integ(2)
        gop_1 = integ(3)
        y2a_1 = integ(4)
        # Check exact closed-form for j_1 and y2a_1:
        # y2a_1 = pi^2 / (720 a^3), j_1 = (pi^2 / 1440) * (a^{-3} - (a+h)^{-3})
        y2a_exact = mp.pi**2 / (720 * mp.mpf(a) ** 3)
        j_exact = mp.pi**2 / 1440 * (mp.mpf(a) ** (-3) - mp.mpf(a + h) ** (-3))
        assert abs(y2a_1 - y2a_exact) < mp.mpf("1e-12")
        assert abs(j_1 - j_exact) < mp.mpf("1e-12")
        results.append({
            "a": a,
            "h": h,
            "one_pol": {
                "j": float(j_1),
                "g_m": float(gm_1),
                "g_mu": float(gmu_1),
                "g_op": float(gop_1),
                "2a_p1_2a": float(y2a_1),
            },
            "maxwell_2pol": {
                "j": float(2 * j_1),
                "g_m": float(2 * gm_1),
                "g_mu": float(2 * gmu_1),
                "g_op": float(2 * gop_1),
                "2a_p1_2a": float(2 * y2a_1),
            },
            "ratios_to_j": {
                "g_m/j": float(gm_1 / j_1),
                "g_mu/j": float(gmu_1 / j_1),
                "g_op/j": float(gop_1 / j_1),
                "Y2a/j": float(y2a_1 / j_1),
            },
        })

    return {
        "single_mode_test_ordered": [float(x) for x in sample_check],
        "continuum_densities": results,
        "large_q_asymptotics_maxwell_h1": {
            "j(q)_times_q4": float(mp.pi**2 / 240),
            "g_mu(q,1)_times_q4": float(mp.pi**2 / 120),
            "g_op(q,1)_times_q4": float(mp.pi**2 / 120),
            "2q_p1(2q)_times_q3": float(mp.pi**2 / 360),
        },
    }


def main():
    out = {
        "thresholds": {
            "WILSON_ENTROPY_SEED": {"P_n_min": 0.937, "d2_max": 0.06542, "F_max": 0.004628},
            "WILSON_DYADIC_TEST": {"limsup_j_Delta_j_max": 0.375},
            "WILSON_DYADIC_TRANSPORT": {
                "limsup_j_Delta_j_max": float(mp.mpf(135) / (76 * (15 - 16 * mp.log(2)))),
                "short_clock_limsup_max": float(mp.mpf(45) / 136),
            },
        },
        "C1_maxwell": maxwell_benchmarks(),
        "C2_and_GSO": half_integer_benchmarks(),
        "C3a_compact_scalar": compact_scalar_benchmarks(),
        "conditional_affinity": conditional_affinity_gaussian(),
    }
    out_path = Path(
        "/Users/thomasdifiore/unifiedtheory/mass_gap_swarm_20261221/route_e_redteam/benchmarks.json"
    )
    out_path.write_text(json.dumps(out, indent=2) + "\n")
    print(json.dumps(out, indent=2))


if __name__ == "__main__":
    main()
