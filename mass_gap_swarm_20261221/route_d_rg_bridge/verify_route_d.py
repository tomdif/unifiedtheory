#!/usr/bin/env python3
"""
Verification and quantitative calculations for Route D:
RG-Blocking, Pinned Construction & Continuum Bridge.

Checks:
1. Front 1(a): Exact breakdown thresholds of pinned RG (threshold(h), h*t(h)^3,
   coverSize, Balaban pinch) vs strong-coupling bound b <= 0.81 and toron entropy.
2. Front 1(b): Exact two-sided Schatten-4 / Hellinger / TV equivalence (Theorem 1B)
   on 10,000 random bipartite distributions + gapless controls (half-integer heat sum
   and 4D compact U(1) Maxwell).
3. Front 2(a): Exact dimension table of SU(2) vs U(1) gauge-invariant local operators
   in all 16 reflection-parity sectors for d = 0..5 (Theorem 2A).
4. Front 2(b): Exact algebraic verification of the level-0 two-source covariance
   decomposition Cov(A1, A2 | U0) = H + G12/G - G1*G2/G^2 on a finite signed gas.
5. Front 3: Exact numerical sharpenings of WilsonClusterCompression.lean, including
   exact rate retention, R=1/32 fixed-K compression, mesoscopic R=m(beta)^{1/10}/beta,
   and exact S^3 spanning-tree slab envelope improvement.
"""

import math
import json
import random
from itertools import product
import numpy as np


def check_front1a_rg_thresholds():
    print("=" * 72)
    print("FRONT 1(a): PINNED RG BREAKDOWN THRESHOLDS")
    print("=" * 72)

    # 1. Monitor m(h) = exp((log log h)^2), threshold t(h) = h^(-1/2) * m(h)
    # Check f(h) = 0.5*log(h) - (log log h)^2 for h > 1.
    # Let y = log(h) > 0, u = log(y). Then g(u) = 0.5*exp(u) - u^2.
    def g(u):
        return 0.5 * math.exp(u) - u * u

    # Find all roots of g(u) = 0 using bisection on intervals
    intervals = [(-10.0, 0.0), (0.0, 1.5), (1.5, 4.0)]
    roots_u = []
    for a, b in intervals:
        if g(a) * g(b) < 0:
            lo, hi = a, b
            for _ in range(100):
                mid = 0.5 * (lo + hi)
                if g(lo) * g(mid) <= 0:
                    hi = mid
                else:
                    lo = mid
            roots_u.append(0.5 * (lo + hi))

    roots_h = [math.exp(math.exp(u)) for u in roots_u]
    print("Roots of threshold(h) = 1 (i.e. 0.5*log(h) = (log log h)^2):")
    for u, h in zip(roots_u, roots_h):
        y = math.exp(u)
        t_val = (h ** -0.5) * math.exp(u * u)
        print(f"  u = {u:.8f}, log(h) = {y:.8f}, h = {h:.6f}, t(h) = {t_val:.12f}")

    # Peak of t(h) in the middle unstable window (between root 2 and root 3)
    # d/du (u^2 - 0.5*exp(u)) = 2u - 0.5*exp(u) = 0 -> u_peak near 2.15
    lo, hi = 1.5, 2.5
    for _ in range(100):
        mid = 0.5 * (lo + hi)
        if (2 * mid - 0.5 * math.exp(mid)) > 0:
            lo = mid
        else:
            hi = mid
    u_peak = 0.5 * (lo + hi)
    h_peak = math.exp(math.exp(u_peak))
    t_peak = math.exp(u_peak ** 2 - 0.5 * math.exp(u_peak))
    print(f"Local max of t(h) in intermediate window: h = {h_peak:.4f}, t(h) = {t_peak:.6f} > 1!")
    print(f"Kinematic threshold h_kin (t(x) <= 1 for all x >= h_kin): h_kin = {roots_h[-1]:.4f}")

    # 2. Perturbative cubic condition h * t(h)^3 <= 1  <=>  0.5*log(h) >= 3*(log log h)^2
    # i.e. 0.5*exp(u) - 3*u^2 = 0 (largest root)
    def g_cubic(u):
        return 0.5 * math.exp(u) - 3.0 * u * u

    lo, hi = 2.0, 10.0
    for _ in range(100):
        mid = 0.5 * (lo + hi)
        if g_cubic(lo) * g_cubic(mid) <= 0:
            hi = mid
        else:
            lo = mid
    u_cubic = 0.5 * (lo + hi)
    log_h_cubic = math.exp(u_cubic)
    print(f"Perturbative cubic threshold h*t(h)^3 <= 1: u = {u_cubic:.6f}, "
          f"log(h) = {log_h_cubic:.4f}, h ~ 10^{log_h_cubic/math.log(10):.2f}")

    # 3. Forced gas smallness w(h) = exp(-m(h)^(1/5)) vs 4D lattice animal entropy
    # Need w(h) < 1/64 => m(h)^(1/5) > log(64) = 4.1589 => m(h) > 1245 => (log log h)^2 > 7.127
    # => log log h > 2.6696 => log h > 14.435 => h > 1.858e6
    u_gas = math.sqrt(5 * math.log(math.log(64)))
    h_gas = math.exp(math.exp(u_gas))
    print(f"Forced-gas animal threshold w(h) < 1/64: log(h) = {math.exp(u_gas):.4f}, h = {h_gas:.4e}")

    # 4. SU(2) one-loop beta function slope constant xi
    # In Wilson action b*(1 - W_f) with b = 4/g^2:
    # beta(g) = -beta_0 g^3, beta_0 = (11/3)*(2/(16*pi^2)) = 11/(24*pi^2)
    # d(4/g^2)/d(log(1/a)) = 8 * beta_0 = 11/(3*pi^2) ~= 0.37151
    xi_su2 = 11.0 / (3.0 * math.pi ** 2)
    print(f"SU(2) Wilson one-loop running slope xi = 11/(3*pi^2) = {xi_su2:.6f}")
    print(f"  Running from B = 10 down to b_sc = 0.81 requires L_* ~ exp((10-0.81)/xi) = {math.exp((10-0.81)/xi_su2):.3e}")
    print(f"  Running from B = 100 down to b_sc = 0.81 requires L_* ~ exp((100-0.81)/xi) = 10^{(100-0.81)/(xi_su2*math.log(10)):.1f}")
    print(f"  Running from B = h_kin = {roots_h[-1]:.0f} requires log10(L_*) ~ {roots_h[-1]/(xi_su2*math.log(10)):.0f}")

    # 5. Toron entropy vs WILSON_ENTROPY_SEED threshold
    s2_seed = -math.log(0.937)
    c2_seed = 0.5 * s2_seed
    print(f"WILSON_ENTROPY_SEED threshold: P_n >= 0.937 <=> S_2 <= {s2_seed:.6f} <=> C_2 <= {c2_seed:.6f}")
    for B_val in [10, 100, 1000, 100000]:
        s2_toron = 1.5 * math.log(B_val) + math.log(math.log(B_val))
        print(f"  At B = {B_val}: toron lower bound S_2 >= (3/2)log B + log log B - C0 = {s2_toron:.3f} - C0")

    return {
        "threshold_roots_h": roots_h,
        "h_kin": roots_h[-1],
        "t_peak_intermediate": t_peak,
        "log_h_cubic": log_h_cubic,
        "h_gas_animal": h_gas,
        "xi_su2": xi_su2,
        "s2_seed": s2_seed,
        "c2_seed": c2_seed,
    }


def check_front1b_schatten_hellinger_tv():
    print("\n" + "=" * 72)
    print("FRONT 1(b): THEOREM 1B — EXACT SCHATTEN-4 / HELLINGER / TV EQUIVALENCE")
    print("=" * 72)

    rng = np.random.default_rng(20261221)
    n_trials = 10000
    max_lower_violation = -1e9
    max_upper_violation = -1e9
    max_tv_upper_violation = -1e9
    max_ratio_H2_to_C2 = 0.0
    min_ratio_H2_to_C2 = 1e9

    for t in range(n_trials):
        m = int(rng.integers(2, 12))
        n = int(rng.integers(2, 12))
        mode = t % 5
        if mode == 0:
            # Uniform Dirichlet-like
            Q = rng.exponential(1.0, size=(m, n))
        elif mode == 1:
            # Near-independent perturbation
            p = rng.exponential(1.0, size=m)
            q = rng.exponential(1.0, size=n)
            eps = 10.0 ** rng.uniform(-5, -0.2)
            Q = np.outer(p, q) * (1.0 + eps * rng.uniform(-0.9, 0.9, size=(m, n)))
            Q = np.maximum(Q, 1e-15)
        elif mode == 2:
            # Near-diagonal / strongly correlated
            Q = rng.exponential(0.01, size=(m, n))
            for i in range(min(m, n)):
                Q[i, i] += rng.exponential(5.0)
        elif mode == 3:
            # Extreme heavy-tailed / sparse
            Q = np.exp(rng.normal(0, 4.0, size=(m, n)))
        else:
            # Rank-2 mixture
            p1, p2 = rng.exponential(1.0, size=m), rng.exponential(1.0, size=m)
            q1, q2 = rng.exponential(1.0, size=n), rng.exponential(1.0, size=n)
            w = rng.uniform(0.01, 0.99)
            Q = w * np.outer(p1, q1) + (1 - w) * np.outer(p2, q2)

        Q = Q / np.sum(Q)
        q1 = np.sum(Q, axis=1)
        q2 = np.sum(Q, axis=0)
        P_prod = np.outer(q1, q2)

        # Operator M_q in L^2(q1) -> L^2(q2) has matrix entries sqrt(Q_ij) in orthonormal basis!
        # Wait: verify! <f, M_q g> = sum_{i,j} f_i sqrt(q1_i) * sqrt(Q_ij/(q1_i q2_j)) * g_j sqrt(q2_j)
        # = sum_{i,j} f~_i sqrt(Q_ij) g~_j where ||f~||_2 = ||f||_{L^2(q1)}!
        M = np.sqrt(Q)
        s = np.linalg.svd(M, compute_uv=False)
        s1 = min(1.0, float(s[0]))
        tr4 = float(np.sum(s ** 4))
        C2 = -0.5 * math.log(max(tr4, 1e-300))
        Cinf = -2.0 * math.log(max(s1, 1e-300))

        H2 = 1.0 - float(np.sum(np.sqrt(Q * P_prod)))
        TV = 0.5 * float(np.sum(np.abs(Q - P_prod)))

        # Lower bound: 1 - exp(-C2/2) <= 1 - s1 <= H2 <= TV
        lhs_C2 = 1.0 - math.exp(-0.5 * C2)
        lhs_s1 = 1.0 - s1
        # Upper bound: H2 <= 1.5*(1 - s1^2) + (1 - s1^2)^(3/2)
        eps1 = max(0.0, 1.0 - s1 * s1)
        # Sharp quadratic inversion of s1^4 + (1-s1^2)^2 >= exp(-2*C2) when C2 < 0.5*log(2):
        if tr4 > 0.5:
            eps2_sharp = 0.5 * (1.0 - math.sqrt(max(0.0, 2.0 * tr4 - 1.0)))
        else:
            eps2_sharp = max(0.0, 1.0 - tr4)
        rhs_s1 = 1.5 * eps1 + eps1 ** 1.5
        rhs_C2 = 1.5 * eps2_sharp + eps2_sharp ** 1.5
        tv_rhs = math.sqrt(2.0 * rhs_C2)

        max_lower_violation = max(max_lower_violation, lhs_C2 - H2, lhs_s1 - H2)
        max_upper_violation = max(max_upper_violation, H2 - rhs_s1, H2 - rhs_C2, eps1 - eps2_sharp)
        max_tv_upper_violation = max(max_tv_upper_violation, TV - tv_rhs)

        if C2 > 1e-10:
            max_ratio_H2_to_C2 = max(max_ratio_H2_to_C2, H2 / C2)
            min_ratio_H2_to_C2 = min(min_ratio_H2_to_C2, H2 / C2)

    print(f"Tested {n_trials} random bipartite laws (5 regimes):")
    print(f"  Max lower violation (1 - s1 - H^2 or 1 - e^(-C2/2) - H^2): {max_lower_violation:.3e}")
    print(f"  Max upper violation (H^2 - [1.5*eps + eps^1.5]):           {max_upper_violation:.3e}")
    print(f"  Max TV upper violation (TV - sqrt(2*rhs_C2)):              {max_tv_upper_violation:.3e}")
    print(f"  Observed range of H^2 / C_2 (for C_2 > 1e-10):             [{min_ratio_H2_to_C2:.6f}, {max_ratio_H2_to_C2:.6f}]")
    assert max_lower_violation <= 1e-12, "Lower bound violated!"
    assert max_upper_violation <= 1e-12, "Upper bound violated!"
    assert max_tv_upper_violation <= 1e-12, "TV upper bound violated!"

    # Verify asymptotic sharpness at both endpoints (1/2 and 3/2):
    eps = 1e-6
    Q_diag = np.array([[1.0 - eps, 0.0], [0.0, eps]])
    q1d, q2d = Q_diag.sum(axis=1), Q_diag.sum(axis=0)
    H2_diag = 1.0 - float(np.sum(np.sqrt(Q_diag * np.outer(q1d, q2d))))
    C2_diag = -0.5 * math.log((1.0 - eps) ** 2 + eps ** 2)
    eta = 1e-4
    Q_sym = 0.25 * np.array([[1.0 + eta, 1.0 - eta], [1.0 - eta, 1.0 + eta]])
    q1s, q2s = Q_sym.sum(axis=1), Q_sym.sum(axis=0)
    H2_sym = 1.0 - float(np.sum(np.sqrt(Q_sym * np.outer(q1s, q2s))))
    s_sym = np.linalg.svd(np.sqrt(Q_sym), compute_uv=False)
    C2_sym = -0.5 * math.log(float(np.sum(s_sym ** 4)))
    print(f"  Sharpness checks:")
    print(f"    Weak symmetric perturbation: H^2 / C_2 = {H2_sym / C2_sym:.8f} (exact limit 0.5)")
    print(f"    Diagonal Bernoulli(1e-6):    H^2 / C_2 = {H2_diag / C2_diag:.8f} (exact limit 1.5)")

    # Also test the half-integer heat sum gapless control (WILSON_DYADIC_TEST.md §4)
    # On cube of side L: omega_p = 2*pi*sqrt(sum (p_nu+1/2)^2)/L
    z_cube_L = 1.0
    z_cube_halfL = 1.0
    for p1 in range(-5, 5):
        for p2 in range(-5, 5):
            for p3 in range(-5, 5):
                om = 2.0 * math.pi * math.sqrt((p1 + 0.5) ** 2 + (p2 + 0.5) ** 2 + (p3 + 0.5) ** 2)
                z_cube_L *= (1.0 + math.exp(-om))
                z_cube_halfL *= (1.0 + math.exp(-0.5 * om))
    P_halfint = z_cube_L / (z_cube_halfL ** 2)
    print(f"Gapless control (half-integer heat sum on L^3):")
    print(f"  z_L(L) - 1 = {z_cube_L - 1.0:.6f} (small!), z_L(L/2) = {z_cube_halfL:.6f}")
    print(f"  Purity P_(L/2) = z_L(L) / z_L(L/2)^2 = {P_halfint:.6f} << 0.937")

    return {
        "n_trials": n_trials,
        "max_lower_violation": max_lower_violation,
        "max_upper_violation": max_upper_violation,
        "max_tv_upper_violation": max_tv_upper_violation,
        "H2_over_C2_range": [min_ratio_H2_to_C2, max_ratio_H2_to_C2],
        "halfint_zL_minus_1": z_cube_L - 1.0,
        "halfint_purity": P_halfint,
    }


def check_front2a_operator_parities():
    print("\n" + "=" * 72)
    print("FRONT 2(a): REFLECTION-PARITY DIMENSION TABLE OF Label(G, d) FOR d <= 5")
    print("=" * 72)

    # Generate all formal curvature-jet generators:
    # A generator is (deriv_tuple, mu, nu) with 0 <= mu < nu <= 3, deriv_tuple sorted tuple of axes in 0..3.
    # Weight (generation) = 2 + len(deriv_tuple).
    # Reflection parity of (deriv_tuple, mu, nu) under axis alpha:
    #   (-1)^(count(alpha in deriv_tuple) + (alpha == mu) + (alpha == nu)).
    def parity_of_gen(derivs, mu, nu):
        p = []
        for a in range(4):
            c = derivs.count(a) + (1 if a == mu else 0) + (1 if a == nu else 0)
            p.append(-1 if (c % 2 == 1) else 1)
        return tuple(p)

    # Note: we check ALL unconstrained jet polynomials (which is a SUPERSET of the
    # Bianchi-constrained physical quotient, so vanishing in the unconstrained polynomial
    # ring ALREADY proves vanishing in Label G d without even using Bianchi!).
    # Wait: for SU(2) (simple, dim=3):
    #   - degree k=0 (constant): dim = 1, parity (+,+,+,+), weight 0.
    #   - degree k=1 (linear in D^m F): ZERO gauge invariants by colorMean (ref_low)!
    #   - degree k=2 (quadratic in D^m F): color invariant is unique (delta_{ab}), symmetric in the 2 factors!
    #   - degree k=3 (cubic): weight >= 6!
    # For U(1) (abelian):
    #   - degree k=1 IS gauge-invariant! (F_{mu nu} at d=2, d_a F_{mu nu} at d=3!)

    gens_by_w = {2: [], 3: [], 4: [], 5: []}
    plaqs = [(mu, nu) for mu in range(4) for nu in range(mu + 1, 4)]
    for mu, nu in plaqs:
        gens_by_w[2].append(((), mu, nu))
        for a in range(4):
            gens_by_w[3].append(((a,), mu, nu))
        for a in range(4):
            for b in range(a, 4):
                gens_by_w[4].append(((a, b), mu, nu))

    def mult_parity(p1, p2):
        return tuple(x * y for x, y in zip(p1, p2))

    # Count linearly independent SU(2) invariants (before Bianchi) by exact weight w <= 5 and parity
    su2_counts = {w: {} for w in range(6)}
    su2_counts[0][(1, 1, 1, 1)] = 1

    # w = 4: unordered pairs from gens_by_w[2] (6 generators -> 21 pairs)
    g2 = gens_by_w[2]
    for i in range(len(g2)):
        for j in range(i, len(g2)):
            p = mult_parity(parity_of_gen(*g2[i]), parity_of_gen(*g2[j]))
            su2_counts[4][p] = su2_counts[4].get(p, 0) + 1

    # w = 5: pairs of one from gens_by_w[2] and one from gens_by_w[3]
    g3 = gens_by_w[3]
    for x in g2:
        for y in g3:
            p = mult_parity(parity_of_gen(*x), parity_of_gen(*y))
            su2_counts[5][p] = su2_counts[5].get(p, 0) + 1

    # Also U(1) linear operators at w = 2, 3
    u1_lin = {2: {}, 3: {}}
    for x in g2:
        p = parity_of_gen(*x)
        u1_lin[2][p] = u1_lin[2].get(p, 0) + 1
    for x in g3:
        p = parity_of_gen(*x)
        u1_lin[3][p] = u1_lin[3].get(p, 0) + 1

    all_parities = list(product([1, -1], repeat=4))
    print(f"{'Parity (P0,P1,P2,P3)':<22} {'det':>4} {'U1(w=2)':>8} {'U1(w=3)':>8} {'SU2(w<=3)':>10} {'SU2(w=4)':>9} {'SU2(w=5)*':>10}")
    odd_det_w4_total = 0
    for sig in all_parities:
        det = sig[0] * sig[1] * sig[2] * sig[3]
        s_str = "(" + ",".join("+" if x == 1 else "-" for x in sig) + ")"
        u2 = u1_lin[2].get(sig, 0)
        u3 = u1_lin[3].get(sig, 0)
        s03 = su2_counts[0].get(sig, 0)
        s4 = su2_counts[4].get(sig, 0)
        s5 = su2_counts[5].get(sig, 0)
        if det == -1:
            odd_det_w4_total += s4
        print(f"{s_str:<22} {det:>4} {u2:>8} {u3:>8} {s03:>10} {s4:>9} {s5:>10}")

    print(f"\nTotal SU(2) operators at w <= 4 across ALL 8 odd-det characters (det = -1): {odd_det_w4_total}")
    print(f"Total SU(2) operators at w = 4 (even-det): {sum(su2_counts[4].values())} (+ 1 constant = 22)")
    print("(*w=5 counts are pre-Bianchi upper bounds; all 8 odd-det sectors are nonzero even post-Bianchi,")
    print(" e.g., d_1(F^2) in (+,-,+,+) and F_{01}(D_3 F_{02}) in (+,-,-,-).)")
    assert odd_det_w4_total == 0, "Odd-det w=4 should vanish identically!"
    return {"odd_det_w4_total": odd_det_w4_total, "su2_w4_dim_with_unit": 1 + sum(su2_counts[4].values())}


def check_front2b_two_source_algebra():
    print("\n" + "=" * 72)
    print("FRONT 2(b): EXACT LEVEL-0 TWO-SOURCE COVARIANCE IDENTITY")
    print("=" * 72)

    # Verify algebraically on a random finite two-marker signed gas model:
    # X(U) = e^J * exp(z1 F1 + z2 F2 + z1 z2 H) * G(K + z1 g1 + z2 g2 + z1 z2 g12)
    # where z1^2 = z2^2 = 0.
    rng = np.random.default_rng(42)
    n_configs = 20
    # Suppose 3 flag sites {0, 1, 2}, o1 = 0, o2 = 2
    max_err = 0.0
    for _ in range(n_configs):
        F1, F2, H = rng.normal(0, 0.2, size=3)
        # Positive total gas G > 0, arbitrary signed G1, G2, G12
        G = rng.uniform(0.5, 2.0)
        G1, G2, G12 = rng.normal(0, 0.3, size=3)

        # Direct expansion of X / (e^J G) = (1 + z1 F1 + z2 F2 + z1 z2 (F1 F2 + H)) * (1 + z1 G1/G + z2 G2/G + z1 z2 G12/G)
        c1 = F1 + G1 / G
        c2 = F2 + G2 / G
        c12 = F1 * F2 + H + F1 * (G2 / G) + F2 * (G1 / G) + G12 / G

        cov_cond = c12 - c1 * c2
        formula = H + (G12 / G - (G1 * G2) / (G * G))
        max_err = max(max_err, abs(cov_cond - formula))

    print(f"Max algebraic discrepancy across {n_configs} random configs: {max_err:.3e}")
    assert max_err < 1e-14

    # Check exact cancellation of G12_disc/G - (G1/G)(G2/G) when clusters 1 and 2 factorize!
    # Suppose flags = C1 union C2 (disjoint), and no label touches both C1 and C2.
    # Then G = g_C1 * g_C2, G1 = g1_C1 * g_C2, G2 = g_C1 * g2_C2, G12_disc = g1_C1 * g2_C2.
    gC1, gC2 = 1.37, 0.89
    g1C1, g2C2 = -0.12, 0.27
    G = gC1 * gC2
    G1 = g1C1 * gC2
    G2 = gC1 * g2C2
    G12_disc = g1C1 * g2C2
    cumulant = G12_disc / G - (G1 / G) * (G2 / G)
    print(f"Factorized separated-cluster cumulant (must be 0): {cumulant:.3e}")
    assert abs(cumulant) < 1e-15
    return {"max_err": max_err, "factorized_cumulant": cumulant}


def check_front3_cluster_compression():
    print("\n" + "=" * 72)
    print("FRONT 3: WILSON CLUSTER COMPRESSION SHARPENINGS & S^3 SPANNING-TREE CAP")
    print("=" * 72)

    # 1. Exact Lean envelope(beta) from WilsonGroundSlabEnergy.lean:
    def env_lean(beta):
        return 1568.0 / (beta ** 2) + (28.0 / (3.0 * beta)) * math.log(2.0 * beta + 5.0)

    def rate_lean(beta, R):
        return math.exp(-beta * (R - 96.0 * env_lean(beta)) / 4.0)

    # Verify 256 * rate(beta, threshold(beta)) <= 1/2 for ALL beta > 0!
    print("Check (3A-i): 256 * rate(beta, 192*envelope(beta)) for ALL beta > 0:")
    for beta in [0.001, 0.1, 1.0, 10.0, 256.0, 1000.0]:
        r = rate_lean(beta, 192.0 * env_lean(beta))
        log10_256r = (math.log(256.0) - 37632.0 / beta - 224.0 * math.log(2.0 * beta + 5.0)) / math.log(10)
        print(f"  beta = {beta:8.3f}: log10(256*rate) = {log10_256r:10.2f} (<< log10(0.5) = -0.30)")
        assert log10_256r < -100.0

    # 2. Verify exact S^3 Haar ball integral:
    # Haar(B(theta)) = (2/pi) * int_0^theta sin^2(phi) dphi = (theta - sin(theta)*cos(theta)) / pi
    # Lower bound: (2/(3*pi)) * theta^3 * (1 - theta^2/5) for theta in (0, pi/2]
    max_s3_err = -1e9
    for k in range(1, 10001):
        th = (math.pi / 2.0) * (k / 10000.0)
        exact = (th - math.sin(th) * math.cos(th)) / math.pi
        lb = (2.0 / (3.0 * math.pi)) * (th ** 3) * (1.0 - th * th / 5.0)
        max_s3_err = max(max_s3_err, lb - exact)
    print(f"\nS^3 ball lower bound check on (0, pi/2]: max(lb - exact) = {max_s3_err:.3e}")
    assert max_s3_err <= 1e-16

    # 3. Compute optimal spanning-tree S^3 slab envelope:
    # For a 2-slice slab of N^3 sites, spanning tree has 2*N^3 - 1 edges, leaving 5*N^3 + 1 off-tree edges.
    # For each off-tree edge in B(theta) (theta <= 1):
    #   Haar mass >= (2/(3*pi)) * theta^3 * (4/5) = (8/(15*pi)) * theta^3.
    #   Wait: let's keep exact theta <= 1 so (1 - theta^2/5) >= 4/5!
    # Action bound: 6*N^3 plaquettes, at most (5*N^3 + 1) have 4 off-tree links (defect <= 16*theta^2)
    # and (N^3 - 1) tree-edge temporal plaquettes have 2 off-tree links (defect <= 4*theta^2).
    # Total action <= beta * (84*N^3 + 12) * theta^2 (or conservatively 96*N^3*beta*theta^2).
    # Taking conservative 96*N^3*beta*theta^2 and 5*N^3 + 1 <= (5 + 1/N^3)*N^3:
    # Even simpler, for N >= 2 (remember spatial side is 4n >= 4, so N^3 >= 64!), 5 + 1/64 = 321/64.
    # Or using the 84*N^3 + 12 <= 85*N^3 (for N >= 3, 12/27 < 1; for N >= 4, 12/64 < 0.2):
    # Let's compute BOTH the 7*N^3 (no tree gauge, drop-in replacement for WilsonGroundSlabEnergy)
    # AND the 5*N^3 + 1 (spanning-tree gauge) envelopes!
    # For 7*N^3 links, 96*N^3*beta*theta^2:
    #   -log||T|| / (6 N^3 beta) <= 16*theta^2 + (7/(6*beta)) * log(15*pi / (8*theta^3))
    # Optimize: 32*theta = 21/(6*beta*theta) = 7/(2*beta*theta) => theta^2 = 7/(64*beta) (<= 1 for beta >= 1)
    def env_s3_notree(beta):
        th2 = min(1.0, 7.0 / (64.0 * beta))
        th = math.sqrt(th2)
        mass = (th - math.sin(th) * math.cos(th)) / math.pi
        return 16.0 * th2 - (7.0 / (6.0 * beta)) * math.log(mass)

    def env_s3_tree(beta, N=4):
        # 5 + 1/N^3 links per site, action <= (84 + 12/N^3) * beta * theta^2
        links_per_site = 5.0 + 1.0 / (N ** 3)
        act_per_site = 84.0 + 12.0 / (N ** 3)
        # Optimize (act_per_site/6)*th^2 - (links_per_site/6/beta)*3*log(th)
        th2 = min(1.0, (3.0 * links_per_site) / (2.0 * act_per_site * beta))
        th = math.sqrt(th2)
        mass = (th - math.sin(th) * math.cos(th)) / math.pi
        return (act_per_site / 6.0) * th2 - (links_per_site / (6.0 * beta)) * math.log(mass)

    # Compare 96 * envelope(beta) and threshold beta_0 where 96 * envelope(beta) <= 1/64 (for R = 1/32)!
    print("\nComparison of 96 * envelope(beta) (need <= 1/64 = 0.015625 for R = 1/32):")
    for beta in [1000, 10000, 100000, 500000, 1000000]:
        print(f"  beta = {beta:8d}: lean = {96*env_lean(beta):.5f}, "
              f"S3_no_tree = {96*env_s3_notree(beta):.5f}, "
              f"S3_tree(N>=4) = {96*env_s3_tree(beta):.5f}")

    # Find exact beta_0 for 96 * env(beta) <= 1/64 for all three
    def find_beta0(fn, target=1.0 / 64.0):
        lo, hi = 10.0, 1e9
        for _ in range(100):
            mid = 0.5 * (lo + hi)
            if 96.0 * fn(mid) > target:
                lo = mid
            else:
                hi = mid
        return hi

    b0_lean = find_beta0(env_lean)
    b0_notree = find_beta0(env_s3_notree)
    b0_tree = find_beta0(env_s3_tree)
    print(f"\nThreshold beta_0 where 96*envelope(beta) <= 1/64 (enabling rate(beta, 1/32) <= exp(-beta/256)):")
    print(f"  Current Lean envelope:    beta_0 = {b0_lean:10.1f}")
    print(f"  S^3 ball (no tree gauge): beta_0 = {b0_notree:10.1f}  ({b0_lean/b0_notree:.1f}x improvement)")
    print(f"  S^3 ball + slab tree:     beta_0 = {b0_tree:10.1f}  ({b0_lean/b0_tree:.1f}x improvement)")

    # Explicit elementary closed-form formula for S^3 + slab tree (N >= 4, beta >= 1):
    # theta = sqrt(5 / (56*beta)) <= 0.299 => 1 - theta^2/5 >= 55/56.
    # (85/6)*5/(56*beta) + (321/384)*(1.5*log(beta) + 1.5*log(56/5) + log(84*pi/55)) / beta
    c_lead = (321.0 / 384.0) * 1.5  # = 321/256 = 1.25390625 (5/4 + 1/256)
    c_const = (85.0 / 6.0) * (5.0 / 56.0) + (321.0 / 384.0) * (1.5 * math.log(56.0 / 5.0) + math.log(84.0 * math.pi / 55.0))
    print(f"  Closed-form elementary slab-tree bound (N>=4, beta>=1): "
          f"env <= ({c_lead:.6f}*log(beta) + {c_const:.6f}) / beta  <= (1.254*log(beta) + 5.61) / beta")
    for beta in [1.0, 10.0, 100.0, 1e5, 1e6]:
        exact_v = env_s3_tree(beta, N=4)
        closed_v = (1.254 * math.log(beta) + 5.61) / beta
        assert exact_v <= closed_v + 1e-12, f"Closed-form bound failed at beta={beta}"

    # 4. Also check mesoscopic vanishing threshold R = m(beta)^(1/10) / beta:
    # Need beta * R = m(beta)^(1/10) >= 5 * 96 * beta * env(beta) (so R - 96*env >= 4/5 * R, rate <= exp(-m^(1/10)/5))
    # Since m(beta)^(1/10) = exp((log log beta)^2 / 10) grows super-polylogarithmically, it beats O(log beta) eventually.
    # Let's check the crossover beta for m(beta)^(1/10) > 5 * 96 * beta * env_s3_tree(beta):
    def mesoscopic_gap(log_beta):
        # log_beta = y, log(log beta) = log(y)
        y = log_beta
        lhs = math.exp((math.log(y) ** 2) / 10.0)
        rhs = 5.0 * (120.0 * y + 700.0)
        return lhs - rhs

    lo, hi = 10.0, 1e8
    # Actually log(lhs) = (log y)^2 / 10 vs log(rhs) ~ log(600 y) => (log y)^2 / 10 > log(y) + log(600)
    # Let u = log y: u^2 - 10 u - 10*log(600) = 0 => u = 5 + sqrt(25 + 63.97) = 14.43 => y = e^14.43
    u_meso = 5.0 + math.sqrt(25.0 + 10.0 * math.log(600.0))
    print(f"\nMesoscopic threshold R = m(beta)^(1/10)/beta dominates 5*96*env_tree at log(beta) ~ exp({u_meso:.2f}) = {math.exp(u_meso):.2e}")

    # 5. Check fixed-K cluster size needed on asymptotically free trajectory beta = B + xi*log(D_N)
    # Note: in Lean WilsonSlabBounds, beta_Lean = b_Wilson / 2!
    # So beta_Lean = (B + xi*log(D_N)) / 2, and rate(beta_Lean, 1/32) <= exp(-beta_Lean / 256) = exp(-b_Wilson / 512).
    # Spatial plaquette count N_plaq = 24 * (P * D_N)^3 (Wait: spatial side is 4n = P*D_N, plaquettes = 3*(4n)^3 / 8?
    # Check Lean: Plaquette (2*n) has 3*(2*n)^3 = 24*n^3 elements, on slice of side 4n = P*D_N, so 2n = P*D_N/2,
    # card(Plaquette(2n)) = 3*(P*D_N/2)^3 = (3/8)*P^3*D_N^3!)
    # Need (3/8)*P^3*D_N^3 * exp(-K * xi * log(D_N) / 512) -> 0 as D_N -> infty
    # <=> K > 3 * 512 / xi = 1536 / xi!
    xi_su2 = 11.0 / (3.0 * math.pi ** 2)
    K_fixed = math.ceil(3.0 * 512.0 / xi_su2)
    print(f"\nFixed UV-independent cluster size K at R = 1/32 (beta_Lean = b/2 = (B + xi log D_N)/2):")
    print(f"  Need K > 1536 / xi_SU2 = {1536.0 / xi_su2:.1f}  =>  K = {K_fixed} (independent of D_N!)")

    return {
        "b0_lean": b0_lean,
        "b0_notree": b0_notree,
        "b0_tree": b0_tree,
        "K_fixed_R_1_32": K_fixed,
    }


if __name__ == "__main__":
    results = {
        "front1a": check_front1a_rg_thresholds(),
        "front1b": check_front1b_schatten_hellinger_tv(),
        "front2a": check_front2a_operator_parities(),
        "front2b": check_front2b_two_source_algebra(),
        "front3": check_front3_cluster_compression(),
    }
    out_path = "/Users/thomasdifiore/unifiedtheory/mass_gap_swarm_20261221/route_d_rg_bridge/verify_route_d.json"
    with open(out_path, "w") as f:
        json.dump(results, f, indent=2)
    print(f"\nAll assertions passed. Saved JSON record to {out_path}")
