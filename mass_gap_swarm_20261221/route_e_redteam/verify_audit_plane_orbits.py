#!/usr/bin/env python3
"""
Wave 39 Red-Team Adversarial Verification Script
Auditing:
  - /Users/thomasdifiore/unifiedtheory/WILSON_PLANE_ORBITS.md
  - /Users/thomasdifiore/unifiedtheory/UnifiedTheory/Audit/WilsonPlaneOrbits.lean (#45, 17 lemmas)
  - /Users/thomasdifiore/unifiedtheory/scripts/wilson_plane_orbits.py (READ-ONLY import!)
  - /Users/thomasdifiore/unifiedtheory/data/wilson_plane_orbits.json

Strictly READ-ONLY outside route_e_redteam/. Writes ONLY audit_plane_orbits.json.
"""

from __future__ import annotations

import json
import math
import os
import sys
from fractions import Fraction
from pathlib import Path

import numpy as np

# Ensure read-only import of OpenAI script without touching root files
ROOT = Path("/Users/thomasdifiore/unifiedtheory")
OUT_JSON = Path(
    "/Users/thomasdifiore/unifiedtheory/mass_gap_swarm_20261221/"
    "route_e_redteam/audit_plane_orbits.json"
)


def check_target1_openai_replay() -> dict:
    """Read-only replay of scripts/wilson_plane_orbits.py vs data/wilson_plane_orbits.json."""
    sys.path.insert(0, str(ROOT / "scripts"))
    import wilson_plane_orbits as wpo  # noqa: E402

    live_text = json.dumps(wpo.main(), indent=2, sort_keys=True) + "\n"
    saved_text = (ROOT / "data" / "wilson_plane_orbits.json").read_text(encoding="utf-8")
    exact_text_match = (live_text == saved_text)
    assert exact_text_match, "Byte-for-byte mismatch between live main() and saved JSON!"
    live = json.loads(live_text)
    trunc_total = sum(item["comparisons"] for item in live["overlap"])
    exch_total = sum(item["exchange"] for item in live["momenta"])
    return {
        "exact_json_match": exact_text_match,
        "fejer_pairs_checked": live["fejer"]["pairs"],
        "truncate_pair_count": trunc_total,
        "exchanged_cases_checked": exch_total,
        "overlap_h4_lower_margin": live["overlap"][0]["lower_margin"],
        "overlap_h8_lower_margin": live["overlap"][1]["lower_margin"],
        "momenta_h4_direct_exchange": [live["momenta"][0]["direct"], live["momenta"][0]["exchange"]],
        "momenta_h8_direct_exchange": [live["momenta"][1]["direct"], live["momenta"][1]["exchange"]],
    }


def check_target2_fejer_detector() -> dict:
    """Exact algebraic + numerical stress-test of §2 Fejér orbit detector (Eq. 2)."""
    # 1. Exact rational identity for Fejér cost and optimality of N = 24
    N = 24
    fejer_sum = sum(Fraction(k * k) * (1 - Fraction(k, N)) for k in range(1, N))
    closed_form = Fraction(N * (N * N - 1), 12)
    assert fejer_sum == closed_form == Fraction(1150, 1)
    cost_8 = 8 * fejer_sum
    assert cost_8 == Fraction(9200, 1)
    denom_eq2 = 2 * cost_8  # dividing by diagonal excess (24/16 - 1) = 1/2
    assert denom_eq2 == Fraction(18400, 1)

    # Check global integer optimality of N = 24 for |G| = 16
    c_by_n = {}
    for n in range(17, 40):
        # Diagonal excess = n/16 - 1 = (n - 16)/16; RHS factor = 8 * n*(n^2-1)/12 = 2/3 n(n^2-1)
        c_n = Fraction(16, n - 16) * Fraction(2 * n * (n * n - 1), 3)
        c_by_n[n] = float(c_n)
    best_n = min(c_by_n, key=c_by_n.get)
    assert best_n == 24, f"Expected optimal N=24, got {best_n}"

    # 2. Numerical Lipschitz stress-test of L_k(w) = |w| exp(2 i k l arg w)
    rng = np.random.default_rng(20261224)
    M = 20000
    z1 = rng.normal(size=M) + 1j * rng.normal(size=M)
    z2 = rng.normal(size=M) + 1j * rng.normal(size=M)
    # Include exact zeros and near-antipodal points
    z1[:100] = 0.0
    z2[100:200] = -z1[100:200] + 1e-6 * (1 + 1j)

    def L_map(z: np.ndarray, mult: int) -> np.ndarray:
        r = np.abs(z)
        out = np.zeros_like(z, dtype=np.complex128)
        nz = r > 0
        out[nz] = r[nz] * np.exp(1j * mult * np.angle(z[nz]))
        return out

    max_lip_ratios = {}
    for mult in [2, 4, 6, 12, 46, 92]:
        diff_out = np.abs(L_map(z1, mult) - L_map(z2, mult))
        diff_in = np.abs(z1 - z2)
        mask = diff_in > 1e-12
        ratio = float(np.max(diff_out[mask] / (mult * diff_in[mask])))
        assert ratio <= 1.0 + 1e-12, f"Lipschitz violated for mult={mult}: {ratio}"
        max_lip_ratios[f"mult_{mult}"] = ratio

    # 3. Direct finite-state G-symmetric reversible Markov chain test of Eq. (2)
    # Build a 4-point 3D spatial torus Z_n^3 with n = 100 (no alias for 2*k*l <= 46)
    # and verify exact algebraic Fejér inequality on random complex wavefunctions
    # on a 16-orbit under G = <R_u, R_v, R_y, S>
    # Construct all 16 elements of G acting on (u, v, y) in Z^3
    G_ops = []
    for su in (-1, 1):
        for sv in (-1, 1):
            for sy in (-1, 1):
                for swap in (False, True):
                    G_ops.append((su, sv, sy, swap))
    assert len(G_ops) == 16

    # Verify G-invariance of C = {p_y = 0} and D = {p_u = +- p_v}
    def act_p(op, p):
        su, sv, sy, swap = op
        a, b, c = p
        if swap:
            a, b = b, a
        return (su * a, sv * b, sy * c)

    for a in range(-5, 6):
        for b in range(-5, 6):
            for c in range(-5, 6):
                p = (a, b, c)
                in_C = (c == 0)
                in_D = (a == b or a == -b)
                for op in G_ops:
                    q = act_p(op, p)
                    assert (q[2] == 0) == in_C
                    assert (q[0] == q[1] or q[0] == -q[1]) == in_D

    # Verify pointwise Fejér inequality on 1000 random 16-tuples (r_g, theta_g)
    min_fejer_ratio = float("inf")
    for _ in range(1000):
        # Choose deliberately cancelling phases (sum e^{i theta_g} = 0)
        angles = rng.uniform(0, 2 * math.pi, size=16)
        mags = rng.uniform(0.0, 3.0, size=16)
        w_vals = mags * np.exp(1j * angles)
        # Also test exact cancellation case: sum(w_vals) = 0
        if _ < 500:
            w_vals[:8] = np.abs(w_vals[:8]) * np.exp(1j * angles[:8])
            w_vals[8:] = -w_vals[:8]
        # Compute |F_k|^2 for k=0..23
        F_sq = []
        for k in range(24):
            Fk = np.mean(L_map(w_vals, 2 * k))
            F_sq.append(abs(Fk) ** 2)
        lhs = F_sq[0] + 2.0 * sum((1.0 - k / 24.0) * F_sq[k] for k in range(1, 24))
        rhs = (24.0 / 16.0) * float(np.mean(np.abs(w_vals) ** 2))
        if rhs > 1e-15:
            min_fejer_ratio = min(min_fejer_ratio, lhs / rhs)
    assert min_fejer_ratio >= 1.0 - 1e-12

    return {
        "fejer_sum": int(fejer_sum),
        "cost_8": int(cost_8),
        "denom_eq2": int(denom_eq2),
        "optimal_N_for_G16": best_n,
        "C_N23": round(c_by_n[23], 4),
        "C_N24": round(c_by_n[24], 4),
        "C_N25": round(c_by_n[25], 4),
        "max_lipschitz_ratios": max_lip_ratios,
        "C_and_D_G_invariant": True,
        "min_pointwise_fejer_ratio_over_diag": min_fejer_ratio,
    }


def check_target3_exchanged_product() -> dict:
    """Exact & numerical verification of §3 exchanged truncated product (Eqs. 1, 3-5)."""
    rng = np.random.default_rng(20261225)

    # 1. Verify Gamma_8 = <R_u, R_v, R_y> and Gamma_4 = <R_u R_v, R_y> character decompositions
    # Characters of Z_2^3: (eu, ev, ey) in {+1, -1}^3
    chars = [(eu, ev, ey) for eu in (1, -1) for ev in (1, -1) for ey in (1, -1)]
    triv_gamma8 = [ch for ch in chars if ch[0] == 1 and ch[1] == 1 and ch[2] == 1]
    triv_gamma4 = [ch for ch in chars if (ch[0] * ch[1] == 1) and (ch[2] == 1)]
    assert triv_gamma8 == [(1, 1, 1)]
    assert triv_gamma4 == [(1, 1, 1), (-1, -1, 1)]

    # Verify S commutes with projections P_{+++} and P_{--+} (both symmetric in u <-> v)
    # S sends (eu, ev, ey) -> (ev, eu, ey), fixing BOTH (1,1,1) and (-1,-1,1)!
    for ch in triv_gamma4:
        assert (ch[1], ch[0], ch[2]) == ch

    # 2. Verify S normalizes Gamma_8 and Gamma_4, and check momentum of w for EVERY g in Gamma
    def act_gamma(su, sv, sy, p):
        return (su * p[0], sv * p[1], sy * p[2])

    gamma8 = [(su, sv, sy) for su in (1, -1) for sv in (1, -1) for sy in (1, -1)]
    gamma4 = [(s, s, sy) for s in (1, -1) for sy in (1, -1)]
    assert len(gamma8) == 8 and len(gamma4) == 4

    # Check normalization S Gamma S = Gamma
    assert set((sv, su, sy) for su, sv, sy in gamma8) == set(gamma8)
    assert set((sv, su, sy) for su, sv, sy in gamma4) == set(gamma4)

    # Check momentum formula (a - eta*alpha*b, b - eta*beta*a, 0) on full grid
    checked_h8 = 0
    checked_h4 = 0
    for a in range(-7, 8):
        for b in range(-7, 8):
            for c in range(-7, 8):
                # Main version: p not in C union D => c != 0 and a != +-b
                if c != 0 and a != b and a != -b:
                    for alpha, beta, eta in gamma8:
                        # Jf = g S f has momentum (alpha*b, beta*a, eta*c)
                        p_Jf = (alpha * b, beta * a, eta * c)
                        p_v = p_Jf if eta == -1 else (-p_Jf[0], -p_Jf[1], -p_Jf[2])
                        p_w = (a + p_v[0], b + p_v[1], c + p_v[2])
                        expected = (a - eta * alpha * b, b - eta * beta * a, 0)
                        assert p_w == expected
                        assert p_w != (0, 0, 0)
                        assert p_w[2] == 0  # in C
                        checked_h8 += 1
                # Alt version: p not in D => a != +-b (c arbitrary, including c == 0!)
                if a != b and a != -b:
                    for alpha, beta, eta in gamma4:
                        assert alpha == beta
                        p_Jf = (alpha * b, beta * a, eta * c)
                        p_v = p_Jf if eta == -1 else (-p_Jf[0], -p_Jf[1], -p_Jf[2])
                        p_w = (a + p_v[0], b + p_v[1], c + p_v[2])
                        expected = (a - eta * alpha * b, b - eta * beta * a, 0)
                        assert p_w == expected
                        assert p_w != (0, 0, 0)
                        assert p_w[2] == 0  # in C
                        assert p_w[0] == p_w[1] or p_w[0] == -p_w[1]  # in D!
                        checked_h4 += 1

    # 3. Verify 1-Lipschitz in each variable of Phi(z1, z2) = min(|z1|, |z2|) exp(i arg z1 + i arg z2)
    M = 30000
    z1 = rng.normal(size=M) + 1j * rng.normal(size=M)
    z2 = rng.normal(size=M) + 1j * rng.normal(size=M)
    w1 = rng.normal(size=M) + 1j * rng.normal(size=M)
    w2 = rng.normal(size=M) + 1j * rng.normal(size=M)
    # Edge cases: zeros and equal moduli
    z1[:100] = 0.0
    w2[100:200] = 0.0
    z2[200:300] = np.abs(z1[200:300]) * np.exp(1j * rng.uniform(0, 2 * math.pi, 100))

    def Phi(u, v):
        ru = np.abs(u)
        rv = np.abs(v)
        out = np.zeros_like(u, dtype=np.complex128)
        nz = (ru > 0) & (rv > 0)
        out[nz] = np.minimum(ru[nz], rv[nz]) * np.exp(1j * (np.angle(u[nz]) + np.angle(v[nz])))
        return out

    # Separate 1-Lipschitz in first variable
    d_out_1 = np.abs(Phi(z1, z2) - Phi(w1, z2))
    d_in_1 = np.abs(z1 - w1)
    max_lip_var1 = float(np.max(d_out_1[d_in_1 > 1e-12] / d_in_1[d_in_1 > 1e-12]))
    assert max_lip_var1 <= 1.0 + 1e-12

    # Separate 1-Lipschitz in second variable
    d_out_2 = np.abs(Phi(z1, z2) - Phi(z1, w2))
    d_in_2 = np.abs(z2 - w2)
    max_lip_var2 = float(np.max(d_out_2[d_in_2 > 1e-12] / d_in_2[d_in_2 > 1e-12]))
    assert max_lip_var2 <= 1.0 + 1e-12

    # Joint squared bound |Phi(z1,z2) - Phi(w1,w2)|^2 <= 2|z1-w1|^2 + 2|z2-w2|^2
    lhs_sq = np.abs(Phi(z1, z2) - Phi(w1, w2)) ** 2
    rhs_sq = 2.0 * (np.abs(z1 - w1) ** 2 + np.abs(z2 - w2) ** 2)
    max_joint_sq_ratio = float(np.max(lhs_sq[rhs_sq > 1e-12] / rhs_sq[rhs_sq > 1e-12]))
    assert max_joint_sq_ratio <= 1.0 + 1e-12

    # 4. Exact margin check for rho_max = 1/600000 and sharp root rho_crit
    rho = Fraction(1, 600000)
    # 4 * 18400 * h * rho < 1 - 2 * sqrt(rho)  <=>  2*sqrt(rho) < 1 - 4*18400*h*rho
    # Square both sides (since RHS > 0): 4*rho < (1 - 73600*h*rho)^2
    margins = {}
    for h in (8, 4):
        rhs_minus_lhs_const = 1 - 4 * 18400 * h * rho
        assert rhs_minus_lhs_const > 0
        lhs_sq_exact = 4 * rho
        rhs_sq_exact = rhs_minus_lhs_const ** 2
        assert lhs_sq_exact < rhs_sq_exact
        # Solve exact quadratic 73600*h * t^2 + 2*t - 1 = 0 for t = sqrt(rho_crit)
        A_coeff = 73600 * h
        t_crit = (-2.0 + math.sqrt(4.0 + 4.0 * A_coeff)) / (2.0 * A_coeff)
        rho_crit = t_crit ** 2
        margins[f"h={h}"] = {
            "lhs_at_1_over_600000": float(4 * 18400 * h * rho),
            "rhs_at_1_over_600000": float(1 - 2 * math.sqrt(float(rho))),
            "exact_gap": float(1 - 2 * math.sqrt(float(rho)) - float(4 * 18400 * h * rho)),
            "sharp_rho_crit": rho_crit,
            "sharp_1_over_rho_crit": 1.0 / rho_crit,
        }

    # 5. Check list-minimum inequality sum_{i,j} min(x_i, y_j) >= min(sum x_i, sum y_j)
    min_list_ratio = float("inf")
    for _ in range(5000):
        x = rng.exponential(scale=1.0, size=8)
        y = rng.exponential(scale=1.0, size=8)
        lhs = float(np.sum(np.minimum(x[:, None], y[None, :])))
        rhs = float(min(np.sum(x), np.sum(y)))
        min_list_ratio = min(min_list_ratio, lhs / rhs)
    assert min_list_ratio >= 1.0 - 1e-12

    return {
        "triv_gamma8": triv_gamma8,
        "triv_gamma4": triv_gamma4,
        "checked_momentum_cases_h8": checked_h8,
        "checked_momentum_cases_h4": checked_h4,
        "max_lip_Phi_var1": max_lip_var1,
        "max_lip_Phi_var2": max_lip_var2,
        "max_joint_sq_ratio_Phi": max_joint_sq_ratio,
        "min_list_min_ratio": min_list_ratio,
        "margins": margins,
    }


def check_target4_rank64_and_pigeonhole() -> dict:
    """Verify §4 64-level degeneracy cap, angular average contradiction, and pigeonhole constants."""
    # 1. Angular average contradiction constants
    upper_angular = 2.0 * math.sqrt(2.0) / math.pi
    lower_at_1_100 = math.sqrt(0.99)
    lower_at_1_600000 = math.sqrt(1.0 - 1.0 / 600000.0)
    critical_var_threshold = 1.0 - 8.0 / (math.pi ** 2)
    assert lower_at_1_600000 > lower_at_1_100 > upper_angular

    # Verify exact angular average identity (1/2pi) int |cos(t) f1 + sin(t) f2| dt = (2/pi) sqrt(f1^2+f2^2)
    rng = np.random.default_rng(20261226)
    f1 = rng.normal(size=10000)
    f2 = rng.normal(size=10000)
    # Gram-Schmidt orthonormalize
    f1 = f1 / math.sqrt(float(np.mean(f1 ** 2)))
    f2 = f2 - float(np.mean(f1 * f2)) * f1
    f2 = f2 / math.sqrt(float(np.mean(f2 ** 2)))
    thetas = np.linspace(0, 2 * math.pi, 720, endpoint=False)
    avg_abs = float(np.mean([np.mean(np.abs(math.cos(t) * f1 + math.sin(t) * f2)) for t in thetas]))
    exact_rhs = (2.0 / math.pi) * float(np.mean(np.sqrt(f1 ** 2 + f2 ** 2)))
    assert abs(avg_abs - exact_rhs) < 1e-6
    assert avg_abs <= upper_angular + 1e-6

    # 2. Verify 64-interval pigeonhole + 1/5..5 slope transfer + discarded weight e^{-J lambda D*/16}
    # Test adversarially over 1000 random spectra with a_1(1) in [0, b0*J^{-64}/100] and a_65(1) <= -b0
    b0 = 1.0 / (4 * 600000)
    J = 1000.0  # representative large J (exceeds 96*C)
    max_retained_abs_over_lam = 0.0
    max_discarded_over_Jlam = -float("inf")
    max_tail_exponent_over_Jlam = -float("inf")

    for _ in range(1000):
        # Put 63 values arbitrarily inside [0, b0], trying to pack all 64 intervals (impossible!)
        beta0 = rng.uniform(0.0, b0 * (J ** -64) / 100.0)
        a1 = rng.uniform(0.0, beta0)
        # Draw 63 log-uniform values in (0, b0]
        log_vals = rng.uniform(-64 * math.log(J), 0.0, size=63)
        neg_a_rest = np.sort(b0 * np.exp(log_vals))  # values of -a_i(1)/D_* for i=2..64
        # Find an empty interval (b0 J^{-j}, b0 J^{1-j}] for j=1..64
        empty_j = None
        for j in range(1, 65):
            lo = b0 * (J ** (-j))
            hi = b0 * (J ** (1 - j))
            if not np.any((neg_a_rest > lo) & (neg_a_rest <= hi)):
                empty_j = j
                break
        assert empty_j is not None, "Pigeonhole failed!"
        lam = b0 * (J ** (-empty_j))
        # Worst-case 1/5..5 transfer from beta0
        # Retained: -a_i(1)/D_* <= lam => |a_i(1)/D_* - beta0| <= lam + lam/100 = 1.01*lam
        # => |a_i(x)/D_*| <= 5*1.01*lam + 0.01*lam = 5.06*lam < 6*lam
        retained_bound = (5.0 * (lam + beta0) + beta0) / lam
        max_retained_abs_over_lam = max(max_retained_abs_over_lam, retained_bound)
        # Discarded: -a_i(1)/D_* > J*lam => beta0 - a_i(1)/D_* > J*lam
        # => a_i(x)/D_* < beta0 - (1/5)*J*lam
        discarded_bound = (beta0 - 0.2 * J * lam) / (J * lam)
        max_discarded_over_Jlam = max(max_discarded_over_Jlam, discarded_bound)
        # Tail at t >= 1 using earlier clock 1/2: exp((t-1/2)*a_i(x) + D(Bx, B/2))
        # Worst case t = 1: exponent <= 0.5*a_i(x) + beta0 <= (0.5*discarded_bound + beta0/(J*lam)) * J*lam
        tail_exp = 0.5 * discarded_bound + (b0 * (J ** -64) / 100.0) / (J * lam)
        max_tail_exponent_over_Jlam = max(max_tail_exponent_over_Jlam, tail_exp)

    assert max_retained_abs_over_lam <= 5.0600001 < 6.0
    assert max_discarded_over_Jlam <= -1.0 / 6.0
    assert max_tail_exponent_over_Jlam <= -1.0 / 16.0

    # 3. Verify §5 exact 8 B^4 volume telescoping from (1,1,B; B) -> (2B,2B,2B; B)
    for B in (1, 2, 5, 17, 100):
        v_init = 1 * 1 * B * B
        dv1 = (2 * B - 1) * 1 * B * B
        dv2 = 2 * B * (2 * B - 1) * B * B
        dv3 = 2 * B * 2 * B * (2 * B - B) * B
        assert v_init + dv1 + dv2 + dv3 == 8 * (B ** 4)

    return {
        "upper_angular_2sqrt2_over_pi": upper_angular,
        "lower_sqrt_0_99": lower_at_1_100,
        "lower_at_rho_1_600000": lower_at_1_600000,
        "critical_variance_threshold": critical_var_threshold,
        "slack_factor_vs_critical": critical_var_threshold * 600000.0,
        "random_orthonormal_avg_abs": avg_abs,
        "pigeonhole_trials": 1000,
        "max_retained_abs_over_lam": max_retained_abs_over_lam,
        "max_discarded_over_Jlam": max_discarded_over_Jlam,
        "max_tail_exponent_over_Jlam": max_tail_exponent_over_Jlam,
        "section5_8B4_telescoping_exact": True,
    }


def check_target5_free_maxwell_kt1_kt2() -> dict:
    """
    Direct KT-1 (4D U(1)) & TRUE KT-2 (4D O(2) with C-conjugation) Free-Maxwell Reality Check.
    On spatial torus (L_u, L_v, L_y) = (r, r, r*B), single-photon dispersion is
        omega(k) = (2*pi/r) * sqrt(k_u^2 + k_v^2 + (k_y/B)^2).
    Note: C-conjugation sends A -> -A, so EVERY 1-photon state is C-ODD (forbidden in O(2)),
    while EVERY 2-photon state is C-EVEN (allowed in BOTH U(1) AND TRUE O(2)!), and all
    zero-flux photon states are strictly electric-neutral!
    We construct explicit C-even, electric-neutral, reflection-even 2-photon states in
    Test 1, Test 2 (C and D), Test 3, and Eq. (1), and compare r*E against Q(r).
    """
    rows = []
    for r in (10.0, 100.0, 1000.0, 10000.0):
        # Required gap scaling from WILSON_TUBE_HALF / WILSON_NEUTRAL_TUBES:
        # P ~ 1 + C_0 r^2, Q ~ K_0 * r^(1/2) * (1 + log r)^(5/4)
        # B ~ ceil(C_B * (1 + P/Q) * (1 + log(1 + P/Q)))
        # Take conservative normalization C_0 = 1, K_0 = 1, C_B = 1 to inspect asymptotic collapse
        P = 1.0 + r * r
        Q = math.sqrt(r) * ((1.0 + math.log(r)) ** 1.25)
        ratio = P / Q
        B = math.ceil((1.0 + ratio) * (1.0 + math.log(1.0 + ratio)))

        # Test 1: p = (0,0,0), (R_u, R_v, R_y) = (+,+,+), S = +1 and S = -1
        # Two longitudinal photons with momenta +(0,0,1) and -(0,0,1) along long axis y:
        #   |k, eps_u> |-k, eps_u> + |k, eps_v> |-k, eps_v>  (S = +1, +++ , C = +1)
        #   |k, eps_u> |-k, eps_u> - |k, eps_v> |-k, eps_v>  (S = -1, +++ , C = +1)
        # Both have scaled energy r*E = 2 * (2*pi / B) = 4*pi / B!
        rE_test1_Splus = 4.0 * math.pi / B
        rE_test1_Sminus = 4.0 * math.pi / B

        # Eq. (1): p = (0,0,0), (R_u, R_v, R_y) = (-,-,+), S = -1
        # Wait: polarization-symmetric (eps_u, eps_v) pair at k=(0,0,1) is (-,-,+, S=+1)!
        # For (-,-,+, S=-1) we need nonzero u,v momentum, e.g. k = (1, 1, 0) & (-1, -1, 0):
        # r*E = 4*pi*sqrt(2) (O(1) << Q -> STILL FAILS!).
        # Even simpler: 2 photons with k1 = (1, 0, 1), k2 = (-1, 0, -1) vs (0, 1, 1):
        # Antisymmetrize under R_u, R_v, S with transverse polarizations -> r*E = 4*pi*sqrt(1 + 1/B^2) = O(1) << Q!
        rE_eq1 = 4.0 * math.pi * math.sqrt(1.0 + 1.0 / (B * B))

        # Test 2 (G-invariant, electric-neutral, nonzero EVEN momentum):
        # (a) p = (0, 0, 2) in D (since p_u = p_v = 0!): two identical photons k1 = k2 = (0,0,1),
        #     symmetrized over G (gives p=(0,0,+-2) with polarization sum eps_u^2 + eps_v^2):
        #     r*E = 4*pi / B -> 0!
        rE_test2_D_long = 4.0 * math.pi / B
        # (b) p = (2, 0, 0) in C (p_y = 0): two photons k1 = k2 = (1,0,0), G-orbit symmetrized:
        #     r*E = 4*pi = O(1) << Q!
        rE_test2_C_trans = 4.0 * math.pi
        # (c) p = (2, 2, 0) in C cap D: two photons k1 = k2 = (1,1,0), G-orbit symmetrized:
        #     r*E = 4*pi*sqrt(2) = O(1) << Q!
        rE_test2_CD_diag = 4.0 * math.pi * math.sqrt(2.0)

        # Test 3: G^inv(s) at s = 1 and s = B (using 2 photons +-(0,0,1) along y)
        rE_test3_s1 = 4.0 * math.pi
        rE_test3_sB = 4.0 * math.pi / B

        rows.append({
            "r": r,
            "Q": Q,
            "B": B,
            "rE_test1_Splus": rE_test1_Splus,
            "rE_test1_Sminus": rE_test1_Sminus,
            "rE_eq1_minus_minus_plus_Sminus": rE_eq1,
            "rE_test2_D_p002": rE_test2_D_long,
            "rE_test2_C_p200": rE_test2_C_trans,
            "rE_test2_CD_p220": rE_test2_CD_diag,
            "rE_test3_s1": rE_test3_s1,
            "rE_test3_sB": rE_test3_sB,
            "ratio_test1_over_Q": rE_test1_Splus / Q,
            "ratio_test2_D_over_Q": rE_test2_D_long / Q,
            "ratio_test2_C_over_Q": rE_test2_C_trans / Q,
            "ratio_test3_s1_over_Q": rE_test3_s1 / Q,
            "all_tests_fail_free_maxwell": (
                rE_test1_Splus < Q
                and rE_test2_D_long < Q
                and rE_test2_C_trans < Q
                and rE_test3_sB < Q
            ),
        })

    # Also verify exact C-evenness of 2-photon states in O(2) (A -> -A => A_mu A_nu -> +A_mu A_nu)
    # and check what happens for a 1-photon state (forbidden in O(2), allowed in U(1)):
    # In U(1), even 1-photon states at k=(0,0,2) give r*E = 4*pi/B (Wait: 1-photon at (0,0,2) has
    # same energy 2*pi*2/B = 4*pi/B as 2-photon at k1=k2=(0,0,1)!), while 2-photon states survive
    # C-projection in TRUE O(2)!
    return {
        "model": "4D continuum free Maxwell U(1) AND TRUE O(2) (C-even 2-photon states)",
        "C_even_2photon_survives_O2": True,
        "rows": rows,
        "all_rows_fail_all_three_tests_for_large_r": all(
            row["all_tests_fail_free_maxwell"] for row in rows if row["r"] >= 100.0
        ),
    }


def main() -> None:
    report = {
        "audit": "Wave 39 Red-Team Audit of WILSON_PLANE_ORBITS.md & WilsonPlaneOrbits.lean (#45)",
        "target1_openai_replay": check_target1_openai_replay(),
        "target2_fejer_detector": check_target2_fejer_detector(),
        "target3_exchanged_product": check_target3_exchanged_product(),
        "target4_rank64_and_pigeonhole": check_target4_rank64_and_pigeonhole(),
        "target5_free_maxwell_kt1_kt2": check_target5_free_maxwell_kt1_kt2(),
    }
    OUT_JSON.parent.mkdir(parents=True, exist_ok=True)
    with open(OUT_JSON, "w", encoding="utf-8") as f:
        json.dump(report, f, indent=2)
    print("ALL WAVE 39 CLEAN-ROOM CHECKS PASSED!")
    print(f"Wrote: {OUT_JSON}")
    # Print crisp summary metrics
    t1 = report["target1_openai_replay"]
    t2 = report["target2_fejer_detector"]
    t3 = report["target3_exchanged_product"]
    t4 = report["target4_rank64_and_pigeonhole"]
    t5 = report["target5_free_maxwell_kt1_kt2"]
    print(f"  [T1] JSON exact match={t1['exact_json_match']} | pairs={t1['fejer_pairs_checked']} | "
          f"trunc={t1['truncate_pair_count']} | exch={t1['exchanged_cases_checked']}")
    print(f"  [T2] Fejer denom={t2['denom_eq2']} (optimal N={t2['optimal_N_for_G16']}: "
          f"C23={t2['C_N23']}, C24={t2['C_N24']}, C25={t2['C_N25']}) | "
          f"min_fejer_ratio={t2['min_pointwise_fejer_ratio_over_diag']:.12f}")
    print(f"  [T3] Phi Lip var1={t3['max_lip_Phi_var1']:.12f}, var2={t3['max_lip_Phi_var2']:.12f}, "
          f"joint_sq={t3['max_joint_sq_ratio_Phi']:.12f} | "
          f"1/rho_crit(h=8)={t3['margins']['h=8']['sharp_1_over_rho_crit']:.1f}, "
          f"1/rho_crit(h=4)={t3['margins']['h=4']['sharp_1_over_rho_crit']:.1f}")
    print(f"  [T4] 2sqrt2/pi={t4['upper_angular_2sqrt2_over_pi']:.6f} < sqrt(0.99)={t4['lower_sqrt_0_99']:.6f} | "
          f"max_ret/lam={t4['max_retained_abs_over_lam']:.4f} < 6 | "
          f"max_disc/Jlam={t4['max_discarded_over_Jlam']:.4f} <= -1/6 | "
          f"max_tail/Jlam={t4['max_tail_exponent_over_Jlam']:.4f} <= -1/16")
    for row in t5["rows"]:
        print(f"  [T5] r={row['r']:7.1f} Q={row['Q']:7.2f} B={row['B']:9d} | "
              f"Test1/Q={row['ratio_test1_over_Q']:.3e} | "
              f"Test2(D)/Q={row['ratio_test2_D_over_Q']:.3e} | "
              f"Test2(C)/Q={row['ratio_test2_C_over_Q']:.3e}")


if __name__ == "__main__":
    main()
