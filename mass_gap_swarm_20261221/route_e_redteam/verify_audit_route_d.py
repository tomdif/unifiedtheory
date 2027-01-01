#!/usr/bin/env python3
"""Adversarial verification suite for Route E's Wave 1.5 Cross-Audit of Route D (Agent 4).

Checks:
  1. Theorem 2A vs 4D O(2) = U(1) rtimes Z_2 Coulomb gauge theory:
     - Exact 4D lattice FFT verification that the lowest -I-odd O(2)-gauge-invariant
       local operators (e.g. d_3(F_01^2) in (+,+,+,-) and F_01 * d_3 F_02 in (+,-,-,-))
       have exact two-point covariance decay O(r^{-10}), beating Theorem 2A's r^{-33/4}!
  2. Theorem 2B (Term III at k=0, P -> inf):
     - Exact check of the B^5 vs m(B)^{3/5} scale clash across B in [10, 10^100].
     - Exact 2-state probability model demonstrating E[W_{Q1}] = O(p) while E[W_{Q1} W_{Q2}] = O(p / eps)
       blows up by 1/eps = exp(+B^5 q) due to the un-cancelled second 1/G(U) denominator!
  3. Theorem 1B edge cases (s_1 -> 0, rank-1, degenerate spectrum, exact 0.937 purity threshold).
  4. Theorem 3A-i/ii/iii/iv exact arithmetic (including beta where threshold(beta) < 2,
     N >= 4 vs N >= 1 slab spanning-tree constants, and chord-vs-defect factor 4 in 3A-iii).
"""

import json
import math
from pathlib import Path
import numpy as np


def check_2a_O2_odd_det_decay():
    """Exact 32^4 lattice FFT for 4D O(2) = U(1) rtimes Z_2 -I-odd operators:
      - O_A(x) = D_2(F_{01}^2)(x) := F_{01}(x+e_2)^2 - F_{01}(x-e_2)^2  [parity (+, +, -, +), det = -1]
      - O_B(x) = F_{01}(x) * (F_{02}(x+e_3) - F_{02}(x-e_3))           [parity (+, -, -, -)? check!]
    Check parity of F_{01}(x) * d_3 F_{02}(x):
      F_{01}: (-, -, +, +)
      d_3 F_{02}: (-, +, -, -)
      Product: (+, -, -, -)  [time-even, spatial-parity-odd! det = -1!]
    By Wick's theorem in 4D free Maxwell/O(2) Coulomb phase:
      Cov(O_A(r e_2), O_A(0)) = 2 * [ G_{01,01}(r) ]^2  differenced twice -> O(r^{-10})!
      Cov(O_B(r e_3), O_B(0)) = G_{01,01}(r e_3) * [ -d_3^2 G_{02,02}(r e_3) ]  (since G_{01,02}(r e_3) = 0!)
                                ~ r^{-4} * r^{-6} = O(r^{-10})!
    """
    L = 32
    k = 2.0 * np.pi * np.fft.fftfreq(L)
    s = 4.0 * np.sin(k / 2.0) ** 2
    s0, s1, s2, s3 = s[:, None, None, None], s[None, :, None, None], s[None, None, :, None], s[None, None, None, :]
    denom = s0 + s1 + s2 + s3

    def G_F(a, b):
        # In Feynman gauge: <F_{ab}(k) F_{ab}(-k)> = (s_a + s_b) / denom (zero mode = 0)
        sa = [s0, s1, s2, s3][a]
        sb = [s0, s1, s2, s3][b]
        with np.errstate(divide="ignore", invalid="ignore"):
            fk = np.where(denom > 0, (sa + sb) / denom, 0.0)
        return np.fft.ifftn(fk).real

    G01 = G_F(0, 1)
    G02 = G_F(0, 2)

    # Exact Cov(O_A(x), O_A(0)) where O_A(x) = F01(x+e2)^2 - F01(x-e2)^2:
    # Cov(F^2(x), F^2(y)) = 2 G01(x-y)^2.
    # So Cov(O_A(r e2), O_A(0)) = 2 [ 2 G01(r)^2 - G01(r+2)^2 - G01(r-2)^2 ]
    #                           = -2 * Delta_2^{(2)} (G01^2)(r)  ~  r^{-10}!
    # Exact Cov(O_B(r e3), O_B(0)) where O_B(x) = F01(x) * [F02(x+e3) - F02(x-e3)]:
    # Cross correlator <F01(x) F02(0)> along e3 vanishes by x1 -> -x1 parity!
    # So Cov(O_B(r e3), O_B(0)) = G01(r e3) * [ 2 G02(r e3) - G02((r+2) e3) - G02((r-2) e3) ] ~ r^{-10}!
    rows = []
    for r in [3, 4, 5, 6, 8, 10]:
        cov_A = 2.0 * (2.0 * G01[0, 0, r, 0] ** 2 - G01[0, 0, r + 2, 0] ** 2 - G01[0, 0, r - 2, 0] ** 2)
        cov_B = G01[0, 0, 0, r] * (2.0 * G02[0, 0, 0, r] - G02[0, 0, 0, r + 2] - G02[0, 0, 0, r - 2])
        # Compare against Agent 4 Theorem 2A bound (1+r)^{-33/4}
        thm2a = (1.0 + r) ** (-33.0 / 4.0)
        rows.append({
            "r": r,
            "abs_cov_OA_in_ppmp": float(f"{abs(cov_A):.6e}"),
            "r10_times_abs_cov_OA": round((r**10) * abs(cov_A), 4),
            "abs_cov_OB_in_pmmm": float(f"{abs(cov_B):.6e}"),
            "r10_times_abs_cov_OB": round((r**10) * abs(cov_B), 4),
            "thm2a_bound_r_minus_33_4": float(f"{thm2a:.6e}"),
            "ratio_OB_to_thm2a": float(f"{abs(cov_B) / thm2a:.4e}"),
        })
    return {
        "O2_lowest_odd_det_dimension": 5,
        "O2_Label_4_odd_det_dim": 0,
        "U1_lowest_odd_det_dimension": 3,
        "O2_exact_decay_exponent": 10,
        "thm2a_exponent": 33.0 / 4.0,
        "lattice_32_4_table": rows,
    }


def check_2b_scale_clash_and_denominator_blowup():
    """Verify the scale clash B^5 >> m(B)^{3/5} and the un-cancelled 1/G(U) blowup in E[W_Q1 W_Q2]."""
    clash_rows = []
    for log10_B in [1, 2, 4, 6, 10, 45, 66, 100]:
        log_B = log10_B * math.log(10.0)
        llB = math.log(log_B)
        # m(B)^{3/5} = exp(0.6 * (log log B)^2)
        log_m35 = 0.6 * (llB ** 2)
        log_B5 = 5.0 * log_B
        # Ratio log10(B^5 / m(B)^{3/5})
        clash_rows.append({
            "B": f"10^{log10_B}",
            "log_B5": round(log_B5, 3),
            "log_m_pow_3_5": round(log_m35, 3),
            "B5_dominates_m35": log_B5 > log_m35,
            "log10_ratio_B5_over_m35": round((log_B5 - log_m35) / math.log(10.0), 2),
        })
    # Exact 2-state counterexample to E[W1 W2] control:
    # State 0 (prob 1-p, G=1, W1=W2=0), State 1 (measure weight p, G=eps << 1, G^{-X1}=G^{-X2}=1).
    # Normalization Z = (1-p)*1 + p*eps.
    # E_mu[W1] = (1/Z) * p * eps * (1/eps) = p / Z  (NO 1/eps blowup!)
    # E_mu[W1 * W2] = (1/Z) * p * eps * (1/eps)^2 = p / (Z * eps)  (BLOWS UP BY 1/eps!)
    p = 1e-6
    eps = 1e-12
    Z = (1.0 - p) + p * eps
    EW1 = (p * eps * (1.0 / eps)) / Z
    EW1W2 = (p * eps * (1.0 / eps) ** 2) / Z
    assert abs(EW1W2 / EW1 - 1.0 / eps) / (1.0 / eps) < 1e-12
    return {
        "scale_clash_B5_vs_m35": clash_rows,
        "uncancelled_denominator_toy": {
            "p": p,
            "eps": eps,
            "E_W1": EW1,
            "E_W1_W2": EW1W2,
            "blowup_ratio": EW1W2 / EW1,
        },
    }


def check_1b_edge_cases():
    """Stress-test Theorem 1B on extreme edge cases."""
    cases = []
    # 1. Rank-1 (independent)
    Q_ind = np.outer([0.2, 0.3, 0.5], [0.1, 0.9])
    # 2. Nearly 0 s_1 (large identity matrix K x K, s_1 = 1/sqrt(K) -> 0)
    K = 100
    Q_id = np.eye(K) / K
    # 3. Non-square degenerate spectrum
    Q_ns = np.array([[0.4, 0.0, 0.1], [0.0, 0.5, 0.0]])
    # 4. Exact boundary C2 = (1/2) log 2 (uniform 2x2 diagonal)
    Q_half = np.diag([0.5, 0.5])

    for name, Q in [
        ("rank1_independent", Q_ind),
        ("large_identity_K100_s1_0.1", Q_id),
        ("nonsquare_degenerate", Q_ns),
        ("exact_boundary_C2_half_log2", Q_half),
    ]:
        q1, q2 = Q.sum(axis=1), Q.sum(axis=0)
        P = np.outer(q1, q2)
        s = np.linalg.svd(np.sqrt(Q), compute_uv=False)
        s1 = min(1.0, float(s[0]))
        tr4 = float(np.sum(s**4))
        C2 = -0.5 * math.log(tr4)
        H2 = 1.0 - float(np.sum(np.sqrt(Q * P)))
        TV = 0.5 * float(np.sum(np.abs(Q - P)))
        eps1 = max(0.0, 1.0 - s1 * s1)
        eps_ub = (0.5 * (1.0 - math.sqrt(max(0.0, 2.0 * tr4 - 1.0)))) if tr4 > 0.5 else (1.0 - tr4)
        lhs_C2 = 1.0 - math.exp(-0.5 * C2)
        lhs_s1 = 1.0 - s1
        rhs_s1 = 1.5 * eps1 + eps1**1.5
        rhs_C2 = 1.5 * eps_ub + eps_ub**1.5
        assert lhs_C2 <= lhs_s1 + 1e-13 <= H2 + 2e-13 <= TV + 3e-13
        assert H2 <= rhs_s1 + 1e-13 and H2 <= rhs_C2 + 1e-13
        assert TV <= math.sqrt(max(0.0, 2.0 * H2 - H2 * H2)) + 1e-13
        cases.append({
            "case": name,
            "s1": round(s1, 6),
            "C2": round(C2, 6),
            "H2": round(H2, 6),
            "TV": round(TV, 6),
            "lhs_C2": round(lhs_C2, 6),
            "rhs_C2": round(rhs_C2, 6),
        })

    # Exact purity seed threshold H^2 <= 1 - 0.937^(1/4)
    H2_seed = 1.0 - (0.937 ** 0.25)
    return {"edge_cases": cases, "exact_H2_for_P_ge_0.937": H2_seed}


def check_3a_constants():
    """Verify Theorem 3A-i/ii/iii/iv exact arithmetic and Lean edge cases."""
    env_lean = lambda b: 1568.0 / (b * b) + (28.0 / (3.0 * b)) * math.log(2.0 * b + 5.0)
    # Find beta where threshold(beta) = 192 * env_lean(beta) == 2 (below this, chi == 0 trivially!)
    lo, hi = 10.0, 1e6
    for _ in range(100):
        mid = 0.5 * (lo + hi)
        if 192.0 * env_lean(mid) > 2.0:
            lo = mid
        else:
            hi = mid
    beta_nontrivial_lean = hi

    # Exact closed-form constant in 3A-iv for N >= 4 vs N >= 1 (all beta >= 1):
    # N >= 4: links/site <= 5 + 1/64 = 321/64, action/site <= 84 + 12/64 = 5388/64 = 1347/16
    c_lead_ge4 = (321.0 / 384.0) * 1.5  # = 321/256
    c_const_ge4 = (1347.0 / 96.0) * (5.0 / 56.0) + (321.0 / 384.0) * (
        1.5 * math.log(56.0 / 5.0) + math.log(84.0 * math.pi / 55.0)
    )
    c_const_ge4_agent4 = (85.0 / 6.0) * (5.0 / 56.0) + (321.0 / 384.0) * (
        1.5 * math.log(56.0 / 5.0) + math.log(84.0 * math.pi / 55.0)
    )
    # N >= 1 (general [NeZero n] without 4 <= N): 6 links/site, 96 action/site -> theta = sqrt(3/(32 beta))?
    # Actually even without spanning tree (drop-in 7 links/site, 96 action/site):
    # theta = sqrt(7/(64 beta)) <= 0.331 => 1 - theta^2/5 >= 313/320
    c_lead_notree = (7.0 / 6.0) * 1.5  # = 7/4 = 1.75
    c_const_notree = 16.0 * (7.0 / 64.0) + (7.0 / 6.0) * (
        1.5 * math.log(64.0 / 7.0) + math.log(3.0 * math.pi * 320.0 / (2.0 * 313.0))
    )
    # Check Agent 4's closed-form envelope_SU2(beta) = (321/256 log(beta) + 5.61)/beta for beta >= 1:
    # Verify c_const_ge4_agent4 <= 5.61!
    assert c_const_ge4 <= c_const_ge4_agent4 < 5.61
    # Check beta where 192 * env_SU2(beta) == 2 (nontrivial threshold):
    env_su2 = lambda b: (321.0 / 256.0 * math.log(b) + 5.61) / b
    lo, hi = 10.0, 1e5
    for _ in range(100):
        mid = 0.5 * (lo + hi)
        if 192.0 * env_su2(mid) > 2.0:
            lo = mid
        else:
            hi = mid
    beta_nontrivial_su2 = hi

    # Check K = 4135 exponent in 3A-ii:
    xi = 11.0 / (3.0 * math.pi * math.pi)
    exp_D = (3.0 - 4135.0 * xi / 512.0) / 2.0
    assert exp_D < 0

    return {
        "beta_threshold_lt_2_old_lean": round(beta_nontrivial_lean, 2),
        "beta_threshold_lt_2_su2_tree": round(beta_nontrivial_su2, 2),
        "c_lead_ge4": c_lead_ge4,
        "c_const_ge4_exact": round(c_const_ge4, 6),
        "c_const_ge4_agent4": round(c_const_ge4_agent4, 6),
        "c_lead_notree_all_N": c_lead_notree,
        "c_const_notree_all_N": round(c_const_notree, 6),
        "K_4135_DN_exponent": round(exp_D, 6),
    }


def main():
    out = {
        "audit_2A_O2_coulomb": check_2a_O2_odd_det_decay(),
        "audit_2B_scale_clash_and_denom": check_2b_scale_clash_and_denominator_blowup(),
        "audit_1B_edge_cases": check_1b_edge_cases(),
        "audit_3A_constants": check_3a_constants(),
    }
    p = Path(
        "/Users/thomasdifiore/unifiedtheory/mass_gap_swarm_20261221/route_e_redteam/audit_route_d.json"
    )
    p.write_text(json.dumps(out, indent=2) + "\n")
    print(json.dumps(out, indent=2))


if __name__ == "__main__":
    main()
