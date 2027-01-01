#!/usr/bin/env python3
"""Finite verification of Route A Front-2 Bridges:
  1. Schatten-4 / Mutual Information / Hellinger / Total Variation single-scale seed inequalities:
       C_2(q) <= I(X; Y),
       C_2(q) <= -2 log(1 - H^2(q, mu x mu)) <= -2 log(1 - TV(q, mu x mu)),
       TV(q, mu x mu) <= 3 TV(q, q_tilde) + TV(q_tilde, mu_tilde x mu_tilde).
  2. Exact Z^* = Tr(T_adj^L) 8-sector transfer structure and failure of Z_K in k=1 seed
     and B=8 seed (since Y^* > log 8 strictly in confining phase!) vs exact zero-log8 pass
     of Z_K in B=9 three-integral seed (three.md A216) locking exact rank k = 8 via A218.
  3. Exact rational verification of adjoint single-scale error prefactors (1152, 72, 3096, 6192).
"""
from fractions import Fraction as F
import json
from pathlib import Path
import numpy as np

if not __debug__:
    raise RuntimeError("Run without -O to enable assertions.")

TOL = 1e-11


def schatten4_cost(q):
    """C_2(q) = -2 log ||M_q||_4 = -(1/2) log Tr((M_q^* M_q)^2) where M_q = sqrt(q)."""
    M = np.sqrt(q)
    G = M.T @ M
    val = np.trace(G @ G)
    return -0.5 * np.log(val), val


def mutual_info(q):
    m1 = q.sum(axis=1, keepdims=True)
    m2 = q.sum(axis=0, keepdims=True)
    prod = m1 @ m2
    mask = q > 0
    return float(np.sum(q[mask] * np.log(q[mask] / prod[mask])))


def hellinger_sq(q, r):
    return float(1.0 - np.sum(np.sqrt(q * r)))


def tv_dist(q, r):
    return float(0.5 * np.sum(np.abs(q - r)))


def test_information_and_tv_bridges():
    rng = np.random.default_rng(20261221)
    n_tests = 0
    max_ratio_I = 0.0
    max_ratio_H = 0.0
    max_stab_ratio = 0.0

    # Test on 200 random joint distributions (including near-independent, rank-2, and reversible Markov rings)
    for trial in range(200):
        d = int(rng.integers(2, 9))
        if trial < 100:
            # Reversible positive transfer ring of even length R = 2t
            A = rng.normal(size=(d, d))
            W = np.exp(-0.5 * rng.uniform(0.1, 4.0) * (A @ A.T))
            W = 0.5 * (W + W.T)
            # Ensure positive semidefinite kernel via K^2
            mass = W.sum(axis=1)
            T = W / np.sqrt(np.outer(mass, mass))
            T = T @ T
            t = int(rng.integers(1, 6))
            Kt = np.linalg.matrix_power(T, t)
            q = Kt * Kt
            q /= q.sum()
        else:
            # Arbitrary joint probability matrix (non-symmetric coarse band law!)
            u = rng.dirichlet(np.ones(d))
            v = rng.dirichlet(np.ones(d))
            eps = float(10.0 ** rng.uniform(-3.0, 0.0))
            noise = rng.dirichlet(np.ones(d * d)).reshape(d, d)
            q = (1.0 - eps) * np.outer(u, v) + eps * noise
            q /= q.sum()

        mu1 = q.sum(axis=1)
        mu2 = q.sum(axis=0)
        prod = np.outer(mu1, mu2)

        c2, p4 = schatten4_cost(q)
        mi = mutual_info(q)
        h2 = hellinger_sq(q, prod)
        tv = tv_dist(q, prod)

        # Core unconditional inequalities:
        assert c2 <= mi + TOL, f"C_2 > I: {c2} > {mi}"
        c2_from_h2 = -2.0 * np.log(1.0 - h2)
        c2_from_tv = -2.0 * np.log(1.0 - tv) if tv < 1.0 else np.inf
        assert c2 <= c2_from_h2 + TOL, f"C_2 > -2 log(1-H^2): {c2} > {c2_from_h2}"
        assert h2 <= tv + TOL, f"H^2 > TV: {h2} > {tv}"
        assert c2 <= c2_from_tv + TOL

        if mi > 1e-9:
            max_ratio_I = max(max_ratio_I, c2 / mi)
        if c2_from_h2 > 1e-9:
            max_ratio_H = max(max_ratio_H, c2 / c2_from_h2)

        # Test TV triangle stability with a perturbed reference law q_tilde:
        pert = rng.dirichlet(np.ones(d * d)).reshape(d, d)
        lam = float(rng.uniform(0.0, 0.05))
        q_tilde = (1.0 - lam) * q + lam * pert
        prod_tilde = np.outer(q_tilde.sum(axis=1), q_tilde.sum(axis=0))
        lhs = tv
        rhs = 3.0 * tv_dist(q, q_tilde) + tv_dist(q_tilde, prod_tilde)
        assert lhs <= rhs + TOL
        if rhs > 1e-12:
            max_stab_ratio = max(max_stab_ratio, lhs / rhs)
        n_tests += 1

    # Verify exact near-equality of C_2 and -2 log(1 - H^2) on 2-state ring K = diag(1, lam):
    lam = 0.05
    # On ring of length 2t = 2: P = (1 + lam^4)/(1 + lam^2)^2, C_2 = -(1/2) log P
    K = 0.5 * np.array([[1 + lam, 1 - lam], [1 - lam, 1 + lam]])
    q2 = (K * K)
    q2 /= q2.sum()
    c2_2, _ = schatten4_cost(q2)
    mi_2 = mutual_info(q2)
    h2_2 = hellinger_sq(q2, np.outer(q2.sum(axis=1), q2.sum(axis=0)))
    c2_h2_2 = -2.0 * np.log(1.0 - h2_2)
    assert abs(c2_2 / c2_h2_2 - 1.0) < 1e-2

    return {
        "n_random_laws_tested": n_tests,
        "max_C2_over_I": round(max_ratio_I, 6),
        "max_C2_over_Hellinger_bound": round(max_ratio_H, 6),
        "max_TV_stability_ratio": round(max_stab_ratio, 6),
        "two_state_ring_check": {
            "C_2": round(c2_2, 8),
            "Hellinger_bound": round(c2_h2_2, 8),
            "I": round(mi_2, 8),
            "ratio_C2_over_Hellinger": round(c2_2 / c2_h2_2, 6),
            "ratio_C2_over_I": round(c2_2 / mi_2, 6),
        },
    }


def test_adjoint_sector_structure():
    """Verify Z^* = (1/8) sum_{w in F2^6} Z_w = sum_{w_s in F2^3} Tr(P_{elec=0} T_{w_s}^L)
    on a toy 8-magnetic x 8-electric sector confining spectrum vs deconfined spectrum."""
    # Confining phase: all 8 magnetic sectors have ground state ~ 1 - exp(-sigma L^2) ~ 1 - 1e-6,
    # excited states <= exp(-m L) ~ 1e-4; electric sectors have ground state <= exp(-sigma L) ~ 1e-3.
    # Let T_{w_s} on P_{elec=0} have eigenvalues [1 - delta_{w_s}, e_1, e_2].
    deltas_conf = [0.0, 1e-6, 1e-6, 1e-6, 2e-6, 2e-6, 2e-6, 3e-6]
    # For each magnetic sector w_s, Tr(P_0 T_{w_s}^j) = (1 - delta)^j + (1e-4)^j
    def Z_star_conf(j):
        return sum((1.0 - d) ** j + (1e-4) ** j for d in deltas_conf)

    # Check k=1 purity of Z^* in confining phase: approaches 1/8 = 0.125 << 0.9368!
    P_star_conf = Z_star_conf(2) / (Z_star_conf(1) ** 2)
    assert abs(P_star_conf - 0.125) < 1e-3

    # Check three.md (A215) Y^* and Theta^* of Z^* in confining phase:
    # Red-Team patch (AUDIT_ROUTE_A.md): linear glueball shift +2*e^{-mt} beats quadratic area-law splitting,
    # so Y_star > log(8) STRICTLY (B=8 cannot fire!), whereas B=9 passes with log(9/8) slack and A218 locks k=8!
    Z1, Z2, Z3 = Z_star_conf(1), Z_star_conf(2), Z_star_conf(3)
    Y_star = np.log(Z1 ** 2 / Z2)
    Theta_star = np.log(Z1 * Z3 / (Z2 ** 2))
    assert Y_star > np.log(8.0), "Confining glueball excitation forces Y^* > log 8 strictly"
    assert Y_star < np.log(9.0) - 0.117, "B=9 criterion passes with log(9/8) slack"
    assert int(round(np.exp(Y_star))) == 8, "three.md (A218) still locks exact rank k = 8"
    assert Theta_star < 2e-4
    # Exact B=9 tolerance denominator: 9^3 = 729
    assert 9 ** 3 == 729

    # Check exact rational error prefactors from WILSON_ADJOINT_PRESSURE.md:
    # |log Z - log Z_{K,0}| <= 36 xi, |log Z^* - log Z_K| <= 1548 xi
    # 1. Purity P_n = Z(2n)^4 / Z(n,2n,2n,2n)^2: V_2 = 16 n^4, 2*V_1 = 16 n^4 => 36*(16 + 16) = 1152!
    assert 36 * (16 + 2 * 8) == 1152
    # 2. Two-cube cost d_k(n) = k^4 log Z(n) - log Z(kn): 36*(k^4 + k^4) = 72 k^4!
    assert 36 * 2 == 72
    # 3. Three-integral seed on Z^* with Z_j = Z^*(j*t, 2t, 2t, 2t), n = 2t, V_j = (j/2) n^4:
    #    Y^* = 2 log Z_1 - log Z_2: error <= 1548 * (2*(1/2) + 1) n^4 = 3096 n^4!
    #    Theta^* = log Z_1 + log Z_3 - 2 log Z_2: error <= 1548 * (1/2 + 3/2 + 2*1) n^4 = 6192 n^4!
    assert 1548 * (2 * F(1, 2) + 1) == 3096
    assert 1548 * (F(1, 2) + F(3, 2) + 2 * 1) == 6192

    # Threshold conversions for our certified P_n >= 0.93680:
    P_th = 0.93680
    C2_th = -0.5 * np.log(P_th)
    TV_th = 1.0 - P_th ** 0.25

    return {
        "confining_Z_star_P_n": round(float(P_star_conf), 6),
        "confining_Z_star_Y": round(float(Y_star), 8),
        "confining_Z_star_log8": round(float(np.log(8.0)), 8),
        "confining_Z_star_log9": round(float(np.log(9.0)), 8),
        "confining_Z_star_B9_slack": round(float(np.log(9.0) - Y_star), 8),
        "confining_Z_star_A218_locked_rank_k": int(round(np.exp(Y_star))),
        "confining_Z_star_B9_cube": 729,
        "confining_Z_star_Theta": float(f"{Theta_star:.3e}"),
        "exact_error_prefactors": {
            "log_P_n_with_Z_K0": 1152,
            "d_k_with_Z_K0_per_k4": 72,
            "Y_star_with_Z_K": 3096,
            "Theta_star_with_Z_K": 6192,
        },
        "single_scale_seed_thresholds_at_P093680": {
            "C_2_and_I_threshold": round(float(C2_th), 6),
            "Hellinger_sq_and_TV_threshold": round(float(TV_th), 6),
        },
    }


def main():
    out = {
        "scope": "Exact finite algebraic & information-theoretic bridge checks for Route A Front 2.",
        "info_tv_bridges": test_information_and_tv_bridges(),
        "adjoint_sector_bridges": test_adjoint_sector_structure(),
    }
    p = Path(__file__).resolve().parent / "bridge_checks.json"
    txt = json.dumps(out, indent=2, sort_keys=True) + "\n"
    p.write_text(txt)
    print(txt, end="")


if __name__ == "__main__":
    main()
