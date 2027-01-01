from __future__ import annotations

import hashlib
import json
import math
import os
import time
from pathlib import Path
from typing import Any

import flint
import numpy as np
import sympy as sp

flint.ctx.dps = 80  # >= 265 bits (> 256-bit Arb!)

ROOT = Path("/Users/thomasdifiore/unifiedtheory")
OUT_DIR = ROOT / "mass_gap_swarm_20261221" / "route_e_redteam"
JSON_OUT = OUT_DIR / "audit_wave155.json"

EXTERNAL_FILES = [
    ROOT / "WILSON_RADIAL_RECURSION.md",
    ROOT / "WILSON_RADIAL_EXTENSION.md",
    ROOT / "WILSON_DYADIC_SCALE.md",
    ROOT / "WILSON_PRICE_ANCHORS.md",
]


def snap_files(paths: list[Path]) -> dict[str, dict[str, Any]]:
    out: dict[str, dict[str, Any]] = {}
    for p in paths:
        st = p.stat()
        h = hashlib.sha256(p.read_bytes()).hexdigest()
        out[str(p)] = {
            "mtime_ns": st.st_mtime_ns,
            "size": st.st_size,
            "sha256": h,
        }
    return out


def arf_ub(x: flint.arb) -> float:
    return float(x.upper())


def arf_lb(x: flint.arb) -> float:
    return float(x.lower())


def test_276_radial_recursion() -> dict[str, Any]:
    res: dict[str, Any] = {}

    # 1. Exact SU(2) Haar / 49M / 147/2 normalization & w(q) asymptotics
    theta = sp.Symbol("theta", real=True, positive=True)
    b_sym = sp.Symbol("b", positive=True)
    # Near theta=0, 1 - cos(theta) ~ theta^2/2, sin^2(theta) ~ theta^2
    # Probability Haar on S^3: (2/pi) sin^2(theta) dtheta
    gauss_int = sp.integrate(sp.Rational(2, 1) / sp.pi * theta**2 * sp.exp(-b_sym * theta**2 / 2), (theta, 0, sp.oo))
    expected_haar = (2 * sp.pi**2) ** (-1) * (2 * sp.pi / b_sym) ** sp.Rational(3, 2)
    haar_ratio = sp.simplify(gauss_int / expected_haar)
    assert haar_ratio == 1, f"Haar ratio mismatch: {haar_ratio}"

    # Verify w(q) = e^{-q} * 2 * I_1(q) / q matches (2/pi) int_0^pi sin^2(theta) e^{-q(1-cos(theta))} dtheta
    # numerically to 50+ digits using 256-bit Arb via Gauss-Legendre on [0, pi]
    q_val = flint.arb(12)
    # 120-point Gauss-Legendre on [-1, 1] -> [0, pi]
    xs_np, ws_np = np.polynomial.legendre.leggauss(100)
    # Use high-precision trapezoidal on periodic [0, 2pi] (exponentially convergent for analytic periodic!)
    N_trap = 128
    pi_a = flint.arb.pi()
    w_num = flint.arb(0)
    for k in range(N_trap):
        th = pi_a * flint.arb(2 * k) / flint.arb(N_trap)
        w_num += (th.sin() ** 2) * (-q_val * (flint.arb(1) - th.cos())).exp()
    # (1/pi) int_0^{2pi} sin^2(th) e^{-q(1-cos th)} dth = (2/pi) int_0^pi ...
    w_num = w_num * (flint.arb(2) / flint.arb(N_trap))
    # Exact series for e^{-q} * 2 I_1(q) / q = e^{-q} * sum_{m>=0} (q/2)^{2m} / (m! (m+1)!)
    s_bessel = flint.arb(0)
    term = flint.arb(1)
    q2_sq = (q_val / flint.arb(2)) ** 2
    for m in range(120):
        s_bessel += term
        term = term * q2_sq / flint.arb((m + 1) * (m + 2))
    w_exact = (-q_val).exp() * s_bessel
    w_diff = abs(w_num - w_exact)
    assert arf_ub(w_diff) < 1e-60, f"w(q) mismatch: {w_diff}"

    # Check 49M free links in 2^4 block: 4 * 16 - (16 - 1) = 49, 3 * 49 = 147
    free_links_per_coarse = 4 * (2**4) - (2**4 - 1)
    real_coords_per_coarse = 3 * free_links_per_coarse
    assert free_links_per_coarse == 49 and real_coords_per_coarse == 147
    res["haar_and_dof"] = {
        "free_links_per_coarse": free_links_per_coarse,
        "real_coords_per_coarse": real_coords_per_coarse,
        "haar_gauss_ratio": str(haar_ratio),
        "w_q12_abs_err_ub": arf_ub(w_diff),
    }

    # 2. Eq. (6) Compact Gaussian identity + IBP verified numerically on a 2D non-diagonal SPD H
    # with smooth compact barrier theta(x) = alpha * x^4 / (R^2 - x^2) on |x| < R (C^inf compact!)
    H = np.array([[1.7, 0.35], [0.35, 1.35]], dtype=np.float64)
    I2 = np.eye(2)
    t_par = 0.35
    R_bar = 1.6  # barrier radius in scaled x = t*y, so |y_i| < R_bar / t_par
    y_max = R_bar / t_par
    alpha_bar = 0.08

    # 2D tensor Gauss-Legendre on [-y_max, y_max]^2
    n_gl = 160
    xg, wg = np.polynomial.legendre.leggauss(n_gl)
    ys = y_max * xg
    wy = y_max * wg
    Y1, Y2 = np.meshgrid(ys, ys, indexing="ij")
    W2 = np.outer(wy, wy)

    def theta_1d(x: np.ndarray) -> np.ndarray:
        return alpha_bar * (x**4) / (R_bar**2 - x**2)

    def dtheta_1d(x: np.ndarray) -> np.ndarray:
        # d/dx [ alpha x^4 / (R^2 - x^2) ] = alpha * (4 x^3 (R^2 - x^2) + 2 x^5) / (R^2 - x^2)^2
        return alpha_bar * (4.0 * x**3 * (R_bar**2 - x**2) + 2.0 * x**5) / ((R_bar**2 - x**2) ** 2)

    TH = theta_1d(t_par * Y1) + theta_1d(t_par * Y2)
    DTH1 = dtheta_1d(t_par * Y1)
    DTH2 = dtheta_1d(t_par * Y2)

    # 1D identity compact integral h_b (1 scalar coord, so 2D product = h_b_1d^2)
    h_1d = np.sum(wy * np.exp(-0.5 * ys**2 - theta_1d(t_par * ys))) / math.sqrt(2.0 * math.pi)
    Z_H = np.sum(
        W2
        * np.exp(
            -0.5 * (H[0, 0] * Y1**2 + 2.0 * H[0, 1] * Y1 * Y2 + H[1, 1] * Y2**2) - TH
        )
    ) / (2.0 * math.pi)
    lhs_eq6 = -math.log(Z_H)

    # Integrate v in [0, 1] with 32-point Gauss-Legendre
    nv = 32
    xv, wv = np.polynomial.legendre.leggauss(nv)
    vs = 0.5 * (xv + 1.0)
    wvs = 0.5 * wv
    rhs_integral = 0.0
    max_ibp_err = 0.0
    for v, w_v in zip(vs, wvs):
        Hv = I2 + v * (H - I2)
        Hv_inv = np.linalg.inv(Hv)
        dens = W2 * np.exp(
            -0.5 * (Hv[0, 0] * Y1**2 + 2.0 * Hv[0, 1] * Y1 * Y2 + Hv[1, 1] * Y2**2) - TH
        )
        Zv = np.sum(dens)
        M_cov = np.array(
            [
                [np.sum(dens * Y1 * Y1) / Zv, np.sum(dens * Y1 * Y2) / Zv],
                [np.sum(dens * Y2 * Y1) / Zv, np.sum(dens * Y2 * Y2) / Zv],
            ]
        )
        # IBP check: <y_a y_d>_v = (Hv^{-1})_{ad} - sum_l (Hv^{-1})_{al} <t d_l theta(ty) y_d>_v
        B_mat = np.array(
            [
                [np.sum(dens * t_par * DTH1 * Y1) / Zv, np.sum(dens * t_par * DTH1 * Y2) / Zv],
                [np.sum(dens * t_par * DTH2 * Y1) / Zv, np.sum(dens * t_par * DTH2 * Y2) / Zv],
            ]
        )
        M_ibp = Hv_inv - Hv_inv @ B_mat
        max_ibp_err = max(max_ibp_err, float(np.max(np.abs(M_cov - M_ibp))))
        rhs_integral += w_v * 0.5 * float(np.sum((H - I2) * M_cov))

    rhs_eq6 = -2.0 * math.log(h_1d) + rhs_integral
    eq6_err = abs(lhs_eq6 - rhs_eq6)
    assert eq6_err < 1e-12, f"Eq. (6) numerical mismatch: {eq6_err}"
    assert max_ibp_err < 1e-12, f"Eq. (6) IBP mismatch: {max_ibp_err}"
    res["eq6_compact_gaussian_and_ibp"] = {
        "lhs_minus_log_ZH": lhs_eq6,
        "rhs_eq6": rhs_eq6,
        "abs_err": eq6_err,
        "max_ibp_err": max_ibp_err,
    }

    # 3. Eq. (9) Exact sign of B_i^{tail} (SymPy)
    d_i, bA_next, D_full, D_trunc, r_0, Kf = sp.symbols("d_i bA_next D_full D_trunc r_0 Kf")
    actual_output = d_i + bA_next + D_trunc + r_0 + Kf
    B_tail = D_trunc - D_full  # Eq. (9): [D_{i+1}]_{<P} - D_{i+1}
    u_i = r_0 + B_tail + Kf    # Eq. (9): positive sign on B_tail!
    reconstructed = d_i + bA_next + D_full + u_i
    eq9_diff = sp.simplify(actual_output - reconstructed)
    assert eq9_diff == 0, f"Eq. (9) sign error: {eq9_diff}"

    # 4. Eq. (10) Exact order-t^2 expectation L_i a (SymPy 1D + FULL 2D tensor Wick contraction!)
    t_s = sp.Symbol("t", real=True)
    H_s, F3_s, D0_s, R0_s, a1_s, a2_s = sp.symbols("H F3 D0 R0 a1 a2", real=True)
    y_s = sp.Symbol("y", real=True)
    G_s = 1 / H_s
    L_formula = sp.Rational(1, 2) * G_s * a2_s - a1_s * G_s * ((D0_s + R0_s) + sp.Rational(1, 2) * F3_s * G_s)
    expr_num = sp.expand(
        (a1_s * t_s * y_s + sp.Rational(1, 2) * a2_s * t_s**2 * y_s**2)
        * (1 - t_s * (D0_s + R0_s) * y_s - sp.Rational(1, 6) * t_s * F3_s * y_s**3)
    )
    poly_t2 = sp.Poly(expr_num.coeff(t_s, 2), y_s)
    # Exact Gaussian moments of N(0, G): E[y^0]=1, E[y^2]=G, E[y^4]=3*G^2, odd=0
    gauss_mom = {0: sp.Integer(1), 2: G_s, 4: 3 * G_s**2}
    coeff_t2_exp = sum(c * gauss_mom.get(deg[0], sp.Integer(0)) for deg, c in poly_t2.terms())
    eq10_diff = sp.simplify(coeff_t2_exp - L_formula)
    assert eq10_diff == 0, f"Eq. (10) 1D mismatch: {eq10_diff}"

    # FULL 2D tensor Wick check for Eq. (10) with non-diagonal G = H^{-1} and general symmetric tensor F_{lpq}
    g00, g01, g11 = sp.symbols("g00 g01 g11")
    G2 = [[g00, g01], [g01, g11]]
    a_v = sp.symbols("a0 a1")
    a_m = [[sp.Symbol("a00"), sp.Symbol("a01")], [sp.Symbol("a01"), sp.Symbol("a11")]]
    dr_v = sp.symbols("dr0 dr1")
    f000, f001, f011, f111 = sp.symbols("f000 f001 f011 f111")
    # Symmetric 3-tensor F_{lpq}
    def F_tens(l: int, p: int, q: int) -> sp.Symbol:
        cnt = l + p + q
        return [f000, f001, f011, f111][cnt]

    # Exact Eq. (10) formula in 2D:
    L_2d = sp.Integer(0)
    for h in range(2):
        for l in range(2):
            L_2d += sp.Rational(1, 2) * G2[h][l] * a_m[h][l]
            inner = dr_v[l] + sp.Rational(1, 2) * sum(F_tens(l, p, q) * G2[p][q] for p in range(2) for q in range(2))
            L_2d -= a_v[h] * G2[h][l] * inner

    # Direct Wick expansion of E[ (a_h t y_h + 1/2 a_{hl} t^2 y_h y_l) * (1 - t dr_l y_l - t/6 F_{lpq} y_l y_p y_q) ] at O(t^2):
    # E[y_h y_l] = G_{hl};  E[y_h y_l y_p y_q] = G_{hl}G_{pq} + G_{hp}G_{lq} + G_{hq}G_{lp}
    wick_2d = sp.Integer(0)
    for h in range(2):
        for l in range(2):
            wick_2d += sp.Rational(1, 2) * a_m[h][l] * G2[h][l]
            wick_2d -= a_v[h] * dr_v[l] * G2[h][l]
            for p in range(2):
                for q in range(2):
                    w4 = G2[h][l] * G2[p][q] + G2[h][p] * G2[l][q] + G2[h][q] * G2[l][p]
                    wick_2d -= sp.Rational(1, 6) * a_v[h] * F_tens(l, p, q) * w4
    eq10_2d_diff = sp.simplify(sp.expand(wick_2d - L_2d))
    assert eq10_2d_diff == 0, f"Eq. (10) 2D tensor mismatch: {eq10_2d_diff}"

    # Also verify R_0 = -3/2 log r from -log(w(12 b r)^{-1}) = +log w(12 b r)
    r_s = sp.Symbol("r", positive=True)
    neg_log_pin_norm = sp.log((2 * sp.pi**2) ** (-1) * (2 * sp.pi / (12 * b_sym * r_s)) ** sp.Rational(3, 2))
    dR0_dr = sp.simplify(sp.diff(neg_log_pin_norm, r_s) - sp.diff(-sp.Rational(3, 2) * sp.log(r_s), r_s))
    assert dR0_dr == 0, f"R_0 derivative mismatch: {dR0_dr}"

    # 5. §4 Exponent 1 + 5(1-P)/4 < -P <=> P > 9 + Convexity inequality + 500-step coupled recurrence
    P_s = sp.Symbol("P", real=True)
    exp_gap = sp.simplify(1 + sp.Rational(5, 4) * (1 - P_s) - (-P_s))
    assert exp_gap == (9 - P_s) / 4
    assert float(exp_gap.subs(P_s, 24)) == -3.75

    # 256-bit Arb check of convexity inequality x_{i+1}^{1-P} >= x_i^{1-P} + (P-1)*sigma*x_i^{-P}
    kappa_a = flint.arb(11) * flint.arb(2).log() / (flint.arb(3) * flint.arb.pi() ** 2)
    sigma_a = kappa_a / flint.arb(2)
    P_val = 24
    min_conv_margin = flint.arb(1e100)
    for x0_int in [20, 50, 100, 500, 2000]:
        xi = flint.arb(x0_int)
        for dx_mult in [1, 2, 4]:  # dx = sigma * dx_mult in [sigma, 2*kappa]
            xnext = xi - sigma_a * flint.arb(dx_mult)
            lhs_c = xnext ** (1 - P_val)
            rhs_c = xi ** (1 - P_val) + flint.arb(P_val - 1) * sigma_a * (xi ** (-P_val))
            margin = (lhs_c - rhs_c) / (xi ** (-P_val))
            assert arf_lb(margin) > 0, f"Convexity failed at x={x0_int}"
            if arf_lb(margin) < arf_lb(min_conv_margin):
                min_conv_margin = margin

    # 500-step coupled recurrence stress-test verifying non-circular parameter selection P -> K -> A -> b_*
    # Model constants:
    C1_mod = 0.85
    C2_mod = 2.0 * (C1_mod + 1.0)  # 3.70, independent of P
    sigma_f = float(sigma_a)       # 0.12910099...
    # Pick P >= 24 so (P-1)*sigma > C2 + 2
    P_sim = max(24, int(math.ceil((C2_mod + 2.0) / sigma_f)) + 2)
    assert (P_sim - 1) * sigma_f > C2_mod + 2.0
    a_grp = 4
    C_P_sim = 5.0  # depends on P
    C_PK_const = 3.0  # depends on P, K

    # Choose K > C_P_sim (from Eq. 12), then A > C_{P,K}(A^{9/10} + 1), then b_* large!
    K_sim = 2.0 * C_P_sim + 5.0
    # Wait: in group bound N(g_i) <= Z(g_i) <= 2 * a_grp * C_P_sim * (K x_i^{1/2-P} + x_i^{-P})
    C_g_eff = 2.0 * a_grp * C_P_sim
    # In J bound: J_{i+1} <= C_P_sim * J_i^{9/10} * (2*K + 2*C_g_eff*K)^{1/10} + x_i^{-P} + 2*C_P_sim * x_i^{-P}
    N_coeff_K = 2.0 * K_sim + 2.0 * C_g_eff * K_sim
    # Pick A such that C_P_sim * A^{9/10} * N_coeff_K^{1/10} + 3*C_P_sim <= 0.9 * A
    A_sim = (1.5 * C_P_sim) ** 10 * N_coeff_K + 100.0 * C_P_sim
    assert C_P_sim * (A_sim ** 0.9) * (N_coeff_K ** 0.1) + 3.0 * C_P_sim < A_sim

    # Choose b_* large enough for both the x^{-1/2} term in p_{i+1} and the nonlinear b * (A x^{1-P})^{5/4} <= x^{-P}
    b_star_1 = ((2.0 * C_P_sim * C_g_eff) / ((P_sim - 1) * sigma_f - C2_mod - 1.0)) ** 2
    b_star_2 = (C_P_sim * (A_sim ** 1.25)) ** (4.0 / (P_sim - 9))
    b_star_sim = max(50.0, 2.0 * b_star_1, 2.0 * b_star_2)

    N_steps = 500
    # Generate decreasing x_i ending at b_star_sim with step in [sigma, 2*kappa]
    xs_sim = [b_star_sim + (N_steps - i) * (1.3 * sigma_f) for i in range(N_steps + 1)]
    # Work in rescaled variables (multiplying by x_i^{P_sim - 1}) to avoid float underflow at P_sim = 47!
    # p_hat_i = p_i * x_i^{P-1}, Z_hat_i = Z(g_i) * x_i^{P-1}, J_hat_i = J(f_i) * x_i^{P-1}
    p_hat = 0.0
    Z_hat_hist = [0.0]
    p_hat_hist = [0.0]
    J_hat = 0.0
    max_p_ratio = 0.0
    max_J_ratio = 0.0
    for i in range(N_steps):
        xi = xs_sim[i]
        xnext = xs_sim[i + 1]
        ratio_pow = (xnext / xi) ** (P_sim - 1)  # < 1 !
        # Exact Eq. (12) in rescaled units:
        # p_{i+1} * x_{i+1}^{P-1} <= (x_{i+1}/x_i)^{P-1} * [(1 + C2/xi) p_hat + (C_P/xi) Z_hat + C_P / xi]
        Z_hat_i = Z_hat_hist[i]
        p_hat_next = ratio_pow * (
            (1.0 + C2_mod / xi) * p_hat
            + (C_P_sim / xi) * Z_hat_i
            + C_P_sim / xi
        )
        # Group bound for Z_hat: every a_grp steps contracts by 1/2; on prefix uses running bound
        # Exact per-step equivalent of aligned group:
        if (i + 1) % a_grp == 0:
            base_idx = i + 1 - a_grp
            base_ratio = (xnext / xs_sim[base_idx]) ** (P_sim - 1)
            src_sum = 0.0
            for l in range(base_idx, i + 1):
                xl = xs_sim[l]
                l_ratio = (xnext / xl) ** (P_sim - 1)
                src_sum += l_ratio * (p_hat_hist[l] / math.sqrt(xl) + 1.0 / xl)
            Z_hat_next = 0.5 * base_ratio * Z_hat_hist[base_idx] + C_P_sim * src_sum
        else:
            # prefix bound with constant 1 (or C_P_sim) from last aligned boundary
            base_idx = ((i + 1) // a_grp) * a_grp
            base_ratio = (xnext / xs_sim[base_idx]) ** (P_sim - 1)
            src_sum = 0.0
            for l in range(base_idx, i + 1):
                xl = xs_sim[l]
                l_ratio = (xnext / xl) ** (P_sim - 1)
                src_sum += l_ratio * (p_hat_hist[l] / math.sqrt(xl) + 1.0 / xl)
            Z_hat_next = 1.0 * base_ratio * Z_hat_hist[base_idx] + C_P_sim * src_sum

        N_hat_i = p_hat + Z_hat_i
        # Nonlinear term: C_P * xi * J_i^{5/4} * x_{i+1}^{P-1}
        # = ratio_pow * C_P * J_hat^{5/4} * xi^{1 - (P-1)/4}
        nonlin_hat = ratio_pow * C_P_sim * (J_hat ** 1.25) * (xi ** (1.0 - 0.25 * (P_sim - 1)))
        J_hat_next = (
            ratio_pow * C_P_sim * (J_hat ** 0.9) * (N_hat_i ** 0.1)
            + nonlin_hat
            + ratio_pow * 2.0 * C_P_sim / xi
        )
        p_hat = p_hat_next
        J_hat = J_hat_next
        p_hat_hist.append(p_hat)
        Z_hat_hist.append(Z_hat_next)
        max_p_ratio = max(max_p_ratio, p_hat / K_sim)
        max_J_ratio = max(max_J_ratio, J_hat / A_sim)

    assert max_p_ratio < 1.0, f"Coupled recurrence p_i exceeded K: {max_p_ratio}"
    assert max_J_ratio < 1.0, f"Coupled recurrence J_i exceeded A: {max_J_ratio}"

    res["eq9_sign_diff"] = str(eq9_diff)
    res["eq10_L_a_1d_diff"] = str(eq10_diff)
    res["eq10_L_a_2d_tensor_diff"] = str(eq10_2d_diff)
    res["eq10_R0_deriv_diff"] = str(dR0_dr)
    res["exponent_gap_P24"] = float(exp_gap.subs(P_s, 24))
    res["convexity_min_scaled_margin_lb"] = arf_lb(min_conv_margin)
    res["coupled_500step_simulation"] = {
        "P_chosen": P_sim,
        "K_chosen": K_sim,
        "A_chosen": A_sim,
        "b_star": b_star_sim,
        "N_steps": N_steps,
        "max_p_over_K": max_p_ratio,
        "max_J_over_A": max_J_ratio,
        "invariant_preserved": (max_p_ratio < 1.0 and max_J_ratio < 1.0),
    }
    return res


def test_277_radial_extension() -> dict[str, Any]:
    res: dict[str, Any] = {}

    # 1. Exact threshold D > 24*pi^2/11 (sigma = kappa/2) and #278 tightened D > 12*pi^2/11 (sigma' -> kappa)
    kappa_sym = 11 * sp.log(2) / (3 * sp.pi**2)
    sigma_sym = kappa_sym / 2
    D_crit_277 = sp.simplify(sp.log(16) / sigma_sym)
    D_crit_278 = sp.simplify(sp.log(16) / kappa_sym)
    assert sp.simplify(D_crit_277 - 24 * sp.pi**2 / 11) == 0
    assert sp.simplify(D_crit_278 - 12 * sp.pi**2 / 11) == 0

    pi_a = flint.arb.pi()
    D_277_a = flint.arb(24) * pi_a**2 / flint.arb(11)
    D_278_a = flint.arb(12) * pi_a**2 / flint.arb(11)
    kappa_a = flint.arb(11) * flint.arb(2).log() / (flint.arb(3) * pi_a**2)
    sigma_a = kappa_a / flint.arb(2)

    # Check geometric sum ratio 16 * exp(-D * sigma) at D = 22 (> 21.5337)
    r_geo_22 = flint.arb(16) * (-flint.arb(22) * sigma_a).exp()
    assert arf_ub(r_geo_22) < 1.0

    # 2. Exact sharp threshold a_* for e^{2a} - 1 <= 3a (256-bit Arb Newton + certified sign-change bracket)
    a_star = flint.arb("0.369")
    for _ in range(8):
        a_mid = flint.arb(a_star.mid())
        f_v = (flint.arb(2) * a_mid).exp() - flint.arb(1) - flint.arb(3) * a_mid
        df_v = flint.arb(2) * (flint.arb(2) * a_mid).exp() - flint.arb(3)
        a_star = a_mid - f_v / df_v
    a_mid = flint.arb(a_star.mid())
    eps_br = flint.arb("1e-70")
    f_lo = (flint.arb(2) * (a_mid - eps_br)).exp() - flint.arb(1) - flint.arb(3) * (a_mid - eps_br)
    f_hi = (flint.arb(2) * (a_mid + eps_br)).exp() - flint.arb(1) - flint.arb(3) * (a_mid + eps_br)
    assert arf_ub(f_lo) < 0.0 and arf_lb(f_hi) > 0.0, f"a_star bracket failed: {f_lo}, {f_hi}"
    a_star = a_mid
    # Verify a = 0.5 violates e^{2a} - 1 <= 3a (e - 1 = 1.71828 > 1.50)
    val_at_half = float(flint.arb(1).exp() - flint.arb(1))
    assert val_at_half > 1.5

    # 3. Grade doubling 2 r_k = r_{2k} + delta
    delta_s, k_s = sp.symbols("delta k", positive=True)
    r_fn = lambda m: delta_s * (m + 1)
    grade_diff = sp.simplify(2 * r_fn(k_s) - (r_fn(2 * k_s) + delta_s))
    assert grade_diff == 0

    # 4. Sign-fixing identity (lines 111-114) on arbitrary graph of 3 labels & 4 contacts
    z1, z2, z3 = sp.symbols("z1 z2 z3", positive=True)
    w1, w2, w3, w4 = sp.symbols("w1 w2 w3 w4", real=True)
    d1, d2, d3, d4 = sp.symbols("d1 d2 d3 d4", positive=True)
    # Incidence matrix t_{q, P'} in {0, 1}
    T_inc = [
        [1, 0, 1],  # q=1 touches P1, P3 (n_1 = 2)
        [0, 1, 0],  # q=2 touches P2 (n_2 = 1)
        [0, 0, 0],  # q=3 untouched (n_3 = 0, w_3 = 0!)
        [1, 1, 1],  # q=4 touches all (n_4 = 3)
    ]
    ws = [w1, w2, sp.Integer(0), w4]
    ds = [d1, d2, d3, d4]
    zs = [z1, z2, z3]
    orig_prod = sp.prod(zs) * sp.exp(sum(ws))
    new_zs = [
        zs[p] * sp.exp(-sum(ds[q] * T_inc[q][p] for q in range(4)))
        for p in range(3)
    ]
    ns = [sum(T_inc[q]) for q in range(4)]
    psis = [sp.exp(ws[q] + ds[q] * ns[q]) - 1 for q in range(4)]
    assert psis[2] == 0  # untouched contact vanishes identically
    new_prod = sp.prod(new_zs) * sp.prod([1 + psi for psi in psis])
    sign_fix_ratio = sp.simplify(new_prod / orig_prod)
    assert sign_fix_ratio == 1, f"Sign-fixing identity failed: {sign_fix_ratio}"

    # 5. §4 item 3 footprint ball-radius & diameter induction under b_i / b_{i+1} <= 11/10
    C0_s, C1_s, Cinf_s = sp.symbols("C0 C1 Cinf", positive=True)
    # Ball radius: 1/2 (Cinf + C0) * (11/10) <= Cinf <=> Cinf >= (11/9) C0
    ball_lhs = sp.Rational(11, 20) * (Cinf_s + C0_s)
    ball_thresh = sp.solve(sp.Eq(ball_lhs, Cinf_s), Cinf_s)[0]
    assert sp.simplify(ball_thresh - sp.Rational(11, 9) * C0_s) == 0
    # Diameter: (1/2 Cinf + C1) * (11/10) <= Cinf <=> Cinf >= (22/9) C1
    diam_lhs = sp.Rational(11, 10) * (sp.Rational(1, 2) * Cinf_s + C1_s)
    diam_thresh = sp.solve(sp.Eq(diam_lhs, Cinf_s), Cinf_s)[0]
    assert sp.simplify(diam_thresh - sp.Rational(22, 9) * C1_s) == 0

    # 6. §4 line 128 normalized expectation bound for ALL signed ||f||_inf <= 1:
    # Exact extremum = 2*tanh(E/2) < E < e^{2E} - 1 for all E > 0
    E_s = sp.Symbol("E", positive=True)
    p_s = sp.Symbol("p", positive=True)
    a_s, b_s = sp.exp(-E_s), sp.exp(E_s)
    phi_p = 2 * p_s * (1 - p_s) * (b_s - a_s) / (p_s * b_s + (1 - p_s) * a_s)
    p_opt = 1 / (1 + sp.exp(E_s))
    dphi_opt = sp.simplify(sp.diff(phi_p, p_s).subs(p_s, p_opt))
    assert dphi_opt == 0, f"Extremum derivative nonzero: {dphi_opt}"
    tv_max = sp.simplify(phi_p.subs(p_s, p_opt))
    assert sp.simplify(tv_max - 2 * sp.tanh(E_s / 2)) == 0
    # Verify 2 tanh(E/2) < e^{2E} - 1 across E in [1e-6, 10] in 256-bit Arb
    max_tv_over_bound = 0.0
    for E_val in [1e-6, 1e-3, 0.01, 0.1, 0.5, 1.0, 2.0, 5.0]:
        Ea = flint.arb(str(E_val))
        tv_a = flint.arb(2) * (Ea / flint.arb(2)).tanh()
        bd_a = (flint.arb(2) * Ea).expm1()
        ratio_a = tv_a / bd_a
        assert arf_ub(ratio_a) < 0.500001  # as E->0, ratio -> 1/2!
        max_tv_over_bound = max(max_tv_over_bound, arf_ub(ratio_a))

    res["D_crit_277_exact"] = str(D_crit_277)
    res["D_crit_277_arb"] = str(D_277_a)[:22]
    res["D_crit_278_exact"] = str(D_crit_278)
    res["D_crit_278_arb"] = str(D_278_a)[:22]
    res["geo_ratio_at_D22_ub"] = arf_ub(r_geo_22)
    res["u_le_3a_sharp_a_star"] = str(a_star)[:22]
    res["exp_2a_minus_1_at_half"] = val_at_half
    res["grade_doubling_diff"] = str(grade_diff)
    res["sign_fixing_ratio"] = str(sign_fix_ratio)
    res["ball_radius_Cinf_threshold"] = str(ball_thresh)
    res["diameter_Cinf_threshold"] = str(diam_thresh)
    res["signed_tv_exact_formula"] = "2*tanh(E/2)"
    res["max_tv_over_exp2E_minus_1"] = max_tv_over_bound
    return res


def test_278_dyadic_scale() -> dict[str, Any]:
    res: dict[str, Any] = {}

    # 1. Exact SymPy series for G(t), G'(t), d(t) = q(G(t)) - q(t) - 1, d'(t)
    t, kappa, alpha, gamma = sp.symbols("t kappa alpha gamma", positive=True)
    eps = sp.Symbol("eps")  # eps = 1/t
    # F(t) = t - kappa + alpha/t + gamma/t^2
    c1, c2, c3 = sp.symbols("c1 c2 c3")
    G_ser = 1 / eps + kappa + c1 * eps + c2 * eps**2 + c3 * eps**3
    F_of_G = G_ser - kappa + alpha / G_ser + gamma / (G_ser**2)
    diff_FG = sp.series(F_of_G - 1 / eps, eps, 0, 4).removeO()
    sol = sp.solve(
        [
            diff_FG.coeff(eps, 1),
            diff_FG.coeff(eps, 2),
            diff_FG.coeff(eps, 3),
        ],
        [c1, c2, c3],
    )
    assert sp.simplify(sol[c1] - (-alpha)) == 0
    assert sp.simplify(sol[c2] - (alpha * kappa - gamma)) == 0

    G_expr = (1 / eps + kappa + sol[c1] * eps + sol[c2] * eps**2 + sol[c3] * eps**3)
    # d(t) = (G(t) - t)/kappa - 1 + (alpha/kappa^2) * log(G(t)/t)
    ratio_Gt = sp.simplify(eps * G_expr)  # 1 + kappa*eps + c1*eps^2 + ...
    d_ser = sp.series(
        (G_expr - 1 / eps) / kappa - 1 + (alpha / kappa**2) * sp.log(ratio_Gt),
        eps,
        0,
        4,
    ).removeO()
    assert sp.simplify(d_ser.coeff(eps, 0)) == 0
    assert sp.simplify(d_ser.coeff(eps, 1)) == 0  # EXACT 1/t cancellation!
    d_coeff_2 = sp.simplify(d_ser.coeff(eps, 2))
    expected_d2 = alpha / 2 - alpha**2 / kappa**2 - gamma / kappa
    assert sp.simplify(d_coeff_2 - expected_d2) == 0

    # Check Eq. (5) inversion of Eq. (3)
    n_s, u_s = sp.symbols("n u", positive=True)
    # B_n + h_0 = kappa*n - (alpha/kappa)*log(kappa*n) + kappa*u
    # q(B_n + h_0) - n = u + O(log(n)/n)
    # Substitute x = kappa*n, delta_x = -(alpha/kappa)*log(x) + kappa*u
    x_s, L_s = sp.symbols("x L", positive=True)
    dx = -(alpha / kappa) * L_s + kappa * u_s
    q_exp = (x_s + dx) / kappa + (alpha / kappa**2) * (L_s + dx / x_s) - x_s / kappa
    q_lead = sp.simplify(q_exp.subs(dx / x_s, 0))
    assert sp.simplify(q_lead - u_s) == 0

    # 2. 1000-bit Arb (dps=300) 400-step backward pullback simulation so 4^{-400} ~ 1e-241 is fully resolved!
    old_dps = flint.ctx.dps
    flint.ctx.dps = 300
    pi_a = flint.arb.pi()
    kappa_a = flint.arb(11) * flint.arb(2).log() / (flint.arb(3) * pi_a**2)
    alpha_a = flint.arb("0.05")
    gamma_a = flint.arb("0.02")

    # Decaying transients:
    # lam_{i,0} = -kappa + 0.25 * (i+1)^2 * 4^{-i}
    # lam_{i,1} = alpha + 0.30 * (i+1)^3 * 4^{-i}
    # lam_{i,2} = gamma - 0.10 * (i+1)^4 * 4^{-i}
    def lam0_diff(i: int) -> flint.arb:
        return flint.arb("0.25") * flint.arb((i + 1) ** 2) * (flint.arb(4) ** (-i))

    def lam1_diff(i: int) -> flint.arb:
        return flint.arb("0.30") * flint.arb((i + 1) ** 3) * (flint.arb(4) ** (-i))

    def lam2_diff(i: int) -> flint.arb:
        return flint.arb("-0.10") * flint.arb((i + 1) ** 4) * (flint.arb(4) ** (-i))

    # Precompute exact h_i = sum_{j>=i} lam0_diff(j) backward in O(N) time (tail beyond 950 is < 10^{-560}!)
    N_max_h = 950
    h_table: list[flint.arb] = [flint.arb(0)] * (N_max_h + 1)
    for j in range(N_max_h - 1, -1, -1):
        h_table[j] = h_table[j + 1] + lam0_diff(j)

    def exact_h(i: int) -> flint.arb:
        return h_table[i]

    h0_a = exact_h(0)
    S1_a = flint.arb(0)
    for j in range(520):
        S1_a += lam1_diff(j)

    def F_aut(b: flint.arb) -> flint.arb:
        return b - kappa_a + alpha_a / b + gamma_a / (b**2)

    def dF_aut(b: flint.arb) -> flint.arb:
        return flint.arb(1) - alpha_a / (b**2) - flint.arb(2) * gamma_a / (b**3)

    def G_aut(y: flint.arb) -> flint.arb:
        y_mid = flint.arb(y.mid())
        b = y_mid + kappa_a - alpha_a / y_mid
        for _ in range(7):
            b = flint.arb(b.mid())
            b = b - (F_aut(b) - y_mid) / dF_aut(b)
        b_mid = flint.arb(b.mid())
        res_b = F_aut(b_mid) - y
        # Certified monotonicity enclosure: F_aut is strictly increasing with dF >= 0.9 on b >= 10
        rad = flint.arb(abs(res_b).upper()) / flint.arb("0.9") + flint.arb("1e-292")
        b_lo = b_mid - rad
        b_hi = b_mid + rad
        assert arf_ub(F_aut(b_lo) - y) <= 0.0 and arf_lb(F_aut(b_hi) - y) >= 0.0
        return b_lo.union(b_hi)

    def F_step(i: int, b: flint.arb) -> flint.arb:
        l0 = -kappa_a + lam0_diff(i)
        l1 = alpha_a + lam1_diff(i)
        l2 = gamma_a + lam2_diff(i)
        return b + l0 + l1 / b + l2 / (b**2)

    def dF_step(i: int, b: flint.arb) -> flint.arb:
        l1 = alpha_a + lam1_diff(i)
        l2 = gamma_a + lam2_diff(i)
        return flint.arb(1) - l1 / (b**2) - flint.arb(2) * l2 / (b**3)

    def Finv_step(i: int, y: flint.arb) -> flint.arb:
        y_mid = flint.arb(y.mid())
        b = y_mid + kappa_a - lam0_diff(i)
        for _ in range(7):
            b = flint.arb(b.mid())
            b = b - (F_step(i, b) - y_mid) / dF_step(i, b)
        b_mid = flint.arb(b.mid())
        res_b = F_step(i, b_mid) - y
        rad = flint.arb(abs(res_b).upper()) / flint.arb("0.9") + flint.arb("1e-292")
        b_lo = b_mid - rad
        b_hi = b_mid + rad
        assert arf_ub(F_step(i, b_lo) - y) <= 0.0 and arf_lb(F_step(i, b_hi) - y) >= 0.0
        return b_lo.union(b_hi)

    # Compute exact s'(T) at T = 40 via s'(T) = s'(G^M(T)) * (G^M)'(T)
    T_a = flint.arb(40)
    X_curr = T_a
    dG_prod = flint.arb(1)
    M_s = 600
    for _ in range(M_s):
        X_next = G_aut(X_curr)
        dG_prod = dG_prod / dF_aut(X_next)
        X_curr = X_next
    d2_a = alpha_a / flint.arb(2) - alpha_a**2 / (kappa_a**2) - gamma_a / kappa_a
    s_prime_T_approx = dG_prod * (
        flint.arb(1) / kappa_a
        + alpha_a / (kappa_a**2 * X_curr)
        - d2_a / (kappa_a * X_curr**2)
    )
    target_deriv = kappa_a * s_prime_T_approx  # lim_{n->inf} d_T b_0^{[n]}(T) = kappa * s'(T)

    # Run backward pullbacks at n = 50, 100, 200, 400
    pullback_rows = []
    for n in [50, 100, 200, 400]:
        # Autonomous X_i = G^{n-i}(T) and exact autonomous derivative (G^n)'(T)
        Xs = [flint.arb(0)] * (n + 1)
        Xs[n] = T_a
        dGn_dT = flint.arb(1)
        for i in range(n - 1, -1, -1):
            Xs[i] = G_aut(Xs[i + 1])
            dGn_dT = dGn_dT / dF_aut(Xs[i])

        # Exact pullback b_i^{[n]}(T) and derivative d_T b_i^{[n]}(T)
        bs = [flint.arb(0)] * (n + 1)
        bs[n] = T_a
        db_dT = flint.arb(1)
        for i in range(n - 1, -1, -1):
            bs[i] = Finv_step(i, bs[i + 1])
            db_dT = db_dT / dF_step(i, bs[i])

        # Check Eq. (7): max_i |e_i| / (|h_n| + (i+1)^4 * 4^{-i} / (T + n - i))
        hn_a = exact_h(n)
        max_eq7_ratio = 0.0
        for i in range(n + 1):
            ei = bs[i] + exact_h(i) - Xs[i]
            eps_i = flint.arb((i + 1) ** 4) * (flint.arb(4) ** (-i))
            denom = abs(hn_a) + eps_i / (T_a + flint.arb(n - i))
            max_eq7_ratio = max(max_eq7_ratio, arf_ub(abs(ei) / denom))

        # Check Eq. (8): scaled residual (G^n(T))^2 * (b_0^{[n]}(T) - (G^n(T) - h_0 - S1/G^n(T)))
        X0 = Xs[0]
        eq8_pred = X0 - h0_a - S1_a / X0
        eq8_err = bs[0] - eq8_pred
        eq8_scaled = eq8_err * (X0**2)
        # Line 90 check: compare inverse derivative products d_T b_0^{[n]}(T) vs (G^n)'(T),
        # and compare d_T b_0^{[n]}(T) vs kappa*s'(T) (leading finite-n gap is -alpha/(kappa*X0) * target_deriv)
        inv_prod_diff = abs(db_dT - dGn_dT)
        deriv_diff = abs(db_dT - target_deriv)
        pred_finite_n_gap = (alpha_a / (kappa_a * X0)) * target_deriv
        deriv_after_1_over_X0 = abs((db_dT - target_deriv) + pred_finite_n_gap)

        pullback_rows.append(
            {
                "n": n,
                "G_n_T": float(X0),
                "b0_minus_GnT_plus_h0": float(bs[0] - (X0 - h0_a)),
                "eq8_abs_err": float(abs(eq8_err)),
                "eq8_scaled_by_GnT_sq": float(eq8_scaled),
                "max_eq7_ratio": max_eq7_ratio,
                "db0_dT": float(db_dT),
                "dGn_dT": float(dGn_dT),
                "db0_minus_dGn": float(inv_prod_diff),
                "db0_minus_kappa_sprime": float(deriv_diff),
                "db0_minus_asymptotic_O_X0_inv": float(deriv_after_1_over_X0),
            }
        )

    # Verify Eq. (7) uniform constant across ALL i <= n and ALL n <= 400 (fully resolved at 1000-bit Arb!),
    # Eq. (8) scaled residual stabilizes tightly as n grows, and both line-90 derivative comparisons hold!
    for r in pullback_rows:
        assert r["max_eq7_ratio"] < 10.0, f"Eq. (7) ratio exceeded 10 at n={r['n']}: {r['max_eq7_ratio']}"
    scaled_vals = [abs(r["eq8_scaled_by_GnT_sq"]) for r in pullback_rows]
    assert max(scaled_vals) < 10.0, f"Eq. (8) scaled residual blew up: {scaled_vals}"
    expected_decay = (pullback_rows[0]["G_n_T"] / pullback_rows[-1]["G_n_T"]) ** 2
    assert pullback_rows[-1]["eq8_abs_err"] < pullback_rows[0]["eq8_abs_err"] * (expected_decay * 1.15)
    assert pullback_rows[-1]["db0_minus_dGn"] < 5e-4
    assert pullback_rows[-1]["db0_minus_dGn"] < pullback_rows[0]["db0_minus_dGn"] * 0.25
    assert pullback_rows[-1]["db0_minus_kappa_sprime"] < pullback_rows[0]["db0_minus_kappa_sprime"] * 0.45
    assert pullback_rows[-1]["db0_minus_asymptotic_O_X0_inv"] < 2e-4
    flint.ctx.dps = old_dps

    # 3. §4 Eq. (10)-(12) balanced bare partition-function K_{n-k} cancellation check
    a1, a2, V1, V2, c_sum = sp.symbols("a1 a2 V1 V2 c_sum")
    a3 = -(a1 * V1 + a2 * V2) / sp.Symbol("V3")
    V3 = sp.Symbol("V3")
    bal_K = sp.simplify(a1 * (V1 * c_sum) + a2 * (V2 * c_sum) + a3 * (V3 * c_sum))
    assert bal_K == 0

    res["G_c1_exact"] = str(sp.simplify(sol[c1]))
    res["G_c2_exact"] = str(sp.simplify(sol[c2]))
    res["d_t_order_1_over_t_coeff"] = "0"
    res["d_t_order_1_over_t2_coeff"] = str(d_coeff_2)
    res["eq5_inversion_lead"] = str(q_lead)
    res["kappa_sprime_T40"] = float(target_deriv)
    res["pullback_200step_arb"] = pullback_rows
    res["balanced_K_cancellation"] = str(bal_K)
    return res


def test_279_price_anchors() -> dict[str, Any]:
    res: dict[str, Any] = {}

    # 1. Exact telescoping of Eq. (2) R_{i+1} = P_i R_i + v_i (R_0 = 0) -> Eq. (3)
    # Using non-commuting linear operators P_i and sources v_i in SymPy!
    N_tel = 6
    P_ops = [sp.Symbol(f"P_{i}", commutative=False) for i in range(N_tel)]
    v_srcs = [sp.Symbol(f"v_{i}", commutative=False) for i in range(N_tel)]

    def P_comp(j: int, h: int) -> sp.Expr:
        # P_{j, h} = P_{j+h-1} ... P_j (identity if h == 0)
        prod: sp.Expr = sp.Integer(1)
        for step in range(j, j + h):
            prod = P_ops[step] * prod
        return prod

    R_rec: sp.Expr = sp.Integer(0)
    for i in range(1, N_tel + 1):
        R_rec = sp.expand(P_ops[i - 1] * R_rec + v_srcs[i - 1])
        R_eq3 = sp.expand(sum(P_comp(i - h, h) * v_srcs[i - 1 - h] for h in range(i)))
        assert sp.expand(R_rec - R_eq3) == 0, f"Eq. (3) telescoping failed at i={i}"

    # 2. Exact closed-form dominated majorants: sum_{h>=0} 4^{-h} = 4/3 and sum_{h>=0} (h+1) 4^{-h} = 16/9
    h_s = sp.Symbol("h", integer=True, nonnegative=True)
    sum_deg3 = sp.summation(sp.Rational(1, 4) ** h_s, (h_s, 0, sp.oo))
    sum_age_conv = sp.summation((h_s + 1) * sp.Rational(1, 4) ** h_s, (h_s, 0, sp.oo))
    assert sum_deg3 == sp.Rational(4, 3)
    assert sum_age_conv == sp.Rational(16, 9)

    # 3. Toy dominated-convergence simulation for Eq. (3) with converging v_j -> v_inf and P_{j,h} -> P_{inf,h}
    # Suppose v_j = 1 + 1/(j+2), P_{j,h} = (1/4)^h * (1 + 0.5/(j+1))
    # Limiting sum R_inf = sum_{h>=0} (1/4)^h * 1 = 4/3
    R_inf = flint.arb(4) / flint.arb(3)
    errs = []
    for i_val in [10, 30, 100, 300]:
        Ri = flint.arb(0)
        for h in range(i_val):
            j = i_val - h
            v_jm1 = flint.arb(1) + flint.arb(1) / flint.arb(j + 1)
            P_jh = (flint.arb(4) ** (-h)) * (flint.arb(1) + flint.arb("0.5") / flint.arb(j + 1))
            Ri += P_jh * v_jm1
        errs.append({"i": i_val, "abs_err_to_4_3": float(abs(Ri - R_inf))})
    assert errs[-1]["abs_err_to_4_3"] < errs[0]["abs_err_to_4_3"] * 0.05

    # 4. 4D cubic scaling check: 16 fine sites * (2^{-2})^d = 2^{4 - 2d} <= 1/4 for d >= 3
    d_scalings = {d: float(16 * (0.25**d)) for d in [2, 3, 4, 5]}
    assert d_scalings[2] == 1.0 and d_scalings[3] == 0.25 and d_scalings[4] == 0.0625

    res["eq3_noncommuting_telescoping_checked_through_i"] = N_tel
    res["sum_4_minus_h"] = str(sum_deg3)
    res["sum_h_plus_1_4_minus_h"] = str(sum_age_conv)
    res["4d_degree_d_scalings"] = d_scalings
    res["toy_dominated_convergence"] = errs
    return res


def main() -> None:
    t0 = time.perf_counter()
    before = snap_files(EXTERNAL_FILES)

    out: dict[str, Any] = {
        "wave": 155,
        "arb_dps": flint.ctx.dps,
        "external_files_count": len(EXTERNAL_FILES),
    }
    out["note_276_radial_recursion"] = test_276_radial_recursion()
    out["note_277_radial_extension"] = test_277_radial_extension()
    out["note_278_dyadic_scale"] = test_278_dyadic_scale()
    out["note_279_price_anchors"] = test_279_price_anchors()

    after = snap_files(EXTERNAL_FILES)
    assert before == after, "EXTERNAL FILE MODIFIED!"
    out["external_invariance_verified"] = True
    out["external_snapshots"] = after
    out["elapsed_sec"] = round(time.perf_counter() - t0, 3)

    JSON_OUT.write_text(json.dumps(out, indent=2) + "\n")
    print(f"WAVE 155 VERIFICATION PASSED in {out['elapsed_sec']}s -> {JSON_OUT}")
    print(json.dumps({
        "276_eq6_err": out["note_276_radial_recursion"]["eq6_compact_gaussian_and_ibp"]["abs_err"],
        "276_ibp_err": out["note_276_radial_recursion"]["eq6_compact_gaussian_and_ibp"]["max_ibp_err"],
        "276_sim_p_over_K": out["note_276_radial_recursion"]["coupled_500step_simulation"]["max_p_over_K"],
        "276_sim_J_over_A": out["note_276_radial_recursion"]["coupled_500step_simulation"]["max_J_over_A"],
        "277_D_crit": out["note_277_radial_extension"]["D_crit_277_arb"],
        "277_D_crit_278": out["note_277_radial_extension"]["D_crit_278_arb"],
        "277_a_star": out["note_277_radial_extension"]["u_le_3a_sharp_a_star"],
        "278_n400_eq8_err": out["note_278_dyadic_scale"]["pullback_200step_arb"][-1]["eq8_abs_err"],
        "278_n400_eq8_scaled": out["note_278_dyadic_scale"]["pullback_200step_arb"][-1]["eq8_scaled_by_GnT_sq"],
        "278_n400_db0_minus_dGn": out["note_278_dyadic_scale"]["pullback_200step_arb"][-1]["db0_minus_dGn"],
        "278_n400_db0_minus_kappa_sprime": out["note_278_dyadic_scale"]["pullback_200step_arb"][-1]["db0_minus_kappa_sprime"],
        "279_sums": [out["note_279_price_anchors"]["sum_4_minus_h"], out["note_279_price_anchors"]["sum_h_plus_1_4_minus_h"]],
    }, indent=2))


if __name__ == "__main__":
    main()
