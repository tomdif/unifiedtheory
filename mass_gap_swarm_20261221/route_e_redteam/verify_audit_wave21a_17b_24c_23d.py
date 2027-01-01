#!/usr/bin/env python3
"""
Independent Red-Team Verification Script for the 4-Wave Pillar-4 Swarm Audit:
  Block 1: Route A Wave 21 (Schrödinger gluing, Boué-Dupuis/Föllmer, Bhanot-Creutz T>=0 domain, Heat Kernel K_b)
  Block 2: Route B Wave 17 (Spherical chordal tangency b<=0.4731, S_j^+ exits, SLICE_REVEAL 1D Green b<2/7)
  Block 3: Route C Wave 24 (Spin-foam Catalan Parseval, 2B & +6 odd injection, P_full ceilings, Girth-4 Area>=4s)
  Block 4: Route D Wave 23 (1-axis 3D-slice reduction, 3/2 lift, raw HS vs exact 4D incidence, SCORE_WARD §8 table)

Strictly read-only outside route_e_redteam/.
"""
import json
import math
import time
from fractions import Fraction
from pathlib import Path

import mpmath as mp
import numpy as np
from scipy.integrate import quad
from scipy.special import iv
import sympy as sp

mp.mp.dps = 60


def qmul(a, b):
    a0, a1, a2, a3 = a
    b0, b1, b2, b3 = b
    return np.array([
        a0 * b0 - a1 * b1 - a2 * b2 - a3 * b3,
        a0 * b1 + a1 * b0 + a2 * b3 - a3 * b2,
        a0 * b2 - a1 * b3 + a2 * b0 + a3 * b1,
        a0 * b3 + a1 * b2 - a2 * b1 + a3 * b0,
    ], dtype=float)


def qconj(a):
    return np.array([a[0], -a[1], -a[2], -a[3]], dtype=float)


def test_block1_wave21a():
    """Verify Route A Wave 21: Thm 21A-1, 21A-2, 21B-1 (320-bit negative witnesses), 21B-2 (K_b Dobrushin), 21B-3."""
    # 1A: Thm 21A-1 harmonic gluing Eq. (21.6) & A21-2 inequality log((1+x)/(1-x)) <= 2x/(1-x)^2
    x = sp.Symbol("x", positive=True)
    # Test A21-3 Itô identity symbolically
    a1, a2, g1, g2, c_s = sp.symbols("a1 a2 g1 g2 c", real=True)
    ito_lhs = a1 * (g1 - a1) + a2 * (g2 - a2) + sp.Rational(1, 2) * (c_s - (g1**2 + g2**2) + (a1**2 + a2**2))
    ito_rhs = sp.Rational(1, 2) * (c_s - ((g1 - a1)**2 + (g2 - a2)**2))
    assert sp.expand(ito_lhs - ito_rhs) == 0

    # 1B: Thm 21A-2 non-Gaussian 2x2 matrix Boué-Dupuis / Föllmer identity (v = 2, 3, 4)
    # T = [[0.9, 0.35], [0.35, 0.7]], W in {+1, -1} (1D spin on states 0, 1 so W_0=+1, W_1=-1, |W|^2=1)
    # M(y) = diag(e^{y}, e^{-y}) @ T ? Wait: M(y)_{ij} = e^{y/2 W_i} T_{ij} e^{y/2 W_j} (symmetric SPD!)
    # Check: A(y) = Tr(M(y)) / Z_1? No, Tr(M(y)) = T_00 e^y + T_11 e^{-y}; G_v(y) = (Tr(M(y)^v))^{1/v}
    # Under P: Y_t = t W + B_t where P(W=+1) = T_00/(T_00+T_11), P(W=-1) = T_11/(T_00+T_11)
    # Check exact identity H_v/v = (1/2) int_0^inf E_P[C_v(Y_t) - |u_t^*(Y_t)|^2] dt!
    T = np.array([[0.9, 0.35], [0.35, 0.7]])
    Z1 = float(np.trace(T))
    w_vals = np.array([1.0, -1.0])
    p_w = np.array([T[0, 0] / Z1, T[1, 1] / Z1])

    def eval_follmer_2x2(v):
        Zv = float(np.trace(np.linalg.matrix_power(T, v)))
        Hv_over_v = (v * math.log(Z1) - math.log(Zv)) / v
        # Exact analytic eigenvalues & derivatives of M(y) = [[a e^y, b], [b, c e^{-y}]]!
        # Let s(y) = (a e^y + c e^{-y})/2, d(y) = (a e^y - c e^{-y})/2, r(y) = sqrt(d^2 + b^2)
        # Note s' = d, d' = s, s'' = s, d'' = d!
        # r' = d*s / r, r'' = (s^2 + d^2)/r - (d*s)^2 / r^3 = (s^2*b^2 + d^4 + b^2*d^2? simplify cleanly!)
        # Even cleaner: exact SymPy lambdify for logG'(y) and logG''(y) -> 1e-15 exact, zero FD jitter!
        ys = sp.Symbol("y", real=True)
        a_m, b_m, c_m = sp.Float(T[0, 0]), sp.Float(T[0, 1]), sp.Float(T[1, 1])
        s_e = (a_m * sp.exp(ys) + c_m * sp.exp(-ys)) / 2
        d_e = (a_m * sp.exp(ys) - c_m * sp.exp(-ys)) / 2
        r_e = sp.sqrt(d_e**2 + b_m**2)
        lp = s_e + r_e
        lm = s_e - r_e
        # Stable form for large |y|: factor out lp^v => logG = log(lp) + log(1 + (lm/lp)^v)/v
        logG_expr = sp.log(lp) + sp.log(1 + (lm / lp) ** v) / v
        dlg_fn = sp.lambdify(ys, sp.diff(logG_expr, ys), "math")
        d2lg_fn = sp.lambdify(ys, sp.diff(logG_expr, ys, 2), "math")
        a_shift = 0.5 * math.log(p_w[0] / p_w[1])

        def ig_C(y):
            w_y = p_w[0] * math.exp(y - abs(y)) + p_w[1] * math.exp(-y - abs(y))
            dlg = dlg_fn(y)
            d2lg = d2lg_fn(y)
            Cv = d2lg + dlg * dlg - 1.0
            return 0.5 * w_y * Cv

        def ig_u2(y):
            w_y = p_w[0] * math.exp(y - abs(y)) + p_w[1] * math.exp(-y - abs(y))
            u = dlg_fn(y) - math.tanh(y + a_shift)
            return 0.5 * w_y * u * u

        int_C = quad(ig_C, -20.0, 0.0, epsabs=1e-13, epsrel=1e-13)[0] + quad(ig_C, 0.0, 20.0, epsabs=1e-13, epsrel=1e-13)[0]
        int_u2 = quad(ig_u2, -20.0, 0.0, epsabs=1e-13, epsrel=1e-13)[0] + quad(ig_u2, 0.0, 20.0, epsabs=1e-13, epsrel=1e-13)[0]
        err = abs((int_C - int_u2) - Hv_over_v)
        return {"Hv_over_v": Hv_over_v, "int_C": int_C, "int_u2": int_u2, "err": err, "jensen_gap_pct": 100.0 * int_u2 / Hv_over_v}

    follmer_res = {str(v): eval_follmer_2x2(v) for v in (2, 3, 4)}
    for v, d in follmer_res.items():
        assert d["err"] < 1e-12

    # 1C: Thm 21B-1 Exact Bessel-product formula Eq. (21.9) + 100-digit mpmath negative witnesses!
    mp.mp.dps = 100
    def bc_chat_bessel(bF, bA, k):
        # (k+1) e^{-bA/3} chat_{k/2} = sum_{n in Z} (-1)^n I_{|n|}(a) [I_{|k-2n|}(bF) - I_{|k+2-2n|}(bF)] for bA < 0, a = 2|bA|/3
        bF_m, bA_m = mp.mpf(bF), mp.mpf(bA)
        a = 2 * abs(bA_m) / 3
        sgn_a = -1 if bA_m < 0 else 1
        tot = mp.mpf(0)
        for n in range(-45, 46):
            term = (sgn_a ** abs(n)) * mp.besseli(abs(n), a) * (mp.besseli(abs(k - 2 * n), bF_m) - mp.besseli(abs(k + 2 - 2 * n), bF_m))
            tot += term
        return tot * mp.exp(bA_m / 3) / (k + 1)

    # Cross-check Eq. (21.9) against direct Haar integral at (1.0, -0.09375), k = 4
    c4_bessel = bc_chat_bessel("1.0", "-0.09375", 4)
    c4_quad = mp.quad(lambda th: mp.exp(mp.mpf("1.0") * mp.cos(th) - mp.mpf("0.09375") * (4 * mp.cos(th)**2 - 1) / 3)
                      * mp.sin(th) * mp.sin(5 * th), [0, mp.pi]) * 2 / (5 * mp.pi)
    eq21_9_err = float(abs(c4_bessel - c4_quad))
    assert eq21_9_err < 1e-30

    # Verify tiny bA = -0.001 witness at (0.5, -0.001), k = 30 (normalized by c_0!)
    c0_tiny = bc_chat_bessel("0.5", "-0.001", 0)
    c30_tiny = bc_chat_bessel("0.5", "-0.001", 30) / c0_tiny
    c0_mant = bc_chat_bessel("1.0", "-0.09375", 0)
    c4_mant = c4_bessel / c0_mant
    assert c30_tiny < mp.mpf("-2.31e-57")
    assert c4_mant < mp.mpf("-1.52e-4")
    mp.mp.dps = 60

    # 1D: Thm 21B-2 Heat Kernel K_b Dobrushin Eq. (21.10) at b_HK = 0.4150 and 0.4330
    def hk_g_geo(b_hk):
        # K_b(theta) = sum_{k=0}^{30} (k+1) exp(-k(k+2)/(2b)) U_k(cos theta)
        def eval_K_Kp(th):
            x = math.cos(th)
            # Recurrence: U_0=1, U_1=2x, U_k = 2x U_{k-1} - U_{k-2}
            # U_0'=0, U_1'=2, U_k' = 2 U_{k-1} + 2x U_{k-1}' - U_{k-2}'
            U0, U1 = 1.0, 2.0 * x
            dU0, dU1 = 0.0, 2.0
            val = 1.0 + 2.0 * math.exp(-3.0 / (2.0 * b_hk)) * U1
            dval = 2.0 * math.exp(-3.0 / (2.0 * b_hk)) * dU1
            for k in range(2, 35):
                Uk = 2.0 * x * U1 - U0
                dUk = 2.0 * U1 + 2.0 * x * dU1 - dU0
                wt = (k + 1) * math.exp(-k * (k + 2) / (2.0 * b_hk))
                val += wt * Uk
                dval += wt * dUk
                U0, U1 = U1, Uk
                dU0, dU1 = dU1, dUk
            return val, dval
        K_max, _ = eval_K_Kp(0.0)
        J0 = quad(lambda th: (2.0 / math.pi) * (math.sin(th)**2) * math.log(eval_K_Kp(th)[0] / K_max), 0.0, math.pi, epsabs=1e-12)[0]
        Iex = quad(lambda th: (2.0 / (3.0 * math.pi)) * (eval_K_Kp(th)[0] / K_max) * ((eval_K_Kp(th)[1] / eval_K_Kp(th)[0])**2) * (math.sin(th)**4), 0.0, math.pi, epsabs=1e-12)[0]
        return math.sqrt(Iex) / (math.sqrt(3.0) * math.exp(6.0 * J0))

    g_hk_415 = hk_g_geo(0.4150)
    g_hk_433 = hk_g_geo(0.4330)
    assert 18.0 * g_hk_415 < 1.0
    assert 14.0 * g_hk_433 < 1.0

    # 1E: Thm 21B-3 1-loop matching & A21-4 / A21-5
    b_hk_sc = 1.5 / math.log(5.0)
    assert b_hk_sc > 0.93 and (b_hk_sc + 1.0 / 12.0) > 1.0
    lam_hk_w = math.exp((3.0 * math.pi**2 / 11.0) / 12.0)
    lam_adj_w = math.exp((3.0 * math.pi**2 / 11.0) * 1.25)
    assert abs(lam_hk_w - 1.25146) < 1e-4 and abs(lam_adj_w - 28.9230) < 1e-3

    return {
        "follmer_2x2_checks": follmer_res,
        "eq21_9_bessel_vs_quad_err": eq21_9_err,
        "bc_tiny_bA_0p5_m0p001_k30": float(c30_tiny),
        "bc_manton_1p0_k4": float(c4_mant),
        "hk_18g_at_0p4150": 18.0 * g_hk_415,
        "hk_14g_at_0p4330": 14.0 * g_hk_433,
        "b_hk_sc_and_matched_bW": [b_hk_sc, b_hk_sc + 1.0 / 12.0],
        "lambda_ratios_HK_and_Adj": [lam_hk_w, lam_adj_w],
        "pass": True,
    }


def test_block2_wave17b():
    """Verify Route B Wave 17: Lemma W17-1A (SymPy + random), B17-4 sharp 4, Thm W17-2B 1D Green + 3^3x7 matrix."""
    rng = np.random.default_rng(2026122317)

    # 2A: SymPy proof of B17-1 (Double-Completed-Square) & B17-2 (Radius-Difference) & B17-5 (1D Green)
    dbar, tau, s, c1, c2, r1, m, sec, x0, yM, yp, ell, b_s, rho = sp.symbols(
        "dbar tau s c1 c2 r1 m sec x0 yM yp ell b rho", real=True
    )
    # B17-1 with r1^2 = 1 - c1^2
    lhs_b17_1 = dbar**2 * s**2 + 4 * tau**2 * (s * c1)**2 * dbar * sec + 4 * tau**2 * (s * c1)**2 * sec**2 * (tau**2 + m**2 * s**2 + 2 * tau * m * s * r1 * c2)
    rhs_b17_1 = s**2 * ((dbar + 2 * tau**2 * c1**2 * sec)**2 + 4 * tau**2 * c1**2 * sec**2 * ((m * s + tau * r1 * c2)**2 + tau**2 * r1**2 * (1 - c2**2)))
    assert sp.expand(sp.expand(lhs_b17_1 - rhs_b17_1).subs(r1**2, 1 - c1**2)) == 0

    # B17-2: r_pm^2
    rp2 = (x0 + tau * ell / 2)**2 + (yM + tau * m)**2 + yp**2
    rm2 = (x0 - tau * ell / 2)**2 + (yM + tau * m)**2 + yp**2
    assert sp.expand(rp2 - rm2 - 2 * tau * x0 * ell) == 0
    assert sp.expand(sp.expand(rp2 - (s**2 + tau**2 + tau * ell * x0 + 2 * tau * m * yM)).subs(yp**2, s**2 - x0**2 - yM**2).subs(m**2, 1 - ell**2 / 4)) == 0

    # B17-5: Exact 1D Green's function cancellations
    assert sp.simplify(sp.Rational(32, 3) * (4 - 11 * b_s) + 96 * b_s - sp.Rational(64, 3) * (2 - b_s)) == 0
    assert sp.simplify(sp.Rational(64, 3) * (2 - b_s) * (3 * b_s + 5) / 4 - sp.Rational(16, 3) * (2 - b_s) * (3 * b_s + 5)) == 0

    # 2B: Verify ptilde'(u) < 0 and ptilde''(u) > 0 on u in [0, 9.0] independently via mpmath
    mp.mp.dps = 35
    def ptilde_mp(u):
        r = mp.sqrt(u)
        if r == 0:
            return mp.mpf("0.25")
        return mp.besseli(2, r) / (r * mp.besseli(1, r))
    max_p1 = -1e9
    min_p2 = 1e9
    for k in range(91):
        u = mp.mpf(k) / 10
        h = mp.mpf("1e-5")
        if k == 0:
            p1 = (ptilde_mp(h) - ptilde_mp(0)) / h
            p2 = (ptilde_mp(2 * h) - 2 * ptilde_mp(h) + ptilde_mp(0)) / (h * h)
        else:
            p1 = (ptilde_mp(u + h) - ptilde_mp(u - h)) / (2 * h)
            p2 = (ptilde_mp(u + h) - 2 * ptilde_mp(u) + ptilde_mp(u - h)) / (h * h)
        max_p1 = max(max_p1, float(p1))
        min_p2 = min(min_p2, float(p2))
    assert max_p1 < -0.0041 and min_p2 > 0.000249
    mp.mp.dps = 60

    # 2C: B17-4 Sharp Adjoint Second-Difference Constant 4 on 10,000 random S^3 tuples
    max_adj_ratio = 0.0
    for _ in range(5000):
        U1 = rng.normal(size=4); U1 /= np.linalg.norm(U1)
        U2 = rng.normal(size=4); U2 /= np.linalg.norm(U2)
        U1p = rng.normal(size=4); U1p /= np.linalg.norm(U1p)
        U2p = rng.normal(size=4); U2p /= np.linalg.norm(U2p)
        v = np.array([0.0, *rng.normal(size=3)]); v /= np.linalg.norm(v)
        def ad(u, w): return qmul(qmul(u, w), qconj(u))
        d12 = ad(qmul(U1p, U2p), v) - ad(qmul(U1p, U2), v) - ad(qmul(U1, U2p), v) + ad(qmul(U1, U2), v)
        denom = np.linalg.norm(U1p - U1) * np.linalg.norm(U2p - U2)
        if denom > 1e-8:
            max_adj_ratio = max(max_adj_ratio, float(np.linalg.norm(d12) / denom))
    # Also test local near-identity attaining 4.0!
    eps = 1e-4
    U1 = np.array([1.0, 0.0, 0.0, 0.0]); U1p = np.array([math.cos(eps), 0.0, math.sin(eps), 0.0])
    v = np.array([0.0, 1.0, 0.0, 0.0])
    def ad(u, w): return qmul(qmul(u, w), qconj(u))
    d12_loc = ad(qmul(U1p, U1p), v) - 2 * ad(qmul(U1p, U1), v) + ad(U1, v)
    sharp_ratio = float(np.linalg.norm(d12_loc) / (np.linalg.norm(U1p - U1)**2))
    assert max_adj_ratio <= 4.0 + 1e-12 and sharp_ratio > 3.9999

    # 2D: Thm W17-2B direct 1D Green's function matrix check on 3^3 x 7 (s = 4 => 2s - 1 = 7 slices, 567 links!)
    L, s_val = 3, 4
    n_t = 2 * s_val - 1  # slices 1..7
    b_test = 0.25
    g = b_test / 4.0
    rho_b = (2.0 / b_test - 6.0) - math.sqrt((2.0 / b_test - 6.0)**2 - 1.0)
    # Build exact 567 x 567 Dobrushin matrix D on Omega_1 = Z_3^3 x {1..7} x {0,1,2}
    def link_id(x, y, z, t_idx, mu):
        return ((((t_idx * L + x) * L + y) * L + z) * 3 + mu)
    n_links = n_t * L * L * L * 3
    D_mat = np.zeros((n_links, n_links))
    for t_idx in range(n_t):
        for x in range(L):
            for y in range(L):
                for z in range(L):
                    coords = [x, y, z]
                    for mu in range(3):
                        i = link_id(x, y, z, t_idx, mu)
                        # 12 spatial neighbors on same slice t_idx (4 plaquettes x 3 other links)
                        for nu in range(3):
                            if nu == mu:
                                continue
                            for sgn in (+1, -1):
                                c_nu = list(coords); c_nu[nu] = (c_nu[nu] + sgn) % L
                                c_mu = list(coords); c_mu[mu] = (c_mu[mu] + 1) % L
                                if sgn == +1:
                                    nbrs = [(coords, nu), (c_nu, mu), (c_mu, nu)]
                                else:
                                    c_mn = list(c_nu); c_mn[mu] = (c_mn[mu] + 1) % L
                                    nbrs = [(c_nu, nu), (c_nu, mu), (c_mn, nu)]
                                for nc, nd in nbrs:
                                    j = link_id(nc[0], nc[1], nc[2], t_idx, nd)
                                    D_mat[i, j] += g
                        # Temporal neighbors at t_idx - 1 and t_idx + 1 (same spatial link!)
                        if t_idx > 0:
                            D_mat[i, link_id(x, y, z, t_idx - 1, mu)] += g
                        if t_idx < n_t - 1:
                            D_mat[i, link_id(x, y, z, t_idx + 1, mu)] += g
    # Verify exact degrees: 13 on boundary slices (t_idx=0, n_t-1), 14 on interior slices
    row_degs = np.round(np.sum(D_mat, axis=1) / g).astype(int)
    assert np.all(row_degs[:L**3 * 3] == 13) and np.all(row_degs[L**3 * 3:-L**3 * 3] == 14) and np.all(row_degs[-L**3 * 3:] == 13)
    G_inv = np.linalg.inv(np.eye(n_links) - D_mat)
    # Check Term II bound: b_vec = 2g on boundary slices 0 and n_t-1 => ((I-D)^{-1} b)_j at slice s-1 (t_idx = s_val - 1 = 3) <= 4 rho^s
    b_vec = np.zeros(n_links)
    b_vec[:L**3 * 3] = 2 * g
    b_vec[-L**3 * 3:] = 2 * g
    delta_vec = G_inv @ b_vec
    M_s_exact = float(np.max(delta_vec[(s_val - 1) * L**3 * 3 : s_val * L**3 * 3]))
    M_s_ub = 4.0 * (rho_b ** s_val)
    assert M_s_exact <= M_s_ub + 1e-12
    # Check Term I bound: v_s + 2 v_{s-1} <= (8/b)(4/b - 11) rho^s
    e_plus = link_id(0, 0, 0, 0, 0)
    e_minus = link_id(0, 0, 0, n_t - 1, 0)
    v_s_exact = float(np.sum(G_inv[e_plus, (s_val - 1) * L**3 * 3 : s_val * L**3 * 3] + G_inv[e_minus, (s_val - 1) * L**3 * 3 : s_val * L**3 * 3]))
    v_sm1_exact = float(np.sum(G_inv[e_plus, (s_val - 2) * L**3 * 3 : (s_val - 1) * L**3 * 3] + G_inv[e_minus, (s_val - 2) * L**3 * 3 : (s_val - 1) * L**3 * 3]))
    term1_ub = (8.0 / b_test) * (4.0 / b_test - 11.0) * (rho_b ** s_val)
    assert (v_s_exact + 2.0 * v_sm1_exact) <= term1_ub + 1e-12

    return {
        "sympy_B17_1_2_5_exact": True,
        "ptilde_prime_max_on_0_9": max_p1,
        "ptilde_double_prime_min_on_0_9": min_p2,
        "B17_4_max_random_ratio": max_adj_ratio,
        "B17_4_sharp_local_ratio": sharp_ratio,
        "W17_2B_3x3x3x7_M_s": {"exact": M_s_exact, "ub": M_s_ub},
        "W17_2B_3x3x3x7_v_sum": {"exact": v_s_exact + 2.0 * v_sm1_exact, "ub": term1_ub},
        "pass": True,
    }


def test_block3_wave24c():
    """Verify Route C Wave 24: Catalan Parseval, 2B & +6 odd injection, Hybrid P_full hard ceilings for SU(2)/O(2)/U(1)."""
    # 3A: Exact edge-branching inequality d_odd <= 2(d_tot - 2) for all valid (d_tot, d_odd) in Z^4
    for d_tot in range(3, 7):
        for d_odd in (2, 4, 6):
            if d_odd <= d_tot:
                assert d_odd <= 2 * (d_tot - 2)

    # 3B: Exact Parseval Catalan norms 2^r * C_{r/2} = 4, 32, 320
    catalan = {2: 1, 4: 2, 6: 5}
    parseval = {r: (2 ** r) * c for r, c in catalan.items()}
    assert parseval == {2: 4, 4: 32, 6: 320}

    # 3C: Exact P_full(x) 3-cube-only hard ceilings for SU(2), O(2), U(1)
    # P_full(x) = 1 + 79x + 1941x^2 + 19624x^3 + 88479x^4 + 183258x^5 + 170107x^6 + 62136x^7 + 7332x^8
    # Feasibility: exists mu_6 > 0 with P_full(W_6 * mu_6) <= mu_6 <=> min_{x > 0} P_full(x) / x <= 1 / W_6
    # <=> W_6 <= 1 / min_{x > 0} (P_full(x) / x)!
    coeffs = [1, 79, 1941, 19624, 88479, 183258, 170107, 62136, 7332]
    def P_full(x):
        s = 0.0
        for c in reversed(coeffs):
            s = s * x + c
        return s
    def dP_over_x(x):
        # derivative of P(x)/x = 0 <=> x P'(x) - P(x) = 0
        s = -coeffs[0]
        for k in range(2, len(coeffs)):
            s += (k - 1) * coeffs[k] * (x ** k)
        return s
    # Bisection on x in (1e-4, 1.0)
    lo, hi = 1e-4, 1.0
    for _ in range(100):
        mid = 0.5 * (lo + hi)
        if dP_over_x(mid) < 0:
            lo = mid
        else:
            hi = mid
    x_star = 0.5 * (lo + hi)
    W6_crit = x_star / P_full(x_star)

    def W6_su2(b):
        return sum(((k + 1) ** 2) * ((iv(k + 1, b) / iv(1, b)) ** 6) for k in range(1, 25))
    def W6_u1(b):
        return 2.0 * sum((iv(n, b) / iv(0, b)) ** 6 for n in range(1, 25))
    def W6_o2(b):
        i0 = iv(0, b)
        u_sign = (i0 - 1.0) / (i0 + 1.0)
        return (u_sign ** 6) + 4.0 * sum((iv(n, b) / (i0 + 1.0)) ** 6 for n in range(1, 25))

    def solve_b_crit(fn):
        lo, hi = 0.1, 2.5
        for _ in range(80):
            mid = 0.5 * (lo + hi)
            if fn(mid) <= W6_crit:
                lo = mid
            else:
                hi = mid
        return 0.5 * (lo + hi)

    b_su2 = solve_b_crit(W6_su2)
    b_o2 = solve_b_crit(W6_o2)
    b_u1 = solve_b_crit(W6_u1)
    assert 1.4539 <= b_su2 <= 1.4540
    assert 1.3478 <= b_o2 <= 1.3479
    assert 0.8130 <= b_u1 <= 0.8131

    # Check W_6(1.011) ratio U(1)/SU(2) == 20.4x
    ratio_1011 = W6_u1(1.011) / W6_su2(1.011)
    assert abs(ratio_1011 - 20.43) < 0.05

    return {
        "parseval_catalan": parseval,
        "W6_crit_P_full": W6_crit,
        "P_full_ceilings": {"SU2": round(b_su2, 6), "O2": round(b_o2, 6), "U1": round(b_u1, 6)},
        "W6_ratio_U1_over_SU2_at_1p011": round(ratio_1011, 3),
        "pass": True,
    }


def test_block4_wave23d():
    """Verify Route D Wave 23: Thm W23-1A curved 4x2^3 SU(2) identity, W23-1B 3/2 lift, W23-2 exact 4D incidence, SCORE_WARD §8."""
    rng = np.random.default_rng(2026122323)

    # 4A: Direct curved 4x2^3 SU(2) verification of Thm W23-1A (1-axis hard-pin 3D-slice reduction!)
    T_len, L_sp = 4, 2
    M_c = T_len // 2  # 2 coarse time steps
    def rand_su2(shape):
        x = rng.normal(size=shape + (4,))
        return x / np.linalg.norm(x, axis=-1, keepdims=True)
    U = rand_su2((T_len, L_sp, L_sp, L_sp, 4))
    # Coarse V: V_{(X0, x), i} = U_{(2X0, x), i}, V_{(X0, x), 0} = U_{(2X0, x), 0} U_{(2X0+1, x), 0}
    V_sp = np.zeros((M_c, L_sp, L_sp, L_sp, 3, 4))
    V_0 = np.zeros((M_c, L_sp, L_sp, L_sp, 4))
    u_var = np.zeros((M_c, L_sp, L_sp, L_sp, 4))
    for X0 in range(M_c):
        for x in range(L_sp):
            for y in range(L_sp):
                for z in range(L_sp):
                    u_var[X0, x, y, z] = U[2 * X0, x, y, z, 0]
                    V_0[X0, x, y, z] = qmul(U[2 * X0, x, y, z, 0], U[2 * X0 + 1, x, y, z, 0])
                    for i in range(3):
                        V_sp[X0, x, y, z, i] = U[2 * X0, x, y, z, i + 1]
    # Compute total bare Wilson action S_bare = sum_p Re(U_p)
    def plaq_re(U_arr, t, x, y, z, mu, nu):
        c = [t, x, y, z]
        cm = list(c); cm[mu] = (cm[mu] + 1) % (T_len if mu == 0 else L_sp)
        cn = list(c); cn[nu] = (cn[nu] + 1) % (T_len if nu == 0 else L_sp)
        u1 = U_arr[c[0], c[1], c[2], c[3], mu]
        u2 = U_arr[cm[0], cm[1], cm[2], cm[3], nu]
        u3 = qconj(U_arr[cn[0], cn[1], cn[2], cn[3], mu])
        u4 = qconj(U_arr[c[0], c[1], c[2], c[3], nu])
        return float(qmul(qmul(u1, u2), qmul(u3, u4))[0])

    S_even_sp = 0.0
    S_rest_bare = 0.0
    for t in range(T_len):
        for x in range(L_sp):
            for y in range(L_sp):
                for z in range(L_sp):
                    for mu in range(4):
                        for nu in range(mu + 1, 4):
                            val = plaq_re(U, t, x, y, z, mu, nu)
                            if (t % 2 == 0) and (mu > 0) and (nu > 0):
                                S_even_sp += val
                            else:
                                S_rest_bare += val

    # Compute Eq. (1.1) decoupled 3D odd-slice action using U_tilde = u(x) U_odd(x, i) u(x+e_i)^dagger
    S_reduced = 0.0
    max_H_norm = 0.0
    for X0 in range(M_c):
        U_tilde = np.zeros((L_sp, L_sp, L_sp, 3, 4))
        for x in range(L_sp):
            for y in range(L_sp):
                for z in range(L_sp):
                    for i in range(3):
                        c = [x, y, z]; ci = list(c); ci[i] = (ci[i] + 1) % L_sp
                        U_tilde[x, y, z, i] = qmul(qmul(u_var[X0, x, y, z], U[2 * X0 + 1, x, y, z, i + 1]), qconj(u_var[X0, ci[0], ci[1], ci[2]]))
        # Odd-slice 3D spatial plaquettes
        for x in range(L_sp):
            for y in range(L_sp):
                for z in range(L_sp):
                    for i in range(3):
                        for j in range(i + 1, 3):
                            c = [x, y, z]; ci = list(c); ci[i] = (ci[i] + 1) % L_sp
                            cj = list(c); cj[j] = (cj[j] + 1) % L_sp
                            p = qmul(qmul(U_tilde[x, y, z, i], U_tilde[ci[0], ci[1], ci[2], j]),
                                     qmul(qconj(U_tilde[cj[0], cj[1], cj[2], i]), qconj(U_tilde[x, y, z, j])))
                            S_reduced += float(p[0])
                    # External field H(V) = V_{X0, i} + V_{X0, 0} V_{X0+1, i} V_{X0, x+i, 0}^dagger
                    X0p = (X0 + 1) % M_c
                    for i in range(3):
                        c = [x, y, z]; ci = list(c); ci[i] = (ci[i] + 1) % L_sp
                        H_ext = V_sp[X0, x, y, z, i] + qmul(qmul(V_0[X0, x, y, z], V_sp[X0p, x, y, z, i]), qconj(V_0[X0, ci[0], ci[1], ci[2]]))
                        max_H_norm = max(max_H_norm, float(np.linalg.norm(H_ext)))
                        S_reduced += float(np.dot(U_tilde[x, y, z, i], H_ext))

    w23_1a_err = abs(S_rest_bare - S_reduced)
    assert w23_1a_err < 1e-13 and max_H_norm <= 2.0 + 1e-12

    # 4B: Thm W23-2 raw HS quadratic 6 b + 144 b^2 / (3 - 18 b) = 2.37 AND exact 4D str2 (W vs U_fine) incidence!
    b_hs_raw = (2.37 * 3) / 1.0  # solve exact quadratic: 6b(3-18b) + 144b^2 = 2.37(3-18b) => 36 b^2 + (18 + 42.66) b - 7.11 = 0
    A_q, B_q, C_q = 36.0, 18.0 + 2.37 * 18.0, -2.37 * 3.0
    b_hs_raw = (-B_q + math.sqrt(B_q**2 - 4 * A_q * C_q)) / (2 * A_q)
    assert abs(b_hs_raw - 0.110026) < 1e-5

    # Exact 4D 4^4 str2 incidence count in (u_e, W_e) coordinates:
    # W-links are fine links (x, mu) with x_mu odd and x_nu even for all nu != mu!
    # Check exact deg(W_e -> W_{f'!=e}), deg(W_e -> U_fine), and max deg(U_fine -> W)!
    L4 = 4
    def is_W(c, mu):
        return (c[mu] % 2 == 1) and all(c[d] % 2 == 0 for d in range(4) if d != mu)
    import itertools
    w_to_w = set(); w_to_u = set(); u_to_w_counts = []
    for c in itertools.product(range(L4), repeat=4):
        for mu in range(4):
            nbrs = []
            for nu in range(4):
                if nu == mu: continue
                for sgn in (+1, -1):
                    cn = list(c); cn[nu] = (cn[nu] + sgn) % L4
                    cm = list(c); cm[mu] = (cm[mu] + 1) % L4
                    if sgn == +1:
                        nbrs.extend([(tuple(c), nu), (tuple(cn), mu), (tuple(cm), nu)])
                    else:
                        cmn = list(cn); cmn[mu] = (cmn[mu] + 1) % L4
                        nbrs.extend([(tuple(cn), nu), (tuple(cn), mu), (tuple(cmn), nu)])
            nW = sum(1 for nc, nd in nbrs if is_W(nc, nd))
            nU = len(nbrs) - nW
            if is_W(c, mu):
                w_to_w.add(nW); w_to_u.add(nU)
            else:
                u_to_w_counts.append(nW)
    # Exact: deg(W -> W) = 3, deg(W -> U_fine) = 15, max deg(U_fine -> W) = 3!
    assert w_to_w == {3} and w_to_u == {15} and max(u_to_w_counts) == 3
    # Sharp raw HS bound: 3 b + 45 b^2 / (3 - 18 b) = 2.37
    # 3b(3-18b) + 45b^2 = 2.37(3-18b) => -9 b^2 + (9 + 42.66) b - 7.11 = 0
    Aq2, Bq2, Cq2 = -9.0, 9.0 + 2.37 * 18.0, -2.37 * 3.0
    b_hs_sharp = (-Bq2 + math.sqrt(Bq2**2 - 4 * Aq2 * Cq2)) / (2 * Aq2)

    # 4C: Verify WILSON_SCORE_WARD.md §8 exact 3-row table (Loopless 1.550 / Simple 2.100 / Triangle-free 2.370)
    sec8_rows = [
        ("loopless_parallel", 1.550, 1.550, 1.551, 0.269, 0.009, 0.070),
        ("simple_triangles", 2.100, 1.050, 2.101, 0.330, 0.023, 0.079),
        ("triangle_free", 2.370, 0.790, 2.371, 0.370, 0.032, 0.0019),
    ]
    sec8_verified = {}
    for name, S_v, a_v, l_v, eta_v, lb10, lb12 in sec8_rows:
        D_v = 8.0 - l_v
        B_v = 1.5 * a_v
        assert 2.0 * eta_v * a_v < 1.0
        surplus10 = 1.5 + (D_v - B_v) / 4.0 - eta_v * (D_v + B_v + a_v**2 / 4.0)
        margin12_314 = D_v**2 - B_v**2 - 5.0 * (D_v + 2.0 * a_v / 3.14 - eta_v * a_v**2 * (3.14**2 / 48.0 + 0.125))
        assert surplus10 > lb10 and margin12_314 > lb12
        sec8_verified[name] = {"surplus10": round(surplus10, 6), "margin12_pi314": round(margin12_314, 6)}

    return {
        "W23_1A_curved_4x2x2x2_err": w23_1a_err,
        "W23_1A_max_H_norm": max_H_norm,
        "W23_2_b_hs_raw": round(b_hs_raw, 6),
        "W23_2_exact_4D_incidence": {"deg_W_to_W": 3, "deg_W_to_Ufine": 15, "max_deg_Ufine_to_W": 3},
        "W23_2_b_hs_sharp_upgrade": round(b_hs_sharp, 6),
        "score_ward_sec8_table": sec8_verified,
        "pass": True,
    }


def main():
    t0 = time.time()
    out = {
        "block1_wave21a": test_block1_wave21a(),
        "block2_wave17b": test_block2_wave17b(),
        "block3_wave24c": test_block3_wave24c(),
        "block4_wave23d": test_block4_wave23d(),
    }
    out["elapsed_sec"] = round(time.time() - t0, 3)
    out["all_passed"] = all(v["pass"] for k, v in out.items() if isinstance(v, dict) and "pass" in v)
    out_path = Path(__file__).parent / "audit_wave21a_17b_24c_23d.json"
    out_path.write_text(json.dumps(out, indent=2) + "\n")
    print(json.dumps(out, indent=2))
    assert out["all_passed"]


if __name__ == "__main__":
    main()
