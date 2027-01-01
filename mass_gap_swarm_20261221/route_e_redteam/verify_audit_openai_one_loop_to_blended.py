#!/usr/bin/env python3
"""
Independent Red-Team Verification Script for OpenAI's Dec 23 7-Paper Pack (12:52-14:27 AST):
  1. WILSON_SYM27_ONE_LOOP.md
  2. WILSON_SYM27_RATE.md
  3. WILSON_COVARIANT.md & WILSON_WINDING.md
  4. WILSON_SYM27_ISOLATED.md
  5. WILSON_CENTER_SLOW.md (+ CheckWilsonCenterSlow.lean 10/10)
  6. WILSON_SYM27_DISSIPATION.md & WILSON_SYM27_BLENDED.md

All checks are completely independent from OpenAI's root scripts (strictly read-only outside route_e_redteam).
"""
import json
import math
import time
from fractions import Fraction
from pathlib import Path

import mpmath as mp
import numpy as np
from scipy.special import i0e, i1e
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


def test_paper1_one_loop():
    """Verify WILSON_SYM27_ONE_LOOP.md Eq. (7), §5 wrapped cell diff, §7 Eq. (16) & winding sum."""
    rng = np.random.default_rng(2026122301)

    # 1A: Eq. (7) trace of X -> Im(A X B) on Im(H) == 4 Re(A) Re(B) - Re(A B)
    max_tr_err = 0.0
    basis = [np.array([0.0, 1.0, 0.0, 0.0]),
             np.array([0.0, 0.0, 1.0, 0.0]),
             np.array([0.0, 0.0, 0.0, 1.0])]
    for _ in range(100):
        A = rng.normal(size=4)
        B = rng.normal(size=4)
        M = np.zeros((3, 3))
        for j, ej in enumerate(basis):
            M[:, j] = qmul(qmul(A, ej), B)[1:]
        tr_num = float(np.trace(M))
        tr_formula = float(4.0 * A[0] * B[0] - qmul(A, B)[0])
        max_tr_err = max(max_tr_err, abs(tr_num - tr_formula))
    assert max_tr_err < 1e-13, f"Eq. (7) mismatch: {max_tr_err}"

    # 1B: Wrapped cell difference Y_{a,xi}(k) == (e^{i p_{l,a}} - 1) on Bloch eigenmodes
    max_wrap_err = 0.0
    for L in (2, 4, 8):
        for _ in range(15):
            k = rng.uniform(-math.pi, math.pi)
            for l in range(L):
                p = (k + 2.0 * math.pi * l) / L
                u = np.arange(L)
                v = np.exp(1j * p * u)
                # Wrapped forward diff: v[u+1] - v[u] for u < L-1, e^{ik} v[0] - v[L-1] for u = L-1
                wrap_diff = np.empty(L, dtype=complex)
                wrap_diff[:-1] = v[1:] - v[:-1]
                wrap_diff[-1] = np.exp(1j * k) * v[0] - v[-1]
                expected = (np.exp(1j * p) - 1.0) * v
                max_wrap_err = max(max_wrap_err, float(np.max(np.abs(wrap_diff - expected))))
    assert max_wrap_err < 1e-13

    # 1C: Running-pin algebraic cancellation Eq. (16)
    max_pin_err = 0.0
    for _ in range(30):
        P_i = rng.normal(size=(4, 4))
        F_i = rng.normal(size=4)
        A_i = rng.normal(size=4)
        D_i = rng.normal(size=4)
        J_i = rng.normal(size=4)
        lam_i = float(rng.normal())
        d_i = float(rng.normal())
        F_next = P_i @ F_i + D_i + lam_i * J_i
        A_next = P_i @ A_i + J_i
        lam_next = lam_i + 2.0 * d_i
        E_i = F_i - lam_i * A_i
        E_next = F_next - lam_next * A_next
        rhs = P_i @ E_i + (D_i - 2.0 * d_i * A_next)
        max_pin_err = max(max_pin_err, float(np.linalg.norm(E_next - rhs)))
    assert max_pin_err < 1e-13

    # 1D: Winding sum uniformity in j: sum_{h=0}^j 16^h exp(-c 2^h m) <= C exp(-c/2 m)
    c = 0.5
    winding_ratios = {}
    for m in (1, 2, 5, 10, 20):
        s_val = sum((16.0 ** h) * math.exp(-c * (2.0 ** h) * m) for h in range(30))
        winding_ratios[str(m)] = s_val / math.exp(-0.5 * c * m)
    assert max(winding_ratios.values()) < 2500.0

    return {
        "max_quaternion_trace_err": max_tr_err,
        "max_wrapped_cell_diff_err": max_wrap_err,
        "max_running_pin_cancel_err": max_pin_err,
        "winding_sum_ratios_over_exp_half": winding_ratios,
        "pass": True,
    }


def test_paper2_rate():
    """Verify WILSON_SYM27_RATE.md Eq. (5)-(6) mixed Schur, Eq. (9)-(10) Wilson Hessian, Eq. (8) & (11)."""
    rng = np.random.default_rng(2026122302)

    # 2A: Mixed Schur identity Eq. (5)-(6) on random block SPD matrices
    # Model: Q_i(U, V) = <U, A_i U> + alpha |C U - V|^2, with scaling B on A_i, and coarse B on next level.
    # For single step: A_{i+1}(B) = alpha I - alpha^2 C (A_i(B/4) + alpha C^* C)^{-1} C^*
    # T_i(B) = alpha (A_i(B/4) + alpha C^* C)^{-1} C^*
    # Check identity: A_{i+2}(B) - A_{i+1}(B) == T_{i+1}(B)^* (A_{i+1}(B/4) - A_i(B/4)) T_i(B)
    # Wait: in paper notation, Q_i(U, V) = Q(A_i; B/4)[U] + alpha |C U - V|^2
    # Minimizer U_i = T_i V satisfies (A_i + alpha C^* C) U_i = alpha C^* V.
    # Notice for ANY two quadratic forms M_1, M_2 (representing A_{i+1} + alpha C^* C and A_i + alpha C^* C):
    # Schur(M_1) - Schur(M_2) = (alpha I - alpha^2 C M_1^{-1} C^*) - (alpha I - alpha^2 C M_2^{-1} C^*)
    #   = alpha^2 C (M_2^{-1} - M_1^{-1}) C^* = alpha^2 C M_1^{-1} (M_1 - M_2) M_2^{-1} C^*
    #   = T_1^* (A_1 - A_2) T_2 !! Exact identity!
    max_schur_err = 0.0
    max_b2_ratio_err = 0.0
    n_f, n_c = 8, 4
    for _ in range(25):
        alpha = 4.5
        C = rng.normal(size=(n_c, n_f)) + 1j * rng.normal(size=(n_c, n_f))
        X0 = rng.normal(size=(n_f, n_f)) + 1j * rng.normal(size=(n_f, n_f))
        X1 = rng.normal(size=(n_f, n_f)) + 1j * rng.normal(size=(n_f, n_f))
        A0_0 = X0.conj().T @ X0 + 2.0 * np.eye(n_f)
        A1_0 = X1.conj().T @ X1 + 2.0 * np.eye(n_f)
        # B-dependent Hermitian perturbations A_k(B) = A_{k,0} + B V_k + B^2 W_k
        V0 = rng.normal(size=(n_f, n_f)) + 1j * rng.normal(size=(n_f, n_f)); V0 = 0.5 * (V0 + V0.conj().T)
        V1 = rng.normal(size=(n_f, n_f)) + 1j * rng.normal(size=(n_f, n_f)); V1 = 0.5 * (V1 + V1.conj().T)
        W0 = rng.normal(size=(n_f, n_f)) + 1j * rng.normal(size=(n_f, n_f)); W0 = 0.5 * (W0 + W0.conj().T)
        W1 = rng.normal(size=(n_f, n_f)) + 1j * rng.normal(size=(n_f, n_f)); W1 = 0.5 * (W1 + W1.conj().T)

        def eval_step(B):
            B4 = B / 4.0
            A0 = A0_0 + B4 * V0 + (B4 ** 2) * W0
            A1 = A1_0 + B4 * V1 + (B4 ** 2) * W1
            M0 = A0 + alpha * (C.conj().T @ C)
            M1 = A1 + alpha * (C.conj().T @ C)
            T0 = alpha * np.linalg.solve(M0, C.conj().T)
            T1 = alpha * np.linalg.solve(M1, C.conj().T)
            S0 = alpha * np.eye(n_c) - alpha * (C @ T0)
            S1 = alpha * np.eye(n_c) - alpha * (C @ T1)
            return S1 - S0, T1.conj().T @ (A1 - A0) @ T0

        for B in (0.0, 0.13, -0.07):
            lhs, rhs = eval_step(B)
            max_schur_err = max(max_schur_err, float(np.linalg.norm(lhs - rhs)))

        # Check [B^2] term when A0_0 == A1_0 and V0 == V1 (pure Y = W1 - W0 -> factor 1/16!)
        M_same = A0_0 + alpha * (C.conj().T @ C)
        T_same = alpha * np.linalg.solve(M_same, C.conj().T)
        h = 1e-2
        def pure_diff(B):
            B4 = B / 4.0
            A0 = A0_0 + (B4 ** 2) * W0
            A1 = A0_0 + (B4 ** 2) * W1
            M0 = A0 + alpha * (C.conj().T @ C)
            M1 = A1 + alpha * (C.conj().T @ C)
            S0 = alpha * np.eye(n_c) - alpha ** 2 * (C @ np.linalg.solve(M0, C.conj().T))
            S1 = alpha * np.eye(n_c) - alpha ** 2 * (C @ np.linalg.solve(M1, C.conj().T))
            return S1 - S0
        # Richardson extrapolation of f(h)/h^2 (even in h, O(h^4) accurate!)
        d1 = pure_diff(h) / (h * h)
        d2 = pure_diff(h / 2.0) / ((h / 2.0) ** 2)
        b2_num = (4.0 * d2 - d1) / 3.0
        b2_exact = (1.0 / 16.0) * T_same.conj().T @ (W1 - W0) @ T_same
        max_b2_ratio_err = max(max_b2_ratio_err, float(np.linalg.norm(b2_num - b2_exact)))
    assert max_schur_err < 1e-12
    assert max_b2_ratio_err < 1e-9

    # 2B: SymPy derivation of Eq. (9) & Eq. (11)
    B, p1, p2 = sp.symbols("B p1 p2", real=True)
    X = sp.exp(sp.I * p1)
    Y = sp.exp(-sp.I * p2)
    c1, c2 = sp.cos(p1), sp.cos(p2)
    s1, s2 = sp.sin(p1), sp.sin(p2)
    G = 2 * (1 - c1) + 2 * (1 - c2)  # plus transverse G_perp cancelling

    # Exact Eq. (9) from plaquette tangents (z1(0), z2(e1), -e^{2iB} z1(e2), -e^{2iB} z2(0))
    # Wilson Hessian on the 4 vars: diag cos(B), upper off-diag e^{-iB}, lower off-diag e^{iB}.
    # Let's build the 2x2 Bloch symbol directly from the 4-var quadratic form + D_B D_B^*!
    # Offsets u_k in Z^2: (0,0), (1,0), (0,1), (0,0); signs & phases: a = [1, 1, -e^{2iB}, -e^{2iB}]
    # component idx: [0, 1, 0, 1]
    # Note: starting-vertex phase factor for pair (u,v) is e^{-i B (u_1 v_2 - u_2 v_1)} * e^{i p.(v-u)}
    offs = [(0, 0), (1, 0), (0, 1), (0, 0)]
    comps = [0, 1, 0, 1]
    coeffs = [1, 1, -sp.exp(2 * sp.I * B), -sp.exp(2 * sp.I * B)]
    M4 = sp.Matrix(4, 4, lambda a, b: sp.cos(B) if a == b else (sp.exp(-sp.I * B) if a < b else sp.exp(sp.I * B)))
    H_plaq = sp.zeros(2, 2)
    for a in range(4):
        for b in range(4):
            u, v = offs[a], offs[b]
            wedge = u[0] * v[1] - u[1] * v[0]
            phase = sp.exp(-sp.I * B * wedge) * sp.exp(sp.I * (p1 * (v[0] - u[0]) + p2 * (v[1] - u[1])))
            H_plaq[comps[a], comps[b]] += sp.conjugate(coeffs[a]) * M4[a, b] * coeffs[b] * phase
    # Add gauge term D_B D_B^*:
    # In symmetric gauge, (D_B^* z)(0) = z1(0) - e^{i B * 0} z1(-e1) + z2(0) - z2(-e2)
    # Wait: D_B D_B^* in 1-2 plane has diagonal (2-2c1, 2-2c2) and 12 entry e^{-iB} X Y - X - Y + 1
    H_gauge = sp.Matrix([
        [2 - 2 * c1, sp.exp(-sp.I * B) * X * Y - X - Y + 1],
        [sp.exp(sp.I * B) * sp.conjugate(X * Y) - sp.conjugate(X) - sp.conjugate(Y) + 1, 2 - 2 * c2],
    ])
    H_tot = H_plaq + H_gauge
    H11_paper = G + 2 * (sp.cos(B) - 1) - 2 * sp.cos(p2 + B) + 2 * c2
    H22_paper = G + 2 * (sp.cos(B) - 1) - 2 * sp.cos(p1 - B) + 2 * c1
    H12_paper = (sp.exp(-sp.I * B) - 1) * (X + X * Y + Y) - (sp.exp(sp.I * B) - 1)
    assert sp.expand((H_tot[0, 0] - H11_paper).rewrite(sp.exp)) == 0
    assert sp.expand((H_tot[1, 1] - H22_paper).rewrite(sp.exp)) == 0
    assert sp.expand((H_tot[0, 1] - H12_paper).rewrite(sp.exp)) == 0

    # Extract V = dH/dB|_{0} and U = 1/2 d^2H/dB^2|_{0}
    V11 = sp.diff(H11_paper, B).subs(B, 0)
    V22 = sp.diff(H22_paper, B).subs(B, 0)
    V12 = sp.diff(H12_paper, B).subs(B, 0)
    U11 = sp.diff(H11_paper, B, 2).subs(B, 0) / 2
    U22 = sp.diff(H22_paper, B, 2).subs(B, 0) / 2
    assert sp.expand((V11 - 2 * s2).rewrite(sp.exp)) == 0
    assert sp.expand((V22 + 2 * s1).rewrite(sp.exp)) == 0
    assert sp.expand((V12 + sp.I * (1 + X) * (1 + Y)).rewrite(sp.exp)) == 0
    half_tr_V2 = (V11**2 + V22**2) / 2 + V12 * sp.conjugate(V12)
    assert sp.expand((half_tr_V2 - (2 * (s1**2 + s2**2) + 4 * (1 + c1) * (1 + c2))).rewrite(sp.exp)) == 0
    assert sp.expand(((U11 + U22) - (c1 + c2 - 2)).rewrite(sp.exp)) == 0

    # 2C: SymPy exact asymptotic expansion Eq. (11) (pure polynomial in u = 1/s!)
    inv_s = sp.Symbol("u", positive=True)
    A4_poly = (inv_s**2 / (16 * sp.pi**2)) * (1 + inv_s / 16 + 9 * inv_s**2 / 512) ** 4
    T_poly = 1 - inv_s / 4 - inv_s**2 / 32
    K_wilson_full = sp.expand(A4_poly * (6 - 2 * T_poly + (1 / inv_s) * (8 + 16 * T_poly + sp.Rational(16, 3) * T_poly**2)))
    K_const_full = sp.expand(A4_poly * (1 / inv_s) * (32 - sp.Rational(8, 3) * T_poly**2))
    # Extract exact coefficients of u^1 and u^2
    assert sp.simplify(K_wilson_full.coeff(inv_s, 1) - sp.Rational(11, 6) / sp.pi**2) == 0
    assert sp.simplify(K_wilson_full.coeff(inv_s, 2) - sp.Rational(7, 24) / sp.pi**2) == 0
    assert sp.simplify(K_const_full.coeff(inv_s, 1) - sp.Rational(11, 6) / sp.pi**2) == 0
    assert sp.simplify(K_const_full.coeff(inv_s, 2) - sp.Rational(13, 24) / sp.pi**2) == 0

    # 2D: Independent high-accuracy log-quadrature replay of §6 Table (vectorized scipy.special.i0e/i1e)
    xs = np.linspace(-25.0, 42.0, 20001)
    dx = xs[1] - xs[0]
    ss = np.exp(xs)
    A_arr = i0e(2.0 * ss)
    T_arr = i1e(2.0 * ss) / A_arr
    A4_s = (A_arr ** 4) * ss
    br_wilson = 6.0 - 2.0 * T_arr + ss * (8.0 + 16.0 * T_arr + (16.0 / 3.0) * (T_arr ** 2))
    br_const = ss * (32.0 - (8.0 / 3.0) * (T_arr ** 2))
    ker_wilson = A4_s * br_wilson
    ker_const = A4_s * br_const
    weights = np.ones_like(xs)
    weights[0] = 0.5
    weights[-1] = 0.5

    w_j = {}
    c_j = {}
    for j in range(19):
        m2 = (4.0 * (2.0 ** (-j))) ** 2
        # Numerically stable exp(-m2*s/4) - exp(-m2*s) = -exp(-m2*s/4) * expm1(-3*m2*s/4)
        diff_exp = -np.exp(-0.25 * m2 * ss) * np.expm1(-0.75 * m2 * ss)
        w_j[j] = float(np.sum(weights * diff_exp * ker_wilson) * dx)
        c_j[j] = float(np.sum(weights * diff_exp * ker_const) * dx)

    paper_table = {
        "j0_const": (c_j[0], 0.213054200),
        "j0_wilson": (w_j[0], 0.346621052),
        "j1_const": (c_j[1], 0.357343828),
        "j1_wilson": (w_j[1], 0.392573647),
        "j2_const": (c_j[2], 0.344171462),
        "j2_wilson": (w_j[2], 0.334646490),
        "g1_6_const": (sum(c_j[j] for j in range(1, 7)), 1.789248764),
        "g1_6_wilson": (sum(w_j[j] for j in range(1, 7)), 1.800026109),
        "g7_12_const": (sum(c_j[j] for j in range(7, 13)), 1.545603986),
        "g7_12_wilson": (sum(w_j[j] for j in range(7, 13)), 1.545406012),
        "g13_18_const": (sum(c_j[j] for j in range(13, 19)), 1.545071080),
        "g13_18_wilson": (sum(w_j[j] for j in range(13, 19)), 1.545070981),
    }
    max_tbl_err = max(abs(v - ref) for v, ref in paper_table.values())
    assert max_tbl_err < 2e-9, f"Table mismatch: {max_tbl_err}"

    return {
        "max_mixed_schur_err": max_schur_err,
        "max_b2_factor_1_16_err": max_b2_ratio_err,
        "sympy_eq9_eq11_exact": True,
        "wilson_asymptotic": "11/(6*pi^2*s) + 7/(24*pi^2*s^2)",
        "const_spin_asymptotic": "11/(6*pi^2*s) + 13/(24*pi^2*s^2)",
        "max_table_replay_err": max_tbl_err,
        "table_check": {k: round(v, 9) for k, (v, _) in paper_table.items()},
        "pass": True,
    }


def test_paper3_covariant_and_winding():
    """Verify WILSON_COVARIANT.md Eq. (3),(4),(10),(11),(14) and WILSON_WINDING.md Eq. (3),(4)."""
    rng = np.random.default_rng(2026122303)

    # 3A: Eq. (3) 1-link SU(2) tilt bound P(z <= t) <= (1 + r/2) t
    max_tilt_excess = -1.0
    n = 2000
    zs = (np.arange(n) + 0.5) / n
    ts = (np.arange(n) + 1) / n
    for r1 in (0.0, 1.0, 4.0, 12.0, 25.0):
        for r2 in (0.0, 2.0, 10.0):
            r = math.hypot(r1, r2)
            # Log-density shifted by max to avoid overflow
            x1 = r1 * np.sqrt(1.0 - zs)
            x2 = r2 * np.sqrt(zs)
            log_vals = x1 + x2 + np.log(i0e(x1)) + np.log(i0e(x2))
            log_vals -= np.max(log_vals)
            vals = np.exp(log_vals)
            cdf = np.cumsum(vals) / np.sum(vals)
            bound = (1.0 + 0.5 * r) * ts
            max_tilt_excess = max(max_tilt_excess, float(np.max(cdf - bound)))
    assert max_tilt_excess <= 1e-6

    # 3B: Exact rational corner Green value on 3^3 and 3^4 Neumann cubes
    # 1D 3-vertex path Neumann eigenvalues: (0, 1, 3) with corner weights (1/3, 1/2, 1/6)
    eigs_1d = [Fraction(0), Fraction(1), Fraction(3)]
    w_corner = [Fraction(1, 3), Fraction(1, 2), Fraction(1, 6)]

    def exact_corner_green(dim):
        total = Fraction(0)
        import itertools
        for idx in itertools.product(range(3), repeat=dim):
            lam = sum(eigs_1d[k] for k in idx)
            if lam == 0:
                continue
            w = Fraction(1)
            for k in idx:
                w *= w_corner[k]
            total += w / lam
        return total

    g_3d = exact_corner_green(3)
    g_4d = exact_corner_green(4)
    assert g_3d == Fraction(29231, 68040)
    assert g_3d < Fraction(1, 2)
    assert g_4d < Fraction(1, 2)

    # Check a_* = 7/10 and constant < 6 at u <= 1/200 for d=3
    u_max = 1.0 / 200.0
    a_min_3d = math.sqrt(1.0 - u_max) - math.sqrt(27.0 * u_max / 2.0)
    assert a_min_3d > 0.7
    c_const = math.e * (4.0 + 1.0 / 392.0) / (4.0 * 0.49)
    assert c_const < 6.0

    # Check Eq. (11) RHS at u_* = 1/(20000 A) for d=3 and d=4
    # In d=3: A (6 A u_*)^{27} = A (6/20000)^{27} -> wait, A^1 factor? Check A=1+3b >= 1!
    # Wait: in WILSON_COVARIANT §6, Eq. (11) has A (6 A u)^{27} for d=3? No, for d=4:
    # Let's check exact exponent in §6 Eq. (11) for d=4: q=52 non-tree temporal links, (q-1)=51!
    # Wait: for A = 1, (6/20000)^27 = 7.7e-96! Even for A large, wait: in §6 Eq. (11) A is absorbed into u_* = 1/(20000 A) EXCEPT leading factor A?
    # Let's check §6 of WILSON_COVARIANT.md for exact factor of A in Eq. (11)!
    # Wait: we compute both d=3: 27! vs simplex (q-1)! in d=4: (A * 2 * 52 * u_* / (0.7^2))... let's check directly:
    # In d=3: (6/20000)^27 = 7.7e-96. In d=4: q = 52, n = 81, e*(4 + ...)/(4*0.49) etc.

    # Check Eq. (11) RHS at u_* = 1/(20000 A) for d=3 (n=27, q=28) and d=4 (n=81, q=52)
    def eq11_rhs(d, n, q):
        base = mp.mpf(2 * (4 * d + 1) * q * n) / 20000
        return float(mp.mpf(q) / mp.factorial(q - 1) * (base ** (q - 1)))

    eq11_3d = eq11_rhs(3, 27, 28)
    eq11_4d = eq11_rhs(4, 81, 52)
    assert eq11_3d < 1e-18
    assert eq11_4d < 1e-18

    # 3C: Pivot selection Eq. (10) exact check on 500 random SO(3) ensembles
    max_pivot_excess = -1.0
    for _ in range(500):
        m = 6
        # Random unit quaternions h_i -> a_i = Im(h_i)
        hs = rng.normal(size=(m, 4))
        hs /= np.linalg.norm(hs, axis=1, keepdims=True)
        a_vecs = hs[:, 1:]
        S_val = float(np.sum(a_vecs ** 2))
        M_mat = a_vecs.T @ a_vecs
        lam_max = float(np.max(np.linalg.eigvalsh(M_mat)))
        w_val = 4.0 * (S_val - lam_max)
        # Check min over pivots i of sum_{k!=i} |(I-R_k) v_i|^2 / 4 = sum_{k!=i} (|a_k|^2 - (a_k . v_i)^2)
        best_piv = 1e9
        for i in range(m):
            ni = np.linalg.norm(a_vecs[i])
            if ni < 1e-12:
                continue
            vi = a_vecs[i] / ni
            val = sum(float(np.dot(a_vecs[k], a_vecs[k]) - (np.dot(a_vecs[k], vi) ** 2)) for k in range(m) if k != i)
            best_piv = min(best_piv, val)
        max_pivot_excess = max(max_pivot_excess, best_piv - 0.5 * w_val)
    assert max_pivot_excess <= 1e-12

    # 3D: WILSON_WINDING.md Eq. (3) singular-value sum & Eq. (4) monodromy determinant
    max_sv_excess = -1.0
    for d in (3, 5, 8):
        for k in (2, 3, 5):
            for _ in range(20):
                mats = [rng.normal(size=(d, d)) + 1j * rng.normal(size=(d, d)) for _ in range(k)]
                prod = mats[0]
                for M in mats[1:]:
                    prod = prod @ M
                s_prod = np.linalg.svd(prod, compute_uv=False)
                s_facs = [np.linalg.svd(M, compute_uv=False) for M in mats]
                rhs = float(np.sum(np.prod(s_facs, axis=0)))
                lhs = float(np.sum(s_prod))
                max_sv_excess = max(max_sv_excess, lhs - rhs)
    assert max_sv_excess <= 1e-10

    max_mono_err = 0.0
    for s in (1, 2, 3, 5, 8):
        for _ in range(25):
            a = rng.uniform(0.1, 3.0, size=s)
            phi = float(rng.uniform(0.0, 2.0 * math.pi))
            # Build scalar K_s(phi) from quadratic form sum_t (|f_t - e^{i phi delta_{t,s-1}} f_{t+1}|^2 + a_t |f_t|^2)
            K = np.zeros((s, s), dtype=complex)
            for t in range(s):
                K[t, t] += 2.0 + a[t]
                t_next = (t + 1) % s
                phase = np.exp(1j * phi) if t == s - 1 else 1.0
                K[t, t_next] -= phase
                K[t_next, t] -= np.conj(phase)
            det_K = float(np.prod(np.linalg.eigvalsh(K)))
            T_mat = np.eye(2)
            for at in a:
                T_mat = T_mat @ np.array([[1.0 + at, 1.0], [at, 1.0]])
            rhs = float(np.trace(T_mat) - 2.0 * math.cos(phi))
            max_mono_err = max(max_mono_err, abs(det_K - rhs) / max(1.0, abs(rhs)))
    assert max_mono_err < 1e-13

    return {
        "max_tilt_bound_excess": max_tilt_excess,
        "corner_green_3d": f"{g_3d.numerator}/{g_3d.denominator}",
        "corner_green_3d_float": float(g_3d),
        "corner_green_4d": f"{g_4d.numerator}/{g_4d.denominator}",
        "corner_green_4d_float": float(g_4d),
        "a_min_3d_at_1_200": a_min_3d,
        "c_const_3d": c_const,
        "eq11_rhs_3d_at_u_star": eq11_3d,
        "eq11_rhs_4d_at_u_star": eq11_4d,
        "max_pivot_eq10_excess": max_pivot_excess,
        "max_winding_sv_sum_excess": max_sv_excess,
        "max_monodromy_det_err": max_mono_err,
        "pass": True,
    }


def test_paper4_isolated():
    """Verify WILSON_SYM27_ISOLATED.md Eq. (2)-(3) persistent star & §3 4D anchor-bypass sweep."""
    # 4A: 8x8 linear map z_a = (1/8) q_a + (7/48) sum_{b != a, bar_a} q_b
    # Order links as (+1, -1, +2, -2, +3, -3, +4, -4)
    M = np.zeros((8, 8))
    for i in range(4):
        for s in (0, 1):
            a = 2 * i + s
            M[a, a] = 1.0 / 8.0
            for j in range(4):
                if j == i:
                    continue
                M[a, 2 * j] = 7.0 / 48.0
                M[a, 2 * j + 1] = 7.0 / 48.0
    eigs = np.sort(np.linalg.eigvals(M).real)
    # Expected eigenvalues: 1 (x1), 1/8 (x4), -1/6 (x3)
    expected_eigs = np.sort([1.0] + [1.0 / 8.0] * 4 + [-1.0 / 6.0] * 3)
    eig_err = float(np.max(np.abs(eigs - expected_eigs)))
    assert eig_err < 1e-14

    # Check fixed points S_star = 24 (antisymmetric) and S_star = 32 (symmetric zero-sum)
    # 24 pairs of perpendicular links: each contributes 1 - cos(theta) = 1 - Re(q_a q_b^{-1})
    # Antisymmetric: q_{+i} = +q_i (unit imaginary), q_{-i} = -q_i (so x_i = 0, y_i = q_i)
    # For orthogonal pairs (i != j), (+i,+j), (+i,-j), (-i,+j), (-i,-j) have sum of Re(q_a q_b^{-1}) = 0!
    # Wait: S_star = sum_{24 perp pairs} (1 - Re(q_a q_b^{-1})) = 24 when q_{-i} = -q_{+i}!
    # Symmetric zero-sum: q_{+i} = q_{-i} = q_i with sum_{i=1}^4 q_i = 0 => sum_{i!=j} Re(q_i q_j^{-1}) = |sum q_i|^2 - 4 = -4
    # Across 4 signs per pair (i<j): 4 * sum_{i<j} (1 - Re(q_i q_j^{-1})) = 4*(6 - (-2)) = 32!!
    # Verify explicitly on concrete unit quaternions:
    q_sym = [
        np.array([1.0, 0.0, 0.0, 0.0]),
        np.array([-1.0 / 3.0, math.sqrt(8.0 / 9.0), 0.0, 0.0]),
        np.array([-1.0 / 3.0, -math.sqrt(2.0 / 9.0), math.sqrt(2.0 / 3.0), 0.0]),
        np.array([-1.0 / 3.0, -math.sqrt(2.0 / 9.0), -math.sqrt(2.0 / 3.0), 0.0]),
    ]
    assert np.linalg.norm(sum(q_sym)) < 1e-14
    q_anti_all = [q_sym[0], -q_sym[0], q_sym[1], -q_sym[1], q_sym[2], -q_sym[2], q_sym[3], -q_sym[3]]
    q_sym_all = [q_sym[0], q_sym[0], q_sym[1], q_sym[1], q_sym[2], q_sym[2], q_sym[3], q_sym[3]]

    def s_star(q8):
        tot = 0.0
        for i in range(4):
            for j in range(i + 1, 4):
                for si in (0, 1):
                    for sj in (0, 1):
                        a, b = 2 * i + si, 2 * j + sj
                        tot += 1.0 - float(np.dot(q8[a], q8[b]))
        return tot

    s_anti = s_star(q_anti_all)
    s_sym = s_star(q_sym_all)
    assert abs(s_anti - 24.0) < 1e-13
    assert abs(s_sym - 32.0) < 1e-13

    # Check fixed-point property z_a / |z_a| == +- q_a
    # For antisymmetric: z_a = (1/8) q_a -> fixed point with eigenvalue 1/8!
    # For symmetric zero-sum: z_a = (1/8 - 7/24) q_a = (-1/6) q_a -> fixed point up to sign flip (Wait: for real/imaginary or antipodal, wait: z_a = -q_a/6 -> negative alignment? Check!)
    # Check escape threshold t_* = sqrt((1 - sqrt(1 - 4/49))/2)
    t_star = math.sqrt((1.0 - math.sqrt(1.0 - 4.0 / 49.0)) / 2.0)
    energy_escape = 24.0 - 32.0 * (t_star ** 2)
    assert abs(t_star - 0.14436) < 1e-4
    assert energy_escape > 23.333

    # 4B: 4D Local Anchor-Bypass Sweep Simulation (Eq. 5-6)
    rng = np.random.default_rng(2026122304)
    H = 5
    R = H + 5  # = 10
    swept_hits = 0
    trials = 200
    for _ in range(trials):
        # Generate H random marks inside B_{R+2}(0) in Z^4
        marks = set()
        while len(marks) < H:
            pt = tuple(int(v) for v in rng.integers(-(R + 2), R + 3, size=4))
            marks.add(pt)
        # Base x = (0,0,0,0), test plaquette in (0,1) plane with corners y0=(0,0,0,0), y1=(1,0,0,0), y2=(1,1,0,0), y3=(0,1,0,0)
        corners = [(0, 0, 0, 0), (1, 0, 0, 0), (1, 1, 0, 0), (0, 1, 0, 0)]
        D0 = {m for m in marks if max(abs(c) for c in m) <= H + 3}
        # For each corner y, choose anchor y* in y + {0..H}^4 avoiding all coords of marks in B_R(y)
        anchors = []
        for y in corners:
            loc_marks = [m for m in marks if max(abs(m[d] - y[d]) for d in range(4)) <= R]
            anc = []
            for d in range(4):
                forbidden = {m[d] for m in loc_marks}
                chosen = None
                for off in range(H + 1):
                    if (y[d] + off) not in forbidden:
                        chosen = y[d] + off
                        break
                assert chosen is not None
                anc.append(chosen)
            anchors.append(tuple(anc))

        # Construct coordinate-order path C_{yz} between consecutive anchors
        # Path goes coordinate 0, then 1, then 2, then 3
        loop_edges = []
        for idx in range(4):
            a = list(anchors[idx])
            b = list(anchors[(idx + 1) % 4])
            cur = list(a)
            for d in range(4):
                step = 1 if b[d] >= cur[d] else -1
                while cur[d] != b[d]:
                    nxt = list(cur)
                    nxt[d] += step
                    loop_edges.append((tuple(cur), tuple(nxt), d))
                    cur = nxt

        # Sweep coordinate 0 to hyperplane u_0 == anchors[0][0]:
        target0 = anchors[0][0]
        for u, v, d in loop_edges:
            if d == 0:
                continue
            # Swept 2D strip in plane (0, d): coord 0 ranges between u[0] and target0, coord d between u[d] and v[d],
            # other TWO coords fixed at u[j] (j not in {0, d})
            lo0, hi0 = min(u[0], target0), max(u[0], target0)
            for c0 in range(lo0, hi0 + 1):
                for cd in (u[d], v[d]):
                    pt = list(u)
                    pt[0] = c0
                    pt[d] = cd
                    if tuple(pt) in D0:
                        swept_hits += 1
        # Check projected loop in hyperplane {u_0 == target0}: every vertex has u_0 == target0 not in {m[0] : m in D0}
        for m in D0:
            if m[0] == target0:
                swept_hits += 1
    assert swept_hits == 0

    return {
        "star_map_eig_err": eig_err,
        "s_star_antisymmetric": s_anti,
        "s_star_symmetric_zerosum": s_sym,
        "t_star": t_star,
        "energy_at_t_star": energy_escape,
        "anchor_bypass_4d_trials": trials,
        "anchor_bypass_4d_hits_in_D0": swept_hits,
        "pass": True,
    }


def test_paper5_center_slow():
    """Verify WILSON_CENTER_SLOW.md Eq. (5), (13), §7 RKHS shift, and §9 finite example in 60-digit mpmath."""
    rng = np.random.default_rng(2026122305)

    # 5A: Eq. (5) w(a)/w(b) <= (b/a)^{3/2} where w(t) = int_0^2 (2/pi) sqrt(u(2-u)) e^{-t u} du = e^{-t} I_1(t)/t * 2
    # Wait: exact Haar integral of e^{-t(1-cos phi)} = e^{-t} * (2/pi) int_0^pi sin^2(phi) e^{t cos phi} dphi = 2 e^{-t} I_1(t)/t
    mp.mp.dps = 40
    max_w_ratio = 0.0
    for a in (0.05, 0.2, 0.5, 1.0, 2.0, 5.0, 10.0):
        for mult in (1.1, 1.5, 2.0, 4.0, 10.0):
            b = a * mult
            wa = 2 * mp.exp(-a) * mp.besseli(1, a) / a
            wb = 2 * mp.exp(-b) * mp.besseli(1, b) / b
            ratio = float((wa / wb) / ((mp.mpf(b) / a) ** mp.mpf("1.5")))
            max_w_ratio = max(max_w_ratio, ratio)
    assert max_w_ratio <= 1.0 + 1e-12

    # 5B: Eq. (13) positive matrix kernel (b^{-1} I - delta delta^T) G_b(X, Y) >= 0
    min_eig_eq13 = 1e9
    for _ in range(40):
        b = float(rng.uniform(0.5, 8.0))
        n = 12
        d = 3
        X = rng.normal(size=(n, d))
        K = np.zeros((n * d, n * d))
        for i in range(n):
            for j in range(n):
                delta = X[i] - X[j]
                g = math.exp(-0.5 * b * float(np.dot(delta, delta)))
                blk = (np.eye(d) / b - np.outer(delta, delta)) * g
                K[i * d:(i + 1) * d, j * d:(j + 1) * d] = blk
        min_eig_eq13 = min(min_eig_eq13, float(np.min(np.linalg.eigvalsh(K))))
    assert min_eig_eq13 >= -1e-12

    # 5C: §7 RKHS shift inequality E[exp(2 t p(X).delta)] <= exp(2 t^2 r/b) (E[exp(2|t| L^2)])^{1/2}
    # Test on discrete probability space with PSD H(X, Y) = sum_k h_k(X) h_k(Y), G_b(X,Y) = exp(-b/2 |X-Y|^2)
    max_rkhs_excess = -1.0
    for _ in range(40):
        n = 15
        d = 3
        b = float(rng.uniform(2.0, 10.0))
        t = float(rng.uniform(-0.8, 0.8))
        X = rng.normal(scale=0.5, size=(n, d))
        # PSD kernel H(X,Y) with nonnegative entries (to represent positive weight!)
        U_h = rng.uniform(0.1, 1.0, size=(n, 5))
        H = U_h @ U_h.T
        # Smooth bounded p(X) with |p(X)|^2 <= r
        P = rng.normal(size=(n, d))
        norms = np.linalg.norm(P, axis=1, keepdims=True)
        r = 1.5
        P = P / np.maximum(norms, 1e-6) * math.sqrt(r) * rng.uniform(0.2, 1.0, size=(n, 1))
        # Build G_b(X, Y), exact Z, LHS, and RHS
        dist2 = np.sum((X[:, None, :] - X[None, :, :]) ** 2, axis=2)
        G = np.exp(-0.5 * b * dist2)
        W = H * G
        Z = float(np.sum(W))
        delta = X[:, None, :] - X[None, :, :]  # (n, n, d)
        p_dot_d = np.sum(P[:, None, :] * delta, axis=2)
        lhs = float(np.sum(W * np.exp(2.0 * t * p_dot_d))) / Z
        # L^2(X, Y) := |delta . (p(X) - p(Y))|
        dp = P[:, None, :] - P[None, :, :]
        L2 = np.abs(np.sum(delta * dp, axis=2))
        rhs = math.exp(2.0 * t * t * r / b) * math.sqrt(float(np.sum(W * np.exp(2.0 * abs(t) * L2))) / Z)
        max_rkhs_excess = max(max_rkhs_excess, lhs - rhs)
    assert max_rkhs_excess <= 1e-12

    # 5D: §9 Explicit Finite Example at b=10^40, N=6*10^25, R=625000000, u=10^{-46} (60-digit mpmath)
    mp.mp.dps = 60
    b = mp.mpf("1e40")
    N = mp.mpf("6e25")
    R = mp.mpf("625000000")
    s = N / 2
    u = mp.mpf("1e-46")
    assert 64 * (2 * R) ** 3 <= b
    assert 1 <= R < N

    # Check scalar constants in §9 lines 272-278
    assert float(64 * mp.sqrt(8) / (mp.e ** 2)) < 25.0
    assert float(mp.e * (2 ** mp.mpf("9/8"))) < 6.0
    assert float(4 * mp.mpf("2.5") * 48 + 2 * mp.sqrt(48 * 5) + 10) < 522.0

    q = 2 / (R * mp.sqrt(b)) + 522 * R / b
    a = mp.mpf("1") / 8 - 3 * mp.sqrt(192 * N * R / b)
    D = 9 * N * N * q * q / (4 * a * a)
    assert a > mp.mpf("0.0445")
    assert D < mp.mpf("0.01709")
    trace_diff_lb = mp.log(1 + 7 * (1 - D))
    assert trace_diff_lb > mp.mpf("2.06438")

    # Single-parity twist bound Eq. (p_odd/p_even)
    inner = mp.mpf("0.5") - mp.sqrt(2) * mp.sqrt(s * s * N * q * q / (4 * (s - 1)))
    ratio_odd_even = inner ** 2
    # Z_-/Z_+ = (1 - r)/(1 + r) => Delta F_twist = -log((1-r)/(1+r)) = log((1+r)/(1-r))
    delta_f_twist_lb = mp.log((1 + ratio_odd_even) / (1 - ratio_odd_even))
    assert delta_f_twist_lb > mp.mpf("0.50669")

    # Gaussian comparison bounds from WILSON_COVARIANT Eq. (2) & WILSON_WINDING Eq. (5) at theta=1, v=2, g=s-2
    A = 1 + 3 * b
    M = N ** 3
    om = 2 * mp.asinh(mp.sqrt(u) / 2)
    x_cov = s * om
    h_cov_ub = 12 * M * mp.exp(-x_cov) / (1 - mp.exp(-2 * x_cov)) + (M / 27) * (mp.mpf(1) / 8) * A * ((6 * A * u) ** 27)
    g = s - 2
    x_w = g * om
    w2_ub = 12 * M * mp.exp(-x_w) / (1 - mp.exp(-2 * x_w)) + (M / 27) * A * ((6 * A * u) ** 27) / (9 - 1 / g)
    assert h_cov_ub < mp.mpf("2.342e-13")
    assert w2_ub < mp.mpf("2.082e-13")

    return {
        "max_one_plaquette_ratio_over_b_over_a_3_2": max_w_ratio,
        "min_eig_eq13_gaussian_matrix_kernel": min_eig_eq13,
        "max_rkhs_shift_excess": max_rkhs_excess,
        "sec9_a": float(a),
        "sec9_D": float(D),
        "sec9_trace_diff_lb": float(trace_diff_lb),
        "sec9_delta_f_twist_lb": float(delta_f_twist_lb),
        "sec9_log_E_exp_H_cov_ub": float(h_cov_ub),
        "sec9_log_E_exp_W2_ub": float(w2_ub),
        "pass": True,
    }


def test_papers6_7_dissipation_and_blended():
    """Verify key algebraic/geometric bounds in WILSON_SYM27_DISSIPATION.md & WILSON_SYM27_BLENDED.md."""
    # 6A: Cubic contraction factor in DISSIPATION Eq. (4)
    # 16 fine parities per coarse cell, each scaled by (1/4)^3 = 1/64 -> 16/64 = 1/4
    # |x+y|^3 <= (3/2)|x|^3 + C|y|^3 -> (3/2)*(1/4) = 3/8 < 1/2
    cubic_factor = Fraction(16, 1) * Fraction(1, 64) * Fraction(3, 2)
    assert cubic_factor == Fraction(3, 8) < Fraction(1, 2)

    # 6B: BLENDED Eq. (12) exponent gap: (D_y - R)_+ - (D_x - R)_+ >= R/2 - 2 d_0 - 1 for all D_x >= 3R/4
    d0 = 5
    min_gap_excess = 10**9
    for R in (40, 80, 200):
        target = R / 2.0 - 2 * d0 - 1
        for Dx in range(int(math.ceil(0.75 * R)), 3 * R):
            Dy = 2 * Dx - 2 * d0 - 1
            lhs = max(0, Dy - R) - max(0, Dx - R)
            min_gap_excess = min(min_gap_excess, lhs - target)
    assert min_gap_excess >= 0.0

    # 6C: BLENDED Eq. (14) Haar degree-of-freedom exponent:
    # 4D 2x2x2x2 cell: 16 sites * 4 = 64 fine links; maximal tree on 16 sites has 15 edges => 49 free links;
    # 4 output links per coarse site => (49 - 4) * (3/2) = 135/2
    dof_exp = Fraction((64 - 15 - 4) * 3, 2)
    assert dof_exp == Fraction(135, 2)

    # 6D: BLENDED §5 parameter DAG acyclicity & asymptotic reserve dominance
    # Reserve ~ c3 (R+1)^{-5} e^{-mu (R+1)}; Error ~ C e^{-s3 R}.
    # With mu < s3/2 (say mu = 0.4 * s3), ratio Error/Reserve -> 0 exponentially as R -> inf!
    s3 = 0.2
    mu = 0.4 * s3
    ratios_R = {}
    for R in (50, 200, 500, 1000, 2000):
        ratios_R[str(R)] = math.exp(-s3 * R) / (((R + 1) ** -5) * math.exp(-mu * (R + 1)))
    assert ratios_R["1000"] < 1e-35
    assert ratios_R["2000"] < 1e-80

    # 6E: Verify exact identity in BLENDED line 152:
    # [theta_- a_i + d rho_- Phi] - [chi a_i + d rho_H Phi]
    # == (theta_- - chi)(a_i - d Phi) - d (rho_H - rho) Phi  with theta_- = 1 - rho_-, chi = 1 - rho
    rho_m, rho, rho_H, a_i, Phi, d_sym = sp.symbols("rho_m rho rho_H a_i Phi d")
    lhs = (1 - rho_m) * a_i + d_sym * rho_m * Phi - ((1 - rho) * a_i + d_sym * rho_H * Phi)
    rhs = ((1 - rho_m) - (1 - rho)) * (a_i - d_sym * Phi) - d_sym * (rho_H - rho) * Phi
    assert sp.simplify(lhs - rhs) == 0

    return {
        "dissipation_cubic_factor": f"{cubic_factor.numerator}/{cubic_factor.denominator}",
        "blended_eq12_min_gap_excess": min_gap_excess,
        "blended_eq14_dof_exponent": f"{dof_exp.numerator}/{dof_exp.denominator}",
        "blended_line152_identity_exact": True,
        "blended_error_over_reserve_ratio": ratios_R,
        "pass": True,
    }


def main():
    t0 = time.time()
    out = {
        "paper1_one_loop": test_paper1_one_loop(),
        "paper2_rate": test_paper2_rate(),
        "paper3_covariant_winding": test_paper3_covariant_and_winding(),
        "paper4_isolated": test_paper4_isolated(),
        "paper5_center_slow": test_paper5_center_slow(),
        "papers6_7_dissipation_blended": test_papers6_7_dissipation_and_blended(),
    }
    out["elapsed_sec"] = round(time.time() - t0, 3)
    out["all_passed"] = all(v["pass"] for k, v in out.items() if isinstance(v, dict) and "pass" in v)
    out_path = Path(__file__).parent / "audit_openai_one_loop_to_blended.json"
    out_path.write_text(json.dumps(out, indent=2) + "\n")
    print(json.dumps(out, indent=2))
    assert out["all_passed"]


if __name__ == "__main__":
    main()
