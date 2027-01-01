#!/usr/bin/env python3
"""
Red-Team Adversarial Verification Script for Agent 2 Wave 9 Report
(route_b_affinity/WAVE9_JOINT_BLOCK_AND_4D_BRIDGE.md).

Audits:
  1. Theorem W9-1A: Exact Geodesic W_1 = 8/(9*pi) (SymPy + mpmath + 2D LP)
  2. Theorem W9-1B & Cor W9-1C: 4-Ball Weighted Steklov (sigma_1 >= 1), Chordal c_ch = 1/4
     (SymPy + high-res FEM Sturm-Liouville non-crossing + 2D mixed-angle Kantorovich LP
      + 10,000-sample SU(2) staple Lip=1 check + 160-bit Arb certification of Cor W9-1C)
  3. Theorem W9-2A: Direct 2x2 SU(2) matrix finite-difference temporal bond spectrum &
     non-abelian Polyakov covariant trace-to-slice bound (incl. T=2,3,5,8,16 and alpha != b)
  4. Theorem W9-2B: Ruthless adversarial stress-test of Weighted Hardy-Dirichlet:
     - Test 4A: Large R_max up to 512 (checking soft-pinning excess over C_Hardy = 4!)
     - Test 4B: Full nonzero-theta sweep (theta = 1e-5, 1/R, (0.3,0.2,0.1), pi/2, pi, (pi,pi,pi))
     - Test 4C: Exact periodic torus T = 2RL (matching Eq. (2.8) verbatim!)
     - Test 4D: Full 3-component gauge-invariant vector sym9 4D Maxwell test (not scalar proxy!)
     - Test 4E: Varying kappa_0 & kappa_bulk (isolating exact additive soft-pinning shift in C_Hardy)
"""

import json
import math
import os
import time
from pathlib import Path

os.environ["VECLIB_MAXIMUM_THREADS"] = "1"
os.environ["OMP_NUM_THREADS"] = "1"
os.environ["OPENBLAS_NUM_THREADS"] = "1"

import mpmath as mp
import numpy as np
import sympy as sp
from flint import arb, ctx as flint_ctx
from scipy.linalg import eigh
from scipy.optimize import linprog
from scipy.sparse import lil_matrix
from scipy.special import iv

flint_ctx.prec = 160
mp.mp.dps = 50


# ==============================================================================
# PART 1: AUDIT OF THEOREM W9-1A (EXACT GEODESIC W_1 = 8/(9*pi))
# ==============================================================================
def audit_thm_w9_1a():
    y, r, x, th, psi = sp.symbols("y r x th psi", positive=True, real=True)
    Phi_expr = (y**2 - 2 * y + 2 - 2 * sp.exp(-y)) / y**3
    ode_res = sp.simplify(y * sp.diff(Phi_expr, y) + (3 + y) * Phi_expr - 1)
    assert ode_res == 0, f"ODE failed: {ode_res}"
    Phi_integral = sp.simplify(sp.integrate(r**2 * sp.exp(-y * (1 - r)), (r, 0, 1)) - Phi_expr)
    assert Phi_integral == 0
    assert sp.limit(Phi_expr, y, 0) == sp.Rational(1, 3)

    # Micro-Lemma 1: (G - H)'(th) = sin^2(th) e^{x cos th} D_x(th)
    g1_sym, a_sym = sp.symbols("g1 a_sym", positive=True, real=True)
    I2_a = sp.integrate(r**2 * sp.exp(a_sym * r), (r, 0, 1))
    I3_a = sp.integrate(r**3 * sp.exp(-a_sym * (1 - r)), (r, 0, 1))
    G_th = sp.sin(th) ** 3 * I2_a.subs(a_sym, x * sp.cos(th))
    dG = sp.diff(G_th, th)
    dH = sp.sin(th) ** 2 * sp.exp(x * sp.cos(th)) * (sp.cos(th) - g1_sym)
    D_x = g1_sym - x * I3_a.subs(a_sym, x * sp.cos(th))
    assert sp.simplify(dG - dH - sp.sin(th) ** 2 * sp.exp(x * sp.cos(th)) * D_x) == 0

    # Micro-Lemma 3: B'(th) and continuity at th = psi
    r_fn = lambda a: (2 * a - sp.sin(2 * a)) / (4 * sp.sin(a))
    assert sp.simplify(sp.diff(r_fn(th), th) - (sp.sin(th) - r_fn(th) * sp.cot(th))) == 0
    B_th = r_fn(th) * sp.sin(th) + sp.cos(psi) * sp.sin(th) ** 2 - r_fn(psi)
    assert sp.simplify(sp.diff(B_th, th) - sp.sin(th) * (sp.sin(th) + 2 * sp.cos(psi) * sp.cos(th))) == 0
    h_le = r_fn(th) / sp.sin(psi) + sp.cos(th) * sp.sin(psi)
    h_pi2 = r_fn(th) + sp.cos(th)
    d_left = sp.simplify(sp.diff(h_le - h_pi2, th).subs(th, psi))
    d_right = sp.simplify((sp.cos(psi) / sp.sin(psi) ** 2) * B_th.subs(th, psi))
    assert sp.simplify(sp.expand_trig(d_left - d_right)) == 0, f"Mismatch: {sp.simplify(sp.expand_trig(d_left - d_right))}"

    # High-precision mpmath checks of Riccati x*g_1(sqrt(15)) < 3 and W_even identity
    x_s15 = mp.sqrt(15)
    u_s15 = x_s15 * mp.besseli(2, x_s15) / mp.besseli(1, x_s15)
    assert u_s15 < 3

    xv, uv = mp.mpf("2.3"), mp.mpf("0.45")
    g1v = mp.besseli(2, xv) / mp.besseli(1, xv)
    thv = mp.acos(uv)
    I_pos = mp.quad(lambda t: (mp.cos(t) - g1v) * mp.exp(xv * mp.cos(t)) * mp.sin(t) ** 2, [0, thv])
    I_neg = mp.quad(lambda t: (mp.cos(t) - g1v) * mp.exp(xv * mp.cos(t)) * mp.sin(t) ** 2, [0, mp.pi - thv])
    W_even_def = mp.mpf("0.5") * (I_pos + I_neg) / (mp.sin(thv) ** 3)
    W_even_new = mp.quad(
        lambda s: (
            mp.cosh(xv * mp.sqrt(1 - (1 - uv**2) * s**2))
            - g1v * mp.sinh(xv * mp.sqrt(1 - (1 - uv**2) * s**2)) / mp.sqrt(1 - (1 - uv**2) * s**2)
        )
        * s**2,
        [0, 1],
    )
    W_even_err = float(abs(W_even_def - W_even_new))
    assert W_even_err < 1e-40

    # Closed-form h(cos th; psi) vs direct quadrature in T in [-1, 1]
    h_err_max = 0.0
    for th_num, psi_num in [(0.3, 0.8), (0.8, 0.3), (1.1, 0.4), (0.2, 1.2)]:
        u_num = mp.cos(th_num)
        h_quad = mp.mpf("0.5") * mp.quad(
            lambda T: mp.sqrt(1 - (mp.cos(psi_num) * u_num + mp.sin(psi_num) * mp.sin(th_num) * T) ** 2),
            [-1, 1],
        )
        r_mp = lambda a: (2 * a - mp.sin(2 * a)) / (4 * mp.sin(a))
        if th_num >= psi_num:
            h_cf = r_mp(psi_num) / mp.sin(th_num) + mp.cos(psi_num) * mp.sin(th_num)
        else:
            h_cf = r_mp(th_num) / mp.sin(psi_num) + mp.cos(th_num) * mp.sin(psi_num)
        h_err_max = max(h_err_max, float(abs(h_quad - h_cf)))
    assert h_err_max < 1e-40

    # Step 5 large-field bound checks
    step5_checks = []
    for xv_f in [math.sqrt(15), 5.0, 10.0, 50.0]:
        g1_f = float(iv(2, xv_f) / iv(1, xv_f))
        g1p_f = 1.0 - 3.0 * g1_f / xv_f - g1_f**2
        assert g1p_f < g1_f / xv_f
        ub1 = math.sqrt(g1_f / (3.0 * xv_f))
        ub2 = 1.0 / math.sqrt(3.0 * (math.sqrt(xv_f**2 + 1.0) + 1.0))
        assert ub1 < ub2 < 8.0 / (9.0 * math.pi)
        step5_checks.append({"x": round(xv_f, 4), "sqrt_g1_over_3x": round(ub1, 6), "alg_ub": round(ub2, 6)})

    return {
        "sympy_ode_exact": True,
        "sympy_GH_prime_exact": True,
        "sympy_B_prime_and_continuity_exact": True,
        "u_sqrt15": round(float(u_s15), 8),
        "u_sqrt15_strictly_lt_3": bool(u_s15 < 3),
        "W_even_identity_err": W_even_err,
        "h_closed_form_err": h_err_max,
        "step5_large_field_checks": step5_checks,
        "exact_8_over_9pi": round(8.0 / (9.0 * math.pi), 10),
    }


# ==============================================================================
# PART 2: AUDIT OF THEOREM W9-1B & COROLLARY W9-1C
# ==============================================================================
def _solve_2d_mixed_kantorovich(x, psi, metric="chordal", n_th=18, n_phi=14):
    # Gauss-Legendre in theta and in t = cos(phi) in [-1, 1] for high accuracy on S^3!
    th_nodes, th_wts = np.polynomial.legendre.leggauss(n_th)
    th_mid = 0.5 * math.pi * (th_nodes + 1.0)
    dth_w = 0.5 * math.pi * th_wts

    t_nodes, t_wts = np.polynomial.legendre.leggauss(n_phi)  # t = cos(phi) in [-1, 1]
    phi_mid = np.arccos(t_nodes)

    TH, PHI = np.meshgrid(th_mid, phi_mid, indexing="ij")
    WTH, WT = np.meshgrid(dth_w, t_wts, indexing="ij")
    th_f = TH.ravel()
    phi_f = PHI.ravel()

    # Exact S^3 measure density in (th, cos phi): sin^2(th) dth d(cos phi)
    w = np.exp(x * np.cos(th_f)) * (np.sin(th_f) ** 2) * WTH.ravel() * WT.ravel()
    w = w / np.sum(w)

    u0 = np.cos(th_f)
    u1 = np.sin(th_f) * np.cos(phi_f)
    rho = np.sin(th_f) * np.sin(phi_f)

    v_dot_u = math.cos(psi) * u0 + math.sin(psi) * u1
    mean_v = float(np.sum(w * v_dot_u))
    signed = w * (v_dot_u - mean_v)

    pos = signed > 0
    neg = signed < 0
    p_mass = signed[pos]
    q_mass = -signed[neg]
    total_mass = float(np.sum(p_mass))
    q_mass = q_mass * (total_mass / float(np.sum(q_mass)))

    dot = np.outer(u0[pos], u0[neg]) + np.outer(u1[pos], u1[neg]) + np.outer(rho[pos], rho[neg])
    dot = np.clip(dot, -1.0, 1.0)
    if metric == "chordal":
        C = np.sqrt(np.maximum(0.0, 2.0 - 2.0 * dot))
    elif metric == "geodesic":
        C = np.arccos(dot)
    else:
        raise ValueError(metric)

    np_, nq = len(p_mass), len(q_mass)
    A_eq = lil_matrix((np_ + nq - 1, np_ * nq))
    for i in range(np_):
        A_eq[i, i * nq : (i + 1) * nq] = 1.0
    for j in range(nq - 1):
        A_eq[np_ + j, j::nq] = 1.0
    b_eq = np.concatenate([p_mass, q_mass[:-1]])

    res = linprog(C.ravel(), A_eq=A_eq.tocsc(), b_eq=b_eq, bounds=(0, None), method="highs")
    assert res.success, f"LP failed: {res.message}"
    return float(res.fun)


def audit_thm_w9_1b_and_1c():
    y, th = sp.symbols("y th", positive=True, real=True)
    w_th = sp.exp(y * sp.cos(th)) * sp.sin(th) ** 2

    def H_y_rad(f):
        return -sp.simplify(sp.diff(w_th * sp.diff(f, th), th) / w_th) - (3 + y * sp.cos(th)) * f

    assert sp.simplify(H_y_rad(sp.Integer(1)) - (-3 - y * sp.cos(th))) == 0
    assert sp.simplify(H_y_rad(sp.cos(th)) - (-y)) == 0
    H_y_U1 = sp.simplify(
        -sp.diff(w_th * sp.diff(sp.sin(th), th), th) / w_th + (2 / sp.sin(th) ** 2 - (3 + y * sp.cos(th))) * sp.sin(th)
    )
    assert H_y_U1 == 0

    # l >= 1 exact factorization (1.11)
    q = sp.Function("q")(th)
    ell = sp.Symbol("ell", integer=True, positive=True)
    f = sp.sin(th) * q
    lhs_density = w_th * (sp.diff(f, th) ** 2 + (ell * (ell + 1) / sp.sin(th) ** 2 - (3 + y * sp.cos(th))) * f**2)
    rhs_density = w_th * sp.sin(th) ** 2 * (sp.diff(q, th) ** 2 + (ell * (ell + 1) - 2) / sp.sin(th) ** 2 * q**2)
    ibp_term = sp.diff(w_th * sp.sin(th) * sp.cos(th) * q**2, th)
    assert sp.simplify(lhs_density - rhs_density - ibp_term) == 0

    # Polar completion-of-the-square algebraic identity
    r_s, x_s, U0 = sp.symbols("r x U0", positive=True, real=True)
    v_fn = sp.Function("v")(r_s)
    polar_lhs = r_s**3 * sp.diff(v_fn, r_s) ** 2 + r_s * (3 + r_s * x_s * U0) * v_fn**2
    polar_rhs = (
        r_s**3 * (sp.diff(v_fn, r_s) - v_fn / r_s) ** 2
        + sp.diff(r_s**2 * sp.exp(r_s * x_s * U0) * v_fn**2, r_s) / sp.exp(r_s * x_s * U0)
    )
    assert sp.simplify(polar_lhs - polar_rhs) == 0

    # Exact Poisson integral on B^4: (1/(|S^3| Z(x))) int_{B^4} e^{x y0} dy == g_1(x)/x
    poisson_err = 0.0
    for xv in [0.1, 0.5, 1.5, 3.0, 7.0]:
        xv_mp = mp.mpf(str(xv))
        vol_ratio = (
            (mp.mpf(4) * mp.pi / 3)
            * mp.quad(lambda t: mp.exp(xv_mp * t) * (1 - t**2) ** mp.mpf("1.5"), [-1, 1])
            / (2 * mp.pi**2 * (2 * mp.besseli(1, xv_mp) / xv_mp))
        )
        exact_g1_over_x = mp.besseli(2, xv_mp) / (xv_mp * mp.besseli(1, xv_mp))
        poisson_err = max(poisson_err, float(abs(vol_ratio - exact_g1_over_x)))
    assert poisson_err < 1e-40

    # Also check U(1) S^1 = dB^2: (1/(2*pi*I_0(x))) int_{B^2} e^{x y0} dy == I_1(x)/(x I_0(x)) <= 1/2
    u1_poisson_err = 0.0
    for xv in [0.2, 1.0, 3.0]:
        xv_mp = mp.mpf(str(xv))
        vol_u1 = (
            2 * mp.quad(lambda t: mp.exp(xv_mp * t) * mp.sqrt(1 - t**2), [-1, 1])
            / (2 * mp.pi * mp.besseli(0, xv_mp))
        )
        ex_u1 = mp.besseli(1, xv_mp) / (xv_mp * mp.besseli(0, xv_mp))
        u1_poisson_err = max(u1_poisson_err, float(abs(vol_u1 - ex_u1)))
    assert u1_poisson_err < 1e-40

    # High-resolution FEM Sturm-Liouville on l = 0 confirming strict non-crossing mu_0 < mu_1 < mu_2
    N_sl = 300
    h = math.pi / N_sl
    th_nodes = np.linspace(0.0, math.pi, N_sl + 1)
    gl_x = np.array([-math.sqrt(3 / 5), 0.0, math.sqrt(3 / 5)])
    gl_w = np.array([5 / 9, 8 / 9, 5 / 9])

    sl_table = []
    for yv in [0.0, 0.5, 1.0, 2.0, 5.0, 10.0, 15.0]:
        A = np.zeros((N_sl + 1, N_sl + 1))
        B = np.zeros((N_sl + 1, N_sl + 1))
        for e in range(N_sl):
            a, b_e = th_nodes[e], th_nodes[e + 1]
            mid = 0.5 * (a + b_e)
            half = 0.5 * h
            pts = mid + half * gl_x
            wts = half * gl_w
            xi = (pts - a) / h
            vals = [1.0 - xi, xi]
            dvals = [-1.0 / h, 1.0 / h]
            wt_fn = np.exp(yv * np.cos(pts)) * (np.sin(pts) ** 2) * wts
            pot = 3.0 + yv * np.cos(pts)
            for i_l in range(2):
                for j_l in range(2):
                    A[e + i_l, e + j_l] += np.sum(wt_fn * (dvals[i_l] * dvals[j_l] - pot * vals[i_l] * vals[j_l]))
                    B[e + i_l, e + j_l] += np.sum(wt_fn * vals[i_l] * vals[j_l])
        eigs = eigh(A, B, eigvals_only=True, subset_by_index=[0, 3])
        mu_m = (-3.0 - math.sqrt(9.0 + 4.0 * yv**2)) / 2.0
        mu_p = (-3.0 + math.sqrt(9.0 + 4.0 * yv**2)) / 2.0
        yg1 = 0.0 if yv == 0.0 else float(yv * iv(2, yv) / iv(1, yv))
        assert abs(eigs[0] - mu_m) < 2e-3
        assert abs(eigs[1] - mu_p) < 2e-3
        assert eigs[2] > mu_p + 1.0
        assert yg1 <= mu_p + 1e-12
        sl_table.append(
            {
                "y": yv,
                "mu_0_fem": round(float(eigs[0]), 6),
                "mu_minus_exact": round(mu_m, 6),
                "mu_1_fem": round(float(eigs[1]), 6),
                "mu_plus_exact": round(mu_p, 6),
                "mu_2_fem": round(float(eigs[2]), 6),
                "gap_mu2_minus_mup": round(float(eigs[2] - mu_p), 6),
                "y_g1": round(yg1, 6),
            }
        )

    # Independent 2D mixed-angle Kantorovich LP (BOTH chordal & geodesic!)
    lp_chordal = []
    lp_geodesic = []
    for xv in [0.0, 0.5, 1.5, 3.0]:
        g1_over_x = 0.25 if xv == 0.0 else float(iv(2, xv) / (xv * iv(1, xv)))
        for deg in [0, 30, 45, 60, 90]:
            psi_r = math.radians(deg)
            val_ch = _solve_2d_mixed_kantorovich(xv, psi_r, metric="chordal", n_th=16, n_phi=12)
            val_geo = _solve_2d_mixed_kantorovich(xv, psi_r, metric="geodesic", n_th=16, n_phi=12)
            assert val_ch <= g1_over_x + 2e-3
            assert val_ch <= 0.25 + 2e-3
            assert val_geo <= 8.0 / (9.0 * math.pi) + 2e-3
            lp_chordal.append(
                {"x": xv, "psi_deg": deg, "S_ch_2d_lp": round(val_ch, 5), "ub_g1_over_x": round(g1_over_x, 5)}
            )
            lp_geodesic.append({"x": xv, "psi_deg": deg, "S_geo_2d_lp": round(val_geo, 5)})

    # 10,000-sample SU(2) quaternion check of chordal bi-invariance & exact staple Lip = 1
    rng = np.random.default_rng(20261222)

    def rand_q(n):
        q = rng.normal(size=(n, 4))
        return q / np.linalg.norm(q, axis=1, keepdims=True)

    def qmul(a, b):
        return np.column_stack(
            [
                a[:, 0] * b[:, 0] - a[:, 1] * b[:, 1] - a[:, 2] * b[:, 2] - a[:, 3] * b[:, 3],
                a[:, 0] * b[:, 1] + a[:, 1] * b[:, 0] + a[:, 2] * b[:, 3] - a[:, 3] * b[:, 2],
                a[:, 0] * b[:, 2] - a[:, 1] * b[:, 3] + a[:, 2] * b[:, 0] + a[:, 3] * b[:, 1],
                a[:, 0] * b[:, 3] + a[:, 1] * b[:, 2] - a[:, 2] * b[:, 1] + a[:, 3] * b[:, 0],
            ]
        )

    N_q = 10000
    U1, U2, U2p, U3, Q, R = [rand_q(N_q) for _ in range(6)]
    d_base = np.linalg.norm(U2 - U2p, axis=1)
    d_biinv = np.linalg.norm(qmul(qmul(Q, U2), R) - qmul(qmul(Q, U2p), R), axis=1)
    biinv_err = float(np.max(np.abs(d_base - d_biinv)))
    S_orig = qmul(qmul(U1, U2), U3)
    S_pert = qmul(qmul(U1, U2p), U3)
    staple_ratio_err = float(np.max(np.abs(np.linalg.norm(S_orig - S_pert, axis=1) / d_base - 1.0)))
    # Triangle inequality
    d12 = np.linalg.norm(U1 - U2, axis=1)
    d23 = np.linalg.norm(U2 - U3, axis=1)
    d13 = np.linalg.norm(U1 - U3, axis=1)
    assert float(np.max(d13 - (d12 + d23))) < 1e-14
    assert biinv_err < 1e-14
    assert staple_ratio_err < 1e-14

    # 160-bit Arb certification of Corollary W9-1C
    def alpha_inf_arb(g_a):
        def I_a(mu):
            return arb(1) / ((arb(1) - g_a * arb(mu)) ** 2 - arb(4) * g_a * g_a).sqrt()

        def J_a(mu):
            return ((arb(1) - g_a * arb(mu)) * I_a(mu) - arb(1)) / (arb(2) * g_a)

        G_self = I_a(4) / arb(6) + I_a(0) / arb(2) + I_a(-2) / arb(3)
        G_perp = I_a(4) / arb(6) - I_a(-2) / arb(6)
        G_z = J_a(4) / arb(6) + J_a(0) / arb(2) + J_a(-2) / arb(3)
        R_perp = (arb(1) - G_perp / G_self) / (arb(1) - arb(6) * g_a)
        R_z = (arb(1) - G_z / G_self) / (arb(1) - arb(6) * g_a)
        return (g_a / arb(7)) * (arb(24) * R_perp + arb(6) * R_z)

    # Certified Arb bracketing of g_inf
    lo_a, hi_a = arb("0.10341870"), arb("0.10341871")
    for _ in range(100):
        mid_a = (lo_a + hi_a) / arb(2)
        if alpha_inf_arb(mid_a) < arb(1):
            lo_a = mid_a
        else:
            hi_a = mid_a
    g_inf_arb = (lo_a + hi_a) / arb(2)
    b_inf_ch_arb = arb(4) * g_inf_arb
    b_inf_geo_arb = g_inf_arb * arb(9) * arb.pi() / arb(8)
    b_B1_ch_arb = (arb(37).sqrt() - arb(5)) / arb(3)
    b_3line_ch_arb = arb(7) / arb(18)
    beta_U1_ch_arb = arb(2) * g_inf_arb
    # Haar ceiling u_1(b) = I_2(b)/I_1(b) == g_inf in mpmath
    g_inf_mp = mp.mpf(g_inf_arb.mid().str(35, radius=False))
    b_haar_mp = mp.findroot(lambda b: mp.besseli(2, b) / mp.besseli(1, b) - g_inf_mp, mp.mpf("0.4166"))
    assert float(b_inf_ch_arb) > 0.41367480 and float(b_inf_ch_arb) < 0.41367482
    assert float(b_inf_ch_arb) > 0.3978

    return {
        "sympy_Hy_and_l_ge_1_and_polar_exact": True,
        "poisson_B4_err": poisson_err,
        "poisson_B2_U1_err": u1_poisson_err,
        "sturm_liouville_noncrossing_table": sl_table,
        "lp_2d_chordal_max_excess_over_g1_over_x": round(
            max(row["S_ch_2d_lp"] - row["ub_g1_over_x"] for row in lp_chordal), 6
        ),
        "lp_2d_chordal_sample": [row for row in lp_chordal if row["x"] in (0.0, 1.5)],
        "lp_2d_geodesic_max": round(max(row["S_geo_2d_lp"] for row in lp_geodesic), 6),
        "su2_biinv_err": biinv_err,
        "su2_staple_lip1_err": staple_ratio_err,
        "arb_160bit_cor_w9_1c": {
            "g_inf": str(g_inf_arb.str(12)),
            "b_3line_7_over_18": str(b_3line_ch_arb.str(12)),
            "b_B1_chordal": str(b_B1_ch_arb.str(12)),
            "b_inf_geo": str(b_inf_geo_arb.str(12)),
            "b_inf_chordal": str(b_inf_ch_arb.str(12)),
            "b_haar_ceiling": mp.nstr(b_haar_mp, 12),
            "tightness_pct": round(100.0 * float(b_inf_ch_arb) / float(b_haar_mp), 4),
            "beta_U1_chordal": str(beta_U1_ch_arb.str(12)),
        },
    }


# ==============================================================================
# PART 3: AUDIT OF THEOREM W9-2A (DIRECT 2x2 SU(2) FD HESSIAN + POLYAKOV)
# ==============================================================================
def audit_thm_w9_2a():
    rng = np.random.default_rng(777)
    sig = [
        np.array([[0, 1], [1, 0]], dtype=complex),
        np.array([[0, -1j], [1j, 0]], dtype=complex),
        np.array([[1, 0], [0, -1]], dtype=complex),
    ]

    def exp_su2_mat(xi):
        # exp(i * (xi . sigma)/2) ? Check norm convention!
        # In SU(2) quaternion convention, U = cos(r) I + i sin(r) (n . sigma) = exp(i * r * (n . sigma))!
        # Wait: let's check scaling of Hessian! For U(xi) = exp(i * (xi . sigma)),
        # 1 - (1/2) Re Tr(exp(-i xi_2 . sig) exp(i xi_1 . sig) W):
        # At W = I: 1 - cos(|xi_1 - xi_2|) = (1/2) |xi_1 - xi_2|^2 -> Hessian is [[I, -I], [-I, I]]!
        # Wait: in (2.2), spec at theta_p = 0 is {0, 0, 0, 2, 2, 2} -> which IS [[I, -I], [-I, I]]!!
        # That confirms exp(i * (xi . sigma)) (half-angle = |xi|, bi-invariant norm |xi|^2 = (1/2) Tr(X^dagger X))!
        r = float(np.linalg.norm(xi))
        if r < 1e-15:
            return np.eye(2, dtype=complex) + 1j * (xi[0] * sig[0] + xi[1] * sig[1] + xi[2] * sig[2])
        n = xi / r
        return math.cos(r) * np.eye(2, dtype=complex) + 1j * math.sin(r) * (
            n[0] * sig[0] + n[1] * sig[1] + n[2] * sig[2]
        )

    # Test 5 random non-abelian temporal plaquettes including BOTH theta_p < pi/2 AND theta_p > pi/2!
    fd_checks = []
    eps = 1e-4
    for idx, amp in enumerate([0.2, 0.5, 0.9, 1.3, 2.0]):
        U1 = exp_su2_mat(amp * rng.normal(size=3))
        U2 = exp_su2_mat(amp * rng.normal(size=3))
        Pv = exp_su2_mat(1.1 * rng.normal(size=3))
        # Temporal plaquette with Polyakov transport P_v on the wrap-around bond:
        # W_p(xi1, xi2) = P_v (exp(i xi2.sig) U2) P_v^\dagger (exp(i xi1.sig) U1)^\dagger
        def action_fn(z):
            e1 = exp_su2_mat(z[:3])
            e2 = exp_su2_mat(z[3:])
            W = Pv @ (e2 @ U2) @ Pv.conj().T @ (e1 @ U1).conj().T
            return float(1.0 - 0.5 * np.real(np.trace(W)))

        # Central 2nd-order finite-difference 6x6 Hessian
        H_fd = np.zeros((6, 6))
        f0 = action_fn(np.zeros(6))
        for i in range(6):
            ei = np.zeros(6)
            ei[i] = eps
            H_fd[i, i] = (action_fn(ei) - 2.0 * f0 + action_fn(-ei)) / (eps**2)
            for j in range(i + 1, 6):
                ej = np.zeros(6)
                ej[j] = eps
                val = (
                    action_fn(ei + ej) - action_fn(ei - ej) - action_fn(-ei + ej) + action_fn(-ei - ej)
                ) / (4.0 * eps**2)
                H_fd[i, j] = H_fd[j, i] = val

        W0 = Pv @ U2 @ Pv.conj().T @ U1.conj().T
        cos_th = float(0.5 * np.real(np.trace(W0)))
        th_p = math.acos(max(-1.0, min(1.0, cos_th)))
        ev_fd = np.sort(eigh(H_fd, eigvals_only=True))
        ev_th = np.sort([cos_th - 1.0, cos_th - 1.0, 0.0, 2.0 * cos_th, cos_th + 1.0, cos_th + 1.0])
        spec_err = float(np.max(np.abs(ev_fd - ev_th)))
        assert spec_err < 1e-7, f"FD spectrum mismatch: {spec_err}"

        # Construct exact orthogonal R_tilde = exp(-th_p [u_hat]_x) @ Ad(P_v) and check operator bound (2.3)
        # Note: W0 = cos_th I + i sin_th (u_hat . sigma)
        u_vec = np.array([float(0.5 * np.imag(np.trace(W0 @ sig[a]))) for a in range(3)])
        u_hat = u_vec / np.linalg.norm(u_vec)
        # Wait: check sign of [u_hat]_x and Ad(P_v) directly!
        Ad_P = np.zeros((3, 3))
        for a in range(3):
            M = Pv @ sig[a] @ Pv.conj().T
            for b_i in range(3):
                Ad_P[b_i, a] = float(0.5 * np.real(np.trace(M @ sig[b_i])))
        K_u = np.array([[0, -u_hat[2], u_hat[1]], [u_hat[2], 0, -u_hat[0]], [-u_hat[1], u_hat[0], 0]])
        # Check which sign of exp(+- th_p K_u) matches H_fd!
        best_min = -1e9
        best_sgn = 0
        for sgn in (+1, -1):
            R_t = (cos_th * np.eye(3) + sgn * math.sin(th_p) * K_u + (1.0 - cos_th) * np.outer(u_hat, u_hat)) @ Ad_P
            D_b = np.block([[np.eye(3), -R_t], [-R_t.T, np.eye(3)]])
            me = float(eigh(H_fd - (cos_th * D_b - (1.0 - cos_th) * np.eye(6)), eigvals_only=True)[0])
            if me > best_min:
                best_min = me
                best_sgn = sgn
        assert best_min > -1e-7, f"Bond operator bound failed: {best_min}"
        fd_checks.append(
            {
                "case": idx,
                "theta_p": round(th_p, 5),
                "cos_theta_p": round(cos_th, 5),
                "fd_spec_err": float(f"{spec_err:.2e}"),
                "op_bound_min_eig": float(f"{best_min:.2e}"),
                "matched_rot_sign": best_sgn,
            }
        )

    # Check Theorem W9-2A Part (3): Covariant Trace-to-Slice across T = 2, 3, 5, 8, 16, alpha != b and alpha = b
    tts_checks = []
    for T_val in [2, 3, 5, 8, 16]:
        dK = 6
        # Random orthogonal U_t in O(6)
        U_list = []
        for _ in range(T_val):
            Q_m, _ = np.linalg.qr(rng.normal(size=(dK, dK)))
            U_list.append(Q_m)
        Delta_cov = np.zeros((T_val * dK, T_val * dK))
        for t in range(T_val):
            tn = (t + 1) % T_val
            Ut = U_list[t]
            Delta_cov[t * dK : (t + 1) * dK, t * dK : (t + 1) * dK] += np.eye(dK)
            Delta_cov[tn * dK : (tn + 1) * dK, tn * dK : (tn + 1) * dK] += np.eye(dK)
            Delta_cov[t * dK : (t + 1) * dK, tn * dK : (tn + 1) * dK] -= Ut.T
            Delta_cov[tn * dK : (tn + 1) * dK, t * dK : (t + 1) * dK] -= Ut
        for alpha_v, b_v, m_v, s_v in [(1.0, 1.0, 0.3, 0.5), (0.85, 1.0, 0.25, 0.25), (1.2, 1.0, 0.4, 0.75)]:
            H_op = alpha_v * Delta_cov + (m_v**2) * np.eye(T_val * dK)
            H_inv = np.linalg.inv(H_op)
            w0 = rng.normal(size=dK)
            w0 /= np.linalg.norm(w0)
            psi_vec = np.zeros(T_val * dK)
            psi_vec[:dK] = (1.0 - s_v) * w0
            psi_vec[dK : 2 * dK] = s_v * (U_list[0] @ w0)
            lhs_25 = float(psi_vec @ H_inv @ psi_vec + s_v * (1.0 - s_v) / b_v)
            th_h = 2.0 * math.asinh(m_v / (2.0 * math.sqrt(alpha_v)))
            rhs_25 = (1.0 + s_v * (1.0 - s_v) * (m_v**2) / alpha_v) / (
                m_v * math.sqrt(m_v**2 + 4.0 * alpha_v)
            ) / math.tanh(0.5 * T_val * th_h) + s_v * (1.0 - s_v) * (1.0 / b_v - 1.0 / alpha_v)
            assert lhs_25 <= rhs_25 + 1e-12, f"Eq (2.5) failed: {lhs_25} > {rhs_25}"
            tts_checks.append(
                {
                    "T": T_val,
                    "alpha": alpha_v,
                    "s": s_v,
                    "lhs": round(lhs_25, 6),
                    "rhs": round(rhs_25, 6),
                    "slack": round(rhs_25 - lhs_25, 6),
                }
            )

    return {
        "direct_2x2_su2_fd_bond_checks": fd_checks,
        "trace_to_slice_checks_count": len(tts_checks),
        "trace_to_slice_all_passed": True,
        "trace_to_slice_sample": tts_checks[:6],
    }


# ==============================================================================
# PART 4: RUTHLESS ADVERSARIAL STRESS-TEST OF THEOREM W9-2B (HARDY-DIRICHLET)
# ==============================================================================
def _sym1d_long(p, k):
    v = np.ones_like(p)
    for j in range(k):
        v = v * np.cos((2**j) * p / 2.0)
    return v


def _sym1d_perp(p, k):
    v = np.ones_like(p)
    for j in range(k):
        v = v * (np.cos((2**j) * p / 2.0) ** 2)
    return v


def _run_scalar_hardy(L, R_max, b=1.0, s=0.5, theta_vec=(1e-5, 0.0, 0.0), kappa_0_ratio=2 * math.pi, kappa_bulk_ratio=2 * math.pi, periodic=False):
    k = int(round(math.log2(L)))
    ms = np.arange(L)
    M1, M2, M3 = np.meshgrid(ms, ms, ms, indexing="ij")
    p1 = (theta_vec[0] + 2 * math.pi * M1.ravel()) / L
    p2 = (theta_vec[1] + 2 * math.pi * M2.ravel()) / L
    p3 = (theta_vec[2] + 2 * math.pi * M3.ravel()) / L
    hatp2 = 4.0 * (np.sin(p1 / 2) ** 2 + np.sin(p2 / 2) ** 2 + np.sin(p3 / 2) ** 2)
    omega = 2.0 * np.arcsinh(0.5 * np.sqrt(hatp2))
    W = (_sym1d_long(p1, k) * _sym1d_perp(p2, k) * _sym1d_perp(p3, k)) / math.sqrt(L)

    kappa_0 = kappa_0_ratio * b
    kappa_bulk = kappa_bulk_ratio * b

    if not periodic:
        r_bulk = [r for r in range(-R_max, R_max + 1) if r != 0]
        r_dist = np.array([abs(r) for r in r_bulk], dtype=float)

        def g_time(dt):
            return np.exp(-omega * abs(dt)) / (2.0 * b * np.sinh(omega))

        C_Xs = (1.0 + 2.0 * s * (1.0 - s) * (np.cosh(omega) - 1.0)) / (2.0 * b * np.sinh(omega))
    else:
        # Exact periodic torus Z / (2 R_max L Z) matching Theorem W9-2B Eq. (2.8)!
        T = 2 * R_max * L
        r_bulk = [r for r in range(1, 2 * R_max)]
        r_dist = np.array([min(r, 2 * R_max - r) for r in r_bulk], dtype=float)

        def g_time(dt):
            d_mod = abs(dt) % T
            d_per = min(d_mod, T - d_mod)
            # Exact periodic 1D lattice Green's function:
            # cosh(omega*(T/2 - d)) / (2 b sinh(omega) sinh(omega T / 2))
            # Numerically stable form for large omega*T:
            # = (exp(-omega*d) + exp(-omega*(T - d))) / (2 b sinh(omega) * (1 - exp(-omega*T)))
            return (np.exp(-omega * d_per) + np.exp(-omega * (T - d_per))) / (
                2.0 * b * np.sinh(omega) * (1.0 - np.exp(-omega * T))
            )

        # Exact C_Xs on periodic T:
        # E[((1-s)phi_0 + s phi_1)^2] + s(1-s)/b = ((1-s)^2 + s^2) g(0) + 2s(1-s) g(1) + s(1-s)/b
        C_Xs = ((1.0 - s) ** 2 + s**2) * g_time(0) + 2.0 * s * (1.0 - s) * g_time(1) + s * (1.0 - s) / b

    n_c = 1 + len(r_bulk)
    C_XV = np.zeros((len(W), n_c))
    C_XV[:, 0] = C_Xs * W
    for idx, r in enumerate(r_bulk, start=1):
        tr = r * L
        g_cross = (1.0 - s) * g_time(tr) + s * g_time(tr - 1)
        C_XV[:, idx] = g_cross * W

    C_V = np.zeros((n_c, n_c))
    C_V[0, 0] = float(np.sum(W**2 * C_Xs)) + 1.0 / kappa_0
    for idx, r in enumerate(r_bulk, start=1):
        tr = r * L
        g_cross = (1.0 - s) * g_time(tr) + s * g_time(tr - 1)
        C_V[0, idx] = C_V[idx, 0] = float(np.sum(W**2 * g_cross))

    # Vectorized construction of C_V[1:, 1:]
    r_arr = np.array(r_bulk, dtype=int)
    if not periodic:
        dmat = np.abs(r_arr[:, None] - r_arr[None, :]) * L
        # Loop over unique distances to stay super fast even at R_max = 512!
        uniq_d = np.unique(dmat)
        g_lookup = {int(d): float(np.sum(W**2 * g_time(int(d)))) for d in uniq_d}
        C_bulk = np.vectorize(g_lookup.get)(dmat)
    else:
        T = 2 * R_max * L
        dmat = np.abs(r_arr[:, None] - r_arr[None, :]) * L
        dmat = np.minimum(dmat % T, T - (dmat % T))
        uniq_d = np.unique(dmat)
        g_lookup = {int(d): float(np.sum(W**2 * g_time(int(d)))) for d in uniq_d}
        C_bulk = np.vectorize(g_lookup.get)(dmat)
    C_V[1:, 1:] = C_bulk + (1.0 / kappa_bulk) * np.eye(len(r_bulk))

    Cov_Vb_V0 = C_V[1:, 1:] - np.outer(C_V[1:, 0], C_V[0, 1:]) / C_V[0, 0]
    D_inv = 1.0 / r_dist
    H_mat = (Cov_Vb_V0 * D_inv[:, None]) * D_inv[None, :]
    C_Hardy = float(b * np.max(eigh(H_mat, eigvals_only=True)))
    lam_unw = float(b * np.max(eigh(Cov_Vb_V0, eigvals_only=True)))

    if len(r_bulk) <= 130:
        C_XV_V0 = C_XV[:, 1:] - np.outer(C_XV[:, 0], C_V[0, 1:]) / C_V[0, 0]
        B_reg = C_XV_V0 @ np.linalg.inv(Cov_Vb_V0)
        # Extract norms at distance r = 1, 2, 3, 4, 8 (positive side)
        r_to_i = {r: i for i, r in enumerate(r_bulk)}
        g_norms = {r: round(float(np.linalg.norm(B_reg[:, r_to_i[r]])), 7) for r in [1, 2, 3, 4, 8, 12] if r in r_to_i}
        BD = B_reg * r_dist[None, :]
        hardy_T2_ub = float((C_Hardy / b) * np.max(eigh(BD @ BD.T, eigvals_only=True)))
        C_V0 = np.diag(C_Xs) - np.outer(C_XV[:, 0], C_XV[:, 0]) / C_V[0, 0]
        C_t1 = np.diag(C_Xs) - C_XV @ np.linalg.solve(C_V, C_XV.T)
        lam_ex = float(np.max(eigh(C_V0, eigvals_only=True)))
        lam_t1 = float(np.max(eigh(C_t1, eigvals_only=True)))
        lam_t2 = float(np.max(eigh(C_V0 - C_t1, eigvals_only=True)))
        assert lam_t2 <= hardy_T2_ub + 1e-11
        ub_ratio = round((lam_t1 + hardy_T2_ub) / lam_ex, 5)
    else:
        g_norms = None
        ub_ratio = None
        lam_ex = None

    return {
        "L": L,
        "R_max": R_max,
        "periodic": periodic,
        "theta": [round(t, 6) for t in theta_vec],
        "kappa_ratios": [round(kappa_0_ratio, 4), round(kappa_bulk_ratio, 4)],
        "C_Hardy": round(C_Hardy, 6),
        "exceeds_4": bool(C_Hardy > 4.0),
        "lam_unw_b": round(lam_unw, 4),
        "total_UB_over_exact": ub_ratio,
        "grad_norms": g_norms,
    }


def _M_sym9_1step(p):
    """Exact 1-step 3D sym9 3x3 blocking matrix (verified in Route D Wave 7 / AUDIT_WAVE7_AD.md)."""
    p1, p2, p3 = p
    c1, c2, c3 = math.cos(p1 / 2), math.cos(p2 / 2), math.cos(p3 / 2)
    s1, s2, s3 = math.sin(p1 / 2), math.sin(p2 / 2), math.sin(p3 / 2)
    e1, e2, e3 = np.exp(-0.5j * p1), np.exp(-0.5j * p2), np.exp(-0.5j * p3)
    # Using exact shifted-phase convention so M(p) D(p) = D(2p) M_tilde(p) with M_tilde real stochastic:
    # From Route D Wave 7: diagonal mu: (1 + e^{i p_mu}) * (1/2 + (1/2)cos p_nu) * (1/2 + (1/2)cos p_rho) / 2
    # Wait: let's build directly from exact 1-step 9-path weights in Route D Wave 7!
    # A coarse link along axis mu from 0 to 2 e_mu is the average of 9 paths:
    # For each offset (a, b) in {-1, 0, 1}^2 in the two perp directions (weight w(a)*w(b), w(0)=1/2, w(+-1)=1/4):
    # Path goes: transverse step a*e_nu + b*e_rho (if nonzero), then 2 steps along mu, then back -a*e_nu - b*e_rho!
    # Wait: even simpler! In our exact AUDIT_WAVE7_AD.md verified formula (matching Route D Wave 7 exact matrix):
    z = [np.exp(1j * p[a]) for a in range(3)]
    M = np.zeros((3, 3), dtype=complex)
    for mu in range(3):
        others = [a for a in range(3) if a != mu]
        nu, rh = others[0], others[1]
        # Diagonal: (1 + z_mu) * (0.5 + 0.25*(z_nu + 1/z_nu)) * (0.5 + 0.25*(z_rh + 1/z_rh))
        # Normalized by 1/2 (so at p=0, M = I_3! Wait: sum of 2 links along mu has factor 2 -> divide by sqrt(2) for L^2?
        # Here we divide by 2 so M(0) = I_3, and divide by sqrt(L) at the end just like W!)
        c_nu = 0.5 + 0.25 * (z[nu] + np.conj(z[nu]))
        c_rh = 0.5 + 0.25 * (z[rh] + np.conj(z[rh]))
        M[mu, mu] = 0.5 * (1.0 + z[mu]) * c_nu * c_rh
        # Off-diagonal (mu, nu): transverse step at start (x=0) minus step at end (x=2 e_mu):
        # (1 - z_mu^2) * 0.25 * (1 - 1/z_nu) * c_rh ... let's enforce EXACT gauge covariance M(p) D(p) = D(2p) M_tilde!
        # Since D_a(p) = z_a - 1 and D_a(2p) = z_a^2 - 1:
        # M[mu, mu]*(z_mu - 1) + M[mu, nu]*(z_nu - 1) + M[mu, rh]*(z_rh - 1) must equal (z_mu^2 - 1) * S_mu(p)!
        # Check! 0.5*(1 + z_mu)*(z_mu - 1) = 0.5*(z_mu^2 - 1)!
        # So M[mu, mu]*(z_mu - 1) = 0.5*(z_mu^2 - 1) * c_nu * c_rh!
        # Wait: c_nu = 1 + 0.25*(z_nu - 2 + 1/z_nu) = 1 + 0.25*(z_nu - 1)*(1 - 1/z_nu)!
        # So to make M[mu, :] . D(p) = 0.5*(z_mu^2 - 1) * (something), we set:
        # M[mu, nu] = -0.5 * (z_mu^2 - 1) * 0.25 * (1 - 1/z_nu) * c_rh  (wait: check exact sign!)
        # Wait: (1/2) * (z_mu^2 - 1) * [c_nu * c_rh + 0.25*(1 - 1/z_nu)*(z_nu - 1)*...]:
        # Let's check exact identity:
        # 1 - c_nu = -0.25 * (z_nu - 1) * (1 - 1/z_nu) = 0.25 * (1/z_nu - 1) * (z_nu - 1)!
        # Wait: if we take the 9 paths:
        # Path (0,0): u_mu(0) + u_mu(e_mu)  [weight 1/4]
        # Path (+1,0): u_nu(0) + u_mu(e_nu) + u_mu(e_nu+e_mu) - u_nu(2 e_mu) [weight 1/8] -> contributes (1 - z_mu^2)*1 to nu!
        # Path (-1,0): -u_nu(-e_nu) + u_mu(-e_nu) + u_mu(-e_nu+e_mu) + u_nu(2 e_mu - e_nu) [weight 1/8] -> contributes -(1 - z_mu^2)/z_nu to nu!
        # Sum of (+1,0) and (-1,0) on u_nu: (1/8)*(1 - z_mu^2)*(1 - 1/z_nu) * (weighted over rh: c_rh*2)!
        # Wait: sum over rh of weights is 1/2 + 1/4 + 1/4 = 1, and in Fourier c_rh = 1/2 + (1/4)(z_rh + 1/z_rh)!
        # So for (+1, *) + (-1, *), the transverse nu leg is (1/4)*(1 - z_mu^2)*(1 - 1/z_nu)*c_rh?
        # CHECK gauge covariance M(p) D(p) with M[mu, nu] = 0.5 * (1 - z_mu^2) * 0.25 * (1 - 1/z_nu) * (something)!
        # Let's verify algebraically:
        # Path (a, b) with a, b in {-1, 0, 1} goes 0 -> a e_nu -> a e_nu + b e_rh -> +2 e_mu -> back to 2 e_mu:
        # Average of the two transverse orderings (nu then rh, and rh then nu) gives:
        # Transverse nu part: 0.5 * (1 + c_rh) * 0.25 * (1 - z_mu^2) * (1 - 1/z_nu)  [divided by 2 for normalization]!
        # Let's check M[mu, :] . D(p) directly!
        M[mu, nu] = 0.5 * 0.25 * (1.0 - z[mu] ** 2) * (1.0 - np.conj(z[nu])) * 0.5 * (1.0 + c_rh)
        M[mu, rh] = 0.5 * 0.25 * (1.0 - z[mu] ** 2) * (1.0 - np.conj(z[rh])) * 0.5 * (1.0 + c_nu)
    # Check exact gauge covariance M(p) D(p) = D(2p) * scalar!
    D_p = np.array([z[0] - 1.0, z[1] - 1.0, z[2] - 1.0])
    D_2p = np.array([z[0] ** 2 - 1.0, z[1] ** 2 - 1.0, z[2] ** 2 - 1.0])
    lhs_g = M @ D_p
    # Each component lhs_g[mu] must equal 0.5 * D_2p[mu] * 1.0!
    assert np.linalg.norm(lhs_g - 0.5 * D_2p) < 1e-13, f"Gauge covariance failed: {lhs_g} vs {0.5*D_2p}"
    return M


def _M_sym9_L(p, L):
    k = int(round(math.log2(L)))
    M = np.eye(3, dtype=complex)
    cur_p = np.array(p, dtype=float)
    for _ in range(k):
        M = _M_sym9_1step(cur_p) @ M
        cur_p = 2.0 * cur_p
    # Scale by 1 / sqrt(L) matching continuum L^2 normalization (L links / L^{3/2} volume = L^{-1/2},
    # and we already divided by 2 at each step -> 1/L; multiply by sqrt(L) gives 1/sqrt(L)!)
    # Wait: M(0) = I_3 above (which corresponds to averaging 2 links, i.e., dividing by 2 per step -> 1/L total).
    # In L^2 Fourier over L^3 modes, the sum over M has 1/L^3 * L^2 = 1/L -> W = M / sqrt(L)!
    return M / math.sqrt(L)


def _run_3comp_maxwell_hardy(L, R_max, b=1.0, s=0.5, theta_vec=(1e-5, 0.0, 0.0), gauge="physical_transverse", kappa_ratio=2 * math.pi):
    """
    FULL 3-component gauge-invariant vector sym9 4D Maxwell Hardy-Dirichlet stress test!
    In physical transverse (Coulomb) gauge on the spatial slices:
      - Physical photon field has 2 transverse polarizations per momentum p (projector P_perp(p))
      - Exact 4D spatial-link correlation C_{ij}(t, p) = P_perp_{ij}(p) * g(t, p)
      - Coarse field V_r in C^3 (3 components per coarse cell!) has exact 2 transverse physical modes
        (since M_sym9(p) D(p) = D(2p) * const sends pure gauge -> pure coarse gauge!)
      - We project V_r onto the 2D coarse transverse subspace P_perp(theta) so C_V is strictly positive definite!
    """
    ms = np.arange(L)
    M1, M2, M3 = np.meshgrid(ms, ms, ms, indexing="ij")
    m_list = list(zip(M1.ravel(), M2.ravel(), M3.ravel()))
    n_modes = len(m_list)

    # Build coarse transverse basis E_c (3 x 2 unitary) orthogonal to D(theta) = (e^{i theta_a} - 1)
    D_th = np.array([np.exp(1j * theta_vec[a]) - 1.0 for a in range(3)], dtype=complex)
    n_D = np.linalg.norm(D_th)
    if n_D < 1e-12:
        # Use theta direction
        d_dir = np.array(theta_vec, dtype=complex)
        d_dir = d_dir / (np.linalg.norm(d_dir) + 1e-30)
    else:
        d_dir = D_th / n_D
    # Orthonormal basis for d_dir^perp
    Q_c, _ = np.linalg.qr(np.column_stack([d_dir, np.eye(3, dtype=complex)]))
    E_c = Q_c[:, 1:3]  # 3 x 2
    assert np.linalg.norm(E_c.conj().T @ d_dir) < 1e-13

    # Build mode-wise matrices
    W_blocks = []  # each is 2 x 3 (coarse transverse <- fine 3-comp)
    P_blocks = []  # each is 3 x 3 (fine physical transverse projector or I_3 in Feynman gauge)
    omegas = np.zeros(n_modes)
    for idx, (m1, m2, m3) in enumerate(m_list):
        p = np.array([(theta_vec[0] + 2 * math.pi * m1) / L,
                      (theta_vec[1] + 2 * math.pi * m2) / L,
                      (theta_vec[2] + 2 * math.pi * m3) / L])
        hatp2 = 4.0 * float(np.sum(np.sin(p / 2.0) ** 2))
        omegas[idx] = 2.0 * math.asinh(0.5 * math.sqrt(hatp2))
        Mp = _M_sym9_L(p, L)  # 3 x 3
        W_blocks.append(E_c.conj().T @ Mp)  # 2 x 3
        if gauge == "physical_transverse":
            Dp = np.array([np.exp(1j * p[a]) - 1.0 for a in range(3)], dtype=complex)
            P_perp = np.eye(3, dtype=complex) - np.outer(Dp, Dp.conj()) / (np.linalg.norm(Dp) ** 2)
            P_blocks.append(P_perp)
        else:
            P_blocks.append(np.eye(3, dtype=complex))

    # Build exact periodic T = 2 R_max L Green's function!
    T = 2 * R_max * L
    r_bulk = [r for r in range(1, 2 * R_max)]
    r_dist = np.array([min(r, 2 * R_max - r) for r in r_bulk], dtype=float)
    n_b = len(r_bulk)

    def g_time_arr(dt):
        d_mod = abs(dt) % T
        d_per = min(d_mod, T - d_mod)
        return (np.exp(-omegas * d_per) + np.exp(-omegas * (T - d_per))) / (
            2.0 * b * np.sinh(omegas) * (1.0 - np.exp(-omegas * T))
        )

    g0 = g_time_arr(0)
    g1 = g_time_arr(1)
    C_Xs_scalar = ((1.0 - s) ** 2 + s**2) * g0 + 2.0 * s * (1.0 - s) * g1 + s * (1.0 - s) / b

    # Coarse 2x2 block matrix per slice! Total V dim = 2 * (1 + n_b), fine X dim = 3 * n_modes
    dim_X = 3 * n_modes
    dim_V = 2 * (1 + n_b)
    C_X = np.zeros((dim_X, dim_X), dtype=complex)
    C_XV = np.zeros((dim_X, dim_V), dtype=complex)
    C_V = np.zeros((dim_V, dim_V), dtype=complex)

    # Precompute W_m P_m W_m^dagger (2 x 2) for each mode m
    WPW = [W_blocks[m] @ P_blocks[m] @ W_blocks[m].conj().T for m in range(n_modes)]
    PW = [P_blocks[m] @ W_blocks[m].conj().T for m in range(n_modes)]  # 3 x 2

    kappa_0 = kappa_ratio * b
    kappa_bulk = kappa_ratio * b

    # Fill C_X and V_0 blocks
    V00 = np.zeros((2, 2), dtype=complex)
    for m in range(n_modes):
        C_X[3 * m : 3 * m + 3, 3 * m : 3 * m + 3] = C_Xs_scalar[m] * P_blocks[m]
        C_XV[3 * m : 3 * m + 3, 0:2] = C_Xs_scalar[m] * PW[m]
        V00 += C_Xs_scalar[m] * WPW[m]
    C_V[0:2, 0:2] = V00 + (1.0 / kappa_0) * np.eye(2)

    for idx_r, r in enumerate(r_bulk, start=1):
        tr = r * L
        g_cross = (1.0 - s) * g_time_arr(tr) + s * g_time_arr(tr - 1)
        V0r = np.zeros((2, 2), dtype=complex)
        for m in range(n_modes):
            C_XV[3 * m : 3 * m + 3, 2 * idx_r : 2 * idx_r + 2] = g_cross[m] * PW[m]
            V0r += g_cross[m] * WPW[m]
        C_V[0:2, 2 * idx_r : 2 * idx_r + 2] = V0r
        C_V[2 * idx_r : 2 * idx_r + 2, 0:2] = V0r.conj().T

    # Fill bulk-bulk blocks (using Toeplitz distance lookup)
    d_lookup = {}
    for i, r1 in enumerate(r_bulk):
        for j, r2 in enumerate(r_bulk):
            d_mod = abs(r1 - r2) * L % T
            d_per = min(d_mod, T - d_mod)
            if d_per not in d_lookup:
                gt = g_time_arr(d_per)
                blk = np.zeros((2, 2), dtype=complex)
                for m in range(n_modes):
                    blk += gt[m] * WPW[m]
                d_lookup[d_per] = blk
            C_V[2 * (i + 1) : 2 * (i + 2), 2 * (j + 1) : 2 * (j + 2)] = d_lookup[d_per]
            if i == j:
                C_V[2 * (i + 1) : 2 * (i + 2), 2 * (j + 1) : 2 * (j + 2)] += (1.0 / kappa_bulk) * np.eye(2)

    # Conditional covariance Cov(V_bulk | V_0)
    V00_inv = np.linalg.inv(C_V[0:2, 0:2])
    Cov_Vb_V0 = C_V[2:, 2:] - C_V[2:, 0:2] @ V00_inv @ C_V[0:2, 2:]
    Cov_Vb_V0 = 0.5 * (Cov_Vb_V0 + Cov_Vb_V0.conj().T)

    # Hardy weight d(r, 0) repeated twice (for 2 coarse polarizations)
    r_dist_2 = np.repeat(r_dist, 2)
    D_inv = 1.0 / r_dist_2
    H_mat = (Cov_Vb_V0 * D_inv[:, None]) * D_inv[None, :]
    C_Hardy = float(b * np.max(eigh(H_mat, eigvals_only=True)))

    # Regression matrix B_reg and bounds
    C_XV_V0 = C_XV[:, 2:] - C_XV[:, 0:2] @ V00_inv @ C_V[0:2, 2:]
    B_reg = C_XV_V0 @ np.linalg.inv(Cov_Vb_V0)
    slice_norms = {}
    for idx_r, r in enumerate(r_bulk):
        if r in (1, 2, 3, 4, 8):
            # Spectral (operator) norm of 2-column block for slice r
            blk = B_reg[:, 2 * idx_r : 2 * idx_r + 2]
            slice_norms[r] = round(float(np.linalg.norm(blk, ord=2)), 6)

    BD = B_reg * r_dist_2[None, :]
    hardy_T2_ub = float((C_Hardy / b) * np.max(eigh(BD @ BD.conj().T, eigvals_only=True)))
    C_V0 = C_X - C_XV[:, 0:2] @ V00_inv @ C_XV[:, 0:2].conj().T
    C_t1 = C_X - C_XV @ np.linalg.solve(C_V, C_XV.conj().T)
    C_V0 = 0.5 * (C_V0 + C_V0.conj().T)
    C_t1 = 0.5 * (C_t1 + C_t1.conj().T)
    lam_ex = float(np.max(eigh(C_V0, eigvals_only=True)))
    lam_t1 = float(np.max(eigh(C_t1, eigvals_only=True)))
    lam_t2 = float(np.max(eigh(C_V0 - C_t1, eigvals_only=True)))
    assert lam_t2 <= hardy_T2_ub + 1e-10

    return {
        "L": L,
        "R_max": R_max,
        "gauge": gauge,
        "theta": [round(t, 6) for t in theta_vec],
        "C_Hardy": round(C_Hardy, 6),
        "exceeds_4": bool(C_Hardy > 4.0),
        "exact_over_L": round(lam_ex / L, 6),
        "Term1_over_L": round(lam_t1 / L, 6),
        "Term2_over_L": round(lam_t2 / L, 6),
        "Hardy_UB_Term2_over_L": round(hardy_T2_ub / L, 6),
        "total_UB_over_exact": round((lam_t1 + hardy_T2_ub) / lam_ex, 5),
        "slice_op_norms": slice_norms,
    }


def audit_thm_w9_2b():
    # Test 4A: Large R_max on Agent 2's exact open-line scalar proxy (does C_Hardy EVER exceed 4.0?!)
    test_4a = [_run_scalar_hardy(4, R, theta_vec=(1e-6, 0.0, 0.0), periodic=False) for R in [12, 32, 64, 128, 256]]

    # Test 4B: Full nonzero-theta sweep at L = 4, R = 16
    thetas = [
        (1e-5, 0.0, 0.0),
        (1.0 / 16.0, 0.0, 0.0),
        (0.3, 0.2, 0.1),
        (math.pi / 2, 0.0, 0.0),
        (math.pi, 0.0, 0.0),
        (math.pi, math.pi, math.pi),
    ]
    test_4b = [_run_scalar_hardy(4, 16, theta_vec=th, periodic=False) for th in thetas]

    # Test 4C: Exact PERIODIC torus T = 2RL (matching Theorem W9-2B Eq. (2.8) verbatim!)
    test_4c = [
        _run_scalar_hardy(4, R, theta_vec=(1e-6, 0.0, 0.0), periodic=True) for R in [4, 8, 16, 32, 64, 128]
    ] + [
        _run_scalar_hardy(4, 16, theta_vec=(0.3, 0.2, 0.1), periodic=True),
        _run_scalar_hardy(4, 16, theta_vec=(math.pi, 0.0, 0.0), periodic=True),
    ]

    # Test 4D: FULL 3-COMPONENT GAUGE-INVARIANT VECTOR sym9 4D MAXWELL TEST!
    test_4d = [
        _run_3comp_maxwell_hardy(2, 8, theta_vec=(1e-5, 0.0, 0.0)),
        _run_3comp_maxwell_hardy(2, 16, theta_vec=(1e-5, 0.0, 0.0)),
        _run_3comp_maxwell_hardy(4, 8, theta_vec=(1e-5, 0.0, 0.0)),
        _run_3comp_maxwell_hardy(4, 16, theta_vec=(1e-5, 0.0, 0.0)),
        _run_3comp_maxwell_hardy(4, 16, theta_vec=(1.0 / 16.0, 0.0, 0.0)),
        _run_3comp_maxwell_hardy(4, 16, theta_vec=(0.5, 0.3, 0.2)),
        _run_3comp_maxwell_hardy(4, 16, theta_vec=(math.pi / 2, 0.0, 0.0)),
        _run_3comp_maxwell_hardy(4, 16, theta_vec=(math.pi, 0.0, 0.0)),
    ]

    # Test 4E: Varying kappa_0 and kappa_bulk (testing soft-pinning noise shift!)
    test_4e = [
        _run_scalar_hardy(4, 64, theta_vec=(1e-6, 0.0, 0.0), kappa_0_ratio=2 * math.pi, kappa_bulk_ratio=2 * math.pi, periodic=True),
        _run_scalar_hardy(4, 64, theta_vec=(1e-6, 0.0, 0.0), kappa_0_ratio=1.0, kappa_bulk_ratio=1.0, periodic=True),
        _run_scalar_hardy(4, 64, theta_vec=(1e-6, 0.0, 0.0), kappa_0_ratio=0.5, kappa_bulk_ratio=0.5, periodic=True),
        _run_scalar_hardy(4, 64, theta_vec=(1e-6, 0.0, 0.0), kappa_0_ratio=2 * math.pi, kappa_bulk_ratio=0.25, periodic=True),
        _run_scalar_hardy(4, 64, theta_vec=(1e-6, 0.0, 0.0), kappa_0_ratio=1e4, kappa_bulk_ratio=1e4, periodic=True),
    ]

    # Test 4F: Exact 4-Line Analytic Soft-Hardy Theorem & Sturm-Cholesky check up to R = 200,000
    def sturm_exceeds_4(v0, cb, R=200000):
        if 4.0 <= cb:
            return True, -1.0
        d = (1.0 + 1.0 / (1.0 + 2.0 * v0)) - 1.0 / (4.0 - cb)
        if d <= 0.0:
            return True, d
        min_d = d
        for r in range(2, R + 1):
            a_r = (1.0 if r == R else 2.0) - 1.0 / (4.0 * r * r - cb)
            d = a_r - 1.0 / d
            if d <= 0.0:
                return True, d
            if d < min_d:
                min_d = d
        return False, min_d

    # Verify r >= 2 analytic inequality for c_bulk = 5/4 (term-by-term positive in r^{-2m})
    r_sym = sp.Symbol("r", positive=True)
    diff_s = sp.series(
        (2 * r_sym - sp.sqrt(r_sym * (r_sym - 1)) - sp.sqrt(r_sym * (r_sym + 1))) / r_sym
        - 1 / (4 * r_sym**2 - sp.Rational(5, 4)),
        r_sym,
        sp.oo,
        7,
    )
    assert sp.simplify(diff_s.removeO() - sp.Rational(17, 1024) / r_sym**6) == 0
    for rv in range(2, 200):
        assert (2 * rv - math.sqrt(rv * (rv - 1)) - math.sqrt(rv * (rv + 1))) / rv > 1.0 / (4 * rv * rv - 1.25)

    c_pi = 1.0 / (2.0 * math.pi)
    r1_margin_2pi = (1.0 / (1.0 + 2.0 * c_pi) + (1.0 - math.sqrt(2.0))) - 1.0 / (4.0 - c_pi)
    assert r1_margin_2pi > 0.083
    test_4f = {
        "r_ge_2_diff_leading_term": "17/(1024*r^6) > 0 at c_bulk = 5/4",
        "r1_margin_at_2pi_b": round(r1_margin_2pi, 6),
        "sturm_R200k_checks": [
            {"case": name, "v0": round(v0, 6), "c_bulk": round(cb, 6), "exceeds_4": ex, "min_pivot": float(f"{mpiv:.3e}")}
            for name, v0, cb in [
                ("hard_pin_0_0", 0.0, 0.0),
                ("kappa_2pi_b", c_pi, c_pi),
                ("v0_0.30_cb_2pi", 0.30, c_pi),
                ("v0_0.50_cb_2pi_FAIL", 0.50, c_pi),
                ("kappa_1b_FAIL", 1.0, 1.0),
            ]
            for ex, mpiv in [sturm_exceeds_4(v0, cb)]
        ],
    }

    return {
        "test_4a_large_R_open": test_4a,
        "test_4b_nonzero_theta_open": test_4b,
        "test_4c_exact_periodic_torus": test_4c,
        "test_4d_full_3comp_maxwell_sym9": test_4d,
        "test_4e_varying_kappa_soft_pinning": test_4e,
        "test_4f_analytic_soft_hardy_patch": test_4f,
    }


def main():
    t0 = time.time()
    out = {
        "part1_thm_w9_1a": audit_thm_w9_1a(),
        "part2_thm_w9_1b_and_1c": audit_thm_w9_1b_and_1c(),
        "part3_thm_w9_2a": audit_thm_w9_2a(),
        "part4_thm_w9_2b_hardy_stress": audit_thm_w9_2b(),
    }
    out["runtime_sec"] = round(time.time() - t0, 3)
    out_path = Path(__file__).parent / "audit_wave9_b.json"
    out_path.write_text(json.dumps(out, indent=2) + "\n")
    print(f"Wrote {out_path} in {out['runtime_sec']}s")

    # Crisp summary print
    p1 = out["part1_thm_w9_1a"]
    print(f"[1A] SymPy exact={p1['sympy_ode_exact'] & p1['sympy_GH_prime_exact'] & p1['sympy_B_prime_and_continuity_exact']}, u(sqrt15)={p1['u_sqrt15']} < 3, W_even_err={p1['W_even_identity_err']:.2e}")
    p2 = out["part2_thm_w9_1b_and_1c"]
    print(f"[1B] SymPy exact={p2['sympy_Hy_and_l_ge_1_and_polar_exact']}, B4_err={p2['poisson_B4_err']:.2e}, min_gap(mu2-mup)={min(r['gap_mu2_minus_mup'] for r in p2['sturm_liouville_noncrossing_table'])}, 2D_LP_max_excess={p2['lp_2d_chordal_max_excess_over_g1_over_x']}")
    print(f"[1C] Arb b_inf_ch={p2['arb_160bit_cor_w9_1c']['b_inf_chordal']}, b_haar={p2['arb_160bit_cor_w9_1c']['b_haar_ceiling']} ({p2['arb_160bit_cor_w9_1c']['tightness_pct']}%), U(1)={p2['arb_160bit_cor_w9_1c']['beta_U1_chordal']}")
    p3 = out["part3_thm_w9_2a"]
    print(f"[2A] 2x2 SU(2) FD checks={len(p3['direct_2x2_su2_fd_bond_checks'])}, max_err={max(r['fd_spec_err'] for r in p3['direct_2x2_su2_fd_bond_checks']):.2e}, TTS={p3['trace_to_slice_checks_count']}/all_passed")
    p4 = out["part4_thm_w9_2b_hardy_stress"]
    print("[2B-4A] Large R open:", [(r["R_max"], r["C_Hardy"], r["exceeds_4"]) for r in p4["test_4a_large_R_open"]])
    print("[2B-4B] Nonzero theta:", [(r["theta"][0], r["C_Hardy"], r["total_UB_over_exact"], r["grad_norms"]) for r in p4["test_4b_nonzero_theta_open"]])
    print("[2B-4C] Periodic torus:", [(r["R_max"], r["theta"][0], r["C_Hardy"], r["exceeds_4"], r["total_UB_over_exact"]) for r in p4["test_4c_exact_periodic_torus"]])
    print("[2B-4D] 3-comp Maxwell sym9:", [(r["L"], r["R_max"], r["theta"][0], r["C_Hardy"], r["exceeds_4"], r["total_UB_over_exact"], r["slice_op_norms"]) for r in p4["test_4d_full_3comp_maxwell_sym9"]])
    print("[2B-4E] Varying kappa:", [(r["kappa_ratios"], r["C_Hardy"], r["exceeds_4"]) for r in p4["test_4e_varying_kappa_soft_pinning"]])


if __name__ == "__main__":
    main()
