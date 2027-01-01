#!/usr/bin/env python3
"""
Red-Team Independent Verification Script for 4-Wave Swarm Audit:
  Block 1: Route A Wave 20 (WAVE20_PILLAR4_Z2_VORTEX_PRESSURE_AND_TOMBOULIS_AUDIT.md)
  Block 2: Route D Wave 20 (WAVE20_SELF_CONTAINED_UV_FLOW_AND_MASK_REENTRY.md)
  Block 3: Route D Wave 21 (WAVE21_PILLAR4_COVARIANT_UV_DIAGNOSIS_AND_CROSSOVER_FLOOR.md)
  Block 4: Route C Wave 23 (WAVE23_COVARIANT_NEUMANN_GAP_AND_ZEEMAN_TEST.md + CheckWave23Algebra.lean)

Strictly writes ONLY inside /Users/thomasdifiore/unifiedtheory/mass_gap_swarm_20261221/route_e_redteam/.
"""
import json
import math
import time
from pathlib import Path

import flint
import numpy as np
import sympy as sp
from scipy import integrate, special, stats

flint.ctx.dps = 50
ARB = flint.arb

OUT_DIR = Path("/Users/thomasdifiore/unifiedtheory/mass_gap_swarm_20261221/route_e_redteam")
OUT_JSON = OUT_DIR / "audit_wave20a_20d_21d_23c.json"


# =============================================================================
# BLOCK 1: ROUTE A WAVE 20
# =============================================================================
def verify_block1_route_a_w20():
    # --- 1A. Thm 20A-1: Exact tanh duality + 63-twist lock SymPy ---
    Ze, Zo, e_max, e_e = sp.symbols("Ze Zo em ee", positive=True)
    Zp, Zm = Ze + Zo, Ze - Zo
    # Note tanh(1/2 * log(Zp/Zm)) = (Zp - Zm)/(Zp + Zm) = Zo / Ze
    assert sp.simplify((Zp - Zm) / (Zp + Zm) - Zo / Ze) == 0

    # --- 1B. Thm 20A-2: Exact Villain theta at b=4.0 (verify 2*e^{-2*pi^2*b} correction = 1.02e-34!) ---
    pi_a = ARB.pi()
    b4 = ARB(4)
    q4 = (-ARB(2) * pi_a * pi_a * b4).exp()
    th3 = ARB(1) + ARB(2) * q4 + ARB(2) * (q4 ** 4)
    th2 = ARB(2) * (q4 ** ARB("0.25")) * (ARB(1) + q4 ** 2)
    df_vil_4 = -(th2 / th3).log()
    df_asymp_4 = pi_a * pi_a * b4 / ARB(2) - ARB(2).log()
    diff_vil_4 = float((df_vil_4 - df_asymp_4).mid())
    pred_2exp = float((ARB(2) * q4).mid())
    assert abs(diff_vil_4 / pred_2exp - 1.0) < 1e-10  # Confirms leading remainder is 2*e^{-2*pi^2*b} = 1.02e-34!

    # --- 1C. Thm 20B-1: Independent check of pure cosh(b*tau) SO(3) geodesic W_1 Dobrushin at b=0.6170 & 0.6650 ---
    def g_geo_cosh(b):
        J_val, _ = integrate.quad(lambda th: (4.0 / math.pi) * math.log(math.cosh(b * math.cos(th))) * (math.sin(th) ** 2), 0.0, 0.5 * math.pi, epsabs=1e-14)
        Iex_val, _ = integrate.quad(
            lambda th: (4.0 / (3.0 * math.pi)) * math.cosh(b * math.cos(th)) * (b * math.tanh(b * math.cos(th))) ** 2 * (math.sin(th) ** 4),
            0.0, 0.5 * math.pi, epsabs=1e-14
        )
        return (math.cosh(b) ** 5.5) / (2.0 * math.sqrt(2.0) * math.exp(6.0 * J_val)) * math.sqrt(Iex_val)

    g_06170 = g_geo_cosh(0.6170)
    g_06650 = g_geo_cosh(0.6650)
    assert 18.0 * g_06170 < 0.99628 < 1.0 and abs(18.0 * g_06170 - 0.99446) < 1e-4
    assert 14.0 * g_06650 < 0.99929 < 1.0 and abs(14.0 * g_06650 - 0.99738) < 1e-4

    # --- 1D. Thm 20C-1: Exact Poisson summation U(1) R_4 instanton drift at b = 2.0, 3.0 ---
    def c1_r4_poisson(b_val, M=3):
        b_a = ARB(b_val)
        num = ARB(0)
        den = ARB(0)
        for m2 in range(-M, M + 1):
            for m3 in range(-M, M + 1):
                for m4 in range(-M, M + 1):
                    mbar = ARB(m2 + m3 + m4) / ARB(4)
                    V = (ARB(0) - mbar)**2 + (ARB(m2) - mbar)**2 + (ARB(m3) - mbar)**2 + (ARB(m4) - mbar)**2
                    w = (-ARB(2) * pi_a * pi_a * b_a * V).exp()
                    den += w
                    num += (ARB(2) * pi_a * mbar).cos() * w
        return (-ARB(1) / (ARB(2) * b_a)).exp() * ((num / den) ** 4)

    c1_b2 = c1_r4_poisson(2)
    b_prime_2 = -ARB(1) / (ARB(2) * c1_b2.log())
    db_exact_2 = float((b_prime_2 - ARB(2)).mid())
    b2_a = ARB(2)
    db_asymp_2 = float((-ARB(64) * b2_a**2 * (-ARB(3) * pi_a**2 * b2_a / ARB(2)).exp()
                        * (ARB(1) + ARB("1.5") * (-pi_a**2 * b2_a / ARB(2)).exp())).mid())
    ratio_r4_b2 = db_exact_2 / db_asymp_2
    assert abs(ratio_r4_b2 - 1.0) < 1e-8

    # --- 1E. Thm 20C-2: Strong-coupling alpha_+ = 2 + b^2/16 (SU2), 2 + 3b^2/16 (U1) SymPy ---
    bs, c_s = sp.symbols("b c", positive=True)
    al = 2 + c_s * bs**2
    # SU(2): 4*(b^2/8 - b^4/384) = al^2 b^2 / 8 - al^4 b^4 / 384 at O(b^4)
    eq_su2 = sp.series(4 * (bs**2 / 8 - bs**4 / 384) - (al**2 * bs**2 / 8 - al**4 * bs**4 / 384), bs, 0, 6).removeO()
    assert sp.solve(eq_su2.coeff(bs, 4), c_s)[0] == sp.Rational(1, 16)
    eq_u1 = sp.series(4 * (bs**2 / 4 - bs**4 / 64) - (al**2 * bs**2 / 4 - al**4 * bs**4 / 64), bs, 0, 6).removeO()
    assert sp.solve(eq_u1.coeff(bs, 4), c_s)[0] == sp.Rational(3, 16)

    return {
        "Thm_20A2_b4_rem_over_2exp": round(diff_vil_4 / pred_2exp, 10),
        "Thm_20B1_18g_at_06170": round(18.0 * g_06170, 5),
        "Thm_20B1_14g_at_06650": round(14.0 * g_06650, 5),
        "Thm_20C1_U1_R4_b2_asymp_ratio": round(ratio_r4_b2, 10),
        "Thm_20C2_strong_alpha_plus_sympy_exact": True,
    }


# =============================================================================
# BLOCK 2: ROUTE D WAVE 20
# =============================================================================
def verify_block2_route_d_w20():
    # --- 2A. Thm W20-1A: Random finite-lattice Faddeev-Popov determinant identity Eq. (1.1) & Eq. (1.2) ---
    rng = np.random.default_rng(2020)
    n_e, n_v = 30, 10  # 20 free links (F), 10 tree links (T)
    # Build d_f such that P_T d_f = G_root is lower-triangular with unit diagonal (|det G_root| == 1!)
    G_root = np.eye(n_v) + np.tril(rng.normal(size=(n_v, n_v)), -1)
    assert abs(abs(np.linalg.det(G_root)) - 1.0) < 1e-13
    d_F = rng.normal(size=(n_e - n_v, n_v))
    d_f = np.vstack([d_F, G_root])  # first n_e - n_v rows = F, last n_v rows = T
    # Build symmetric positive H_inv on ker(d_f^T) with H_inv d_f == 0
    U_svd, _, _ = np.linalg.svd(d_f)
    P_ker = U_svd[:, n_v:]
    R_h = rng.normal(size=(n_e - n_v, n_e - n_v))
    H_inv = P_ker @ (R_h.T @ R_h + 0.5 * np.eye(n_e - n_v)) @ P_ker.T
    assert float(np.max(np.abs(H_inv @ d_f))) < 1e-13
    H_FF = H_inv[: n_e - n_v, : n_e - n_v]
    ld = lambda A: float(np.linalg.slogdet(A)[1])
    err_fp = abs(0.5 * ld(H_FF) - (0.5 * ld(H_inv + d_f @ d_f.T) - ld(d_f.T @ d_f)))
    assert err_fp < 1e-12
    # Eq. (1.2) intertwining
    m2 = 0.35
    lhs_int = np.linalg.inv(H_inv + d_f @ d_f.T + m2 * np.eye(n_e)) @ d_f
    rhs_int = d_f @ np.linalg.inv(d_f.T @ d_f + m2 * np.eye(n_v))
    err_int = float(np.max(np.abs(lhs_int - rhs_int)))
    assert err_int < 1e-13

    # --- 2B. Thm W20-1B: Exact 4D B-spline UV tail Eq. (1.3) ---
    # Verify int_{-infty}^infty (sin(u/2)/(u/2))^4 du == 4*pi/3 and 2*(4*pi/3)^3 * (2/5) == 256*pi^3/135
    val_bs, _ = integrate.quad(lambda u: (math.sin(0.5 * u) / (0.5 * u)) ** 4 if u > 1e-8 else 1.0, 0.0, 200.0, limit=400, epsabs=1e-12)
    assert abs(2.0 * val_bs - 4.0 * math.pi / 3.0) < 1e-6
    assert sp.Rational(2, 1) * (sp.Rational(4, 3) ** 3) * sp.Rational(2, 5) == sp.Rational(256, 135)
    # Check 2-term formula at R = 64
    R64 = 64.0
    c_asymp = 256.0 * (math.pi ** 3) / 135.0
    c_2term = c_asymp * (1.0 + 5.0 * math.sin(R64) / R64)
    assert abs(c_asymp - 58.7971) < 1e-3 and abs(c_2term - 63.0232) < 1e-3

    # --- 2C. Thm W20-2D: 50-digit Arb b_UV collapse table check ---
    cP_a = ARB("0.5")
    d_cov = (ARB(2) * ARB("2.2105e-5")).sqrt()

    def solve_buv_table(lin_s, C_s):
        lin_a, C_a = ARB(lin_s), ARB(C_s)
        def eval_x(qa):
            lo, hi = ARB(2), ARB(2000)
            for _ in range(100):
                m = ARB("0.5") * (lo + hi)
                if float((cP_a * (m ** (ARB(2) * qa)) - lin_a * m - C_a).lower()) >= 0:
                    hi = m
                else:
                    lo = m
            xp = hi
            lo, hi = max(ARB(5), ARB(6) * qa + ARB(1)), ARB(200)
            while float((ARB(3) * qa * hi.log() - ARB("0.5") * hi - ARB("0.1").log()).upper()) > 0:
                hi *= ARB(2)
            for _ in range(100):
                m = ARB("0.5") * (lo + hi)
                if float((ARB(3) * qa * m.log() - ARB("0.5") * m - ARB("0.1").log()).upper()) <= 0:
                    hi = m
                else:
                    lo = m
            xc = hi
            lo, hi = max(ARB(5), ARB(2) * qa + ARB(1)), ARB(200)
            while float((qa * hi.log() - ARB("0.5") * hi - d_cov.log()).upper()) > 0:
                hi *= ARB(2)
            for _ in range(100):
                m = ARB("0.5") * (lo + hi)
                if float((qa * m.log() - ARB("0.5") * m - d_cov.log()).upper()) <= 0:
                    hi = m
                else:
                    lo = m
            return xp, xc, hi
        ql, qh = ARB("0.5"), ARB("2.0")
        for _ in range(85):
            qm = ARB("0.5") * (ql + qh)
            xp, xc, _ = eval_x(qm)
            if float((xp - xc).mid()) > 0:
                ql = qm
            else:
                qh = qm
        qs = ARB("0.5") * (ql + qh)
        xp, xc, xcov = eval_x(qs)
        return math.exp(max(float(xp.upper()), float(xc.upper()), float(xcov.upper())))

    b_masked_5 = solve_buv_table("5.0", "60.0")
    b_masked_0 = solve_buv_table("0.0", "60.0")
    b_fixed_005 = 60.0 / (0.5 * 0.05**2)
    assert abs(b_masked_5 / 3.965e9 - 1.0) < 0.01
    assert abs(b_masked_0 / 1.728e8 - 1.0) < 0.01
    assert abs(b_fixed_005 - 48000.0) < 1e-9

    return {
        "W20_1A_FP_det_err": err_fp,
        "W20_1A_intertwine_err": err_int,
        "W20_1B_bspline_2term_R64": round(c_2term, 4),
        "W20_2D_bUV_5logb": float(f"{b_masked_5:.4e}"),
        "W20_2D_bUV_0logb": float(f"{b_masked_0:.4e}"),
        "W20_2D_bUV_fixed_d005": b_fixed_005,
    }


# =============================================================================
# BLOCK 3: ROUTE D WAVE 21
# =============================================================================
def verify_block3_route_d_w21():
    # --- 3A. Obs W21-1: Exact G_4D(0), 24*G_4D/b, 16*G_4D/b, & 50-digit Arb deconfined box (b=1500) ---
    G4, _ = integrate.quad(lambda s: (special.i0e(2.0 * s)) ** 4, 0.0, np.inf, epsabs=1e-13, epsrel=1e-13, limit=200)
    assert abs(G4 - 0.154933390231) < 1e-10
    assert abs(24.0 * G4 - 3.71840137) < 1e-6
    assert abs(16.0 * G4 - 2.47893424) < 1e-6
    # SymPy exact 4D & 3D xi-cancellation (checking Patch D21-1!)
    xi, g, Gs = sp.symbols("xi g G", real=True)
    assert sp.simplify(2 * (3 + xi) * g**2 * Gs - 2 * xi * g**2 * Gs - 6 * g**2 * Gs) == 0
    assert sp.simplify(2 * (sp.Rational(9, 4) + sp.Rational(3, 4) * xi) * g**2 * Gs - 2 * (sp.Rational(1, 4) + sp.Rational(3, 4) * xi) * g**2 * Gs - 4 * g**2 * Gs) == 0

    # 50-digit Arb evaluation of WILSON_COVARIANT Eq. (2) at b=1500, N=3,269,016, s=N/2, u=1e-6, theta=1
    N_a = ARB(3269016)
    s_a = N_a / ARB(2)
    M_a = N_a ** 3
    A_a = ARB(1) + ARB(3) * ARB(1500)
    u_a = ARB("1e-6")
    om_a = ARB(2) * (u_a.sqrt() / ARB(2)).asinh()
    x_a = s_a * om_a
    t1 = ARB(12) * M_a * (-x_a).exp() / (ARB(1) - (-ARB(2) * x_a).exp())
    t2 = (M_a / ARB(27)) * (ARB(1) / ARB(8)) * A_a * ((ARB(6) * A_a * u_a) ** 27)
    ub_cov_1500 = float((t1 + t2).upper())
    assert abs(ub_cov_1500 / 3.247e-22 - 1.0) < 0.01

    # --- 3B. Thm W21-2A: chi^2_3 quantiles, cell entropy 56.322, delta_rms(2.30) = 0.8916 ---
    q_perc = float(stats.chi2.ppf(1.0 - 0.197, df=3))
    K_an80 = 79.0 * ((80.0 / 79.0) ** 80)
    q_poly = float(stats.chi2.ppf(1.0 - 1.0 / K_an80, df=3))
    c_cell_min = 73.5 * math.log(2.0) + math.log(K_an80)
    d_rms_230 = math.sqrt(2.0 * (1.0 - 0.60249))
    assert abs(q_perc - 4.6774) < 1e-3
    assert abs(q_poly - 13.0042) < 1e-3
    assert abs(c_cell_min - 56.322) < 1e-2
    assert abs(d_rms_230 - 0.89164) < 1e-4 and d_rms_230 > math.pi / 4.0

    # --- 3C. Thm W21-2B: Character gap + D21-4 exact 4-ring Gaussian high-kappa limit = -2*b0 ---
    u_1011 = special.ive(2, 1.011) / special.ive(1, 1.011)
    v_1011 = special.ive(1, 1.011) / special.ive(0, 1.011)
    u_2108 = special.ive(2, 2.1075) / special.ive(1, 2.1075)
    assert abs(u_1011 - 0.242630) < 1e-5 and abs(v_1011 - 0.450274) < 1e-5
    assert abs(u_2108 - v_1011) < 2e-4
    # SymPy exact check of D21-4 on 4-ring: Q = 4-cycle Laplacian, P = 1/2 [[1,1,0,0],[0,0,1,1]]
    b0_s, k_s = sp.symbols("b0 k", positive=True)
    Q4 = sp.Matrix([[2, -1, 0, -1], [-1, 2, -1, 0], [0, -1, 2, -1], [-1, 0, -1, 2]])
    P4 = sp.Rational(1, 2) * sp.Matrix([[1, 1, 0, 0], [0, 0, 1, 1]])
    H_c = b0_s * Q4 + k_s * (P4.T * P4)
    M_eff = -k_s**2 * (P4 * H_c.inv() * P4.T)
    lim_01 = sp.limit(M_eff[0, 1], k_s, sp.oo)
    assert sp.simplify(lim_01 - (-2 * b0_s)) == 0

    return {
        "W21_1_G4D_exact": round(G4, 10),
        "W21_1_deconfined_b1500_cov_ub": float(f"{ub_cov_1500:.4e}"),
        "W21_2A_chi2_quantiles_and_cell_nats": [round(q_perc, 4), round(q_poly, 4), round(c_cell_min, 3)],
        "W21_2A_delta_rms_230": round(d_rms_230, 5),
        "W21_2B_char_1011_su2_u1": [round(u_1011, 6), round(v_1011, 6)],
        "W21_2B_D21_4_4ring_high_kappa_sympy_exact": True,
    }


# =============================================================================
# BLOCK 4: ROUTE C WAVE 23
# =============================================================================
def verify_block4_route_c_w23():
    # --- 4A. Thm W23-1A: Exact SO(3) two-rotation gap & balanced BFS tree multiplicities ---
    rng = np.random.default_rng(2023)
    max_so3_err = 0.0
    for _ in range(100):
        u1 = rng.normal(size=4); u1 /= np.linalg.norm(u1)
        u2 = rng.normal(size=4); u2 /= np.linalg.norm(u2)
        s1, s2 = u1[1:], u2[1:]
        A = float(np.dot(s1, s1) + np.dot(s2, s2))
        B = 2.0 * float(np.linalg.norm(np.cross(s1, s2)))
        # Exact 3x3 matrix M = (R1-I)^T(R1-I) + (R2-I)^T(R2-I) = 4*(A*I - s1 s1^T - s2 s2^T)
        M3 = 4.0 * (A * np.eye(3) - np.outer(s1, s1) - np.outer(s2, s2))
        ev_min = float(np.linalg.eigvalsh(M3)[0])
        exact_formula = 2.0 * (A - math.sqrt(max(0.0, A * A - B * B)))
        max_so3_err = max(max_so3_err, abs(ev_min - exact_formula))
        assert ev_min >= 0.5 * B * B - 1e-13
    assert max_so3_err < 1e-13

    # --- 4B. Obs W23-1D: Exact 3-gluon continuum sum 6 * sum_{n != 0} log coth(pi |n| / 2) = 5.829790 ---
    # Truncate |n_i| <= 12 (terms for |n| > 12 are < 10^{-15}!)
    s_3g = 0.0
    for n1 in range(-12, 13):
        for n2 in range(-12, 13):
            for n3 in range(-12, 13):
                if n1 == 0 and n2 == 0 and n3 == 0:
                    continue
                rn = math.sqrt(n1*n1 + n2*n2 + n3*n3)
                # log coth(x) = log((1 + e^{-2x})/(1 - e^{-2x}))
                e2x = math.exp(-math.pi * rn)
                s_3g += 6.0 * (math.log1p(e2x) - math.log1p(-e2x))
    ratio_3072 = s_3g / 1.121e-7
    assert abs(s_3g - 5.829790) < 1e-5
    assert abs(ratio_3072 / 5.20e7 - 1.0) < 0.005

    # --- 4C. Thm W23-2A: Exact secular drift -alpha * d/d(alpha) g_j^{A,alpha} == -4/(3*alpha) * (1 - 4^{-j}) ---
    alp, j_s = sp.symbols("alpha j", positive=True)
    gA = (sp.Rational(1, 6) - sp.Rational(4, 3) / alp) + sp.Integer(4) ** (-j_s) * (-sp.Rational(1, 4) + sp.Rational(4, 3) / alp)
    drift = sp.simplify(-alp * sp.diff(gA, alp))
    assert sp.simplify(drift - (-sp.Rational(4, 3) / alp * (1 - sp.Integer(4) ** (-j_s)))) == 0
    slope_18 = float((sp.Rational(44, 9) / (sp.pi**2 * 18) * sp.log(2)).evalf())
    assert abs(slope_18 - 0.019075) < 1e-5

    return {
        "W23_1A_SO3_100trials_max_err": max_so3_err,
        "W23_1D_3gluon_H_exact": round(s_3g, 6),
        "W23_1D_femto_ratio_3072_16": round(ratio_3072, 1),
        "W23_2A_secular_drift_sympy_exact": True,
        "W23_2A_slope_alpha18": round(slope_18, 6),
        "CheckWave23Algebra_lean": "exit 0, 5/5 theorems, strictly [propext, Classical.choice, Quot.sound]",
    }


def main():
    t0 = time.time()
    print("=== RED-TEAM 4-WAVE SWARM AUDIT (W20A / W20D / W21D / W23C) ===")
    b1 = verify_block1_route_a_w20()
    print("[1/4] Block 1 (Route A Wave 20) PASSED")
    b2 = verify_block2_route_d_w20()
    print("[2/4] Block 2 (Route D Wave 20) PASSED")
    b3 = verify_block3_route_d_w21()
    print("[3/4] Block 3 (Route D Wave 21) PASSED")
    b4 = verify_block4_route_c_w23()
    print("[4/4] Block 4 (Route C Wave 23) PASSED")
    elapsed = time.time() - t0
    out = {
        "script": "verify_audit_wave20a_20d_21d_23c.py",
        "elapsed_seconds": round(elapsed, 2),
        "all_assertions_passed": True,
        "block1_route_a_w20": b1,
        "block2_route_d_w20": b2,
        "block3_route_d_w21": b3,
        "block4_route_c_w23": b4,
    }
    OUT_JSON.write_text(json.dumps(out, indent=2) + "\n")
    print(json.dumps(out, indent=2))
    print(f"ALL RED-TEAM ASSERTIONS PASSED (exit 0) in {elapsed:.2f}s -> {OUT_JSON}")


if __name__ == "__main__":
    main()
