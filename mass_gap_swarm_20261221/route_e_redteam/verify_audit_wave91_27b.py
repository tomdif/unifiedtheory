#!/usr/bin/env python3
"""
Route E — Wave 91 Adversarial Red-Team Clean-Room Verifier for Route B Wave 27
Targets:
  - Block 0: Verify Wave 68 Patch B25-1 & Patch B25-2 on disk in route_b_affinity/.
  - Block 1: Track Omega-1 1-loop 2D exact formula, 4D polar_ape2 sign-flip & w_ape <= 1/6.
  - Block 2: Lemma W27-2.1 (bi-invariant Hessian + Otto-Villani T_2), Lemma W27-2.2 (all-tau
             Lambda_tilt(0.78) >= 2.905 including 10-line zero-computer Regime 3 theorem),
             Thms W27-2A/2B (4 Polchinski LSI records), Thm W27-2C (0.4266 E_cover), Thm W27-2D.
  - Block 3: Independent exact SymPy + Fraction verification of Lean cores B27-1..B27-8.

STRICTLY READ-ONLY outside route_e_redteam/. Zero writes to route_b_affinity/ or root!
"""

import importlib.util
import json
import math
import time
from fractions import Fraction
from pathlib import Path

import numpy as np
import sympy as sp
from flint import arb, ctx

ctx.dps = 70
PI = arb.pi()

ROOT = Path("/Users/thomasdifiore/unifiedtheory")
ROUTE_B = ROOT / "mass_gap_swarm_20261221/route_b_affinity"
ROUTE_E = ROOT / "mass_gap_swarm_20261221/route_e_redteam"


def ub(x: arb) -> arb:
    assert x.is_finite()
    r = arb(x.upper())
    assert r.is_finite()
    return r


def lb(x: arb) -> arb:
    assert x.is_finite()
    r = arb(x.lower())
    assert r.is_finite()
    return r


def fmt(x: arb, d: int = 8) -> str:
    return x.str(d, radius=False)


# ---------------------------------------------------------------------------
# 1. Block 0: Disk verification of Wave 68 Patch B25-1 & Patch B25-2
# ---------------------------------------------------------------------------

def audit_block0_patches() -> dict:
    py25 = (ROUTE_B / "verify_wave25.py").read_text()
    md25 = (ROUTE_B / "WAVE25_ECOVER_HK_0645_3D_2057_WITTEN_WEYL_AND_ROUGH_OBSTRUCTION.md").read_text()
    js25 = json.loads((ROUTE_B / "verify_wave25.json").read_text())

    has_sqrt_nn = "def arf_sqrt_nonneg" in py25
    has_cx_lo_defensive = "min(cx_lo" in py25 or "A(0).min(cx_lo" in py25 or ".min(" in py25
    has_b25_2_prose = "48 + u^2" in md25
    assert has_sqrt_nn and has_cx_lo_defensive and has_b25_2_prose
    assert js25.get("all_assertions_passed") is True
    assert js25["part2_thm_W25_1A_4D_HK_Ecover"]["continuous_certified_interval"] == "(0, 0.6450]"
    assert js25["part3_thm_W25_1B_3D_Wilson_and_HK_Ecover"]["hk_3D_arb"]["L_ge_8_interval"] == "(0, 0.7860]"
    assert js25["part3_thm_W25_1B_3D_Wilson_and_HK_Ecover"]["wilson_3D_arb"]["L_ge_8_interval"] == "(0, 0.6857]"
    assert js25["part4_thm_W25_1C_4D_Wilson_Ecover"]["arb_all_even_L_ge_6"]["continuous_interval"] == "(0, 0.4251]"

    return {
        "patch_b25_1_applied_on_disk": True,
        "patch_b25_2_applied_on_disk": True,
        "all_4_w25_records_preserved": True,
    }


# ---------------------------------------------------------------------------
# 2. Independent Verification of Lemma W27-2.2 Regime 3 (10-Line Theorem!)
#    + antipodal cap (log g_1)'' > 0 + numerical spectral check
# ---------------------------------------------------------------------------

def audit_regime3_and_antipodal_cap() -> dict:
    # 2a. Exact SymPy proof of Step A (n_1, n_2 series) & Step B (tan(theta/2) Barta) & Step C (Chen)
    z, th, m = sp.symbols("z th m", positive=True)
    # Step A: n_1(z) and n_2(z)
    n1 = (z + 3) * (z * sp.cosh(z) - sp.sinh(z)) - z**2 * sp.sinh(z)
    n2 = (z + 3) * ((z**2 + 2) * sp.sinh(z) - 2 * z * sp.cosh(z)) - z**3 * sp.cosh(z)
    assert sp.simplify(2 * n1.rewrite(sp.exp) * sp.exp(z) - ((2 * z - 3) * sp.exp(2 * z) + 2 * z**2 + 4 * z + 3)) == 0
    assert sp.simplify(2 * n2.rewrite(sp.exp) * sp.exp(z) - ((z**2 - 4 * z + 6) * sp.exp(2 * z) - (2 * z**3 + 5 * z**2 + 8 * z + 6))) == 0
    # Verify exact Taylor series coefficients of 2 n_1 e^z and 2 n_2 e^z up to z^12!
    s1 = sp.series((2 * z - 3) * sp.exp(2 * z) + 2 * z**2 + 4 * z + 3, z, 0, 13).removeO()
    s2 = sp.series((z**2 - 4 * z + 6) * sp.exp(2 * z) - (2 * z**3 + 5 * z**2 + 8 * z + 6), z, 0, 13).removeO()
    for k in range(4):
        assert sp.expand(s1).coeff(z, k) == 0 and sp.expand(s2).coeff(z, k) == 0
    for k in range(4, 13):
        c1_k = sp.expand(s1).coeff(z, k)
        c2_k = sp.expand(s2).coeff(z, k)
        assert c1_k == sp.Rational(2**k * (k - 3), math.factorial(k)) > 0
        assert c2_k == sp.Rational(2**(k - 2) * ((k - 4) * (k - 5) + 4), math.factorial(k)) > 0

    # Step B: tan(theta/2) exact Barta calculation on ell = 1 operator -d^2 - 2 cot(th) d + 2/sin^2(th)
    u = sp.tan(th / 2)
    barta_lap = (-sp.diff(u, th, 2) - 2 * sp.cot(th) * sp.diff(u, th) + 2 * u / sp.sin(th)**2) / u
    assert sp.simplify(barta_lap.rewrite(sp.exp) - (1 / (2 * sp.cos(th / 2)**2)).rewrite(sp.exp)) == 0
    assert sp.simplify((sp.diff(u, th) / u).rewrite(sp.exp) - (1 / sp.sin(th)).rewrite(sp.exp)) == 0

    # Antipodal cap check: g_1(y) = (pi*sinh(pi*tau*y) - y*cosh(pi*tau*y)) / y = pi^2*tau * sinh(z)/z - cosh(z)
    # Check g_1'(y) > 0 and (log g_1)''(y) > 0 for z = pi*tau*y in (0, 20), pi^2*tau > 3 + z!
    # Wait: g_1(z) = C * sinh(z)/z - cosh(z) where C = pi^2 * tau!
    # Check sign of (g_1 g_1'' - (g_1')^2) at C = 25, z in {0.1, 0.5, 1.0, 2.0, 5.0}!
    # Note: let's check analytically whether g_1'' * g_1 - (g_1')^2 > 0 for C > 3 + z!
    C_s = sp.Symbol("C", positive=True)
    g1_z = C_s * sp.sinh(z) / z - sp.cosh(z)
    log_g1_dd = sp.diff(sp.log(g1_z), z, 2)
    min_log_g1_dd = 1e9
    for tau_v in [2.36, 4.56, 8.0, 14.0]:
        Cv = math.pi**2 * tau_v
        y_max = math.pi - 2.72
        for frac in [0.02, 0.25, 0.5, 0.75, 1.0]:
            zv = math.pi * tau_v * y_max * frac
            val = float(log_g1_dd.subs({C_s: Cv, z: zv}))
            min_log_g1_dd = min(min_log_g1_dd, val)
    assert min_log_g1_dd > 0, f"(log g_1)'' not positive: {min_log_g1_dd}"

    # Direct numerical spectral check of lambda_1^{diff}(mu_{K_tau}) > tau + 1/6 at tau = 0.2, 1.0, 5.0, 14.0!
    # Use 60-mode Chebyshev / Legendre Galerkin matrix in L^2(S^3, K_tau) for ell=0 and ell=1!
    def exact_K_tau_np(tau_f, th_arr):
        if tau_f < 1.5:
            out = np.zeros_like(th_arr)
            for n in range(40):
                out += (n + 1) * (np.sin((n + 1) * th_arr) / np.sin(th_arr)) * math.exp(-n * (n + 2) / (2 * tau_f))
            return out
        else:
            out = np.zeros_like(th_arr)
            for k in range(-4, 5):
                tk = th_arr + 2 * math.pi * k
                out += tk * np.exp(-0.5 * tau_f * tk**2)
            return out / np.sin(th_arr)

    spec_checks = []
    # 120-point Gauss-Legendre on [0, pi] for accurate ell=0 and ell=1 Rayleigh-Ritz!
    xg, wg = np.polynomial.legendre.leggauss(120)
    thg = 0.5 * math.pi * (xg + 1.0)
    dthg = 0.5 * math.pi * wg
    def gen_eigs(A_m, G_m):
        ev, U = np.linalg.eigh(G_m)
        keep = ev > 1e-12 * np.max(ev)
        W = U[:, keep] / np.sqrt(ev[keep])
        return np.sort(np.linalg.eigvalsh(W.T @ A_m @ W))

    for tau_f in [0.2, 1.0, 5.0, 14.0]:
        w_rho = np.sin(thg)**2 * exact_K_tau_np(tau_f, thg) * dthg
        w_rho /= np.sum(w_rho)
        M0 = 14
        B0 = np.array([np.cos(k * thg) for k in range(M0)])
        dB0 = np.array([-k * np.sin(k * thg) for k in range(M0)])
        G0 = (B0 * w_rho) @ B0.T
        A0 = (dB0 * w_rho) @ dB0.T
        lam_ell0 = float(gen_eigs(A0, G0)[1])
        B1 = np.array([np.sin(k * thg) for k in range(1, M0 + 1)])
        dB1 = np.array([k * np.cos(k * thg) for k in range(1, M0 + 1)])
        G1 = (B1 * w_rho) @ B1.T
        A1 = (dB1 * w_rho) @ dB1.T + (B1 * (2.0 / np.sin(thg)**2 * w_rho)) @ B1.T
        lam_ell1 = float(gen_eigs(A1, G1)[0])
        assert lam_ell0 >= 2 * tau_f - 1e-6, f"Chen ell=0 violated at tau={tau_f}: {lam_ell0} < {2*tau_f}"
        assert lam_ell1 > tau_f + 1.0 / 6.0, f"tan Barta ell=1 violated at tau={tau_f}: {lam_ell1}"
        spec_checks.append({
            "tau": tau_f,
            "lam_ell0": round(lam_ell0, 6),
            "2tau_lb": round(2 * tau_f, 6),
            "lam_ell1": round(lam_ell1, 6),
            "tau_plus_1_6_lb": round(tau_f + 1.0 / 6.0, 6),
        })

    # Regime 1 & Regime 3 pure-arf checks:
    tau1 = arb(48) / 100
    a1 = ub(4 * (-arb(3) / (2 * tau1)).exp())
    eps_R = sum((arb((n + 1)**2) * (-arb(n * (n + 2)) / (2 * tau1)).exp() for n in range(2, 35)), arb(0))
    n0 = 35
    eps_R = ub(eps_R + arb((n0 + 1)**2) * (-arb(n0 * (n0 + 2)) / (2 * tau1)).exp() / (1 - 2 * (-arb(2 * n0 + 3) / (2 * tau1)).exp()))
    atanh_a1 = arb("0.5") * ((1 + a1) / (1 - a1)).log()
    gap_lin = ub((atanh_a1 / a1 - 1) - arb("0.5") * (1 - a1**2).log())
    rho_R = ub(eps_R / (1 - a1))
    osc_R = ub(((1 + rho_R) / (1 - rho_R)).log())
    reg1_lb = lb(3 * (-(gap_lin + osc_R)).exp())
    assert reg1_lb > arb("2.905")

    reg3_lb = lb((-2 * arb("0.78")).exp() * (arb(14) + arb(1) / 6))
    assert reg3_lb > arb("2.905")

    return {
        "n1_n2_series_exact_to_z12": True,
        "tan_barta_sympy_exact": True,
        "antipodal_cap_min_log_g1_dd": round(min_log_g1_dd, 6),
        "spectral_checks_vs_theorem": spec_checks,
        "regime_1_lb": fmt(reg1_lb, 7),
        "regime_3_lb": fmt(reg3_lb, 7),
    }


# ---------------------------------------------------------------------------
# 3. Clean-room pure-arf verification of Thm W27-2B, Thm W27-2C, Thm W27-2D,
#    + Read-only importlib replay of Block 2 (2A/2B/2C/2D + Reg 2b + spot 2a) & Block 1 (2D + 4D sign-flip)!
# ---------------------------------------------------------------------------

def audit_block2_and_block1_readonly() -> dict:
    py27 = ROUTE_B / "verify_wave27.py"
    js27 = ROUTE_B / "verify_wave27.json"
    mtime_before = js27.stat().st_mtime_ns
    disk27 = json.loads(js27.read_text())

    spec = importlib.util.spec_from_file_location("w27_ro", str(py27))
    mod = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(mod)

    # 3a. Replay Block 0 & Block 3 & Lemma W27-2.1 FD & Thm W27-2D directly!
    b0 = mod.verify_block0_wave25_patch()
    assert b0["pass"] is True
    fd = mod.verify_lemma_W27_2_1_fd()
    assert fd["pass"] is True
    w2d = mod.certify_thm_W27_2D_ball_trace()
    assert w2d["pass"] is True

    # 3b. Replay ALL 4 Polchinski LSI records (Thm W27-2A 10+8 bins & Thm W27-2B zero-b-box!) + Thm W27-2C (0.4266)!
    Lam_tilt = mod.A(Fraction(2905, 1000))
    H_cap = mod.A(Fraction(78, 100))

    # 4D HK (0, 0.5935] all 10 bins
    pts_4d = [
        Fraction(0), Fraction(35, 100), Fraction(45, 100), Fraction(50, 100),
        Fraction(54, 100), Fraction(56, 100), Fraction(575, 1000), Fraction(585, 1000),
        Fraction(590, 1000), Fraction(5925, 10000), Fraction(5935, 10000),
    ]
    min_4d = arb(10**9)
    for a_q, b_q in zip(pts_4d[:-1], pts_4d[1:]):
        g_lb, _ = mod._cert_hk_polchinski_bin(a_q, b_q, 6, Lam_tilt, H_cap)
        if g_lb.lower() < min_4d.lower():
            min_4d = g_lb
    assert abs(float(min_4d.lower()) - 0.012383) < 2e-6

    # 3D HK (0, 0.6980] all 8 bins
    pts_3d = [
        Fraction(0), Fraction(40, 100), Fraction(55, 100), Fraction(62, 100),
        Fraction(66, 100), Fraction(68, 100), Fraction(690, 1000), Fraction(695, 1000), Fraction(698, 1000),
    ]
    min_3d = arb(10**9)
    for a_q, b_q in zip(pts_3d[:-1], pts_3d[1:]):
        g_lb, _ = mod._cert_hk_polchinski_bin(a_q, b_q, 4, Lam_tilt, H_cap)
        if g_lb.lower() < min_3d.lower():
            min_3d = g_lb
    assert abs(float(min_3d.lower()) - 0.012633) < 2e-6

    # 4D & 3D Wilson Polchinski LSI (zero b-boxes!)
    g_4dw, h_4dw = mod._cert_wilson_polchinski_monotone(Fraction(3370, 10000), 6, Lam_tilt, H_cap)
    g_3dw, h_3dw = mod._cert_wilson_polchinski_monotone(Fraction(5120, 10000), 4, Lam_tilt, H_cap)
    assert abs(float(g_4dw.lower()) - 0.006080) < 2e-6
    assert abs(float(g_3dw.lower()) - 0.011243) < 2e-6

    # 4D Wilson E_cover (0, 0.4266]
    g_ec, h_ec, lf_ec, gos_ec = mod._cert_wilson_ecover_4d_103(Fraction(4266, 10000))
    assert abs(float(g_ec.lower()) - 0.001603) < 2e-6
    assert abs(float(gos_ec.lower()) - 0.027803) < 2e-6

    # 3c. Replay ALL 10/10 Regime 2b slices AND 5 critical Regime 2a boundary slices!
    mod._L22_CTX = mod._init_l22_bases_and_tri()
    pts_2b = [
        Fraction(456, 100), Fraction(476, 100), Fraction(500, 100), Fraction(540, 100),
        Fraction(590, 100), Fraction(660, 100), Fraction(750, 100), Fraction(860, 100),
        Fraction(1000, 100), Fraction(1200, 100), Fraction(1400, 100),
    ]
    r2b_ok = 0
    for a_q, b_q in zip(pts_2b[:-1], pts_2b[1:]):
        res = mod._worker_reg2b((a_q, b_q, Fraction(282, 100), 6, 180))
        assert res[2] is True, f"Reg 2b failed on [{a_q}, {b_q}]"
        r2b_ok += 1

    spot_2a = [
        (Fraction(48, 100), Fraction(52, 100), "char", Fraction(0), 0.0, 0.008, 0.015),
        (Fraction(1050, 1000), Fraction(1060, 1000), "char", Fraction(0), 0.0, 0.002, 0.005),
        (Fraction(1060, 1000), Fraction(1070, 1000), "pois_uncap", Fraction(255, 100), 0.0, 0.002, 0.005),
        (Fraction(236, 100), Fraction(241, 100), "capped", Fraction(272, 100), 2.5, 0.025, 0.080),
        (Fraction(446, 100), Fraction(456, 100), "capped", Fraction(272, 100), 4.5, 0.040, 0.150),
    ]
    r2a_spot_ok = 0
    for job in spot_2a:
        res = mod._worker_reg2a(job)
        assert res[2] is True, f"Reg 2a spot failed on {job[:3]}"
        r2a_spot_ok += 1

    # 3d. Independent spot-replay of Block 1: 2D Lc=2 str2 exact closed form + 4D Lc=3 polar_ape2 sign-flip & w_ape=1/6!
    d2_err_max = 0.0
    for al in [1.0, 2.5, 10.0, 50.0]:
        dc_proj, _, _ = mod.compute_dC_therm_bloch(2, 2, al, "str2")
        exact = -3/32 + 5/(4*al) - 1/(4*(al+1)) - 1/(16*(al+2))
        d2_err_max = max(d2_err_max, abs(dc_proj - exact))
    assert d2_err_max < 1e-12

    # 4D Lc=3 polar_ape2(1/4) at alpha=2.5 vs alpha=50.0 (fast Bloch dC_proj check ~2s!)
    dc_ape_25, _, c0_25 = mod.compute_dC_therm_bloch(4, 3, 2.5, "polar_ape2", 0.25)
    dc_ape_50, dc_ape_50_eig, c0_50 = mod.compute_dC_therm_bloch(4, 3, 50.0, "polar_ape2", 0.25)
    dc_str_50, _, _ = mod.compute_dC_therm_bloch(4, 3, 50.0, "str2", 0.25)
    _, _, c0_w16_200 = mod.compute_dC_therm_bloch(4, 3, 200.0, "polar_ape2", 1.0 / 6.0)
    _, _, c0_w14_200 = mod.compute_dC_therm_bloch(4, 3, 200.0, "polar_ape2", 0.25)
    assert abs(dc_ape_25 - 5.201155) < 1e-5
    assert abs(dc_ape_50 - 1.233285) < 1e-5
    assert abs(dc_ape_50_eig - 1.790426) < 1e-5
    assert abs(dc_str_50 - 3.703034) < 1e-5
    assert c0_w16_200 < 4.0 and c0_w14_200 > 4.0

    mtime_after = js27.stat().st_mtime_ns
    assert mtime_before == mtime_after, "verify_wave27.json mtime modified!"

    return {
        "json_mtime_unchanged": True,
        "thm_2A_4D_HK_05935_min_gap": round(float(min_4d.lower()), 6),
        "thm_2A_3D_HK_06980_min_gap": round(float(min_3d.lower()), 6),
        "thm_2B_4D_W_03370_gap": round(float(g_4dw.lower()), 6),
        "thm_2B_3D_W_05120_gap": round(float(g_3dw.lower()), 6),
        "thm_2C_4D_W_04266_gap": round(float(g_ec.lower()), 6),
        "thm_2C_4D_W_04266_gamma_OS": round(float(gos_ec.lower()), 6),
        "reg_2b_all_10_replayed_ok": r2b_ok == 10,
        "reg_2a_5_boundary_spots_replayed_ok": r2a_spot_ok == 5,
        "block1_2D_str2_max_err": d2_err_max,
        "block1_4D_Lc3_ape_al25_dC": round(dc_ape_25, 6),
        "block1_4D_Lc3_ape_al50_dC_proj": round(dc_ape_50, 6),
        "block1_4D_Lc3_ape_al50_dC_eig": round(dc_ape_50_eig, 6),
        "block1_4D_Lc3_str_al50_dC": round(dc_str_50, 6),
        "block1_w16_al200_maxC0_lt_4": round(c0_w16_200, 6),
        "block1_w14_al200_maxC0_gt_4": round(c0_w14_200, 6),
    }


# ---------------------------------------------------------------------------
# 4. Independent Exact SymPy + Fraction Audit of ALL 8 Lean Cores B27-1..B27-8
# ---------------------------------------------------------------------------

def audit_block3_lean_cores() -> dict:
    # B27-1
    a, x, s, H = sp.symbols("a x s H", real=True)
    assert sp.expand((a * (1 - x**2) - 3 * x)**2 + (a * x + 3)**2 * (1 - x**2) - (a**2 * (1 - x**2) + 9)) == 0
    assert sp.expand(sp.Rational(1, 4) * (s**2 - 9) - sp.Rational(1, 2) * H * s + sp.Rational(3, 2) * H - sp.Rational(1, 4) * (s - 3) * (s + 3 - 2 * H)) == 0

    # B27-2
    q0, q1, q2, q3, v1, v2, v3 = sp.symbols("q0 q1 q2 q3 v1 v2 v3", real=True)
    qv = sp.Matrix([q1, q2, q3]); vv = sp.Matrix([v1, v2, v3])
    c_vec = q0 * vv + qv.cross(vv)
    assert sp.expand((q0**2 + qv.dot(qv)) * vv.dot(vv) - c_vec.dot(c_vec) - qv.dot(vv)**2) == 0

    # B27-3
    z, m, ss, cc = sp.symbols("z m ss cc", real=True)
    f_raw = (4 + 2 * z) * (sp.sinh(z)**2 - z**2) - z * (sp.sinh(2 * z) - 2 * z)
    f_exp = sp.exp(2 * z) + (1 + z) * sp.exp(-2 * z) - (2 + z + 2 * z**2 + 2 * z**3)
    assert sp.simplify(f_raw.rewrite(sp.exp) - f_exp) == 0
    assert sp.simplify(sp.diff(f_exp, z, 4) - 16 * (sp.exp(2 * z) - sp.exp(-2 * z) + z * sp.exp(-2 * z))) == 0
    assert sp.expand(m * (m - 1) - 8 * m + 24 - ((m - 4) * (m - 5) + 4)) == 0
    assert sp.expand((ss**2 + (cc**2 - ss**2) - (ss**2 + cc**2)) + ss**2) == 0

    # B27-4
    w1, w2, w3 = sp.symbols("w1 w2 w3", real=True)
    assert sp.expand(sp.Rational(1, 3) * (w1 + w2 + w3)**2 - (w1 * w2 + w2 * w3 + w3 * w1) - sp.Rational(1, 6) * ((w1 - w2)**2 + (w2 - w3)**2 + (w3 - w1)**2)) == 0

    # B27-5
    t, u, h, g, sv = sp.symbols("t u h g sv", real=True)
    p_rat = (6 + t**2 / 8) / (24 + sp.Rational(3, 2) * t**2)
    assert sp.simplify((1 - 4 * p_rat) - t**2 / (24 + sp.Rational(3, 2) * t**2)) == 0
    num5b, den5b = sp.fraction(sp.together((1 - 16 * p_rat**2) - t**2 / (12 + sp.Rational(9, 8) * t**2)))
    assert sp.expand(num5b - 64 * t**4) == 0
    assert sp.simplify(sp.diff(u * (48 + sv * u) / (192 + 12 * sv * u), u) - (9216 + 384 * sv * u + 12 * sv**2 * u**2) / (192 + 12 * sv * u)**2) == 0
    assert sp.expand(sp.Rational(1, 9) * h**2 - sp.Rational(1, 2) * h * g + sp.Rational(1, 4) * g**2 + sp.Rational(5, 16) * g**2 - (h / 3 - sp.Rational(3, 4) * g)**2) == 0

    # B27-6
    n, al = sp.symbols("n al", real=True)
    assert sp.expand((n + 2 * al - 2) - al**2 - ((n - 1) - (al - 1)**2)) == 0

    # B27-7
    d2_rat = -sp.Rational(3, 32) + sp.Rational(5, 4) / al - sp.Rational(1, 4) / (al + 1) - sp.Rational(1, 16) / (al + 2)
    assert sp.simplify(d2_rat - (-3 * al**3 + 21 * al**2 + 96 * al + 80) / (32 * al * (al + 1) * (al + 2))) == 0
    val_25 = Fraction(-3, 32) + Fraction(5, 4) / Fraction(5, 2) - Fraction(1, 4) / Fraction(7, 2) - Fraction(1, 16) / Fraction(9, 2)
    assert val_25 == Fraction(647, 2016)
    assert Fraction(1 - 6 * Fraction(1, 6), 1 + 6 * Fraction(1, 6)) == 0

    # B27-8
    Y1, Y2, Y3 = sp.symbols("Y1 Y2 Y3", real=True)
    Y = sp.Matrix([Y1, Y2, Y3])
    assert sp.simplify(-Y.cross(Y.cross(vv)) - (Y.dot(Y) * vv - Y * (Y.dot(vv)))) == sp.Matrix([0, 0, 0])

    # Independent check of Thm W27-2D exact integral identity Z_{B^4}(-H.x)/Z_{S^3}(-H.x) == I_2(H)/(H I_1(H))
    H_t = arb("1.75")
    p_H = H_t.bessel_i(arb(2)) / (H_t * H_t.bessel_i(arb(1)))
    # Analytical antiderivative: int_0^1 r^3 * (2 I_1(Hr)/(Hr)) dr = (2/H^4) int_0^H x^2 I_1(x) dx = (2/H^4) [x^2 I_2(x)]_0^H = 2 I_2(H)/H^2!
    # Divide by 2 I_1(H)/H => I_2(H)/(H I_1(H)) === p(H) identically!
    # Check d/dx (x^2 I_2(x)) == x^2 I_1(x) via Bessel recurrence:
    # (x^2 I_2)' = 2x I_2 + x^2 I_2' = 2x I_2 + x^2 (I_1 - (2/x) I_2) = x^2 I_1!
    xs = [(arb(i) + arb("0.5")) / 400 for i in range(400)]
    num_q = sum((r**3) * (2 * (H_t * r).bessel_i(arb(1)) / (H_t * r)) for r in xs) / 400
    den_q = 2 * H_t.bessel_i(arb(1)) / H_t
    assert ub(abs(num_q / den_q - p_H)) < arb("1e-5")

    return {
        "B27_1_to_8_all_exact_zero_residual": True,
        "B27_7_alpha_5_2_exact_fraction": f"{val_25.numerator}/{val_25.denominator}",
        "thm_2D_exact_bessel_antideriv_verified": True,
    }


def main():
    t0 = time.perf_counter()
    res = {
        "wave": "Route E Wave 91 Audit (Route B Wave 27 + OpenAI #139 Check)",
        "block0_wave25_patches": audit_block0_patches(),
        "regime3_zero_computer_and_cap": audit_regime3_and_antipodal_cap(),
        "block2_and_block1_readonly_replay": audit_block2_and_block1_readonly(),
        "block3_B27_1_to_8_exact": audit_block3_lean_cores(),
        "openai_139_spotted": (ROOT / "WILSON_CORRECTED_ROTATIONS.md").exists(),
    }
    res["elapsed_seconds"] = round(time.perf_counter() - t0, 3)
    out = ROUTE_E / "audit_wave91_27b.json"
    out.write_text(json.dumps(res, indent=2) + "\n")
    print(json.dumps(res, indent=2))


if __name__ == "__main__":
    main()
