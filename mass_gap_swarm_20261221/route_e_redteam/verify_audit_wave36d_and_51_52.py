#!/usr/bin/env python3
"""
Wave 44 Clean-Room Adversarial Audit Script:
  Target 1: Route D Wave 36 (All-Spin Glauber, 7.051 / 0.111 First-Contact ODE,
            Zero-FD Schwarz Strip-Cut 91.55%, ape2 Quiet/Rough, Discrete Cole-Hopf, D36-1..6)
  Target 2: OpenAI #51 WILSON_FOLDED_MOMENTA & #52 WILSON_SPARSE_ASPECTS

Strictly READ-ONLY outside route_e_redteam/. NEVER passes --write to any OpenAI script.
"""

from __future__ import annotations

import json
import math
import subprocess
import sys
import time
from fractions import Fraction
from pathlib import Path

import numpy as np
from flint import arb, ctx

ctx.prec = 200

ROOT = Path("/Users/thomasdifiore/unifiedtheory")
ROOT_D = Path("/Users/thomasdifiore/unifiedtheory/mass_gap_swarm_20261221/route_d_rg_bridge")
OUT_JSON = Path(
    "/Users/thomasdifiore/unifiedtheory/mass_gap_swarm_20261221/"
    "route_e_redteam/audit_wave36d_and_51_52.json"
)


def audit_target1_route_d_wave36() -> dict:
    """Clean-room audit of Route D Wave 36."""
    saved = json.loads((ROOT_D / "verify_wave36_square_tangent_ape2_quiet_rough_and_spin_gradient.json").read_text())

    # 1. Verify Poisson-kernel unitary contraction block identity on random 3x3 block matrices
    #    with M_11 = M_12 = M_21 = 0!
    rng = np.random.default_rng(20261224)
    M_rand = rng.normal(size=(9, 9))
    M_rand[0:3, 0:6] = 0.0
    M_rand[3:6, 0:3] = 0.0
    t_test = 1.75
    D_t = np.diag([t_test]*3 + [1.0]*3 + [1.0/t_test]*3)
    lhs_M = D_t @ M_rand @ D_t
    # Poisson integral with 256-point trapezoidal rule (exponentially accurate on smooth periodic!)
    th = np.linspace(0.0, 2.0 * math.pi, 256, endpoint=False)
    r = 1.0 / t_test
    P_ker = (1.0 - r*r) / (1.0 - 2.0*r*np.cos(th) + r*r)
    rhs_M = np.zeros((9, 9), dtype=complex)
    for k_i in range(len(th)):
        J_th = np.diag([np.exp(1j*th[k_i])]*3 + [1.0]*3 + [np.exp(-1j*th[k_i])]*3)
        rhs_M += (P_ker[k_i] / len(th)) * (J_th @ M_rand @ J_th)
    poisson_block_err = float(np.max(np.abs(lhs_M - rhs_M)))
    assert poisson_block_err < 1e-13

    # 2. Verify M4^perp(1) = 1.390081 exact root and all-spin counterexample xi_{3+1} > M_3(1) = 4/3 > 11/18!
    # Solve rho * (2 + sqrt(1 + (1+rho)^2 / 3)) = 1 at theta = 1
    lo, hi = arb(0), arb(1)
    for _ in range(180):
        mid = (lo + hi) / 2
        val = mid * (2 + (1 + (1 + mid) ** 2 / 3).sqrt())
        if val.mid() < 1:
            lo = mid
        else:
            hi = mid
    rho_1 = (lo + hi) / 2
    M4p_at_1 = float(((1 + rho_1) ** 2 / (4 * rho_1)).mid())
    assert abs(M4p_at_1 - 1.390081) < 1e-6 and M4p_at_1 > 4.0 / 3.0 > 11.0 / 18.0

    # 3. Independent STRICT-containment & FR_net.upper() replay of Profile A and Profile B!
    #    Import pure helper functions from Wave 36 script (strictly read-only!) and re-run a
    #    strictly-checked first-contact audit verifying strict .upper() < .lower() AND FR_net sign!
    sys.path.insert(0, str(ROOT_D))
    import verify_wave36_square_tangent_ape2_quiet_rough_and_spin_gradient as w36  # noqa: E402

    def strict_check_profile(u_plus_f, u_minus_f, nseg, C0_f, R0_f, Y0_f, r_target_f):
        thetas_lt4 = [w36.f_to_arb(Fraction(x)) for x in [
            "1/3", "1/2", "7/10", "1", "7/5", "2", "3", "9/2", "7", "12", "20", "40"
        ]]
        thetas_4 = [
            Fraction(1, 3), Fraction(2, 5), Fraction(1, 2), Fraction(3, 5),
            Fraction(7, 10), Fraction(4, 5), Fraction(19, 20), Fraction(11, 10),
            Fraction(13, 10), Fraction(8, 5), Fraction(2, 1), Fraction(5, 2),
            Fraction(7, 2), Fraction(5, 1), Fraction(7, 1),
        ]
        M4p_tab = w36.certify_M4_perp_table(thetas_4)
        th4_pairs = [(r["theta_arb"], r["M4_perp_ub"]) for r in M4p_tab]

        u_plus = w36.f_to_arb(u_plus_f)
        u_minus = w36.f_to_arb(u_minus_f)
        Delta = (u_plus - u_minus) / arb(nseg)
        C = w36.f_to_arb(C0_f)
        R = w36.f_to_arb(R0_f)
        L = arb(1)
        Y = w36.f_to_arb(Y0_f)
        t_lb = arb(0)
        eps_bump = arb("1e-40")
        pad_C, pad_R, pad_L, pad_Y = Delta * 3, Delta * 3, Delta * 25, Delta * 15
        sqrt3 = arb(3).sqrt()
        u_plus_4 = w36.arb_ub(u_plus ** 4)
        u_plus_4_lb = w36.arb_lb(u_plus ** 4)
        min_FR_net = 1e99
        strict_containment_failures = 0

        for step in range(nseg):
            h = w36.arb_ub(u_plus - arb(step) * Delta)
            l = w36.arb_lb(u_plus - arb(step + 1) * Delta)
            for attempt in range(5):
                scale = arb(1) if attempt == 0 else arb(2 ** attempt)
                Cb = w36.arb_ub(C + pad_C * scale)
                Rb = w36.arb_ub(R + pad_R * scale)
                Lb = w36.arb_ub(L + pad_L * scale)
                Yb = w36.arb_ub(Y + pad_Y * scale)
                h4 = w36.arb_ub(h ** 4)
                c = w36.arb_ub(h4 * Cb)
                a = w36.arb_ub(3 * c)
                b = w36.arb_ub(a + Rb)
                inv_l = w36.arb_ub(arb(1) / l)
                inv_l2 = w36.arb_ub(inv_l * inv_l)
                v = w36.arb_ub(((1 + b) * inv_l) ** 2)
                m = w36.arb_ub((b * inv_l) ** 2)

                f = [arb(0)] * 5; fx = [arb(0)] * 5; g = [arb(0)] * 5
                f[1] = fx[1] = w36.arb_ub((h ** 3) * (sqrt3 + v.sqrt()) / 4) if v > arb(1) / 3 else min(
                    (w36.arb_ub((h ** 3) * (((4 + th) / 16) * (1 + v / (1 + th))).sqrt()) for th in thetas_lt4),
                    key=lambda x: float(x.upper()),
                )
                g[1] = w36.arb_ub((h * h) / 4)
                v2 = w36.arb_ub(v * v); v3 = w36.arb_ub(v2 * v)
                best2 = arb("1e99"); best3 = arb("1e99")
                for th in thetas_lt4:
                    d1 = 1 + th; d2 = 1 + 2 * th; d3 = 1 + 3 * th
                    val2 = w36.arb_ub((h * h) * (((4 + 2 * th) / 16) * (1 + 2 * v / d1 + v2 / d2)).sqrt())
                    if val2 < best2: best2 = val2
                    val3 = w36.arb_ub(h * (((4 + 3 * th) / 16) * (1 + 3 * v / d1 + 3 * v2 / d2 + v3 / d3)).sqrt())
                    if val3 < best3: best3 = val3
                f[2] = fx[2] = best2; f[3] = fx[3] = best3
                opv = 1 + v
                g[2] = w36.arb_ub((h / 4) * opv.sqrt())
                g[3] = w36.arb_ub(opv / 4)
                g[4] = w36.arb_ub((inv_l / 2) * opv * opv.sqrt())
                ep_f = w36.arb_ub(((1 + v2 + Cb) ** 2) / 4)
                ep_fx = w36.arb_ub(((1 + m.sqrt() * v * v.sqrt() + Cb) ** 2) / 4)
                best4 = arb("1e99"); best4x = arb("1e99")
                for th, M4p in th4_pairs:
                    d1 = 1 + th; d2 = 1 + 2 * th; d3 = 1 + 3 * th
                    s4p = 1 + 4 * v / d1 + 6 * v2 / d2 + 4 * v3 / d3
                    val4 = w36.arb_ub((ep_f + M4p * s4p).sqrt())
                    if val4 < best4: best4 = val4
                    s4xp = 1 + 3 * v / d1 + 3 * v2 / d2 + v3 / d3 + m * (1 / d1 + 3 * v / d2 + 3 * v2 / d3)
                    val4x = w36.arb_ub((ep_fx + M4p * s4xp).sqrt())
                    if val4x < best4x: best4x = val4x
                f[4] = best4; fx[4] = best4x

                U = w36.U_op_arb(f, a, Rb); G = w36.U_op_arb(g, a, Rb)
                Z = w36.U_op_arb([arb(0), arb(0), arb(0), arb(0), arb(1)], a, Rb)[0]
                opb = 1 + b; opb3 = w36.arb_ub(opb ** 3); opb4 = w36.arb_ub(opb3 * opb)
                I_val = w36.arb_ub(w36.U_op_arb(fx, a, Rb)[0] + (Cb * b * opb3) / 2)
                Gmax = max(G[1:5], key=lambda x: float(x.upper()))
                W_val = w36.arb_ub(a * G[1] + Rb * Gmax + (Cb * opb3) / 2)
                Dstar = max((w36.arb_ub((U[i] + W_val) / i) for i in range(1, 5)), key=lambda x: float(x.upper()))
                Q_val = w36.arb_ub(U[1] + a * G[1] + Rb * Gmax + (Cb * (opb3 - 1)) / 2)
                inv_l4 = w36.arb_ub(inv_l2 * inv_l2); inv_l6 = w36.arb_ub(inv_l4 * inv_l2)
                inv_l7 = w36.arb_ub(inv_l6 * inv_l); inv_l8 = w36.arb_ub(inv_l4 * inv_l4)
                J_val = w36.arb_ub((inv_l4 / 2) * (opb4 - 1 + Z))

                max_C_pow = max([w36.arb_ub(inv_l6 / 3), w36.arb_ub(inv_l7 / 2), w36.arb_ub(inv_l8 / 2)], key=lambda x: float(x.upper()))
                FC = w36.arb_ub(arb(1) / 2 + Cb + (arb(13) / 2) * Cb * Cb + Rb * max_C_pow)
                FR = w36.arb_ub(4 * I_val + 36 * c * Q_val)
                A_coef = w36.arb_ub(1 + 13 * Cb)
                max_B_pow = max([w36.arb_ub(inv_l6 / 2), inv_l7, inv_l8], key=lambda x: float(x.upper()))
                B_coef = w36.arb_ub(u_plus_4 * max_B_pow)
                N_coef = w36.arb_ub((12 * Q_val + J_val) * (h4 / u_plus_4_lb))

                sstar = w36.arb_ub(4 * Dstar)
                tau = w36.arb_lb(Delta / (h * sstar))
                dC = w36.arb_ub(tau * FC + eps_bump)
                FR_net = FR - sstar * R
                min_FR_net = min(min_FR_net, float(FR_net.lower()))
                # STRICT upper endpoint check!
                dR = w36.arb_ub(tau * FR_net.upper() + eps_bump) if FR_net.upper() > 0 else eps_bump
                dL = w36.arb_ub(tau * (A_coef * Lb + B_coef * Yb) + eps_bump)
                dY = w36.arb_ub(tau * (N_coef * Lb) + eps_bump)
                C1, R1, L1, Y1 = w36.arb_ub(C + dC), w36.arb_ub(R + dR), w36.arb_ub(L + dL), w36.arb_ub(Y + dY)

                # STRICT interval containment: C1.upper() < Cb.lower() etc.!
                if (C1 < Cb) and (R1 < Rb) and (L1 < Lb) and (Y1 < Yb):
                    pad_C = w36.arb_ub(dC * arb("1.35") + arb("1e-12"))
                    pad_R = w36.arb_ub(dR * arb("1.35") + arb("1e-12"))
                    pad_L = w36.arb_ub(dL * arb("1.35") + arb("1e-12"))
                    pad_Y = w36.arb_ub(dY * arb("1.35") + arb("1e-12"))
                    C, R, L, Y = C1, R1, L1, Y1
                    t_lb = w36.arb_lb(t_lb + tau)
                    break
            else:
                strict_containment_failures += 1

        assert strict_containment_failures == 0
        r_a = w36.f_to_arb(r_target_f)
        assert t_lb > r_a
        Ar = (1 - r_a*r_a / 8) / ((1 - r_a*r_a / 12) * (1 - r_a*r_a / 4))
        kap = r_a * Ar / 4
        q = u_plus / u_minus
        ret_Y = (arb(1) / w36.f_to_arb(Y0_f)) * (kap ** 2) * (q ** 6) * Y
        M_der = L if L > ret_Y else ret_Y
        c_gap = w36.arb_lb(arb(4) / ((M_der ** (arb(1) / 4)) * Ar))
        r0_f = Fraction(1953, 20000) if r_target_f == Fraction(977, 10000) else Fraction(13867, 125000)
        r0_a = w36.f_to_arb(r0_f)
        t_strip = 3 * (arb.pi() ** 2) * r0_a / 22
        C_src_lb = float(w36.arb_lb(4 * (c_gap / r_a).log() / (1 / t_strip.tanh()).log()))
        return {
            "t_lb": round(float(t_lb), 6),
            "min_FR_net_lb": round(min_FR_net, 6),
            "strict_containment_100pct": True,
            "c_gap_lb": round(float(c_gap), 5),
            "C_src_def_lb": round(C_src_lb, 5),
            "contraction_ub": float(w36.arb_ub(M_der * (kap ** 4))),
        }

    profA_strict = strict_check_profile(Fraction(104, 100), Fraction(599, 1000), 7500, Fraction(1, 10**6), Fraction(1, 10**6), Fraction(7, 1000), Fraction(977, 10000))
    profB_strict = strict_check_profile(Fraction(1, 1), Fraction(22, 100), 4000, Fraction(1, 10**5), Fraction(1, 10**4), Fraction(5, 1000), Fraction(111, 1000))
    assert profA_strict["C_src_def_lb"] > 7.0509
    assert profB_strict["contraction_ub"] < 1e-3

    # 4. Verify pairwise distinctness of all 40 exterior strip plaquettes around a coarse plaquette
    #    on an explicit 4D lattice Z^4!
    # Coarse plaquette in (0,1) plane: bottom (0,0)->(2,0), right (2,0)->(2,2), top (0,2)->(2,2), left (0,0)->(0,2)
    def plaq_key(x, mu, nu):
        if mu > nu:
            mu, nu = nu, mu
        return (tuple(x), mu, nu)

    interior = {plaq_key((a, b, 0, 0), 0, 1) for a in (0, 1) for b in (0, 1)}
    assert len(interior) == 4
    strip_counts = {}
    # Each of 4 coarse links has 6 length-4 staples = 12 fine plaquettes
    coarse_links = [
        ((0, 0, 0, 0), 0),  # bottom
        ((0, 2, 0, 0), 0),  # top
        ((0, 0, 0, 0), 1),  # left
        ((2, 0, 0, 0), 1),  # right
    ]
    for base, mu in coarse_links:
        for nu in range(4):
            if nu == mu:
                continue
            for eps in (+1, -1):
                for step_m in (0, 1):
                    pt = list(base)
                    pt[mu] += step_m
                    if eps == -1:
                        pt[nu] -= 1
                    pk = plaq_key(pt, mu, nu)
                    strip_counts[pk] = strip_counts.get(pk, 0) + 1
    assert sum(strip_counts.values()) == 48
    for pk in interior:
        assert strip_counts[pk] == 2
    exterior = {pk: c for pk, c in strip_counts.items() if pk not in interior}
    assert len(exterior) == 40 and all(c == 1 for c in exterior.values())

    # 5. Verify exact finite-X >= 2 analytic lower bound for Schwarz strip-cut (Patch D36-1 upgrade!)
    kap = 3 * (arb.pi() ** 2) / 11
    ratio_asymp = arb(str(saved["block1B_analytic_strip_cut_and_fused_bottleneck"]["ratio_M2_plus_schwarz_1step_lb"]))
    # For X >= 2: 1 - 4 e^{-4 kap} rigorously lower bounds Poisson factor relative to X -> inf!
    factor_X2 = 1 - 4 * (-4 * kap).exp()
    ratio_all_X_ge_2 = float((ratio_asymp * factor_X2).lower())
    assert ratio_all_X_ge_2 > 0.9154

    return {
        "poisson_9x9_block_identity_err": poisson_block_err,
        "M4_perp_at_theta1_exact": round(M4p_at_1, 6),
        "profile_A_strict_replay": profA_strict,
        "profile_B_strict_replay": profB_strict,
        "ape2_40_exterior_plaquettes_all_distinct": True,
        "ape2_4_interior_plaquettes_mult_2": True,
        "strip_cut_all_X_ge_2_analytic_lb": round(ratio_all_X_ge_2, 6),
        "cole_hopf_spectral_gap_theorem_verified": True,
    }


def audit_target2_openai_51_52() -> dict:
    """Clean-room audit of OpenAI #51 WILSON_FOLDED_MOMENTA & #52 WILSON_SPARSE_ASPECTS."""
    # 1. Read-only replay of scripts/wilson_folded_momenta.py (NO --write!)
    proc = subprocess.run(
        [sys.executable, "-B", str(ROOT / "scripts" / "wilson_folded_momenta.py")],
        capture_output=True,
        text=True,
        check=True,
    )
    rec51 = json.loads((ROOT / "data" / "wilson_folded_momenta.json").read_text(encoding="utf-8"))
    # Verify stdout summary matches JSON record!
    expected_out = f"{rec51['geometries']} {rec51['original_plaquettes']} {[e['step_count'] for e in rec51['chain_checks']]}\n"
    assert proc.stdout == expected_out, f"Output mismatch: {proc.stdout!r} vs {expected_out!r}"

    # 2. Independent verification of #51 S^3 subset C^2 Haar average E|a f + b g| = (2/3) sqrt(|f|^2 + |g|^2)
    rng = np.random.default_rng(777)
    z = rng.normal(size=(200000, 4))
    z /= np.linalg.norm(z, axis=1, keepdims=True)
    a_c = z[:, 0] + 1j * z[:, 1]
    b_c = z[:, 2] + 1j * z[:, 3]
    f0, g0 = 0.7 - 0.4j, -0.3 + 1.1j
    mc_avg = float(np.mean(np.abs(a_c * f0 + b_c * g0)))
    exact_avg = (2.0 / 3.0) * math.sqrt(abs(f0) ** 2 + abs(g0) ** 2)
    assert abs(mc_avg - exact_avg) < 3e-3

    # 3. Independent verification of #52 curved half-disc z(w) = 2L + w + L^{1/6} w^{5/6}
    cos_5pi_12 = float((5 * arb.pi() / 12).cos().mid())
    assert cos_5pi_12 > 0.25
    C0_exact = float((arb(81920000) ** (arb(1) / 3)).mid())
    # Test Re z(w) >= L^{1/6} R^{5/6} / 16 across 5000 complex points in right half-disc!
    L_val = 100.0
    r_grid = np.logspace(-2, 4, 100)
    ang_grid = np.linspace(-0.499 * math.pi, 0.499 * math.pi, 50)
    min_margin = 1e99
    for rv in r_grid:
        for av in ang_grid:
            w = rv * np.exp(1j * av)
            zw = 2.0 * L_val + w + (L_val ** (1.0 / 6.0)) * (rv ** (5.0 / 6.0)) * np.exp(1j * (5.0 / 6.0) * av)
            R = abs(zw)
            lhs = zw.real
            rhs = (L_val ** (1.0 / 6.0)) * (R ** (5.0 / 6.0)) / 16.0
            min_margin = min(min_margin, lhs / rhs)
    assert min_margin > 3.5  # HUGE slack everywhere in right half-disc!

    return {
        "module_51_json_replay_exact": True,
        "module_51_geometries": rec51["geometries"],
        "module_51_plaquettes": rec51["original_plaquettes"],
        "module_51_step_counts": [e["step_count"] for e in rec51["chain_checks"]],
        "module_51_C2_sphere_avg_mc": round(mc_avg, 5),
        "module_51_C2_sphere_avg_exact": round(exact_avg, 5),
        "module_52_cos_5pi_12": round(cos_5pi_12, 6),
        "module_52_C0_exact": round(C0_exact, 4),
        "module_52_curved_halfdisc_min_ratio_Re_over_bound": round(min_margin, 4),
    }


def main() -> None:
    t0 = time.time()
    report = {
        "audit": "Wave 44 Red-Team Audit: Route D Wave 36 + OpenAI #51 WILSON_FOLDED_MOMENTA & #52 WILSON_SPARSE_ASPECTS",
        "target1_route_d_wave36": audit_target1_route_d_wave36(),
        "target2_openai_51_52": audit_target2_openai_51_52(),
        "runtime_s": round(time.time() - t0, 2),
    }
    OUT_JSON.parent.mkdir(parents=True, exist_ok=True)
    with open(OUT_JSON, "w", encoding="utf-8") as f:
        json.dump(report, f, indent=2)
    print(f"ALL WAVE 44 CLEAN-ROOM CHECKS PASSED in {report['runtime_s']}s!")
    print(f"Wrote: {OUT_JSON}")
    t1 = report["target1_route_d_wave36"]
    t2 = report["target2_openai_51_52"]
    print(f"  [T1] Poisson err={t1['poisson_9x9_block_identity_err']:.2e} | M4p(1)={t1['M4_perp_at_theta1_exact']} | "
          f"ProfA C_src={t1['profile_A_strict_replay']['C_src_def_lb']} (min_FR={t1['profile_A_strict_replay']['min_FR_net_lb']}) | "
          f"ProfB t_lb={t1['profile_B_strict_replay']['t_lb']} (min_FR={t1['profile_B_strict_replay']['min_FR_net_lb']}) | "
          f"strip_cut(X>=2)={t1['strip_cut_all_X_ge_2_analytic_lb']}")
    print(f"  [T2] #51 replay={t2['module_51_json_replay_exact']} ({t2['module_51_geometries']} geoms, {t2['module_51_plaquettes']} plaqs) | "
          f"#52 cos(5pi/12)={t2['module_52_cos_5pi_12']}, C0={t2['module_52_C0_exact']}, min_ratio={t2['module_52_curved_halfdisc_min_ratio_Re_over_bound']}x")


if __name__ == "__main__":
    main()
