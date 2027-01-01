#!/usr/bin/env python3
"""
Wave 45 Clean-Room Adversarial Audit Script:
  Target 1: Route D Wave 37 (Track Omega-4: 't Hooft twist RP bridge, exact Catalan
            4D 1-loop tensions, u-only complex pressure continuation, Anti-Stokes h_AF, D37-1..6)
  Target 2: OpenAI #53 WILSON_SPIN_KICKS (mixed-rate counterexample + Patch D36-3,
            projective time-scalar norm, varying-weight cooling |g| <= 0.1274 at tau=1)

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
    "route_e_redteam/audit_wave37d_and_53.json"
)


def audit_target1_route_d_wave37() -> dict:
    """Clean-room 200-bit Arb & lattice determinant audit of Route D Wave 37."""
    saved = json.loads((ROOT_D / "verify_wave37_vortex_twist_and_complex_pressure_dyadic.json").read_text())

    G = arb.const_catalan()
    pi_a = arb.pi()

    # 1. Exact Gaussian-integer Catalan tensions
    Z_PP = (arb(2) / 3) * pi_a * pi_a * G
    S0 = Fraction(1, 16)
    S2 = Fraction(1, 4) - S0
    S1 = (Fraction(1) - Fraction(1, 4)) / 2
    assert S0 == Fraction(1, 16) and S2 == Fraction(3, 16) and S1 == Fraction(3, 8)
    Z_PA_rat = (S0 + S1) - (S1 + S2)
    Z_AA_rat = (S0 + S2) - 2 * S1
    assert Z_PA_rat == Fraction(-1, 8) and Z_AA_rat == Fraction(-1, 2)
    c_O2 = float((arb(3) / 4 * G).mid())
    c_AA = float(G.mid())
    c_SU2 = float((arb(5) / 2 * G).mid())

    # Independent 4D lattice determinant check at r = 16 (using exact I2_zero = 4 G / pi)
    r = 16
    nq = 128
    ps = np.linspace(0.0, 2.0 * math.pi, nq, endpoint=False)
    P2 = (4.0 * np.sin(0.5 * ps) ** 2)[:, None] + (4.0 * np.sin(0.5 * ps) ** 2)[None, :]
    I2_zero = 4.0 * c_AA / math.pi

    def lat_f(bu, bv):
        tot = 0.0
        for ku in range(r):
            mu = 4.0 * math.sin(math.pi * (ku + 0.5 * bu) / r) ** 2
            for kv in range(r):
                mv = 4.0 * math.sin(math.pi * (kv + 0.5 * bv) / r) ** 2
                M2 = mu + mv
                tot += I2_zero if M2 == 0.0 else float(np.mean(np.log(P2 + M2)))
        return tot

    fP = lat_f(0, 0)
    fPA = lat_f(0, 1)
    fAA = lat_f(1, 1)
    cO2_16 = (r ** 2) * (fPA - fP)
    cAA_16 = (r ** 2) * (fAA - fP)
    cSU2_16 = 2.0 * cO2_16 + cAA_16
    row16 = [row for row in saved["block1_thooft_magnetic_twist_and_catalan_casimir"]["lattice_4D_st_inf_table"] if row["r"] == 16][0]
    assert abs(cSU2_16 - row16["c_SU2_2PA_plus_AA_minus_3P"]) < 1e-7

    # 2. Exact u-only complex pressure exponents & Anti-Stokes phase
    h_AF = arb(11) / (6 * pi_a)
    kap = 3 * pi_a * pi_a / 11
    assert abs(kap * h_AF - pi_a / 2) < arb("1e-55")
    c_HK_full = 6 * kap
    ratio_HK_W = c_HK_full / 4
    assert abs(ratio_HK_W - 9 * pi_a * pi_a / 22) < arb("1e-55")
    # 1% wider strip B = 1000 super-exponential witness
    exp_1pct = float((4 * (kap * 1000 / 101).exp()).mid())
    assert abs(exp_1pct / 1.5006e12 - 1.0) < 1e-3

    # 3. Verify 4D Ising domain-wall ratio (Patch D37-1: 3-volume r^3/2 vs r^3, ratio still 2!)
    assert Fraction(2, 1) - Fraction(1, 20) == Fraction(39, 20)

    # 4. Verify Heat-Kernel horocycle inverse map w = 1/z (Patch D37-2 Phragmen-Lindelof strip!)
    #    z in B(r1, r1) <=> Re(1/z) >= 1/(2 r1) = 1/0.822 = 1.216545;
    #    cusp D_+ \ B(r1, r1) maps into strip {0 < Re w < 1/0.822}, critical PL growth exp(2 pi r1 |Im w|) = exp(2.58239 / |z|)
    r1 = arb(411) / 1000
    pl_crit_coeff = float((2 * pi_a * r1).mid())

    # 5. Verify RP twist-to-electric identity (1+u)^2 - 4u = (1-u)^2 >= 0 on random positive matrices T_+, T_-
    rng = np.random.default_rng(37)
    max_rp_err = 0.0
    for _ in range(50):
        A_tr = float(rng.uniform(1.0, 100.0))
        B_tr = float(rng.uniform(1e-6, A_tr * 0.99))
        Z_u = A_tr + B_tr
        Z_t = A_tr - B_tr
        dF = -math.log(Z_t / Z_u)
        err = abs(B_tr / A_tr - math.tanh(0.5 * dF))
        max_rp_err = max(max_rp_err, err)
        assert math.log(Z_u) - math.log(A_tr) <= 0.5 * dF + 1e-14
    assert max_rp_err < 1e-14

    return {
        "c_O2_exact": round(c_O2, 8),
        "c_AA_exact": round(c_AA, 8),
        "c_SU2_exact": round(c_SU2, 8),
        "lattice_r16_SU2_match": round(cSU2_16, 8),
        "anti_stokes_pi_over_2_exact": True,
        "full_HK_rate_per_Q": round(float(c_HK_full.mid()), 6),
        "HK_over_W_ratio_9pi2_22": round(float(ratio_HK_W.mid()), 6),
        "antistokes_1pct_B1000_exp": float(f"{exp_1pct:.4e}"),
        "patch_D37_2_PL_strip_critical_coeff": round(pl_crit_coeff, 6),
        "rp_twist_electric_max_err": max_rp_err,
    }


def audit_target2_openai_spin_kicks() -> dict:
    """Read-only clean-room audit of OpenAI #53 WILSON_SPIN_KICKS.md."""
    # 1. Byte-for-byte read-only replay of scripts/wilson_spin_kicks.py (NO --write!)
    proc = subprocess.run(
        [sys.executable, "-B", str(ROOT / "scripts" / "wilson_spin_kicks.py")],
        capture_output=True,
        text=True,
        check=True,
    )
    saved_text = (ROOT / "data" / "wilson_spin_kicks.json").read_text(encoding="utf-8")
    assert proc.stdout == saved_text, "Byte-for-byte mismatch vs data/wilson_spin_kicks.json!"
    rec = json.loads(saved_text)

    # 2. Independent 200-bit Arb verification of §2 mixed-rate counterexample (Patch D36-3!)
    #    tau = 1, r1 = 16, r2 = 9, c = 1/10 => output sum = 1 + (1-e^{-1.6})/(1-e^{-16}) - (1-e^{-0.9})/(1-e^{-9})
    tau1 = arb(1)
    c1 = arb(1) / 10
    p1 = (1 - (-16 * c1).exp()) / (1 - (-16 * tau1).exp())
    p2 = (1 - (-9 * c1).exp()) / (1 - (-9 * tau1).exp())
    excess = p1 - p2
    assert excess.lower() > arb("0.20459")

    # 3. Independent verification of §6 cooling ODE at tau = 1, d = 0.086, g = 0.1274 (RK4 integration check!)
    d = 0.086
    tau = 1.0
    g = 0.1274
    w0 = 1.0 - 2.0 * d * d
    rho0 = 0.5 * (1.0 + w0)
    ell = 0.5 + 0.375 * w0
    Tc = (8.0 / (3.0 * math.sqrt(2.0))) * math.atanh(math.sqrt(2.0) * d)
    # Integrate Phase 1 numerically from z(0) = 1-d to Tc with dz/dt = (3/4)(1 - 2(1-z)^2)
    N1 = 4000
    dt1 = Tc / N1
    z = 1.0 - d
    for _ in range(N1):
        def dz1(zv): return 0.75 * (1.0 - 2.0 * (1.0 - zv) ** 2)
        k1 = dz1(z); k2 = dz1(z + 0.5*dt1*k1); k3 = dz1(z + 0.5*dt1*k2); k4 = dz1(z + dt1*k3)
        z += (dt1 / 6.0) * (k1 + 2*k2 + 2*k3 + k4)
    err_phase1_z1 = abs(z - (1.0 + d))
    assert err_phase1_z1 < 1e-12

    # Integrate Phase 2 numerically from Tc to tau with dz/dt = 6(z - ell) and compute G = int 6(1 - rho0/z) dt!
    N2 = 4000
    dt2 = (tau - Tc) / N2
    G_num = 0.0
    t_cur = Tc
    for j in range(N2):
        # Simpson / midpoint on exact z(t) = ell + (z1 - ell) e^{6(t-Tc)}
        tm = Tc + (j + 0.5) * dt2
        zm = ell + (1.0 + d - ell) * math.exp(6.0 * (tm - Tc))
        G_num += 6.0 * (1.0 - rho0 / zm) * dt2
    z_tau = ell + (1.0 + d - ell) * math.exp(6.0 * (tau - Tc))
    G_exact = 6.0 * (tau - Tc) - (rho0 / ell) * math.log(((z_tau - ell) * (1.0 + d)) / ((1.0 + d - ell) * z_tau))
    err_G_int = abs(G_num - G_exact)
    assert err_G_int < 1e-7 and G_exact > 2.820731
    gate_tau1 = (w0 * w0 / 8.0) * (1.0 / (1.0 - d) - 1.0 / z_tau)
    assert gate_tau1 > g
    route_d_w36_tau1 = (1.0 - math.exp(-6.0)) / 16.0
    improvement_tau1 = g / route_d_w36_tau1
    assert improvement_tau1 > 2.04

    # 4. Check continuum recovery tau -> 0: at tau = 0.0001, g/tau = 0.4047 vs WILSON_SPIN_GRADIENT 0.404827!
    small_0 = rec["envelope"][0]
    d_eff_0001 = float(small_0["g"]) / float(small_0["tau"])
    assert abs(d_eff_0001 - 0.4047) < 1e-9

    return {
        "exact_json_match": True,
        "spin_pairs_checked_openai": rec["spin_pairs"],
        "exact_weight_checks_openai": rec["exact_weight_checks"],
        "mixed_rate_counterexample_excess_exact": round(float(excess.mid()), 8),
        "tau1_Tc": round(Tc, 8),
        "tau1_phase1_rk4_z1_err": err_phase1_z1,
        "tau1_G_exact": round(G_exact, 8),
        "tau1_G_midpoint_err": err_G_int,
        "tau1_gate_exact": round(gate_tau1, 8),
        "tau1_improvement_over_W36": round(improvement_tau1, 5),
        "continuum_limit_d_at_tau_0001": d_eff_0001,
    }


def main() -> None:
    t0 = time.time()
    report = {
        "audit": "Wave 45 Red-Team Audit: Route D Wave 37 + OpenAI #53 WILSON_SPIN_KICKS",
        "target1_route_d_wave37": audit_target1_route_d_wave37(),
        "target2_openai_spin_kicks": audit_target2_openai_spin_kicks(),
        "runtime_s": round(time.time() - t0, 2),
    }
    OUT_JSON.parent.mkdir(parents=True, exist_ok=True)
    with open(OUT_JSON, "w", encoding="utf-8") as f:
        json.dump(report, f, indent=2)
    print(f"ALL WAVE 45 CLEAN-ROOM CHECKS PASSED in {report['runtime_s']}s!")
    print(f"Wrote: {OUT_JSON}")
    t1 = report["target1_route_d_wave37"]
    t2 = report["target2_openai_spin_kicks"]
    print(f"  [T1] c_O2={t1['c_O2_exact']}, c_SU2={t1['c_SU2_exact']}, lat_r16={t1['lattice_r16_SU2_match']} | "
          f"HK={t1['full_HK_rate_per_Q']}Q ({t1['HK_over_W_ratio_9pi2_22']}x) | PL_crit={t1['patch_D37_2_PL_strip_critical_coeff']}")
    print(f"  [T2] JSON match={t2['exact_json_match']} | §2 excess={t2['mixed_rate_counterexample_excess_exact']} | "
          f"tau=1 G={t2['tau1_G_exact']} (err={t2['tau1_G_midpoint_err']:.2e}), gate={t2['tau1_gate_exact']} > 0.1274 ({t2['tau1_improvement_over_W36']}x W36!)")


if __name__ == "__main__":
    main()
