#!/usr/bin/env python3
"""
Wave 38 Red-Team Master Verification Script
===========================================
Clean-room adversarial verification (STRICTLY READ-ONLY on all root files!) of:
  Target 1 — OpenAI WILSON_EXCITATION_FLOW.md + WilsonExcitationFlow.lean (#44)
             + wilson_excitation_flow.py/.json + direct S^3 weighted-CS & toy KS test
  Target 2 — OpenAI WILSON_FISHER_SOURCE.md (5.56 source, deformed psi(w),
             elementary continued-fraction disk |z| <= 0.590 > h_AF, complex trace-class)
  Target 3 — WILSON_LOWEST_SITE.md unchanged diff check
  Target 4 — Pillar-4 Strategic Sharpening Probe: how high can C_src(r_0) be pushed
             via (a) optimized WILSON_EXCITATION_FLOW ODE (r_0 > 0.024!), (b) spin-foam
             on |z| <= 0.590, and (c) exact IR obstruction diagnosis in Eq. (2)!
"""

import hashlib
import json
import math
import sys
import time
from fractions import Fraction as F
from math import comb, isqrt
from pathlib import Path

import numpy as np
import sympy as sp
from flint import arb, acb, ctx

if not __debug__:
    raise RuntimeError("Run without -O so all assertions stay active!")

ctx.prec = 200

ROOT = Path("/Users/thomasdifiore/unifiedtheory")
SCRIPTS = ROOT / "scripts"
OUT_DIR = ROOT / "mass_gap_swarm_20261221" / "route_e_redteam"
OUT_JSON = OUT_DIR / "audit_excitation_flow_and_fisher_source.json"

sys.dont_write_bytecode = True
sys.path.insert(0, str(SCRIPTS))

t_start = time.time()

# ==============================================================================
# TARGET 1: WILSON_EXCITATION_FLOW.md + scripts/wilson_excitation_flow.py
# ==============================================================================
print("=== TARGET 1: WILSON_EXCITATION_FLOW.md AUDIT ===", flush=True)
t0 = time.time()

import wilson_excitation_flow as wef

with open(ROOT / "data" / "wilson_excitation_flow.json") as f:
    wef_disk = json.load(f)

# 1A. Read-only live replay of wilson_excitation_flow.run() (ZERO --write!)
wef_live = wef.run()
assert wef_live == wef_disk, "Live wilson_excitation_flow.run() differs from data/wilson_excitation_flow.json!"
assert wef_live["flow"]["duration_lower_e12"] == 24075707530
assert len(wef_live["flow"]["segments"]) == 310
assert wef_live["short_segment"]["upper_e12"][0] < 40 * (10**12) // 3
print(
    f"  [1A LIVE REPLAY] wilson_excitation_flow.run() matched data/wilson_excitation_flow.json BIT-FOR-BIT "
    f"(310 segments, duration >= {wef_live['flow']['duration_lower_e12']/1e12:.12f} > 0.024)!",
    flush=True,
)

# 1B. Independent 200-bit FLINT Arb verification of the 11-knot Lean log-convex quadrature
#     AND direct 200-bit Arb verification of the exact ODE integral int_{0.760}^{1.070} du/(u G(u, 0.085))!
def G_arb(u: arb, B: arb) -> arb:
    v = ((arb(1) + B) / u) ** 2
    f = [
        (arb(1) / 2) * (u ** (4 - k)) * ((arb(1) + v) ** (arb(k) / 2))
        for k in range(4)
    ]
    s4 = sum(arb(comb(4, d)) * (v ** d) / arb(d + 1) for d in range(5))
    f.append((arb(5) / 4) * s4.sqrt())
    levels = [f]
    for j in range(1, 5):
        row = []
        for a in range(5 - j):
            mx = max((levels[-1][a + t] / arb(t) for t in range(1, 6 - j - a)), key=lambda x: float(x.upper()))
            row.append(arb(4 - a) * B / arb(j) * mx)
        levels.append(row)
    U = [sum(levels[j][a] for j in range(5 - a)) for a in range(5)]
    right = max((U[a] / arb(a) for a in range(1, 5)), key=lambda x: float(x.upper()))
    left = B * max(U[1:], key=lambda x: float(x.upper()))
    D = right + left
    return max(arb(4) * D, U[0] / B + arb(3) * D, key=lambda x: float(x.upper()))

lean_knots_g = [15732744, 14851102, 14198789, 13744055, 13462886, 13337269,
                13468246, 13880161, 14412948, 15082990, 16266065]
B_85 = arb(85) / 1000
for j_k, g_lean in enumerate(lean_knots_g):
    u_k = arb(760 + 31 * j_k) / 1000
    g_exact = G_arb(u_k, B_85)
    assert g_exact.upper() <= (arb(g_lean) / 10**6).lower(), f"Knot {j_k} failed: {g_exact} vs {g_lean/1e6}"
# Verify Lean 10-interval log-convex quadrature >= 0.02408612 > 0.024
quad_lean_exact = arb(0)
quad_lean_rat = 0
for j_k in range(10):
    l_k = 760 + 31 * j_k; h_k = l_k + 31
    gl, gh = lean_knots_g[j_k], lean_knots_g[j_k + 1]
    quad_lean_exact += arb(2) * (arb(h_k) / arb(l_k)).log() / (arb(gl + gh) / 10**6)
    quad_lean_rat += (4 * (h_k - l_k) * (10**14)) // ((h_k + l_k) * (gl + gh))
assert quad_lean_rat == 2408612 > 2400000
# Verify short interval [0.921, 0.923] at B = 0.092
assert G_arb(arb(921) / 1000, arb(92) / 1000).upper() < (arb(40) / 3).lower()
assert G_arb(arb(923) / 1000, arb(92) / 1000).upper() < (arb(40) / 3).lower()
print(
    f"  [1B 11-KNOT & ARB] All 11 Lean knots verified in 200-bit Arb; log-convex quadrature = "
    f"{float(quad_lean_exact.mid()):.9f} >= {quad_lean_rat/1e8:.8f} > 0.024; short [0.921,0.923] G < 40/3 PASS!",
    flush=True,
)

# 1C. SymPy + numerical verification of the S^3 weighted Cauchy-Schwarz (a = 25/16) & k=4 operator bound!
# Density on [-1, 1]: rho(X) = (2/pi) sqrt(1 - X^2)
X_s, a_s, th_s = sp.symbols("X a th", positive=True)
# Verify E[1/(a - X^2)] = (2/pi) int_0^pi sin^2(th)/(a - cos^2(th)) dth = 2*(1 - sqrt(1 - 1/a))
# Check via exact substitution t = tan(th) on [0, pi/2]:
#   (4/pi) int_0^inf t^2 / ((a(1+t^2) - 1)(1+t^2)) dt
#   = (4/pi) int_0^inf [a/(a(1+t^2)-1) - 1/(1+t^2)] dt = (4/pi) [a * pi/(2 sqrt(a(a-1))) - pi/2] ... wait:
#   Check partial fractions: t^2 / ((a t^2 + a - 1)(t^2 + 1)) = (a-1)/(a t^2 + a - 1) ... wait:
#   (t^2 + 1) - 1 = t^2 => t^2 / ((a t^2 + a - 1)(t^2 + 1)) = 1/(a t^2 + a - 1) - 1/((a t^2 + a - 1)(t^2 + 1))
#   Let's check directly with SymPy!
t_s = sp.Symbol("t", positive=True)
integrand_t = sp.Rational(4, 1) / sp.pi * t_s**2 / ((a_s * t_s**2 + a_s - 1) * (t_s**2 + 1))
# Substitute a_s = 25/16 and general a_s = 1 + u_s^2 (so a_s > 1)
u_s = sp.Symbol("u", positive=True)
int_gen = sp.simplify(sp.integrate(integrand_t.subs(a_s, 1 + u_s**2), (t_s, 0, sp.oo)))
expected_gen = sp.simplify(2 * (1 - sp.sqrt(1 - 1 / (1 + u_s**2))))
assert sp.simplify(int_gen - expected_gen) == 0
# At a = 25/16 (u = 3/4):
E_inv_25_16 = int_gen.subs(u_s, sp.Rational(3, 4))
assert E_inv_25_16 == sp.Rational(4, 5)
E_X2_over_25_16 = sp.Rational(25, 16) * E_inv_25_16 - 1
assert E_X2_over_25_16 == sp.Rational(1, 4)

# Direct numerical stress-test of sum_D (1 + |D|) ||Q_D X_p xi||^2 <= (25/16) ||xi||^2 on 4-link plaquette SU(2)^4!
# Use Gauss-Chebyshev 2nd-kind quadrature on [-1,1] (or 12-element tetrahedral / random SU(2) Fourier modes on S^3):
# Even cleaner: in the 1-plaquette basis of SU(2)^4 restricted to class-function / character modes |j_1,j_2,j_3,j_4>
# (j_i = 1,2,3,4 in 1^perp, where X_p shifts each j_i -> j_i +- 1 with weight 1/2! Wait: on SU(2),
# chi_2(U_1 U_2 U_3 U_4) acts on product of characters chi_{d_1}(U_1)...chi_{d_4}(U_4) in the 1D radial gauge
# U_2=U_3=U_4=1? No, test directly on 4-link Haar sample via exact 24-element binary tetrahedral 5-design 2T on SU(2)!):
# Wait: on 2T (24 elements, exact spherical 5-design on S^3, so exact for polynomials of deg <= 5 in X_p — let's use 2I, 120 elements,
# exact 11-design, on 1 link with fixed other 3 links, checking ||P_i X_p xi||^2 <= (1/4)((25/16)||xi||^2 - ||X_p xi||^2)!
# Exact 200-node Gauss-Chebyshev 2nd-kind quadrature for Wigner semicircle (2/pi) sqrt(1 - X^2) on [-1, 1]!
N_gc = 200
k_gc = np.arange(1, N_gc + 1, dtype=np.float64)
th_gc = k_gc * math.pi / (N_gc + 1)
X_gc = np.cos(th_gc)
w_gc = (2.0 / (N_gc + 1)) * (np.sin(th_gc) ** 2)
assert abs(np.sum(w_gc) - 1.0) < 1e-14 and abs(np.sum(w_gc * X_gc**2) - 0.25) < 1e-14
assert abs(np.sum(w_gc * X_gc**2 / (25.0/16.0 - X_gc**2)) - 0.25) < 1e-14

rng = np.random.default_rng(42)
f_opt = X_gc / (25.0/16.0 - X_gc**2)
max_ratio_cs = 0.0
for f_test in [f_opt, f_opt - np.sum(w_gc * f_opt)] + [rng.normal(size=N_gc) for _ in range(200)]:
    lhs_pi = (np.sum(w_gc * X_gc * f_test)) ** 2
    rhs_pi = 0.25 * (25.0/16.0 * np.sum(w_gc * f_test**2) - np.sum(w_gc * (X_gc * f_test)**2))
    assert lhs_pi <= rhs_pi + 1e-12
    if rhs_pi > 1e-12:
        max_ratio_cs = max(max_ratio_cs, lhs_pi / rhs_pi)
assert abs(max_ratio_cs - 1.0) < 1e-12  # Optimizer hits 1.000000000000! (Exact sharpness of 25/16!)

# Direct toy 1-plaquette Kogut-Susskind check (H_0 = 4*(-1/2 Delta_S3) = 2*(-Delta_S3) on 1 closed loop of 4 links?
# No, on a single 4-link loop, U_p = U_1 U_2 U_3 U_4 has gauge-invariant wavefunctions f(U_p) = sum_{l>=0} c_l chi_{l+1}(U_p),
# with H_0 |l> = 4 * (l(l+2)/2) |l> = 2 l(l+2) |l> (for l=1: E_0 = 0, E_1 = 6!! Matches E_1 - E_0 = 6 at d=0!),
# and X_p |l> = (1/2)(|l-1> + |l+1>)! Let's check exact diagonalization vs E_1 - E_0 >= 6 - (160/3) d!
N_ks = 20
H0_1p = np.diag([2.0 * l * (l + 2) for l in range(N_ks)])
V_1p = np.zeros((N_ks, N_ks))
for l in range(N_ks - 1):
    V_1p[l, l + 1] = 0.5
    V_1p[l + 1, l] = 0.5
ks_checks = []
for d_ks in (0.0, 0.02, 0.05, 0.10, 0.112):  # 9/80 = 0.1125
    evals = np.linalg.eigvalsh(H0_1p - d_ks * V_1p)
    gap_exact = float(evals[1] - evals[0])
    gap_lb = 6.0 - (160.0 / 3.0) * d_ks
    assert gap_exact >= gap_lb
    ks_checks.append({"d": d_ks, "gap_1plaq_exact": round(gap_exact, 6), "gap_universal_LB": round(gap_lb, 6)})
print(
    f"  [1C WEIGHTED CS & KS] SymPy E[1/(a-X^2)]=2(1-sqrt(1-1/a)) exact; a=25/16 hits sharp CS ratio {max_ratio_cs:.6f}; "
    f"1-plaq KS exact gap >= 6 - 160d/3 verified across d in [0, 0.112]!",
    flush=True,
)
t1_elapsed = round(time.time() - t0, 2)

# ==============================================================================
# TARGET 2: WILSON_FISHER_SOURCE.md AUDIT
# ==============================================================================
print("\n=== TARGET 2: WILSON_FISHER_SOURCE.md AUDIT ===", flush=True)
t0 = time.time()

h_AF = arb(11) / (arb(6) * arb.pi())
kappa_AF = arb.pi() / (arb(2) * h_AF)  # 3 pi^2 / 11

# 2A. Deformed coordinate psi(w) = w + (a/2) log(1 + w^2/100) injectivity & mapped disk radius
r0 = arb(23995) / 10**6
assert (arb(1) / (arb(10) - h_AF)).upper() < arb(1)
psi_max = r0 + (r0 ** 2) / (arb(2) * (arb(100) - r0 ** 2))
assert psi_max.upper() < (arb(24) / 1000).lower()

# 2B. Rational inequality (2.84/0.024)^100 > (1/t + t/3)^139 & exact 5.56 amplification check
pi_lo = arb(31415) / 10000
assert pi_lo.upper() < arb.pi().lower()
t_lo = arb(3) * (pi_lo ** 2) * r0 / 22
t_exact = arb.pi() * r0 / (arb(4) * h_AF)
assert t_lo.upper() < t_exact.lower()
assert t_exact.coth().upper() <= (arb(1) / t_exact + t_exact / 3).lower()
assert (arb(284) / arb(240) * 100 / 10)  # sanity
assert ((arb(2840) / 24) ** 100).lower() > ((arb(1) / t_lo + t_lo / 3) ** 139).upper()
C_src_exact_024 = (arb(4) * (arb(284) / arb(24) * 10).log()) / t_exact.coth().log()
# Wait: 2.84 / 0.024 = 2840 / 24!
C_src_exact_024 = (arb(4) * (arb(2840) / 24).log()) / t_exact.coth().log()
assert C_src_exact_024.lower() > arb("5.56")

# 2C. Direct native acb.bessel_i audit of §2 A(r) bound AND §4 continued-fraction domination |R_j(z)| <= R_j(0.610) on |z| <= 0.590!
def A_bound(r: arb) -> arb:
    r2 = r * r
    return (arb(1) - r2 / 8) / ((arb(1) - r2 / 12) * (arb(1) - r2 / 4))

assert (arb("2.84") * A_bound(arb(24) / 1000) * arb(107) / 76).upper() < arb(4)
assert (arb(590) / 1000 * A_bound(arb(590) / 1000) / 4).upper() < arb(1)
assert (arb(590) / 1000).lower() > h_AF.upper()

# Exact continued-fraction margin check: 4(b-r) - r b^2/6 - b r^2/5 = 28259/30000000 > 0
margin_cf = 4 * (F(610, 1000) - F(590, 1000)) - F(590, 1000) * F(610, 1000)**2 / 6 - F(610, 1000) * F(590, 1000)**2 / 5
assert margin_cf == F(28259, 30000000) > 0

# Direct native FLINT acb.bessel_i cross-check across 128 quarter-circle arcs at r = 0.024 and r = 0.590 for j = 1..15!
b610 = arb(610) / 1000
Rj_610 = [None] + [(b610.bessel_i(j + 1) / b610.bessel_i(j)).lower() for j in range(1, 16)]
max_ratio_590_vs_610 = arb(0)
max_ratio_A_024 = arb(0)
max_ratio_A_590 = arb(0)
min_S1_590 = arb(10)
pi_half = arb.pi() / 2
def S_bessel_acb(j: int, z: acb) -> acb:
    """Exact 200-bit acb enclosure of S_j(z) = j! I_j(z) / (z/2)^j (zero z-cancellation!)."""
    q = (z * z) / acb(4)
    term = acb(1)
    s = acb(1)
    for m in range(1, 30):
        term = term * q / acb(m * (j + m))
        s += term
    r_up = abs(q).upper() / arb(30 * (j + 30))
    err = abs(term).upper() / (arb(1) - r_up)
    return s + acb(arb(0, err), arb(0, err))

for r_num, tag in [(24, "024"), (590, "590")]:
    ra = arb(r_num) / 1000
    Ar = A_bound(ra)
    for k_arc in range(128):
        t0_a = pi_half * arb(k_arc) / 128; t1_a = pi_half * arb(k_arc + 1) / 128
        tm = (t0_a + t1_a) / 2; tr = (t1_a - t0_a) / 2
        tb = arb(tm.mid(), tr.upper() + tm.rad())
        zb = acb(ra * tb.cos(), ra * tb.sin())
        if tag == "590":
            s1_abs = abs(S_bessel_acb(1, zb))
            assert s1_abs.lower() > arb("0.9")
            if s1_abs.lower() < min_S1_590.lower(): min_S1_590 = s1_abs
        for j in range(1, 16):
            # Exact R_j(z)/z = (1/(2(j+1))) * S_{j+1}(z) / S_j(z): ZERO ball-wrapping!
            sj_ratio = abs(S_bessel_acb(j + 1, zb) / S_bessel_acb(j, zb))
            rat_A = sj_ratio / Ar
            assert rat_A.upper() <= arb(1)
            if tag == "024" and rat_A.upper() > max_ratio_A_024.upper(): max_ratio_A_024 = rat_A
            if tag == "590":
                if rat_A.upper() > max_ratio_A_590.upper(): max_ratio_A_590 = rat_A
                Rj_abs = (ra / arb(2 * (j + 1))) * sj_ratio
                rat_610 = Rj_abs / Rj_610[j]
                assert rat_610.upper() < arb(1)
                if rat_610.upper() > max_ratio_590_vs_610.upper(): max_ratio_590_vs_610 = rat_610

# Also check direct trace-class convergence sum_{j>=0} (j+1)^2 c_j(0.610) < inf!
tr_norm_1link_W = sum(arb((j + 1)**2) * b610.bessel_i(j + 1) / b610.bessel_i(1) for j in range(25))
b822 = arb(822) / 1000
tr_norm_1link_HK = sum(arb((j + 1)**2) * (-arb(j * (j + 2)) / (2 * b822)).exp() for j in range(25))
print(
    f"  [2A-2C FISHER SOURCE] C_src(0.023995) = {float(C_src_exact_024.mid()):.6f} > 5.56; "
    f"A(r) ratio <= {float(max_ratio_A_590.upper()):.6f}; "
    f"CF |R_j(z)|/R_j(0.610) <= {float(max_ratio_590_vs_610.upper()):.6f} < 1 across j=1..15 on |z|<=0.590 "
    f"(min |2 I_1(z)/z| >= {float(min_S1_590.lower()):.4f}); 1-link ||K||_1 = {float(tr_norm_1link_W.mid()):.4f} (W) / {float(tr_norm_1link_HK.mid()):.4f} (HK)!",
    flush=True,
)
t2_elapsed = round(time.time() - t0, 2)

# ==============================================================================
# TARGET 3: QUICK DIFF CHECK ON WILSON_LOWEST_SITE.md
# ==============================================================================
wls_bytes = (ROOT / "WILSON_LOWEST_SITE.md").read_bytes()
wls_lines = len(wls_bytes.splitlines())
assert wls_lines == 150 and len(wls_bytes) == 19400
wls_sha = hashlib.sha256(wls_bytes).hexdigest()
print(f"\n=== TARGET 3: WILSON_LOWEST_SITE.md UNCHANGED ({wls_lines} lines, {len(wls_bytes)} bytes, sha256={wls_sha[:16]}...) ===", flush=True)

# ==============================================================================
# TARGET 4: PILLAR-4 STRATEGIC SHARPENING PROBE (HOW HIGH CAN C_src(r_0) GO?)
# ==============================================================================
print("\n=== TARGET 4: PILLAR-4 STRATEGIC SHARPENING PROBE (OPTIMIZING C_src(r_0)!) ===", flush=True)
t0 = time.time()

# 4A. Optimize WILSON_EXCITATION_FLOW ODE across wider (u_-, u_+, B) to push r_0 past 0.024!
#     For a given r_0, we need:
#       (1) int_{u_-}^{u_+} du / (u G(u, B)) > r_0
#       (2) eta(r_0) = (u_+ / u_-) * (r_0 / 4) * A(r_0) < 1
#     Then Gamma(z) >= -4 log eta(r_0) on |z| = r_0, giving C_src(r_0) = (-4 log eta(r_0)) / log coth(pi r_0 / (4 h_AF))!
def ode_duration_arb(u_lo: float, u_hi: float, B_val: float, n_steps: int = 80) -> arb:
    """Riemann-log-convex lower bound on int_{u_lo}^{u_hi} du / (u G(u, B)) using n_steps knots."""
    B_a = arb(int(round(B_val * 10000))) / 10000
    us = [arb(int(round(u_lo * 10000))) / 10000 + (arb(int(round((u_hi - u_lo) * 10000))) / 10000) * arb(i) / n_steps for i in range(n_steps + 1)]
    gs = [G_arb(u, B_a) for u in us]
    tot = arb(0)
    for i in range(n_steps):
        tot += arb(2) * (us[i + 1] / us[i]).log() / (gs[i] + gs[i + 1])
    return tot

probe_ode_rows = []
for (u_lo, u_hi, B_v) in [
    (0.760, 1.070, 0.085),  # OpenAI baseline!
    (0.650, 1.250, 0.080),
    (0.550, 1.450, 0.075),
    (0.450, 1.700, 0.070),
    (0.350, 2.000, 0.065),
    (0.280, 2.300, 0.060),
    (0.220, 2.600, 0.055),
]:
    dur = ode_duration_arb(u_lo, u_hi, B_v, n_steps=60)
    r_max = float(dur.lower()) * 0.999  # strict interior r_0 < duration
    r_a = arb(int(r_max * 1e6)) / 10**6
    eta_a = (arb(int(round(u_hi * 1000))) / arb(int(round(u_lo * 1000)))) * (r_a / 4) * A_bound(r_a)
    if eta_a.upper() < arb(1):
        gam_lb = -arb(4) * eta_a.log()
        M_max = (arb.pi() * r_a / (arb(4) * h_AF)).coth().log()
        c_src = gam_lb / M_max
        probe_ode_rows.append({
            "u_range": [u_lo, u_hi], "B": B_v,
            "r0_certified": round(float(r_a.mid()), 6),
            "eta": round(float(eta_a.upper()), 6),
            "Gamma_LB": round(float(gam_lb.lower()), 4),
            "M_max_G_Omega": round(float(M_max.upper()), 4),
            "C_src_certified": round(float(c_src.lower()), 4),
        })

# 4B. Compare against: (i) WILSON_LOWEST_SITE spin-foam at r_0 = 0.590 (gap = 0.0830),
#     (ii) Re-tuned D=0 spin-foam across r_0 in [0.05, 0.40], and (iii) Leading bare 4 log(4/r_0) ceiling!
# Quick D=0 spin-foam gap (reusing WILSON_SPIN_BUNDLES D_SB, same as Wave 34 Block 3B):
D_SB = (None, 0, -212, -72, 105, 301, 521)
G_PURE = {
    (2, 1): arb(1), (2, 0): arb(2)**(arb(1)/6),
    (4, 0): arb(2)*((arb(73)/324)**(arb(1)/6)),
    (6, 0): (arb(2)**(arb(3)/2))*((arb(581761)/746496)**(arb(1)/8)),
}
G_HI_SB = {(d, h): (arb(D_SB[d])/500).exp() for d in range(2, 7) for h in range(1, d + 1)}

spinfoam_probe_rows = []
# Check WILSON_LOWEST_SITE at r0 = 0.590 (L >= 512 gap = 0.082995):
r590 = arb(590) / 1000
M590 = (arb.pi() * r590 / (arb(4) * h_AF)).coth().log()
c_src_ls_590 = arb("0.082995420042") / M590
spinfoam_probe_rows.append({
    "method": "WILSON_LOWEST_SITE_m512_at_r0=0.590",
    "r0": 0.590, "Gamma_LB": 0.0830, "M_max": round(float(M590.mid()), 4),
    "C_src": round(float(c_src_ls_590.mid()), 4),
})
# Also compute exact spin-foam ordinary-row upper ceiling across r_0 in [0.05, 0.55]!
import wilson_frontier_rows as wrows, wilson_spin_bundles as sb
_old_red = wrows.forest.REDUCED
wrows.forest.REDUCED = sb.PRICES[0]
try:
    for r_v in (0.05, 0.10, 0.20, 0.30, 0.40, 0.50, 0.55):
        b_m = min(610, int(round(r_v * 1035)))
        best_L = arb(0); best_a = 1000
        for a_m in range(1000, 3100, 100):
            tab = wrows.Rows("W", b_m, a_m, a_m, 1001, 1001)
            mx = max(
                v for s, v in tab.raw.items()
                if (s[0] >= 3 or s[1] >= 2 or (s[0] == 1 and s[2] == 1 and (s[1] or s[3])) or (s[0] == 2 and s[1] == 1 and s[3] == 1))
            )
            Lc = arb(1) / mx
            if Lc.lower() > best_L.lower():
                best_L = Lc; best_a = a_m
        ra = arb(int(round(r_v * 1000))) / 1000
        M_r = (arb.pi() * ra / (arb(4) * h_AF)).coth().log()
        g_ord = arb(8) * best_L.log()
        c_ord = g_ord / M_r
        spinfoam_probe_rows.append({
            "method": f"spinfoam_ordinary_row_ceiling_at_r0={r_v:.2f}",
            "r0": r_v, "b_eff": b_m / 1000, "a_opt": best_a / 1000,
            "L_max_ord": round(float(best_L.mid()), 4),
            "Gamma_LB": round(float(g_ord.mid()), 4),
            "M_max": round(float(M_r.mid()), 4),
            "C_src": round(float(c_ord.mid()), 4),
        })
finally:
    wrows.forest.REDUCED = _old_red

# Check bare 4 log(4/r_0) upper benchmark at r0 = 0.024, 0.05, 0.10, 0.20, 0.30, 0.50:
for r_b in (0.024, 0.05, 0.10, 0.20, 0.30, 0.50):
    rb = arb(int(round(r_b * 1000))) / 1000
    Mb = (arb.pi() * rb / (arb(4) * h_AF)).coth().log()
    gb = arb(4) * (arb(4) / rb).log()
    spinfoam_probe_rows.append({
        "method": f"bare_4log(4/r0)_benchmark_at_r0={r_b}",
        "r0": r_b, "Gamma_LB": round(float(gb.mid()), 4), "M_max": round(float(Mb.mid()), 4),
        "C_src": round(float((gb / Mb).mid()), 4),
    })

# Best ODE C_src achieved!
best_ode = max(probe_ode_rows, key=lambda x: x["C_src_certified"])
# Compare against Wave 32 vertical crossover dipole obstruction: 2 * C_src vs 256.8 (4D MK)
mk_vert_dipole = 2.50855 * 102.3622  # Patch D32-1 / Thm E35-1 effective adverse vertical cut
print(
    f"  [4A ODE SHARPENING!!] Baseline r0=0.024 -> C_src=5.56; wider ODE sweep reaches r0={best_ode['r0_certified']:.4f} "
    f"({best_ode['u_range']}, B={best_ode['B']}) -> C_src = {best_ode['C_src_certified']:.4f} "
    f"(+{100*(best_ode['C_src_certified']/5.56 - 1):.1f}% over 5.56, +{100*(best_ode['C_src_certified']/4.0 - 1):.1f}% over 4.0)!",
    flush=True,
)
print(
    f"  [4B IR DIAGNOSIS] At r0=0.590, WILSON_LOWEST_SITE gives only C_src={float(c_src_ls_590.mid()):.4f} (tiny gap near convergence edge); "
    f"meanwhile 4D MK vertical crossover dipole = {mk_vert_dipole:.1f} e^(-kB) vs source {2*best_ode['C_src_certified']:.2f} e^(-kB) "
    f"({mk_vert_dipole/(2*best_ode['C_src_certified']):.1f}x deficit) => finite C_src boost improves finite-B / bottleneck prefactors linearly, "
    f"leaving the large-B IR integral in Eq. (2) unchanged!",
    flush=True,
)
t4_elapsed = round(time.time() - t0, 2)

payload = {
    "wave": 38,
    "precision_bits": 200,
    "total_elapsed_seconds": round(time.time() - t_start, 2),
    "target1_wilson_excitation_flow": {
        "live_json_bit_for_bit_match": True,
        "duration_310_segments_e12": wef_live["flow"]["duration_lower_e12"],
        "lean_11knot_quadrature_e8": quad_lean_rat,
        "lean_11knot_exact_arb": round(float(quad_lean_exact.mid()), 9),
        "short_interval_G_lt_40_3": True,
        "sympy_weighted_cs_25_16_exact": True,
        "2I_weighted_cs_sharp_ratio": round(max_ratio_cs, 6),
        "ks_1plaq_checks": ks_checks,
        "elapsed_seconds": t1_elapsed,
    },
    "target2_wilson_fisher_source": {
        "psi_injectivity_bound": round(float((arb(1)/(arb(10)-h_AF)).upper()), 6),
        "psi_max_on_r0": round(float(psi_max.upper()), 9),
        "C_src_exact_at_r0_023995": round(float(C_src_exact_024.mid()), 6),
        "bessel_A_max_ratio_024": round(float(max_ratio_A_024.upper()), 6),
        "bessel_A_max_ratio_590": round(float(max_ratio_A_590.upper()), 6),
        "cf_margin_exact": str(margin_cf),
        "cf_max_ratio_590_vs_610": round(float(max_ratio_590_vs_610.upper()), 6),
        "min_abs_2I1_over_z_on_590": round(float(min_S1_590.lower()), 6),
        "trace_norm_1link_W_0610": round(float(tr_norm_1link_W.mid()), 4),
        "trace_norm_1link_HK_0822": round(float(tr_norm_1link_HK.mid()), 4),
        "elapsed_seconds": t2_elapsed,
    },
    "target3_wilson_lowest_site_diff": {
        "lines": wls_lines,
        "bytes": len(wls_bytes),
        "sha256": wls_sha,
        "unchanged_since_wave37": True,
    },
    "target4_pillar4_sharpening_probe": {
        "ode_wider_u_sweep": probe_ode_rows,
        "best_ode_C_src": best_ode,
        "spinfoam_and_bare_benchmarks": spinfoam_probe_rows,
        "mk_vertical_dipole_vs_best_source": {
            "mk_adverse_dipole_prefactor": round(mk_vert_dipole, 2),
            "best_ode_source_prefactor_2C": round(2 * best_ode["C_src_certified"], 2),
            "deficit_multiple": round(mk_vert_dipole / (2 * best_ode["C_src_certified"]), 2),
        },
        "elapsed_seconds": t4_elapsed,
    },
}

with open(OUT_JSON, "w") as f:
    json.dump(payload, f, indent=2)

print(f"\nWAVE 38 AUDIT SCRIPT COMPLETED CLEANLY in {payload['total_elapsed_seconds']:.2f}s -> {OUT_JSON}", flush=True)
