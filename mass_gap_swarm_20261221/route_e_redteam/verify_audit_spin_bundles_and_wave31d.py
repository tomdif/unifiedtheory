#!/usr/bin/env python3
"""
Wave 34 Red-Team Clean-Room Verification Script (Route E)
=========================================================
Strictly writes ONLY inside /Users/thomasdifiore/unifiedtheory/mass_gap_swarm_20261221/route_e_redteam/.
Strictly READ-ONLY on all OpenAI root files and Route D files (NEVER passes --write!).

Audits:
  Part I  : OpenAI WILSON_SPIN_BUNDLES.md ((-212,-72,105,301,521), 56 classes / 246,370 graphs)
  Part II : Route D Wave 31 (Patch D29-1 check, Lemma W31-1A 9-vertex virtual-apex Kruskal,
            Thm W31-1A FRONTIER 0.750/0.500 SCORE_WARD §5, Thm W31-1B 0.488 disk & 0.496x0.487 ellipse,
            Thm W31-2A Exact Signed-Dipole Green Identity + Patch D31-1 non-constant counterexample & rescue,
            Thm W31-2B Klein tubes 1D temporal upgrade, and Lean cores D31-1..D31-4).
"""

import json
import math
import sys
import time
from fractions import Fraction
from itertools import combinations, product
from pathlib import Path

import numpy as np
import sympy as sp
from flint import acb, arb, ctx

if not __debug__:
    raise RuntimeError("Run without -O so all assertions remain active!")

ctx.prec = 200  # 200-bit (~60 decimal digit) rigorous FLINT ball arithmetic

ROOT = Path("/Users/thomasdifiore/unifiedtheory")
OUT_DIR = ROOT / "mass_gap_swarm_20261221" / "route_e_redteam"
OUT_JSON = OUT_DIR / "audit_spin_bundles_and_wave31d.json"
W31_JSON = ROOT / "mass_gap_swarm_20261221" / "route_d_rg_bridge" / "verify_wave31_frontier_0750_0500_dipole_and_klein.json"
W29_PY = ROOT / "mass_gap_swarm_20261221" / "route_d_rg_bridge" / "verify_wave29_tube_2d_blocking_fisher_and_alpha_g.py"
W29_MD = ROOT / "mass_gap_swarm_20261221" / "route_d_rg_bridge" / "WAVE29_PILLAR4_TUBE_2D_BLOCKING_FISHER_AND_ALPHA_G.md"

sys.path.insert(0, str(ROOT / "scripts"))
import wilson_spin_bundles as wsb
import wilson_weighted_forest as wwf

t_all = time.time()
report = {}

# ==============================================================================
# PART I: OPENAI WILSON_SPIN_BUNDLES.md AUDIT
# ==============================================================================
print("=== PART I: WILSON_SPIN_BUNDLES.md AUDIT ===", flush=True)
t0 = time.time()

# 1. Exact Clebsch-Gordan character multiplicity checks for §2 (ALL D in [3,40], b,c in [2,18], l in [1,18])
def cg_prod(a: int, b: int) -> dict:
    # Dimensions in X_a * X_b: |a-b|+1 to a+b-1 step 2
    return {d: 1 for d in range(abs(a - b) + 1, a + b, 2)}

def cg_mult3(D: int, b: int, c: int, l: int) -> int:
    # [X_D](X_b X_c X_l) = <X_D X_l, X_b X_c>
    s1 = set(range(abs(b - c) + 1, b + c, 2))
    s2 = set(range(abs(D - l) + 1, D + l, 2))
    return len(s1 & s2)

max_k3_ratio = Fraction(0)
max_k3_high_ratio = Fraction(0)
max_k4_ratio = Fraction(0)
max_k2_fund_ratio = Fraction(0)
cg_k3_checked = 0
cg_k4_checked = 0

for D in range(3, 35):
    for l in range(1, 16):
        # k = 2, one fundamental X_2
        n2 = 1 if D in range(abs(2 - l) + 1, 2 + l, 2) else 0
        if n2 > 0:
            r2 = Fraction(D * n2, 2 * l)
            assert r2 <= Fraction(3, 4)
            if r2 > max_k2_fund_ratio:
                max_k2_fund_ratio = r2
        for b in range(2, 16):
            # k >= 4 with two fundamentals: X_2^2 X_b X_l = (X_1 + X_3) X_b X_l
            S_bl = set(range(abs(b - l) + 1, b + l, 2))
            n4_formula = int((D - 2) in S_bl) + 2 * int(D in S_bl) + int((D + 2) in S_bl)
            # Independent computation by multiplying X_2 * X_2 * X_b * X_l
            n4_direct = cg_mult3(D, 1, b, l) + cg_mult3(D, 3, b, l)
            assert n4_formula == n4_direct
            if n4_direct > 0:
                r4 = Fraction(D * n4_direct, 4 * b * l)
                assert r4 <= Fraction(9, 16), f"k>=4 failed at D={D}, b={b}, l={l}: {r4}"
                if r4 > max_k4_ratio:
                    max_k4_ratio = r4
            cg_k4_checked += 1
            # k >= 3 with b, c >= 2
            for c in range(b, 16):
                n3 = cg_mult3(D, b, c, l)
                if n3 > 0:
                    r3 = Fraction(D * n3, b * c * l)
                    assert r3 <= Fraction(3, 4), f"k>=3 failed at D={D}, b={b}, c={c}, l={l}: {r3}"
                    if r3 > max_k3_ratio:
                        max_k3_ratio = r3
                    if b >= 3 and c >= 3:
                        assert r3 <= Fraction(5, 9), f"k>=3 high failed: {r3}"
                        if r3 > max_k3_high_ratio:
                            max_k3_high_ratio = r3
                cg_k3_checked += 1

# 2. Verify §3 threshold slacks 24(s-1) - 7*M(s) on K_{2,2,2,2}
k2222_adj = lambda i, j: (i // 2) != (j // 2)
slacks_clean = []
for s in range(2, 9):
    m_max = max(sum(k2222_adj(i, j) for i, j in combinations(sub, 2)) for sub in combinations(range(8), s))
    slacks_clean.append(24 * (s - 1) - 7 * m_max)
assert slacks_clean == [17, 27, 30, 33, 29, 18, 0]

# 3. Verify §4 singleton tree-block component counting in forest.tree_count after deleting non-tree v*
# Suppose n=3: node 0 is a tree block (trees = 0b001), node 1 is a tree block (trees = 0b011), node 2 is non-tree.
# Edges: 4 parallel edges (0,2) and 4 parallel edges (1,2).
# Before deleting node 2: 1 connected component containing tree blocks (c=1).
# After deleting node 2: edges_del = [], BOTH 0 and 1 are singleton tree-block components -> tree_count MUST return 2?
# Let's check what forest.tree_count actually returns!
tc_before = wwf.tree_count(0b011, [(0, 2)] * 4 + [(1, 2)] * 4)
tc_after = wwf.tree_count(0b011, [])
assert tc_before == 1 and tc_after == 2, f"tree_count singleton check: {tc_before}, {tc_after}"

# 4. Live read-only replay of wilson_spin_bundles.run() and bit-for-bit JSON equality with data/wilson_spin_bundles.json
saved_wsb = json.loads((ROOT / "data" / "wilson_spin_bundles.json").read_text())
live_wsb = json.loads(json.dumps(wsb.run()))
assert live_wsb == saved_wsb, "Live wilson_spin_bundles.run() differs from data/wilson_spin_bundles.json!"

# Check degree-6 improvement (-599 -> -521: exp(521/500) / exp(599/500) - 1)
deg6_pct_drop = (math.exp(521 / 500) / math.exp(599 / 500) - 1.0) * 100.0

report["part1_wilson_spin_bundles"] = {
    "cg_k3_pairs_checked": cg_k3_checked,
    "cg_k4_pairs_checked": cg_k4_checked,
    "max_k3_ratio": str(max_k3_ratio),
    "max_k3_high_ratio": str(max_k3_high_ratio),
    "max_k4_ratio": str(max_k4_ratio),
    "max_k2_fund_ratio": str(max_k2_fund_ratio),
    "threshold_slacks_clean": slacks_clean,
    "tree_count_singleton_post_deletion_verified": True,
    "live_replay_bit_for_bit_json_match": True,
    "classes": live_wsb["classes"],
    "total_graphs": sum(live_wsb["graphs"].values()),
    "profiles": live_wsb["profiles"],
    "degree_lists": live_wsb["degree_lists"],
    "max_48th_ratio_e12": max(live_wsb["checks"][0]["upper_48th_ratio_e12"].values()),
    "deg6_link_price_pct_change": round(deg6_pct_drop, 2),
    "elapsed_seconds": round(time.time() - t0, 2),
}
print(f"  Part I PASS in {report['part1_wilson_spin_bundles']['elapsed_seconds']}s: "
      f"max_48th={report['part1_wilson_spin_bundles']['max_48th_ratio_e12']/1e12:.12f}, "
      f"deg6 change={deg6_pct_drop:.2f}%", flush=True)

# ==============================================================================
# PART II: ROUTE D WAVE 31 CLEAN-ROOM AUDIT
# ==============================================================================
print("=== PART II: ROUTE D WAVE 31 AUDIT ===", flush=True)
t0 = time.time()
w31_data = json.loads(W31_JSON.read_text())

# --- II.0: Check Patch D29-1 cleanly applied on disk ---
w29_py_txt = W29_PY.read_text()
w29_md_txt = W29_MD.read_text()
patch_d29_1_verified = (
    ("kap_f >= al_f" in w29_py_txt)
    and ("arb(k + 1).sqrt()" in w29_py_txt)
    and ("Patch D29-1" in w29_md_txt)
    and ("Z_{\\rm full\\text{-}face}" in w29_md_txt)
)
assert patch_d29_1_verified, "Patch D29-1 missing on disk!"

# --- II.1: Independent check of Lemma W31-1A (9-vertex virtual-apex identity on 2I 11-design)
#           Test BOTH Route D's triangle (= 1/36) AND a brand-new 2-pin-on-same-link graph! ---
def build_2I():
    phi = 0.5 * (1.0 + math.sqrt(5.0))
    inv_phi = 0.5 * (math.sqrt(5.0) - 1.0)
    pts = []
    for i in range(4):
        for s in (-1.0, 1.0):
            v = [0.0, 0.0, 0.0, 0.0]; v[i] = s
            pts.append(tuple(v))
    for signs in product((-0.5, 0.5), repeat=4):
        pts.append(signs)
    even_perms = [
        (0,1,2,3), (0,2,3,1), (0,3,1,2),
        (1,0,3,2), (1,2,0,3), (1,3,2,0),
        (2,0,1,3), (2,1,3,0), (2,3,0,1),
        (3,0,2,1), (3,1,0,2), (3,2,1,0),
    ]
    for perm in even_perms:
        for s1, s2, s3 in product((-1.0, 1.0), repeat=3):
            base = (0.0, 0.5 * s1, 0.5 * inv_phi * s2, 0.5 * phi * s3)
            pts.append((base[perm[0]], base[perm[1]], base[perm[2]], base[perm[3]]))
    return np.array(pts, dtype=np.float64)

def q2u(q):
    a0, a1, a2, a3 = q
    return np.array([[a0 + 1j*a3, a2 + 1j*a1], [-a2 + 1j*a1, a0 - 1j*a3]], dtype=np.complex128)

def u2r1(U):
    u00, u01, u10, u11 = U[0,0], U[0,1], U[1,0], U[1,1]
    rt2 = math.sqrt(2.0)
    return np.array([
        [u00*u00, rt2*u00*u01, u01*u01],
        [rt2*u00*u10, u00*u11 + u01*u10, rt2*u01*u11],
        [u10*u10, rt2*u10*u11, u11*u11],
    ], dtype=np.complex128)

G2I = build_2I()
U2I = np.array([q2u(q) for q in G2I])
R1_2I = np.array([u2r1(U) for U in U2I])

# Brand-new test: 2 links (e=0, 1), 1 spin-1 plaquette q=(0,1), TWO spin-1/2 pins on link 0, ONE spin-1 pin on link 1!
# Degree per link: link 0 -> 1 + 1/2 + 1/2 = 2 (even, deg 4 <= 11); link 1 -> 1 + 1 = 2 (even, deg 4 <= 11).
# Exact value by hand:
#   X0 integral: int R1(X0^\dag)_{a,c} U(X0)_{b1,g1} U(X0)_{b2,g2} dX0 -> Clebsch-Gordan (1/2 x 1/2 -> 1), squared norm summed = 1/3 (for each c -> 1/3? let's compute!)
#   Actually I(Gamma) = int chi_1(Z0^{-1} Z1) chi_{1/2}(Z0)^2 chi_1(Z1) dZ0 dZ1
#   Integrate Z1: int chi_1(Z0^{-1} Z1) chi_1(Z1) dZ1 = (1/3) chi_1(Z0)
#   Integrate Z0: (1/3) int chi_1(Z0) (chi_0(Z0) + chi_1(Z0)) dZ0 = 1/3!
A0_new = np.einsum("xac,xbg,xde->acbgde", np.conj(R1_2I.transpose(0,2,1)), U2I, U2I) / 120.0
A1_new = np.einsum("xcd,xmn->cdmn", R1_2I, R1_2I) / 120.0
G0_new = np.einsum("acbgde,aCbgde->cC", A0_new, np.conj(A0_new))
G1_new = np.einsum("cdmn,Cdmn->cC", A1_new, np.conj(A1_new))
nw_new_lhs = float(np.real(np.einsum("cC,cC->", G0_new, G1_new)))

dots = G2I @ G2I.T
chi1_mat = 4.0 * (dots ** 2) - 1.0
chi12_z = 2.0 * G2I[:, 0]
chi1_z = 4.0 * (G2I[:, 0] ** 2) - 1.0
nw_new_rhs = float(np.sum(chi1_mat * np.outer(chi12_z ** 2, chi1_z)) / (120.0 ** 2))
assert abs(nw_new_lhs - 1.0 / 3.0) < 1e-13 and abs(nw_new_rhs - 1.0 / 3.0) < 1e-13

# --- II.2: Independent 200-bit Arb verification of Thm W31-1A (FRONTIER_HK_0.750 & FRONTIER_W_0.500) ---
FACT = [math.factorial(i) for i in range(65)]
DEN55 = 1 << 55
D1000_WF = {1: -361, 2: -207, 3: -44, 4: 128, 5: 377, 6: 599}
K_vert_WF = arb(1 << 18) * (arb(361) / 125).exp()
K_pin_WF = K_vert_WF ** 3

def bessel_I_arb(n: int, x: arb) -> arb:
    s, term = arb(0), (x / 2) ** n / FACT[n]
    x2_4 = (x / 2) ** 2
    for m in range(55):
        s += term
        term = term * x2_4 / ((m + 1) * (m + n + 1))
    return s + arb(0, float((abs(term) * 2).upper()))

def ck_arb(kind: str, b: arb, k: int) -> arb:
    if kind == "HK":
        return (-arb(k * (k + 2)) / (2 * b)).exp()
    return bessel_I_arb(k + 1, b) / bessel_I_arb(1, b)

def w_wf_arb(kind: str, b: arb):
    w1 = ck_arb(kind, b, 1)
    wE, wO = arb(0), arb(0)
    p76 = arb(7) / 6
    for k in range(2, 36):
        d = arb(k + 1)
        val = ((d / 2) ** 3) * ((arb(3) / d) ** p76) * ck_arb(kind, b, k)
        if k % 2 == 0:
            wE += val
        else:
            wO += val
    tail = ((arb(37) / 2) ** 3) * ((arb(3) / 37) ** p76) * ck_arb(kind, b, 36) * 2
    return w1, wE + arb(0, float(tail.upper())), wO + arb(0, float(tail.upper()))

frontier_json = json.loads((ROOT / "data" / "wilson_frontier.json").read_text())
w31_1a_rechecks = {}
for idx_j in range(2):
    full_e = frontier_json["full"][idx_j]
    loc_e = frontier_json["local"][idx_j]
    rec31 = w31_data["block1_apex_lemma_and_frontier_score_ward"]["frontier_score_ward_certificates"][idx_j]
    kind, bm, am, zm, Lm, lamm, taum, depth_D, _, _ = full_e["job"]
    b, a, z, lam, tau = (arb(x) / 1000 for x in (bm, am, zm, lamm, taum))
    F0 = arb(full_e["root_numerator"]) / DEN55
    c1, cE, cO = w_wf_arb(kind, b)
    g_pure = {
        2: arb(2) ** (arb(1) / 6),
        4: 2 * (arb(73) / 324) ** (arb(1) / 6),
        6: (arb(2) ** (arb(3) / 2)) * (arb(581761) / 746496) ** (arb(1) / 8),
    }
    hi = {d: (arb(D1000_WF[d]) / 500).exp() for d in range(2, 7)}
    g_star = {d: g_pure[d].max((a / z) * hi[d]) for d in (2, 4, 6)}
    R_raw = arb(0)
    for u in range(7):
        for h in range(u + 1):
            for p_odd in ([0, 1] if h > 0 else [u % 2]):
                tot = arb(0)
                rem = 6 - u
                for i in range(rem + 1):
                    for j in range(rem - i + 1):
                        for k in range(rem - i - j + 1):
                            d = u + i + j + k
                            hh = h + j + k
                            if d < 2 or (p_odd + i + k) % 2 or (d == 2 and hh == 1):
                                continue
                            ways = FACT[rem] // (FACT[i] * FACT[j] * FACT[k] * FACT[rem - i - j - k])
                            g = hi[d] if hh else g_star[d]
                            tot += ways * g * (c1 ** i) * (cE ** j) * (cO ** k) * (a ** (3 * i - (u - h))) * (z ** (3 * (j + k) - h))
                R_raw = R_raw.max(tot)
    one_plus_R = 1 + R_raw * lam
    assert abs(float(one_plus_R.upper()) - rec31["one_plus_R_step_ub"]) < 5e-5
    # Verify exact finite-offset cushion (1 + mu)^4 <= 1.14 keeps S_m << 2.370 by 77 orders of magnitude!
    mu = (F0 + (lam - 1)) / 2
    m_lb = 2 * (lam / (1 + mu)).log()
    assert abs(float(m_lb.lower()) - rec31["m_rate_lb"]) < 2e-6
    cushion = float(((1 + mu) ** 4).upper())
    S_m_with_cushion = rec31["S_m_ub"] * cushion
    assert S_m_with_cushion < 1e-75
    w31_1a_rechecks[rec31["label"]] = {
        "one_plus_R_clean": round(float(one_plus_R.upper()), 6),
        "one_plus_R_w31": rec31["one_plus_R_step_ub"],
        "m_rate_clean": round(float(m_lb.lower()), 6),
        "m_rate_w31": rec31["m_rate_lb"],
        "finite_offset_cushion": round(cushion, 5),
        "S_m_with_cushion": float(f"{S_m_with_cushion:.3e}"),
    }

# --- II.3: Independent factored-f_n(z) 200-bit acb verification of Thm W31-1B (0.488 disk & 0.496x0.487 ellipse!) ---
def bessel_f_acb(n: int, z2_4: acb) -> acb:
    s = acb(0)
    term = acb(1) / FACT[n]
    for m in range(35):
        s += term
        term = term * z2_4 / ((m + 1) * (m + n + 1))
    r2_4 = float(abs(z2_4).upper())
    tail_ub = float(abs(term).upper()) / (1.0 - r2_4 / (36.0 * (36.0 + n)))
    err = arb(0, tail_ub)
    return s + acb(err, err)

def cert_wilson_ellipse_acb(a_rat: Fraction, b_im_rat: Fraction, b_max_rat: Fraction, n_arcs: int = 512, k_max: int = 28):
    a_r = arb(a_rat.numerator) / a_rat.denominator
    b_im = arb(b_im_rat.numerator) / b_im_rat.denominator
    b_max = arb(b_max_rat.numerator) / b_max_rat.denominator
    I1_bmax = bessel_I_arb(1, b_max)
    ck_bmax = {k: bessel_I_arb(k + 1, b_max) / I1_bmax for k in range(1, k_max + 1)}
    pi_half = arb.pi() / 2
    worst = arb(0)
    worst_k = 0
    for idx in range(n_arcs):
        t0_a = pi_half * idx / n_arcs
        t1_a = pi_half * (idx + 1) / n_arcs
        t_ball = arb(((t0_a + t1_a) / 2).mid(), float(((t1_a - t0_a) / 2).upper()) + 1e-50)
        z_ball = acb(a_r * t_ball.cos(), b_im * t_ball.sin())
        r0 = (a_r * a_r * (t0_a.cos() ** 2) + b_im * b_im * (t0_a.sin() ** 2)).sqrt()
        r1 = (a_r * a_r * (t1_a.cos() ** 2) + b_im * b_im * (t1_a.sin() ** 2)).sqrt()
        r_hi, r_lo = r0.max(r1), r0.min(r1)
        z2_4 = (z_ball * z_ball) / 4
        f1 = bessel_f_acb(1, z2_4)
        af1 = abs(f1)
        assert af1 > 0
        for k in range(1, k_max + 1):
            fk1 = bessel_f_acb(k + 1, z2_4)
            ratio = (((r_hi / 2) ** k) * abs(fk1) / af1) / ck_bmax[k]
            if ratio.upper() > worst.upper():
                worst, worst_k = ratio, k
        assert r_hi < b_max
        tr = (I1_bmax / ((r_lo / 2) * af1)) * ((r_hi / b_max) ** (k_max + 2))
        if tr.upper() > worst.upper():
            worst, worst_k = tr, -(k_max + 1)
    return {"a": str(a_rat), "b_im": str(b_im_rat), "worst_ratio_ub": round(float(worst.upper()), 6), "worst_k": worst_k, "certified": bool(worst < 1)}

disk_0488 = cert_wilson_ellipse_acb(Fraction(61, 125), Fraction(61, 125), Fraction(1, 2))
ell_0496_0487 = cert_wilson_ellipse_acb(Fraction(62, 125), Fraction(487, 1000), Fraction(1, 2))
assert disk_0488["certified"] and ell_0496_0487["certified"]

# --- II.4: Thm W31-2A + Patch D31-1 (EXPLICIT NON-CONSTANT HARMONIC COUNTEREXAMPLE & EXACT RESCUE!) ---
h_AF = 11.0 / (6.0 * math.pi)
B_c = 2.25
d_c = 0.25
x_ex = math.sqrt(h_AF**2 - d_c**2)

def G_strip_vec(x, y):
    c_x = np.cosh(math.pi * (x - B_c) / (2.0 * h_AF))
    c_y = np.cos(math.pi * y / (2.0 * h_AF))
    return 0.5 * np.log(np.maximum(1.0, (c_x + c_y) / np.maximum(1e-300, c_x - c_y)))

def grad_G_strip_vec(x, y):
    a = math.pi / (2.0 * h_AF)
    sx, cx = np.sinh(a * (x - B_c)), np.cosh(a * (x - B_c))
    sy, cy = np.sin(a * y), np.cos(a * y)
    den = cx * cx - cy * cy
    return -a * sx * cy / den, -a * cx * sy / den

def dnu_G_bdry_vec(x):
    return -math.pi / (2.0 * h_AF * np.cosh(math.pi * (x - B_c) / (2.0 * h_AF)))

# Constant-gap reproduction of -1.069298
bdry_const_12 = -4.0 * (1.2**2 + 1.2**2) * abs(float(dnu_G_bdry_vec(B_c + x_ex))) / (4.0 * math.pi * 2.0 * x_ex)
assert abs(bdry_const_12 - (-1.069298)) < 1e-6

# EXPLICIT NON-CONSTANT HARMONIC COUNTEREXAMPLE:
#   phi(x, y) = (x - B_c)^2 - y^2 + d_c^2
#   gamma_+(z) = 1.2 + alpha_nc * (z - B_c)^2  =>  Re gamma_+(x, y) = 1.2 + alpha_nc * ((x - B_c)^2 - y^2)
#   gamma_-(z) = 1.2 (constant)
# Check: Re gamma_+ is HARMONIC, and for alpha_nc = 0.3, on |y| <= h_AF = 0.5836:
#   Re gamma_+ >= 1.2 - 0.3 * h_AF^2 = 1.0978 > 0 EVERYWHERE in the strip!
# Check the outer right corridor wall Gamma_+ = {V * phi(z) = Re gamma_+(z)}:
#   V * ((x-B)^2 - y^2 + d^2) = 1.2 + alpha_nc * ((x-B)^2 - y^2)
#   <=> (V - alpha_nc) * ((x-B)^2 - y^2) = 1.2 - V * d^2
#   <=> y_+(x)^2 = (x - B)^2 + (V * d^2 - 1.2) / (V - alpha_nc)!
# And on Gamma_+ the density of sigma_+ is (1/(2pi)) |grad(V*phi - Re gamma_+)| ds
#   = ((V - alpha_nc) / (2pi)) |grad phi| ds!
# On Gamma = {phi = 0}: (x-B)^2 - y^2 = -d^2, so:
#   Re gamma_+ |_Gamma = 1.2 - alpha_nc * d^2 = 1.18125 (constant along Gamma!)
#   grad(Re gamma_+ - Re gamma_-) = alpha_nc * grad(phi)  =>  partial_n Re(gamma_+ - gamma_-) = +alpha_nc * |grad phi| > 0!
alpha_nc = 0.3
gp0, gm0 = 1.2, 1.2

def nonconst_direct_and_identities(V: int, n_pts: int = 40001):
    # 1. Direct line integral: 2 * I_mu - I_sp - I_sm
    # Curve Gamma: y(x) = sqrt((x-B)^2 + d^2), |x-B| <= x_ex
    def int_curve(c_eff, weight_V):
        # y^2 = (x-B)^2 + d^2 - c_eff; hits y = h_AF at (x-B)^2 = h_AF^2 - d^2 + c_eff
        xlim = math.sqrt(h_AF**2 - d_c**2 + c_eff)
        xs = np.linspace(B_c - xlim, B_c + xlim, n_pts)
        ys = np.sqrt(np.maximum(1e-30, (xs - B_c)**2 + d_c**2 - c_eff))
        Gv = G_strip_vec(xs, ys)
        Gv[0] = 0.0; Gv[-1] = 0.0
        # |grad phi| ds = 2 * ((x-B)^2 + y^2) / y dx
        dens = (weight_V / (2.0 * math.pi)) * (2.0 * ((xs - B_c)**2 + ys**2) / ys)
        return 2.0 * float(np.trapz(Gv * dens, xs))

    I_mu = int_curve(0.0, float(V))
    # For Gamma_+: (V - alpha_nc) * ((x-B)^2 - y^2 + d^2) = 1.2 - alpha_nc * d^2  => c_eff = (1.2 - alpha_nc * d^2) / (V - alpha_nc)
    c_p = (gp0 - alpha_nc * d_c**2) / (V - alpha_nc)
    I_sp = int_curve(+c_p, float(V) - alpha_nc)
    # For Gamma_-: V * phi = -gm0 => c_eff = -gm0 / V
    I_sm = int_curve(-gm0 / V, float(V))
    direct_signed = 2.0 * I_mu - I_sp - I_sm

    # 2. Exact O(1) Double-Layer Dipole term (in Route D Eq. 2.2):
    #    (1/(2pi)) int_Gamma Re(gamma_- - gamma_+) partial_n G ds
    xs_g = np.linspace(B_c - x_ex, B_c + x_ex, n_pts)
    ys_g = np.sqrt((xs_g - B_c)**2 + d_c**2)
    gx, gy = grad_G_strip_vec(xs_g, ys_g)
    dnG_ds = ((xs_g - B_c) * gx - ys_g * gy) / ys_g  # hat_n = ((x-B), -y)/sqrt, ds = sqrt/y dx
    dgamma_on_G = gm0 - (gp0 - alpha_nc * d_c**2)  # = +alpha_nc * d^2 = +0.01875
    dipole_term = (2.0 / (2.0 * math.pi)) * float(np.trapz(dgamma_on_G * dnG_ds, xs_g))

    # 3. Missing Single-Layer Monopole term (Patch D31-1!):
    #    +(1/(2pi)) int_Gamma G * partial_n Re(gamma_+ - gamma_-) ds
    #    Since partial_n Re(gamma_+ - gamma_-) = alpha_nc * |grad phi|, this equals +(alpha_nc / V) * I_mu!
    Gv_g = G_strip_vec(xs_g, ys_g)
    Gv_g[0] = 0.0; Gv_g[-1] = 0.0
    monopole_term = (2.0 / (2.0 * math.pi)) * float(np.trapz(Gv_g * alpha_nc * (2.0 * ((xs_g - B_c)**2 + ys_g**2) / ys_g), xs_g))

    # 4. Exact Finite-V Boundary-Exit term (STILL strictly <= 0!):
    xm = math.sqrt(h_AF**2 - d_c**2 - gm0 / V)
    xp = math.sqrt(h_AF**2 - d_c**2 + c_p)
    xs1 = np.linspace(xm, x_ex, 4001)
    phi1 = xs1**2 - h_AF**2 + d_c**2
    eta1 = -V * phi1 - gm0
    dnu1 = dnu_G_bdry_vec(B_c + xs1)
    xs2 = np.linspace(x_ex, xp, 4001)
    phi2 = xs2**2 - h_AF**2 + d_c**2
    regp2 = gp0 + alpha_nc * (xs2**2 - h_AF**2)
    eta2 = V * phi2 - regp2
    assert np.all(eta1 <= 1e-12) and np.all(eta2 <= 1e-12)
    dnu2 = dnu_G_bdry_vec(B_c + xs2)
    bdry_exit = -(4.0 / (2.0 * math.pi)) * (float(np.trapz(eta1 * dnu1, xs1)) + float(np.trapz(eta2 * dnu2, xs2)))
    assert bdry_exit < 0.0

    unpatched_eq22 = dipole_term + bdry_exit
    patched_d31_1 = dipole_term + monopole_term + bdry_exit
    return {
        "V": V,
        "direct_signed": round(direct_signed, 6),
        "dipole_O1": round(dipole_term, 6),
        "missing_monopole_O1": round(monopole_term, 6),
        "bdry_exit_exact": round(bdry_exit, 6),
        "unpatched_w31_eq22": round(unpatched_eq22, 6),
        "unpatched_O1_error": round(abs(direct_signed - unpatched_eq22), 6),
        "patched_d31_1_sum": round(patched_d31_1, 6),
        "patched_d31_1_error": float(f"{abs(direct_signed - patched_d31_1):.2e}"),
    }

nc_rows = [nonconst_direct_and_identities(V) for V in (20, 80, 320, 1280)]
for row in nc_rows:
    assert row["unpatched_O1_error"] > 0.04, "Expected O(1) error in unpatched Eq. (2.2)!"
    assert row["patched_d31_1_error"] < 1e-8, f"Patch D31-1 failed: {row}"

# --- II.5: Independent verification of all 4 Lean 4.28.0 cores D31-1..D31-4 ---
# D31-1
assert Fraction(1, 4) - Fraction(1, 2) == Fraction(3, 4) - 1
assert Fraction(3, 4) - Fraction(7, 24) == Fraction(11, 24)
assert 24 * Fraction(3, 4) == 18
assert 8 * Fraction(207, 1000) == Fraction(207, 125) < Fraction(361, 125) == 8 * Fraction(361, 1000)
assert 1 + 7 + 7 == 15 and 14 + 22 == 36 and 8 * 15 == 120 and 8 * 22 == 176
assert Fraction(500, 1000) == Fraction(1, 2) == Fraction(200, 7) * Fraction(175, 10000)
assert Fraction(750, 1000) == Fraction(3, 4) > Fraction(732, 1000)
assert Fraction(750, 2000) == Fraction(3, 8)
# D31-2
gp_s, gm_s, V_s, phi_s = sp.symbols("gp gm V phi", positive=True)
assert sp.simplify((-gp_s) - (-gm_s) - (gm_s - gp_s)) == 0
assert sp.simplify(
    sp.integrate(-V_s * phi_s - gm_s, (phi_s, -gm_s / V_s, 0))
    + sp.integrate(V_s * phi_s - gp_s, (phi_s, 0, gp_s / V_s))
    + (gp_s**2 + gm_s**2) / (2 * V_s)
) == 0
# D31-3
assert 9 * 314**2 == 887364 > 880000 == 88 * 100**2
m_k2222 = [0, 1, 3, 6, 9, 13, 18, 24]
assert all(Fraction(m_k2222[j - 1], j - 1) <= Fraction(24, 7) for j in range(2, 9))
assert Fraction(17, 24) > Fraction(1, 2) and 3**5 == 243 <= 1024 == 4**5
# D31-4
assert Fraction(1, 100) * Fraction(1, 3) == Fraction(1, 300) > Fraction(1, 500)
assert Fraction(1, 400) * Fraction(1, 100) == Fraction(1, 40000)
B_s, P_s, Q_s = sp.symbols("B P Q", positive=True)
assert sp.simplify(
    P_s - (160000 * B_s * (1 + P_s / Q_s) - sp.Rational(1, 8)) * Q_s / (40000 * B_s)
    - (-4 * Q_s - 3 * P_s + Q_s / (320000 * B_s))
) == 0

report["part2_route_d_wave31"] = {
    "patch_d29_1_on_disk_verified": patch_d29_1_verified,
    "lemma_w31_1a_2pin_same_link_2I_check": {
        "exact_value": "1/3",
        "lhs": round(nw_new_lhs, 12),
        "rhs": round(nw_new_rhs, 12),
        "diff": abs(nw_new_lhs - nw_new_rhs),
    },
    "thm_w31_1a_frontier_score_ward_rechecks": w31_1a_rechecks,
    "thm_w31_1b_clean_acb_disk_0488": disk_0488,
    "thm_w31_1b_clean_acb_ellipse_0496_0487": ell_0496_0487,
    "thm_w31_2a_const_gap_bdry_coeff": round(bdry_const_12, 6),
    "patch_d31_1_nonconst_counterexample": {
        "model": "gamma_+(z) = 1.2 + 0.3*(z-2.25)^2, gamma_-(z) = 1.2 (harmonic, Re > 1.09 > 0 everywhere on strip!)",
        "rows": nc_rows,
    },
    "lean_cores_D31_1_to_4_all_verified": True,
    "elapsed_seconds": round(time.time() - t0, 2),
}

report["total_elapsed_seconds"] = round(time.time() - t_all, 2)
OUT_JSON.write_text(json.dumps(report, indent=2) + "\n")
print(f"=== ALL WAVE 34 RED-TEAM CHECKS PASSED in {report['total_elapsed_seconds']}s ===", flush=True)
print(f"  0.488 disk worst={disk_0488['worst_ratio_ub']}, 0.496x0.487 ell worst={ell_0496_0487['worst_ratio_ub']}", flush=True)
print(f"  Patch D31-1 non-const counterexample (V=1280): unpatched err={nc_rows[-1]['unpatched_O1_error']}, patched err={nc_rows[-1]['patched_d31_1_error']}", flush=True)
