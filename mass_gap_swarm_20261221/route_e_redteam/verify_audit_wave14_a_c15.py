#!/usr/bin/env python3
"""
Wave 14 Red-Team Verification Script (Agent 5 / Route E):
  Auditing Route A Wave 14 (WAVE14_INFO_CYCLES_AND_CLAY_OS04.md),
  Route C Wave 15 (WAVE15_NONABELIAN_R0_AND_A16_LOCK.md), and
  Route F Wave 14 (WAVE14_8STAR_W2_AND_2STEP_RG_LAB.md).

Strictly inside /Users/thomasdifiore/unifiedtheory/mass_gap_swarm_20261221/route_e_redteam/.
Writes audit_wave14_a_c15.json and exits 0 iff ALL independent checks pass.
"""
import json
import math
import os
import sys
import time
from itertools import combinations, product
from pathlib import Path

os.environ["VECLIB_MAXIMUM_THREADS"] = "1"
os.environ["OMP_NUM_THREADS"] = "1"
os.environ["OPENBLAS_NUM_THREADS"] = "1"

import numpy as np
import sympy as sp
from flint import arb as A, ctx

ctx.prec = 160

ROOT = Path("/Users/thomasdifiore/unifiedtheory")
OUT_DIR = ROOT / "mass_gap_swarm_20261221/route_e_redteam"
OUT_JSON = OUT_DIR / "audit_wave14_a_c15.json"


# =============================================================================
# PART 1: ROUTE A WAVE 14 AUDIT
# =============================================================================
def audit_route_a_wave14():
    t0 = time.time()

    # 1A. SymPy check of Lemma 14.1 (Jeffreys-Hellinger convexity & tangent inequality)
    s, s0, t = sp.symbols("s s0 t", positive=True)
    phi = 4 * s * sp.sinh(s)
    c = 2 * sp.cosh(s)
    dphi_dc = sp.simplify(sp.diff(phi, s) / sp.diff(c, s))
    d2phi_dc2 = sp.simplify(sp.diff(dphi_dc, s) / sp.diff(c, s))
    assert sp.simplify(dphi_dc - (2 + 2 * s * sp.coth(s))) == 0
    assert sp.simplify(d2phi_dc2 - (sp.sinh(2 * s) - 2 * s) / (2 * sp.sinh(s) ** 3)) == 0
    # Verify exact u -> 1- limit
    J_lim = A(2) * A(2).sqrt() * (A(1) + A(2).sqrt()).log()
    assert float(J_lim.lower()) > 2.492900

    # 1B. Check Lemma 14.2 (Hellinger-1/2 vs Renyi-2/3 gain) in 160-bit Arb
    I5_ub = A(984) / A(10**9)
    N_big = 81920
    k_big = A(6785) / (A(1000) * A(N_big))
    u_r2 = (-k_big * A(40960)).exp()
    u_r4 = (-k_big * A(128)).exp()
    H12_r2 = float(((A(1) - A(1) / (A(1) + u_r2).sqrt()) - I5_ub / A(2)).lower())
    H12_r4 = float(((A(1) - A(1) / (A(1) + u_r4).sqrt()) - I5_ub / A(2)).lower())
    assert H12_r2 >= 0.016399 and H12_r4 >= 0.291021

    # 1C. CRITICAL CHECK: Does N=32 TAN 0-MK trace/info seed actually rely on unproved H_2(16; 32^3)?
    # Check wave8_3clock_extreme on N=32 with BOTH standard hist[32]=[(16, z0)] AND strict trace-only
    # hist[32]=[(19, (19/16)*z0)] (where H_{32/19}(19; 32^3) IS rigorously proved by Lemma 12.1 p=19/16)!
    sys.path.insert(0, str(ROOT / "mass_gap_swarm_20261221/route_a_pressure"))
    import wave8_3clock_extreme as w8

    P16 = A(93690) / A(100000)
    z0_32 = w8.arb_inv_h_bin_lower(A(2), (-P16.log()).upper())
    # Trace whether Method 1 in arb_compute_C2_best EVER uses a_p = 16 during tan32!
    orig_C2 = w8.arb_compute_C2_best
    used_ap16_method1 = {"count": 0, "min_ap_seen": 999}
    def spy_C2(t_v, s_v, s1_v, s2_v, a_p, z_ap, rho):
        used_ap16_method1["min_ap_seen"] = min(used_ap16_method1["min_ap_seen"], a_p)
        if a_p == 16:
            # Check whether Method 1 (binary) beat Method 2 (telescoping, which ONLY uses Y0(16)<=Y(z0)!)
            used_ap16_method1["count"] += 1
        return orig_C2(t_v, s_v, s1_v, s2_v, a_p, z_ap, rho)
    w8.arb_compute_C2_best = spy_C2
    try:
        tan32_orig = w8.certify_tan_3clock_arb("N32_spy", 32, 16, P16, [], 1.72,
                                               use_purity=True, instant_jump_t1=19, max_t=2600)
    finally:
        w8.arb_compute_C2_best = orig_C2

    # Also test strict trace-only: replace Method 1 with +inf whenever a_p == 16 (keeping ONLY Method 2,
    # which uses ONLY Y_0(16; 32^3) <= Y(z0) — 100% valid from U(16; 32^3) <= exp(-z0)!!):
    def trace_only_C2(t_v, s_v, s1_v, s2_v, a_p, z_ap, rho):
        if a_p > 16:
            return orig_C2(t_v, s_v, s1_v, s2_v, a_p, z_ap, rho)
        # Pure Method 2 telescoping (ONLY uses Y_0(16) = log(1+U(16)) <= Y(z_ap)!):
        v = w8.arb_frac(t_v, a_p)
        alpha = w8.arb_frac(a_p, t_v)
        Y0 = w8.arb_Y(z_ap).upper()
        r1 = w8.arb_frac(s1_v, t_v)
        r2 = w8.arb_frac(s2_v, t_v)
        b1 = (r1 * Y0 / (A(1) - alpha)).upper()
        assert b1 < A(10) and b1.expm1().upper() < A(1)
        for _ in range(16):
            e1 = (r1 * Y0 + alpha * b1).expm1().upper()
            assert e1 < A(1)
            b1 = (e1 ** v).log1p().upper()
        B2 = (r2 * (r1 * Y0 + alpha * b1)).upper()
        b2 = (B2 / (A(1) - alpha)).upper()
        exp1 = w8.arb_frac(s_v - t_v, s_v - a_p)
        exp2 = w8.arb_frac(t_v - a_p, s_v - a_p)
        rho_pow = (rho ** exp2).upper()
        for _ in range(18):
            e2a = b2.expm1().upper()
            if e2a <= A(0):
                break
            e2t = ((e2a ** exp1) * rho_pow).upper()
            b2 = (B2 + alpha * e2t.log1p()).upper()
        return b2.expm1().upper()

    # Wait: ALSO check whether a_p = 17, 18 satisfy Lemma 12.1 Holder jump condition for u32_tan!
    u32 = (-z0_32).exp()
    holder_checks = {}
    for ap_test in [17, 18, 19]:
        p_j = A(ap_test) / A(16)
        lhs_j = A(2) * (p_j - A(1)) / (p_j * (A(1) + u32 ** p_j))
        rhs_j = u32 ** (A(2) - p_j)
        holder_checks[str(ap_test)] = {
            "lhs": round(float(lhs_j.lower()), 5),
            "rhs": round(float(rhs_j.upper()), 5),
            "passes": bool(lhs_j > rhs_j),
        }

    # Test strict trace-only C2 (using ONLY Method 2 for a_p=16, and standard C2 for a_p >= 17 where Holder passes):
    w8.arb_compute_C2_best = trace_only_C2
    try:
        tan32_trace_only = w8.certify_tan_3clock_arb("N32_trace_only", 32, 16, P16, [], 1.72,
                                                     use_purity=True, instant_jump_t1=19, max_t=2600)
        trace_only_ok = True
        trace_only_gap = tan32_trace_only["certified_gap_lb"]
    except Exception as ex:
        trace_only_ok = False
        trace_only_gap = str(ex)
    finally:
        w8.arb_compute_C2_best = orig_C2

    # 1D. Verify Lemma 14.3 exact K_wt = 720 in SymPy & C_lat = 27*pi^2/2
    y1, y2, y3, y4 = sp.symbols("y1 y2 y3 y4")
    P_sym = sp.expand((1 + y1**2 + y2**2 + y3**2 + y4**2) ** 3)
    max_l1 = 0
    for g1 in range(7):
        for g2 in range(7 - g1):
            for g3 in range(7 - g1 - g2):
                for g4 in range(7 - g1 - g2 - g3):
                    dP = sp.diff(P_sym, y1, g1, y2, g2, y3, g3, y4, g4)
                    poly_d = sp.Poly(dP, y1, y2, y3, y4)
                    l1 = sum(abs(int(c_v)) for c_v in poly_d.coeffs()) if dP != 0 else 0
                    if l1 > max_l1:
                        max_l1 = l1
    assert max_l1 == 720

    # 1E. Verify Patch A14-1 (Free-field :phi^2: satisfies [UV-3pt] with kappa_3 = 8 G(x12)G(x23)G(x31) > 0!)
    # Compute exact 4D free massive scalar propagator G_m(x) on 12^4 torus (m = 1.0) and verify kappa_3(:phi^2:) > 0!
    L_s = 12
    ks = 2 * np.pi * np.arange(L_s) / L_s
    s2 = 2 * (1 - np.cos(ks))
    denom = 1.0 + s2[:, None, None, None] + s2[None, :, None, None] + s2[None, None, :, None] + s2[None, None, None, :]
    G_4d = np.fft.ifftn(1.0 / denom).real
    # Three distinct sites (0,0,0,0), (1,0,0,0), (0,1,0,0) -> distances 1, 1, sqrt(2)
    g12 = float(G_4d[1, 0, 0, 0])
    g23 = float(G_4d[1, 1, 0, 0])
    g31 = float(G_4d[0, 1, 0, 0])
    kappa3_free_phi2 = 8.0 * g12 * g23 * g31
    assert kappa3_free_phi2 > 1e-5

    return {
        "elapsed_s": round(time.time() - t0, 3),
        "sympy_lem14_1_verified": True,
        "J_m2_u1_limit": round(float(J_lim.mid()), 6),
        "H12_row2_lb": round(H12_r2, 6),
        "H12_row4_lb": round(H12_r4, 6),
        "tan32_ap16_spy": used_ap16_method1,
        "tan32_holder_checks_p17_18_19": holder_checks,
        "tan32_strict_trace_only_ok": trace_only_ok,
        "tan32_strict_trace_only_gap": trace_only_gap,
        "tan32_orig_gap": tan32_orig["certified_gap_lb"],
        "sympy_K_wt_exact": max_l1,
        "patch_A14_1_free_phi2_kappa3": round(kappa3_free_phi2, 8),
    }


# =============================================================================
# PART 2: ROUTE C WAVE 15 AUDIT (including Patch C15-1 1/8 vs 1/16 catch!)
# =============================================================================
def audit_route_c_wave15():
    t0 = time.time()

    # 2A. SymPy check of Bianchi-breaking commutator trace = 1 - 2 sin^4(alpha)
    al = sp.Symbol("alpha", real=True)
    I2 = sp.eye(2)
    s1 = sp.Matrix([[0, 1], [1, 0]])
    s2 = sp.Matrix([[0, -sp.I], [sp.I, 0]])
    P1 = sp.cos(al) * I2 + sp.I * sp.sin(al) * s1
    P2 = sp.cos(al) * I2 + sp.I * sp.sin(al) * s2
    P3 = sp.cos(al) * I2 - sp.I * sp.sin(al) * s1
    P4 = sp.cos(al) * I2 - sp.I * sp.sin(al) * s2
    tr_half = sp.simplify(sp.re((P1 * P2 * P3 * P4).trace()) / 2)
    assert sp.simplify(tr_half - (1 - 2 * sp.sin(al) ** 4)) == 0

    # 2B. Prove Patch C15-1 catch on O(2) 2x2 Alice probability: exact factor is 1/8, NOT 1/16!
    def z2x2_u1_o2(b_val, W_sign=+1, Kmax=45):
        b = A(str(b_val))
        zu = A(0)
        for n in range(-Kmax, Kmax + 1):
            m = abs(n)
            im = b.bessel_i(m)
            zu += (im ** 4) * (1 if W_sign == 1 else (-1) ** m)
        i0 = b.bessel_i(0)
        zo = ((i0 + 1) / 2) ** 4 + ((i0 - 1) / 2) ** 4
        for m in range(1, Kmax + 1):
            am = b.bessel_i(m) / 2
            zo += 2 * (am ** 4) * (2 if W_sign == 1 else 2 * (-1) ** m)
        return float(zu), float(zo)

    # Check exact b=0 (7/8 = 0.875!), b=0.85..2.50, and b=20 (-> 0.0, vs buggy 0.50!):
    zu0, zo0 = z2x2_u1_o2(0.0001, +1)
    assert abs((1.0 - (zu0 / 8.0) / zo0) - 0.875) < 1e-4
    assert abs((1.0 - (zu0 / 16.0) / zo0) - 0.9375) < 1e-4
    zu20, zo20 = z2x2_u1_o2(20.0, +1, Kmax=60)
    alice_true_b20 = 1.0 - (zu20 / 8.0) / zo20
    alice_bug_b20 = 1.0 - (zu20 / 16.0) / zo20
    assert alice_true_b20 < 1e-5 and abs(alice_bug_b20 - 0.5) < 1e-5

    o2_alice_corrected = []
    for bv in (0.85, 1.0, 1.5, 2.0, 2.5):
        zup, zop = z2x2_u1_o2(bv, +1)
        zum, zom = z2x2_u1_o2(bv, -1)
        o2_alice_corrected.append({
            "b": bv,
            "alice_prob_plus_corrected": round(1.0 - (zup / 8.0) / zop, 6),
            "alice_prob_minus_corrected": round(1.0 - (zum / 8.0) / zom, 6),
            "alice_prob_plus_buggy_16": round(1.0 - (zup / 16.0) / zop, 6),
        })

    # 2C. Independent Z^4 check that A=18 has ZERO deleted-face 4-cycle lock (S_12 vs C_6)
    def cube_plaqs(base, dirs):
        plaqs = []
        for idx_m in range(3):
            a, b = [dirs[k] for k in range(3) if k != idx_m]
            m = dirs[idx_m]
            for s_v in (0, 1):
                pt = list(base); pt[m] += s_v
                plaqs.append((tuple(pt), a, b))
        return frozenset(plaqs)

    def plaq_edges(p):
        pt, a, b = p
        pa = list(pt); pa[a] += 1
        pb = list(pt); pb[b] += 1
        return frozenset([(pt, a), (tuple(pb), a), (pt, b), (tuple(pa), b)])

    # Equatorial 12-face sphere S_12: symmetric difference of 4 boundary cubes of [0,1]^4 along 2 axes (say axes 2,3):
    # Wait: S_12 is the boundary of the 4-cube minus 4 cubes? Specifically: 4 cubes sharing 4 faces in a ring around a plaquette!
    # Check: take 4 cubes around a common plaquette? No, 4 cubes around a common edge? Wait: take [0,1]^4 boundary (8 cubes = 24 faces);
    # split into two 4-cube hemispheres of 12 faces? Wait: 4 boundary cubes around a vertex share 6 faces -> 4*6 - 6*2 = 12 faces!
    S12 = (cube_plaqs((0, 0, 0, 0), (0, 1, 2))
           ^ cube_plaqs((0, 0, 0, 0), (0, 1, 3))
           ^ cube_plaqs((0, 0, 0, 0), (0, 2, 3))
           ^ cube_plaqs((0, 0, 0, 0), (1, 2, 3)))
    assert len(S12) == 12
    S12_edges = frozenset().union(*(plaq_edges(p) for p in S12))
    max_shared_edges_S12_C6 = 0
    for base in product(range(-2, 3), repeat=4):
        for dirs in combinations(range(4), 3):
            Cp = cube_plaqs(base, dirs)
            if len(Cp & S12) == 0:
                Ce = frozenset().union(*(plaq_edges(p) for p in Cp))
                max_shared_edges_S12_C6 = max(max_shared_edges_S12_C6, len(Ce & S12_edges))
    assert max_shared_edges_S12_C6 == 2

    return {
        "elapsed_s": round(time.time() - t0, 3),
        "sympy_bianchi_1_minus_2sin4_verified": True,
        "patch_C15_1_alice_b0_true_0875_vs_bug_09375": True,
        "patch_C15_1_alice_b20_true_vs_bug": [round(alice_true_b20, 8), round(alice_bug_b20, 8)],
        "patch_C15_1_o2_alice_table_corrected": o2_alice_corrected,
        "A18_S12_C6_max_shared_edges": max_shared_edges_S12_C6,
    }


# =============================================================================
# PART 3: ROUTE F WAVE 14 AUDIT (B_8STAR Geometry, Disjoint (2Z)^4, & Dirac Monopole!)
# =============================================================================
def audit_route_f_wave14():
    t0 = time.time()
    sys.path.insert(0, str(ROOT / "mass_gap_swarm_20261221/route_f_formal_comp"))
    import wave14_8star_and_rg2_lab as rf14

    geom = rf14.build_b8star_geometry()
    assert len(geom["verts"]) == 8
    assert geom["int_plaqs"].shape == (24, 4)
    assert geom["bdy_pairs"].shape == (144, 2)
    assert abs(geom["r_eff_int_K4"] - 0.5) < 1e-12

    # 3A. Verify DIRAC_MONOPOLE_SHELL is 100% legal SU(2)^144 exterior AND encloses exact 2*pi 3D magnetic flux!
    W_mono = rf14.make_b8star_exterior("SU2", "DIRAC_MONOPOLE_SHELL")
    norms = np.linalg.norm(W_mono, axis=1)
    assert np.all(np.isfinite(W_mono)) and np.max(np.abs(norms - 1.0)) < 1e-13

    # Compute total 3D magnetic flux through all 6 faces of [0,1]^3 (at x0 = 0) using dirac_monopole_link_angle:
    # Outward-oriented plaquette sum around [0,1]^3:
    def face_flux(p0, e1, e2):
        p1 = tuple(p0[i] + e1[i] for i in range(4))
        p2 = tuple(p1[i] + e2[i] for i in range(4))
        p3 = tuple(p0[i] + e2[i] for i in range(4))
        fl = (rf14.dirac_monopole_link_angle(p0, p1)
              + rf14.dirac_monopole_link_angle(p1, p2)
              + rf14.dirac_monopole_link_angle(p2, p3)
              + rf14.dirac_monopole_link_angle(p3, p0))
        # Wrap to (-pi, pi] (removes the 2*pi Dirac string piercing the z=0 face!)
        return ((fl + math.pi) % (2.0 * math.pi)) - math.pi

    ex, ey, ez = (0, 1, 0, 0), (0, 0, 1, 0), (0, 0, 0, 1)
    # 6 outward faces of [0,1]^3:
    fluxes = [
        face_flux((0, 0, 0, 1), ex, ey),       # z=1 (+z outward)
        -face_flux((0, 0, 0, 0), ex, ey),      # z=0 (-z outward)
        face_flux((0, 1, 0, 0), ey, ez),       # x=1 (+x outward)
        -face_flux((0, 0, 0, 0), ey, ez),      # x=0 (-x outward)
        face_flux((0, 0, 1, 0), ez, ex),       # y=1 (+y outward)
        -face_flux((0, 0, 0, 0), ez, ex),      # y=0 (-y outward)
    ]
    total_flux = sum(fluxes)
    # Exact total wrapped flux must equal 2*pi (q = 1 Dirac monopole!)
    assert abs(total_flux - 2.0 * math.pi) < 1e-6

    # 3B. Verify exact disjoint (2Z)^4 tiling of B_8STAR on T_6^4 (all 648 even vertices covered once, max_dt_fine = 2!)
    L = 6
    disj8 = []
    seen = set()
    for b0, b1, b2, b3 in product(range(0, L, 2), repeat=4):
        blk = frozenset(
            (b0 + d0, b1 + d1, b2 + d2, b3 + d3)
            for d0, d1, d2, d3 in product([0, 1], repeat=4)
            if (d0 + d1 + d2 + d3) % 2 == 0
        )
        assert len(blk) == 8
        for v in blk:
            assert v not in seen
            seen.add(v)
        disj8.append((b3 // 2, blk))
    assert len(seen) == L**4 // 2 and len(disj8) == (L // 2) ** 4

    # Check coarse block-time step |t_blk(B) - t_blk(B')| <= 1 (i.e., fine time step <= 2!)
    v_to_t = {v: tb for tb, blk in disj8 for v in blk}
    PAIRS_8 = [(a, b) for a in range(8) for b in range(a + 1, 8) if (a ^ 1) != b]
    def step(v, s):
        ax, sgn = s // 2, (1 if s % 2 == 0 else -1)
        w = list(v); w[ax] = (w[ax] + sgn) % L
        return tuple(w)

    max_dtb = 0
    for tb, blk in disj8:
        n_int, n_bdy = 0, 0
        for v in blk:
            for a, b in PAIRS_8:
                vp = step(step(v, a), b)
                if vp in blk:
                    n_int += 1
                else:
                    n_bdy += 1
                    tbp = v_to_t[vp]
                    dtb = min((tb - tbp) % (L // 2), (tbp - tb) % (L // 2))
                    max_dtb = max(max_dtb, dtb)
        assert n_int == 48 and n_bdy == 144
    assert max_dtb == 1  # 1 coarse block-time step = 2 fine ticks => gamma_OS >= (1/2) log(1 / alpha_2^{disj})!

    return {
        "elapsed_s": round(time.time() - t0, 3),
        "b8star_r_eff_K4": geom["r_eff_int_K4"],
        "dirac_monopole_legal_su2_144": True,
        "dirac_monopole_3d_flux_over_2pi": round(total_flux / (2.0 * math.pi), 8),
        "disj_B8STAR_6_4_n_blocks": len(disj8),
        "disj_B8STAR_max_coarse_dt": max_dtb,
    }


def main():
    t_all = time.time()
    out = {
        "route_a_wave14": audit_route_a_wave14(),
        "route_c_wave15": audit_route_c_wave15(),
        "route_f_wave14": audit_route_f_wave14(),
    }
    out["total_elapsed_s"] = round(time.time() - t_all, 3)
    out["all_assertions_passed"] = True
    OUT_JSON.write_text(json.dumps(out, indent=2) + "\n")
    print(json.dumps(out, indent=2))


if __name__ == "__main__":
    main()
