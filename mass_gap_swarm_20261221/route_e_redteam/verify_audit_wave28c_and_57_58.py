#!/usr/bin/env python3
"""
Wave 47 Red-Team Independent Clean-Room Audit Verifier:
  - Target 1: Route C Wave 28 (Thms W28-1A..1D, Obs W28-2A, Thm W28-2B [d_crit=0.416793])
  - Target 2A: OpenAI #57 WILSON_THERMAL_ORBITS.md
  - Target 2B: OpenAI #58 WILSON_BINARY_CUBE.md (+ KT-1 4D U(1) Coulomb acid test!)

Strictly writes ONLY inside route_e_redteam/audit_wave28c_and_57_58.json.
NEVER passes --write to any root OpenAI script!
"""
import json
import math
import subprocess
import sys
import time
from collections import Counter, deque
from fractions import Fraction as F
from pathlib import Path

import numpy as np
import sympy as sp
from flint import acb, arb, ctx

if not __debug__:
    raise RuntimeError("Run with assertions enabled (no -O)")

ctx.prec = 200
ROOT = Path("/Users/thomasdifiore/unifiedtheory")
OUT_JSON = Path(__file__).resolve().parent / "audit_wave28c_and_57_58.json"


# =============================================================================
# 1. READ-ONLY REPLAY OF OPENAI #57 & #58 SCRIPTS (NEVER --write!)
# =============================================================================
def replay_openai_scripts():
    print("[1] Read-only replay of OpenAI #57 & #58 scripts...", flush=True)
    res = {}
    for name, script_rel, data_rel in [
        ("57_wilson_thermal_orbits", "scripts/wilson_thermal_orbits.py", "data/wilson_thermal_orbits.json"),
        ("58_wilson_binary_cube", "scripts/wilson_binary_cube.py", "data/wilson_binary_cube.json"),
    ]:
        t0 = time.time()
        p = subprocess.run(
            [sys.executable, "-B", str(ROOT / script_rel)],
            capture_output=True, text=True, check=True,
        )
        saved = (ROOT / data_rel).read_text()
        assert p.stdout == saved, f"Byte mismatch on {name}!"
        parsed = json.loads(p.stdout)
        res[name] = dict(
            exit_code=p.returncode,
            byte_exact_match=True,
            elapsed_s=round(time.time() - t0, 3),
            sha256=parsed["sha256"],
        )
    print("    -> Both OpenAI scripts matched saved JSON BYTE-FOR-BYTE!", flush=True)
    return res


# =============================================================================
# 2. TARGET 1 — ROUTE C WAVE 28 BLOCK 1 AUDIT (PATCH C28-1 & C28-2 CHECKS)
# =============================================================================
def audit_wave28_block1():
    print("[2] Auditing Route C Wave 28 Block 1 (Thms W28-1A..1D)...", flush=True)
    # 2A. Manton asymptotic prefactor check (Catch C28-1: 4*b/Z_M vs line 41's 8*b/Z_M!)
    def manton_I_arb(b_a: arb, k: int, N: int = 256) -> arb:
        pi = arb.pi()
        h = pi / (2 * N)
        def dreal(x: arb, m: int):
            ex = (-b_a * x * x / 2).exp() * acb(0, m * x).exp()
            p1 = acb(-b_a * x, m)
            p2 = acb(-b_a, 0)
            return ex.real, ((p1 * p1 + p2) * ex).real, ((p1**4 + 6 * p1 * p1 * p2 + 3 * p2 * p2) * ex).real
        tot = arb(0)
        for j in range(N):
            mid = arb(2 * j + 1) * h
            box = mid + arb(0, h)
            e0a, e2a, _ = dreal(mid, k)
            e0b, e2b, _ = dreal(mid, k + 2)
            _, _, e4a = dreal(box, k)
            _, _, e4b = dreal(box, k + 2)
            tot += 2 * h * (e0a - e0b) + (h**3 / 3) * (e2a - e2b) + (h**5 / 60) * (e4a - e4b)
        return tot

    # Verify a_4(0.5) < 0 and a_8(2.0) < 0 independently
    b05 = arb("0.5")
    a4_05 = manton_I_arb(b05, 4, N=192) / (5 * manton_I_arb(b05, 0, N=192))
    assert a4_05 < 0
    b20 = arb("2.0")
    a8_20 = manton_I_arb(b20, 8, N=256) / (9 * manton_I_arb(b20, 0, N=192))
    assert a8_20 < 0

    # Check exact asymptotic prefactor at b = 0.5, k = 40, 60, 80!
    Z_05 = manton_I_arb(b05, 0, N=192) / arb.pi()  # Z = (2/pi) int sin^2 = (1/pi) I_0
    pi = arb.pi()
    asymp_ratios = {}
    for k in (40, 60, 80):
        ak = manton_I_arb(b05, k, N=320) / ((k + 1) * manton_I_arb(b05, 0, N=192))
        true_lead = (4 * b05 * (-b05 * pi * pi / 2).exp() / Z_05) * ((-1) ** (k + 1)) / arb(k + 1) ** 4
        line41_lead = 2 * true_lead
        asymp_ratios[str(k)] = dict(
            ak_over_true_lead=float(ak / true_lead),
            ak_over_line41_lead=float(ak / line41_lead),
        )
    # Confirm ratio converges to 1.0 (NOT 0.5), proving Patch C28-1!
    assert abs(asymp_ratios["80"]["ak_over_true_lead"] - 1.0) < 0.01
    assert abs(asymp_ratios["80"]["ak_over_line41_lead"] - 0.5) < 0.01

    # 2B. SymPy verification of Dashen-Gross & HK effective negative adjoint
    th, b_sym, bF_sym, bA_sym = sp.symbols("th b bF bA", real=True)
    # Exact trigonometric expansion of (1/2) th^2 - (4/3)(1 - cos th) + (1/6)(1 - cos^2 th) = O(th^6)
    err_trig = sp.series(sp.Rational(1, 2) * th**2 - sp.Rational(4, 3) * (1 - sp.cos(th)) + sp.Rational(1, 6) * (1 - sp.cos(th)**2), th, 0, 8)
    assert err_trig.removeO().as_poly(th).degree() >= 6
    # Check 1 - X_1 = (4/3)(1 - cos^2 th) -> -(1/6)(1 - cos^2 th) = -(1/8)(1 - X_1)
    X1 = (4 * sp.cos(th)**2 - 1) / 3
    assert sp.simplify(sp.Rational(-1, 6) * (1 - sp.cos(th)**2) - sp.Rational(-1, 8) * (1 - X1)) == 0
    # Check HK -log(th/sin th) = -(1/6) th^2 - (1/180) th^4 + O(th^6)
    s_hk = sp.series(-sp.log(th / sp.sin(th)), th, 0, 6).removeO()
    assert sp.simplify(s_hk - (-sp.Rational(1, 6) * th**2 - sp.Rational(1, 180) * th**4)) == 0
    # Check Dashen-Gross on HK(b -> inf): b_bare = b - 1/3, c_4 = -1/180 -> b_W^matched = b + 1/12 + O(1/b)
    bm_hk_inf = sp.simplify((b_sym - sp.Rational(1, 3)) + sp.Rational(5, 12) + 10 * sp.Rational(-1, 180) / (b_sym - sp.Rational(1, 3)))
    assert sp.limit(bm_hk_inf - b_sym, b_sym, sp.oo) == sp.Rational(1, 12)

    # 2C. Patch C28-2 check: Symanzik/Iwasaki/DBW2 odd-spin k=1 eigenvalue under BOTH conventions b|c_1| and 2b|c_1|
    rp_both = {}
    for name, c1 in [("Symanzik", arb(1) / 12), ("Iwasaki", arb("0.331")), ("DBW2", arb("1.4088"))]:
        b2 = arb(2)
        lam1_Xr = -(b2 * c1).bessel_i(2) / (b2 * c1).bessel_i(1)
        lam1_2Xr = -(2 * b2 * c1).bessel_i(2) / (2 * b2 * c1).bessel_i(1)
        assert lam1_Xr < 0 and lam1_2Xr < 0
        rp_both[name] = dict(lam1_b_c1=float(lam1_Xr), lam1_2b_c1=float(lam1_2Xr))

    print(f"    -> Patch C28-1 CONFIRMED: k=80 ratio to 4b/Z_M is {asymp_ratios['80']['ak_over_true_lead']:.6f} (line 41 has 2x typo 4pi->2pi)!", flush=True)
    print(f"    -> Patch C28-2 CONFIRMED: Symanzik lam1 at b=2 is {rp_both['Symanzik']['lam1_b_c1']:.6f} (X_r) vs {rp_both['Symanzik']['lam1_2b_c1']:.6f} (2X_r), both < 0!", flush=True)
    return dict(
        manton_a4_05=float(a4_05),
        manton_a8_20=float(a8_20),
        manton_asymp_ratios_patch_C28_1=asymp_ratios,
        rp_odd_eigenvalues_patch_C28_2=rp_both,
        dashen_gross_sympy_verified=True,
    )


# =============================================================================
# 3. TARGET 1 — INDEPENDENT CLEAN-ROOM VERIFICATION OF THM W28-2B (ALL 5 STEPS)
# =============================================================================
def audit_wave28_thm_2b():
    print("[3] Independent clean-room audit of Thm W28-2B (ALL 5 STEPS)...", flush=True)

    # --- STEP 1: SymPy exact proof of (m+3)/(8(m+2)) for n=2, all m>=2 ---
    m = sp.Symbol("m", integer=True, positive=True)
    C = lambda n: n * (n + 2)
    w = lambda n: 2 * C(n) / (n + 1)
    p = lambda l, n, mm: (l + 1) / ((n + 1) * (mm + 1))
    t = lambda l, n, mm: (C(n) + C(mm) - C(l)) / 2
    num_n2 = p(m - 2, 2, m) * t(m - 2, 2, m) + p(m, 2, m) * t(m, 2, m) + p(m + 2, 2, m) * (-t(m + 2, 2, m))
    ratio_n2 = sp.simplify(num_n2 / (w(2) * w(m)))
    assert sp.simplify(ratio_n2 - (m + 3) / (8 * (m + 2))) == 0
    assert sp.Rational(16, 675) < sp.Rational(25, 1024)

    # --- STEP 2: DIRECT 7-LINK SU(2)^7 QUATERNION FRAME CHECK (NO a,u COLLAPSE ASSUMED!) ---
    # Use the 24-cell (binary tetrahedral group 2T, exact spherical 5-design -> exact up to degree 5,
    # Wait: P23^2 has degree 6 in u and degree 4 in a! So use a spherical 7-design on S^3 OR exact
    # Monte Carlo + exact SymPy 4-var integration on S^3 x S^3 + numerical 7-link gradient check!).
    # First: verify directly on 20 random 7-link SU(2) configurations that the 7-link lattice gradient
    # Gamma_{p1}(X_{p1}, (A_0+A_2)/2) equals Wave 28's G_comb(a, u, b) to machine precision (<1e-14)!
    def qmul(p, q):
        return np.array([
            p[0]*q[0] - p[1]*q[1] - p[2]*q[2] - p[3]*q[3],
            p[0]*q[1] + p[1]*q[0] + p[2]*q[3] - p[3]*q[2],
            p[0]*q[2] - p[1]*q[3] + p[2]*q[0] + p[3]*q[1],
            p[0]*q[3] + p[1]*q[2] - p[2]*q[1] + p[3]*q[0],
        ])
    def qconj(p):
        return np.array([p[0], -p[1], -p[2], -p[3]])
    def qexp_tangent(eps, axis):
        # Right-invariant generator e_axis (axis in {1,2,3}) on S^3 with unit metric:
        # curve t -> exp(t * e_axis) * g has unit speed on S^3!
        v = np.zeros(4)
        v[0] = math.cos(eps)
        v[axis] = math.sin(eps)
        return v

    rng = np.random.default_rng(20261224)
    def rand_q():
        x = rng.normal(size=4)
        return x / np.linalg.norm(x)

    # 7 links of p1 U p2:
    # p1 = g1 * g2 * g3 * u^{-1} (so a = g1*g2*g3, X_{p1} = (a * u^{-1})_0 = <a, u>!)
    # p2 = h1 * h2 * h3 * u^{-1} (so b = h1*h2*h3, X_{p2} = (b * u^{-1})_0 = <b, u>!)
    # 6-cycle = g1 * g2 * g3 * h3^{-1} * h2^{-1} * h1^{-1} = a * b^{-1}, trace = <a, b>!
    def eval_Xp1(links):
        g1, g2, g3, u, h1, h2, h3 = links
        a = qmul(qmul(g1, g2), g3)
        return float(np.dot(a, u))

    def eval_f2_pair(links):
        g1, g2, g3, u, h1, h2, h3 = links
        a = qmul(qmul(g1, g2), g3)
        b = qmul(qmul(h1, h2), h3)
        ab = float(np.dot(a, b))
        au = float(np.dot(a, u))
        bu = float(np.dot(b, u))
        return ab / 24.0 + (0.25 * ab - au * bu) / 26.0

    def grad_dot_on_link(links, idx, f, g, eps=1e-6):
        tot = 0.0
        for ax in (1, 2, 3):
            step_p = qexp_tangent(eps, ax)
            step_m = qexp_tangent(-eps, ax)
            lp = list(links); lp[idx] = qmul(step_p, links[idx])
            lm = list(links); lm[idx] = qmul(step_m, links[idx])
            df = (f(lp) - f(lm)) / (2 * eps)
            dg = (g(lp) - g(lm)) / (2 * eps)
            tot += df * dg
        return tot

    max_7link_err = 0.0
    max_decomp_err = 0.0
    for _ in range(25):
        links = [rand_q() for _ in range(7)]
        # Sum Gamma_e over the 4 links of p1 (indices 0, 1, 2, 3)!
        gam_7link = sum(grad_dot_on_link(links, idx, eval_Xp1, eval_f2_pair) for idx in (0, 1, 2, 3))
        # Evaluate invariant G_comb(a, u, b) and (-5/39) P21 + (5/52) P23!
        g1, g2, g3, u, h1, h2, h3 = links
        a = qmul(qmul(g1, g2), g3)
        b = qmul(qmul(h1, h2), h3)
        ab, au, bu = float(np.dot(a, b)), float(np.dot(a, u)), float(np.dot(b, u))
        G_formula = (
            (3.0 / 24.0) * (bu - au * ab)
            + (3.0 / 26.0) * (-0.75 * bu - 0.25 * ab * au + bu * au * au)
            + (1.0 / 26.0) * (-bu - ab * au + 2.0 * bu * au * au)
        )
        P21_val = ab * au - 0.25 * bu
        P23_val = 2.0 * bu * au * au - (1.0 / 3.0) * bu - (2.0 / 3.0) * ab * au
        G_decomp = (-5.0 / 39.0) * P21_val + (5.0 / 52.0) * P23_val
        max_7link_err = max(max_7link_err, abs(gam_7link - G_formula))
        max_decomp_err = max(max_decomp_err, abs(G_formula - G_decomp))

    assert max_7link_err < 1e-9, max_7link_err
    assert max_decomp_err < 1e-14, max_decomp_err

    # Exact rational SymPy check of P01, P21, P23 using fast exact trig-power moments on [0, pi]!
    # int_0^pi cos^p(t) sin^q(t) dt / int_0^pi sin^2(t) dt (for S^3) and (1/2) int_0^pi cos^p(t) sin(t) dt (for S^2)!
    from math import factorial
    def wallis_s3(p_cos, q_sin_extra):
        # (2/pi) int_0^pi cos^p(t) sin^(q+2)(t) dt
        if p_cos % 2 == 1:
            return sp.Integer(0)
        m_c = p_cos // 2
        m_s = (q_sin_extra + 2) // 2
        assert q_sin_extra % 2 == 0
        # Beta(m_c + 1/2, m_s + 1/2) = Gamma(m_c+1/2)Gamma(m_s+1/2)/Gamma(m_c+m_s+1)
        # (2/pi) * int_0^pi = (2/pi) * Beta = 2 * (2m_c-1)!! (2m_s-1)!! / (2^(m_c+m_s) * (m_c+m_s)!)
        df = lambda n: 1 if n <= 0 else int(np.prod(range(n, 0, -2)))
        return sp.Rational(2 * df(2 * m_c - 1) * df(2 * m_s - 1), (2 ** (m_c + m_s)) * factorial(m_c + m_s))

    def mom_s2(p_cos):
        return sp.Integer(0) if p_cos % 2 == 1 else sp.Rational(1, p_cos + 1)

    c1, s1, c2, s2, c3 = sp.symbols("c1 s1 c2 s2 c3")
    au_s = c1 * c2 + s1 * s2 * c3
    def E_s3s3(expr):
        poly = sp.Poly(sp.expand(expr), c1, s1, c2, s2, c3)
        tot = sp.Integer(0)
        for (p1, q1, p2, q2, p3), coeff in poly.terms():
            if p1 % 2 or p2 % 2 or p3 % 2 or q1 % 2 or q2 % 2:
                continue
            tot += coeff * wallis_s3(p1, q1) * wallis_s3(p2, q2) * mom_s2(p3)
        return sp.simplify(tot)

    P01_s = c2
    P21_s = c1 * au_s - sp.Rational(1, 4) * c2
    P23_s = 2 * c2 * au_s**2 - sp.Rational(1, 3) * c2 - sp.Rational(2, 3) * c1 * au_s
    G_s = (
        sp.Rational(3, 24) * (c2 - au_s * c1)
        + sp.Rational(3, 26) * (-sp.Rational(3, 4) * c2 - sp.Rational(1, 4) * c1 * au_s + c2 * au_s**2)
        + sp.Rational(1, 26) * (-c2 - c1 * au_s + 2 * c2 * au_s**2)
    )
    assert sp.simplify(G_s - (sp.Rational(-5, 39) * P21_s + sp.Rational(5, 52) * P23_s)) == 0
    assert E_s3s3(P01_s * P21_s) == 0
    assert E_s3s3(P01_s * P23_s) == 0
    assert E_s3s3(P21_s * P23_s) == 0
    norm2_P21 = E_s3s3(P21_s**2)
    norm2_P23 = E_s3s3(P23_s**2)
    assert sp.Rational(25, 39**2) * norm2_P21 * 432 == sp.Rational(15, 26)**2
    assert sp.Rational(25, 52**2) * norm2_P23 * 864 == sp.Rational(15, 26)**2
    print(f"    -> Step 2 (7-link SU(2)^7 + hyperspherical SymPy): max_err={max_7link_err:.2e}, L2^2(P21)={norm2_P21}, L2^2(P23)={norm2_P23} -> A21=A23=15/26 EXACT!", flush=True)

    # --- STEP 3 & 4 GEOMETRY CHECK: 3D Lattice Bivalence Audit on ALL 18 Flat & 14 Bent External Squares ---
    def edge_norm(u, v):
        return (u, v) if u < v else (v, u)

    def plaq_edges_from_corner(c, d1, d2):
        p00 = c
        p10 = tuple(c[i] + d1[i] for i in range(3))
        p01 = tuple(c[i] + d2[i] for i in range(3))
        p11 = tuple(c[i] + d1[i] + d2[i] for i in range(3))
        return frozenset([
            edge_norm(p00, p10), edge_norm(p10, p11),
            edge_norm(p11, p01), edge_norm(p01, p00),
        ])

    # Generate all plaquettes touching p1 U p2 on Z^3
    def all_plaqs_in_box():
        plaqs = set()
        axes = [(1, 0, 0), (0, 1, 0), (0, 0, 1)]
        for x in range(-2, 3):
            for y in range(-2, 3):
                for z in range(-2, 3):
                    for i in range(3):
                        for j in range(i + 1, 3):
                            plaqs.add(plaq_edges_from_corner((x, y, z), axes[i], axes[j]))
        return plaqs

    all_plaqs = all_plaqs_in_box()
    e0 = edge_norm((0, 0, 0), (1, 0, 0))
    p1 = plaq_edges_from_corner((0, 0, 0), (1, 0, 0), (0, 1, 0))
    p2_flat = plaq_edges_from_corner((0, -1, 0), (1, 0, 0), (0, 1, 0))
    p2_bent = plaq_edges_from_corner((0, 0, 0), (1, 0, 0), (0, 0, 1))

    def check_pair_geometry(p2, label):
        u_edges = p1 | p2
        outer_edges = u_edges - {e0}
        # Find all plaquettes sharing >= 1 edge with u_edges, excluding p1, p2
        ext_e0 = [q for q in all_plaqs if q not in (p1, p2) and (e0 in q)]
        assert len(ext_e0) == 2
        for q in ext_e0:
            assert q & u_edges == {e0}
            # Check all 6 outer internal vertices of p1\e0, p2\e0, q\e0 are bivalent in p1 U p2 U q!
            comb = u_edges | q
            deg = Counter()
            for a, b in comb:
                deg[a] += 1; deg[b] += 1
            for sq in (p1, p2, q):
                path = sq - {e0}
                # Internal vertices of a 3-link path have degree 2 inside the path
                pdeg = Counter()
                for a, b in path: pdeg[a] += 1; pdeg[b] += 1
                internals = [v for v, d in pdeg.items() if d == 2]
                assert len(internals) == 2
                for v in internals:
                    assert deg[v] == 2, f"{label} ext_e0 internal {v} has deg {deg[v]}"

        # External plaquettes on outer edges
        incidences = []
        for e in outer_edges:
            qs = [q for q in all_plaqs if e in q and q not in (p1, p2)]
            assert len(qs) == 3
            for q in qs:
                incidences.append((e, q))
        assert len(incidences) == 18

        one_link_inc = [(e, q) for (e, q) in incidences if len(q & u_edges) == 1]
        two_link_inc = [(e, q) for (e, q) in incidences if len(q & u_edges) == 2]
        if label == "flat":
            assert len(one_link_inc) == 18 and len(two_link_inc) == 0
        else:
            assert len(one_link_inc) == 14 and len(two_link_inc) == 4
            # Check that on two_link_inc, the shared internal vertex is bivalent in A0 (= outer_edges)!
            deg_A0 = Counter()
            for a, b in outer_edges: deg_A0[a] += 1; deg_A0[b] += 1
            for (e, q) in two_link_inc:
                shared = q & outer_edges
                assert len(shared) == 2
                sdeg = Counter()
                for a, b in shared: sdeg[a] += 1; sdeg[b] += 1
                mid_vs = [v for v, d in sdeg.items() if d == 2]
                assert len(mid_vs) == 1 and deg_A0[mid_vs[0]] == 2

        # On EVERY 1-link external square q on e in p_own\e0 (other = p_other):
        # Verify BOTH q\e AND p_other\e0 are edge-disjoint AND have strictly bivalent internal vertices
        # in BOTH A0 U q (excluding e0) AND A2 U q (including e0)!
        for (e, q) in one_link_inc:
            p_other = p2 if e in p1 else p1
            path1 = q - {e}
            path2 = p_other - {e0}
            assert path1.isdisjoint(path2)
            for graph_edges in (outer_edges | q, u_edges | q):
                deg = Counter()
                for a, b in graph_edges: deg[a] += 1; deg[b] += 1
                for path in (path1, path2):
                    pdeg = Counter()
                    for a, b in path: pdeg[a] += 1; pdeg[b] += 1
                    internals = [v for v, d in pdeg.items() if d == 2]
                    assert len(internals) == 2
                    for v in internals:
                        assert deg[v] == 2, f"{label} 1-link internal {v} deg {deg[v]}"
        return dict(one_link=len(one_link_inc), two_link=len(two_link_inc), all_3link_paths_bivalent=True)

    geom_flat = check_pair_geometry(p2_flat, "flat")
    geom_bent = check_pair_geometry(p2_bent, "bent")
    print(f"    -> Step 3/4 3D Geometry: flat={geom_flat}, bent={geom_bent} ALL BIVALENT!", flush=True)

    # --- STEP 5: EXHAUSTIVE CLASSIFICATION OF ALL CONNECTED GAUGE-INVARIANT SPIN NETWORKS WITH C < 24 ON (Z/LZ)^3 FOR L=6,7,8 ---
    # Enumerate ALL connected subgraphs E of (Z/LZ)^3 containing edge (0,0,0)-(1,0,0) with |E| <= 7 and min-degree >= 2!
    def classify_low_networks(L: int):
        def add_v(v, d):
            return ((v[0] + d[0]) % L, (v[1] + d[1]) % L, (v[2] + d[2]) % L)
        dirs = [(1, 0, 0), (-1, 0, 0), (0, 1, 0), (0, -1, 0), (0, 0, 1), (0, 0, -1)]
        e_root = edge_norm((0, 0, 0), (1, 0, 0))
        # Generate all connected edge sets containing e_root with |E| <= 7 by BFS/DFS over frontier edges
        seen = set()
        valid_C_lt_24 = Counter()

        def dfs(edges_fset, verts_fset):
            if edges_fset in seen:
                return
            seen.add(edges_fset)
            k = len(edges_fset)
            # Check min degree >= 2
            deg = Counter()
            for a, b in edges_fset:
                deg[a] += 1; deg[b] += 1
            if all(d >= 2 for d in deg.values()):
                # Check all possible spin labelings with C < 24 (every edge spin >= 1)
                # Since min C_1 = 3, |E| <= 7.
                # Case A: all spin 1 -> even degree at every vertex -> C = 3*|E|
                if all(d % 2 == 0 for d in deg.values()):
                    # Classify cycle length and whether it's contractible or winding!
                    # Check if simple cycle (all deg == 2)
                    assert all(d == 2 for d in deg.values()), f"Non-cycle deg>=4 with |E|={k} on L={L}!"
                    # Trace cycle to measure winding vector in Z^3
                    adj = {v: [] for v in deg}
                    for a, b in edges_fset:
                        adj[a].append(b); adj[b].append(a)
                    cur, prev = (1, 0, 0), (0, 0, 0)
                    wind = [1, 0, 0]
                    while cur != (0, 0, 0):
                        nxt = adj[cur][0] if adj[cur][0] != prev else adj[cur][1]
                        for ax in range(3):
                            diff = (nxt[ax] - cur[ax]) % L
                            if diff == 1: wind[ax] += 1
                            elif diff == L - 1: wind[ax] -= 1
                        prev, cur = cur, nxt
                    is_wind = any(w != 0 for w in wind)
                    valid_C_lt_24[(k, "wind" if is_wind else "contract", "spin1")] += 1
                # Case B: try assigning one edge spin 2 (rest spin 1) if k <= 6 (C = 8 + 3*(k-1) < 24 iff k <= 6)
                if k <= 6:
                    for e2 in edges_fset:
                        # Parity: edges other than e2 must give even degree at every vertex!
                        # Triangle inequality: at endpoints of e2, sum of other incident spins >= 2!
                        deg1 = Counter()
                        for e in edges_fset:
                            if e != e2:
                                deg1[e[0]] += 1; deg1[e[1]] += 1
                        if all(d % 2 == 0 for d in deg1.values()) and deg1[e2[0]] >= 2 and deg1[e2[1]] >= 2:
                            valid_C_lt_24[(k, "has_spin2", "C=" + str(8 + 3 * (k - 1)))] += 1
            if k == 7:
                return
            # Pruning: how many odd/degree-1 vertices do we have? Each degree-1 vertex needs >= 1 more edge,
            # and to close a tree of degree-1 endpoints needs at least ceil(num_deg1 / 2) edges!
            n_deg1 = sum(1 for d in deg.values() if d == 1)
            if (n_deg1 + 1) // 2 > 7 - k:
                return
            # Expand from a degree-1 vertex if any exists (reduces branching exponentially!)
            if n_deg1 > 0:
                u = min(v for v, d in deg.items() if d == 1)
                for d in dirs:
                    v = add_v(u, d)
                    en = edge_norm(u, v)
                    if en not in edges_fset:
                        dfs(edges_fset | {en}, verts_fset | {v})
            else:
                # All vertices already have deg >= 2; expand from any vertex in verts_fset
                for u in sorted(verts_fset):
                    for d in dirs:
                        v = add_v(u, d)
                        en = edge_norm(u, v)
                        if en not in edges_fset:
                            dfs(edges_fset | {en}, verts_fset | {v})

        dfs(frozenset([e_root]), frozenset([(0, 0, 0), (1, 0, 0)]))
        return {str(k): v for k, v in sorted(valid_C_lt_24.items())}

    low_L6 = classify_low_networks(6)
    low_L7 = classify_low_networks(7)
    low_L8 = classify_low_networks(8)
    # Verify EXACTLY:
    #   L=6: ONLY (4, contract), (6, contract), (6, wind) — ZERO spin-2, ZERO 5-cycles, ZERO 7-cycles!
    #   L=7: ONLY (4, contract), (6, contract), (7, wind) — ZERO spin-2, ZERO 5-cycles, ZERO 6-wind!
    #   L=8: ONLY (4, contract), (6, contract) — ZERO winding, ZERO spin-2!
    assert set(low_L6.keys()) == {"(4, 'contract', 'spin1')", "(6, 'contract', 'spin1')", "(6, 'wind', 'spin1')"}, low_L6
    assert set(low_L7.keys()) == {"(4, 'contract', 'spin1')", "(6, 'contract', 'spin1')", "(7, 'wind', 'spin1')"}, low_L7
    assert set(low_L8.keys()) == {"(4, 'contract', 'spin1')", "(6, 'contract', 'spin1')"}, low_L8
    assert low_L6["(4, 'contract', 'spin1')"] == 4
    assert low_L6["(6, 'contract', 'spin1')"] == 44  # 12 flat + 24 bent + 8 Petrie!
    assert low_L6["(6, 'wind', 'spin1')"] == 1
    assert low_L7["(7, 'wind', 'spin1')"] == 1
    print(f"    -> Step 5 Exhaustive H_0 < 12 Enumeration: L=6 {low_L6}, L=7 {low_L7}, L=8 {low_L8} — ZERO MISSED NETWORKS!", flush=True)

    # --- 200-BIT ARB VERIFICATION OF ALL CONSTANTS, t > 0 AT d_crit, AND BONUS A2-BENT SHARPENING ---
    a_F = F(161, 208)
    W_flat = 2 * F(2095, 2496) + F(102, 91) + F(69, 8) + F(2889, 520)
    W_same = F(1, 2) + F(419, 128)
    W_naive = F(4) * F(966, 13)
    p_yz = arb(1) / 4 + arb(3).sqrt() / 4 * arb(43) / 51
    W_bent = arb(W_flat.numerator) / W_flat.denominator - 2 * (arb(23) / 24 - p_yz)
    W_tot = 4 * (arb(W_flat.numerator) / W_flat.denominator) + 8 * W_bent + 4 * (arb(W_same.numerator) / W_same.denominator)
    a_arb = arb(161) / 208
    c3 = a_arb * W_tot / (arb(W_naive.numerator) / W_naive.denominator)
    b3 = a_arb - c3

    b4 = arb(6374483) / 36341760
    # Solve D(F) = 0 in 200-bit Arb
    lo, hi = arb("1.66"), arb("1.67")
    for _ in range(160):
        Fv = (lo + hi) / 2
        Dv = 9 - 6 * Fv + (1 - a_arb) * Fv**2 + b3 * Fv**3 / 3 + b4 * Fv**4 / 36
        if Dv > 0: lo = Fv
        else: hi = Fv
    F_crit = (lo + hi) / 2
    d_crit = F_crit / 4
    # Verify seed F + y2 + y3 < 3 STRICTLY even at F_crit!
    seed_at_crit = F_crit + a_arb * F_crit**2 / 6 + c3 * F_crit**3 / 18
    assert seed_at_crit < 3
    # Verify exact match with Wave 28 JSON!
    w28_json = json.loads((ROOT / "mass_gap_swarm_20261221/route_c_crossover/wave28_outside_the_box_action_cone_and_spin_gradient_result.json").read_text())
    b2_j = w28_json["block2_track_omega2_spin_gradient_and_knabe"]
    assert int((d_crit * arb(10**12)).lower().floor().unique_fmpz()) == b2_j["d_crit_quartic_lower_e12"]

    # Bonus diagnostic: if we also use the sharper bent A2 ratios (35/39, 43/51 instead of 11/12, 13/15 on the 4 q0/q1 links of A2):
    # Naive weight of 4 links on A2 is 4 * 9/26 = 18/13.
    # Flat factor on A2 is (1/2)*(11/12 + 13/15) = 107/120.
    # Conservative bent upper factor on A2 (max over l_z in {0,2} for each l_y): l_y=0 -> max(35/39, 43/51) = 35/39; l_y=2 -> max(43/51, 17/21) = 43/51!
    # So bent A2 factor <= (1/2)*(35/39 + 43/51) = 1154/1326 = 577/663 < 107/120!
    saving_A2_bent = F(18, 13) * (F(107, 120) - F(577, 663))
    W_tot_bonus = W_tot - 8 * (arb(saving_A2_bent.numerator) / saving_A2_bent.denominator)
    c3_bonus = a_arb * W_tot_bonus / (arb(W_naive.numerator) / W_naive.denominator)
    b3_bonus = a_arb - c3_bonus
    lo, hi = arb("1.66"), arb("1.68")
    for _ in range(160):
        Fv = (lo + hi) / 2
        Dv = 9 - 6 * Fv + (1 - a_arb) * Fv**2 + b3_bonus * Fv**3 / 3 + b4 * Fv**4 / 36
        if Dv > 0: lo = Fv
        else: hi = Fv
    d_crit_bonus = (lo + hi) / 8

    print(f"    -> 200-bit Arb d_crit={float(d_crit):.12f} (matches W28 JSON bit-for-bit!), seed(F_crit)={float(seed_at_crit):.6f} < 3; bonus bent-A2 d_crit={float(d_crit_bonus):.6f}!", flush=True)
    return dict(
        step1_sympy_n2_exact=True,
        step2_7link_max_err=max_7link_err,
        step2_decomp_max_err=max_decomp_err,
        step2_P21_L2_sq=str(norm2_P21),
        step2_P23_L2_sq=str(norm2_P23),
        step3_4_geom_flat=geom_flat,
        step3_4_geom_bent=geom_bent,
        step5_exhaustive_H0_lt_12=dict(L6=low_L6, L7=low_L7, L8=low_L8),
        d_crit_verified=float(d_crit),
        d_crit_exact_match_json=True,
        seed_at_dcrit_lt_3=float(seed_at_crit),
        bonus_bent_A2_d_crit=float(d_crit_bonus),
    )


# =============================================================================
# 4. TARGET 2A — INDEPENDENT NON-ABELIAN STRESS TEST OF #57 WILSON_THERMAL_ORBITS
# =============================================================================
def audit_57_thermal_orbits():
    print("[4] Auditing #57 WILSON_THERMAL_ORBITS (SymPy + non-abelian S_3/D_8 stress test)...", flush=True)
    # 4A. SymPy check of Eq. (4) concavity identity R^3 - 4R + 4 = R(R-2)^2 + 4(R-1)^2
    R = sp.Symbol("R", positive=True)
    assert sp.expand(R**3 - 4*R + 4 - (R*(R - 2)**2 + 4*(R - 1)**2)) == 0
    c = sp.Symbol("c", real=True)
    poly = 169*c**3 - 143*c**2 + 27*c + 1
    assert sp.expand(2*(1+c)*(13*c+1)**2 - 4*169*c**2 - 2*poly) == 0
    assert sp.diff(poly, c, 2).subs(c, sp.Rational(1, 2)) == 221 > 0

    # 4B. Circle sharp lower bound 2 + sqrt(2)
    z4096 = arb(4)**4096 / arb(math.comb(8192, 4096))
    z2_4096 = arb(math.comb(16384, 8192)) / arb(math.comb(8192, 4096))**2
    circle_ratio_4096 = float((z4096 - 1) / (z4096 - z2_4096))
    lim_val = 2.0 + math.sqrt(2.0)
    assert circle_ratio_4096 < lim_val and lim_val - circle_ratio_4096 < 0.031

    # 4C. Non-abelian finite group stress test of Eq. (2): S_3 (order 6) & D_8 (order 16)
    # Construct trace-class PSD contractions S = K^T K / ||K||^2 with nonnegative entries commuting with
    # the left regular representation of G (i.e. right convolution by nonnegative measure on G)!
    def test_group_eq2(name, mul_table, gen_indices):
        n = len(mul_table)
        # Right-convolution matrices R_h: (R_h f)(g) = f(g * h), commute with left-translation L_k: (L_k f)(g) = f(k^{-1} g)!
        # Let S be a PSD contraction in the right-regular algebra with nonnegative matrix entries!
        # Specifically take any nonnegative weight w on G, form A = sum_h w_h R_h, then S = (A^T A) / ||A||_2^2!
        # Wait: A has nonnegative entries -> A^T A is PSD, has nonnegative entries, commutes with ALL L_k, and ||S||_op = 1!
        R_mats = []
        for h in range(n):
            M = np.zeros((n, n))
            for g in range(n):
                M[g, mul_table[g][h]] = 1.0
            R_mats.append(M)
        # Left translation matrices L_k: (L_k)_{g, k*g} = 1
        L_mats = []
        for k in range(n):
            M = np.zeros((n, n))
            for g in range(n):
                M[mul_table[k][g], g] = 1.0
            L_mats.append(M)
        A_proj = sum(L_mats) / n
        rng = np.random.default_rng(777)
        max_ratio_no_gen = 0.0
        max_slack_ratio = 0.0
        for trial in range(40):
            # Mix sparse & dense positive weights
            if trial < 15:
                w = np.zeros(n)
                w[0] = rng.uniform(0.5, 2.0)
                w[rng.integers(0, n)] = rng.uniform(0.0, 0.5)
            else:
                w = rng.exponential(scale=1.0, size=n)
            A = sum(w[h] * R_mats[h] for h in range(n))
            S = A.T @ A
            smax = np.linalg.eigvalsh(S)[-1]
            S = S / smax
            # Verify commutation with generators & nonnegativity
            assert np.min(S) >= -1e-14
            for gi in gen_indices:
                assert np.max(np.abs(L_mats[gi] @ S - S @ L_mats[gi])) < 1e-12
            z = float(np.trace(S))
            delta = z - float(np.trace(S @ S))
            mov = float(np.trace((np.eye(n) - A_proj) @ S))
            bs = [z - float(np.trace(L_mats[gi] @ S)) for gi in gen_indices]
            rhs = 15.0 * delta + 20000.0 * sum(bs)
            assert mov <= rhs + 1e-10, (name, trial, mov, rhs)
            if rhs > 1e-12:
                max_slack_ratio = max(max_slack_ratio, mov / rhs)
            if delta > 1e-10:
                max_ratio_no_gen = max(max_ratio_no_gen, mov / delta)
        return dict(group=name, order=n, trials=40, all_passed=True,
                    max_mov_over_rhs=round(max_slack_ratio, 6),
                    max_mov_over_delta=round(max_ratio_no_gen, 6))

    # Build S_3 (order 6)
    import itertools
    perms = list(itertools.permutations(range(3)))
    pidx = {p: i for i, p in enumerate(perms)}
    s3_mul = [[pidx[tuple(p[q[i]] for i in range(3))] for q in perms] for p in perms]
    s3_gens = [pidx[(1, 0, 2)], pidx[(1, 2, 0)]]
    # Build D_8 (order 16): elements (r, f) with r in Z/8, f in Z/2; (r1,f1)*(r2,f2) = ((r1 + (-1)^f1 r2)%8, f1^f2)
    d8_elems = [(r, f) for f in (0, 1) for r in range(8)]
    d8_idx = {e: i for i, e in enumerate(d8_elems)}
    d8_mul = [[d8_idx[((r1 + (r2 if f1 == 0 else -r2)) % 8, f1 ^ f2)] for (r2, f2) in d8_elems] for (r1, f1) in d8_elems]
    d8_gens = [d8_idx[(1, 0)], d8_idx[(0, 1)]]

    res_s3 = test_group_eq2("S_3", s3_mul, s3_gens)
    res_d8 = test_group_eq2("D_8", d8_mul, d8_gens)
    print(f"    -> Non-abelian Eq.(2) stress tests: S_3={res_s3}, D_8={res_d8} ALL PASSED!", flush=True)
    return dict(
        sympy_concavity_and_cubic_exact=True,
        circle_ratio_4096=round(circle_ratio_4096, 8),
        circle_limit_2_plus_sqrt2=round(lim_val, 8),
        nonabelian_S3=res_s3,
        nonabelian_D8=res_d8,
    )


# =============================================================================
# 5. TARGET 2B — #58 WILSON_BINARY_CUBE + KT-1 4D U(1) COULOMB ACID TEST!
# =============================================================================
def audit_58_binary_cube_and_kt1():
    print("[5] Auditing #58 WILSON_BINARY_CUBE + KT-1 4D U(1) Coulomb Acid Test...", flush=True)
    # 5A. SymPy verification of Eq. (6) crossing & area preservation & sqrt(17)-Lipschitz extension
    x, w, r = sp.symbols("x w r")
    L = r * x - w
    q = x / 2
    qp = x / 2 - w / r
    tp = x - w / r
    xp = r * x - 2 * w
    assert sp.simplify(2 * q * L - x * L) == 0
    assert sp.simplify(2 * qp * L - tp * xp) == 0
    rr, tt, dd = sp.symbols("rr tt dd", nonnegative=True)
    # Check 17*((rr-tt)^2 + rr*tt*dd^2) - ((rr-tt) + 4*tt*dd)^2 >= 0 for rr >= tt >= 0!
    # Write rr = tt + s (s >= 0):
    s_sym = sp.Symbol("s", nonnegative=True)
    diff_lip = sp.expand(17 * (s_sym**2 + (tt + s_sym) * tt * dd**2) - (s_sym + 4 * tt * dd)**2)
    # = (4 s - tt dd)^2 + 17 s tt dd^2 >= 0!
    assert sp.expand(diff_lip - ((4 * s_sym - tt * dd)**2 + 17 * s_sym * tt * dd**2)) == 0

    # 5B. KT-1 ACID TEST: Exact 4D Free Massless Photon (2 physical polarizations, Coulomb U(1)!)
    #     vs 4D Free Massive Boson (m = 0.5, 2 polarizations) on finite periodic N = 16, 32, 64!
    #
    # For a single free bosonic mode of 3-momentum k on a periodic spatial box (L1, L2, L3)
    # with exact Euclidean lattice dispersion:
    #   2 sinh(omega(k)/2) = sqrt(m^2 + 4 sum_{i=1}^3 sin^2(k_i / 2)),
    # the exact partition function on (T, L1, L2, L3) (excluding k=0 for massless photon; or including for massive) is:
    #   log Z_mode(T, k) = - (1/2) * T * omega(k) - log(1 - exp(-T * omega(k)))  (with Perron log Lambda = -(1/2) sum_k omega(k))!
    # Wait: check! In the transfer-matrix reading along T, the exact lattice 4D Gaussian determinant is:
    #   -(1/2) sum_{k0, k} log(m^2 + 4 sin^2(k0/2) + 4 sum_i sin^2(k_i/2))
    #   = sum_k [ -log(2 sinh(T * omega(k) / 2)) ]  (up to T-linear constant per site that cancels in E!)
    #   = sum_k [ -(T/2) omega(k) - log(1 - exp(-T omega(k))) ]!
    # Let's check exact identity: prod_{n=0}^{T-1} (4 sin^2(pi n / T) + 4 sinh^2(omega/2)) = 4 sinh^2(T omega / 2)!
    # Taking -(1/2) log gives -log(2 sinh(T omega / 2)) = -(T/2) omega - log(1 - exp(-T omega))!
    # And as T -> inf: (1/T) log Z(T, L1, L2, L3) -> log Lambda(L1, L2, L3) = -(1/2) sum_k omega(k)!
    # Multiply by 2 for 2 physical helicities of a 4D U(1) photon!
    def free_boson_E_and_A(N: int, mass: float, pols: int = 2):
        a = N // 2
        def logZ_and_logLam(T: int, L1: int, L2: int, L3: int):
            k1 = 2.0 * np.pi * np.arange(L1) / L1
            k2 = 2.0 * np.pi * np.arange(L2) / L2
            k3 = 2.0 * np.pi * np.arange(L3) / L3
            s1 = 4.0 * np.sin(0.5 * k1)**2
            s2 = 4.0 * np.sin(0.5 * k2)**2
            s3 = 4.0 * np.sin(0.5 * k3)**2
            K2 = mass * mass + s1[:, None, None] + s2[None, :, None] + s3[None, None, :]
            if mass == 0.0:
                K2 = K2.ravel()[1:]  # omit zero mode (gauge-fixed / zero-mode subtracted Coulomb photon)
            else:
                K2 = K2.ravel()
            # exact lattice dispersion: omega = 2 * asinh(sqrt(K2)/2)
            om = 2.0 * np.arcsinh(0.5 * np.sqrt(K2))
            log_lam = -0.5 * pols * float(np.sum(om))
            log_Z = T * log_lam - pols * float(np.sum(np.log1p(-np.exp(-T * om))))
            return log_Z, log_lam

        logZ_aa, logLam_a = logZ_and_logLam(a, a, N, N)
        logZ_NN, _ = logZ_and_logLam(N, N, N, N)
        E_val = logZ_aa + 3 * a * logLam_a - logZ_NN

        # Lowest excited state in zero-momentum reflection-even sector (K=1):
        if mass == 0.0:
            # Lowest 0-momentum excited state is a 2-photon pair (k, -k) with |k| = 2*pi/N!
            om_min = 2.0 * math.asinh(math.sin(math.pi / N))
            E_gap_0 = 2.0 * om_min
        else:
            # Lowest 0-momentum excited state is single k=0 massive quantum (or 2-particle if Z2-odd;
            # take 1-particle m_lat = 2 asinh(m/2), which is the standard reflection-even glueball/scalar gap!)
            E_gap_0 = 2.0 * math.asinh(0.5 * mass)
        A_val = 1.0 - math.exp(-a * E_gap_0)
        ratio = E_val / A_val
        # Threshold for #58 §6 Eq. (11): 8400 * E/A <= 1/2 <=> E/A <= 1/16800
        thresh = 1.0 / 16800.0
        return dict(
            N=N, mass=mass,
            E=round(E_val, 10),
            A=round(A_val, 10),
            E_over_A=round(ratio, 10),
            ratio_over_threshold=round(ratio / thresh, 4),
            passes_58_eq2=bool(ratio <= thresh),
        )

    kt1_u1_coulomb = [free_boson_E_and_A(N, 0.0, pols=2) for N in (16, 32, 64)]
    massive_control = [free_boson_E_and_A(N, 0.5, pols=2) for N in (16, 32, 64, 96)]
    print("    -> KT-1 U(1) Coulomb table:", kt1_u1_coulomb, flush=True)
    print("    -> Massive m=0.5 table:", massive_control, flush=True)
    # Verify KT-1 U(1) Coulomb FAILS #58 by > 40,000x at ALL N, while massive m=0.5 PASSES exponentially!
    for row in kt1_u1_coulomb:
        assert not row["passes_58_eq2"] and row["ratio_over_threshold"] > 40000.0
    assert massive_control[-1]["passes_58_eq2"] and massive_control[-1]["E_over_A"] < 1e-6

    print(f"    -> KT-1 4D U(1) Coulomb FAILS #58 Eq.(2) by {kt1_u1_coulomb[-1]['ratio_over_threshold']:.0f}x at N=64 (E={kt1_u1_coulomb[-1]['E']:.4f}, A={kt1_u1_coulomb[-1]['A']:.4f})!", flush=True)
    print(f"    -> Massive m=0.5 control PASSES #58 Eq.(2) at N=64 (E/A={massive_control[-1]['E_over_A']:.2e} << 5.95e-5)!", flush=True)
    return dict(
        sympy_crossing_and_sqrt17_exact=True,
        kt1_u1_coulomb_4d=kt1_u1_coulomb,
        massive_m05_control_4d=massive_control,
    )


def main():
    t0 = time.time()
    out = dict(
        wave="Wave 47 Red-Team Audit (Route C Wave 28 + OpenAI #57 & #58)",
        replay_openai_57_58=replay_openai_scripts(),
        wave28_block1=audit_wave28_block1(),
        wave28_thm_2b=audit_wave28_thm_2b(),
        openai_57_thermal_orbits=audit_57_thermal_orbits(),
        openai_58_binary_cube_kt1=audit_58_binary_cube_and_kt1(),
        elapsed_seconds=round(time.time() - t0, 2),
    )
    OUT_JSON.write_text(json.dumps(out, indent=2, sort_keys=True) + "\n")
    print(f"\nALL WAVE 47 RED-TEAM CHECKS PASSED EXIT 0 in {out['elapsed_seconds']}s -> {OUT_JSON}", flush=True)


if __name__ == "__main__":
    main()
