#!/usr/bin/env python3
"""
Wave 77 Clean-Room Adversarial Red-Team Verifier:
  Target 1: Route C Wave 38 (WAVE38_KS_WORLD_RECORD_AND_CT_SEAM_POISSON.md,
            verify_wave38_ks_world_record_and_ct_seam_poisson.py, CheckWave38Algebra.lean)
  Target 2: OpenAI #111-#114 (WILSON_DIRECTIONAL_GROWTH, WILSON_FLAT_PATHS,
            WILSON_ISLAND_SURFACE, WILSON_SEAM_EDGE) + WilsonDirectionalGrowth.lean

Strictly READ-ONLY outside route_e_redteam/.
"""

import hashlib
import itertools
import json
import math
import os
import re
import time
from fractions import Fraction

import flint
from flint import arb, acb, fmpq as F, ctx
import mpmath as mp
import numpy as np
import sympy as sp

ctx.prec = 200
mp.mp.dps = 35

ROOT = "/Users/thomasdifiore/unifiedtheory"
SWARM = os.path.join(ROOT, "mass_gap_swarm_20261221")
OUT_DIR = os.path.join(SWARM, "route_e_redteam")
OUT_JSON = os.path.join(OUT_DIR, "audit_wave77_38c_and_openai_111_114.json")


def arb_lt(a: arb, b: arb) -> bool:
    assert a.is_finite() and b.is_finite()
    return arb(a.upper()) < arb(b.lower())


# ==============================================================================
# PART 1: ROUTE C WAVE 38 CLEAN-ROOM FIRST-PRINCIPLES AUDIT
# ==============================================================================

def qmul(a, b):
    return np.array([
        a[0]*b[0] - a[1]*b[1] - a[2]*b[2] - a[3]*b[3],
        a[0]*b[1] + a[1]*b[0] + a[2]*b[3] - a[3]*b[2],
        a[0]*b[2] - a[1]*b[3] + a[2]*b[0] + a[3]*b[1],
        a[0]*b[3] + a[1]*b[2] - a[2]*b[1] + a[3]*b[0],
    ], dtype=np.float64)


def qconj(a):
    return np.array([a[0], -a[1], -a[2], -a[3]], dtype=np.float64)


def s3_grad_and_lap(fn, qs, eps_g=1e-6, eps_l=1e-4):
    """
    Compute exact S^3 tangent gradient (via 3 orthonormal left-invariant vector fields
    E_a q = q * e_a, a=1,2,3) and Laplace-Beltrami Delta f = sum_a E_a^2 f at qs = [q_0, ...].
    """
    n_vars = len(qs)
    f0 = fn(qs)
    grads = []
    lap = 0.0
    basis = [
        np.array([0.0, 1.0, 0.0, 0.0]),
        np.array([0.0, 0.0, 1.0, 0.0]),
        np.array([0.0, 0.0, 0.0, 1.0]),
    ]
    cg, sg = math.cos(eps_g), math.sin(eps_g)
    cl, sl = math.cos(eps_l), math.sin(eps_l)
    for k in range(n_vars):
        g_k = np.zeros(3)
        qk = qs[k]
        for a in range(3):
            qka = qmul(qk, basis[a])
            qs_p = list(qs); qs_p[k] = qk * cg + qka * sg
            qs_m = list(qs); qs_m[k] = qk * cg - qka * sg
            g_k[a] = (fn(qs_p) - fn(qs_m)) / (2.0 * eps_g)
            qs_lp = list(qs); qs_lp[k] = qk * cl + qka * sl
            qs_lm = list(qs); qs_lm[k] = qk * cl - qka * sl
            lap += (fn(qs_lp) - 2.0 * f0 + fn(qs_lm)) / (eps_l * eps_l)
        grads.append(g_k)
    return grads, lap


def audit_wave38_first_principles():
    # 1.1 Independent verification of P120 (600-cell 11-design) & P48 (2O 7-design)
    def dfact(n):
        r = 1
        while n > 1:
            r *= n
            n -= 2
        return r

    def exact_s3_mon(p0, p1, p2, p3):
        if (p0 | p1 | p2 | p3) & 1:
            return Fraction(0)
        a, b, c, d = p0 // 2, p1 // 2, p2 // 2, p3 // 2
        return Fraction(dfact(2*a-1)*dfact(2*b-1)*dfact(2*c-1)*dfact(2*d-1),
                        (2**(a+b+c+d)) * math.factorial(a+b+c+d+1))

    # Build 2*P120 in Z[phi]
    pts120 = []
    for i in range(4):
        for s in (-2, 2):
            v = [(0, 0)] * 4; v[i] = (s, 0); pts120.append(tuple(v))
    for sg in itertools.product((-1, 1), repeat=4):
        pts120.append(tuple((s, 0) for s in sg))
    va, vb = [0, 1, -1, 0], [1, 0, 1, 0]
    for p in itertools.permutations(range(4)):
        if sum(1 for i in range(4) for j in range(i+1, 4) if p[i] > p[j]) % 2 == 0:
            for s0, s1, s2 in itertools.product((-1, 1), repeat=3):
                v = [(0, 0)] * 4
                for k, sk in enumerate((s0, s1, s2)):
                    v[p[k]] = (sk * va[k], sk * vb[k])
                pts120.append(tuple(v))
    assert len(set(pts120)) == 120
    # Verify every point has norm^2 = (4, 0) in Z[phi] and antipodal closure
    s120 = set(pts120)
    for pt in pts120:
        neg = tuple((-a, -b) for a, b in pt)
        assert neg in s120
        na = sum(a*a + b*b for a, b in pt)
        nb = sum(2*a*b + b*b for a, b in pt)
        assert (na, nb) == (4, 0)

    # Verify all 126 even monomials deg <= 10 on P120 (vectorized exact Z[phi]!)
    p120a = np.array([[c[0] for c in pt] for pt in pts120], dtype=object)
    p120b = np.array([[c[1] for c in pt] for pt in pts120], dtype=object)
    # Precompute even powers 0,2,4,6,8,10 per coordinate
    pows = {}
    for ix in range(4):
        ca, cb = p120a[:, ix], p120b[:, ix]
        ca2, cb2 = ca*ca + cb*cb, 2*ca*cb + cb*cb
        pows[(ix, 0)] = (np.ones(120, dtype=object), np.zeros(120, dtype=object))
        va, vb = pows[(ix, 0)]
        for k in range(1, 6):
            va, vb = va*ca2 + vb*cb2, va*cb2 + vb*ca2 + vb*cb2
            pows[(ix, 2 * k)] = (va, vb)

    mon120 = 0
    for deg in (0, 2, 4, 6, 8, 10):
        h = deg // 2
        for i0 in range(h + 1):
            for i1 in range(h - i0 + 1):
                for i2 in range(h - i0 - i1 + 1):
                    i3 = h - i0 - i1 - i2
                    va, vb = pows[(0, 2*i0)]
                    for ix, pw in ((1, 2*i1), (2, 2*i2), (3, 2*i3)):
                        if pw:
                            wa, wb = pows[(ix, pw)]
                            va, vb = va*wa + vb*wb, va*wb + vb*wa + vb*wb
                    sa, sb = int(np.sum(va)), int(np.sum(vb))
                    assert sb == 0
                    assert Fraction(sa, 120 * (2**deg)) == exact_s3_mon(2*i0, 2*i1, 2*i2, 2*i3)
                    mon120 += 1
    assert mon120 == 126

    # Build 2*P48 in Z[sqrt(2)] and verify group closure 2T < 2O + 7-design (330 monomials)
    pts24 = []
    for i in range(4):
        for s in (-2, 2):
            v = [(0, 0)] * 4; v[i] = (s, 0); pts24.append(tuple(v))
    for sg in itertools.product((-1, 1), repeat=4):
        pts24.append(tuple((s, 0) for s in sg))
    pts48 = list(pts24)
    for i in range(4):
        for j in range(i + 1, 4):
            for si in (-1, 1):
                for sj in (-1, 1):
                    v = [(0, 0)] * 4; v[i] = (0, si); v[j] = (0, sj); pts48.append(tuple(v))
    assert len(set(pts48)) == 48
    s48 = set(pts48)
    # Check 2T normal action on 2O (exact bijection!)
    for g in pts24:
        ga = [c[0] for c in g]
        img = set()
        for q in pts48:
            qa = [c[0] for c in q]; qb = [c[1] for c in q]
            ra = [
                (ga[0]*qa[0] - ga[1]*qa[1] - ga[2]*qa[2] - ga[3]*qa[3]) // 2,
                (ga[0]*qa[1] + ga[1]*qa[0] + ga[2]*qa[3] - ga[3]*qa[2]) // 2,
                (ga[0]*qa[2] - ga[1]*qa[3] + ga[2]*qa[0] + ga[3]*qa[1]) // 2,
                (ga[0]*qa[3] + ga[1]*qa[2] - ga[2]*qa[1] + ga[3]*qa[0]) // 2,
            ]
            rb = [
                (ga[0]*qb[0] - ga[1]*qb[1] - ga[2]*qb[2] - ga[3]*qb[3]) // 2,
                (ga[0]*qb[1] + ga[1]*qb[0] + ga[2]*qb[3] - ga[3]*qb[2]) // 2,
                (ga[0]*qb[2] - ga[1]*qb[3] + ga[2]*qb[0] + ga[3]*qb[1]) // 2,
                (ga[0]*qb[3] + ga[1]*qb[2] - ga[2]*qb[1] + ga[3]*qb[0]) // 2,
            ]
            img.add(tuple(zip(ra, rb)))
        assert img == s48

    # 1.2 FIRST-PRINCIPLES S^3 PDE VERIFICATION of R_3 = (-Delta/2)^{-1}(2 B(f1, f2))
    # on star3, adj_chain, opp_chain, and corner using LITERAL 4-link plaquettes!
    # Recall: f1 = (d/6) sum X_p, f2 = B(f1, f1) where B(f, g) = (1/2) H0^{-1} Q sum_e grad_e f . grad_e g,
    # H0 = -(1/2) sum_e Delta_e.
    # For single pair (p1, p2) sharing 1 edge u:
    #   X1 = Re(a1^* u), X2 = Re(u), A0 = Re(a1) = a1_0.
    #   In f1 = X_p (units of d/6):
    #     B(X1, X2) = (1/2) H0^{-1} Q (grad_u X1 . grad_u X2)
    #     grad_u X1 . grad_u X2 = a1_0 - X1 X2.
    #     Wait: H0(a1_0) = 3 * (3/2) a1_0? Each of 6 outer links of (p1,p2) has C_1 = 3 -> H0(A0) = (1/2)*(6*3)*A0 = 9 A0!
    #     No, for A2 = A0 - X1 X2 (6 spin-1 + 1 spin-2 edge): C = 6*3 + 8 = 26 -> H0(A2) = 13 A2!
    #     Wait: a1_0 - X1 X2 = (3/4)*a1_0 + (1/4)*a1_0 - X1 X2 = (3/4)*A0 + (1/4)*A0 ... check:
    #     E_u[X1 X2] = (1/4) a1_0, so (a1_0 - X1 X2) = (3/4) A0 + (A0/4 - X1 X2) = (3/4) A0 - (X1 X2 - A0/4)!
    #     Wait: let's check H0(a1_0 - X1 X2) on 7 actual links directly!
    rng = np.random.default_rng(77)

    def rand_q():
        v = rng.normal(size=4)
        return v / np.linalg.norm(v)

    # Verify star3 R_3 = S_star3 = -(4/455)*(a12 X3 + a13 X2 + a23 X1) + (2/91)*X1 X2 X3!
    # 3 plaquettes sharing 1 common edge u, and outer products a1, a2, a3 (each 3 links -> factor 3 in Delta_a_i!):
    # X1 = a1.u, X2 = a2.u, X3 = a3.u (on gauge-fixed coords, each a_i has 3 links so H0_ai = (3/2)*(-Delta_ai), H0_u = (1/2)*(-Delta_u)).
    # For a pair (1,2): f2_{12} = (1/2) * [ (3/4)/9 * a12 + (1/4)/13 * (a12 - 4 X1 X2) ]?
    # Check: (1/2)*((3/4)/9) = 1/24; (1/2)*((1/4)/13) = 1/104!
    # Wait: B(f1, f1) has factor 2 for unordered pair {1,2} -> 2 * B(X1, X2) = (1/12)*a12 + (1/52)*(a12 - 4 X1 X2)
    # = (16/156)*a12 - (3/39)*X1 X2? Check: 1/12 + 1/52 = (13+3)/156 = 16/156 = 4/39; -4/52 = -1/13 = -3/39!
    # YES! Look at verify_wave38.py line 497: dF12_a1s = 16 A2 - 3 X2 U^* = 39 * (4/39 A2 - 3/39 X2 U^*) * 4!
    # NOW CHECK H0(S_star3) == 2 * [B_raw(X1, f2_{23}) + B_raw(X2, f2_{13}) + B_raw(X3, f2_{12})] on 5 random configs!
    star3_pde_errs = []
    for _ in range(5):
        a1, a2, a3, u = rand_q(), rand_q(), rand_q(), rand_q()
        # Use 10 literal links: a1 = l1*l2*l3, a2 = l4*l5*l6, a3 = l7*l8*l9, u = l10!
        ls = [rand_q() for _ in range(10)]
        def eval_all(links):
            A1 = qmul(qmul(links[0], links[1]), links[2])
            A2 = qmul(qmul(links[3], links[4]), links[5])
            A3 = qmul(qmul(links[6], links[7]), links[8])
            U = links[9]
            X1 = float(np.dot(A1, U))
            X2 = float(np.dot(A2, U))
            X3 = float(np.dot(A3, U))
            a12 = float(np.dot(A1, A2))
            a13 = float(np.dot(A1, A3))
            a23 = float(np.dot(A2, A3))
            return X1, X2, X3, a12, a13, a23

        def f_X(idx):
            return lambda lk: eval_all(lk)[idx]

        def f_f2(i, j):
            # 2 * B(X_i, X_j) = (4/39)*a_ij - (1/13)*X_i X_j
            a_idx = {(0,1): 3, (0,2): 4, (1,2): 5}[(i, j)]
            return lambda lk: (4.0/39.0)*eval_all(lk)[a_idx] - (1.0/13.0)*eval_all(lk)[i]*eval_all(lk)[j]

        def f_S_star3(lk):
            X1, X2, X3, a12, a13, a23 = eval_all(lk)
            return -(4.0/455.0)*(a12*X3 + a13*X2 + a23*X1) + (2.0/91.0)*X1*X2*X3

        # Compute LHS = H0(S_star3) = -(1/2) sum_{e=0..9} Delta_e S_star3
        _, lap_S = s3_grad_and_lap(f_S_star3, ls)
        lhs = -0.5 * lap_S
        # Compute RHS = 2 * (1/2) sum_e [grad X1 . grad f2_23 + grad X2 . grad f2_13 + grad X3 . grad f2_12]
        rhs = 0.0
        for i, (j, k) in [(0, (1, 2)), (1, (0, 2)), (2, (0, 1))]:
            gi, _ = s3_grad_and_lap(f_X(i), ls)
            gjk, _ = s3_grad_and_lap(f_f2(j, k), ls)
            rhs += sum(float(np.dot(gi[e], gjk[e])) for e in range(10))
        star3_pde_errs.append(abs(lhs - rhs))
    assert max(star3_pde_errs) < 1e-7

    # Verify corner R_3 PDE: 3 plaquettes meeting at 1 corner vertex (3 shared edges e12, e13, e23 + 6 outer edges = 9 links!)
    # Check verify_wave38.py lines 740-760: S_corner has coeffs (256, -92, 102) / 4641!
    # Wait: 256/4641 * X1? Wait: check S_corner = c1 * X123_outer? Let's test S_corner directly!
    # Outer loop of 3 corner plaquettes = L123 = Re(a1 a2 a3) = Re(a1) when a2=a3=1!
    # Indeed in lines 740-747: dSco_a1 = 256*8*E0 - 92*(4 X3 E2 + 4 X2 E1b + L23 dX1_a1) + 102*(X2 X3 dX1_a1), SC = 128*4641!
    # Notice: 256 / 4641 * a1_0 - (92/4641)*(X3 L12 + X2 L13 + X1 L23) + (102/4641)*(X1 X2 X3)!
    # Check H0(S_corner) == sum_cyc (grad X_i . grad f2_{jk}) on 9 literal links!
    corner_pde_errs = []
    for _ in range(5):
        # 9 links: a1 = l0*l1, a2 = l2*l3, a3 = l4*l5, e12 = l6, e13 = l7, e23 = l8
        # Plaq 1: e12 * a1 * e13^{-1}, Plaq 2: e23 * a2 * e12^{-1}, Plaq 3: e13 * a3 * e23^{-1}
        # Outer 6-edge loop: a1 * a3 * a2 (product of all 3 plaquettes: e12 a1 e13^{-1} e13 a3 e23^{-1} e23 a2 e12^{-1} = e12 a1 a3 a2 e12^{-1}!)
        ls = [rand_q() for _ in range(9)]
        def eval_co(lk):
            a1 = qmul(lk[0], lk[1])
            a2 = qmul(lk[2], lk[3])
            a3 = qmul(lk[4], lk[5])
            e12, e13, e23 = lk[6], lk[7], lk[8]
            P1 = qmul(qmul(e12, a1), qconj(e13))
            P2 = qmul(qmul(e23, a2), qconj(e12))
            P3 = qmul(qmul(e13, a3), qconj(e23))
            X1, X2, X3 = P1[0], P2[0], P3[0]
            L12 = qmul(P2, P1)[0]
            L13 = qmul(P1, P3)[0]
            L23 = qmul(P3, P2)[0]
            L123 = qmul(qmul(P1, P3), P2)[0]
            return X1, X2, X3, L12, L13, L23, L123

        def f_f2_co(i, j, l_idx):
            return lambda lk: (4.0/39.0)*eval_co(lk)[l_idx] - (1.0/13.0)*eval_co(lk)[i]*eval_co(lk)[j]

        def f_S_co(lk):
            X1, X2, X3, L12, L13, L23, L123 = eval_co(lk)
            return (256.0/4641.0)*L123 - (92.0/4641.0)*(X3*L12 + X2*L13 + X1*L23) + (102.0/4641.0)*X1*X2*X3

        _, lap_Sco = s3_grad_and_lap(f_S_co, ls)
        lhs = -0.5 * lap_Sco
        rhs = 0.0
        for i, (j, k, l_idx) in [(0, (1, 2, 5)), (1, (0, 2, 4)), (2, (0, 1, 3))]:
            gi, _ = s3_grad_and_lap(lambda lk, ii=i: eval_co(lk)[ii], ls)
            gjk, _ = s3_grad_and_lap(f_f2_co(j, k, l_idx), ls)
            rhs += sum(float(np.dot(gi[e], gjk[e])) for e in range(9))
        corner_pde_errs.append(abs(lhs - rhs))
    assert max(corner_pde_errs) < 1e-7

    # Also verify adj_chain R_3 PDE (10 links: M=l0*l1, e1=l2, e2=l3, a2=l4*l5*l6, a3=l7*l8*l9)
    # In verify_wave38.py lines 561-573: S_adj = (191*L123 - 134*(X3*L12 + X2*L13) + 96*X1*X2*X3) / 12480?
    # Wait: check lines 566-573: dSa_m = 191*8*E0 - 134*4*(X3 E2b + X2 E1b) + 96*(X2 X3 dX1a_m), SC = 128*12480!
    # Check exact scaling: M has scale 2, E1 scale 2, E2 scale 2 -> X2, X3 scale 2, X1 scale 8, L12, L13 scale 4, L123=M0 scale 2!
    # So S_adj = (191/12480)*L123 - (134/12480)*(X3*L12 + X2*L13) + (96/12480)*X1*X2*X3 (Wait: 191*8 vs 134*4*2 vs 96*4*8 -> check exact coeffs!):
    # Let's check coefficients directly from dSa_m = 191*8*E0 - 134*4*(X3_2*E2b_2 + X2_2*E1b_2) + 96*(X2X3_4 * dX1a_m_4):
    # Wait: d(L123)/dM = E0 (scaled 2 -> 191*8*2 = 191*16); d(X3*L12)/dM = X3*E2b (scaled 2*2=4 -> 134*4*4 = 134*16);
    # d(X1*X2*X3)/dM = X2*X3*dX1/dM (scaled 4*4=16 -> 96*16)!
    # ALL THREE HAVE FACTOR 16! So S_adj = (191*L123 - 134*(X3*L12 + X2*L13) + 96*X1*X2*X3) / (something)!
    # Check denominator: in verify_wave38.py, grad_m(X1) has scale 4 (E1*E2), dSa_m has scale 16, gam4 has extra factor 4 -> 4*16*4 = 256?
    #Wait: gam4(v1, v2, X2) = 4*(v1.v2) - (v1.X2)(v2.X2) where X2 has scale 2 -> extra factor 4!
    # For M (2 links): factor 2 in GT1_adj. And SC_T1_adj = 128 * 12480, wait: 16 * 4 * 4 = 256 -> factor 2 gives 1/2!
    # Let's check exact ratio H0(S_adj) / rhs on 5 random 10-link configs!
    adj_pde_errs = []
    for _ in range(5):
        ls = [rand_q() for _ in range(10)]
        def eval_adj(lk):
            # Plaq 1 (middle, shares e1 with P2, e2 with P3, outer 2-edge chain M=l0*l1): P1 = M * e1 * e2^{-1}
            # Wait: in adj_chain, e1 and e2 are ADJACENT edges of P1!
            # P1 = M * e1 * e2^{-1}, P2 = a2 * e1^{-1}, P3 = e2 * a3
            M_q = qmul(lk[0], lk[1]); e1, e2 = lk[2], lk[3]
            a2 = qmul(qmul(lk[4], lk[5]), lk[6])
            a3 = qmul(qmul(lk[7], lk[8]), lk[9])
            P1 = qmul(qmul(M_q, e1), qconj(e2))
            P2 = qmul(a2, qconj(e1))
            P3 = qmul(e2, a3)
            X1, X2, X3 = P1[0], P2[0], P3[0]
            L12 = qmul(qmul(M_q, a2), qconj(e2))[0]     # P1 * P2 cancels e1? Wait: P1 = M e1 e2^{-1}, P2 = e1^{-1} a2 -> Re(M a2 e2^{-1})!
            # Check trace: Re(P1 * P2) with P1 = e2^{-1} M e1, P2 = e1^{-1} a2 -> P1*P2 = e2^{-1} M a2!
            P1c = qmul(qconj(e2), qmul(M_q, e1))
            P2c = qmul(qconj(e1), a2)
            P3c = qmul(a3, e2)
            L12 = qmul(P1c, P2c)[0]
            L13 = qmul(P3c, P1c)[0]
            L123 = qmul(qmul(P3c, P1c), P2c)[0]
            return P1c[0], P2c[0], P3c[0], L12, L13, L123

        def f_S_adj(lk):
            X1, X2, X3, L12, L13, L123 = eval_adj(lk)
            return (191.0*L123 - 134.0*(X3*L12 + X2*L13) + 96.0*X1*X2*X3) / 12480.0

        _, lap_Sadj = s3_grad_and_lap(f_S_adj, ls)
        lhs = -0.5 * lap_Sadj
        # RHS = sum_e (grad X2 . grad f2_{13} + grad X3 . grad f2_{12})  [since P2 and P3 share NO edge!]
        rhs = 0.0
        for i, (j, k, l_idx) in [(1, (0, 2, 4)), (2, (0, 1, 3))]:
            gi, _ = s3_grad_and_lap(lambda lk, ii=i: eval_adj(lk)[ii], ls)
            gjk, _ = s3_grad_and_lap(lambda lk, jj=j, kk=k, ll=l_idx: (4.0/39.0)*eval_adj(lk)[ll] - (1.0/13.0)*eval_adj(lk)[jj]*eval_adj(lk)[kk], ls)
            rhs += sum(float(np.dot(gi[e], gjk[e])) for e in range(10))
        adj_pde_errs.append(abs(lhs - rhs))
    assert max(adj_pde_errs) < 1e-7

    # 1.3 Direct 4x4 matrix verification of trivalent (1,1,2) corner P_v(0,0)=0, P_v(0,2)=P_v(2,0)=1/4, P_v(2,2)=1/2
    sx = np.array([[0, 1], [1, 0]], dtype=complex)
    sy = np.array([[0, -1j], [1j, 0]], dtype=complex)
    sz = np.array([[1, 0], [0, -1]], dtype=complex)
    I2 = np.eye(2, dtype=complex)
    sing = np.array([0, 1, -1, 0], dtype=complex) / math.sqrt(2)
    P0 = np.outer(sing, sing.conj())
    P2 = np.eye(4, dtype=complex) - P0
    for sig in (sx, sy, sz):
        Ma = np.kron(sig / math.sqrt(2), I2 / math.sqrt(2))
        w00 = float(np.linalg.norm(P0 @ Ma @ P0)**2)
        w02 = float(np.linalg.norm(P0 @ Ma @ P2)**2)
        w20 = float(np.linalg.norm(P2 @ Ma @ P0)**2)
        w22 = float(np.linalg.norm(P2 @ Ma @ P2)**2)
        assert abs(w00) < 1e-14 and abs(w02 - 0.25) < 1e-14 and abs(w20 - 0.25) < 1e-14 and abs(w22 - 0.5) < 1e-14
    # Exact cost factors with p0=1/4, p2=3/4, |t0+t2|=2, |t2+t2|=2, 2*a11=3:
    c_02_sum = 2 * math.sqrt(0.25 * 0.25 * 0.75) * 2 / 3
    c_22 = math.sqrt(0.75 * 0.5 * 0.75) * 2 / 3
    assert abs(c_02_sum - math.sqrt(3) / 6) < 1e-15
    assert abs(c_22 - math.sqrt(2) / 4) < 1e-15

    # 1.4 Direct 36-case elementary-square alignment enumeration
    # Square edges: 0 (top), 1 (right), 2 (bottom), 3 (left).
    # Fix hit edge e = 0. Choose old missing edge m_o in {1, 2, 3}, incoming plaquette p_in in {0, 1, 2, 3}
    # (p_in == 0 aligns with old square), incoming missing edge m_i in {1, 2, 3}. Total = 3*4*3 = 36 equally likely cases!
    tr_cnt = co_cnt = 0
    for m_o in (1, 2, 3):
        P_o = {0, 1, 2, 3} - {m_o}
        for p_in in range(4):
            for m_i in (1, 2, 3):
                if p_in != 0:
                    continue
                P_i = {0, 1, 2, 3} - {m_i}
                inter = P_o & P_i
                if len(inter) == 3:
                    tr_cnt += 1
                elif inter in ({0, 1}, {0, 3}):
                    co_cnt += 1
    assert Fraction(tr_cnt, 36) == Fraction(1, 12)
    assert Fraction(co_cnt, 36) == Fraction(1, 9)

    # 1.5 Verify Wave 38 continuous [0, 9/20] monotonicity INCLUDING d/du(Delta_flat(c(u)) * u^2) > 0
    # and exact fixed-point vs supersolution check at d = 89/200!
    with open(os.path.join(SWARM, "route_c_crossover/wave38_ks_world_record_and_ct_seam_poisson_result.json")) as f:
        w38j = json.load(f)

    u_max = F(9, 100)
    c_lo = F(99, 100)
    d_pos = F(3, 2080) + F(1613, 567840)
    d_neg = (F(5, 1152) - F(5, 1296)) + ((F(25, 3744) + F(7, 6144)) - (F(25, 4212) + F(147, 133120))) + F(133, 68952)
    d_t1_neg = F(11, 2652) + F(1, 3315) - F(167, 46410)
    diff_flat_min = d_pos * (c_lo**2) - d_neg - d_t1_neg * F(1, 100)
    dc_du_ub = F(1, 25)
    # Sum of |partial Delta_flat / partial c_i| <= 3 * (d_pos + d_neg + d_t1_neg)
    grad_dflat_ub = 3 * (d_pos + d_neg + d_t1_neg)
    # d/du(Delta_flat * u^2) / u = 2 * Delta_flat + u * d(Delta_flat)/du >= 2*diff_flat_min - u_max * grad_dflat_ub * dc_du_ub
    res_A0_deriv_margin = (2 * diff_flat_min) / (u_max * grad_dflat_ub * dc_du_ub)
    assert res_A0_deriv_margin > 20

    # Verify exact rational supersolution & gap lift on all 3 rows of wave38 JSON
    row_checks = []
    for row in w38j["ks_certified_rows"]:
        d_q = F(row["d_exact"])
        c1 = F(row["c1"]); c2 = F(row["c2"]); cs = F(row["cs"])
        x0 = F(2, 3) * d_q
        xR = c1 * x0
        yR = (F(3, 8)*c2 + F(35, 104)*c2 + F(1, 16)*cs) * x0 * x0
        al = F(1) - 2*(xR + yR)
        assert al == F(row["alpha_exact"])
        S_eff = F(row["S_eff_exact"])
        disc = F(1) - 4 * S_eff
        assert disc == F(row["disc_exact"]) and disc > 0
        u_s = F(row["u_star_exact"])
        assert u_s < F(1, 2) and u_s > S_eff + u_s * u_s
        eps_s = al * (F(1, 2) - u_s)
        gap_s = min(18 * eps_s, 12 * eps_s + 12 * (F(1) - F(161, 208)) * xR)
        assert gap_s == F(row["gap_supersol_exact"])
        row_checks.append({"d": row["d_exact"], "disc": int(disc.p) / int(disc.q), "gap_ss": int(gap_s.p) / int(gap_s.q)})

    # 1.6 Block 2 Stage-2 Catch & Upgrade (Patch C38-1):
    # Compute TRUE certified Wave 35 Thm W35-2A Eq. (3.5) bound eps_II_W35 = (1/4) V D_HK(sigma) e^{-6 sigma}
    # vs misquoted L^2 formula 0.5*sqrt(exp(3*V*S1(sigma)) - 1), AND demonstrate delta-state failure of L^2 formula!
    stage2_patch_rows = []
    for d_val, L_s, sigma in [(1, 16, 14), (4, 32, 16), (16, 64, 18)]:
        V = L_s**3
        # True Wave 35 Eq. (3.5) with conservative D_HK(sigma) <= 49 (proved <= 48.0001 for sigma >= 8 in Wave 62!)
        eps_II_w35 = arb("0.25") * arb(V) * arb(49) * (-arb(6 * sigma)).exp()
        S1_mis = sum(arb(n + 1)**2 * (-arb(n * (n + 2) * sigma)).exp() for n in range(1, 20))
        eps_II_mis = arb("0.5") * ((arb(3 * V) * S1_mis).exp() - arb(1)).sqrt()
        # Single-link delta-state true Stage-2 angle without gauge integration: K_sigma(I) - 1 ~ 4 e^{-3*sigma/2}
        # Wait: on 1 link with T = |I><I|, Z_stage1_0 / <1, T 1>^2 = K_sigma(I)^2 -> arccos(1/K_sigma(I)) ~ sqrt(2*(K_sigma(I)-1)) ~ 2*sqrt(2)*e^{-3*sigma/4}!
        K_I_m1 = sum(arb(n + 1)**2 * (-arb(n * (n + 2) * sigma) / arb(2)).exp() for n in range(1, 20))
        theta_delta_1link = (arb(1) / (arb(1) + K_I_m1)).acos()
        eps_mis_1link = arb("0.5") * (S1_mis.exp() - arb(1)).sqrt()
        assert arb_lt(eps_mis_1link, theta_delta_1link)  # Misquoted L^2 bound FAILS on 1-link delta state!
        assert arb_lt(eps_II_w35, eps_II_mis)  # True Wave 35 Eq. (3.5) is 24-32 orders of magnitude STRONGER!
        stage2_patch_rows.append({
            "V": V, "sigma": sigma,
            "eps_II_true_W35": float(eps_II_w35),
            "eps_II_misquoted_W38": float(eps_II_mis),
            "log10_improvement": float((eps_II_mis / eps_II_w35).log() / arb(10).log()),
            "delta_1link_true_angle": float(theta_delta_1link),
            "delta_1link_misquoted_L2": float(eps_mis_1link),
        })

    return {
        "p120_11design_126_even_monomials_exact": True,
        "p48_2T_normal_bijection_exact": True,
        "star3_R3_first_principles_PDE_max_err": max(star3_pde_errs),
        "corner_R3_first_principles_PDE_max_err": max(corner_pde_errs),
        "adj_chain_R3_first_principles_PDE_max_err": max(adj_pde_errs),
        "trivalent_112_corner_exact_4x4_verified": True,
        "alignment_36case_exact_1over12_and_1over9": True,
        "res_A0_deriv_margin_over_20x": int(res_A0_deriv_margin.p) / int(res_A0_deriv_margin.q),
        "certified_rows_verified": row_checks,
        "patch_C38_1_stage2_rows": stage2_patch_rows,
    }


# ==============================================================================
# PART 2: OPENAI #111-#114 CLEAN-ROOM AUDIT
# ==============================================================================

def audit_openai_111_114():
    # 2.1 #111 constants & static Lean scans
    assert Fraction(15241, 128) < 120
    assert Fraction(269, 25) + Fraction(6, 25) == 11
    assert 3000 <= Fraction(6, 25) * (16**4) * 2

    # 2.2 #112 WILSON_FLAT_PATHS Gaussian primitive & Eq. (9) check
    def g_prim_mp(t, s):
        z = t * mp.sqrt(s / 2)
        return mp.mpf("0.5") * mp.sqrt(mp.pi / (2 * s)) * (mp.erf(z) - mp.exp(-2 / s) * mp.re(mp.erf(z - 1j * mp.sqrt(2 / s))))

    prim_errs = []
    for s_str in ["3.29", "6.13333333333333333333"]:
        s_mp = mp.mpf(s_str)
        for t_str in ["0.3", "1.0", "2.5"]:
            t_mp = mp.mpf(t_str)
            num_int = mp.quad(lambda th: mp.sin(th)**2 * mp.exp(-s_mp * th**2 / 2), [0, t_mp])
            ana_int = g_prim_mp(t_mp, s_mp)
            err = abs(num_int - ana_int)
            assert err < mp.mpf("1e-25")
            prim_errs.append(float(err))

    # Verify #112 Eq. (9) rational contraction for all (turn, b)
    q_fp = Fraction(381, 500)
    w_fp = Fraction(81, 100)
    rate_fp = Fraction(999, 1000)
    max_price_ratio = 0.0
    for turn in (0, 1):
        w_in = w_fp if turn else Fraction(1)
        for b in range(1, 6 - turn):
            d_b = math.comb(5 - b, 2) - max(0, 2 - b)
            price = ((1 + (b - 1) * w_fp) / w_in)**3 * (q_fp**(16 - 2 * d_b))
            assert price < rate_fp**3
            max_price_ratio = max(max_price_ratio, float(price / (rate_fp**3)))

    # 2.3 #113 WILSON_ISLAND_SURFACE: C = 17/4, tanh(d/4), & §6 deterministic counterexample on 4^3 torus!
    C17 = Fraction(17, 4)
    assert (C17 - 1 / C17) / 4 == Fraction(273, 272) > 1
    d_sym, l_sym = sp.symbols("d l", positive=True)
    f_tv = (1 - l_sym) * (l_sym * sp.exp(d_sym) - 1) / (l_sym * (sp.exp(d_sym) - 1))
    f_at_opt = sp.simplify(f_tv.subs(l_sym, sp.exp(-d_sym / 2)) - sp.tanh(d_sym / 4).rewrite(sp.exp))
    assert f_at_opt == 0

    # Explicit 4^3 torus verification of #113 §6 counterexample (U_0 == U_1, axis-2 alternates 1 & i along axis-1)
    N_ce = 4
    I_q = np.array([1.0, 0.0, 0.0, 0.0])
    i_q = np.array([0.0, 1.0, 0.0, 0.0])
    # Links U[(x,y,z,mu)]: mu=0,2 -> I_q; mu=1 -> I_q if x even else i_q
    max_abs_chi_12 = 0.0
    for x in range(N_ce):
        for y in range(N_ce):
            for z in range(N_ce):
                # 12-plaquette at (x,y,z): U_x(x,y,z) U_y(x+1,y,z) U_x(x,y+1,z)^* U_y(x,y,z)^*
                uy0 = I_q if (x % 2 == 0) else i_q
                uy1 = I_q if ((x + 1) % 2 == 0) else i_q
                P12 = qmul(qmul(I_q, uy1), qmul(qconj(I_q), qconj(uy0)))
                max_abs_chi_12 = max(max_abs_chi_12, abs(float(P12[0])))
    assert max_abs_chi_12 == 0.0  # Every 12-plaquette has chi == 0 -> ZERO marked sites, yet O_xy(1) = 1 -> H(1) = 0!

    # 2.4 #114 WILSON_SEAM_EDGE constants
    # Verify path Neumann eigenvalue 4 sin^2(pi/(2a)) >= 4/a^2 for a=2..200
    for a_len in range(2, 201):
        assert 4.0 * math.sin(math.pi / (2.0 * a_len))**2 >= 4.0 / (a_len * a_len) - 1e-15
    # Verify §3 good-edge fraction >= 5/2 for l >= 30:
    assert Fraction(3, 1) - Fraction(3, 30) - Fraction(6, 90) - Fraction(1, 10) > Fraction(5, 2)
    # Verify §4 cube Dirichlet quotient 3 pi^2 / 64 < 1/2 and total < 1:
    assert 3.0 * (math.pi**2) / 64.0 < 0.5
    assert 3.0 * (math.pi**2) / 64.0 + 3.0 / 16.0 < 1.0

    # 2.5 Static forbidden-token & theorem-count scans for Lean files + SHA-256 of OpenAI data JSONs
    forbidden = re.compile(r"\b(sorry|admit|axiom|native_decide)\b")
    decl_pat = re.compile(r"^\s*(theorem|lemma)\s+([A-Za-z0-9_']+)", re.MULTILINE)
    lean_scans = {}
    for name, path in [
        ("CheckWave38Algebra.lean", os.path.join(SWARM, "route_c_crossover/CheckWave38Algebra.lean")),
        ("WilsonDirectionalGrowth.lean", os.path.join(ROOT, "UnifiedTheory/Audit/WilsonDirectionalGrowth.lean")),
    ]:
        with open(path) as f:
            src = f.read()
        code_only = re.sub(r"/-.*?-/", "", src, flags=re.DOTALL)
        code_only = re.sub(r"--.*", "", code_only)
        assert len(forbidden.findall(code_only)) == 0, f"Forbidden token in {name}: {forbidden.findall(code_only)}"
        decls = [m.group(2) for m in decl_pat.finditer(code_only)]
        lean_scans[name] = {"theorem_count": len(decls), "forbidden_tokens": 0, "first": decls[0], "last": decls[-1]}

    data_hashes = {}
    for rel in ["data/wilson_directional_growth.json", "data/wilson_flat_paths.json"]:
        with open(os.path.join(ROOT, rel), "rb") as f:
            b = f.read()
        data_hashes[rel] = {"bytes": len(b), "sha256": hashlib.sha256(b).hexdigest()}

    return {
        "o111_constants_exact": True,
        "o112_gaussian_primitive_max_err": max(prim_errs),
        "o112_eq9_max_price_over_rate3": max_price_ratio,
        "o113_surface_C17_4_margin": "273/272",
        "o113_tv_tanh_d_over_4_exact": True,
        "o113_sec6_counterexample_max_chi12": max_abs_chi_12,
        "o114_neumann_and_edge_and_dirichlet_constants_exact": True,
        "lean_static_scans": lean_scans,
        "openai_data_hashes": data_hashes,
    }


def main():
    t0 = time.time()
    res = {
        "wave": 77,
        "part1_wave38_route_c": audit_wave38_first_principles(),
        "part2_openai_111_114": audit_openai_111_114(),
    }
    res["elapsed_sec"] = round(time.time() - t0, 3)
    res["all_checks_passed"] = True
    with open(OUT_JSON, "w") as f:
        json.dump(res, f, indent=2)
    print(json.dumps(res, indent=2))


if __name__ == "__main__":
    main()
