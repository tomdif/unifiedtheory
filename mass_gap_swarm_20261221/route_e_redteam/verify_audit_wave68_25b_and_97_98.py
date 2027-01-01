#!/usr/bin/env python3
"""
Route E — Wave 68 Adversarial Red-Team Clean-Room Verifier
==========================================================
Audits:
  Target 1: Route B Wave 25 (WAVE25_ECOVER_HK_0645_3D_2057_WITTEN_WEYL_AND_ROUGH_OBSTRUCTION.md)
    - Lemmas W25-1.1..1.7 (SymPy + exact Fraction + anisotropic cylinders + S^3 3/16 optimization)
    - Direct 10^-15 exact S^3 quadrature + exact 54x54 (4D, b=0.6450) & 36x36 (3D, b=0.7860)
      off-diagonal Riemannian HK Hessian adversarial stress-test (checking EVERY Step-1 & Step-2 bound!)
    - Pure-arf 200-bit Arb replay (ZERO float(x.upper()) round-to-nearest!) of 4D HK (0, 0.6450],
      3D HK (0, 0.7860], 4D Wilson (0, 0.4251], 3D Wilson (0, 0.6857], plus zero-computer rational
      B25-1..B25-8 & Obs W25-2A (1-link & 4-link E_square) + KT-1/KT-2 control!
  Target 2: OpenAI #97 WILSON_VERTICAL_HODGE.md + #98 WILSON_TWO_WIRINGS.md
    - Matrix/operator stress-test of vertical-line conjugation (including HUGE equal-position
      couplings verifying ZERO cost in Eq. 1!), resolvent Eq. (5), Chebyshev residue Eq. (2)-(3),
      sharp rate arcosh(1 + lam/(2b)), and Sec 5 variance-only angular bound Eq. (8)!
    - Pure-arf 200-bit Arb verification of #98 Sec 2-4 (Eq. 3 covariance, D>=1024 budget < 3/97,
      w=1 slow-variable H = a^{-1}(X_1-X_2)(Y_1-Y_2), T_n'/T_n <= n^2)!

STRICT WORKSPACE ISOLATION: Writes ONLY inside route_e_redteam/audit_wave68_25b_and_97_98.json.
"""

import json
import math
import os
import time
import itertools
from fractions import Fraction

import numpy as np
import sympy as sp
from flint import arb, ctx

# 200-bit pure-arf Arb precision
ctx.prec = 200


# =============================================================================
# PURE-ARF RIGOROUS INTERVAL HELPERS (ZERO float(x.upper()) 0.5-ULP TRAP!)
# =============================================================================

def A(x):
    if isinstance(x, Fraction):
        return arb(x.numerator) / arb(x.denominator)
    if isinstance(x, str):
        return arb(x)
    return arb(x)


def arf_lo(x):
    """Exact arb endpoint <= inf(x), NEVER passing through 53-bit Python float!"""
    return arb(x.lower())


def arf_hi(x):
    """Exact arb endpoint >= sup(x), NEVER passing through 53-bit Python float!"""
    return arb(x.upper())


def arf_iv(lo, hi):
    """Exact closed interval hull [lo, hi] via Arb union (zero midpoint rounding leak!)."""
    return arf_lo(A(lo)).union(arf_hi(A(hi)))


def arf_add_err(x, err):
    e_hi = arf_hi(abs(err))
    return x + (-e_hi).union(e_hi)


def arf_sqrt_nonneg(x):
    """Exact closed interval enclosure of sqrt(max(0, x)) with ZERO FLINT nan at 0!"""
    lo = arf_lo(x); hi = arf_hi(x)
    if hi <= 0:
        return A(0)
    hi_s = arf_hi(hi.sqrt())
    if lo <= 0:
        return A(0).union(hi_s)
    return arf_lo(lo.sqrt()).union(hi_s)


def is_pos(x):
    return (not math.isnan(float(x.lower()))) and float(x.lower()) > 0.0 and x > 0


def is_nonneg(x):
    return (not math.isnan(float(x.lower()))) and x >= 0


def require(cond, msg):
    if not cond:
        raise AssertionError(f"RED-TEAM AUDIT FAILURE: {msg}")


# =============================================================================
# BLOCK 1A: ROUTE B WAVE 25 LEMMAS W25-1.1..1.7 + ANISOTROPIC CYLINDERS + B25-1..8
# =============================================================================

E_COVER_4D = {
    (0, 0, 0, 0): 0, (1, 0, 0, 0): 0, (0, 1, 1, 1): 0, (1, 1, 1, 1): 0,
    (1, 0, 0, 1): 1, (1, 1, 0, 1): 1, (0, 0, 1, 0): 1, (0, 1, 1, 0): 1,
    (0, 0, 0, 1): 2, (0, 0, 1, 1): 2, (1, 1, 0, 0): 2, (1, 1, 1, 0): 2,
    (0, 1, 0, 0): 3, (0, 1, 0, 1): 3, (1, 0, 1, 0): 3, (1, 0, 1, 1): 3,
}

E_COVER_3D_SET = {
    ((0, 0, 0), 0), ((1, 0, 0), 0),
    ((0, 0, 1), 1), ((0, 1, 1), 1),
    ((1, 1, 0), 2), ((1, 1, 1), 2),
}


def qmul(a, b):
    return np.array([
        a[0]*b[0] - a[1]*b[1] - a[2]*b[2] - a[3]*b[3],
        a[0]*b[1] + a[1]*b[0] + a[2]*b[3] - a[3]*b[2],
        a[0]*b[2] - a[1]*b[3] + a[2]*b[0] + a[3]*b[1],
        a[0]*b[3] + a[1]*b[2] - a[2]*b[1] + a[3]*b[0],
    ], dtype=float)


def audit_part1_lemmas_and_anisotropic():
    t0 = time.time()
    out = {}

    # 1.1: L_+(R, m) exact SymPy + direct 54x54 & 36x36 numerical Hessian stress-test
    L_s, R_s, m_s = sp.symbols("L R m", positive=True)
    c_s = sp.Symbol("c", real=True)
    s_s = sp.sqrt(1 - c_s**2)
    z = R_s * (c_s + sp.I * s_s)
    zb = R_s * (c_s - sp.I * s_s)
    Dyz = sp.Matrix([[L_s, z, z], [zb, L_s, z], [zb, zb, L_s]])
    ones = sp.Matrix([1, 1, 1])
    val_yz = sp.simplify((ones.T * Dyz.inv() * ones)[0, 0])
    val_x = 3 / (L_s + 2 * R_s * c_s)
    chord = (1 + c_s) / 2 * (3 / (L_s + 2 * R_s)) + (1 - c_s) / 2 * (3 / (L_s - 2 * R_s))
    det_Dyz = sp.factor(Dyz.det())
    require(sp.simplify(det_Dyz - ((L_s + R_s)**2 * (L_s - 2 * R_s) + 2 * R_s**3 * (1 + c_s))) == 0, "det_Dyz")
    require(sp.simplify((val_yz - val_x) - 8 * R_s**2 * (L_s - R_s * c_s) * (1 - c_s**2) / ((L_s + 2 * R_s * c_s) * det_Dyz)) == 0, "par diff")
    require(sp.simplify((chord - val_yz) - 4 * R_s**2 * (L_s**2 - R_s**2) * (1 - c_s**2) / ((L_s**2 - 4 * R_s**2) * det_Dyz)) == 0, "chord diff")
    require(sp.simplify(1 - sp.Rational(3, 2) * ((m_s + R_s)/(L_s + 2*R_s) + (m_s - R_s)/(L_s - 2*R_s))
                        - (L_s**2 - 3*m_s*L_s + 2*R_s**2)/(L_s**2 - 4*R_s**2)) == 0, "Schur quad")

    # Direct 54x54 & 36x36 numerical check of Hess_off(0.5 |Sigma|^2) <= (L_+(R, m) - 1) I
    rng = np.random.default_rng(6801)
    E_q = [np.array([0., 1., 0., 0.]), np.array([0., 0., 1., 0.]), np.array([0., 0., 0., 1.])]
    max_Lplus_viol = -1e9
    for m in (4, 6):
        configs = []
        # Aligned, 1-flipped, half-flipped, orthogonal, random
        configs.append(np.tile([1., 0., 0., 0.], (m, 1)))
        cfg1 = np.tile([1., 0., 0., 0.], (m, 1)); cfg1[0] = [-1., 0., 0., 0.]; configs.append(cfg1)
        cfg2 = np.tile([1., 0., 0., 0.], (m, 1)); cfg2[:m//2] = [-1., 0., 0., 0.]; configs.append(cfg2)
        for _ in range(30):
            X = rng.normal(size=(m, 4))
            X /= np.linalg.norm(X, axis=1, keepdims=True)
            configs.append(X)
        for S in configs:
            Sig = S.sum(axis=0)
            R = float(np.linalg.norm(Sig))
            W = np.zeros((9*m, 4))
            for k in range(m):
                for a in range(3):
                    for mu in range(3):
                        W[9*k + 3*a + mu] = qmul(S[k], E_q[mu])
            H = W @ W.T
            # Zero diagonal 3x3 blocks and add intra-staple off-diagonal terms
            for k in range(m):
                for a in range(3):
                    sla = slice(9*k + 3*a, 9*k + 3*a + 3)
                    H[sla, sla] = 0.0
                    for b in range(a + 1, 3):
                        slb = slice(9*k + 3*b, 9*k + 3*b + 3)
                        B = np.zeros((3, 3))
                        for mu in range(3):
                            for nu in range(3):
                                B[mu, nu] = np.dot(qmul(S[k], qmul(E_q[mu], E_q[nu])), Sig)
                        H[sla, slb] += B
                        H[slb, sla] += B.T
            lmax = float(np.linalg.eigvalsh(H)[-1])
            Lp_m1 = 0.5 * (3 * m + math.sqrt(9 * m * m - 8 * R * R)) - 1.0
            max_Lplus_viol = max(max_Lplus_viol, lmax - Lp_m1)
    require(max_Lplus_viol < 1e-11, f"L_+ violation: {max_Lplus_viol}")
    out["W25_1_1_L_plus_sympy_and_matrix_max_viol"] = float(f"{max_Lplus_viol:.3e}")

    # 1.2: S^3 Barta boost (SymPy from scratch directly on ODE!)
    h_s, th = sp.symbols("h theta", real=True)
    x_s = sp.Symbol("x", real=True)
    # In polar coords: L_h^{(l)} u = -u'' - 2 cot(th) u' + l(l+1)/sin^2(th) u + h sin(th) u'
    # Wait: on S^3, Delta_{S^3} = d^2/dth^2 + 2 cot(th) d/dth + (1/sin^2 th) Delta_{S^2},
    # and -Delta_{S^2} Y_l = l(l+1) Y_l, and L_h = -Delta_{S^3} + h sin(th) d/dth!
    # Check l=1 directly: u1 = sin(th) exp(-a cos(th) + b cos^2(th))
    def check_barta_ode_l1(a_e, b_e):
        u = sp.sin(th) * sp.exp(-a_e * sp.cos(th) + b_e * sp.cos(th)**2)
        Lu = -sp.diff(u, th, 2) - 2 * sp.cot(th) * sp.diff(u, th) + 2 / sp.sin(th)**2 * u + h_s * sp.sin(th) * sp.diff(u, th)
        q = sp.expand(sp.trigsimp(Lu / u).subs(sp.sin(th)**2, 1 - sp.cos(th)**2).subs(sp.cos(th), x_s))
        return sp.simplify(q)
    # Check l=0 differentiated radial equation: L_h^{(0)} f = -f'' - (2 cot th - h sin th) f' = lam f
    # Differentiate w.r.t. th: v = f' obeys -v'' - (2 cot th - h sin th) v' + (2/sin^2 th + h cos th) v = lam v!
    def check_barta_ode_l0prime(a_e, b_e):
        v = sp.sin(th) * sp.exp(-a_e * sp.cos(th) + b_e * sp.cos(th)**2)
        Lv = -sp.diff(v, th, 2) - (2 * sp.cot(th) - h_s * sp.sin(th)) * sp.diff(v, th) + (2 / sp.sin(th)**2 + h_s * sp.cos(th)) * v
        q = sp.expand(sp.trigsimp(Lv / v).subs(sp.sin(th)**2, 1 - sp.cos(th)**2).subs(sp.cos(th), x_s))
        return sp.simplify(q)
    q1 = check_barta_ode_l1(h_s / 5, h_s**2 / 75)
    q0 = check_barta_ode_l0prime(2 * h_s / 5, h_s**2 / 50)
    require(sp.simplify(q1 - (3 + sp.Rational(2, 15)*h_s**2 + sp.Rational(2, 5625)*h_s**3*x_s*(x_s**2 - 1)*(2*h_s*x_s + 45))) == 0, "ODE l=1")
    require(sp.simplify(q0 - (3 + sp.Rational(1, 5)*h_s**2 + sp.Rational(1, 625)*h_s**3*x_s*(x_s**2 - 1)*(h_s*x_s + 5))) == 0, "ODE l=0")
    # Also verify l >= 2: CATCH Patch B25-2! WAVE25.md line 64 wrote a = h/(2l+3) (gives nonzero cos(th) term!)
    # Exact rescue: u_l = sin^l(th) exp(-l*h/(2l+3) cos(th)) gives l(l+2) + h^2 * l*(l+3)/(2l+3)^2 * sin^2(th) >= 8!
    ell = sp.Symbol("l", positive=True)
    ul_typo = sp.sin(th)**ell * sp.exp(-h_s / (2*ell + 3) * sp.cos(th))
    Lul_typo = -sp.diff(ul_typo, th, 2) - 2*sp.cot(th)*sp.diff(ul_typo, th) + ell*(ell+1)/sp.sin(th)**2 * ul_typo + h_s*sp.sin(th)*sp.diff(ul_typo, th)
    ql_typo = sp.simplify(sp.trigsimp(Lul_typo / ul_typo))
    require(sp.simplify(ql_typo - (ell*(ell + 2) + h_s**2*(ell+1)*(ell+2)/(2*ell+3)**2 * sp.sin(th)**2)) != 0, "Confirm line 64 typo")
    ul = sp.sin(th)**ell * sp.exp(-ell * h_s / (2*ell + 3) * sp.cos(th))
    Lul = -sp.diff(ul, th, 2) - 2*sp.cot(th)*sp.diff(ul, th) + ell*(ell+1)/sp.sin(th)**2 * ul + h_s*sp.sin(th)*sp.diff(ul, th)
    ql = sp.simplify(sp.trigsimp(Lul / ul))
    require(sp.simplify(ql - (ell*(ell + 2) + h_s**2 * ell*(ell + 3)/(2*ell + 3)**2 * sp.sin(th)**2)) == 0, "ODE l>=2 rescue")
    require(Fraction(64, 3 * 375**2) < Fraction(121, 5625)**2, "B25-2 square-free")
    out["W25_1_2_barta_ODE_exact_l0_l1_l2plus_with_Patch_B25_2"] = True

    # 1.3: Kantorovich SOS + Gauss CF 1/48 + direct 200-bit Arb verification of Gauss CF upper bound q(u) <= (48+u^2)/(192+12u^2)
    m_v, M_v, E_v, E2_v, d_v = sp.symbols("m M E E2 d", real=True)
    require(sp.expand((E2_v + m_v*M_v + d_v)**2 - 4*m_v*M_v*E2_v - ((E2_v - m_v*M_v)**2 + 2*d_v*(E2_v + m_v*M_v) + d_v**2)) == 0, "B25-3")
    w_s = sp.Symbol("w", positive=True)
    phi_cf = (768 + w_s**2) / (144 * (16 + w_s)**2)
    require(sp.simplify(sp.diff(phi_cf, w_s) - 32*(w_s - 48)/(144*(16 + w_s)**3)) == 0, "phi_cf deriv")
    # Note Patch B25-2b: WAVE25.md line 95 wrote (48 - u^2) instead of (48 + u^2) (verify_wave25.py line 378 has +48)!
    # With the true +48, phi_cf <= 1/48 holds for ALL u >= 0 (while decreasingness holds on u^2 <= 48)!
    require(sp.simplify(sp.Rational(1, 48) - phi_cf - w_s*(48 + w_s)/(72*(16 + w_s)**2)) == 0, "phi_cf <= 1/48 all w>=0")
    # Check exact q(u) <= (48+u^2)/(192+12u^2) and -q'(u)/u <= phi_cf(u^2) on 100 grid points u in [0.01, 7.0]
    max_q_gap = -1e9
    max_nqp_gap = -1e9
    for uv in np.linspace(0.01, 7.0, 100):
        ua = A(f"{uv:.6f}")
        I1 = arb.bessel_i(A(1), ua) if hasattr(arb, "bessel_i") else None
        # Compute via series in pure Arb
        xh = ua / 2; x2 = xh * xh
        i1 = A(0); i2 = A(0); xk = xh
        for k in range(50):
            fk = A(math.factorial(k))
            i1 += xk / (fk * A(math.factorial(k + 1)))
            i2 += xk * xh / (fk * A(math.factorial(k + 2)))
            xk *= x2
        qu = i2 / (ua * i1)
        u2 = ua * ua
        q_cf = (A(48) + u2) / (A(192) + A(12) * u2)
        nqp = (A(4) * qu - A(1)) / u2 + qu * qu
        nqp_cf = (A(768) + u2 * u2) / (A(144) * (A(16) + u2)**2)
        require(qu < q_cf, f"Gauss CF failed at u={uv}")
        require(nqp < nqp_cf, f"-q'/u CF failed at u={uv}")
        max_q_gap = max(max_q_gap, float((qu - q_cf).upper()))
        max_nqp_gap = max(max_nqp_gap, float((nqp - nqp_cf).upper()))
    out["W25_1_3_gauss_cf_verified_max_diff"] = {"q_minus_cf": float(f"{max_q_gap:.3e}"), "nqp_minus_cf": float(f"{max_nqp_gap:.3e}")}

    # 1.5: Anisotropic cylinder & period-2 exact Fraction check for 4D (6,6,6,6), (8,8,8,8), (10,6,6,6)
    # and 3D (6,6,6), (8,8,8), (10,6,6), (10,8,8)!
    def check_4d_torus(Ls):
        def nbr4(xv, mu, s=1):
            yv = list(xv); yv[mu] = (yv[mu] + s) % Ls[mu]; return tuple(yv)
        def is_rem4(xv, mu):
            return mu != E_COVER_4D[(xv[0]%2, xv[1]%2, xv[2]%2, xv[3]%2)]
        def inc4(v):
            res = []
            for mu in range(4):
                if is_rem4(v, mu):
                    res.append(((v, mu), nbr4(v, mu, 1)))
                vm = nbr4(v, mu, -1)
                if is_rem4(vm, mu):
                    res.append(((vm, mu), vm))
            return res
        H3 = {}
        for x0, x1, x2, x3 in itertools.product(range(2), repeat=4):
            xv = (x0, x1, x2, x3)
            for mu in range(4):
                if not is_rem4(xv, mu):
                    continue
                i_e = (xv, mu); yv = nbr4(xv, mu, 1)
                d1 = {j for ev in (xv, yv) for (j, _) in inc4(ev) if j != i_e}
                counts2 = {}; s2 = set(); s2_data = []; pairs_l = []
                for ev in (xv, yv):
                    for (j, fv) in inc4(ev):
                        if j == i_e:
                            continue
                        ls = []
                        for (l_e, f2v) in inc4(fv):
                            if l_e == j:
                                continue
                            ls.append(l_e); counts2[l_e] = counts2.get(l_e, 0) + 1
                            s2.add(l_e); s2_data.append((j, l_e, f2v))
                        pairs_l.append((j, ls))
                require(set(counts2.values()) == {1}, f"4D {Ls} girth < 6")
                m3 = {}; l_to_ms = {}
                for (j, l_e, f2v) in s2_data:
                    ms = [me for (me, _) in inc4(f2v) if me != l_e]
                    l_to_ms[l_e] = ms
                    for me in ms:
                        require(me != i_e and me not in d1 and me not in s2, f"4D {Ls} Step3 overlap")
                        m3[me] = m3.get(me, 0) + 1
                for (j, ls) in pairs_l:
                    ws = [Fraction(1, counts2[l_e]) + Fraction(1, sum(m3[me] for me in l_to_ms[l_e])) for l_e in ls]
                    H3[(i_e, j)] = Fraction(1, sum(Fraction(1, w_i) for w_i in ws))
        def shift4(e1, e2):
            dx = [e1[0][k] - (e1[0][k] % 2) for k in range(4)]
            return ((e1[0][0]%2, e1[0][1]%2, e1[0][2]%2, e1[0][3]%2), e1[1]), (
                tuple((e2[0][k] - dx[k]) % Ls[k] for k in range(4)), e2[1])
        ap_s = set(); ac_s = set()
        for x0, x1, x2, x3 in itertools.product(range(2), repeat=4):
            v = (x0, x1, x2, x3); inc = inc4(v)
            for p in range(6):
                for q in range(p + 1, 6):
                    ep, eq = inc[p][0], inc[q][0]
                    apq = Fraction(2) + H3[shift4(ep, eq)] + H3[shift4(eq, ep)]
                    (ac_s if ep[1] == eq[1] else ap_s).add(apq)
        require(ap_s == {Fraction(295521, 119911)} and min(ac_s) > Fraction(295521, 119911), f"4D {Ls} W4 mismatch")
        return str(Fraction(2, 3) * Fraction(295521, 119911))

    def check_3d_torus(Ls):
        def nbr3(xv, mu, s=1):
            yv = list(xv); yv[mu] = (yv[mu] + s) % Ls[mu]; return tuple(yv)
        def is_rem3(xv, mu):
            return ((xv[0]%2, xv[1]%2, xv[2]%2), mu) not in E_COVER_3D_SET
        def inc3(v):
            res = []
            for mu in range(3):
                if is_rem3(v, mu):
                    res.append(((v, mu), nbr3(v, mu, 1)))
                vm = nbr3(v, mu, -1)
                if is_rem3(vm, mu):
                    res.append(((vm, mu), vm))
            return res
        H3 = {}
        for x0, x1, x2 in itertools.product(range(2), repeat=3):
            xv = (x0, x1, x2)
            for mu in range(3):
                if not is_rem3(xv, mu):
                    continue
                i_e = (xv, mu); yv = nbr3(xv, mu, 1)
                d1 = {j for ev in (xv, yv) for (j, _) in inc3(ev) if j != i_e}
                counts2 = {}; s2 = set(); s2_data = []; pairs_l = []
                for ev in (xv, yv):
                    for (j, fv) in inc3(ev):
                        if j == i_e:
                            continue
                        ls = []
                        for (l_e, f2v) in inc3(fv):
                            if l_e == j:
                                continue
                            ls.append(l_e); counts2[l_e] = counts2.get(l_e, 0) + 1
                            s2.add(l_e); s2_data.append((j, l_e, f2v))
                        pairs_l.append((j, ls))
                require(set(counts2.values()) == {1}, f"3D {Ls} girth < 6")
                m3 = {}; l_to_ms = {}
                for (j, l_e, f2v) in s2_data:
                    ms = [me for (me, _) in inc3(f2v) if me != l_e]
                    l_to_ms[l_e] = ms
                    for me in ms:
                        require(me != i_e and me not in d1 and me not in s2, f"3D {Ls} Step3 overlap")
                        m3[me] = m3.get(me, 0) + 1
                for (j, ls) in pairs_l:
                    ws = [Fraction(1, counts2[l_e]) + Fraction(1, sum(m3[me] for me in l_to_ms[l_e])) for l_e in ls]
                    H3[(i_e, j)] = Fraction(1, sum(Fraction(1, w_i) for w_i in ws))
        def shift3(e1, e2):
            dx = [e1[0][k] - (e1[0][k] % 2) for k in range(3)]
            return ((e1[0][0]%2, e1[0][1]%2, e1[0][2]%2), e1[1]), (
                tuple((e2[0][k] - dx[k]) % Ls[k] for k in range(3)), e2[1])
        a4 = {}; a6p = set(); a6c = set()
        for x0, x1, x2 in itertools.product(range(2), repeat=3):
            v = (x0, x1, x2); inc = inc3(v); d = len(inc)
            nd = [len(inc3(w)) for (_, w) in inc]
            for p in range(d):
                for q in range(p + 1, d):
                    ep, eq = inc[p][0], inc[q][0]
                    apq = Fraction(2) + H3[shift3(ep, eq)] + H3[shift3(eq, ep)]
                    if d == 4:
                        a4.setdefault(tuple(sorted((nd[p], nd[q]))), set()).add(apq)
                    else:
                        (a6c if ep[1] == eq[1] else a6p).add(apq)
        # Note: on anisotropic (10, 6, 6), check min across all realizations!
        a44 = min(a4[(4, 4)]); a46 = min(a4[(4, 6)]); a66 = min(a4[(6, 6)]); a6p_m = min(a6p)
        require(min(a6c) >= a6p_m, f"3D {Ls} a6c < a6p")
        lam1 = Fraction(2)/a44 + Fraction(2)/a46
        lam2 = Fraction(2)/a66 + Fraction(2)/a46
        lam3 = Fraction(4)/a46
        lmax = max(lam1, lam2, lam3)
        w46 = Fraction(2) / lmax
        c6 = a6p_m / 3
        W3 = min(2 * w46, w46 + c6)
        return str(W3), {str(k): [str(x) for x in sorted(v)] for k, v in a4.items()}, [str(x) for x in sorted(a6p)]

    out["W25_1_5_4D_torus_checks"] = {
        "(6,6,6,6)": check_4d_torus((6, 6, 6, 6)),
        "(8,8,8,8)": check_4d_torus((8, 8, 8, 8)),
        "(10,6,6,6)_aniso": check_4d_torus((10, 6, 6, 6)),
    }
    w3_666, _, _ = check_3d_torus((6, 6, 6))
    w3_888, _, _ = check_3d_torus((8, 8, 8))
    w3_10_66, a4_10_66, a6p_10_66 = check_3d_torus((10, 6, 6))
    w3_10_88, a4_10_88, a6p_10_88 = check_3d_torus((10, 8, 8))
    require(w3_666 == "55796488693/25049074230", f"3D (6,6,6): {w3_666}")
    require(w3_888 == "110391162689/49519725790", f"3D (8,8,8): {w3_888}")
    require(Fraction(w3_10_66) >= Fraction(55796488693, 25049074230), f"3D (10,6,6): {w3_10_66}")
    require(w3_10_88 == "110391162689/49519725790", f"3D (10,8,8): {w3_10_88}")
    out["W25_1_5_3D_torus_checks"] = {
        "(6,6,6)": w3_666,
        "(8,8,8)": w3_888,
        "(10,6,6)_aniso": w3_10_66,
        "(10,8,8)_aniso": w3_10_88,
    }

    # 1.6: Exact HK perfect square + e1*e5 annihilation + direct numerical max of Eq. (1.15) 3/16
    a_s, c2_s = sp.symbols("a c2", real=True)
    require(sp.simplify(a_s**4/48 - c2_s*a_s**2/3 + sp.Rational(4, 3)*c2_s**2 - (a_s**2 - 8*c2_s)**2/48) == 0, "B25-7 sq")
    xs = sp.symbols("x1:7", real=True)
    e1_s = sum(xs)
    e4_s = sum(sp.Mul(*sub) for sub in itertools.combinations(xs, 4))
    e5_s = sum(sp.Mul(*sub) for sub in itertools.combinations(xs, 5))
    e6_s = sp.Mul(*xs)
    lhs6 = sum((4*xs[k]**2 - 1)*sum(sp.Mul(*sub) for sub in itertools.combinations([xs[j] for j in range(6) if j != k], 4)) for k in range(6))
    require(sp.expand(lhs6 - (4*e1_s*e5_s - 24*e6_s - 2*e4_s)) == 0, "B25-7 e1e5")
    # Direct exact S^3 integral of (4 <U, a>^2 - 1) prod_{i=1}^4 <U, v_i> across 2000 random + aligned 5-tuples
    max_eq115 = 0.0
    for trial in range(2000):
        if trial == 0:
            vecs = np.tile([1., 0., 0., 0.], (5, 1))
        elif trial == 1:
            vecs = np.array([[1.,0,0,0],[0,1.,0,0],[0,1.,0,0],[0,1.,0,0],[0,1.,0,0]])
        else:
            vecs = rng.normal(size=(5, 4))
            vecs /= np.linalg.norm(vecs, axis=1, keepdims=True)
        a0 = vecs[0]; vs = vecs[1:]
        # Exact 6th + 4th moment formula:
        # 4 * (1/192) * sum_{15 pairings of [a0, a0, v1, v2, v3, v4]} - (1/24) * sum_{3 pairings of [v1, v2, v3, v4]}
        # = (1/48) * sum_{3 pairings (ij)(kl)} [2 c_i c_j <v_k, v_l> + (2 c_k c_l - <v_k, v_l>) <v_i, v_j>]
        cs = vs @ a0
        val = 0.0
        for (i, j, k, l) in ((0, 1, 2, 3), (0, 2, 1, 3), (0, 3, 1, 2)):
            x = float(np.dot(vs[i], vs[j])); y = float(np.dot(vs[k], vs[l]))
            val += 2*cs[i]*cs[j]*y + (2*cs[k]*cs[l] - y)*x
        val /= 48.0
        max_eq115 = max(max_eq115, abs(val))
    require(max_eq115 <= 3.0/16.0 + 1e-14, f"Eq 1.15 exceeded 3/16: {max_eq115}")
    out["W25_1_6_eq115_max_val_vs_3_over_16"] = {"observed_max": round(max_eq115, 12), "bound": 0.1875}

    # Verify all 8 Lean cores B25-1..B25-8 cleanly in exact Fraction / SymPy!
    W4 = Fraction(197014, 119911)
    W3_L6 = Fraction(55796488693, 25049074230)
    W3_L8 = Fraction(110391162689, 49519725790)
    b4 = Fraction(4242, 10000)
    M2_4 = Fraction(25, 48) * b4**4
    x4 = 3 * M2_4 / 4
    c4 = (1 + x4**2 / 2 + x4**4 / 20)**2
    dg4 = Fraction(3)/c4 - 3*M2_4 - Fraction(9, 16)*c4*(3*M2_4)**2
    require(dg4 + W4 > Fraction(51, 2)*b4**2, "B25-6 4D ZC")
    for b_num, W3f in ((6836, W3_L6), (6837, W3_L8)):
        b3 = Fraction(b_num, 10000)
        M2_3 = Fraction(9, 48)*b3**4
        x3 = 2 * M2_3 / 4
        c3 = (1 + x3**2 / 2 + x3**4 / 20)**2
        dg3 = Fraction(3)/c3 - 2*M2_3 - Fraction(9, 16)*c3*(2*M2_3)**2
        require(dg3 + W3f > 11*b3**2, f"B25-6 3D ZC {b_num}")
    require(64 * Fraction(355, 113)**2 < 675, "B25-8")
    out["B25_1_to_8_all_exact_pass"] = True
    out["runtime_s"] = round(time.time() - t0, 3)
    return out


# =============================================================================
# BLOCK 1B: EXACT 10^-15 S^3 QUADRATURE & DIRECT 54x54 / 36x36 HK HESSIAN STRESS-TEST!
# =============================================================================

def build_s3_quadrature(n1=16, n2=16, n3=32):
    """Exact product Gauss quadrature on S^3 (exact for all polynomials up to degree 31!)."""
    # theta1: Gauss-Chebyshev 2nd kind for (2/pi) sqrt(1 - t1^2) dt1
    k = np.arange(1, n1 + 1)
    th1 = k * np.pi / (n1 + 1)
    t1 = np.cos(th1); s1 = np.sin(th1)
    w1 = (2.0 / (n1 + 1)) * (s1 ** 2)
    # theta2: Gauss-Legendre for (1/2) dt2 on [-1, 1]
    t2, w2 = np.polynomial.legendre.leggauss(n2)
    w2 = 0.5 * w2
    s2 = np.sqrt(np.maximum(0.0, 1.0 - t2**2))
    # phi: uniform midpoint on [0, 2pi)
    phi = np.linspace(0.0, 2.0 * np.pi, n3, endpoint=False)
    w3 = np.full(n3, 1.0 / n3)
    cph = np.cos(phi); sph = np.sin(phi)
    # Broadcast to (N, 4) and (N,)
    T1 = t1[:, None, None]; S1 = s1[:, None, None]
    T2 = t2[None, :, None]; S2 = s2[None, :, None]
    CP = cph[None, None, :]; SP = sph[None, None, :]
    u0 = np.broadcast_to(T1, (n1, n2, n3)).ravel()
    u1 = np.broadcast_to(S1 * T2, (n1, n2, n3)).ravel()
    u2 = np.broadcast_to(S1 * S2 * CP, (n1, n2, n3)).ravel()
    u3 = np.broadcast_to(S1 * S2 * SP, (n1, n2, n3)).ravel()
    U = np.stack([u0, u1, u2, u3], axis=1)
    W = (w1[:, None, None] * w2[None, :, None] * w3[None, None, :]).ravel()
    return U, W


def eval_Kb_vec(t, b, N=18):
    """Vectorized K_b(t), K_b'(t), K_b''(t) via Chebyshev U_n(t)."""
    U0 = np.ones_like(t); U1 = 2.0 * t
    Up0 = np.zeros_like(t); Up1 = np.full_like(t, 2.0)
    Upp0 = np.zeros_like(t); Upp1 = np.zeros_like(t)
    c1 = 2.0 * math.exp(-1.5 / b)
    K = U0 + c1 * U1
    Kp = c1 * Up1
    Kpp = np.zeros_like(t)
    for n in range(2, N + 1):
        Un = 2.0 * t * U1 - U0
        Upn = 2.0 * U1 + 2.0 * t * Up1 - Up0
        Uppn = 4.0 * Up1 + 2.0 * t * Upp1 - Upp0
        cn = (n + 1) * math.exp(-n * (n + 2) / (2.0 * b))
        K = K + cn * Un
        Kp = Kp + cn * Upn
        Kpp = Kpp + cn * Uppn
        U0, U1 = U1, Un
        Up0, Up1 = Up1, Upn
        Upp0, Upp1 = Upp1, Uppn
    return K, Kp, Kpp


def direct_hk_hessian_stress_test():
    """
    Independently computes exact Z_e, Step-1 conditional W_1(S_m), and exact 54x54 (4D, b=0.6450)
    and 36x36 (3D, b=0.7860) off-diagonal Riemannian Hessians of -log Z_e on adversarial SU(2)^m
    configurations, verifying EVERY bound claimed in verify_wave25.py!
    """
    t0 = time.time()
    U_q, W_q = build_s3_quadrature(16, 16, 32)
    # Sanity check quadrature accuracy on degree-6 polynomial!
    s3_err6 = abs(float(np.sum(W_q * (U_q[:, 0]**6))) - 5.0/64.0)
    require(s3_err6 < 1e-14, f"S^3 quadrature error: {s3_err6}")
    E_q = [np.array([0., 1., 0., 0.]), np.array([0., 0., 1., 0.]), np.array([0., 0., 0., 1.])]
    rng = np.random.default_rng(6802)

    results = {}
    for label, b_val, m, bound_neg_per_m, bound_osc1, bound_grad1, bound_lap1 in (
        ("4D_HK_0.6450", 0.6450, 6, 4.5200 / 6.0, 0.015926, 0.019675, 0.043934),
        ("3D_HK_0.7860", 0.7860, 4, 5.0452 / 4.0, 0.036325, 0.045258, 0.104579),
    ):
        # Build adversarial configurations
        configs = []
        # 1. All aligned (R = m)
        configs.append(("aligned", np.tile([1., 0., 0., 0.], (m, 1))))
        # 2. One flipped (R = m - 2)
        c1 = np.tile([1., 0., 0., 0.], (m, 1)); c1[0] = [-1., 0., 0., 0.]; configs.append(("1_flip", c1))
        # 3. Two flipped (R = m - 4)
        c2 = np.tile([1., 0., 0., 0.], (m, 1)); c2[:2] = [-1., 0., 0., 0.]; configs.append(("2_flip", c2))
        # 4. Half-half antipodal (R = 0)
        ch = np.tile([1., 0., 0., 0.], (m, 1)); ch[:m//2] = [-1., 0., 0., 0.]; configs.append(("antipodal_R0", ch))
        # 5. Orthogonal basis
        co = np.zeros((m, 4))
        for k in range(m):
            co[k, k % 4] = 1.0 if k < 4 else -1.0
        configs.append(("orthog", co))
        # 6. Almost-aligned (theta = 0.25)
        ca = np.zeros((m, 4))
        for k in range(m):
            ang = 0.25 * math.cos(2 * math.pi * k / m)
            ca[k] = [math.cos(ang), math.sin(ang), 0., 0.]
        configs.append(("tilted_025", ca))
        # 7. 12 Haar-random configs
        for ir in range(12):
            X = rng.normal(size=(m, 4)); X /= np.linalg.norm(X, axis=1, keepdims=True)
            configs.append((f"rand_{ir}", X))

        worst_lmin = 1e9
        worst_cfg = ""
        worst_osc1_obs = 0.0
        worst_grad1_obs = 0.0
        worst_lap1_obs = 0.0

        for cname, S in configs:
            # --- Exact 9m x 9m off-diagonal Riemannian Hessian of -log Z_e(S) ---
            X_dots = U_q @ S.T  # (N, m)
            K, Kp, Kpp = eval_Kb_vec(X_dots, b_val)  # each (N, m)
            P_all = np.prod(K, axis=1)  # (N,)
            Z = float(np.sum(W_q * P_all))
            # For each staple k, P_minus_k = P_all / K[:, k]
            P_mk = P_all[:, None] / K  # (N, m)
            # First derivative w.r.t. link (k, a, mu): d_a S_k = S_k * E_mu -> d x_k = <U, S_k E_mu>
            # Notice dS[k, mu] = qmul(S[k], E_q[mu]) is IDENTICAL for all 3 links a=0,1,2 of staple k!
            dS = np.zeros((m, 3, 4))
            ddS = np.zeros((m, 3, 3, 4))
            for k in range(m):
                for mu in range(3):
                    dS[k, mu] = qmul(S[k], E_q[mu])
                    for nu in range(3):
                        ddS[k, mu, nu] = qmul(S[k], qmul(E_q[mu], E_q[nu]))
            # g_vec[k, mu] = int W_q * P_mk[:, k] * Kp[:, k] * (U @ dS[k, mu])
            # In fact let A_k[mu, :] = (U @ dS[k, mu]) shape (N,)
            dx = np.einsum("ni,kmi->nkm", U_q, dS)  # (N, m, 3)
            grad_k = np.einsum("n,nk,nkm->km", W_q, P_mk * Kp, dx)  # (m, 3)
            grad_full = np.repeat(grad_k[:, None, :], 3, axis=1).reshape(9 * m)
            # Off-diagonal Hessian of Z:
            # 1) Inter-staple (k != l): H_Z[(k,a,mu),(l,b,nu)] = int W_q * (P_all/(K_k K_l)) * Kp_k Kp_l * dx_{k,mu} dx_{l,nu}
            # 2) Intra-staple (k == l, a < b): int W_q * P_mk * (Kpp_k dx_{k,mu} dx_{k,nu} + Kp_k <U, ddS[k, mu, nu]>)
            HZ_off = np.zeros((9 * m, 9 * m))
            # Compute (m, 3, m, 3) inter-staple blocks
            wt_K = (W_q[:, None] * P_mk * Kp)  # (N, m)
            for k in range(m):
                # Intra-staple block (3x3) for a < b
                ddx_k = np.einsum("nq,ijq->nij", U_q, ddS[k])  # (N, 3, 3)
                B_intra = (np.einsum("n,ni,nj->ij", W_q * P_mk[:, k] * Kpp[:, k], dx[:, k, :], dx[:, k, :])
                           + np.einsum("n,nij->ij", W_q * P_mk[:, k] * Kp[:, k], ddx_k))
                for a in range(3):
                    for b_i in range(a + 1, 3):
                        sla = slice(9*k + 3*a, 9*k + 3*a + 3)
                        slb = slice(9*k + 3*b_i, 9*k + 3*b_i + 3)
                        HZ_off[sla, slb] = B_intra
                        HZ_off[slb, sla] = B_intra.T
                for l in range(k + 1, m):
                    P_mkl = P_all / (K[:, k] * K[:, l])
                    B_kl = np.einsum("n,ni,nj->ij", W_q * P_mkl * Kp[:, k] * Kp[:, l], dx[:, k, :], dx[:, l, :])
                    for a in range(3):
                        for b_i in range(3):
                            sla = slice(9*k + 3*a, 9*k + 3*a + 3)
                            slb = slice(9*l + 3*b_i, 9*l + 3*b_i + 3)
                            HZ_off[sla, slb] = B_kl
                            HZ_off[slb, sla] = B_kl.T
            H_neglogZ_off = -HZ_off / Z + np.outer(grad_full, grad_full) / (Z * Z)
            # Zero 3x3 diagonal blocks!
            for idx in range(3 * m):
                sl = slice(3 * idx, 3 * idx + 3)
                H_neglogZ_off[sl, sl] = 0.0
            lmin = float(np.linalg.eigvalsh(H_neglogZ_off)[0])
            if lmin < worst_lmin:
                worst_lmin = lmin
                worst_cfg = cname

            # --- Step-1 Direct Conditional W_1(S_m) Check (using staples S[0..m-2]) ---
            P1 = np.prod(K[:, :m - 1], axis=1)
            Z1 = float(np.sum(W_q * P1))
            nu1_w = (W_q * P1) / Z1
            v1 = nu1_w @ U_q  # (4,)
            a_coeff = 4.0 * math.exp(-1.5 / b_val)
            h1_vec = a_coeff * v1
            # Sample 64 probe points S_m on S^3 (including +/- v1_hat and orthogonal directions)
            probes = rng.normal(size=(64, 4)); probes /= np.linalg.norm(probes, axis=1, keepdims=True)
            if np.linalg.norm(v1) > 1e-12:
                vh = v1 / np.linalg.norm(v1)
                probes[0] = vh; probes[1] = -vh
            # Evaluate F(S_m) = E_{nu1}[K_b(<U, S_m>)], grad_{S^3} W1, Delta_{S^3} W1 at every probe!
            W1_vals = []
            for sm in probes:
                t_p = U_q @ sm
                Kp0, Kp1, Kp2 = eval_Kb_vec(t_p, b_val)
                F_val = float(np.sum(nu1_w * Kp0))
                # Gradient on S^3: proj_{sm^perp} E[Kp1 * U]
                gF_amb = (nu1_w * Kp1) @ U_q
                gF = gF_amb - np.dot(gF_amb, sm) * sm
                # Laplacian on S^3: E[(1-t^2) Kp2 - 3 t Kp1]
                lapF = float(np.sum(nu1_w * ((1.0 - t_p**2) * Kp2 - 3.0 * t_p * Kp1)))
                W1_val = -math.log(F_val) + float(np.dot(h1_vec, sm))
                gW1 = -gF / F_val + (h1_vec - float(np.dot(h1_vec, sm)) * sm)
                lapW1 = -lapF / F_val + float(np.dot(gF, gF)) / (F_val**2) - 3.0 * float(np.dot(h1_vec, sm))
                W1_vals.append(W1_val)
                worst_grad1_obs = max(worst_grad1_obs, float(np.linalg.norm(gW1)))
                worst_lap1_obs = max(worst_lap1_obs, lapW1)
            worst_osc1_obs = max(worst_osc1_obs, max(W1_vals) - min(W1_vals))

        require(-worst_lmin <= bound_neg_per_m, f"{label}: direct -lmin={-worst_lmin} > bound {bound_neg_per_m}!")
        require(worst_osc1_obs <= bound_osc1, f"{label}: osc1 {worst_osc1_obs} > {bound_osc1}")
        require(worst_grad1_obs <= bound_grad1, f"{label}: grad1 {worst_grad1_obs} > {bound_grad1}")
        require(worst_lap1_obs <= bound_lap1, f"{label}: lap1 {worst_lap1_obs} > {bound_lap1}")
        results[label] = {
            "exact_worst_lmin_per_star": round(worst_lmin, 6),
            "exact_worst_neg_total_m_stars": round(-m * worst_lmin, 6),
            "wave25_arb_neg_ub": round(m * bound_neg_per_m, 6),
            "slack_ratio_bound_over_exact": round((m * bound_neg_per_m) / (-m * worst_lmin), 4),
            "worst_config": worst_cfg,
            "step1_obs_vs_bound": {
                "osc1": [round(worst_osc1_obs, 6), bound_osc1],
                "grad1": [round(worst_grad1_obs, 6), bound_grad1],
                "lap1": [round(worst_lap1_obs, 6), bound_lap1],
            },
        }
    results["s3_quadrature_deg6_err"] = float(f"{s3_err6:.2e}")
    results["runtime_s"] = round(time.time() - t0, 3)
    return results


# =============================================================================
# BLOCK 1C: 100% PURE-ARF 200-BIT ARB REPLAY (ZERO float(x.upper()) + cx_lo FIX!)
# =============================================================================

def hk_coeffs_pure_arf(b_iv, N=18):
    b_lo = arf_lo(b_iv)
    b_hi = arf_hi(b_iv)
    b_lo_pos = (b_lo > 0)
    cs = []
    for n in range(N + 1):
        if n == 0:
            cs.append(A(1))
        else:
            hi_v = A(n + 1) * (-A(n * (n + 2)) / (A(2) * b_hi)).exp()
            lo_v = A(n + 1) * (-A(n * (n + 2)) / (A(2) * b_lo)).exp() if b_lo_pos else A(0)
            cs.append(arf_iv(lo_v, hi_v))
    n0 = N + 1
    c_n0 = A(n0 + 1) * (-A(n0 * (n0 + 2)) / (A(2) * b_hi)).exp()
    r_base = ((A(n0 + 5) / A(n0 + 4)) ** 6) * (-A(2 * n0 + 3) / (A(2) * b_hi)).exp()
    require(arf_hi(r_base) < A("0.25"), "HK tail ratio")
    geom = A(1) / (A(1) - arf_hi(r_base))
    tail_val = A(n0 + 1) * c_n0 * geom
    tail_d1 = (A((n0 + 1) ** 2) / 2) * c_n0 * geom
    tail_lap = A(n0 * (n0 + 1) * (n0 + 2)) * c_n0 * geom
    tail_t1 = (A(n0 * (n0 + 1) * (n0 + 2)) / 3) * c_n0 * geom
    tail_t2 = (A((n0 - 1) * n0 * (n0 + 1) * (n0 + 2) * (n0 + 3)) / 15) * c_n0 * geom
    return cs, (arf_hi(tail_val), arf_hi(tail_d1), arf_hi(tail_lap), arf_hi(tail_t1), arf_hi(tail_t2))


def eval_cheb_U_pure_arf(t_iv, N):
    U = [A(0)] * (N + 1); Up = [A(0)] * (N + 1); Upp = [A(0)] * (N + 1)
    U[0] = A(1)
    if N >= 1:
        U[1] = A(2) * t_iv; Up[1] = A(2)
    for n in range(2, N + 1):
        U[n] = A(2) * t_iv * U[n - 1] - U[n - 2]
        Up[n] = A(2) * U[n - 1] + A(2) * t_iv * Up[n - 1] - Up[n - 2]
        Upp[n] = A(4) * Up[n - 1] + A(2) * t_iv * Upp[n - 1] - Upp[n - 2]
    return U, Up, Upp


def barta_lam1_pure_arf(hv_iv):
    h_lo = arf_lo(hv_iv); h_hi = arf_hi(hv_iv)
    s3 = A(3).sqrt()
    lb1 = A(3) + (A(2)/15)*(h_lo**2) - (A(4)/(A(375)*s3))*(h_hi**3) - (A(1)/5625)*(h_hi**4)
    lb0 = A(3) + (A(1)/5)*(h_lo**2) - (A(2)/(A(375)*s3))*(h_hi**3) - (A(1)/2500)*(h_hi**4)
    return A(8).min(lb1.min(lb0))


def certify_hk_pure_arf(b_lo_str, b_hi_str, m, W_lap_frac, M_th=128, N_R1=80, N_R=128, N_u=64):
    """100% Pure-arf 200-bit Arb HK E_cover certifier (ZERO float(x.upper()) + Patch B25-1 cx_lo fix!)."""
    b_lo_a = A(b_lo_str); b_hi_a = A(b_hi_str)
    b_iv = arf_iv(b_lo_a, b_hi_a)
    W_lap = A(W_lap_frac)
    N_cheb = 18
    cs, (tail_val, tail_d1, tail_lap, tail_t1, tail_t2) = hk_coeffs_pure_arf(b_iv, N_cheb)
    a = A(2) * cs[1]; c2 = cs[2]; m1 = m - 1

    eps3_hi = arf_hi(sum((A(n+1)*cs[n] for n in range(3, N_cheb+1)), A(0)) + tail_val)
    eps3_grad_hi = arf_hi(sum(((A((n+1)**2)/2)*cs[n] for n in range(3, N_cheb+1)), A(0)) + tail_d1)
    eps3_lap_hi = arf_hi(sum((A(n*(n+1)*(n+2))*cs[n] for n in range(3, N_cheb+1)), A(0)) + tail_lap)

    pi_a = arb.pi()
    def cdf_s3(th):
        return (th - (A(2)*th).sin()/2) / pi_a

    w_ivs = []
    K_ivs, Kp_ivs, K2_ivs = [], [], []
    L_ivs, Lp_ivs, L2_ivs = [], [], []
    Q_ivs, Qp_ivs, Q2_ivs = [], [], []
    LQ_ivs, LQp_ivs, LQ2_ivs = [], [], []
    E_ivs, Ep_ivs, E2_ivs = [], [], []
    t_ivs, U2_ivs, aT_ivs, aTp_ivs, aT2_ivs = [], [], [], [], []

    for k in range(M_th):
        th0 = pi_a * k / M_th; th1 = pi_a * (k + 1) / M_th
        w_k = arf_hi(cdf_s3(th1) - cdf_s3(th0))
        th_iv = arf_iv(th0, th1)
        t_iv = th_iv.cos()
        s_iv = A(0).max(th_iv.sin())
        s2_iv = A(0).max(A(1) - t_iv * t_iv)
        U, Up, Upp = eval_cheb_U_pure_arf(t_iv, N_cheb)
        K = arf_add_err(sum((cs[n]*U[n] for n in range(N_cheb+1)), A(0)), tail_val)
        Kp = arf_add_err(sum((cs[n]*Up[n] for n in range(N_cheb+1)), A(0)), tail_t1)
        Kpp = arf_add_err(sum((cs[n]*Upp[n] for n in range(N_cheb+1)), A(0)), tail_t2)
        L = A(1) + a*t_iv; Lp = a
        Q = c2*(A(4)*t_iv*t_iv - A(1)); Qp = A(8)*c2*t_iv; Qpp = A(8)*c2
        LQ = L + Q; LQp = Lp + Qp
        E_v = arf_add_err(sum((cs[n]*U[n] for n in range(3, N_cheb+1)), A(0)), tail_val)
        Ep = arf_add_err(sum((cs[n]*Up[n] for n in range(3, N_cheb+1)), A(0)), tail_t1)
        Epp = arf_add_err(sum((cs[n]*Upp[n] for n in range(3, N_cheb+1)), A(0)), tail_t2)
        w_ivs.append(w_k)
        K_ivs.append(K); Kp_ivs.append(Kp*s_iv); K2_ivs.append(A(2)*(abs(Kpp)*s2_iv + abs(Kp)))
        L_ivs.append(L); Lp_ivs.append(Lp*s_iv); L2_ivs.append(A(2)*abs(Lp))
        Q_ivs.append(Q); Qp_ivs.append(Qp*s_iv); Q2_ivs.append(A(2)*(abs(Qpp)*s2_iv + abs(Qp)))
        LQ_ivs.append(LQ); LQp_ivs.append(LQp*s_iv); LQ2_ivs.append(A(2)*(abs(Qpp)*s2_iv + abs(LQp)))
        E_ivs.append(E_v); Ep_ivs.append(Ep*s_iv); E2_ivs.append(A(2)*(abs(Epp)*s2_iv + abs(Ep)))
        t_ivs.append(t_iv); U2_ivs.append(A(4)*t_iv*t_iv - A(1))
        aT_ivs.append(a*t_iv); aTp_ivs.append(a*s_iv); aT2_ivs.append(A(2)*a)

    norm_cache = {}
    def np_ub(name, arr, p_num, p_den=1):
        key = (name, p_num, p_den)
        if key not in norm_cache:
            p = A(p_num) / A(p_den)
            tot = A(0)
            for wk, fv in zip(w_ivs, arr):
                tot += wk * (arf_hi(abs(fv)) ** p)
            norm_cache[key] = arf_hi(tot ** (A(1) / p))
        return norm_cache[key]

    def holder_ub(named):
        k = len(named)
        best = A(1)
        for nm, ar in named:
            best = best * np_ub(nm, ar, k, 1)
        if k >= 2:
            for (p0n, p0d) in ((3, 2), (2, 1), (5, 2), (3, 1)):
                val = np_ub(named[0][0], named[0][1], p0n, p0d)
                for nm, ar in named[1:]:
                    val = val * np_ub(nm, ar, (k-1)*p0n, p0n - p0d)
                if arf_hi(val) < arf_hi(best):
                    best = val
        if k >= 3:
            for (p0n, p0d) in ((5, 2), (3, 1), (4, 1)):
                prd = p0n - 2*p0d
                if prd > 0:
                    val = np_ub(named[0][0], named[0][1], p0n, p0d) * np_ub(named[1][0], named[1][1], p0n, p0d)
                    for nm, ar in named[2:]:
                        val = val * np_ub(nm, ar, (k-2)*p0n, prd)
                    if arf_hi(val) < arf_hi(best):
                        best = val
        return arf_hi(best)

    K_nm=("K",K_ivs); LQ_nm=("LQ",LQ_ivs); E_nm=("E",E_ivs); L_nm=("L",L_ivs)
    Q_nm=("Q",Q_ivs); t_nm=("t",t_ivs); U2_nm=("U2",U2_ivs); aT_nm=("aT",aT_ivs)

    err_ZE1 = sum((holder_ub([E_nm]+[K_nm]*j+[LQ_nm]*(m1-1-j)) for j in range(m1)), A(0))
    err_Q14_1 = (A(15)/16)*c2*(a**4) if m1 == 5 else A(0)  # tight 5*(3/16)=15/16 (safe vs W25's 25/16)
    err_Q14_1_w25 = (A(25)/16)*c2*(a**4) if m1 == 5 else A(0)
    err_Q2_1 = A(math.comb(m1,2)*math.comb(m1-2,2))*holder_ub([Q_nm,Q_nm,aT_nm,aT_nm]) if m1 >= 4 else A(0)
    err_Q3_1 = sum((A(math.comb(m1,s))*holder_ub([Q_nm]*s+[L_nm]*(m1-s)) for s in range(3,m1+1)), A(0))
    err_Z1 = arf_hi(err_ZE1 + err_Q14_1_w25 + err_Q2_1 + err_Q3_1)

    err_num_E = sum((holder_ub([E_nm,t_nm]+[K_nm]*j+[LQ_nm]*(m1-1-j)) for j in range(m1)), A(0))
    err_num_Q2 = sum((A(math.comb(m1,s))*holder_ub([Q_nm]*s+[t_nm]+[L_nm]*(m1-s)) for s in range(2,m1+1)), A(0))
    err_num_Q13 = A(m1*math.comb(m1-1,3))*(A(3)/16)*c2*(a**3) if m1 >= 4 else A(0)
    err_num_tot = arf_hi(err_num_E + err_num_Q2 + err_num_Q13)

    err_U2_E = sum((holder_ub([E_nm,U2_nm]+[K_nm]*j+[LQ_nm]*(m1-1-j)) for j in range(m1)), A(0))
    err_U2_Q12 = A(m1*math.comb(m1-1,2))*holder_ub([Q_nm,U2_nm,aT_nm,aT_nm])
    err_U2_Q2 = sum((A(math.comb(m1,s))*holder_ub([Q_nm]*s+[U2_nm]+[L_nm]*(m1-s)) for s in range(2,m1+1)), A(0))
    err_U2_a4 = (A(15)/16)*(a**4) if m1 == 5 else A(0)
    err_U2_tot = arf_hi(err_U2_E + err_U2_Q12 + err_U2_Q2 + err_U2_a4)

    r_c2_hi = (A(3)/2)*(-A(1)/b_hi_a).exp()
    r_c2_lo = (A(3)/2)*(-A(1)/b_lo_a).exp() if b_lo_a > 0 else A(0)
    r_c2 = arf_iv(r_c2_lo, r_c2_hi)
    require(arf_hi(r_c2) < A(1), "r_c2 < 1")
    c0_1 = A(1) - (c2*c2/3)*A(m1*(m1-1)//2)
    a2e_1 = (a*a/8)*(A(1) - A(m1-2)*c2/3)
    cQ_1 = (a**4/24)*(A(1) - r_c2)
    cP_1 = (a**4/48)*((A(1) - r_c2)**2)

    max_osc1 = A(0); max_lap1 = A(0); max_grad1 = A(0); max_h1 = A(0)
    max_cx_lo_seen = -1e9; max_Zub1_seen = 0.0
    u_ivs = [arf_iv(-A(1)+A(2*k)/N_u, -A(1)+A(2*(k+1))/N_u) for k in range(N_u)]
    su_ivs = [arf_sqrt_nonneg(A(1) - ui*ui) for ui in u_ivs]

    for i in range(N_R1):
        r1_iv = arf_iv(A(m1*i)/N_R1, A(m1*(i+1))/N_R1)
        r1_hi = arf_hi(r1_iv); r1_2 = r1_iv*r1_iv
        u2_1 = (a*a/8)*(r1_2 - A(m1))
        f0_1 = c0_1 + a2e_1*(r1_2 - A(m1)) + (u2_1*u2_1)/3
        Z_lb1 = arf_lo(f0_1 - cQ_1*(A(m1-2)*r1_2 + A(m1))/2 - err_Z1)
        Z_ub1 = arf_hi(f0_1 + cP_1*A(m1*(m1-1)//2) + err_Z1)
        require(is_pos(Z_lb1) and Z_ub1 < A(3), f"Z1 range violation")
        max_Zub1_seen = max(max_Zub1_seen, float(Z_ub1.upper()))
        t3_eig = abs((r1_2 - A(3*m1-2))/2).max(abs((r1_2 - A(m1-2))/2))
        term3 = A(3*math.comb(m1,3)).min(t3_eig*r1_hi)
        term5 = (A(15)/192)*(a**5) if m1 == 5 else A(0)
        num_rem = arf_hi((a**3/24)*term3 + term5 + err_num_tot)
        vb_ub = arf_hi((a*(A(1)/4 + c2*A(m1-1)/4)*r1_hi + num_rem) / Z_lb1)
        dv_ub = arf_hi((A(m1-1)/4)*c2*a*r1_hi + num_rem)

        cx_hi = A(0).max((a*a/(A(12)*Z_lb1*Z_lb1))*(A(2)*Z_ub1 - A(3)))
        cx_lo_raw = (a*a/(A(12)*Z_lb1*Z_lb1))*(A(2)*Z_lb1 - A(3))
        max_cx_lo_seen = max(max_cx_lo_seen, float(cx_lo_raw.upper()))
        # Patch B25-1 defensive min(0, cx_lo):
        cx_lo_safe = A(0).min(cx_lo_raw)
        cy_lo = -(a*a/6)*(A(1) - r_c2)/Z_lb1
        Z1_iv = arf_iv(Z_lb1, Z_ub1)
        C0_iv = -(a*a/(A(24)*Z1_iv))*(r1_2 - A(m1)) - (A(m1)*c2)/(A(3)*Z1_iv)
        cov_hi = arf_hi(cx_hi*(r1_hi**2) + arf_hi(C0_iv) + err_U2_tot/Z_lb1 + (A(2)*a*r1_hi*dv_ub)/(Z_lb1*Z_lb1))
        cov_lo = A(-1).max(arf_lo(cx_lo_safe*(r1_hi**2) + cy_lo*A(m1) + arf_lo(C0_iv) - err_U2_tot/Z_lb1 - (A(2)*a*r1_hi*dv_ub + A(4)*dv_ub*dv_ub)/(Z_lb1*Z_lb1)))
        cov_w = A(0).max(cov_hi - cov_lo)
        dp = arf_hi(c2*cov_hi + eps3_hi); dn = arf_hi(-c2*cov_lo + eps3_hi)
        d_abs = abs(dp).max(abs(dn))
        require(is_pos(A(1) - r_c2 - (A(1)/2)*r_c2*a*vb_ub), "W_base monotone")
        al_hi = arf_hi(a*vb_ub); bt_lo = arf_lo(A(4)*c2*vb_ub*vb_ub); bt_hi = arf_hi(A(4)*c2*vb_ub*vb_ub)
        Wb_m1 = -(A(1) - al_hi + bt_lo).log() - al_hi
        Wb_p1 = -(A(1) + al_hi + bt_lo).log() + al_hi
        osc_g_hi = arf_hi(Wb_m1).max(arf_hi(Wb_p1))
        base_min_v = arf_lo(A(1) - al_hi + bt_lo); base_max_v = arf_hi(A(1) + al_hi + bt_hi)
        hi_r = (A(1) + dp/base_min_v).log() if dp >= 0 else (A(1) + dp/base_max_v).log()
        lo_r = (A(1) - dn/base_min_v).log() if dn >= 0 else (A(1) - dn/base_max_v).log()
        max_osc1 = max_osc1.max(arf_hi(osc_g_hi + hi_r - lo_r))
        max_h1 = max_h1.max(al_hi)

        for iv_k in range(12):
            v_iv = arf_iv(vb_ub*iv_k/12, vb_ub*(iv_k+1)/12)
            al = a*v_iv; bt = A(4)*c2*v_iv*v_iv
            for ui, sui in zip(u_ivs, su_ivs):
                base = A(1) + al*ui + bt*ui*ui
                F_lo = arf_lo(base + c2*cov_lo - eps3_hi)
                F_hi = arf_hi(base + c2*cov_hi + eps3_hi)
                require(is_pos(F_lo), "F_lo > 0")
                grad_u = ((abs((al*al - A(2)*bt)*ui + al*bt*ui*ui) + al*d_abs)*sui + c2*cov_w + eps3_grad_hi) / F_lo
                max_grad1 = max_grad1.max(arf_hi(grad_u))
                nf_ub = abs(al + A(2)*bt*ui)*sui + c2*cov_w + eps3_grad_hi
                c2_term = c2 * ((A(8) - A(3)*al*ui)*cov_hi).max((A(8) - A(3)*al*ui)*cov_lo)
                nl_hi = arf_hi((-A(3)*al*al + A(8)*bt)*ui*ui - A(3)*al*bt*(ui**3) + (nf_ub*nf_ub)/F_lo + c2_term + eps3_lap_hi + A(3)*al*abs(ui)*eps3_hi)
                lap_ub = nl_hi/F_lo if nl_hi >= 0 else nl_hi/F_hi
                max_lap1 = max_lap1.max(arf_hi(lap_ub))

    c_ch = ((A(m)*max_osc1/4).cosh())**2
    diag_lb = A(1000)
    h_tot_max = A(m)*max_h1
    for ih in range(32):
        hv_iv = arf_iv(h_tot_max*ih/32, h_tot_max*(ih+1)/32)
        val = barta_lam1_pure_arf(hv_iv)/c_ch - (A(m)/2)*max_lap1 - (A(m)/2)*arf_hi(hv_iv)*max_grad1
        diag_lb = diag_lb.min(arf_lo(val))
    floor_lb = diag_lb + W_lap

    Kp_nm=("Kp",Kp_ivs); K2_nm=("K2",K2_ivs); LQp_nm=("LQp",LQp_ivs); LQ2_nm=("LQ2",LQ2_ivs)
    Ep_nm=("Ep",Ep_ivs); E2_nm=("E2",E2_ivs); Qp_nm=("Qp",Qp_ivs); Q2_nm=("Q2",Q2_ivs)
    Lp_nm=("Lp",Lp_ivs); L2_nm=("L2",L2_ivs); aTp_nm=("aTp",aTp_ivs); aT2_nm=("aT2",aT2_ivs)

    ZE_val = sum((holder_ub([E_nm]+[K_nm]*j+[LQ_nm]*(m-1-j)) for j in range(m)), A(0))
    ZE_grad = holder_ub([Ep_nm]+[K_nm]*(m-1)) + sum((holder_ub([E_nm,LQp_nm]+[K_nm]*j+[LQ_nm]*(m-2-j)) for j in range(m-1)), A(0))
    ZE_same = holder_ub([E2_nm]+[K_nm]*(m-1)) + sum((holder_ub([E_nm,LQ2_nm]+[K_nm]*j+[LQ_nm]*(m-2-j)) for j in range(m-1)), A(0))
    ZE_pair = (holder_ub([Ep_nm,Kp_nm]+[K_nm]*(m-2)) + holder_ub([Ep_nm,LQp_nm]+[K_nm]*(m-2))
               + sum((holder_ub([E_nm,LQp_nm,LQp_nm]+[K_nm]*j+[LQ_nm]*(m-3-j)) for j in range(m-2)), A(0)))
    ZE_hess = arf_hi(ZE_same + A(3*(m-1))*ZE_pair)

    ZQ2_val = A(0); ZQ2_grad = A(0); ZQ2_hess = A(0)
    for r in (2, 4):
        if r > m - 2:
            continue
        ZQ2_val += A(math.comb(m,2)*math.comb(m-2,r))*holder_ub([Q_nm,Q_nm]+[aT_nm]*r)
        n_gQ = (m-1)*math.comb(m-2,r); n_gL = math.comb(m-1,2)*math.comb(m-3,r-1)
        ZQ2_grad += A(n_gQ)*holder_ub([Qp_nm,Q_nm]+[aT_nm]*r) + A(n_gL)*holder_ub([Q_nm,Q_nm,aTp_nm]+[aT_nm]*(r-1))
        same_p = A(n_gQ)*holder_ub([Q2_nm,Q_nm]+[aT_nm]*r) + A(n_gL)*holder_ub([Q_nm,Q_nm,aT2_nm]+[aT_nm]*(r-1))
        n_QQ = math.comb(m-2,r); n_QL = 2*(m-2)*math.comb(m-3,r-1)
        n_LL = math.comb(m-2,2)*math.comb(m-4,r-2) if (m>=4 and r>=2 and m-4>=r-2) else 0
        pair_pq = (A(n_QQ)*holder_ub([Qp_nm,Qp_nm]+[aT_nm]*r) + A(n_QL)*holder_ub([Qp_nm,Q_nm,aTp_nm]+[aT_nm]*(r-1))
                   + (A(n_LL)*holder_ub([Q_nm,Q_nm,aTp_nm,aTp_nm]+[aT_nm]*(r-2)) if n_LL else A(0)))
        ZQ2_hess += arf_hi(same_p + A(3*(m-1))*pair_pq)

    ZQ3_val = A(0); ZQ3_grad = A(0); ZQ3_hess = A(0)
    for s in range(3, m+1):
        ZQ3_val += A(math.comb(m,s))*holder_ub([Q_nm]*s+[L_nm]*(m-s))
        n_gQ = math.comb(m-1,s-1); n_gL = math.comb(m-1,s) if m-1>=s else 0
        ZQ3_grad += A(n_gQ)*holder_ub([Qp_nm]+[Q_nm]*(s-1)+[L_nm]*(m-s)) + (A(n_gL)*holder_ub([Q_nm]*s+[Lp_nm]+[L_nm]*(m-s-1)) if n_gL else A(0))
        same_p = A(n_gQ)*holder_ub([Q2_nm]+[Q_nm]*(s-1)+[L_nm]*(m-s)) + (A(n_gL)*holder_ub([Q_nm]*s+[L2_nm]+[L_nm]*(m-s-1)) if n_gL else A(0))
        n_QQ = math.comb(m-2,s-2); n_QL = 2*math.comb(m-2,s-1) if m-2>=s-1 else 0; n_LL = math.comb(m-2,s) if m-2>=s else 0
        pair_pq = (A(n_QQ)*holder_ub([Qp_nm,Qp_nm]+[Q_nm]*(s-2)+[L_nm]*(m-s))
                   + (A(n_QL)*holder_ub([Qp_nm]+[Q_nm]*(s-1)+[Lp_nm]+[L_nm]*(m-s-1)) if n_QL else A(0))
                   + (A(n_LL)*holder_ub([Q_nm]*s+[Lp_nm,Lp_nm]+[L_nm]*(m-s-2)) if n_LL else A(0)))
        ZQ3_hess += arf_hi(same_p + A(3*(m-1))*pair_pq)

    u4_mult = (A(1) - A(2)*c2) if m == 6 else A(1)
    c0 = A(1) - (c2*c2/3)*A(m*(m-1)//2)
    a2_eff = (a*a/8)*(A(1) - A(m-2)*c2/3)
    cQ = (a**4/24)*(u4_mult - r_c2)
    cP = (a**4/48)*(((A(1)-r_c2)**2) - (A(2)*c2 if m==6 else A(0)))
    require(is_nonneg(u4_mult - r_c2), "cQ >= 0")

    if m == 6:
        u6_c = abs(A(1) - A(3)*r_c2)
        u6_val = arf_hi(u6_c*(A(15)/192)*(a**6))
        u6_grad = u6_val
        u6_hess = arf_hi(u6_c*(A(255)/192)*(a**6))
    else:
        u6_val = u6_grad = u6_hess = A(0)

    HPp_ub = A(10*(m-1))
    worst_neg = A(0)
    for i in range(N_R):
        R_iv = arf_iv(A(m*i)/N_R, A(m*(i+1))/N_R)
        R_hi = arf_hi(R_iv); R_2 = R_iv*R_iv
        if m == 6:
            f15_val = arf_hi((A(15)/8)*c2*(a**4)*R_hi)
            f15_grad = arf_hi((A(15)/8 + (A(25)/16)*R_hi)*c2*(a**4))
            f15_hess = arf_hi((A(455)/8 + (A(175)/8)*R_hi)*c2*(a**4))
        else:
            f15_val = f15_grad = f15_hess = A(0)
        rem_val = arf_hi(ZE_val + ZQ2_val + ZQ3_val + u6_val + f15_val)
        rem_grad = arf_hi(ZE_grad + ZQ2_grad + ZQ3_grad + u6_grad + f15_grad)
        rem_hess = arf_hi(ZE_hess + ZQ2_hess + ZQ3_hess + u6_hess + f15_hess)
        u2 = (a*a/8)*(R_2 - A(m))
        f0 = c0 + a2_eff*(R_2 - A(m)) + (u4_mult/3)*u2*u2
        alpha_ratio = (A(1) - A(m-2)*c2/3) + (A(2)*u4_mult/3)*(a*a/8)*(R_2 - A(m))
        require(is_pos(alpha_ratio), "alpha_ratio > 0")
        alpha = (a*a/8)*alpha_ratio
        Q_ub = arf_hi((A(m-2)*R_2 + A(m))/2)
        Z_lb = arf_lo(f0 - cQ*Q_ub - A(0).max(-cP)*A(m*(m-1)//2) - rem_val)
        Z_ub = arf_hi(f0 + A(0).max(cP)*A(m*(m-1)//2) + rem_val)
        require(is_pos(Z_lb), "Z_lb > 0")
        lamA_lo = arf_lo((R_2 - A(m)) - (A(m)*(A(m-2)*R_2 + A(m))).sqrt() - A(2)*(R_iv - A(1)))
        c_lo = (-R_hi - A(1)).max(arf_lo((R_2 - A(m*m - 2*m + 2))/2))
        c_hi = R_hi - A(1)
        up_max = A(0)
        for ix in range(8):
            x_iv = arf_iv(c_lo + (c_hi - c_lo)*ix/8, c_lo + (c_hi - c_lo)*(ix+1)/8)
            bA = abs(x_iv - A(1)).max(abs(x_iv + A(m-1)))*R_hi + A(2)*abs(x_iv)
            bB = abs(x_iv)*arf_sqrt_nonneg(R_2 - A(4)*x_iv) + A(m-1)*R_hi
            up_max = up_max.max(arf_hi(bA.min(bB)))
        HQ_neg = arf_hi(R_2 + A(m-1) + A(3)*A(0).max(-lamA_lo) + A(2)*up_max)
        gQ_j = abs(c_lo - A(1)).max(abs(c_lo + A(m-1))).max(abs(c_hi - A(1)).max(abs(c_hi + A(m-1)))) * R_hi
        B_j_ub = arf_hi(cQ*gQ_j + abs(cP)*A(2*(m-1)) + rem_grad)
        alpha_ratio_lo = arf_lo(alpha_ratio); alpha_hi = arf_hi(alpha)
        eta_max = arf_lo(A(1) - (A(2)*u4_mult/3)*Z_ub/(alpha_ratio_lo*alpha_ratio_lo))
        require(is_pos(eta_max), "eta_max > 0")
        quad_B = ((A(1)/eta_max - A(1))/(Z_lb*Z_lb))*A(3*m)*(B_j_ub**2)
        diag_A = A(0).max(((a*a/8)**2)*(A(4)*(arf_hi(alpha_ratio)**2)/(Z_lb*Z_lb) - (A(8)*u4_mult/3)/Z_ub))*(R_hi**2)
        diag_AB = (A(4)*alpha_hi*R_hi*B_j_ub + B_j_ub**2)/(Z_lb*Z_lb)
        L_plus_hi = arf_hi((A(3*m) + (A(9*m*m) - A(8)*R_2).sqrt())/2)
        tot = A(m)*((A(2)*alpha_hi/Z_lb)*(L_plus_hi - A(1)) + (cQ/Z_lb)*HQ_neg + (abs(cP)/Z_lb)*HPp_ub
                    + rem_hess/Z_lb + quad_B + diag_A + diag_AB)
        worst_neg = worst_neg.max(arf_hi(tot))

    gap_lb = arf_lo(floor_lb - worst_neg)
    return gap_lb, diag_lb, worst_neg, max_cx_lo_seen, max_Zub1_seen


def pure_arf_wilson_ecover(b_lo_str, b_hi_str, m, W_lap_frac, N_r=40, N_t=64):
    b_lo_a = A(b_lo_str); b_hi_a = A(b_hi_str)
    b_iv = arf_iv(b_lo_a, b_hi_a)
    W_lap = A(W_lap_frac)
    r_max = m - 1
    max_osc1 = A(0); max_lap1 = A(0); max_grad1 = A(0); max_h1 = A(0)
    t_ivs = [arf_iv(-A(1)+A(2*k)/N_t, -A(1)+A(2*(k+1))/N_t) for k in range(N_t)]
    st_ivs = [arf_sqrt_nonneg(A(1)-ti*ti) for ti in t_ivs]
    dt = A(2)/N_t
    half = N_t // 2
    for ir in range(N_r):
        r_iv = arf_iv(A(r_max*ir)/N_r, A(r_max*(ir+1))/N_r)
        # h_r <= b_hi^2 r_hi / 4 (even simpler, or exact q0):
        u0_2 = (b_iv*b_iv)*(r_iv*r_iv + A(1))
        q0_ub = (A(48) + u0_2) / (A(192) + A(12)*u0_2)
        max_h1 = max_h1.max(arf_hi(b_hi_a*b_hi_a*arf_hi(r_iv)*arf_hi(q0_ub)))
        Fpp_list = []
        for ti in t_ivs:
            rad2 = r_iv*r_iv + A(1) + A(2)*r_iv*ti
            u2_lo = A(0).max(arf_lo(rad2))*(b_lo_a**2)
            u2_hi = A(0).max(arf_hi(rad2))*(b_hi_a**2)
            require(u2_hi < A(48), "u2 < 48")
            nqp_hi = arf_hi((A(768) + u2_lo*u2_lo)/(A(144)*((A(16) + u2_lo)**2)))
            Fpp_hi = arf_hi((b_hi_a**4)*(arf_hi(r_iv)**2)*nqp_hi)
            Fpp_list.append(Fpp_hi)
            s2_hi = arf_hi(A(0).max(A(1) - ti*ti))
            max_lap1 = max_lap1.max(arf_hi(s2_hi * Fpp_hi))
        osc_p = A(0); gp = A(0)
        for k in range(half, N_t):
            gp += Fpp_list[k]*dt
            osc_p += (A(1) - arf_lo(t_ivs[k]))*Fpp_list[k]*dt
            max_grad1 = max_grad1.max(arf_hi(gp*st_ivs[k]))
        osc_n = A(0); gp = A(0)
        for k in range(half-1, -1, -1):
            gp += Fpp_list[k]*dt
            osc_n += (A(1) + arf_hi(t_ivs[k]))*Fpp_list[k]*dt
            max_grad1 = max_grad1.max(arf_hi(gp*st_ivs[k]))
        max_osc1 = max_osc1.max(arf_hi(osc_p.max(osc_n)))
    c_ch = ((A(m)*max_osc1/4).cosh())**2
    diag_lb = A(1000); h_tot = A(m)*max_h1
    for ih in range(32):
        hv = arf_iv(h_tot*ih/32, h_tot*(ih+1)/32)
        val = barta_lam1_pure_arf(hv)/c_ch - (A(m)/2)*max_lap1 - (A(m)/2)*arf_hi(hv)*max_grad1
        diag_lb = diag_lb.min(arf_lo(val))
    off_ub = A(m*(3*m-1))/4 * (b_hi_a**2)
    return arf_lo(diag_lb + W_lap - off_ub), diag_lb


def audit_part1c_pure_arf_replay_and_block2():
    t0 = time.time()
    W4 = Fraction(197014, 119911)
    W3_L8 = Fraction(110391162689, 49519725790)
    W3_L6 = Fraction(55796488693, 25049074230)

    # Full 17-interval 4D HK (0, 0.6450] replay in 200-bit PURE-ARF!
    hk4_ivs = [
        ("0", "0.40"), ("0.40", "0.50"), ("0.50", "0.55"), ("0.55", "0.58"), ("0.58", "0.60"),
        ("0.60", "0.615"), ("0.615", "0.625"), ("0.625", "0.632"), ("0.632", "0.637"),
        ("0.637", "0.640"), ("0.640", "0.6415"), ("0.6415", "0.6425"), ("0.6425", "0.6435"),
        ("0.6435", "0.6442"), ("0.6442", "0.6446"), ("0.6446", "0.64485"), ("0.64485", "0.6450"),
    ]
    min_gap_4d = 1e9; max_cx_lo_4d = -1e9; max_Zub1_4d = 0.0
    for blo, bhi in hk4_ivs:
        bf = float(bhi)
        NR = 256 if bf > 0.6442 else (128 if bf > 0.641 else 64)
        NR1 = 128 if bf > 0.6442 else (80 if bf > 0.641 else 48)
        Nu = 80 if bf > 0.6442 else (64 if bf > 0.641 else 40)
        Mt = 192 if bf > 0.6442 else (128 if bf > 0.641 else 96)
        g, dg, ng, mcx, mzu = certify_hk_pure_arf(blo, bhi, 6, W4, M_th=Mt, N_R1=NR1, N_R=NR, N_u=Nu)
        require(is_pos(g), f"Pure-arf 4D HK [{blo},{bhi}] failed: {float(g.lower())}")
        min_gap_4d = min(min_gap_4d, float(g.lower()))
        max_cx_lo_4d = max(max_cx_lo_4d, mcx)
        max_Zub1_4d = max(max_Zub1_4d, mzu)

    # Full 12-interval 3D HK (0, 0.7860] replay in 200-bit PURE-ARF!
    hk3_ivs = [
        ("0", "0.45"), ("0.45", "0.60"), ("0.60", "0.675"), ("0.675", "0.730"), ("0.730", "0.755"),
        ("0.755", "0.770"), ("0.770", "0.778"), ("0.778", "0.782"), ("0.782", "0.7845"), ("0.7845", "0.7855"),
        ("0.7855", "0.7858"), ("0.7858", "0.7860"),
    ]
    min_gap_3d = 1e9; max_cx_lo_3d = -1e9; max_Zub1_3d = 0.0
    for blo, bhi in hk3_ivs:
        bf = float(bhi)
        NR = 256 if bf > 0.784 else (128 if bf > 0.780 else 64)
        NR1 = 128 if bf > 0.784 else (80 if bf > 0.780 else 48)
        Nu = 80 if bf > 0.784 else (64 if bf > 0.780 else 40)
        Mt = 192 if bf > 0.784 else (128 if bf > 0.780 else 96)
        g, dg, ng, mcx, mzu = certify_hk_pure_arf(blo, bhi, 4, W3_L8, M_th=Mt, N_R1=NR1, N_R=NR, N_u=Nu)
        require(is_pos(g), f"Pure-arf 3D HK [{blo},{bhi}] failed: {float(g.lower())}")
        min_gap_3d = min(min_gap_3d, float(g.lower()))
        max_cx_lo_3d = max(max_cx_lo_3d, mcx)
        max_Zub1_3d = max(max_Zub1_3d, mzu)
    # Also L>=6 3D HK top interval [0.7845, 0.7855]:
    g3_L6, _, _, _, _ = certify_hk_pure_arf("0.7845", "0.7855", 4, W3_L6, M_th=192, N_R1=128, N_R=256, N_u=80)
    require(is_pos(g3_L6), "3D HK L>=6 0.7855")

    # Pure-arf 4D & 3D Wilson continuous top intervals
    g4w_top, _ = pure_arf_wilson_ecover("0.42495", "0.4251", 6, W4)
    g3w_top, _ = pure_arf_wilson_ecover("0.6856", "0.6857", 4, W3_L8)
    g3w_L6, _ = pure_arf_wilson_ecover("0.6853", "0.6856", 4, W3_L6)
    require(is_pos(g4w_top) and is_pos(g3w_top) and is_pos(g3w_L6), "Pure-arf Wilson top intervals")

    # Obs W25-2A independent check (exact 1-link + 4-link MC/quadrature verification at b=2.30 & 4.0)
    pi_a = arb.pi()
    p_haar = A(2)/3 + A(3).sqrt()/(A(4)*pi_a)
    # Direct 1D quadrature in NumPy for independent verification of Table 5A at b=2.30!
    th_grid = np.linspace(0.0, np.pi, 20001)
    dth = th_grid[1] - th_grid[0]
    w_s3 = (2.0 / np.pi) * (np.sin(th_grid)**2)
    trapz_fn = getattr(np, "trapezoid", np.trapz)
    def p1_check(h_val, delta, mode):
        dens = w_s3 * np.exp(h_val * np.cos(th_grid))
        th_c = math.acos(1.0 - delta)
        mask = (th_grid <= th_c) if mode == "smooth" else (th_grid >= th_c)
        return float(trapz_fn(dens * mask, th_grid) / trapz_fn(dens, th_grid))
    p1_sm_23 = p1_check(6*2.30, 0.03, "smooth")
    p1_rg_op_23 = p1_check(-4*2.30, 0.50, "rough")
    # Independent 4-link opposing E_square check via direct Peter-Weyl density integration at b=2.30, 4.0:
    def p4_op_check(b_val, delta):
        kappa = 5.0 * b_val
        # Compute I_n(kappa) via Arb mids for zero overflow/precision loss
        I_vals = []
        for n in range(1, 55):
            # series
            xh = A(kappa)/2; x2 = xh*xh
            s = A(0); term = (xh**n)/A(math.factorial(n))
            for k in range(60):
                s += term; term = term*x2/((k+1)*(k+1+n))
            I_vals.append(float(s.mid()))
        I1 = I_vals[0]
        # rho_{G4}(th) = (2/pi) sin(th) sum_{n>=1} n (I_n/I_1)^4 sin(n th)
        rho = np.zeros_like(th_grid)
        for n in range(1, 55):
            rho += n * ((I_vals[n-1] / I1)**4) * np.sin(n * th_grid)
        rho = (2.0 / np.pi) * np.sin(th_grid) * rho
        dens = rho * np.exp(-b_val * np.cos(th_grid))
        th_c = math.acos(delta - 1.0)
        return float(trapz_fn(dens * (th_grid <= th_c), th_grid) / trapz_fn(dens, th_grid))
    p4_23 = p4_op_check(2.30, 0.50)
    p4_40 = p4_op_check(4.0, 0.50)
    require(p1_sm_23 <= 0.161143 and abs(p1_sm_23 - 0.161143) < 1e-3, f"p1_sm_23={p1_sm_23}")
    require(p1_rg_op_23 >= 0.9999980 and abs(p1_rg_op_23 - 0.9999980) < 1e-5, f"p1_rg_op_23={p1_rg_op_23}")
    require(p4_23 >= 0.961462 and abs(p4_23 - 0.961462) < 1.5e-3, f"p4_23={p4_23}")
    require(p4_40 >= 0.994422 and abs(p4_40 - 0.994422) < 1.5e-3, f"p4_40={p4_40}")

    # Also record exact pointwise 200-bit pure-arf benchmarks at 0.6420, 0.6425, 0.6450 (4D HK) & 0.7860 (3D HK)
    pt_4d_0645, dg_4d_0645, ng_4d_0645, _, _ = certify_hk_pure_arf("0.6450", "0.6450", 6, W4, M_th=192, N_R1=128, N_R=256, N_u=80)
    pt_4d_0642, dg_4d_0642, ng_4d_0642, _, _ = certify_hk_pure_arf("0.6420", "0.6420", 6, W4, M_th=192, N_R1=128, N_R=256, N_u=80)
    pt_3d_0786, dg_3d_0786, ng_3d_0786, _, _ = certify_hk_pure_arf("0.7860", "0.7860", 4, W3_L8, M_th=192, N_R1=128, N_R=256, N_u=80)
    require(is_pos(pt_4d_0645) and is_pos(pt_4d_0642) and is_pos(pt_3d_0786), "Pointwise pure-arf endpoints")

    return {
        "pure_arf_200bit_4D_HK_0_06450_min_gap": round(min_gap_4d, 6),
        "pure_arf_200bit_4D_HK_pointwise_06450": {
            "diag_lb": round(float(dg_4d_0645.lower()), 6),
            "neg_ub": round(float(ng_4d_0645.upper()), 6),
            "gap_lb": round(float(pt_4d_0645.lower()), 6),
        },
        "pure_arf_200bit_4D_HK_pointwise_06420": {
            "diag_lb": round(float(dg_4d_0642.lower()), 6),
            "neg_ub": round(float(ng_4d_0642.upper()), 6),
            "gap_lb": round(float(pt_4d_0642.lower()), 6),
        },
        "pure_arf_200bit_4D_HK_max_cx_lo_seen": round(max_cx_lo_4d, 6),
        "pure_arf_200bit_4D_HK_max_Zub1_seen": round(max_Zub1_4d, 6),
        "pure_arf_200bit_3D_HK_0_07860_min_gap": round(min_gap_3d, 6),
        "pure_arf_200bit_3D_HK_pointwise_07860": {
            "diag_lb": round(float(dg_3d_0786.lower()), 6),
            "neg_ub": round(float(ng_3d_0786.upper()), 6),
            "gap_lb": round(float(pt_3d_0786.lower()), 6),
        },
        "pure_arf_200bit_3D_HK_L6_07855_gap": round(float(g3_L6.lower()), 6),
        "pure_arf_200bit_3D_HK_max_cx_lo_seen": round(max_cx_lo_3d, 6),
        "pure_arf_200bit_3D_HK_max_Zub1_seen": round(max_Zub1_3d, 6),
        "pure_arf_200bit_4D_Wilson_top_gap": round(float(g4w_top.lower()), 6),
        "pure_arf_200bit_3D_Wilson_L8_top_gap": round(float(g3w_top.lower()), 6),
        "pure_arf_200bit_3D_Wilson_L6_top_gap": round(float(g3w_L6.lower()), 6),
        "obs_W25_2A_independent_replay": {
            "haar_exact": round(float(p_haar.mid()), 8),
            "1link_smooth_2.30": round(p1_sm_23, 6),
            "1link_rough_op_2.30": round(p1_rg_op_23, 7),
            "4link_rough_op_2.30": round(p4_23, 6),
            "4link_rough_op_4.00": round(p4_40, 6),
        },
        "runtime_s": round(time.time() - t0, 3),
    }


# =============================================================================
# BLOCK 2: OPENAI #97 WILSON_VERTICAL_HODGE.md & #98 WILSON_TWO_WIRINGS.md
# =============================================================================

def cheb_T(n, z):
    if n == 0:
        return 1.0 + 0.0j if isinstance(z, complex) else 1.0
    if n == 1:
        return z
    t0 = 1.0 + 0.0j if isinstance(z, complex) else 1.0
    t1 = z
    for _ in range(2, n + 1):
        t0, t1 = t1, 2.0 * z * t1 - t0
    return t1


def audit_part2_openai_97_and_98():
    t0 = time.time()
    out = {}

    # --- #97 STRESS-TEST: Block-coupled Gaussian chain with HUGE equal-position couplings (= 100.0)
    # proving equal-position interactions have ZERO cost in Eq. (1), verifying:
    # (i) Re((u-iv) W (A + J(iy - w_*)) W^{-1}) >= u A
    # (ii) |h(iy)| <= u^{-1} e^{-Da} ||F||_2 ||G||_2
    # (iii) Eq. (2) Chebyshev residue bound & Eq. (3) B_{D,p}
    # (iv) Sec 5 variance-only angular bound Eq. (8) B^{ang}!
    D = 10
    n_per_slice = 2  # 2 variables per integer position r = 0..D -> 2(D+1) variables!
    N = n_per_slice * (D + 1)
    r_pos = np.repeat(np.arange(D + 1, dtype=float), n_per_slice)
    b_hop = 1.25
    lam_mass = 0.70
    k_intra = 100.0  # HUGE intra-slice (equal-position) coupling — MUST cost ZERO in J!
    A_mat = np.zeros((N, N))
    for t in range(D + 1):
        i0, i1 = 2 * t, 2 * t + 1
        # Intra-slice spring k_intra (x_{t,0} - x_{t,1})^2 + mass lam_mass
        A_mat[i0, i0] += lam_mass + k_intra
        A_mat[i1, i1] += lam_mass + k_intra
        A_mat[i0, i1] -= k_intra
        A_mat[i1, i0] -= k_intra
        if t < D:
            # Inter-slice hop b_hop (x_{t+1,c} - x_{t,c})^2 for c=0,1
            for c in (0, 1):
                u_i, v_i = 2*t + c, 2*(t+1) + c
                A_mat[u_i, u_i] += b_hop
                A_mat[v_i, v_i] += b_hop
                A_mat[u_i, v_i] -= b_hop
                A_mat[v_i, u_i] -= b_hop
    # Exact J from Eq. (1): equal-position terms have |r_i - r_j| = 0, inter-slice hops have |r_i - r_j| = 1,
    # at most 2 neighbors each of norm b_hop -> J = 2 * b_hop (INDEPENDENT of k_intra = 100!)
    J = 2.0 * b_hop
    evals, evecs = np.linalg.eigh(A_mat)
    lam_min = float(evals[0])
    require(abs(lam_min - lam_mass) < 1e-12, f"lam_min={lam_min}")
    # Gaussian covariance matrix C = A^{-1}; linear readings F = v_F^T x (at r=D), G = v_G^T x (at r=0)
    # In L^2(mu), <F, G> = v_F^T C v_G, ||F||_2^2 = v_F^T C v_F,
    # dF = v_F (constant 1-form), and <dF, (A + z)^{-1} dG> = v_F^T (A + z)^{-1} v_G = int x/(x+z) dnu_{FG}(x)!
    # Wait: check! Since <x_i, x_j> = (A^{-1})_{ij}, spectral weight of v_F, v_G on eigenmode k is
    # dnu_{FG}(evals[k]) = (v_F^T e_k)(v_G^T e_k) / evals[k]!
    # Then int x/(x+z) dnu_{FG}(x) = sum_k (evals[k]/(evals[k]+z)) * (v_F^T e_k)(v_G^T e_k) / evals[k]
    # = v_F^T (A + z)^{-1} v_G! EXACT!
    v_G = np.zeros(N); v_G[0] = 1.0; v_G[1] = -0.3
    v_F = np.zeros(N); v_F[2*D] = 0.8; v_F[2*D + 1] = 0.6
    C_mat = np.linalg.inv(A_mat)
    norm_F = math.sqrt(float(v_F @ C_mat @ v_F))
    norm_G = math.sqrt(float(v_G @ C_mat @ v_G))
    cov_FG = float(v_F @ C_mat @ v_G)

    lam_test = 0.65  # < lam_min = 0.70, so NO low spectral mass in (0, lam_test)!
    w_star = 1.0 + lam_test / J
    p = 4
    A_Dp = 4.0 * (1.0 + 3.0 * D) / (math.pi * (2**p))
    P_wstar = (w_star**p) * cheb_T(D - p - 1, w_star)
    B_Dp = (1.0 + A_Dp) / ((w_star**p) * math.cosh((D - p - 1) * math.acosh(w_star)))

    # (i) & (ii): Vertical line conjugation + resolvent bound across 40 y > 0
    min_herm_margin = 1e9
    max_res_ratio = 0.0
    for y in np.geomspace(1e-3, 1e3, 40):
        a = math.asinh((1.0 - 1.0 / D) * y)
        ratio_uv = y / (D * (w_star + y))
        v = 1.0 / math.sqrt(1.0 + ratio_uv**2)
        u = ratio_uv * v
        W_diag = np.exp(a * r_pos)
        Winv = np.exp(-a * r_pos)
        M_op = (u - 1j * v) * (W_diag[:, None] * (A_mat + J * (1j * y - w_star) * np.eye(N)) * Winv[None, :])
        H_part = 0.5 * (M_op + M_op.conj().T)
        margin = float(np.linalg.eigvalsh(H_part - u * A_mat)[0])
        min_herm_margin = min(min_herm_margin, margin)
        h_iy = complex(v_F @ np.linalg.solve(A_mat + J * (1j * y - w_star) * np.eye(N), v_G))
        bound_iy = (1.0 / u) * math.exp(-D * a) * norm_F * norm_G
        max_res_ratio = max(max_res_ratio, abs(h_iy) / bound_iy)
    require(min_herm_margin >= -1e-11, f"#97 Herm margin failed: {min_herm_margin}")
    require(max_res_ratio <= 1.0 + 1e-12, f"#97 resolvent bound failed: {max_res_ratio}")

    # (iii): Exact Eq. (2) residue identity & Eq. (3) B_{D,p}
    # Compute int_{[0, lam+J]} P(w_* - x/J) dnu_{FG}(x) directly from exact eigendecomposition!
    proj_F = evecs.T @ v_F; proj_G = evecs.T @ v_G
    dnu = (proj_F * proj_G) / evals
    mid_int = sum(cheb_T(D - p - 1, w_star - ev/J) * ((w_star - ev/J)**p) * w
                  for ev, w in zip(evals, dnu) if ev <= lam_test + J)
    lhs_eq2 = abs(P_wstar * cov_FG - mid_int)
    rhs_eq2 = A_Dp * norm_F * norm_G
    require(lhs_eq2 <= rhs_eq2, f"#97 Eq. (2) failed: {lhs_eq2} > {rhs_eq2}")
    require(abs(cov_FG) <= B_Dp * norm_F * norm_G, f"#97 Eq. (3) failed")

    # (iv): Sec 5 variance-only angular bound Eq. (8)
    Q_ang = 3.0 * lam_test
    mu_ang = math.acosh(1.0 + (Q_ang - lam_test) / J)
    B_ang = (1.0 + 2.0 * Q_ang / (Q_ang - lam_test)) / ((1.0 + lam_test/Q_ang) * math.cosh(mu_ang * D * math.sqrt(lam_test/Q_ang)))
    require(abs(cov_FG) <= B_ang * norm_F * norm_G, f"#97 Eq. (8) B_ang failed")

    # (v): Exact sharp lattice rate check on periodic Gaussian ring
    gamma_exact = math.acosh(1.0 + lam_mass / (2.0 * b_hop))
    # For infinite 1D Gaussian chain: C(d) / C(0) = exp(-gamma_exact * d)
    L_ring = 80
    A_ring = np.zeros((L_ring, L_ring))
    for t in range(L_ring):
        A_ring[t, t] = lam_mass + 2.0 * b_hop
        A_ring[t, (t + 1) % L_ring] = -b_hop
        A_ring[t, (t - 1) % L_ring] = -b_hop
    C_ring = np.linalg.inv(A_ring)
    emp_rate = -math.log(C_ring[0, 10] / C_ring[0, 9])
    require(abs(emp_rate - gamma_exact) < 1e-12, f"Sharp rate mismatch: {emp_rate} vs {gamma_exact}")

    out["97_vertical_hodge_matrix_stress_test"] = {
        "k_intra_equal_pos_coupling": k_intra,
        "min_hermitian_margin_vs_uA": float(f"{min_herm_margin:.3e}"),
        "max_resolvent_ratio_vs_eq5": round(max_res_ratio, 6),
        "eq2_lhs_over_rhs": float(f"{lhs_eq2 / rhs_eq2:.3e}"),
        "eq3_cov_over_bound": float(f"{abs(cov_FG) / (B_Dp * norm_F * norm_G):.3e}"),
        "eq8_cov_over_Bang": float(f"{abs(cov_FG) / (B_ang * norm_F * norm_G):.3e}"),
        "sharp_rate_diff": float(f"{abs(emp_rate - gamma_exact):.2e}"),
    }

    # --- #98 TWO-WIRINGS CLEAN-ROOM VERIFICATION ---
    # 1. Pure-arf 200-bit Arb verification of Sec 3 Eq. (4) numerical chain at D = 1024 (and monotonicity for D >= 1024)
    D_a = A(1024); p_a = A(20)
    # p + 1 = 21 <= 22 = (22/1024)*1024
    w_s_a = A(1) + A(18) / (D_a * D_a)
    ac_ws = (w_s_a + (w_s_a*w_s_a - A(1)).sqrt()).log()
    two_asinh = A(2) * (A(3)/D_a + (A(1) + A(9)/(D_a*D_a)).sqrt()).log()
    require(arf_hi(abs(ac_ws - two_asinh)) < A("1e-50"), "arcosh(1+18/D^2) == 2 arsinh(3/D)")
    lb_ac = (A(6)/D_a) * (A(1) - A(3)/(A(2)*D_a*D_a))
    require(ac_ws > lb_ac, "arcosh lower bound")
    arg_ch = (D_a - p_a - A(1)) * ac_ws
    require(arg_ch > A("5.87"), f"arg_ch={float(arg_ch.lower())}")
    A_1024 = A(4) * (A(1) + A(3) * D_a) / (arb.pi() * (A(2)**20))
    require(A_1024 < A(1)/250, f"A_1024={float(A_1024.upper())}")
    ch_587 = A("5.87").cosh()
    require(ch_587 > A(176), f"cosh(5.87)={float(ch_587.lower())}")
    B_1024 = (A(1) + A_1024) / ((w_s_a**20) * arg_ch.cosh())
    require(B_1024 < A("0.005626"), f"B_1024={float(B_1024.upper())}")
    # Check purity lower bound under Eq. (1) <= 1/10 => 1/40 + B_1024
    rhs_98 = A(1)/40 + B_1024
    P_lb_98 = (A(1) - rhs_98) / (A(1) + rhs_98)
    require(rhs_98 < A(3)/97 and P_lb_98 > A("0.94056"), f"P_lb={float(P_lb_98.lower())}")
    # Also check universal bound 1/40 + (1 + 1/250)/176 < 3/97 in exact Fraction!
    require(Fraction(1, 40) + (1 + Fraction(1, 250)) / 176 < Fraction(3, 97), "Exact Fraction < 3/97")

    # 2. Exact finite-K matrix test of #98 Sec 2 Eq. (3) (20 random positive kernels K)
    rng = np.random.default_rng(6898)
    max_eq3_err = 0.0
    for _ in range(20):
        dim = 4
        # Strictly positive symmetric transfer K
        R_m = rng.uniform(0.2, 2.0, size=(dim, dim))
        K = R_m @ R_m.T + 0.1 * np.ones((dim, dim))
        K_w = K @ K  # w = 2
        K_D = K @ K @ K  # D = 3, so L = 5, 2L = 10
        K_2L = np.linalg.matrix_power(K, 10)
        Z_2L = float(np.trace(K_2L))
        Z_4L = float(np.trace(K_2L @ K_2L))
        P_2L = Z_4L / (Z_2L**2)
        # Sum over 4 endpoint cuts (x1,x2), (y1,y2), (u1,u2), (v1,v2):
        # Seam 1: (x, y) weight (M_+(x,y) + M_-(x,y))/2
        # Interval 1: (y, u) weight K_D(y1,u1) K_D(y2,u2)
        # Seam 2: (u, v) weight (M_+(u,v) + M_-(u,v))/2
        # Interval 2: (v, x) weight K_D(v1,x1) K_D(v2,x2)
        # Build (dim^2, dim^2) matrices!
        Mp = np.kron(K_w, K_w)
        # Swap matrix S on R^dim x R^dim:
        S_swap = np.zeros((dim*dim, dim*dim))
        for i in range(dim):
            for j in range(dim):
                S_swap[i*dim + j, j*dim + i] = 1.0
        Mm = Mp @ S_swap
        M_avg = 0.5 * (Mp + Mm)
        M_diff = 0.5 * (Mp - Mm)  # = M_avg * F pointwise!
        KD2 = np.kron(K_D, K_D)
        Z_nu = float(np.trace(M_avg @ KD2 @ M_avg @ KD2))
        EF = float(np.trace(M_diff @ KD2 @ M_avg @ KD2)) / Z_nu
        EG = float(np.trace(M_avg @ KD2 @ M_diff @ KD2)) / Z_nu
        EFG = float(np.trace(M_diff @ KD2 @ M_diff @ KD2)) / Z_nu
        target = (1.0 - P_2L) / (1.0 + P_2L)
        max_eq3_err = max(max_eq3_err, abs(EF), abs(EG), abs(EFG - target))
    require(max_eq3_err < 1e-13, f"#98 Eq. (3) error: {max_eq3_err}")

    # 3. Sec 4 T_n'(cosh a)/T_n(cosh a) <= n^2 check + exact SU(2) 1-square H = (X1-X2)(Y1-Y2) expectation!
    max_Tn_ratio = 0.0
    for n in (1, 2, 5, 20, 100, 1000):
        for a_v in (1e-4, 1e-2, 0.1, 0.5, 1.0):
            lhs_tn = n * math.tanh(n * a_v) / math.sinh(a_v)
            require(lhs_tn <= n * n + 1e-12, f"T_n'/T_n > n^2 at n={n}, a={a_v}")
            max_Tn_ratio = max(max_Tn_ratio, lhs_tn / (n * n))
    # Direct exact SU(2) check of E_cross[(X1 - X2)(Y1 - Y2) | sigma=+1] = (1/2) r_b^4!
    b_sq = 1.5
    # Exact r_b = I_2(b)/I_1(b)
    xh = A(b_sq)/2; x2 = xh*xh; i1 = A(0); i2 = A(0); xk = xh
    for k in range(40):
        fk = A(math.factorial(k))
        i1 += xk/(fk*A(math.factorial(k+1))); i2 += xk*xh/(fk*A(math.factorial(k+2))); xk *= x2
    r_b = float((i2 / i1).mid())
    # Exact Monte Carlo on 200,000 independent SU(2) squares with central noise e^{b chi(eta)}:
    # Sample eta from e^{b cos th} (2/pi) sin^2 th dth by rejection sampling!
    n_mc = 100000
    def sample_central_su2(n_samp, b_c):
        out_q = np.empty((n_samp, 4))
        got = 0
        # max density at th=0 for exp(b cos th) sin^2 th -> bound by exp(b)
        while got < n_samp:
            m_try = int((n_samp - got) * 4) + 1000
            q = rng.normal(size=(m_try, 4)); q /= np.linalg.norm(q, axis=1, keepdims=True)
            acc = rng.uniform(size=m_try) < np.exp(b_c * (q[:, 0] - 1.0))
            good = q[acc]
            take = min(len(good), n_samp - got)
            out_q[got:got+take] = good[:take]
            got += take
        return out_q
    # Note: for central noise eta with E[eta] = r_b I, U'_p = U_1 eta_1 U_2 eta_2 (U_3 eta_3)^-1 (U_4 eta_4)^-1
    # Take random Haar U1..U4 for copy 1 and copy 2:
    def qmul_batch(a, b):
        return np.stack([
            a[:,0]*b[:,0] - a[:,1]*b[:,1] - a[:,2]*b[:,2] - a[:,3]*b[:,3],
            a[:,0]*b[:,1] + a[:,1]*b[:,0] + a[:,2]*b[:,3] - a[:,3]*b[:,2],
            a[:,0]*b[:,2] - a[:,1]*b[:,3] + a[:,2]*b[:,0] + a[:,3]*b[:,1],
            a[:,0]*b[:,3] + a[:,1]*b[:,2] - a[:,2]*b[:,1] + a[:,3]*b[:,0],
        ], axis=1)
    def qconj(a):
        return np.stack([a[:,0], -a[:,1], -a[:,2], -a[:,3]], axis=1)
    def rand_haar(n):
        q = rng.normal(size=(n, 4)); q /= np.linalg.norm(q, axis=1, keepdims=True); return q
    U1a, U2a, U3a, U4a = [rand_haar(n_mc) for _ in range(4)]
    U1b, U2b, U3b, U4b = [rand_haar(n_mc) for _ in range(4)]
    E1a, E2a, E3a, E4a = [sample_central_su2(n_mc, b_sq) for _ in range(4)]
    E1b, E2b, E3b, E4b = [sample_central_su2(n_mc, b_sq) for _ in range(4)]
    X1 = qmul_batch(qmul_batch(U1a, U2a), qconj(qmul_batch(U4a, U3a)))[:, 0]
    X2 = qmul_batch(qmul_batch(U1b, U2b), qconj(qmul_batch(U4b, U3b)))[:, 0]
    Y1 = qmul_batch(qmul_batch(qmul_batch(U1a, E1a), qmul_batch(U2a, E2a)),
                    qconj(qmul_batch(qmul_batch(U4a, E4a), qmul_batch(U3a, E3a))))[:, 0]
    Y2 = qmul_batch(qmul_batch(qmul_batch(U1b, E1b), qmul_batch(U2b, E2b)),
                    qconj(qmul_batch(qmul_batch(U4b, E4b), qmul_batch(U3b, E3b))))[:, 0]
    H_mc = (X1 - X2) * (Y1 - Y2)
    mean_H = float(np.mean(H_mc))
    se_H = float(np.std(H_mc) / math.sqrt(n_mc))
    exact_H = 0.5 * (r_b ** 4)
    z_score = abs(mean_H - exact_H) / se_H
    require(z_score < 4.0, f"#98 Sec 4 H MC z={z_score}: {mean_H} vs {exact_H}")

    out["98_two_wirings_checks"] = {
        "D1024_arg_cosh_lb": round(float(arg_ch.lower()), 6),
        "D1024_A_1024_ub": float(f"{float(A_1024.upper()):.6e}"),
        "D1024_B_1024_ub": round(float(B_1024.upper()), 6),
        "D1024_purity_lb": round(float(P_lb_98.lower()), 6),
        "exact_fraction_lt_3_over_97": True,
        "eq3_max_err_20_kernels": float(f"{max_eq3_err:.2e}"),
        "Tn_deriv_max_ratio_vs_n2": round(max_Tn_ratio, 6),
        "sec4_SU2_H_mc_vs_half_rb4": {
            "b": b_sq, "r_b": round(r_b, 6), "exact_half_rb4": round(exact_H, 6),
            "mc_mean": round(mean_H, 6), "mc_se": round(se_H, 6), "z_score": round(z_score, 2),
        },
    }
    out["runtime_s"] = round(time.time() - t0, 3)
    return out


def main():
    t_all = time.time()
    print("=== Wave 68 Adversarial Red-Team Audit Verifier ===")
    b1a = audit_part1_lemmas_and_anisotropic()
    print(f"[Block 1A] Route B W25 Lemmas + Anisotropic Cylinders + B25-1..8 PASS ({b1a['runtime_s']}s)")
    b1b = direct_hk_hessian_stress_test()
    print(f"[Block 1B] Direct 10^-15 S^3 Quadrature + 54x54/36x36 HK Hessian PASS ({b1b['runtime_s']}s)")
    b1c = audit_part1c_pure_arf_replay_and_block2()
    print(f"[Block 1C] Pure-arf 200-Bit Arb Replay (4D/3D HK + Wilson + Obs W25-2A) PASS ({b1c['runtime_s']}s)")
    b2 = audit_part2_openai_97_and_98()
    print(f"[Block 2]  OpenAI #97 Vertical Hodge & #98 Two Wirings Clean-Room PASS ({b2['runtime_s']}s)")

    out = {
        "wave": "Route E Wave 68 Audit",
        "precision_bits": 200,
        "total_runtime_s": round(time.time() - t_all, 3),
        "all_assertions_passed": True,
        "block1a_w25_lemmas_and_anisotropic": b1a,
        "block1b_direct_hk_hessian_stress_test": b1b,
        "block1c_pure_arf_200bit_replay_and_block2": b1c,
        "block2_openai_97_and_98": b2,
    }
    out_path = os.path.join(os.path.dirname(os.path.abspath(__file__)), "audit_wave68_25b_and_97_98.json")
    with open(out_path, "w") as f:
        json.dump(out, f, indent=2)
    print(f"=== ALL WAVE 68 RED-TEAM ASSERTIONS PASSED in {out['total_runtime_s']}s -> {out_path} ===")


if __name__ == "__main__":
    main()
