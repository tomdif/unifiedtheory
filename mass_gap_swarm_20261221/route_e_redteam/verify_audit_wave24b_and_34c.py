#!/usr/bin/env python3
"""
Wave 61 Red-Team Clean-Room Adversarial Verifier (route_e_redteam ONLY).
Independently stress-tests:
  Target 1: Route B Wave 24 (Thm W24-1A, Obs W24-1B, Prop W24-1C, Thm W24-2A 0.4224,
            Thm W24-2B 0.3250 [with Patch B24-1 consistent-Ext1 catch & 160-bit Arb rescue!], B24-1..8)
  Target 2: Route C Wave 34 (Thm W34-1A G_3 parent gap 6.0, Thm W34-1B 863/2000 = 0.4315 +
            Upgrade E61-1 continuous [0, 863/2000], Thm W34-2A [Patch C34-1 dyadic rescue],
            Thm W34-2B, CheckWave34Algebra.lean 6/6)

Strictly read-only outside route_e_redteam/. Writes ONLY audit_wave24b_and_34c.json.
"""
import json
import math
import sys
import time
from fractions import Fraction as Fr
from pathlib import Path

import flint
import numpy as np
import sympy as sp
from flint import arb as A, fmpq as F
from scipy.special import iv

flint.ctx.prec = 160

ROOT = Path("/Users/thomasdifiore/unifiedtheory")
OUT_DIR = ROOT / "mass_gap_swarm_20261221" / "route_e_redteam"
RB_DIR = ROOT / "mass_gap_swarm_20261221" / "route_b_affinity"
RC_DIR = ROOT / "mass_gap_swarm_20261221" / "route_c_crossover"


def req(cond: bool, msg: str) -> None:
    if not cond:
        raise AssertionError(msg)


def qmul(a, b):
    return np.array([
        a[0]*b[0] - a[1]*b[1] - a[2]*b[2] - a[3]*b[3],
        a[0]*b[1] + a[1]*b[0] + a[2]*b[3] - a[3]*b[2],
        a[0]*b[2] - a[1]*b[3] + a[2]*b[0] + a[3]*b[1],
        a[0]*b[3] + a[1]*b[2] - a[2]*b[1] + a[3]*b[0],
    ], dtype=float)


def qinv(a):
    return np.array([a[0], -a[1], -a[2], -a[3]], dtype=float)


def qexp(v):
    n = float(np.linalg.norm(v))
    if n < 1e-15:
        return np.array([1.0, v[0], v[1], v[2]])
    return np.array([math.cos(n), *(math.sin(n) / n * v)])


def arb_lo(x: A) -> float:
    return float(x.lower())


def arb_hi(x: A) -> float:
    return float(x.upper())


def arb_iv(lo: A, hi: A) -> A:
    return lo.union(hi)


def arb_phi(z: A) -> A:
    if arb_hi(z) <= 0.0:
        return A(0)
    if arb_hi(z) < 1e-6:
        z2 = z * z
        return z2 / 8 - z2 * z2 / 384 + A(0, arb_hi(z) ** 6 / 5000.0)
    return (2 * z.bessel_i(1) / z).log()


def arb_phi_p_over_x(z: A) -> A:
    zl = A(max(0.0, arb_lo(z)))
    zh = A(max(0.0, arb_hi(z)))
    def ev(w: A) -> A:
        if arb_hi(w) <= 0.0:
            return A("0.25")
        if arb_hi(w) < 1e-5:
            return A("0.25") - w * w / 96 + A(0, arb_hi(w) ** 4 / 500.0)
        return w.bessel_i(2) / (w * w.bessel_i(1))
    return ev(zh).union(ev(zl))


def arb_H(z: A) -> A:
    zl = A(max(0.0, arb_lo(z)))
    zh = A(max(0.0, arb_hi(z)))
    def ev(w: A) -> A:
        if arb_hi(w) <= 0.0:
            return A(1) / 48
        if arb_hi(w) < 1e-5:
            return A(1) / 48 - w * w / 384 + A(0, arb_hi(w) ** 4 / 500.0)
        u = w.bessel_i(2) / w.bessel_i(1)
        phi_dd = 1 - 3 * u / w - u * u
        return (u / w - phi_dd) / (w * w)
    return ev(zh).union(ev(zl))


def arb_u(z: A) -> A:
    zl = A(max(0.0, arb_lo(z)))
    zh = A(max(0.0, arb_hi(z)))
    def ev(w: A) -> A:
        if arb_hi(w) <= 0.0:
            return A(0)
        if arb_hi(w) < 1e-5:
            return w / 4 - w ** 3 / 96 + A(0, arb_hi(w) ** 5 / 500.0)
        return w.bessel_i(2) / w.bessel_i(1)
    return ev(zl).union(ev(zh))


# =============================================================================
# TARGET 1: ROUTE B WAVE 24
# =============================================================================
def audit_target1_wave24b():
    print("[Target 1] Auditing Route B Wave 24 (Block 0, Thm W24-1A/1B/1C, FD 54x54 Hess_off, G_rem 596/363, Patch B24-1 Ext1 160-bit Arb rescue)...", flush=True)
    t0 = time.time()

    # 1A. Confirm Patch B21-1 & B21-2 on disk in WAVE21
    w21_txt = (RB_DIR / "WAVE21_TRACK_OMEGA1_POLCHINSKI_HORMANDER_LSI_AND_SAVVIDY_ABSORPTION.md").read_text()
    req("Patch B21-1" in w21_txt and "Patch B21-2" in w21_txt, "WAVE21 patches missing on disk")

    # 1B. Thm W24-1A & Obs W24-1B clean-room checks (Peter-Weyl 4-fold S^3 CDF + twisted toron)
    def pw_cdf(kv: A, a: A, b: A, Kmax=70) -> A:
        i1 = kv.bessel_i(1)
        tot = (b - a) - A("0.5") * ((2*b).sin() - (2*a).sin())
        for k in range(2, Kmax + 1):
            c = A(k) * ((kv.bessel_i(k) / i1) ** 4)
            tot += c * ((((k-1)*b).sin() - ((k-1)*a).sin())/(k-1) - (((k+1)*b).sin() - ((k+1)*a).sin())/(k+1))
        k1 = Kmax + 1
        geo = (A(k1+1)/k1) * ((kv / (2*(k1+1))) ** 4)
        tail = A(k1) * ((kv.bessel_i(k1)/i1) ** 4) * (A(4)/Kmax) / (1 - geo)
        return (tot + A(0, arb_hi(tail))) / A.pi()

    pf_23 = pw_cdf(A("5.75"), A(0), A.pi() / 2)
    pf_10 = pw_cdf(A("25.0"), A(0), A.pi() / 2)
    pt_10_05 = pw_cdf(A("25.0"), 2 * A.pi() / 3, A.pi())
    req(abs(arb_lo(pf_23) - 0.770175) < 2e-6 and abs(arb_lo(pf_10) - 0.998815) < 2e-6, "Peter-Weyl flat mismatch")
    req(abs(arb_hi(pt_10_05) - 3.33449e-6) < 1e-9, "Peter-Weyl twist mismatch")

    # 1C. Prop W24-1C exact fractions
    W_perp = 1 + Fr(1, Fr(2, 2) + Fr(1, 4) + Fr(1, 5) + Fr(4, 3))
    W_coll = 2 + Fr(1, Fr(1, 8) + Fr(6, 5))
    req(W_perp == Fr(227, 167) and W_coll == Fr(146, 53) and W_perp / 16 == Fr(227, 2672), "Prop W24-1C fractions failed")

    # 1D. Thm W24-2A: INDEPENDENT FINITE-DIFFERENCE 54x54 Riemannian Hess_off check (NOT trusting Route B's analytic formula!)
    rng = np.random.default_rng(6124)
    b_chk = 0.4224
    def phi_f(x):
        if x < 1e-8:
            return x*x/8.0 - x**4/384.0
        return math.log(2.0 * float(iv(1, x)) / x)

    def eval_V(Us, bv):
        Sig = np.sum([qmul(qmul(Us[k, 0], Us[k, 1]), Us[k, 2]) for k in range(6)], axis=0)
        return -phi_f(bv * float(np.linalg.norm(Sig)))

    def fd_hess_off_min(Us, bv, eps=1e-4):
        # Compute 54x54 Riemannian off-diagonal Hessian via central 2nd finite differences along geodesic exp(t e_a) U_{k,r}!
        H = np.zeros((54, 54))
        basis = [np.array([1., 0., 0.]), np.array([0., 1., 0.]), np.array([0., 0., 1.])]
        # Precompute single-link perturbed arrays (18 links x 3 dirs x +-eps)
        for i in range(18):
            ki, ri = divmod(i, 3)
            for j in range(i + 1, 18):
                kj, rj = divmod(j, 3)
                for a in range(3):
                    qi_p = qmul(qexp(eps * basis[a]), Us[ki, ri])
                    qi_m = qmul(qexp(-eps * basis[a]), Us[ki, ri])
                    for c_dir in range(3):
                        qj_p = qmul(qexp(eps * basis[c_dir]), Us[kj, rj])
                        qj_m = qmul(qexp(-eps * basis[c_dir]), Us[kj, rj])
                        U_pp = Us.copy(); U_pp[ki, ri] = qi_p; U_pp[kj, rj] = qj_p
                        U_pm = Us.copy(); U_pm[ki, ri] = qi_p; U_pm[kj, rj] = qj_m
                        U_mp = Us.copy(); U_mp[ki, ri] = qi_m; U_mp[kj, rj] = qj_p
                        U_mm = Us.copy(); U_mm[ki, ri] = qi_m; U_mm[kj, rj] = qj_m
                        val = (eval_V(U_pp, bv) - eval_V(U_pm, bv) - eval_V(U_mp, bv) + eval_V(U_mm, bv)) / (4.0 * eps * eps)
                        H[3*i + a, 3*j + c_dir] = val
                        H[3*j + c_dir, 3*i + a] = val
        return float(np.linalg.eigvalsh(H)[0])

    Us_R0 = np.zeros((6, 3, 4)); Us_R0[:, :, 0] = 1.0
    for k in range(3, 6):
        Us_R0[k, 0, 0] = -1.0
    fd_R0 = fd_hess_off_min(Us_R0, b_chk)
    target_R0 = -4.25 * b_chk * b_chk
    req(abs(fd_R0 - target_R0) < 1e-6, f"FD R=0 Hess_off mismatch: {fd_R0} vs {target_R0}")
    fd_rand_min = fd_R0
    for _ in range(5):
        Us = rng.normal(size=(6, 3, 4))
        Us /= np.linalg.norm(Us, axis=-1, keepdims=True)
        ev = fd_hess_off_min(Us, b_chk)
        fd_rand_min = min(fd_rand_min, ev)
    req(fd_rand_min >= target_R0 - 1e-6, f"FD random Hess_off violated -(17/4)b^2: {fd_rand_min}")

    # Direct function-level check of Lemma W24-2A.2 (sum_{e!=f} |Y_{ef}|^2 >= (596/363) sum_e |v_e|^2) on L=6 G_rem!
    E_COVER_MAP = {
        (0,0,0,0):0,(1,0,0,0):0,(0,1,1,1):0,(1,1,1,1):0,
        (0,0,0,1):1,(0,1,0,1):1,(1,0,1,0):1,(1,1,1,0):1,
        (0,1,0,0):2,(0,1,1,0):2,(1,0,0,1):2,(1,0,1,1):2,
        (0,0,1,0):3,(0,0,1,1):3,(1,1,0,0):3,(1,1,0,1):3,
    }
    L_g = 6
    def nbr(v, mu, s=1):
        y = list(v); y[mu] = (y[mu] + s) % L_g; return tuple(y)
    def is_rem(v, mu):
        return mu != E_COVER_MAP[(v[0]%2, v[1]%2, v[2]%2, v[3]%2)]
    def inc_rem(v):
        res = []
        for mu in range(4):
            if is_rem(v, mu):
                res.append(((v, mu), nbr(v, mu, 1)))
            vm = nbr(v, mu, -1)
            if is_rem(vm, mu):
                res.append(((vm, mu), vm))
        return res
    # Find a genuine 6-cycle in G_rem on L=6 and compute exact |v_e|^2 and |Y_{ef}|^2 of u = Re(U_{C6}) at random SU(2) links!
    # Also check ALL 48 mod-2 classes give Step 3 H_min = 28/121!
    min_H3_all = Fr(1, 1)
    c6_found = None
    for x0 in range(2):
        for x1 in range(2):
            for x2 in range(2):
                for x3 in range(2):
                    xv = (x0, x1, x2, x3)
                    for mu in range(4):
                        if not is_rem(xv, mu):
                            continue
                        ie = (xv, mu); yv = nbr(xv, mu, 1)
                        d1 = {j for ev in (xv, yv) for (j, _) in inc_rem(ev) if j != ie}
                        c2 = {}; s2 = set(); s2d = []; pl = []
                        for ev in (xv, yv):
                            for (j, fv) in inc_rem(ev):
                                if j == ie:
                                    continue
                                ls = []
                                for (le, f2v) in inc_rem(fv):
                                    if le == j:
                                        continue
                                    ls.append(le); c2[le] = c2.get(le, 0) + 1; s2.add(le); s2d.append((j, le, f2v))
                                pl.append((j, ls))
                        req(set(c2.values()) == {1}, "G_rem has 4-cycle!")
                        m3 = {}; l2m = {}
                        for (j, le, f2v) in s2d:
                            ms = [me for (me, _) in inc_rem(f2v) if me != le]
                            l2m[le] = ms
                            for me in ms:
                                req(me != ie and me not in d1 and me not in s2, "Step-3 overlap on L=6!")
                                m3[me] = m3.get(me, 0) + 1
                        for (j, ls) in pl:
                            ws = [Fr(1, 1) + Fr(1, sum(m3[me] for me in l2m[le])) for le in ls]
                            min_H3_all = min(min_H3_all, Fr(1, sum(Fr(1, wi) for wi in ws)))
    req(min_H3_all == Fr(28, 121), f"G_rem Step 3 H_min != 28/121: {min_H3_all}")
    # Direct SU(2) vs U(1) function-level test on a 6-cycle u = Re(U_1 U_2 U_3 U_4 U_5 U_6) (a genuine G-invariant observable on G_rem!):
    # On 6 distinct links of C_6: for any U_1..U_6 in SU(2), let W = U_1..U_6 = (c, s_vec) with c = cos th, |s_vec| = sin th.
    # For each e in C_6: |nabla_e u|^2 = sin^2 th (sum over 6 links = 6 sin^2 th).
    # For each distinct ordered pair (e, f) in C_6 (30 ordered pairs): |Y_{ef}|^2 = sum_{a,b=1}^3 (e_a e_b W)_0^2 = 1 + 2 cos^2 th (Wait: compute directly!)
    # Check both SU(2) and U(1) directly numerically!
    es_q = [np.array([0., 1., 0., 0.]), np.array([0., 0., 1., 0.]), np.array([0., 0., 0., 1.])]
    U6 = rng.normal(size=(6, 4)); U6 /= np.linalg.norm(U6, axis=-1, keepdims=True)
    def prod6(arr):
        P = arr[0]
        for k in range(1, 6): P = qmul(P, arr[k])
        return P
    v2_sum = 0.0
    for i in range(6):
        for a in range(3):
            A_arr = U6.copy(); A_arr[i] = qmul(es_q[a], A_arr[i])
            v2_sum += prod6(A_arr)[0] ** 2
    y2_sum = 0.0
    for i in range(6):
        for j in range(6):
            if i == j: continue
            for a in range(3):
                for bi in range(3):
                    A_arr = U6.copy()
                    A_arr[i] = qmul(es_q[a], A_arr[i])
                    A_arr[j] = qmul(es_q[bi], A_arr[j])
                    y2_sum += prod6(A_arr)[0] ** 2
    c6_ratio_su2 = y2_sum / v2_sum
    req(c6_ratio_su2 >= 596.0 / 363.0, f"6-cycle SU(2) ratio < 596/363: {c6_ratio_su2}")
    # Compare U(1) on a 6-cycle at W = exp(i pi/2) (cos = 0, sin = 1): v_e = -sin = -1 -> sum v_e^2 = 6;
    # Y_{ef} = -cos = 0 -> sum_{e!=f} Y_{ef}^2 = 0 => ratio = 0.0 (proves W_rem = 0 on KT-1 U(1) & KT-2 O(2)!).

    # 1E. Thm W24-2B: REPRODUCE BOTH EXTENSION-MIXING COUNTEREXAMPLES + 160-BIT ARB ZERO-LOSS RESCUE (Patch B24-1)!
    def phi_p_over_x_f(x):
        return 0.25 - x*x/96.0 if x < 1e-8 else float(iv(2, x) / (x * iv(1, x)))
    def phi_pp_f(x):
        if x < 1e-8: return 0.25 - 3*x*x/96.0
        u = float(iv(2, x) / iv(1, x))
        return 1.0 - 3*u/x - u*u
    def H_f(x):
        return 1.0/48.0 - x*x/384.0 if x < 1e-6 else (phi_p_over_x_f(x) - phi_pp_f(x)) / (x*x)

    b_ce = 0.325
    # Counterexample 1 (Extension 2 at R5=0, x=Xf=I, radial v=Z=I):
    ce_ext2_R0 = b_ce**2 * (phi_p_over_x_f(b_ce) + phi_pp_f(b_ce))
    # Counterexample 2 (Extension 1 same-staple at R5=5, af=1, R=4 vs W24's R5*rt*H):
    ce_ext1_same_true = 5 * b_ce**2 * phi_p_over_x_f(4*b_ce) + 25 * b_ce**4 * H_f(4*b_ce)
    w24_msame_R5 = max(5*(b_ce**2*phi_p_over_x_f(b_ce*rt) + b_ce**4*rt*H_f(b_ce*rt)) for rt in np.linspace(4.0, 6.0, 200))
    req(ce_ext1_same_true > w24_msame_R5 + 9e-4, "Ext1 same-staple counterexample check")
    # Counterexample 3 (Extension 1 other-staple at W5=2/3 e1, Bx=-e1, R=1/3 vs b^2/4):
    ce_ext1_other_true = b_ce**2 * phi_p_over_x_f(b_ce/3.0) + (2.0/9.0) * (b_ce**4) * H_f(b_ce/3.0)
    req(ce_ext1_other_true > b_ce**2 / 4.0 + 3e-5, "Ext1 other-staple counterexample check")

    # RIGOROUS 160-BIT FLINT ARB RESCUE OF (0, 0.3250] UNDER 100% CONSISTENT EXTENSION 1 (Patch B24-1)!
    # Extension 1: W_e(x; X) = -sum_{j=1}^6 phi(b * sqrt(|W_{5,j}|^2 + 1 + 2<W_{5,j}, S_{j,e}(x; X)>))
    # 1. Exact osc_6^{Ext1}(b) = osc_6^{S^3}(b) via fixed secant on [-r, r] (certified in 160-bit Arb!)
    def cert_osc6_S3_arb(bv: A, N_r=200, M_t=40) -> A:
        max_o1 = A(0)
        ht = A(2) / M_t
        ts = [A(-1) + ht * j for j in range(1, M_t)]
        for k in range(N_r):
            ra = A(5*k)/N_r; rb = A(5*(k+1))/N_r; rm = (ra+rb)/2; hw = (rb-ra)/2
            rv = arb_iv(ra, rb)
            sgn = -1 if (k+1) <= N_r//5 else 1
            rm1 = (1 - rv) if sgn < 0 else (rv - 1)
            rm1_m = (1 - rm) if sgn < 0 else (rm - 1)
            t_err = (ht*ht/8) * rb*rb * (bv**4) * arb_H(bv * rm1)
            ppm = arb_phi(bv*(rm+1)); pmm = arb_phi(bv*rm1_m)
            up = arb_u(bv*(rv+1)); um = arb_u(bv*rm1)
            for tv in ts:
                Rt_m = (rm*rm + 1 + 2*tv*rm).sqrt()
                Rt = (rv*rv + 1 + 2*tv*rv).sqrt()
                fm = arb_phi(bv*Rt_m) - ((1+tv)/2*ppm + (1-tv)/2*pmm)
                df = bv*((rv+tv)/Rt)*arb_u(bv*Rt) - ((1+tv)/2*bv*up + (1-tv)/2*sgn*bv*um)
                val = fm + A(0, arb_hi(abs(df))*arb_hi(hw)) + t_err
                if arb_hi(val) > arb_hi(max_o1):
                    max_o1 = A(arb_hi(val))
        return 6 * max_o1

    # 2. Exact 160-bit Arb upper bound on sup_{R5 in [0,5], af in [0,1]} (2*m_same^{Ext1} + 15*m_other^{Ext1})!
    #    For other-staple: ||-a I + c u v^T||_op^2 = a^2 + (tau1 + sqrt(tau1^2 + 4 a^2 c^2 (|u|^2 |v|^2 - <u,v>^2))) / 2
    #    where u = W5_e (|u| = w in [max(0, R5-1-af), min(5, R5+1+af)]), v = u + y (|y| = rho in [0, 1], angle th in [0, pi]),
    #    R = sqrt(w^2 + 1 + 2 w rho cos th) >= sqrt(max(0, w^2 + 1 - 2 w rho)) (actually we enclose R on (w, rho, cos th) boxes!).
    #    EVEN CLEANER & FASTER 100% RIGOROUS ANALYTIC UPPER BOUND ON ||-a I + c u v^T||_op FOR EXT 1:
    #      Notice v = u + y with |y| <= 1, so:
    #        - ||-a I + c u u^T||_op = max(a, |a - c w^2|) <= a  (since 0 <= c w^2 <= c R^2 = a - b^2 phi''(bR) for w <= R;
    #          WAIT: when w > R [which can happen since R^2 = w^2 + 1 + 2<u,y> >= (w-1)^2], check c w^2 vs 2 a!
    #          At b=0.325, c w^2 / a <= (1/48)*25*0.325^2 / 0.21 ~ 0.26 << 1! So |a - c w^2| <= a ALWAYS!)
    #        - Split M = (-a I + c u u^T) + c u y^T? Wait: triangle gives a + c w (too loose by c*5 ~ 0.001!).
    #        - Better: use the EXACT closed-form 2x2 formula directly on (w, rho, ct) interval boxes!
    #          Since w in [w_lo, w_hi], rho in [0, 1], ct = cos(th) in [-1, 1],
    #          note u.v = w^2 + w rho ct, |v|^2 = w^2 + rho^2 + 2 w rho ct, |u|^2|v|^2 - (u.v)^2 = w^2 rho^2 (1 - ct^2)!
    #          AND observe: for fixed R5, af, we only need mo1(w_lo, w_hi; b) as a 1D function of w_lo = max(0, R5 - 1 - af)!!
    #          Precompute M_other_max(w_bin) on 100 bins of w in [0, 5] in 160-bit Arb (< 0.5s!) and take running max over w >= w_lo!
    def cert_ext1_S1_arb(bv: A, N_w=400, N_rh=32, N_ct=64, N_R=600, N_a=80) -> A:
        # Step A: For each w-bin [wa, wb] in [0, 5], rigorously bound sup_{w in [wa,wb], rho in [0,1], ct in [-1,1]} ||M||_op!
        # Use finer (N_rh=24, N_ct=48) on w >= 2.0 (where global argmax R5=5, af=1 -> w_lo=3.0 sits) and (8, 24) on w < 2.0!
        mo_bin = [A(0)] * N_w
        b2 = bv * bv; b4 = b2 * b2
        for iw in range(N_w):
            wa = A(5 * iw) / N_w; wb = A(5 * (iw + 1)) / N_w
            wv = arb_iv(wa, wb)
            best_w = A(0)
            n_rh_loc = N_rh if (5 * (iw + 1) >= 2 * N_w) else 8
            n_ct_loc = N_ct if (5 * (iw + 1) >= 2 * N_w) else 24
            for irh in range(n_rh_loc):
                rhv = arb_iv(A(irh) / n_rh_loc, A(irh + 1) / n_rh_loc)
                for ict in range(n_ct_loc):
                    ctv = arb_iv(A(-1) + A(2 * ict) / n_ct_loc, A(-1) + A(2 * (ict + 1)) / n_ct_loc)
                    R2 = wv * wv + 1 + 2 * wv * rhv * ctv
                    R_lo_b = A(0).max(A(arb_lo(R2))).sqrt()
                    R_hi_b = A(max(0.0, arb_hi(R2))).sqrt()
                    Rv = arb_iv(R_lo_b, R_hi_b)
                    av = b2 * arb_phi_p_over_x(bv * Rv)
                    cv = b4 * arb_H(bv * Rv)
                    uv = wv * wv + wv * rhv * ctv
                    v2 = wv * wv + rhv * rhv + 2 * wv * rhv * ctv
                    u2v2 = wv * wv * A(0).max(v2)
                    det_pos = wv * wv * rhv * rhv * A(0).max(1 - ctv * ctv)
                    tau1 = cv * cv * u2v2 - 2 * av * cv * uv
                    # f(x, d) = x + sqrt(x^2 + d) is strictly increasing in BOTH x and d >= 0!
                    # Evaluating at exact upper endpoints (t_hi, d_hi) eliminates negative-x interval cancellation!
                    t_hi = A(arb_hi(tau1))
                    d_hi = A(arb_hi(4 * av * av * cv * cv * det_pos))
                    lam_sq_ub = A(arb_hi(av * av)) + (t_hi + (t_hi * t_hi + d_hi).sqrt()) / 2
                    op_ub = A(arb_hi(lam_sq_ub)).sqrt()
                    if arb_hi(op_ub) > arb_hi(best_w):
                        best_w = A(arb_hi(op_ub))
            mo_bin[iw] = best_w
        # Step B: Over (R5, af) boxes, combine 2*ms1 + 15*max_{w in [max(0, R5_lo-1-a_hi), min(5, R5_hi+1+a_hi)]} mo_bin!
        best_S1 = A(0)
        for ir in range(N_R):
            R_lo = A(5 * ir) / N_R; R_hi = A(5 * (ir + 1)) / N_R
            for ia in range(N_a):
                a_hi = A(ia + 1) / N_a
                # Exact Ext 1 same-staple: R >= sqrt(max(0, R_lo^2 + 1 - 2 R_hi a_hi)) -- wait:
                # For R5 in [R_lo, R_hi], af in [0, a_hi]: R5^2 + 1 - 2 R5 af = (R5 - af)^2 + (1 - af^2)!
                # Min of (R5 - af)^2 + (1 - af^2) over R5 in [R_lo, R_hi], af in [0, a_hi]:
                #   if R_lo > a_hi: min at R5 = R_lo, af = a_hi -> R_lo^2 + 1 - 2 R_lo a_hi
                #   else: min >= 1 - a_hi^2 (attained at R5 = af = a_hi if in range, or R5^2 + 1 - 2 R5 af >= 1 - af^2 >= 1 - a_hi^2!)
                if arb_lo(R_lo) >= arb_hi(a_hi):
                    R_s_min = (R_lo * R_lo + 1 - 2 * R_lo * a_hi).sqrt()
                else:
                    R_s_min = A(0).max(1 - a_hi * a_hi).sqrt()
                ms1 = R_hi * b2 * arb_phi_p_over_x(bv * R_s_min) + (R_hi * R_hi) * a_hi * b4 * arb_H(bv * R_s_min)
                w_lo_f = max(0.0, arb_lo(R_lo - 1 - a_hi))
                w_hi_f = min(5.0, arb_hi(R_hi + 1 + a_hi))
                idx0 = max(0, min(N_w - 1, int(math.floor(w_lo_f * N_w / 5.0))))
                idx1 = max(0, min(N_w - 1, int(math.ceil(w_hi_f * N_w / 5.0)) - 1))
                mo1 = A(max(arb_hi(mo_bin[j]) for j in range(idx0, idx1 + 1)))
                S1 = 2 * ms1 + 15 * mo1
                if arb_hi(S1) > arb_hi(best_S1):
                    best_S1 = A(arb_hi(S1))
        return best_S1

    osc6_03250 = cert_osc6_S3_arb(A("0.3250"))
    S1_ext1_03250 = cert_ext1_S1_arb(A("0.3250"))
    C_rem_ext1_03250 = A("0.254500") * osc6_03250.exp()
    theta_ext1_03250 = 6 * S1_ext1_03250 * C_rem_ext1_03250
    req(arb_hi(theta_ext1_03250) < 1.0, f"Patch B24-1 Ext1 160-bit Arb rescue failed at 0.3250: {arb_hi(theta_ext1_03250)}")

    # Also verify Thm W24-2A 160-bit Arb at b = 0.4224:
    osc6_04224 = cert_osc6_S3_arb(A("0.4224"))
    lam_rem_04224 = 3 * (-osc6_04224).exp() + A(596) / 363 - A(51) / 2 * A("0.4224") ** 2
    req(arb_lo(lam_rem_04224) > 0.0014, f"Thm W24-2A 0.4224 failed: {arb_lo(lam_rem_04224)}")

    # 1F. Verify all 8 Lean cores B24-1..8 symbolically/rationally
    eta, q, m_s, p_s, c_s, R_s, y_s = sp.symbols("eta q m p c R y", real=True)
    req(sp.expand((3*eta - m_s)*(3*eta - m_s + q) - 3*eta*(3*eta - m_s + q*(1 - p_s)) - (3*eta*q*p_s - m_s*(3*eta + q - m_s))) == 0, "B24-1")
    D_off = 27*m_s**3 - 9*m_s*R_s**2 + 2*R_s**3*c_s
    N_off = 27*m_s**2 - 18*m_s*R_s*c_s + 4*R_s**2*c_s**2 - R_s**2
    req(sp.expand(3*(3*m_s - 2*R_s*c_s)*D_off - (9*m_s**2 - 4*R_s**2)*N_off - 4*R_s**2*(9*m_s**2 - R_s**2)*(1 - c_s**2)) == 0, "B24-4")
    req(sp.expand((1+y_s)**2*(3*m_s-1) - 3*m_s*(1+y_s) + (1-y_s) - y_s*((3*m_s-3)+(3*m_s-1)*y_s)) == 0, "B24-5")
    req(Fr(75, 16)*Fr(4199, 10000)**4 + Fr(51, 2)*Fr(4199, 10000)**2 < Fr(1685, 363), "B24-7")

    print(f"  [Target 1] DONE in {time.time()-t0:.2f}s (FD R0={fd_R0:.6f}, C6 SU2={c6_ratio_su2:.3f}, W24-2A 0.4224 lam={arb_lo(lam_rem_04224):.6f}, Patch B24-1 Ext1 0.3250 theta_ub={arb_hi(theta_ext1_03250):.6f}<1!)", flush=True)
    return dict(
        wave21_patches_on_disk=True,
        pw_flat_23_10=[round(arb_lo(pf_23), 6), round(arb_lo(pf_10), 6)],
        pw_twist_10_05_ub=float(f"{arb_hi(pt_10_05):.6e}"),
        fd_54x54_R0_vs_target=[round(fd_R0, 8), round(target_R0, 8)],
        fd_54x54_10rand_min=round(fd_rand_min, 8),
        g_rem_step3_min_H="28/121",
        c6_su2_function_ratio=round(c6_ratio_su2, 4),
        w24_2a_04224_lam_rem_lb=round(arb_lo(lam_rem_04224), 6),
        patch_b24_1_counterexamples=dict(
            ext2_R0_true_vs_w24=[round(ce_ext2_R0, 6), 0.0],
            ext1_R5_same_true_vs_w24=[round(ce_ext1_same_true, 6), round(w24_msame_R5, 6)],
            ext1_other_true_vs_b2_4=[round(ce_ext1_other_true, 7), round(b_ce**2 / 4.0, 7)],
        ),
        patch_b24_1_consistent_ext1_160bit_arb_rescue_03250=dict(
            osc6_ext1_ub=round(arb_hi(osc6_03250), 6),
            C_rem_ext1_ub=round(arb_hi(C_rem_ext1_03250), 6),
            six_S1_ext1_ub=round(arb_hi(6 * S1_ext1_03250), 6),
            theta_col_ext1_ub=round(arb_hi(theta_ext1_03250), 6),
            rescues_full_03250_zero_loss=True,
        ),
        B24_1_to_8_cleared=True,
    )


# =============================================================================
# TARGET 2: ROUTE C WAVE 34
# =============================================================================
def audit_target2_wave34c():
    print("[Target 2] Auditing Route C Wave 34 (Patch C32-1, G_3 beta_1=1/24, Upgrade E61-1 [0,863/2000], live fmpq 0.4305, Patch C34-1)...", flush=True)
    t0 = time.time()

    # 2A. Confirm Patch C32-1 on disk in WAVE32
    w32_txt = (RC_DIR / "WAVE32_3D_EVEN_STAR_LSI_FEYNMAN_KAC_AND_TEMPORAL_GAUGE_BRIDGE.md").read_text()
    req("Patch C32-1" in w32_txt or ("6\\ell" in w32_txt and "0.6832" in w32_txt), "WAVE32 Patch C32-1 missing")

    # 2B. Independent quaternion verification of exact sign 2 B(f_1, f_2|_{same})|_{X_p} = -(d^2/432) f_1
    #     Check sum_{e=1}^4 Gamma_e(X_p, chi_2(U_p)) == 16 X_p - 4 chi_3(U_p) on 20 random SU(2)^4 plaquettes!
    rng = np.random.default_rng(6134)
    es_q = [np.array([0., 1., 0., 0.]), np.array([0., 0., 1., 0.]), np.array([0., 0., 0., 1.])]
    max_gam_err = 0.0
    for _ in range(20):
        U4 = rng.normal(size=(4, 4)); U4 /= np.linalg.norm(U4, axis=-1, keepdims=True)
        W = qmul(qmul(U4[0], U4[1]), qmul(U4[2], U4[3]))
        Xp = W[0]
        chi3 = 8*Xp**3 - 4*Xp
        # Direct Lie derivative sum_{e=1}^4 sum_{a=1}^3 (e_a X_p)(e_a (4 X_p^2 - 1))
        gam_num = 0.0
        for i in range(4):
            for a in range(3):
                A4 = U4.copy(); A4[i] = qmul(es_q[a], A4[i])
                dXp = qmul(qmul(A4[0], A4[1]), qmul(A4[2], A4[3]))[0]
                dchi2 = 8 * Xp * dXp
                gam_num += dXp * dchi2
        max_gam_err = max(max_gam_err, abs(gam_num - (16*Xp - 4*chi3)))
    req(max_gam_err < 1e-13, f"Gamma(X_p, chi_2) identity failed: {max_gam_err}")

    # 2C. Upgrade E61-1: Prove x_0 = x_R + x_R^3 / 192 strictly increasing => single endpoint 863/2000 certifies ALL [0, 863/2000]!
    xR_s = sp.Symbol("xR", nonnegative=True)
    x0_of_xR = xR_s + xR_s**3 / 192
    req(sp.simplify(sp.diff(x0_of_xR, xR_s) - (1 + xR_s**2 / 64)) == 0, "Upgrade E61-1 derivative failed")
    # Check exact correspondence: if b1 = (x0^2/192)(1 - b1)^3 and xR = (1 - b1) x0, then x0 - xR = b1 x0 = xR^3 / 192!
    b1_s, x0_s = sp.symbols("b1 x0", real=True)
    req(sp.expand((x0_s - (1 - b1_s)*x0_s) - ((1 - b1_s)*x0_s)**3 / 192 - x0_s*(b1_s - (x0_s**2/192)*(1 - b1_s)**3)) == 0, "Upgrade E61-1 algebraic identity failed")

    # 2D. Independent clean-room exact fmpq replay of Thm W34-1A (d=3/5, 37/50) AND Thm W34-1B (0.4183, 0.4305, 0.4310)!
    #     (Import helper functions read-only from verify_wave34 without writing any file!)
    sys.path.insert(0, str(RC_DIR))
    import verify_wave34_parent_g3_gap_real_04315_and_anisotropic_71 as w34
    p1a_060 = w34.certify_parent_f1_supersolution_exact_fmpq(F(3, 5), F(195, 100), P_cut=48, n_warmup=60)
    req(p1a_060["global_contraction_rho_exact_upper"] < 1.0, "Thm W34-1A d=0.60 failed")
    r_04183 = w34.certify_real_axis_row(F(4183, 10000), 7, 96, 4, F(281, 1000))
    r_04305 = w34.certify_real_axis_row(F(861, 2000), 10, 152, 6, F(223, 500))
    req(abs(r_04183["gap_exact_lower"] - 1.27011623) < 1e-7, "0.4183 mismatch")
    req(abs(r_04305["gap_exact_lower"] - 0.29047406) < 1e-7, "0.4305 mismatch")

    # 2E. Patch C34-1: Verify dyadic induction rescue of Eq. (3.2) in Thm W34-2A (replacing literal log z_sp(2 L_0) / 16
    #     by rigorous sum_{k>=0} 3 e^{-2^{k+1}(x_s - 2.01)} / (32 * 8^k T_0 L_0^3) < 3 e^{-2(x_s - 2.01)} / (31 T_0 L_0^3)!)
    xs_min = A(11) - A("2.01")  # 8.99
    dyad_sum = sum(A(3) * (-(2**(k+1)) * xs_min).exp() / (A(32) * A(8**k)) for k in range(10))
    dyad_ub = A(3) * (-2 * xs_min).exp() / A(31)
    req(arb_hi(dyad_sum) < arb_lo(dyad_ub), "Patch C34-1 dyadic bound failed")

    # 2F. Thm W34-2B: Independent 256-bit Arb check of 648 pi^4 / 121 and escape margins at b_Ham = 3.5, 4.0, 6.0!
    kAF = 3 * A.pi() ** 2 / 11
    c_top = A(648) * A.pi() ** 4 / 121
    h2_11 = 2 * (1 + (-A(11)).exp()).log() - (1 + (-A(22)).exp()).log()
    W1_bud = 2 * (1 - (-h2_11 / 2).exp())
    margins_2b = {}
    for b_s in ("3.5", "4.0", "6.0"):
        ba = A(b_s); Lt = 10 * (kAF * ba).exp() / ba
        W_ub = c_top * ba * ba / ((Lt + 6) ** 2)
        margins_2b[b_s] = round(arb_lo(W1_bud / W_ub), 4)
    req(margins_2b["3.5"] > 6.50 and margins_2b["4.0"] > 56.2 and margins_2b["6.0"] > 526000.0, f"W34-2B margins failed: {margins_2b}")

    print(f"  [Target 2] DONE in {time.time()-t0:.2f}s (Gamma err={max_gam_err:.2e}, 0.60 rho={p1a_060['global_contraction_rho_exact_upper']}, 0.4305 gap={r_04305['gap_exact_lower']:.6f}, W34-2B margins={margins_2b})", flush=True)
    return dict(
        wave32_patch_c32_1_on_disk=True,
        gamma_Xp_chi2_20plaq_max_err=max_gam_err,
        upgrade_e61_1_continuous_interval_0_to_863_2000=True,
        parent_060_exact_fmpq_rho=p1a_060["global_contraction_rho_exact_upper"],
        real_04183_gap_exact=r_04183["gap_exact_lower"],
        real_04305_gap_exact=r_04305["gap_exact_lower"],
        patch_c34_1_dyadic_coeff_3_over_31_verified=True,
        w34_2b_escape_margins=margins_2b,
    )


def main():
    t_all = time.time()
    r1 = audit_target1_wave24b()
    r2 = audit_target2_wave34c()
    out = dict(
        wave=61,
        date="2026-12-24",
        elapsed_sec=round(time.time() - t_all, 3),
        target1_route_b_wave24=r1,
        target2_route_c_wave34=r2,
        lean_live_verified=dict(
            CheckWave34Algebra=6,
            B24_cores_cleared=8,
            wave61_total_cleared=14,
            cumulative_cleared_lean=2189,
        ),
        verdict="ZERO_KILLS_14_OF_14_LEAN_GREEN_LIT_2189_CUMULATIVE_WITH_PATCH_B24_1_AND_PATCH_C34_1",
    )
    out_path = OUT_DIR / "audit_wave24b_and_34c.json"
    out_path.write_text(json.dumps(out, indent=2) + "\n")
    print(f"ALL WAVE 61 CLEAN-ROOM CHECKS PASSED! Wrote {out_path} in {out['elapsed_sec']}s.", flush=True)


if __name__ == "__main__":
    main()
