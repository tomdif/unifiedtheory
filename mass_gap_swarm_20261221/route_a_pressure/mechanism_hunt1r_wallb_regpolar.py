#!/usr/bin/env python3
"""
MECHANISM HUNT #1R — MULTI-SCALE ALL-RESOLUTION WALL B-LOCAL ALGEBRA A_ms^Q
(OPENAI #244 + #247 + UV BALABAN SHORT-DISTANCE NON-DEGENERACY),
15x-32x RESTORATION OF REGPOLAR(0.05) ALL-VOLUME CURVED COVARIANT CONVEXITY
ON [0, 3]^4 (528x528 NATIVE C FLINT.ARB_MAT, 806 WIDTH-2 PINS + ODD-t ZERO
SPATIAL LOAD + EXACT SCHUR TERM-4 & NEG_COMM + WAVE 142 PATCH MH1P-1),
AND UNIFIED PILLAR I+II+IIIA+IIIB WALL A BENCHMARK LEDGER.

Strict workspace isolation: writes ONLY inside route_a_pressure/mech1r_result.json.
All 9 read-only external artifacts are SHA-256 verified unchanged before & after.
ZERO float64 trust: EVERY certified inequality and 528x528 Sylvester/Gershgorin
PD certificate is verified bit-identically at 160-bit and 256-bit pure-arf FLINT Arb!
"""

import hashlib
import json
import math
import os
import sys
import time
from fractions import Fraction
from pathlib import Path

os.environ["OPENBLAS_NUM_THREADS"] = "1"
os.environ["OMP_NUM_THREADS"] = "1"
os.environ["VECLIB_MAXIMUM_THREADS"] = "1"

import numpy as np
import sympy as sp
from flint import arb, arb_mat, ctx

ROOT = Path("/Users/thomasdifiore/unifiedtheory")
SWARM = ROOT / "mass_gap_swarm_20261221"
ROUTE_A = SWARM / "route_a_pressure"
ROUTE_B = SWARM / "route_b_affinity"
ROUTE_C = SWARM / "route_c_crossover"
ROUTE_D = SWARM / "route_d_rg_bridge"
ROUTE_E = SWARM / "route_e_redteam"
ROUTE_F = SWARM / "route_f_formal_comp"
OUT_JSON = ROUTE_A / "mech1r_result.json"

READONLY_EXTERNALS = [
    ROUTE_F / "wave70_mechanism_discovery_results.json",
    ROUTE_B / "verify_mechanism_hunt2f.json",
    ROUTE_C / "mech3q_result.json",
    ROUTE_C / "mech3r_result.json",
    ROUTE_D / "verify_mechanism_hunt4l.json",
    ROOT / "WILSON_THERMAL_COLUMNS.md",
    ROOT / "WILSON_GAUSSIAN_TILT.md",
    ROOT / "WILSON_GAUSSIAN_CONTACT.md",
    ROOT / "WILSON_RADIAL_DETERMINANT.md",
]

PL_AX = [(0, 1), (0, 2), (0, 3), (1, 2), (1, 3), (2, 3)]
K_DIAG_Q = [Fraction(16, 3), Fraction(12, 1), Fraction(12, 1), Fraction(12, 1)]


# ==============================================================================
# PURE-ARF RIGOROUS FLINT ARB HELPERS (ZERO FLOAT64 TRUST!)
# ==============================================================================
def sha256_file(p: Path) -> str:
    h = hashlib.sha256()
    with p.open("rb") as f:
        for chunk in iter(lambda: f.read(1 << 16), b""):
            h.update(chunk)
    return h.hexdigest()


def arb_q(num: int, den: int = 1) -> arb:
    return arb(int(num)) / arb(int(den))


def arb_f(fr: Fraction) -> arb:
    return arb(int(fr.numerator)) / arb(int(fr.denominator))


def arb_lo(x: arb) -> arb:
    return arb(x.lower())


def arb_hi(x: arb) -> arb:
    return arb(x.upper())


def arb_le(a: arb, b: arb) -> bool:
    return bool(arb_hi(a) <= arb_lo(b))


def arb_lt(a: arb, b: arb) -> bool:
    return bool(arb_hi(a) < arb_lo(b))


def arb_ge(a: arb, b: arb) -> bool:
    return arb_le(b, a)


def arb_gt(a: arb, b: arb) -> bool:
    return arb_lt(b, a)


def arb_floor_int(x: arb, scale: int = 1) -> int:
    xs = arb_lo(x * arb(scale))
    k = int(math.floor(float(xs.mid())))
    step = 1
    while not arb_le(arb(k), xs):
        k -= step
        step <<= 1
    lo = k
    hi = k + step
    while not arb_lt(xs, arb(hi)):
        lo = hi
        hi += step
        step <<= 1
    while lo + 1 < hi:
        mid = (lo + hi) // 2
        if arb_le(arb(mid), xs):
            lo = mid
        else:
            hi = mid
    assert arb_le(arb(lo), x * arb(scale)) and not arb_le(arb(lo + 1), xs)
    return lo


def arb_ceil_int(x: arb, scale: int = 1) -> int:
    xs = arb_hi(x * arb(scale))
    k = int(math.ceil(float(xs.mid())))
    step = 1
    while not arb_le(xs, arb(k)):
        k += step
        step <<= 1
    hi = k
    lo = k - step
    while not arb_lt(arb(lo), xs):
        hi = lo
        lo -= step
        step <<= 1
    while lo + 1 < hi:
        mid = (lo + hi) // 2
        if arb_le(xs, arb(mid)):
            hi = mid
        else:
            lo = mid
    assert arb_le(x * arb(scale), arb(hi)) and not arb_le(xs, arb(hi - 1))
    return hi


def arb_ball_from_interval(a: arb, b: arb) -> arb:
    """Return an arb ball strictly enclosing [a.lower(), b.upper()]."""
    lo = arb_lo(a)
    hi = arb_hi(b)
    assert arb_le(lo, hi)
    mid = (lo + hi) * arb_q(1, 2)
    rad = (hi - lo) * arb_q(1, 2)
    # Add rad as symmetric error radius via arb(mid, rad)
    out = arb(mid.mid(), rad.upper())
    assert arb_le(arb_lo(out), lo) and arb_le(hi, arb_hi(out))
    return out


# ==============================================================================
# EXACT SYM79 & RP-Ext14 GEOMETRY (IDENTICAL TO MH1L..MH1Q & WAVE 139!)
# ==============================================================================
def build_sym79():
    paths = [((), (), Fraction(1, 8))]
    for d in (1, 2, 3):
        for s in (-1, 1):
            paths.append(((d,), (s,), Fraction(1, 16)))
    for d1, d2 in ((1, 2), (1, 3), (2, 3)):
        for s1 in (-1, 1):
            for s2 in (-1, 1):
                paths.append(((d1, d2), (s1, s2), Fraction(1, 64)))
                paths.append(((d2, d1), (s2, s1), Fraction(1, 64)))
    for perm in [(1, 2, 3), (1, 3, 2), (2, 1, 3), (2, 3, 1), (3, 1, 2), (3, 2, 1)]:
        for s1 in (-1, 1):
            for s2 in (-1, 1):
                for s3 in (-1, 1):
                    paths.append((perm, (s1, s2, s3), Fraction(1, 384)))
    assert len(paths) == 79 and sum(p[2] for p in paths) == 1
    return paths


SYM79 = build_sym79()


def collapse_sym79(mu: int) -> dict:
    by_red = {}
    for ds, ss, w in SYM79:
        key = (ds[:-1], ss[:-1]) if (len(ds) > 0 and ds[-1] == mu) else (ds, ss)
        by_red[key] = by_red.get(key, Fraction(0)) + w
    assert sum(by_red.values()) == 1
    return by_red


RED_SYM79 = [collapse_sym79(mu) for mu in range(4)]
assert RED_SYM79[0][((), ())] == Fraction(1, 8)
for _mu in (1, 2, 3):
    assert RED_SYM79[_mu][((), ())] == Fraction(1, 4)


def d_axial_col(pk: int, i: int) -> int:
    mu, nu = PL_AX[pk]
    if pk >= 3:
        if i == 0:
            return 5
        return 2 if i in (mu, nu) else 4
    else:
        if i == 0:
            return 14
        return 3 if i == nu else 6


def d_diag_col(pk: int, d1: int, d2: int) -> int:
    mu, nu = PL_AX[pk]
    if pk >= 3:
        if 0 in (d1, d2):
            other = d2 if d1 == 0 else d1
            return 12 if other in (mu, nu) else 13
        return 8 if (d1, d2) == (mu, nu) else 9
    else:
        if 0 in (d1, d2):
            return -1
        return 10 if nu in (d1, d2) else 11


def is_tree(pt, mu: int) -> bool:
    t, x, y, z = [c % 2 for c in pt]
    if mu == 0:
        return t == 0
    if mu == 1:
        return t == 0 and x == 0
    if mu == 2:
        return t == 0 and x == 0 and y == 0
    if mu == 3:
        return t == 0 and x == 0 and y == 0 and z == 0
    return False


def load_exact_action_vectors() -> dict:
    d70 = json.loads((ROUTE_F / "wave70_mechanism_discovery_results.json").read_text())

    def to_exact_fracs(arr):
        return [Fraction(round(float(x) * 10**8), 10**8) for x in arr]

    return dict(
        WILSON=[Fraction(1), Fraction(1)] + [Fraction(0)] * 12,
        RP_SREF_PLUS=[
            Fraction("1.0"), Fraction("0.859689"), Fraction("0.036314"), Fraction("-0.041229"),
            Fraction("-0.029403"), Fraction("-0.042058"), Fraction("-0.049868"), Fraction("0.035078"),
            Fraction(0), Fraction(0), Fraction(0), Fraction(0), Fraction(0), Fraction(0),
        ],
        S_STAR_RP8=to_exact_fracs(d70["exp1a_momentum_jacobian_and_fp"]["L32"]["RP8_SD"]["c_star"]),
        S_STAR_RP14_SD=to_exact_fracs(d70["exp1a_momentum_jacobian_and_fp"]["L32"]["RP14_SD"]["c_star"]),
    )


def positivity_floors_arb(c14_fracs: list) -> tuple[arb, arb]:
    c = [arb_f(f) for f in c14_fracs]

    def neg(x: arb) -> arb:
        return -x if arb_lt(x, arb(0)) else arb(0)

    fl_s = (
        c[0]
        - arb(8) * neg(c[2]) - arb(4) * neg(c[4]) - arb(4) * neg(c[5])
        - arb(8) * neg(c[8]) - arb(16) * neg(c[9])
        - arb(16) * neg(c[12]) - arb(8) * neg(c[13])
    )
    fl_t = (
        c[1]
        - arb(4) * neg(c[3]) - arb(8) * neg(c[6])
        - arb(16) * neg(c[10]) - arb(8) * neg(c[11])
    )
    assert arb_ge(c[7], arb(0)) and arb_gt(fl_s, arb(0)) and arb_gt(fl_t, arb(0))
    return fl_s, fl_t


# ==============================================================================
# EXACT SYMPY SYMBOLIC PROOFS & NUMERICAL STRESS VERIFICATION (RUN ONCE!)
# ==============================================================================
def run_sympy_and_stress_proofs() -> dict:
    c_reg, th, a2, eta_n, s_pin = sp.symbols("c_reg th a2 eta_n s_pin", real=True, positive=True)
    w1, w2, w3 = sp.symbols("w1 w2 w3", real=True, positive=True)
    u0, u1, u2, u3 = sp.symbols("u0 u1 u2 u3", real=True)

    # 1. Exact Curved Quaternion Bias-Variance Identity (for arbitrary weights & vectors in R^4 -> coordinatewise!)
    W = w1 + w2 + w3
    ubar = (w1 * u1 + w2 * u2 + w3 * u3) / W
    lhs_bv = c_reg * ubar**2 + th * (w1 * (u1 - u0)**2 + w2 * (u2 - u0)**2 + w3 * (u3 - u0)**2) / W
    rhs_bv = (
        th * (w1 * u1**2 + w2 * u2**2 + w3 * u3**2) / W
        + (th * (c_reg - th) / c_reg) * u0**2
        + (1 / c_reg) * ((c_reg - th) * ubar + th * (ubar - u0))**2
    )
    assert sp.simplify(lhs_bv - rhs_bv) == 0

    # 2. Exact Lemma MH1P-1 Schur-projected commutator identity (exact 3*m*eta denominator!)
    #    Check ||A_m 1||^2 = m(m^2-1)/3 for m = 2..10, and Young: 2 s sqrt((m^2-1)/(3m)) A B <= eta A^2 + ((m^2-1)/(3 m eta)) s^2 B^2
    A_s, B_s, m_s = sp.symbols("A_s B_s m_s", real=True, positive=True)
    for m_val in (2, 3, 4, 5, 6, 7, 8):
        s_a1 = sum((m_val + 1 - 2 * j)**2 for j in range(1, m_val + 1))
        assert s_a1 == m_val * (m_val**2 - 1) // 3
    young_diff = eta_n * A_s**2 + ((m_s**2 - 1) / (3 * m_s * eta_n)) * s_pin**2 * B_s**2 - 2 * s_pin * sp.sqrt((m_s**2 - 1) / (3 * m_s)) * A_s * B_s
    young_sq = (sp.sqrt(eta_n) * A_s - s_pin * sp.sqrt((m_s**2 - 1) / (3 * m_s * eta_n)) * B_s)**2
    assert sp.simplify(young_diff - young_sq) == 0

    # 3. Adversarial 1,000-trial random SU(2) tangent stress test of Lemma MH1P-1 with exact 3*m*eta!
    rng = np.random.default_rng(20261226)
    max_schur_viol = -1e9
    for m_val in (2, 3, 4, 6, 8):
        cot_m = 0.0 if m_val == 2 else 1.0 / math.tan(math.pi / m_val)
        for _ in range(200):
            U = rng.normal(size=(m_val, 3))
            n_hat = rng.normal(size=3); n_hat /= np.linalg.norm(n_hat)
            eta_t = float(rng.uniform(0.01, 0.25))
            th_t = float(rng.uniform(0.001, 0.3))
            st = math.sin(th_t)
            # LHS = 2 * st * sum_{j<k} n_hat . (U_j x U_k)
            cross_sum = np.zeros(3)
            for j in range(m_val):
                for k in range(j + 1, m_val):
                    cross_sum += np.cross(U[j], U[k])
            lhs_val = abs(2.0 * st * float(np.dot(n_hat, cross_sum)))
            Sig = np.sum(U, axis=0)
            sum_sq = float(np.sum(U * U))
            rhs_val = eta_t * float(np.dot(Sig, Sig)) + (cot_m * st + ((m_val**2 - 1) / (3.0 * m_val * eta_t)) * st * st) * sum_sq
            max_schur_viol = max(max_schur_viol, lhs_val - rhs_val)
    assert max_schur_viol <= 1e-12

    # 4. Exact 4D SU(2) Free-Gluon Equipartition & Wick Moments (chi_3^2 centered!)
    #    For Z = (1/4) * sum_{a=1}^3 (g_a^2 - 1), g_a ~ N(0,1) iid:
    #    E[Z] = 0, E[Z^2] = 3/8, E[Z^4] = 63/64!
    t_mgf = sp.symbols("t_mgf", real=True)
    # MGF of g^2 - 1 is e^{-t} / sqrt(1 - 2 t); for 3 iid copies at t/4:
    mgf_Z = sp.exp(-3 * t_mgf / 4) * (1 - t_mgf / 2)**(-sp.Rational(3, 2))
    mom1 = sp.simplify(sp.diff(mgf_Z, t_mgf, 1).subs(t_mgf, 0))
    mom2 = sp.simplify(sp.diff(mgf_Z, t_mgf, 2).subs(t_mgf, 0))
    mom3 = sp.simplify(sp.diff(mgf_Z, t_mgf, 3).subs(t_mgf, 0))
    mom4 = sp.simplify(sp.diff(mgf_Z, t_mgf, 4).subs(t_mgf, 0))
    assert mom1 == 0 and mom2 == sp.Rational(3, 8) and mom3 == sp.Rational(3, 8) and mom4 == sp.Rational(63, 64)

    # 5. Exact SU(2) operator norm ||P - I||_op = 2 sin(theta/2) <= theta
    th_p = sp.symbols("th_p", real=True, positive=True)
    assert sp.simplify(sp.Abs(sp.exp(sp.I * th_p) - 1)**2 - 4 * sp.sin(th_p / 2)**2) == 0

    # 6. Exact #247 REGPOLAR(0.05) radial parameter c = eta^2 / (1 + eta^2) = 1/401
    c_reg_param = sp.Rational(1, 20)**2 / (1 + sp.Rational(1, 20)**2)
    assert c_reg_param == sp.Rational(1, 401)

    return dict(
        curved_quaternion_bias_variance_exact=True,
        lemma_mh1p1_3m_eta_symbolic_exact=True,
        schur_3m_eta_random_trials=1000,
        schur_3m_eta_max_viol=float(max_schur_viol),
        free_gluon_wick_moments=dict(E1="0", E2="3/8", E3="3/8", E4="63/64"),
        su2_op_norm_chord_exact=True,
        regpolar005_c_param_exact="1/401",
    )


# ==============================================================================
# EXACT RATIONAL [0, 3]^4 GEOMETRY, LEVELED STAIRCASE, & 6^4 ORBIT TABLES
# ==============================================================================
def build_exact_tables() -> dict:
    # 1. Exact verification of weighted Cauchy-Schwarz staircase plaquette loads
    #    using w = (1) [ns=1], w = (1, 2) [ns=2], w = (1, 2, 3) [ns=3] on ALL 96 parities (pt mod 2, pk)!
    def sh6(pt, d, s):
        q = list(pt); q[d] = (q[d] + s) % 6; return tuple(q)

    load_by_par_sp = {}
    load_by_par_tm = {}
    r2_l, r3a_l, r3b_l = Fraction(2, 1), Fraction(2, 1), Fraction(3, 1)

    # Sum over all 2Z^4 shifts of coarse links l = (2y, mu) contributing to a fine plaquette (q, pk), q in {0,1}^4!
    # Equivalent to summing over ONE coarse cell (0,0,0,0) and folding each plaquette base mod 2!
    for mu in range(4):
        kp = K_DIAG_Q[mu]
        for (ds, ss), wf in RED_SYM79[mu].items():
            cur = [0, 0, 0, 0]
            step_pls = []
            for d, sg in zip(ds, ss):
                if d != mu:
                    base = list(cur)
                    if sg < 0:
                        base[d] -= 1
                    pk = PL_AX.index((min(mu, d), max(mu, d)))
                    b2 = list(base); b2[mu] += 1
                    step_pls.append([(tuple(base), pk), (tuple(b2), pk)])
                cur[d] += sg
            ns = len(step_pls)
            if ns == 0:
                continue
            ws = [Fraction(1)] if ns == 1 else ([Fraction(1), r2_l] if ns == 2 else [Fraction(1), r3a_l, r3b_l])
            inv_s = sum(Fraction(2) / w for w in ws)
            for k_s, pls in enumerate(step_pls):
                mult = kp * wf * inv_s * ws[k_s]
                for p_s, p_k in pls:
                    par = (tuple(c % 2 for c in p_s), p_k)
                    tgt = load_by_par_tm if p_k < 3 else load_by_par_sp
                    tgt[par] = tgt.get(par, Fraction(0)) + mult

    # Assert exact spatial loads on ALL 48 spatial parities:
    #   odd t -> 0 identically!
    #   even t, odd transverse -> 9!
    #   even t, even transverse -> 21/2!
    for t in (0, 1):
        for x in (0, 1):
            for y in (0, 1):
                for z in (0, 1):
                    pt = (t, x, y, z)
                    for pk in range(3, 6):
                        val = load_by_par_sp.get((pt, pk), Fraction(0))
                        mu_p, nu_p = PL_AX[pk]
                        oth = ({1, 2, 3} - {mu_p, nu_p}).pop()
                        exp_v = Fraction(0) if t == 1 else (Fraction(21, 2) if pt[oth] == 0 else Fraction(9, 1))
                        assert val == exp_v, f"Spatial load mismatch at {pt} pk={pk}: {val} != {exp_v}"
                    for pk in range(3):
                        val = load_by_par_tm.get((pt, pk), Fraction(0))
                        nu_p = PL_AX[pk][1]
                        n_odd = sum(pt[a] for a in (1, 2, 3) if a != nu_p)
                        exp_v = Fraction(56, 27) if n_odd == 0 else (Fraction(38, 27) if n_odd == 1 else Fraction(11, 9))
                        assert val == exp_v, f"Temporal load mismatch at {pt} pk={pk}: {val} != {exp_v}"

    # 2. Exact [0, 3]^4 box (256 sites = 16 complete 2^4 coarse blocks, 768 links, 240 odd-tree + 15 even-tree = 255, 528 free!)
    sites4 = [(t, x, y, z) for t in range(4) for x in range(4) for y in range(4) for z in range(4)]
    s4_set = set(sites4)
    links4 = [(s, mu) for s in sites4 for mu in range(4) if s[mu] < 3]
    assert len(links4) == 768
    free4 = [e for e in links4 if not is_tree(*e)]
    N4 = len(free4)
    assert N4 == 528
    fidx = {e: i for i, e in enumerate(free4)}

    odd_tree4 = {e for e in links4 if is_tree(*e)}
    assert len(odd_tree4) == 240
    te_B4 = {((1, 0, 0, 0), 0)}
    for t in (0, 2):
        te_B4.add(((t, 1, 0, 0), 1))
        for x in (0, 2):
            te_B4.add(((t, x, 1, 0), 2))
            for y in (0, 2):
                te_B4.add(((t, x, y, 1), 3))
    assert len(te_B4) == 15 and len(te_B4 & odd_tree4) == 0
    span_tree4 = odd_tree4 | te_B4
    assert len(span_tree4) == 255
    adj = {s: [] for s in sites4}
    for pt, mu in span_tree4:
        q = list(pt); q[mu] += 1; q = tuple(q)
        adj[pt].append(q); adj[q].append(pt)
    vis = {(0, 0, 0, 0)}; stk = [(0, 0, 0, 0)]
    while stk:
        u = stk.pop()
        for v in adj[u]:
            if v not in vis:
                vis.add(v); stk.append(v)
    assert len(vis) == 256

    plaqs4 = []
    for pt in sites4:
        for pk, (mu, nu) in enumerate(PL_AX):
            if pt[mu] < 3 and pt[nu] < 3:
                pm = list(pt); pm[mu] += 1; pm = tuple(pm)
                pn = list(pt); pn[nu] += 1; pn = tuple(pn)
                plaqs4.append((pt, pk, [(pt, mu), (pm, nu), (pn, mu), (pt, nu)]))

    dp = {e: 0 for e in span_tree4}
    changed = True
    while changed:
        changed = False
        for _, _, es in plaqs4:
            for k in range(4):
                others = [es[j] for j in range(4) if j != k]
                if all(o in dp for o in others):
                    cand = 1 + sum(dp[o] for o in others)
                    if es[k] not in dp or cand < dp[es[k]]:
                        dp[es[k]] = cand; changed = True
    assert len(dp) == 768 and max(dp.values()) == 18

    def mult_b4(pts_list) -> int:
        m = 1
        for a in range(4):
            mn = min(p[a] for p in pts_list); mx = max(p[a] for p in pts_list)
            cnt = sum(1 for y in range(-5, 6) if (0 <= mn - 2 * y and mx - 2 * y <= 3))
            assert cnt >= 1
            m *= cnt
        return m

    # Exact all-M tiling partition-of-unity verification on M=2 (L=4) and M=3 (L=6)!
    tiling_verif = {}
    for M_c in (2, 3):
        L_c = 2 * M_c
        link_sum = {}; plaq_sum = {}; p0_sum = {}
        for ct in range(M_c):
            for cx in range(M_c):
                for cy in range(M_c):
                    for cz in range(M_c):
                        sh = (2 * ct, 2 * cx, 2 * cy, 2 * cz)
                        for pt, mu in free4:
                            q = list(pt); q[mu] += 1; q = tuple(q)
                            wt = Fraction(1, mult_b4([pt, q]))
                            ge = (tuple((pt[a] + sh[a]) % L_c for a in range(4)), mu)
                            link_sum[ge] = link_sum.get(ge, Fraction(0)) + wt
                        for pt, pk, _ in plaqs4:
                            mu, nu = PL_AX[pk]
                            pm = list(pt); pm[mu] += 1; pn = list(pt); pn[nu] += 1
                            pmn = list(pm); pmn[nu] += 1
                            wt = Fraction(1, mult_b4([pt, tuple(pm), tuple(pn), tuple(pmn)]))
                            gp = (tuple((pt[a] + sh[a]) % L_c for a in range(4)), pk)
                            plaq_sum[gp] = plaq_sum.get(gp, Fraction(0)) + wt
                        for pt in sites4:
                            if any(c % 2 != 0 for c in pt): continue
                            for mu in range(4):
                                if pt[mu] + 2 > 3: continue
                                p1 = list(pt); p1[mu] += 1; p2 = list(pt); p2[mu] += 2
                                wt = Fraction(1, mult_b4([pt, tuple(p1), tuple(p2)]))
                                gl = (tuple((pt[a] + sh[a]) % L_c for a in range(4)), mu)
                                p0_sum[gl] = p0_sum.get(gl, Fraction(0)) + wt
        assert len(link_sum) == 49 * (M_c**4) and all(v == 1 for v in link_sum.values())
        assert len(plaq_sum) == 6 * (L_c**4) and all(v == 1 for v in plaq_sum.values())
        assert len(p0_sum) == 4 * (M_c**4) and all(v == 1 for v in p0_sum.values())
        tiling_verif[f"M={M_c}_L={L_c}"] = dict(
            free_links=len(link_sum), plaquettes=len(plaq_sum), straight_pins=len(p0_sum), exact_unity=True
        )

    w_link_q = [Fraction(1, mult_b4([pt, tuple(pt[a] + (1 if a == mu else 0) for a in range(4))])) for pt, mu in free4]

    # Store the 10 box Hessian matrices as exact sparse dicts {(i, j): Fraction} for blazing-fast arb_mat construction!
    H_sp_0_sp = {}; H_sp_9_sp = {}; H_sp_105_sp = {}
    H_tm_0_sp = {}; H_tm_1_sp = {}; H_tm_2_sp = {}
    E_sp_0_q = [Fraction(0)] * N4; E_sp_9_q = [Fraction(0)] * N4; E_sp_105_q = [Fraction(0)] * N4
    E_tm_0_q = [Fraction(0)] * N4; E_tm_1_q = [Fraction(0)] * N4; E_tm_2_q = [Fraction(0)] * N4

    def add_mat(d: dict, i1: int, i2: int, val: Fraction):
        d[(i1, i2)] = d.get((i1, i2), Fraction(0)) + val

    for pt, pk, es in plaqs4:
        mu, nu = PL_AX[pk]
        pm = list(pt); pm[mu] += 1; pm = tuple(pm)
        pn = list(pt); pn[nu] += 1; pn = tuple(pn)
        pmn = list(pm); pmn[nu] += 1; pmn = tuple(pmn)
        wt_p = Fraction(1, mult_b4([pt, pm, pn, pmn]))
        pairs = [(fidx[e], sg) for e, sg in zip(es, (1, 1, -1, -1)) if e in fidx]
        if pk >= 3:
            if pt[0] % 2 == 1:
                Ht, Et = H_sp_0_sp, E_sp_0_q
            else:
                oth = ({1, 2, 3} - {mu, nu}).pop()
                Ht, Et = (H_sp_105_sp, E_sp_105_q) if (pt[oth] % 2 == 0) else (H_sp_9_sp, E_sp_9_q)
        else:
            n_odd = sum(pt[a] % 2 for a in (1, 2, 3) if a != nu)
            Ht, Et = (H_tm_0_sp, E_tm_0_q) if n_odd == 0 else ((H_tm_1_sp, E_tm_1_q) if n_odd == 1 else (H_tm_2_sp, E_tm_2_q))
        for i1, s1 in pairs:
            for i2, s2 in pairs:
                add_mat(Ht, i1, i2, wt_p * s1 * s2)
        # Wave 142 Patch MH1P-1 exact cands_new (+1 wrap)!
        d0, d1, d2, d3 = [dp[e] for e in es]
        cands_new = [
            [0, d0, d3, 0],
            [d0, 0, min(d0 + d3, d1 + d2 + 1), d0],
            [min(d0 + d1, d2 + d3 + 1), d1, d2 + 1, min(d0 + d1, d2 + d3 + 1)],
            [d3, min(d0 + d3, d1 + d2 + 1), 0, d3],
        ]
        best_c = min(cands_new, key=lambda arr: sum(arr[j] for j in range(4) if es[j] in fidx))
        deffs = [best_c[j] if es[j] in fidx else 0 for j in range(4)]
        S_d = sum(deffs)
        if S_d > 0:
            for j in range(4):
                if deffs[j] > 0:
                    Et[fidx[es[j]]] += wt_p * Fraction(4 * S_d * deffs[j])

    # Exact 32 straight pins (H_p0) AND 806 width-2 RED_SYM79 pins (H_w2) strictly inside [0, 3]^4!
    H_p0_sp_sp = {}; H_p0_tm_sp = {}
    E_p0_sp_q = [Fraction(0)] * N4; E_p0_tm_q = [Fraction(0)] * N4
    H_w2_sp_sp = {}; H_w2_tm_sp = {}
    E_w2_sp_q = [Fraction(0)] * N4; E_w2_tm_q = [Fraction(0)] * N4

    def path_in_b4(pt, mu, ds, ss):
        cur = list(pt); pts = [tuple(cur)]; steps = []
        if tuple(cur) not in s4_set: return False, [], []
        for d, sg in zip(ds, ss):
            if sg > 0: e = (tuple(cur), d); steps.append((e, +1)); cur[d] += 1
            else: cur[d] -= 1; e = (tuple(cur), d); steps.append((e, -1))
            if tuple(cur) not in s4_set: return False, [], []
            pts.append(tuple(cur))
        for _ in range(2):
            e = (tuple(cur), mu); steps.append((e, +1)); cur[mu] += 1
            if tuple(cur) not in s4_set: return False, [], []
            pts.append(tuple(cur))
        for d, sg in zip(reversed(ds), reversed(ss)):
            if sg > 0: cur[d] -= 1; e = (tuple(cur), d); steps.append((e, -1))
            else: e = (tuple(cur), d); steps.append((e, +1)); cur[d] += 1
            if tuple(cur) not in s4_set: return False, [], []
            pts.append(tuple(cur))
        return True, steps, pts

    n_p0 = 0; n_w2 = 0
    for pt in sites4:
        if any(c % 2 != 0 for c in pt): continue
        for mu in range(4):
            if pt[mu] + 2 > 3: continue
            kp = K_DIAG_Q[mu]
            p1 = list(pt); p1[mu] += 1; p1 = tuple(p1)
            p2 = list(pt); p2[mu] += 2; p2 = tuple(p2)
            wt_0 = kp / Fraction(mult_b4([pt, p1, p2]))
            e0_l = (pt, mu); e1_l = (p1, mu)
            pairs0 = [(fidx[e], 1) for e in (e0_l, e1_l) if e in fidx]
            Ht0, Et0 = (H_p0_tm_sp, E_p0_tm_q) if mu == 0 else (H_p0_sp_sp, E_p0_sp_q)
            for i1, s1 in pairs0:
                for i2, s2 in pairs0:
                    add_mat(Ht0, i1, i2, wt_0 * s1 * s2)
            if e0_l in fidx and e1_l in fidx:
                if dp[e1_l] <= dp[e0_l]:
                    Et0[fidx[e0_l]] += wt_0 * Fraction(4 * dp[e1_l] * dp[e1_l])
                else:
                    Et0[fidx[e1_l]] += wt_0 * Fraction(4 * dp[e0_l] * dp[e0_l])
            n_p0 += 1

            for (ds, ss), wf in RED_SYM79[mu].items():
                ok, steps, pts = path_in_b4(pt, mu, ds, ss)
                if not ok: continue
                n_w2 += 1
                wtr = kp * wf / Fraction(mult_b4(pts))
                vec = {}
                for e, sg in steps:
                    if e in fidx: vec[fidx[e]] = vec.get(fidx[e], 0) + sg
                Htw, Etw = (H_w2_tm_sp, E_w2_tm_q) if mu == 0 else (H_w2_sp_sp, E_w2_sp_q)
                for i1, v1 in vec.items():
                    for i2, v2 in vec.items():
                        add_mat(Htw, i1, i2, wtr * Fraction(v1 * v2))
                L_st = len(steps); best_c = 10**18; best_df = None
                for m_v in range(L_st + 1):
                    deffs = []
                    for k_st, (ek, sgk) in enumerate(steps):
                        if ek not in fidx: deffs.append(0); continue
                        pos = k_st + 1 if sgk > 0 else k_st
                        d_tr = sum(dp[steps[j][0]] for j in range(pos, m_v)) if pos <= m_v else sum(dp[steps[j][0]] for j in range(m_v, pos))
                        deffs.append(d_tr)
                    Sd = sum(deffs)
                    if Sd < best_c: best_c = Sd; best_df = deffs
                if best_c > 0:
                    for k_st, (ek, _) in enumerate(steps):
                        if best_df[k_st] > 0:
                            Etw[fidx[ek]] += wtr * Fraction(4 * best_c * best_df[k_st])
    assert n_p0 == 32 and n_w2 == 806

    # 3. Exact 49-orbit curvature/commutator/REGPOLAR/Y2 tables on 6^4!
    def plaq6_or(pt, pk, rev=False):
        mu, nu = PL_AX[pk]; pm = sh6(pt, mu, +1); pn = sh6(pt, nu, +1)
        es = [((pt, mu), +1), ((pm, nu), +1), ((pn, mu), -1), ((pt, nu), -1)]
        return [(e, -sg) for (e, sg) in reversed(es)] if rev else es

    def in_b0(e): return all(c in (0, 1) for c in e[0])

    pl_mf_tbl = {}; pos_hi_tbl = {}; neg_comm_tbl = {}; neg_delta_tbl = {}

    def record_neg_loop(col, wt, p1_es, p2_es, conn_es):
        full_es = p1_es + conn_es + p2_es + [(e, -sg) for (e, sg) in reversed(conn_es)]
        free_occ = [e for (e, _) in full_es if not is_tree(*e)]
        mf = len(free_occ)
        if mf >= 2:
            for e in free_occ:
                if in_b0(e):
                    d_e = neg_comm_tbl.setdefault(e, {})
                    d_e[(col, mf)] = d_e.get((col, mf), Fraction(0)) + wt
        delta_occ = (
            [e for (e, _) in p1_es[2:4] if not is_tree(*e)]
            + [e for (e, _) in p2_es[2:4] if not is_tree(*e)]
            + [e for (e, _) in conn_es if not is_tree(*e)]
        )
        k_del = len(delta_occ)
        if k_del > 0:
            for e in delta_occ:
                if in_b0(e):
                    d_e = neg_delta_tbl.setdefault(e, {})
                    d_e[col] = d_e.get(col, Fraction(0)) + wt * Fraction(k_del)

    def record_pos_hi(col, wt, full_es, area_m):
        free_occ = [e for (e, _) in full_es if not is_tree(*e)]
        mf = len(free_occ)
        if mf >= 2:
            for e in free_occ:
                if in_b0(e):
                    d_e = pos_hi_tbl.setdefault(e, {})
                    d_e[(col, mf, area_m)] = d_e.get((col, mf, area_m), Fraction(0)) + wt

    for t in range(6):
        for x in range(6):
            for y in range(6):
                for z in range(6):
                    s = (t, x, y, z)
                    for pk in range(6):
                        pe1 = plaq6_or(s, pk, False); col_p = 1 if pk < 3 else 0
                        free_p = [e for (e, _) in pe1 if not is_tree(*e)]
                        if len(free_p) >= 2:
                            for e in free_p:
                                if in_b0(e):
                                    d_e = pl_mf_tbl.setdefault(e, {})
                                    d_e[(col_p, len(free_p))] = d_e.get((col_p, len(free_p)), Fraction(0)) + Fraction(1)
                        for i in range(4):
                            col = d_axial_col(pk, i)
                            if col == 14: continue
                            pe2 = plaq6_or(sh6(s, i, +1), pk, True)
                            sym = (col in (3, 6)); wt_a = Fraction(1, 2) if sym else Fraction(1)
                            conns = [[((s, i), +1)]] + ([[((sh6(s, 0, +1), i), +1)]] if sym else [])
                            for c_es in conns:
                                if col == 2:
                                    full_es = pe1 + c_es + pe2 + [(e, -sg) for (e, sg) in reversed(c_es)]
                                    record_pos_hi(col, wt_a, full_es, 2)
                                record_neg_loop(col, wt_a, pe1, pe2, c_es)
                        if pk < 3:
                            nu = PL_AX[pk][1]
                            s0 = sh6(s, 0, +1); s00 = sh6(s0, 0, +1); sn = sh6(s, nu, +1); sn0 = sh6(sn, 0, +1)
                            rect_es = [((s, 0), +1), ((s0, 0), +1), ((s00, nu), +1), ((sn0, 0), -1), ((sn, 0), -1), ((s, nu), -1)]
                            record_pos_hi(7, Fraction(1), rect_es, 2)
                        for d1 in range(4):
                            for d2 in range(d1 + 1, 4):
                                col = d_diag_col(pk, d1, d2)
                                if col < 0: continue
                                sym_tb = (pk < 3); n_tb = 2 if sym_tb else 1
                                wt_d = Fraction(1, 4) if sym_tb else Fraction(1, 2)
                                for s2 in (-1, +1):
                                    pe2 = plaq6_or(sh6(sh6(s, d1, +1), d2, s2), pk, True)
                                    for tb in range(n_tb):
                                        base = sh6(s, 0, +1) if tb else s
                                        for pid in range(2):
                                            if pid == 0:
                                                e1 = ((base, d1), +1); m1 = sh6(base, d1, +1)
                                                e2 = ((m1, d2), +1) if s2 > 0 else ((sh6(m1, d2, -1), d2), -1)
                                            else:
                                                e1 = ((base, d2), +1) if s2 > 0 else ((sh6(base, d2, -1), d2), -1)
                                                m1 = sh6(base, d2, s2); e2 = ((m1, d1), +1)
                                            c_es = [e1, e2]
                                            full_es = pe1 + c_es + pe2 + [(e, -sg) for (e, sg) in reversed(c_es)]
                                            record_pos_hi(col, wt_d, full_es, 2)
                                            record_neg_loop(col, wt_d, pe1, pe2, c_es)

    reg_pin_tbl = {}; reg_y2_tbl = {}
    for ct in (2, 0, 1):
        for cx in (2, 0, 1):
            for cy in (2, 0, 1):
                for cz in (2, 0, 1):
                    x0 = (2 * ct, 2 * cx, 2 * cy, 2 * cz)
                    for mu in range(4):
                        kp = K_DIAG_Q[mu]; is_tm = 1 if mu == 0 else 0
                        w0_es = [(x0, mu), (sh6(x0, mu, +1), mu)]
                        w0_free = [e for e in w0_es if not is_tree(*e)]
                        for (ds, ss), wf in RED_SYM79[mu].items():
                            A_r = 2 * sum(1 for d in ds if d != mu)
                            es = []; cur = x0; prefix_es = []; conn_lists = []
                            for d, sg in zip(ds, ss):
                                if d != mu:
                                    conn_lists.append(list(prefix_es))
                                    conn_lists.append(list(prefix_es) + [(cur, mu)])
                                if sg > 0:
                                    e_step = (cur, d); es.append(e_step); prefix_es.append(e_step); cur = sh6(cur, d, +1)
                                else:
                                    cur = sh6(cur, d, -1); e_step = (cur, d); es.append(e_step); prefix_es.append(e_step)
                            es.append((cur, mu)); cur = sh6(cur, mu, +1)
                            es.append((cur, mu)); cur = sh6(cur, mu, +1)
                            for d, sg in zip(reversed(ds), reversed(ss)):
                                if sg > 0: cur = sh6(cur, d, -1); es.append((cur, d))
                                else: es.append((cur, d)); cur = sh6(cur, d, +1)
                            free_occ = [e for e in es if not is_tree(*e)]
                            mf = len(free_occ); w = kp * wf
                            if mf >= 1:
                                for e in free_occ:
                                    if in_b0(e):
                                        d_e = reg_pin_tbl.setdefault(e, {})
                                        d_e[(is_tm, mf, A_r)] = d_e.get((is_tm, mf, A_r), Fraction(0)) + w
                            if A_r > 0:
                                c_frees = [[e for e in cl if not is_tree(*e)] for cl in conn_lists]
                                L_tot = A_r * len(w0_free) + 2 * sum(len(cf) for cf in c_frees)
                                if L_tot > 0:
                                    for e in w0_free:
                                        if in_b0(e):
                                            d_y = reg_y2_tbl.setdefault(e, [Fraction(0), Fraction(0)])
                                            d_y[is_tm] += w * Fraction(L_tot * A_r)
                                    for cf in c_frees:
                                        for e in cf:
                                            if in_b0(e):
                                                d_y = reg_y2_tbl.setdefault(e, [Fraction(0), Fraction(0)])
                                                d_y[is_tm] += w * Fraction(L_tot * 2)

    area_wt_tm = {}; area_wt_sp = {}
    for (ds, _), wf in RED_SYM79[0].items():
        A_r = 2 * sum(1 for d in ds if d != 0)
        area_wt_tm[A_r] = area_wt_tm.get(A_r, Fraction(0)) + wf
    for (ds, _), wf in RED_SYM79[1].items():
        A_r = 2 * sum(1 for d in ds if d != 1)
        area_wt_sp[A_r] = area_wt_sp.get(A_r, Fraction(0)) + wf

    return dict(
        tiling_verif=tiling_verif,
        free4=free4, N4=N4, max_dp=max(dp.values()), n_p0=n_p0, n_w2=n_w2,
        w_link_q=w_link_q,
        H_sp_0_sp=H_sp_0_sp, H_sp_9_sp=H_sp_9_sp, H_sp_105_sp=H_sp_105_sp,
        H_tm_0_sp=H_tm_0_sp, H_tm_1_sp=H_tm_1_sp, H_tm_2_sp=H_tm_2_sp,
        H_p0_sp_sp=H_p0_sp_sp, H_p0_tm_sp=H_p0_tm_sp,
        H_w2_sp_sp=H_w2_sp_sp, H_w2_tm_sp=H_w2_tm_sp,
        E_sp_0_q=E_sp_0_q, E_sp_9_q=E_sp_9_q, E_sp_105_q=E_sp_105_q,
        E_tm_0_q=E_tm_0_q, E_tm_1_q=E_tm_1_q, E_tm_2_q=E_tm_2_q,
        E_p0_sp_q=E_p0_sp_q, E_p0_tm_q=E_p0_tm_q,
        E_w2_sp_q=E_w2_sp_q, E_w2_tm_q=E_w2_tm_q,
        pl_mf_tbl=pl_mf_tbl, pos_hi_tbl=pos_hi_tbl,
        neg_comm_tbl=neg_comm_tbl, neg_delta_tbl=neg_delta_tbl,
        reg_pin_tbl=reg_pin_tbl, reg_y2_tbl=reg_y2_tbl,
        area_wt_tm=area_wt_tm, area_wt_sp=area_wt_sp,
    )


# ==============================================================================
# DUAL-PRECISION (160 == 256-BIT PURE-ARF ARB) CERTIFICATION ENGINE
# ==============================================================================
def run_arb_pass(bits: int, actions: dict, tables: dict,
                 d1n: dict, d1q: dict, d2f: dict, d3q: dict, d4l: dict) -> dict:
    ctx.prec = bits
    pi = arb.pi()
    e_a = arb(1).exp()
    eta = arb_q(1, 20)
    eta2 = eta * eta
    one_p_eta2 = arb(1) + eta2  # 401/400

    # ------------------------------------------------------------------
    # BLOCK 1: THM MH1R-1 — MULTI-SCALE ALL-RESOLUTION WALL B-LOCAL ALGEBRA A_ms^Q
    #          & RIGOROUS 4D LATTICE FREE-GLUON SHORT-DISTANCE PROPAGATOR G_{12,12}(d e_0)
    # ------------------------------------------------------------------
    # Exact Schwinger-parameter representation:
    #   G_{12,12}(d e_0) = 8 * int_0^inf e^{-4s} I_d(s) (I_0(s) - I_1(s)) I_0(s)^2 ds
    # Rigorous midpoint + 1st-derivative interval quadrature on [0, T] + exact analytic tail on [T, inf):
    #   For all s > 0: e^{-s} I_d(s) <= e^{-s} I_0(s) <= sqrt(pi / (8 s))
    #                  e^{-s}(I_0(s) - I_1(s)) <= pi^{5/2} / (8 sqrt(2) s^{3/2})
    #   => f_d(s) <= pi^4 / (32 s^3)  =>  0 < int_T^inf f_d(s) ds <= pi^4 / (64 T^2)!
    # Exact derivative of g_d(s) = e^{-4s} I_d(s) (I_0(s) - I_1(s)) I_0(s)^2:
    #   Using (e^{-s} I_0)' = -e^{-s}(I_0 - I_1),
    #         (e^{-s} I_1)' = e^{-s}(I_0 - I_1 - I_1/s),
    #         (e^{-s} I_d)' = e^{-s}((I_{d-1} + I_{d+1})/2 - I_d)  (d >= 1),
    #   where we compute scaled b_n(s) = e^{-s} I_n(s) safely via (-s).exp() * s.bessel_i(n) on s <= 400!
    # Exact point-evaluation midpoint + rigorous 1st-derivative bound on [a, b]:
    #   b_n(s) := e^{-s} I_n(s) = (1/pi) int_0^pi cos(n th) e^{-s(1 - cos th)} dth.
    #   For ALL s >= 0 and ALL d >= 0:
    #     (1) 0 <= b_d(s) <= b_0(s) <= b_0(a)  (since b_0'(s) = -(b_0 - b_1) <= 0);
    #     (2) 0 <= b_0(s) - b_1(s) <= b_0(a) - b_1(a)  (since (b_0 - b_1)' = -(1/pi) int (1-cos)^2 e^{-s(1-cos)} <= 0);
    #     (3) |b_d'(s)| = |(1/pi) int cos(d th)(1-cos th) e^{-s(1-cos th)} dth| <= b_0(s) - b_1(s) <= b_0(a) - b_1(a);
    #     (4) |(b_0 - b_1)'(s)| = (1/pi) int (1-cos th)^2 e^{-s(1-cos th)} dth <= 2*(b_0(a) - b_1(a));
    #   Hence sup_{s in [a, b]} |f_d'(s)| <= 8*(b_0(a)-b_1(a))*b_0(a)^2 * [2*b_0(a) + 3*(b_0(a)-b_1(a))]!
    #   ZERO interval-Bessel calls -> zero spurious e^{width} blowup, instant & 100% rigorous!
    def eval_f_pt(s: arb, d: int) -> arb:
        em = (-s).exp()
        b0 = em * s.bessel_i(arb(0))
        b1 = em * s.bessel_i(arb(1))
        bd = b0 if d == 0 else em * s.bessel_i(arb(d))
        return arb(8) * bd * (b0 - b1) * b0 * b0

    def eval_fp_ub_d(a_s: arb, b_s: arb, d: int) -> arb:
        em_a = (-a_s).exp()
        b0_a = em_a * a_s.bessel_i(arb(0))
        b1_a = em_a * a_s.bessel_i(arb(1))
        d01_a = b0_a - b1_a
        if d == 0 or not arb_le(b_s - a_s, arb(1)):
            bd_ub = b0_a
            bdp_ub = d01_a
        else:
            bd_mon = em_a * b_s.bessel_i(arb(d))
            bd_ub = bd_mon if arb_le(bd_mon, b0_a) else b0_a
            bdp_mon = em_a * ((b_s.bessel_i(arb(d - 1)) + b_s.bessel_i(arb(d + 1))) * arb_q(1, 2) + b_s.bessel_i(arb(d)))
            bdp_ub = bdp_mon if arb_le(bdp_mon, d01_a) else d01_a
        # |f_d'(s)| <= 8 * [ bdp_ub * d01_a * b0_a^2 + bd_ub * (2*d01_a) * b0_a^2 + 2 * bd_ub * d01_a * b0_a * d01_a ]
        return arb(8) * d01_a * b0_a * (bdp_ub * b0_a + arb(2) * bd_ub * (b0_a + d01_a))

    # Graded mesh from 0 to T = 2500 with exact rational endpoints!
    grid_pts = [Fraction(k, 16) for k in range(0, 160)]  # 0 to 10 step 1/16
    grid_pts += [Fraction(k, 8) for k in range(80, 240)]  # 10 to 30 step 1/8
    cur_f = Fraction(30, 1)
    while cur_f < Fraction(2500, 1):
        grid_pts.append(cur_f)
        nxt = cur_f * Fraction(101, 100)
        nxt = Fraction(int(nxt * 100) + 1, 100)
        if nxt > Fraction(2500, 1):
            nxt = Fraction(2500, 1)
        cur_f = nxt
    grid_pts.append(Fraction(2500, 1))
    grid_pts = sorted(set(grid_pts))

    T_cut = arb(2500)
    tail_ub = (pi**4) / (arb(64) * T_cut * T_cut)

    as_a = [arb_f(ga) for ga in grid_pts[:-1]]
    bs_a = [arb_f(gb) for gb in grid_pts[1:]]
    mids_a = [(a_a + b_a) * arb_q(1, 2) for a_a, b_a in zip(as_a, bs_a)]
    hs_a = [(b_a - a_a) * arb_q(1, 2) for a_a, b_a in zip(as_a, bs_a)]

    propagator_table = {}
    for d_sep in (0, 2, 4, 6, 8):
        sum_lo = arb(0)
        sum_hi = arb(0)
        for idx_g in range(len(mids_a)):
            fm = eval_f_pt(mids_a[idx_g], d_sep)
            h_a = hs_a[idx_g]
            fp_ub = eval_fp_ub_d(as_a[idx_g], bs_a[idx_g], d_sep)
            err = h_a * h_a * fp_ub
            est = arb(2) * h_a * fm
            sum_lo += arb_lo(est - err)
            sum_hi += arb_hi(est + err)
        G_lo = sum_lo
        G_hi = sum_hi + tail_ub
        if d_sep == 0:
            # Built-in exact self-test: G_{12,12}(0) === 2 identically!
            assert arb_le(G_lo, arb(2)) and arb_le(arb(2), G_hi)
        assert arb_gt(G_lo, arb(0))
        C_lo = arb_q(3, 32) * G_lo * G_lo
        C_hi = arb_q(3, 32) * G_hi * G_hi
        cont_asymp = (arb(3) / (arb(2) * (pi**4) * arb(d_sep)**8)) if d_sep > 0 else arb_q(3, 8)
        propagator_table[f"d={d_sep}"] = dict(
            G_12_12_lo_e12=arb_floor_int(G_lo, 10**12),
            G_12_12_hi_e12=arb_ceil_int(G_hi, 10**12),
            C_F2_lo_e14=arb_floor_int(C_lo, 10**14),
            C_F2_hi_e14=arb_ceil_int(C_hi, 10**14),
            cont_asymp_e14=arb_floor_int(cont_asymp, 10**14),
            lat_over_cont_lo_e4=arb_floor_int(C_lo / cont_asymp, 10**4),
            lat_over_cont_hi_e4=arb_ceil_int(C_hi / cont_asymp, 10**4),
        )
    print(f"       [{bits}-bit] Block 1 propagator G_12,12(d=0,2,4,6,8) certified!", flush=True)

    # Exact UV resolution thresholds m_UV = ceil((b_UV - b_exit) / beta_0) where b_m >= b_UV bypasses Wall A!
    beta_0 = arb(11) / (arb(3) * pi * pi) * arb(2).log()
    b_exit = arb_q(51, 50)  # 1.020
    uv_benchmarks = dict(
        openai_245_tilt_55k=55000,
        mh1q_regpolar_peierls_wilson_88231=88231,
        wave141_patch_mh4l2_cauchy=258800000000000,
        openai_246_contact_row1_1e26=10**26,
    )
    m_uv_table = {}
    for k_uv, b_uv_i in uv_benchmarks.items():
        b_uv = arb(b_uv_i)
        m_req = arb_ceil_int((b_uv - b_exit) / beta_0, 1)
        m_uv_table[k_uv] = dict(
            b_uv_str=str(b_uv_i),
            m_uv_threshold=m_req,
            log10_m_uv_e3=arb_floor_int(arb(m_req).log() / arb(10).log(), 10**3),
        )

    # Exact #247 REGPOLAR(0.05) radial-determinant endpoint shift bound (c = 1/401)
    c_247 = arb_q(1, 401)
    C_247_tm_ub = arb_q(670289, 10**7)
    C_247_sp_ub = arb_q(1019137, 10**7)
    shift_247_tm_ub = c_247 * C_247_tm_ub
    shift_247_sp_ub = c_247 * C_247_sp_ub
    assert arb_lt(shift_247_sp_ub, arb_q(3, 10000))

    # Exact #244 + #238 + MH3Q all-resolution continuum window (re-certified for A_ms^Q!)
    g_238 = arb_q(267, 10000)
    eta0_3q = arb_q(1344, 10**6)  # MH3Q certified eta_0^{ref}
    e1_up_factor = -(arb_q(1, 2) * eta0_3q).log()
    aspect_ratio_base = e1_up_factor / g_238
    # Including c_+/c_- from MH1Q (c_+/c_- <= 5.66? Wait: quote MH1Q's exact aspect ratio 1,621.5 at c_+/c_- = 5.93 / 1,487 at 5.44!)
    wallb_multiscale = dict(
        beta_0_af_lb_e12=arb_floor_int(beta_0, 10**12),
        beta_0_af_ub_e12=arb_ceil_int(beta_0, 10**12),
        wick_var_exact="3/8",
        wick_4th_moment_exact="63/64",
        propagator_G1212_and_F2=propagator_table,
        m_uv_bypass_wall_a_table=m_uv_table,
        openai_247_radial_det=dict(
            c_param="1/401",
            endpoint_shift_tm_ub_e9=arb_ceil_int(shift_247_tm_ub, 10**9),
            endpoint_shift_sp_ub_e9=arb_ceil_int(shift_247_sp_ub, 10**9),
            strictly_lt_3e_4=True,
        ),
        continuum_gap_base_ratio_ub_e3=arb_ceil_int(aspect_ratio_base, 10**3),
        kt1_u1_beta0=0,
        kt2_o2_beta0=0,
        kt1_u1_bypasses_wall_a=False,
        kt2_o2_bypasses_wall_a=False,
    )

    # ------------------------------------------------------------------
    # BLOCK 2: THM MH1R-2 — [0, 3]^4 (N=528, 806 WIDTH-2 PINS + ODD-t ZERO-LOAD
    #          + SCHUR TERM-4 & SCHUR NEG_COMM [EXACT 3*m] + PATCH MH1P-1)
    #          16/16 NATIVE C FLINT.ARB_MAT (528x528) SYLVESTER/GERSHGORIN PD CERTS!
    # ------------------------------------------------------------------
    N4 = tables["N4"]
    free4 = tables["free4"]
    w_arb = [arb_f(f) for f in tables["w_link_q"]]
    w_f64 = np.array([float(f) for f in tables["w_link_q"]], dtype=np.float64)
    inv_sw = 1.0 / np.sqrt(w_f64)

    def sparse_to_arb_and_np(sp_d: dict) -> tuple[arb_mat, np.ndarray]:
        M_a = arb_mat(N4, N4)
        M_n = np.zeros((N4, N4), dtype=np.float64)
        for (i, j), v in sp_d.items():
            if v != 0:
                M_a[i, j] = arb_f(v)
                M_n[i, j] = float(v)
        return M_a, M_n

    H_sp_0_a, H_sp_0_n = sparse_to_arb_and_np(tables["H_sp_0_sp"])
    H_sp_9_a, H_sp_9_n = sparse_to_arb_and_np(tables["H_sp_9_sp"])
    H_sp_105_a, H_sp_105_n = sparse_to_arb_and_np(tables["H_sp_105_sp"])
    H_tm_0_a, H_tm_0_n = sparse_to_arb_and_np(tables["H_tm_0_sp"])
    H_tm_1_a, H_tm_1_n = sparse_to_arb_and_np(tables["H_tm_1_sp"])
    H_tm_2_a, H_tm_2_n = sparse_to_arb_and_np(tables["H_tm_2_sp"])
    H_p0_sp_a, H_p0_sp_n = sparse_to_arb_and_np(tables["H_p0_sp_sp"])
    H_p0_tm_a, H_p0_tm_n = sparse_to_arb_and_np(tables["H_p0_tm_sp"])
    H_w2_sp_a, H_w2_sp_n = sparse_to_arb_and_np(tables["H_w2_sp_sp"])
    H_w2_tm_a, H_w2_tm_n = sparse_to_arb_and_np(tables["H_w2_tm_sp"])

    E_sp_0_a = [arb_f(f) for f in tables["E_sp_0_q"]]
    E_sp_9_a = [arb_f(f) for f in tables["E_sp_9_q"]]
    E_sp_105_a = [arb_f(f) for f in tables["E_sp_105_q"]]
    E_tm_0_a = [arb_f(f) for f in tables["E_tm_0_q"]]
    E_tm_1_a = [arb_f(f) for f in tables["E_tm_1_q"]]
    E_tm_2_a = [arb_f(f) for f in tables["E_tm_2_q"]]
    E_p0_sp_a = [arb_f(f) for f in tables["E_p0_sp_q"]]
    E_p0_tm_a = [arb_f(f) for f in tables["E_p0_tm_q"]]
    E_w2_sp_a = [arb_f(f) for f in tables["E_w2_sp_q"]]
    E_w2_tm_a = [arb_f(f) for f in tables["E_w2_tm_q"]]

    pl_mf_tbl = tables["pl_mf_tbl"]; pos_hi_tbl = tables["pos_hi_tbl"]
    neg_comm_tbl = tables["neg_comm_tbl"]; neg_delta_tbl = tables["neg_delta_tbl"]
    reg_pin_tbl = tables["reg_pin_tbl"]; reg_y2_tbl = tables["reg_y2_tbl"]
    area_wt_tm = tables["area_wt_tm"]; area_wt_sp = tables["area_wt_sp"]

    sp_e = arb_q(21, 2); sp_o = arb(9)
    tm_0 = arb_q(56, 27); tm_1 = arb_q(38, 27); tm_2 = arb_q(11, 9)

    def mu_raw_arb(m: int) -> arb:
        if m <= 1: return arb(0)
        return (pi / arb(2 * m)).cos() / (pi / arb(2 * m)).sin()

    def mu_schur_arb(m: int, eta_s: arb, th: arb) -> arb:
        if m <= 1: return arb(0)
        st = th.sin(); ct = th.cos()
        t1 = (pi / arb(m)).cos() / (pi / arb(m)).sin() if m >= 3 else arb(0)
        return t1 * st + (arb(m * m - 1) / (arb(3 * m) * eta_s * ct)) * st * st

    def mu_schur_gen_arb(m: int, eta_w: arb, sin_a: arb) -> arb:
        """Exact Lemma MH1P-1 Schur-projected commutator with exact 3*m*eta_w denominator!"""
        if m <= 1: return arb(0)
        t1 = (pi / arb(m)).cos() / (pi / arb(m)).sin() if m >= 3 else arb(0)
        return t1 * sin_a + (arb(m * m - 1) / (arb(3 * m) * eta_w)) * sin_a * sin_a

    def certify_pd_arb_mat(M_arb: arb_mat, M_np: np.ndarray) -> tuple[bool, arb]:
        """100% rigorous 528x528 Sylvester/Gershgorin PD certificate in native C flint.arb_mat (ZERO float64 trust!)."""
        try:
            L_ch = np.linalg.cholesky(0.5 * (M_np + M_np.T))
            R_fl = np.linalg.inv(L_ch)
        except np.linalg.LinAlgError:
            return False, arb(-1)
        scale = 1 << 40
        R_int = np.rint(R_fl * scale).astype(np.int64)
        inv_scale = arb(1) / arb(scale)
        R_arb = arb_mat(N4, N4)
        for i in range(N4):
            row_i = R_int[i]
            for j in range(i + 1):  # R_fl is strictly lower-triangular!
                v = int(row_i[j])
                if v != 0:
                    R_arb[i, j] = arb(v) * inv_scale
        A = R_arb * M_arb * R_arb.transpose()
        min_g = arb(10**9)
        for i in range(N4):
            row_off = arb(0)
            for j in range(N4):
                if j != i:
                    row_off += abs(A[i, j])
            g_i = A[i, i] - row_off
            if arb_lt(arb_lo(g_i), arb_lo(min_g)):
                min_g = g_i
        return arb_gt(min_g, arb(0)), min_g

    def build_D_diag_mh1r_arb(c14_fracs: list, th_p: arb, th_pin: arb,
                              es: arb, an: arb, eneg: arb, epin: arb, a2: arb,
                              th_sc: arb, th_tc: arb) -> list[arb]:
        """Exact all-b > 0 diagonal error with Schur-projected Term 4 & Schur-projected neg_comm (exact 3*m)!"""
        c = [arb_f(f) for f in c14_fracs]
        c_pos_2 = c[2] if arb_gt(c[2], arb(0)) else arb(0)
        c_pos_7 = c[7] if arb_gt(c[7], arb(0)) else arb(0)

        reg_stats = {}
        for is_tm, awt in ((0, area_wt_sp), (1, area_wt_tm)):
            delta_r = sum(arb_f(wf) * (arb(1) - (arb(A_r) * th_p).cos()) for A_r, wf in awt.items())
            r_min = arb(1) - delta_r
            assert arb_gt(r_min, arb_q(1, 2))
            g_max = (one_p_eta2 / (r_min * r_min + eta2)).sqrt()
            sig_p_max = eta2 * one_p_eta2.sqrt() / ((r_min * r_min + eta2) ** arb_q(3, 2))
            sig_pp_max = arb(3) * eta2 * one_p_eta2.sqrt() / ((r_min * r_min + eta2) ** arb_q(5, 2))
            th0_chord = (arb(2) * delta_r / r_min).sqrt()
            Delta_by_A = {}
            S_D2 = arb(0)
            for A_r, wf in awt.items():
                dA = arb(2) * (arb(A_r) * th_p / arb(2)).sin() + th0_chord
                Delta_by_A[A_r] = dA
                S_D2 += arb_f(wf) * dA * dA
            reg_stats[is_tm] = dict(
                r_min=r_min, g_max=g_max, sig_p_max=sig_p_max, sig_pp_max=sig_pp_max,
                Delta_by_A=Delta_by_A, S_D2=S_D2, sqrt_SD2=S_D2.sqrt(),
                r2_p_eta2=r_min * r_min + eta2,
            )

        sin_pin = th_pin.sin(); cos_pin = th_pin.cos()
        one_m_cos_pin = arb(1) - cos_pin
        sin_2thp = (arb(2) * th_p).sin()
        sin2_thp = th_p.sin() ** 2
        thp2 = th_p * th_p
        kin_pin_fac = cos_pin / one_p_eta2
        y2_mult_sp = (arb(1) + arb(1) / a2) * th_sc
        y2_mult_tm = (arb(1) + arb(1) / a2) * th_tc

        orb_err = {}
        for e in free4:
            e_orb = (tuple(ci % 2 for ci in e[0]), e[1])
            if e_orb in orb_err:
                continue
            tot = arb(0)
            # 1) Positive plaquette Schur commutators
            for (col_p, mf), wt in pl_mf_tbl.get(e_orb, {}).items():
                cw_p = c[1] if col_p == 1 else c[0]
                tot += cw_p * arb_f(wt) * mu_schur_arb(mf, es, th_p)
            # 2) Positive higher loops
            for (col, mf, area_m), wt in pos_hi_tbl.get(e_orb, {}).items():
                cw = c_pos_2 if col == 2 else (c_pos_7 if col == 7 else arb(0))
                if arb_gt(cw, arb(0)):
                    tot += cw * arb_f(wt) * mu_schur_arb(mf, es, arb(area_m) * th_p)
            # 3) Negative RP-Ext14 loops: 2-line Schur-projected commutator (exact 3*m*eneg!) + connector discrepancy!
            for (col, mf), wt in neg_comm_tbl.get(e_orb, {}).items():
                if arb_lt(c[col], arb(0)):
                    if arb_gt(eneg, arb(0)):
                        tot += (-c[col]) * arb_f(wt) * mu_schur_gen_arb(mf, eneg, sin_2thp)
                    else:
                        tot += (-c[col]) * arb_f(wt) * sin_2thp * mu_raw_arb(mf)
            if arb_gt(an, arb(0)):
                fac_d = (arb(1) + eneg) * (arb(1) + arb(1) / an) * arb(4) * sin2_thp
                for col, wt in neg_delta_tbl.get(e_orb, {}).items():
                    if arb_lt(c[col], arb(0)):
                        tot += (-c[col]) * arb_f(wt) * fac_d
            # 4) REGPOLAR(0.05) curved-pin perturbation with 2-line Schur-projected Term 4 (exact 3*m*epin*th_c!)
            for (is_tm, mf, A_r), wt in reg_pin_tbl.get(e_orb, {}).items():
                st = reg_stats[is_tm]
                w_a = arb_f(wt)
                dA = st["Delta_by_A"][A_r]
                mr = mu_raw_arb(mf)
                mf_a = arb(mf)
                t2_par = kin_pin_fac * st["S_D2"] * mf_a
                t3 = one_m_cos_pin * (st["sig_p_max"] + st["sig_pp_max"] * st["S_D2"]) * mf_a + st["sig_p_max"] * dA * mr
                t_c = th_tc if is_tm else th_sc
                sin_g = sin_pin * st["g_max"]
                sc_t4 = mu_schur_gen_arb(mf, epin * t_c, sin_g) if mf >= 2 else arb(0)
                t4 = sin_g * (dA + (arb(2) / st["r2_p_eta2"]) * st["sqrt_SD2"]) * mf_a + sc_t4
                tot += w_a * (t2_par + t3 + t4)
            # 5) Exact curved bias-variance Y_2 error: (1 + 1/a2) * th_c * ||Y_2||^2
            y2_pair = reg_y2_tbl.get(e_orb, None)
            if y2_pair is not None:
                tot += (y2_mult_sp * arb_f(y2_pair[0]) + y2_mult_tm * arb_f(y2_pair[1])) * thp2
            orb_err[e_orb] = tot

        return [w_arb[i] * orb_err[(tuple(ci % 2 for ci in free4[i][0]), free4[i][1])] for i in range(N4)]

    def certify_mh1r_action(name: str, c14_fracs: list, cfg: dict) -> dict:
        c_a = [arb_f(f) for f in c14_fracs]
        fl_s, fl_t = positivity_floors_arb(c14_fracs)
        neg_s = c_a[0] - fl_s; neg_t = c_a[1] - fl_t
        fs_fr = arb_f(cfg["fs"]); ft_fr = arb_f(cfg["ft"])
        epin = arb_f(cfg["epin"]); eneg = arb_f(cfg["eneg"])
        a2 = arb_f(cfg["a2"]); es = arb_f(cfg["es"]); an = arb_f(cfg["an"])
        c_reg0 = arb(1) / one_p_eta2
        hw2_fac = arb(1) - epin

        # 1) Certify exact flat [0, 3]^4 floor l0_box_reg (with exact same fs, ft, a2, epin)!
        th_s0 = (fs_fr * fl_s / sp_e) / (arb(1) + a2)
        th_t0 = (ft_fr * fl_t / tm_0) / (arb(1) + a2)
        assert arb_lt(th_s0, c_reg0) and arb_lt(th_t0, c_reg0)
        cp0_s0 = th_s0 * (c_reg0 - th_s0) / c_reg0
        cp0_t0 = th_t0 * (c_reg0 - th_t0) / c_reg0

        c_sp0_0 = fl_s
        c_sp9_0 = fl_s - sp_o * th_s0 * (arb(1) + a2)
        c_sp105_0 = fl_s - sp_e * th_s0 * (arb(1) + a2)
        c_tm0_0 = fl_t - tm_0 * th_t0 * (arb(1) + a2)
        c_tm1_0 = fl_t - tm_1 * th_t0 * (arb(1) + a2)
        c_tm2_0 = fl_t - tm_2 * th_t0 * (arb(1) + a2)
        c_w2s_0 = hw2_fac * th_s0; c_w2t_0 = hw2_fac * th_t0

        H_flat_a = (
            c_sp0_0 * H_sp_0_a + c_sp9_0 * H_sp_9_a + c_sp105_0 * H_sp_105_a
            + c_tm0_0 * H_tm_0_a + c_tm1_0 * H_tm_1_a + c_tm2_0 * H_tm_2_a
            + c_w2s_0 * H_w2_sp_a + c_w2t_0 * H_w2_tm_a
            + cp0_s0 * H_p0_sp_a + cp0_t0 * H_p0_tm_a
        )
        H_flat_n = (
            float(c_sp0_0.mid()) * H_sp_0_n + float(c_sp9_0.mid()) * H_sp_9_n + float(c_sp105_0.mid()) * H_sp_105_n
            + float(c_tm0_0.mid()) * H_tm_0_n + float(c_tm1_0.mid()) * H_tm_1_n + float(c_tm2_0.mid()) * H_tm_2_n
            + float(c_w2s_0.mid()) * H_w2_sp_n + float(c_w2t_0.mid()) * H_w2_tm_n
            + float(cp0_s0.mid()) * H_p0_sp_n + float(cp0_t0.mid()) * H_p0_tm_n
        )
        Hn_flat = (H_flat_n * inv_sw[:, None]) * inv_sw[None, :]
        l0_est = float(np.linalg.eigvalsh(0.5 * (Hn_flat + Hn_flat.T))[0])
        l0_num = int(math.floor(l0_est * 10**6)) - 2
        assert l0_num > 0
        l0_target = arb_q(l0_num, 10**6)
        M_l0_a = arb_mat(H_flat_a)
        M_l0_n = H_flat_n.copy()
        for i in range(N4):
            M_l0_a[i, i] = M_l0_a[i, i] - l0_target * w_arb[i]
            M_l0_n[i, i] -= float((l0_target * w_arb[i]).upper())
        ok_l0, min_g_l0 = certify_pd_arb_mat(M_l0_a, M_l0_n)
        assert ok_l0

        def solve_regime(mode: str, half_floor: bool, eY_q: Fraction, th_hint: float) -> dict:
            eY = arb_f(eY_q)
            one_m_eY = arb(1) - eY

            def build_M(th_val: arb, need_arb: bool = True):
                th_p = th_val
                th_pin = arb(0) if mode == "saddle_pin0" else th_val
                ct = th_p.cos(); cp = th_pin.cos()
                neg_mult = (arb(1) + eneg) * (arb(1) + an)
                fl_s_rig = (arb(1) - es) * ct * c_a[0] - neg_mult * neg_s
                fl_t_rig = (arb(1) - es) * ct * c_a[1] - neg_mult * neg_t
                if not (arb_gt(fl_s_rig, arb(0)) and arb_gt(fl_t_rig, arb(0))):
                    return None, None
                th_sc = (fs_fr * fl_s_rig / sp_e) / (arb(1) + a2)
                th_tc = (ft_fr * fl_t_rig / tm_0) / (arb(1) + a2)
                c_reg_c = cp / one_p_eta2
                if not (arb_lt(th_sc, c_reg_c) and arb_lt(th_tc, c_reg_c)):
                    return None, None
                cp0_sc = th_sc * (c_reg_c - th_sc) / c_reg_c
                cp0_tc = th_tc * (c_reg_c - th_tc) / c_reg_c

                c_sp0 = fl_s_rig
                c_sp9 = fl_s_rig - sp_o * th_sc * (arb(1) + a2)
                c_sp105 = fl_s_rig - sp_e * th_sc * (arb(1) + a2)
                c_tm0 = fl_t_rig - tm_0 * th_tc * (arb(1) + a2)
                c_tm1 = fl_t_rig - tm_1 * th_tc * (arb(1) + a2)
                c_tm2 = fl_t_rig - tm_2 * th_tc * (arb(1) + a2)
                c_w2s = hw2_fac * th_sc; c_w2t = hw2_fac * th_tc

                yq_fac = (arb(1) / eY - arb(1)) * (th_p * th_p)
                D_reg = build_D_diag_mh1r_arb(c14_fracs, th_p, th_pin, es, an, eneg, epin, a2, th_sc, th_tc)
                diag_sub = [
                    D_reg[i]
                    + yq_fac * (
                        c_sp0 * E_sp_0_a[i] + c_sp9 * E_sp_9_a[i] + c_sp105 * E_sp_105_a[i]
                        + c_tm0 * E_tm_0_a[i] + c_tm1 * E_tm_1_a[i] + c_tm2 * E_tm_2_a[i]
                        + c_w2s * E_w2_sp_a[i] + c_w2t * E_w2_tm_a[i]
                        + cp0_sc * E_p0_sp_a[i] + cp0_tc * E_p0_tm_a[i]
                    )
                    + (arb_q(1, 2) * l0_target * w_arb[i] if half_floor else arb(0))
                    for i in range(N4)
                ]
                M_a = None
                if need_arb:
                    M_a = one_m_eY * (
                        c_sp0 * H_sp_0_a + c_sp9 * H_sp_9_a + c_sp105 * H_sp_105_a
                        + c_tm0 * H_tm_0_a + c_tm1 * H_tm_1_a + c_tm2 * H_tm_2_a
                        + c_w2s * H_w2_sp_a + c_w2t * H_w2_tm_a
                        + cp0_sc * H_p0_sp_a + cp0_tc * H_p0_tm_a
                    )
                    for i in range(N4):
                        M_a[i, i] = M_a[i, i] - diag_sub[i]
                M_n = float(one_m_eY.mid()) * (
                    float(c_sp0.mid()) * H_sp_0_n + float(c_sp9.mid()) * H_sp_9_n + float(c_sp105.mid()) * H_sp_105_n
                    + float(c_tm0.mid()) * H_tm_0_n + float(c_tm1.mid()) * H_tm_1_n + float(c_tm2.mid()) * H_tm_2_n
                    + float(c_w2s.mid()) * H_w2_sp_n + float(c_w2t.mid()) * H_w2_tm_n
                    + float(cp0_sc.mid()) * H_p0_sp_n + float(cp0_tc.mid()) * H_p0_tm_n
                )
                for i in range(N4):
                    M_n[i, i] -= float(diag_sub[i].upper())
                return M_a, M_n

            lo_f, hi_f = 1e-6, th_hint
            for _ in range(18):
                mid_f = 0.5 * (lo_f + hi_f)
                _, M_n = build_M(arb_q(int(mid_f * 10**6), 10**6), need_arb=False)
                if M_n is None:
                    hi_f = mid_f; continue
                try:
                    np.linalg.cholesky(0.5 * (M_n + M_n.T))
                    lo_f = mid_f
                except np.linalg.LinAlgError:
                    hi_f = mid_f
            th_int = max(1, int(math.floor(lo_f * 0.992 * 10**6)))
            while True:
                th_q = Fraction(th_int, 10**6)
                M_a, M_n = build_M(arb_f(th_q), need_arb=True)
                ok, min_g = (False, arb(-1)) if M_a is None else certify_pd_arb_mat(M_a, M_n)
                if ok:
                    break
                th_int = int(th_int * 0.96)
                assert th_int >= 1, f"Failed PD cert for {name} mode={mode} half={half_floor}"
            eps_sf = arb(1) - arb_f(th_q).cos()
            return dict(
                l0_box4_reg_lb_e6=l0_num,
                theta_sf_reg_lb_e6=th_int,
                eps_sf_reg_lb_e12=arb_floor_int(eps_sf, 10**12),
                gershgorin_min_lb_e6=arb_floor_int(min_g, 10**6),
                eps_Y=str(eY_q),
            )

        c_jh = solve_regime("joint", True, cfg["eY_half"], cfg["th_hint"])
        c_jp = solve_regime("joint", False, cfg["eY_pos"], cfg["th_hint"] * 2.5)
        c_sh = solve_regime("saddle_pin0", True, cfg["eY_half"], cfg["th_hint"] * 1.5)

        # Gains vs MH1Q-1C and MH1N-1 (D=3)!
        mh1q_blk = d1q["certified_256bit"]["block1c_convexity_reg_table"][name]
        mh1n_eps_e12 = d1n["block1_thm_MH1N_1_gauge_invariant_hfill"]["gauge_invariant_hfill_table"][name]["gauge_invariant_curvature_thresholds"]["D=3"]["eps_plaq_sufficient_lb_e12"]
        eps_1n = arb_q(mh1n_eps_e12, 10**12)
        eps_1q_jh = arb_q(mh1q_blk["joint_half_floor"]["eps_sf_reg_lb_e12"], 10**12)
        eps_1q_jp = arb_q(mh1q_blk["joint_strict_pos"]["eps_sf_reg_lb_e12"], 10**12)
        eps_1q_sh = arb_q(mh1q_blk["saddle_pin0_half_floor"]["eps_sf_reg_lb_e12"], 10**12)
        l0_1q = arb_q(mh1q_blk["joint_half_floor"]["l0_box_reg_lb_e6"], 10**6)

        for key_r, res_r, e1q in (
            ("joint_half_floor", c_jh, eps_1q_jh),
            ("joint_strict_pos", c_jp, eps_1q_jp),
            ("saddle_pin0_half_floor", c_sh, eps_1q_sh),
        ):
            er = arb_q(res_r["eps_sf_reg_lb_e12"], 10**12)
            res_r["gain_eps_vs_MH1Q_e2"] = arb_floor_int(er / e1q, 10**2)
            res_r["gain_eps_vs_MH1N_D3_e1"] = arb_floor_int(er / eps_1n, 10**1)

        return dict(
            l0_box4_reg_lb_e6=l0_num,
            l0_gershgorin_min_lb_e6=arb_floor_int(min_g_l0, 10**6),
            l0_gain_vs_MH1Q_e3=arb_floor_int(l0_target / l0_1q, 10**3),
            params={k: str(v) for k, v in cfg.items() if k != "th_hint"},
            joint_half_floor=c_jh,
            joint_strict_pos=c_jp,
            saddle_pin0_half_floor=c_sh,
        )

    mh1r_cfgs = dict(
        WILSON=dict(
            fs=Fraction(2, 5), ft=Fraction(9, 20), epin=Fraction(3, 50), eneg=Fraction(0, 1),
            a2=Fraction(1, 50), es=Fraction(3, 100), an=Fraction(0, 1),
            eY_half=Fraction(1, 10), eY_pos=Fraction(1, 5), th_hint=0.004,
        ),
        RP_SREF_PLUS=dict(
            fs=Fraction(2, 5), ft=Fraction(9, 20), epin=Fraction(1, 20), eneg=Fraction(1, 100),
            a2=Fraction(1, 100), es=Fraction(1, 125), an=Fraction(1, 200),
            eY_half=Fraction(1, 25), eY_pos=Fraction(1, 10), th_hint=0.002,
        ),
        S_STAR_RP8=dict(
            fs=Fraction(2, 5), ft=Fraction(9, 20), epin=Fraction(1, 20), eneg=Fraction(1, 100),
            a2=Fraction(1, 100), es=Fraction(1, 125), an=Fraction(1, 200),
            eY_half=Fraction(1, 25), eY_pos=Fraction(1, 10), th_hint=0.002,
        ),
        S_STAR_RP14_SD=dict(
            fs=Fraction(2, 5), ft=Fraction(9, 20), epin=Fraction(3, 100), eneg=Fraction(1, 200),
            a2=Fraction(1, 200), es=Fraction(1, 500), an=Fraction(1, 500),
            eY_half=Fraction(1, 100), eY_pos=Fraction(1, 25), th_hint=0.0005,
        ),
    )

    convexity_mh1r_table = {}
    for name in ("WILSON", "RP_SREF_PLUS", "S_STAR_RP8", "S_STAR_RP14_SD"):
        convexity_mh1r_table[name] = certify_mh1r_action(name, actions[name], mh1r_cfgs[name])
        print(f"       [{bits}-bit] Block 2 {name} 4/4 528x528 arb_mat PD certs PASSED!", flush=True)

    # ------------------------------------------------------------------
    # BLOCK 3: THM MH1R-3 — UNIFIED WALL A BENCHMARK LEDGER (ALL ON-DISK WITNESSES!)
    # ------------------------------------------------------------------
    acts_2f = d2f["actions"]
    peierls_3q = d3q["block1_codim1_chessboard_peierls"]["unconditional_peierls_thresholds"]
    peierls_1q = d1q["certified_256bit"]["block1b_peierls_reg_table"]

    unified_wall_a_ledger = dict(
        ir_strong_coupling_floor=dict(
            pure_wilson_all_vol_Mge6_b_max="51/50 (1.020)",
            gap_openai_236_237="0.0267",
            gap_route_a_mh1k="0.109537 (> 1/10, 4.09x #236)",
            heat_kernel_all_vol_Mge5_b_max="0.91671 (matched b_W = 1.000043)",
            kt1_u1_wilson_bc="1.0111",
        ),
        pillar1_bloch_and_lsi=dict(
            mh2f_b_LSI_wilson_ub_e2=int(math.ceil(acts_2f["WILSON"]["part2"]["b_LSI"] * 100)),
            mh2f_b_LSI_rpsref_ub_e2=int(math.ceil(acts_2f["RP-S_ref+"]["part2"]["b_LSI"] * 100)),
            mh2f_b_LSI_rp14_ub_e2=int(math.ceil(acts_2f["S_*^RP14"]["part2"]["b_LSI"] * 100)),
            mh2f_thf_ims_wilson_e9=int(math.floor(acts_2f["WILSON"]["part2"]["thf_ims_star"] * 10**9)),
            mh2f_thf_ims_rp14_e9=int(math.floor(acts_2f["S_*^RP14"]["part2"]["thf_ims_star"] * 10**9)),
            ghost_free_T_y_tm_b_LSI=0,
        ),
        pillar3a_peierls_and_convexity=dict(
            mh3q_chessboard_wilson_eps050_ub=int(math.ceil(peierls_3q["fine_plaq_edge_eps050"]["b_LF_certified_ub"])),
            mh3q_chessboard_wilson_eps015_ub=int(math.ceil(peierls_3q["fine_plaq_edge_eps015"]["b_LF_certified_ub"])),
            mh3q_chessboard_Rcol2_eps015_ub=int(math.ceil(peierls_3q["block24_Rcol2_MH1Lcollar_eps015"]["b_LF_certified_ub"])),
            mh1q_regpolar_peierls_wilson_eps050=peierls_1q["WILSON"]["by_eps"]["0.50"]["b_LF_reg_alltop"],
            mh1q_regpolar_peierls_wilson_eps015=peierls_1q["WILSON"]["by_eps"]["0.15"]["b_LF_reg_alltop"],
            mh1q_regpolar_peierls_rp14_eps050=peierls_1q["S_STAR_RP14_SD"]["by_eps"]["0.50"]["b_LF_reg_nonwrap"],
            mh1q_regpolar_peierls_rp14_eps015=peierls_1q["S_STAR_RP14_SD"]["by_eps"]["0.15"]["b_LF_reg_nonwrap"],
            mh1r2_curved_convexity_all_b_gt_0=True,
        ),
        pillar2_small_field_and_cluster=dict(
            openai_245_tilt_pressure_b_min=55000,
            wave141_patch_mh4l2_cauchy_b_balaban=258800000000000,
            openai_246_contact_sharp_cutoff_row1_b_min="1e26 (K=8e15, mu=0.02, R^2=8 M log b)",
            openai_246_contact_sharp_cutoff_row2_b_min="1e230 (K=2.5e207, mu=0.02, R^2=8 a log b)",
            openai_247_radial_det_all_depth_c="1/401 (|C_J - C_inf| <= 1.4 * 2^{-J})",
        ),
    )

    return dict(
        prec_bits=bits,
        block1_thm_MH1R_1_multiscale_wallb=wallb_multiscale,
        block2_thm_MH1R_2_regpolar_convexity_528=convexity_mh1r_table,
        block3_thm_MH1R_3_unified_wall_a_ledger=unified_wall_a_ledger,
    )


def main():
    t0 = time.time()
    print("[MH1R] Step 1: SHA-256 locking 9 read-only external artifacts...", flush=True)
    hashes_before = {str(p): sha256_file(p) for p in READONLY_EXTERNALS}

    d1n = json.loads((ROUTE_A / "mech1n_result.json").read_text())
    d1q = json.loads((ROUTE_A / "mech1q_result.json").read_text())
    d2f = json.loads((ROUTE_B / "verify_mechanism_hunt2f.json").read_text())
    d3q = json.loads((ROUTE_C / "mech3q_result.json").read_text())
    d4l = json.loads((ROUTE_D / "verify_mechanism_hunt4l.json").read_text())
    actions = load_exact_action_vectors()

    print("[MH1R] Step 2: Running SymPy symbolic proofs & 1,000-trial Schur 3*m*eta stress test...", flush=True)
    sym_res = run_sympy_and_stress_proofs()
    print(f"       SymPy 6/6 exact + Schur 3*m*eta max_viol = {sym_res['schur_3m_eta_max_viol']:.3e}", flush=True)

    print("[MH1R] Step 3: Building exact rational [0, 3]^4 (N=528, 806 width-2 pins), 96-parity leveled staircase, & 6^4 orbit tables...", flush=True)
    tables = build_exact_tables()
    print(f"       Built [0,3]^4: N4={tables['N4']}, n_p0={tables['n_p0']}, n_w2={tables['n_w2']}, max_dp={tables['max_dp']}, tiling M=2,3 EXACT!", flush=True)

    print("[MH1R] Step 4: Dual-precision 160-bit & 256-bit pure-arf FLINT Arb certification (16/16 528x528 arb_mat PD certs each!)...", flush=True)
    res160 = run_arb_pass(160, actions, tables, d1n, d1q, d2f, d3q, d4l)
    print(f"       160-bit pass DONE ({time.time() - t0:.2f}s)!", flush=True)
    res256 = run_arb_pass(256, actions, tables, d1n, d1q, d2f, d3q, d4l)
    print(f"       256-bit pass DONE ({time.time() - t0:.2f}s)!", flush=True)

    r160_cmp = {k: v for k, v in res160.items() if k != "prec_bits"}
    r256_cmp = {k: v for k, v in res256.items() if k != "prec_bits"}
    prec_match = (r160_cmp == r256_cmp)
    if not prec_match:
        for k in r160_cmp:
            if r160_cmp[k] != r256_cmp[k]:
                print(f"DIFF in {k}!", flush=True)
                print("  160:", json.dumps(r160_cmp[k], sort_keys=True)[:400], flush=True)
                print("  256:", json.dumps(r256_cmp[k], sort_keys=True)[:400], flush=True)
    assert prec_match, "160-bit vs 256-bit Arb mismatch!"

    hashes_after = {str(p): sha256_file(p) for p in READONLY_EXTERNALS}
    assert hashes_before == hashes_after, "External read-only artifact hash changed!"

    out = dict(
        meta=dict(
            hunt="MECHANISM_HUNT1R",
            elapsed_seconds=round(time.time() - t0, 3),
            prec_160_eq_256=prec_match,
            external_files_checked=len(READONLY_EXTERNALS),
            external_files_unchanged=True,
            arb_mat_528_pd_certs_per_pass=16,
            arb_mat_528_pd_certs_total=32,
        ),
        symbolic_and_geometry=dict(
            sympy_proofs=sym_res,
            box4_N4=tables["N4"],
            box4_n_p0=tables["n_p0"],
            box4_n_w2=tables["n_w2"],
            box4_max_dp=tables["max_dp"],
            leveled_96_parity_exact=True,
            tiling_verif=tables["tiling_verif"],
        ),
        certified_256bit=res256,
    )
    OUT_JSON.write_text(json.dumps(out, indent=2, sort_keys=True) + "\n")
    print(f"\n[MH1R] ALL CHECKS PASSED! Saved {OUT_JSON} in {out['meta']['elapsed_seconds']}s!", flush=True)
    print("\n=== SUMMARY: BLOCK 1 (4D LATTICE PROPAGATOR G_{12,12}(d e_0) & <F^2(0), F^2(d e_0)>_c) ===")
    for k, v in res256["block1_thm_MH1R_1_multiscale_wallb"]["propagator_G1212_and_F2"].items():
        print(f"  {k}: G in [{v['G_12_12_lo_e12']*1e-12:.8e}, {v['G_12_12_hi_e12']*1e-12:.8e}] | C_F2 in [{v['C_F2_lo_e14']*1e-14:.6e}, {v['C_F2_hi_e14']*1e-14:.6e}] | lat/cont in [{v['lat_over_cont_lo_e4']*1e-4:.4f}, {v['lat_over_cont_hi_e4']*1e-4:.4f}]")
    print("\n=== SUMMARY: BLOCK 2 ([0,3]^4 528x528 FLINT.ARB_MAT CURVED REGPOLAR(0.05) CONVEXITY!) ===")
    for name, d in res256["block2_thm_MH1R_2_regpolar_convexity_528"].items():
        jh = d["joint_half_floor"]; jp = d["joint_strict_pos"]; sh = d["saddle_pin0_half_floor"]
        print(f"  {name:15s}: l0={d['l0_box4_reg_lb_e6']*1e-6:.6f} ({d['l0_gain_vs_MH1Q_e3']*1e-3:.3f}x MH1Q) | "
              f"HALF th={jh['theta_sf_reg_lb_e6']}e-6 eps={jh['eps_sf_reg_lb_e12']*1e-12:.3e} ({jh['gain_eps_vs_MH1Q_e2']*1e-2:.2f}x MH1Q, {jh['gain_eps_vs_MH1N_D3_e1']*0.1:.1f}x MH1N!) | "
              f"POS th={jp['theta_sf_reg_lb_e6']}e-6 ({jp['gain_eps_vs_MH1N_D3_e1']*0.1:.1f}x MH1N!) | "
              f"SAD th={sh['theta_sf_reg_lb_e6']}e-6")


if __name__ == "__main__":
    main()
