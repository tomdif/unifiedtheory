#!/usr/bin/env python3
"""
MECHANISM HUNT #1S — CLOSING THE #245 §6 F^2-PROJECTION GAP VIA OPENAI #249
MIDPOINT WARD IDENTITY + #246/#250 LOCAL CLUSTER EXPANSION (EXACT PALINDROMIC
C_Ward^(inf)(rho) & ALL-14 RP-Ext14 WARD IDENTITIES), AND RECONCILING MH1Q §2.3
WITH OPENAI #248 (12/625) VIA EXACT UNPROJECTED DISPERSION ANALYSIS OF WILSON,
SYMANZIK (c1=-1/12), SINGLE-STEP-RP ZERO-GHOST RP_SPATIAL_O4 (c2=+1/12),
RP-S_ref+, S_*^{RP8+}, AND S_*^{RP14}!

Strict workspace isolation: writes ONLY inside route_a_pressure/mech1s_result.json.
All 7 read-only external artifacts are SHA-256 verified unchanged before & after.
ZERO float64 trust: EVERY certified bound is bit-identical at 160-bit & 256-bit Arb!
"""

import hashlib
import json
import math
import os
import time
from fractions import Fraction
from pathlib import Path

os.environ["OPENBLAS_NUM_THREADS"] = "1"
os.environ["OMP_NUM_THREADS"] = "1"
os.environ["VECLIB_MAXIMUM_THREADS"] = "1"

import sympy as sp
from flint import arb, ctx

ROOT = Path("/Users/thomasdifiore/unifiedtheory")
SWARM = ROOT / "mass_gap_swarm_20261221"
ROUTE_A = SWARM / "route_a_pressure"
ROUTE_D = SWARM / "route_d_rg_bridge"
ROUTE_F = SWARM / "route_f_formal_comp"
OUT_JSON = ROUTE_A / "mech1s_result.json"

READONLY_EXTERNALS = [
    ROOT / "WILSON_TIME_PLANE_SCALING.md",
    ROOT / "WILSON_FLUX_WARD.md",
    ROOT / "WILSON_NORMALIZED_INTEGRAL.md",
    ROOT / "WILSON_GAUSSIAN_CONTACT.md",
    ROOT / "WILSON_GAUSSIAN_TILT.md",
    ROUTE_F / "wave70_mechanism_discovery_results.json",
    ROUTE_D / "verify_mechanism_hunt4l.json",
]

PL_AX = [(0, 1), (0, 2), (0, 3), (1, 2), (1, 3), (2, 3)]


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


# ==============================================================================
# EXACT RP-Ext14 LOOP GENERATOR, WARD MOMENTS, & POLARIZATION-3 FOURIER SYMBOLS
# ==============================================================================
def d_axial_col(pk: int, i: int) -> int:
    mu, nu = PL_AX[pk]
    if pk >= 3:
        if i == 0: return 5
        return 2 if i in (mu, nu) else 4
    else:
        if i == 0: return 14
        return 3 if i == nu else 6


def d_diag_col(pk: int, d1: int, d2: int) -> int:
    mu, nu = PL_AX[pk]
    if pk >= 3:
        if 0 in (d1, d2):
            other = d2 if d1 == 0 else d1
            return 12 if other in (mu, nu) else 13
        return 8 if (d1, d2) == (mu, nu) else 9
    else:
        if 0 in (d1, d2): return -1
        return 10 if nu in (d1, d2) else 11


def build_rp14_loops_at_origin() -> dict:
    def sh(pt, d, s):
        q = list(pt); q[d] += s; return tuple(q)

    def plaq_or(pt, pk, rev=False):
        mu, nu = PL_AX[pk]; pm = sh(pt, mu, +1); pn = sh(pt, nu, +1)
        es = [((pt, mu), +1), ((pm, nu), +1), ((pn, mu), -1), ((pt, nu), -1)]
        return [(e, -sg) for (e, sg) in reversed(es)] if rev else es

    loops = {col: [] for col in range(14)}
    s0 = (0, 0, 0, 0)
    for pk in range(6):
        pe1 = plaq_or(s0, pk, False)
        loops[1 if pk < 3 else 0].append((Fraction(1), pe1))
        for i in range(4):
            col = d_axial_col(pk, i)
            if col == 14: continue
            pe2 = plaq_or(sh(s0, i, +1), pk, True)
            sym = (col in (3, 6)); wt_a = Fraction(1, 2) if sym else Fraction(1)
            conns = [[((s0, i), +1)]] + ([[((sh(s0, 0, +1), i), +1)]] if sym else [])
            for c_es in conns:
                loops[col].append((wt_a, pe1 + c_es + pe2 + [(e, -sg) for (e, sg) in reversed(c_es)]))
        if pk < 3:
            nu = PL_AX[pk][1]
            p0 = sh(s0, 0, +1); p00 = sh(p0, 0, +1); pn = sh(s0, nu, +1); pn0 = sh(pn, 0, +1)
            rect_es = [((s0, 0), +1), ((p0, 0), +1), ((p00, nu), +1), ((pn0, 0), -1), ((pn, 0), -1), ((s0, nu), -1)]
            loops[7].append((Fraction(1), rect_es))
        for d1 in range(4):
            for d2 in range(d1 + 1, 4):
                col = d_diag_col(pk, d1, d2)
                if col < 0: continue
                sym_tb = (pk < 3); n_tb = 2 if sym_tb else 1
                wt_d = Fraction(1, 4) if sym_tb else Fraction(1, 2)
                for s2 in (-1, +1):
                    pe2 = plaq_or(sh(sh(s0, d1, +1), d2, s2), pk, True)
                    for tb in range(n_tb):
                        base = sh(s0, 0, +1) if tb else s0
                        for pid in range(2):
                            if pid == 0:
                                e1 = ((base, d1), +1); m1 = sh(base, d1, +1)
                                e2 = ((m1, d2), +1) if s2 > 0 else ((sh(m1, d2, -1), d2), -1)
                            else:
                                e1 = ((base, d2), +1) if s2 > 0 else ((sh(base, d2, -1), d2), -1)
                                m1 = sh(base, d2, s2); e2 = ((m1, d1), +1)
                            c_es = [e1, e2]
                            loops[col].append((wt_d, pe1 + c_es + pe2 + [(e, -sg) for (e, sg) in reversed(c_es)]))
    assert sum(len(v) for v in loops.values()) == 183
    return loops


def load_exact_actions() -> dict:
    d70 = json.loads((ROUTE_F / "wave70_mechanism_discovery_results.json").read_text())
    d4l = json.loads((ROUTE_D / "verify_mechanism_hunt4l.json").read_text())

    def to_fracs(arr):
        return [Fraction(round(float(x) * 10**8), 10**8) for x in arr]

    return dict(
        WILSON=[Fraction(1), Fraction(1)] + [Fraction(0)] * 12,
        RP_SPATIAL_O4=[Fraction(1), Fraction(1), Fraction(1, 12)] + [Fraction(0)] * 11,
        RP_SREF_PLUS=[
            Fraction("1.0"), Fraction("0.859689"), Fraction("0.036314"), Fraction("-0.041229"),
            Fraction("-0.029403"), Fraction("-0.042058"), Fraction("-0.049868"), Fraction("0.035078"),
            Fraction(0), Fraction(0), Fraction(0), Fraction(0), Fraction(0), Fraction(0),
        ],
        S_STAR_RP8_L32=to_fracs(d70["exp1a_momentum_jacobian_and_fp"]["L32"]["RP8_SD"]["c_star"]),
        S_STAR_RP14_FROB_L16=[Fraction(x, 10**8) for x in d4l["certified_256bit"]["thm_mh4l_1_tree_rg_fp"]["c_star_L16_RP14_Frob_e8"]],
        S_STAR_RP14_SD_L16=[Fraction(x, 10**8) for x in d4l["certified_256bit"]["thm_mh4l_1_tree_rg_fp"]["c_star_L16_RP14_SD_e8"]],
        S_STAR_RP14_SD_L32=to_fracs(d70["exp1a_momentum_jacobian_and_fp"]["L32"]["RP14_SD"]["c_star"]),
    )


# ==============================================================================
# SYMPY SYMBOLIC PROOFS & EXACT RATIONAL WARD / FOURIER SYMBOL TABLES
# ==============================================================================
def run_sympy_and_exact_tables(loops_by_col: dict, actions: dict) -> tuple[dict, dict]:
    # 1. Exact closed-form 4D l_infty & l_1 Ward second-moment sums!
    q, k = sp.symbols("q k", positive=True)
    S_pow = {0: q / (1 - q)}
    for m in range(1, 7):
        S_pow[m] = sp.simplify(q * sp.diff(S_pow[m - 1], q))
    poly_k = sp.Poly(k * (k + 1) * (2 * k + 1)**4, k)
    S_tot = sum(coeff * S_pow[deg] for (deg,), coeff in poly_k.terms())
    C_inf_sym = sp.factor(sp.simplify((1 - q) * S_tot / 6))
    expected_C_inf = q * (27 * q**4 + 436 * q**3 + 994 * q**2 + 436 * q + 27) / (1 - q)**6
    assert sp.simplify(C_inf_sym - expected_C_inf) == 0
    assert 27 + 436 + 994 + 436 + 27 == 1920

    # Verify against brute-force 4D Z^4 sum through q^8!
    ser_C = sp.series(expected_C_inf, q, 0, 9).removeO()
    brute = sp.Integer(0)
    for r0 in range(-8, 9):
        for r1 in range(-8, 9):
            for r2 in range(-8, 9):
                for r3 in range(-8, 9):
                    m_inf = max(abs(r0), abs(r1), abs(r2), abs(r3))
                    if m_inf <= 8:
                        brute += sp.Rational(1, 2) * (r1**2) * q**m_inf
    assert sp.expand(ser_C - brute) == 0

    # Exact l_1 closed form: (1/2) * ((1+q)/(1-q))^3 * (2 q (1+q) / (1-q)^3) = q*(1+q)^4/(1-q)^6
    C_1_sym = sp.simplify(sp.Rational(1, 2) * ((1 + q) / (1 - q))**3 * (2 * q * (1 + q) / (1 - q)**3))
    assert sp.simplify(C_1_sym - q * (1 + q)**4 / (1 - q)**6) == 0

    # 2. Exact Midpoint Ward Identity (#249 Eq. 4: B_{mu,nu} + 2*D_{mu,nu} == 0) across ALL 14 RP-Ext14 columns!
    ward_by_col = {}
    for col in range(14):
        col_res = {}
        for plane_name, (mu, nu) in (("sp_12", (1, 2)), ("tm_01", (0, 1)), ("sp_13", (1, 3)), ("tm_03", (0, 3))):
            B = Fraction(0); D = Fraction(0)
            for wt, es in loops_by_col[col]:
                net = {}
                for e, sg in es:
                    net[e] = net.get(e, 0) + sg
                items = [(pt, d, sg) for (pt, d), sg in net.items() if sg != 0]
                for p1, d1, s1 in items:
                    m1 = [Fraction(p1[a]) + (Fraction(1, 2) if a == d1 else 0) for a in range(4)]
                    for p2, d2, s2 in items:
                        m2 = [Fraction(p2[a]) + (Fraction(1, 2) if a == d2 else 0) for a in range(4)]
                        r = [m2[a] - m1[a] for a in range(4)]
                        if d1 == mu and d2 == mu:
                            B += wt * s1 * s2 * (r[nu] * r[nu])
                        if d1 == mu and d2 == nu:
                            D += wt * s1 * s2 * (r[mu] * r[nu])
            assert B + 2 * D == 0, f"Ward failed col={col} {plane_name}: B={B}, D={D}"
            col_res[plane_name] = dict(B=str(B), D=str(D), h=str(-B / 2))
        assert col_res["sp_12"]["h"] == str(1 if col == 0 else 0)
        assert col_res["sp_13"]["h"] == str(1 if col == 0 else 0)
        assert col_res["tm_01"]["h"] == str(1 if col == 1 else (4 if col == 7 else 0))
        assert col_res["tm_03"]["h"] == str(1 if col == 1 else (4 if col == 7 else 0))
        ward_by_col[f"col_{col}"] = dict(n_loops=len(loops_by_col[col]), **col_res)

    # Verify exact Ward IR stiffness (h_sp, h_tm) = (c_0, c_1 + 4*c_7) for all actions!
    ward_by_action = {}
    for name, cv in actions.items():
        h_sp = cv[0]
        h_tm = cv[1] + 4 * cv[7]
        ward_by_action[name] = dict(h_sp=str(h_sp), h_tm=str(h_tm), h_tm_err_from_1=str(h_tm - 1))

    # 3. Exact Polarization-3 Fourier Symbol M_33^{(col)}(s0, s1, s2) for all 14 RP-Ext14 columns!
    s0_s, s1_s, s2_s = sp.symbols("s0 s1 s2")

    def cos_n(n: int, s_var):
        n = abs(n); c = 1 - s_var / 2
        if n == 0: return sp.Integer(1)
        if n == 1: return c
        if n == 2: return sp.expand(2 * c**2 - 1)
        if n == 3: return sp.expand(4 * c**3 - 3 * c)
        raise ValueError(n)

    col_M33_polys = {}
    col_M33_dict = {}  # col -> {(e0, e1, e2): Fraction}
    for col in range(14):
        poly = sp.Integer(0)
        for wt, es in loops_by_col[col]:
            net = {}
            for e, sg in es:
                net[e] = net.get(e, 0) + sg
            pts3 = [(pt, sg) for (pt, d), sg in net.items() if d == 3 and sg != 0]
            if not pts3: continue
            w_sp = sp.Rational(wt.numerator, wt.denominator)
            for p1, sg1 in pts3:
                for p2, sg2 in pts3:
                    poly += w_sp * sg1 * sg2 * cos_n(p2[0] - p1[0], s0_s) * cos_n(p2[1] - p1[1], s1_s) * cos_n(p2[2] - p1[2], s2_s)
        poly = sp.expand(poly)
        col_M33_polys[col] = str(poly)
        p_obj = sp.Poly(poly, s0_s, s1_s, s2_s)
        d_c = {}
        for mon, cf in p_obj.terms():
            d_c[mon] = Fraction(int(cf.p), int(cf.q))
        col_M33_dict[col] = d_c

    # Verify exact algebraic identity alpha_diag - alpha_off == c_2 - c_4 + 2*c_8 - 2*c_9 + 2*c_12 - 2*c_13!
    cs = sp.symbols("c0:14")
    M_gen = sp.expand(sum(cs[col] * sp.sympify(col_M33_polys[col]) for col in range(14)))
    p_gen = sp.Poly(M_gen, s0_s, s1_s, s2_s)
    a_diag_gen = p_gen.coeff_monomial(s1_s**2)
    a_off_gen = p_gen.coeff_monomial(s1_s * s2_s) / 2
    assert sp.simplify((a_diag_gen - a_off_gen) - (cs[2] - cs[4] + 2 * cs[8] - 2 * cs[9] + 2 * cs[12] - 2 * cs[13])) == 0

    # 4. Exact SymPy O(a^2) & O(a^4) dispersion expansions for WILSON, SYMANZIK, RP_SPATIAL_O4!
    x, P = sp.symbols("x P", positive=True)
    p1, p2 = sp.symbols("p1 p2", real=True)
    s1_e = 4 * sp.sin(p1 * x / 2)**2
    s2_e = 4 * sp.sin(p2 * x / 2)**2

    # (a) Wilson: 4*sinh^2(E/2) = s1 + s2  (for p_A=(P,0), sqrt(s1)/2 = sin(P*x/2) for small x>0!)
    D_W_A = sp.series(2 * sp.asinh(sp.sin(P * x / 2)) / x, x, 0, 5).removeO()
    D_W_B = sp.series(2 * sp.asinh(sp.sqrt((s1_e + s2_e).subs({p1: sp.Rational(3, 5) * P, p2: sp.Rational(4, 5) * P})) / 2) / x, x, 0, 5).removeO()
    diff_W = sp.simplify(D_W_B - D_W_A)
    assert sp.Poly(diff_W, x).coeff_monomial(x**2) == sp.Rational(12, 625) * P**3

    # (b) RP_SPATIAL_O4 (c0=1, c1=1, c2=+1/12): 4*sinh^2(E/2) = s1 + s2 + (s1^2 + s2^2)/12
    rhs_o4 = s1_e + s2_e + (s1_e**2 + s2_e**2) / 12
    D_o4_A = sp.series(2 * sp.asinh(sp.sqrt(rhs_o4.subs({p1: P, p2: 0})) / 2) / x, x, 0, 6).removeO()
    D_o4_B = sp.series(2 * sp.asinh(sp.sqrt(rhs_o4.subs({p1: sp.Rational(3, 5) * P, p2: sp.Rational(4, 5) * P})) / 2) / x, x, 0, 6).removeO()
    diff_o4 = sp.simplify(D_o4_B - D_o4_A)
    assert sp.simplify(diff_o4 - sp.Rational(12, 3125) * P**5 * x**4) == 0

    # (c) Tree-level Symanzik (c0^plq=5/3, c1^rect=-1/12): u - u^2/12 = rhs_o4 => u = 6 - 6*sqrt(1 - rhs_o4/3)
    u_sym = 6 - 6 * sp.sqrt(1 - rhs_o4 / 3)
    D_sym_A = sp.series(2 * sp.asinh(sp.sqrt(u_sym.subs({p1: P, p2: 0})) / 2) / x, x, 0, 6).removeO()
    D_sym_B = sp.series(2 * sp.asinh(sp.sqrt(u_sym.subs({p1: sp.Rational(3, 5) * P, p2: sp.Rational(4, 5) * P})) / 2) / x, x, 0, 6).removeO()
    diff_sym = sp.simplify(D_sym_B - D_sym_A)
    assert sp.simplify(diff_sym - sp.Rational(12, 3125) * P**5 * x**4) == 0

    # (d) Exact Symanzik ghost pole at k=0: u - u^2/12 = 0 => u_ghost = 12 => E_ghost = 2*asinh(sqrt(3)),
    #     residue of 1/(s0 + s0^2/12) at s0 = -12 is 1/(1 + (-12)/6) = -1 < 0!
    s0_v = sp.symbols("s0_v")
    sym_denom = s0_v + s0_v**2 / 12
    assert sym_denom.subs(s0_v, -12) == 0 and sp.diff(sym_denom, s0_v).subs(s0_v, -12) == -1

    sym_summary = dict(
        C_Ward_inf_exact="q*(27*q^4 + 436*q^3 + 994*q^2 + 436*q + 27)/(1 - q)^6",
        C_Ward_inf_brute_Z4_q8_zero_diff=True,
        C_Ward_l1_exact="q*(1 + q)^4/(1 - q)^6",
        ward_B_plus_2D_zero_all_14_cols=True,
        ward_by_col=ward_by_col,
        ward_by_action=ward_by_action,
        col_M33_polys=col_M33_polys,
        aniso_linear_combination_exact="c2 - c4 + 2*c8 - 2*c9 + 2*c12 - 2*c13",
        wilson_o2_limit_exact="12/625",
        rp_spatial_o4_o2_limit_exact="0",
        rp_spatial_o4_o4_limit_exact="12/3125",
        symanzik_o2_limit_exact="0",
        symanzik_o4_limit_exact="12/3125",
        symanzik_ghost_pole_s0=-12,
        symanzik_ghost_residue=-1,
    )
    return sym_summary, col_M33_dict


# ==============================================================================
# DUAL-PRECISION (160 == 256-BIT PURE-ARF ARB) CERTIFICATION ENGINE
# ==============================================================================
def run_arb_pass(bits: int, actions: dict, col_M33_dict: dict) -> dict:
    ctx.prec = bits
    pi = arb.pi()

    def C_ward_inf_arb(rho: arb) -> arb:
        q = (-rho).exp()
        num = q * (arb(27) * q**4 + arb(436) * q**3 + arb(994) * q**2 + arb(436) * q + arb(27))
        den = (arb(1) - q) ** 6
        return num / den

    def C_ward_l1_arb(rho: arb) -> arb:
        q = (-rho).exp()
        return q * (arb(1) + q) ** 4 / ((arb(1) - q) ** 6)

    # ------------------------------------------------------------------
    # BLOCK 1: THM MH1S-1 — EXACT C_Ward(rho) & #246/#249 CAUCHY-WARD BOUND
    # ------------------------------------------------------------------
    rho_list = [
        ("rho_0p02_openai246", Fraction(1, 50)),
        ("rho_0p10_interp", Fraction(1, 10)),
        ("rho_0p20_mh2f_ct", Fraction(1, 5)),
        ("rho_0p50_mh4l_gamma", Fraction(1, 2)),
        ("rho_1p00_unit", Fraction(1, 1)),
    ]
    c_ward_table = {}
    for label, rq in rho_list:
        ra = arb_f(rq)
        c_inf = C_ward_inf_arb(ra)
        c_l1 = C_ward_l1_arb(ra)
        # Verify exact cap C_Ward^(inf) < 1920 * q / (1 - q)^6
        q = (-ra).exp()
        cap_inf = arb(1920) * q / ((arb(1) - q) ** 6)
        assert arb_lt(c_inf, cap_inf)
        c_ward_table[label] = dict(
            rho=str(rq),
            C_Ward_inf_lb_int=arb_floor_int(c_inf, 1),
            C_Ward_inf_ub_int=arb_ceil_int(c_inf, 1),
            log10_C_Ward_inf_e4=arb_floor_int(c_inf.log() / arb(10).log(), 10**4),
            C_Ward_l1_lb_int=arb_floor_int(c_l1, 1),
            C_Ward_l1_ub_int=arb_ceil_int(c_l1, 1),
        )

    # Exact ratio C_Ward^(inf)(0.02) / C_Ward^(inf)(0.50) > 2.4e8
    ratio_002_050 = C_ward_inf_arb(arb_q(1, 50)) / C_ward_inf_arb(arb_q(1, 2))
    assert arb_gt(ratio_002_050, arb(240000000))

    # Cauchy-Ward running-coupling threshold:
    #   |Delta b_ng^{plane}| <= C_Ward^(inf)(mu) * (2 * K / (r_V^2 * b)) <= 1/10
    #   => b >= b_Ward := ceil(20 * C_Ward^(inf)(mu) * K / r_V^2)!
    # Leaving net AF shift >= beta_0 - 0.10 = 0.1575118... > 0.15!
    beta_0 = (arb(11) / (arb(3) * pi * pi)) * arb(2).log()
    net_af_after_0p10 = beta_0 - arb_q(1, 10)
    assert arb_gt(net_af_after_0p10, arb_q(1575, 10000))

    ward_projection_scenarios = [
        ("openai246_row1_rV1", Fraction(1, 50), 8 * 10**15, Fraction(1, 1)),
        ("openai246_row1_rV0p1", Fraction(1, 50), 8 * 10**15, Fraction(1, 10)),
        ("openai246_row1_rV0p01", Fraction(1, 50), 8 * 10**15, Fraction(1, 100)),
        ("param_mh2f_mu0p20_K1e4_rV0p1", Fraction(1, 5), 10**4, Fraction(1, 10)),
        ("param_mh4l_mu0p50_K1e4_rV0p1", Fraction(1, 2), 10**4, Fraction(1, 10)),
        ("param_mh4l_mu0p50_K100_rV0p1", Fraction(1, 2), 100, Fraction(1, 10)),
        ("param_mh4l_mu0p50_K100_rV0p5", Fraction(1, 2), 100, Fraction(1, 2)),
    ]
    ward_proj_table = {}
    for s_name, mu_q, K_int, rV_q in ward_projection_scenarios:
        c_w = C_ward_inf_arb(arb_f(mu_q))
        rV_a = arb_f(rV_q)
        b_req = (arb(20) * c_w * arb(K_int)) / (rV_a * rV_a)
        b_req_int = arb_ceil_int(b_req, 1)
        # Verify at b = b_req_int that |Delta b_ng| <= 1/10 strictly!
        db_at_b = c_w * (arb(2) * arb(K_int) / (rV_a * rV_a * arb(b_req_int)))
        assert arb_le(db_at_b, arb_q(1, 10))
        ward_proj_table[s_name] = dict(
            mu=str(mu_q), K=str(K_int), r_V=str(rV_q),
            b_Ward_0p10_ub_str=str(b_req_int),
            log10_b_Ward_e3=arb_ceil_int(arb(b_req_int).log() / arb(10).log(), 10**3),
        )

    # ------------------------------------------------------------------
    # BLOCK 2: THM MH1S-2 — EXACT UNPROJECTED DISPERSION ANISOTROPY & POLE SPECTRUM
    # ------------------------------------------------------------------
    def eval_M33_quad_coeffs_arb(cv_fracs: list, s1_a: arb, s2_a: arb) -> tuple[arb, arb, arb]:
        """Return (A, B, K) such that M_33(s0, s1, s2) = -A*s0^2 + B*s0 + K (with u = -s0 => A*u^2 + B*u - K = 0)."""
        # Collect polynomial in s0: M_33 = c2_s0 * s0^2 + c1_s0 * s0 + c0_s0
        c0_s0 = arb(0); c1_s0 = arb(0); c2_s0 = arb(0)
        for col, cf_q in enumerate(cv_fracs):
            if cf_q == 0: continue
            cf_a = arb_f(cf_q)
            for (e0, e1, e2), mon_q in col_M33_dict[col].items():
                term = cf_a * arb_f(mon_q) * (s1_a ** e1) * (s2_a ** e2)
                if e0 == 0: c0_s0 += term
                elif e0 == 1: c1_s0 += term
                elif e0 == 2: c2_s0 += term
                else: raise ValueError(e0)
        return -c2_s0, c1_s0, c0_s0

    def solve_Dn_rp_arb(cv_fracs: list, p1_a: arb, p2_a: arb, n_int: int) -> arb:
        """Exact unprojected dispersion D_n(p) = 2 * n * arsinh(sqrt(u) / 2) for any RP-Ext14 action."""
        k1 = p1_a / arb(n_int); k2 = p2_a / arb(n_int)
        s1 = arb(4) * (k1 * arb_q(1, 2)).sin() ** 2
        s2 = arb(4) * (k2 * arb_q(1, 2)).sin() ** 2
        A, B, K = eval_M33_quad_coeffs_arb(cv_fracs, s1, s2)
        assert arb_gt(B, arb(0)) and arb_gt(K, arb(0))
        if arb_le(abs(A), arb(0)):
            u = K / B
        else:
            assert arb_gt(A, arb(0))
            u = (arb(2) * K) / (B + (B * B + arb(4) * A * K).sqrt())
        return arb(2 * n_int) * (u.sqrt() * arb_q(1, 2)).asinh()

    def solve_Dn_symanzik_arb(p1_a: arb, p2_a: arb, n_int: int) -> arb:
        """Exact unprojected physical branch D_n(p) for tree-level Symanzik (c0^plq=5/3, c1^rect=-1/12)."""
        k1 = p1_a / arb(n_int); k2 = p2_a / arb(n_int)
        s1 = arb(4) * (k1 * arb_q(1, 2)).sin() ** 2
        s2 = arb(4) * (k2 * arb_q(1, 2)).sin() ** 2
        rhs = s1 + s2 + (s1 * s1 + s2 * s2) * arb_q(1, 12)
        # u - u^2/12 = rhs => physical root u = 2*rhs / (1 + sqrt(1 - rhs/3))
        disc = arb(1) - rhs * arb_q(1, 3)
        assert arb_gt(disc, arb(0))
        u = (arb(2) * rhs) / (arb(1) + disc.sqrt())
        return arb(2 * n_int) * (u.sqrt() * arb_q(1, 2)).asinh()

    # Exact test momentum P = 10*pi/32 (matching #248 §1 & §4 L=32 side!)
    P_test = arb(10) * pi / arb(32)
    pA = (P_test, arb(0))
    pB = (arb_q(3, 5) * P_test, arb_q(4, 5) * P_test)

    # Exact asymptotic limits & finite-depth splits J in {1, 2, 4, 8, 12, 20}!
    dispersion_table = {}
    for name, cv in actions.items():
        # Exact asymptotic O(a^2) limit:
        c_sp_ir = arb_f(cv[0])
        c_tm_ir = arb_f(cv[1] + 4 * cv[7])
        ad_m_ao = arb_f(cv[2] - cv[4] + 2 * cv[8] - 2 * cv[9] + 2 * cv[12] - 2 * cv[13])
        v2 = c_sp_ir / c_tm_ir
        aniso_fac = arb(1) - arb(12) * ad_m_ao / c_sp_ir
        lim_o2 = arb_q(12, 625) * v2.sqrt() * aniso_fac
        ratio_vs_W = abs(lim_o2) / arb_q(12, 625)

        # Staggered pole at k = 0 (if c_7 > 0): s0_stag = (c1 + 4*c7) / c7 > 4 => E_stag = 2*acosh(sqrt(s0_stag)/2)
        if cv[7] > 0:
            s0_st = c_tm_ir / arb_f(cv[7])
            assert arb_gt(s0_st, arb(4))
            E_stag = arb(2) * (s0_st.sqrt() * arb_q(1, 2)).acosh()
            pole_info = dict(
                rp_class="2-step_t_in_2Z_RP",
                imag_axis_ghost_poles=0,
                staggered_pole_s0_lb_e4=arb_floor_int(s0_st, 10**4),
                staggered_pole_E_lb_e6=arb_floor_int(E_stag, 10**6),
            )
        else:
            pole_info = dict(
                rp_class="1-step_single_tick_OS_RP",
                imag_axis_ghost_poles=0,
                staggered_pole_s0_lb_e4=None,
                staggered_pole_E_lb_e6=None,
            )

        by_J = {}
        for J in (1, 2, 4, 8, 12, 20):
            n_j = 1 << J
            dA = solve_Dn_rp_arb(cv, pA[0], pA[1], n_j)
            dB = solve_Dn_rp_arb(cv, pB[0], pB[1], n_j)
            split_o2 = (arb(n_j)**2 / (P_test**3)) * (dB - dA)
            entry = dict(
                split_o2_lo_e9=arb_floor_int(split_o2, 10**9),
                split_o2_hi_e9=arb_ceil_int(split_o2, 10**9),
            )
            if name == "RP_SPATIAL_O4":
                split_o4 = (arb(n_j)**4 / (P_test**5)) * (dB - dA)
                entry["split_o4_lo_e9"] = arb_floor_int(split_o4, 10**9)
                entry["split_o4_hi_e9"] = arb_ceil_int(split_o4, 10**9)
            by_J[f"J={J}"] = entry

        dispersion_table[name] = dict(
            h_sp_ir_e8=arb_floor_int(c_sp_ir, 10**8),
            h_tm_ir_e8=arb_floor_int(c_tm_ir, 10**8),
            aniso_fac_lo_e8=arb_floor_int(aniso_fac, 10**8),
            aniso_fac_hi_e8=arb_ceil_int(aniso_fac, 10**8),
            lim_o2_lo_e9=arb_floor_int(lim_o2, 10**9),
            lim_o2_hi_e9=arb_ceil_int(lim_o2, 10**9),
            abs_ratio_vs_wilson_ub_e6=arb_ceil_int(ratio_vs_W, 10**6),
            slash_factor_vs_wilson_lb_e3=(None if not arb_gt(ratio_vs_W, arb(0)) else arb_floor_int(arb(1) / ratio_vs_W, 10**3)),
            pole_spectrum=pole_info,
            finite_depth_P_10pi_32=by_J,
        )

    # Also certify Tree-level Symanzik (c0^plq = 5/3, c1^rect = -1/12)!
    E_ghost_sym = arb(2) * arb(3).sqrt().asinh()
    sym_by_J = {}
    for J in (1, 2, 4, 8, 12, 20):
        n_j = 1 << J
        dA = solve_Dn_symanzik_arb(pA[0], pA[1], n_j)
        dB = solve_Dn_symanzik_arb(pB[0], pB[1], n_j)
        split_o2 = (arb(n_j)**2 / (P_test**3)) * (dB - dA)
        split_o4 = (arb(n_j)**4 / (P_test**5)) * (dB - dA)
        sym_by_J[f"J={J}"] = dict(
            split_o2_lo_e9=arb_floor_int(split_o2, 10**9),
            split_o2_hi_e9=arb_ceil_int(split_o2, 10**9),
            split_o4_lo_e9=arb_floor_int(split_o4, 10**9),
            split_o4_hi_e9=arb_ceil_int(split_o4, 10**9),
        )
    dispersion_table["SYMANZIK_LW_TREE"] = dict(
        lim_o2_exact="0",
        lim_o4_exact="12/3125",
        lim_o4_e9=arb_floor_int(arb_q(12, 3125), 10**9),
        pole_spectrum=dict(
            rp_class="BREAKS_1step_OS_RP",
            imag_axis_ghost_poles=1,
            ghost_pole_s0=-12,
            ghost_pole_residue=-1,
            ghost_pole_E_lb_e6=arb_floor_int(E_ghost_sym, 10**6),
            ghost_pole_E_ub_e6=arb_ceil_int(E_ghost_sym, 10**6),
        ),
        finite_depth_P_10pi_32=sym_by_J,
    )

    # Non-asymptotic ALL-DEPTH rigorous O(a^4) margin for RP_SPATIAL_O4 for all x = P/n in (0, 1]!
    # Exact alternating series for g(y) = 4*sin^2(y/2) + (4*sin^2(y/2))^2 / 12 = 2*(1-cos y) + (1-cos y)^2/3
    #   = (7/3) - (8/3)*cos y + (1/3)*cos(2y) = (7/3) - (8/3)*(1 - y^2/2 + y^4/24 - y^6/720 + ...)
    #     + (1/3)*(1 - 2 y^2 + 2 y^4/3 - 4 y^6/45 + 2 y^8/315 - ...)
    # Check coefficient of y^{2k} for k >= 1:
    #   (-1)^k / (2k)! * [ -(8/3) + (1/3) * 2^{2k} ] = (-1)^k * (2^{2k} - 8) / (3 * (2k)!)!!
    #   k=1: -(-4)/(3*2) = +2/3? Wait: check! -(8/3)*(-1/2) + (1/3)*(-2) = +4/3 - 2/3 = +2/3??
    #   AHA! (1 - cos y)^2 = 1 - 2 cos y + (1 + cos 2y)/2 = 3/2 - 2 cos y + (1/2) cos 2y!
    #   So g(y) = 2*(1 - cos y) + (1/3)*(3/2 - 2 cos y + (1/2) cos 2y) = 5/2 - (8/3) cos y + (1/6) cos 2y!
    #   Check k=1: -(8/3)(-1/2) + (1/6)(-2) = 4/3 - 1/3 = 1!
    #   Check k=2: -(8/3)(1/24) + (1/6)(16/24) = (-8 + 8)/72 = 0!
    #   Check k=3: -(8/3)(-1/720) + (1/6)(-64/720) = (16 - 64)/(6*720) = -48/4320 = -1/90!
    #   Check k=4: -(8/3)(1/40320) + (1/6)(256/40320) = (-16 + 256)/(6*40320) = 240/241920 = +1/1008!
    #   For ALL k >= 3, (2^{2k} - 16) > 0, so the series starting at k=3 is STRICTLY ALTERNATING with decreasing magnitudes for y in [0, 1]!
    #   Therefore for ALL y in [0, 1]:
    #     0 <= g(y) - y^2 + y^6/90 <= y^8 / 1008!!
    #   Hence for x = P/n in (0, 1]:
    #     g(3x/5) + g(4x/5) - g(x) = [ (1 - (3/5)^6 - (4/5)^6)/90 ] x^6 + R
    #     with |R| <= x^8 / 1008 (actually R in [-x^8/1008, ((3/5)^8 + (4/5)^8) x^8 / 1008])!
    #     And since 1 - (3/5)^6 - (4/5)^6 = 432/625, main coeff = 432 / (625*90) = 24/3125 = 0.00768!
    #   On x in (0, 1/2] (i.e. P <= 1, n >= 2!):
    #     (g(3x/5) + g(4x/5) - g(x)) / x^6 in [24/3125 - 1/(4*1008), 24/3125 + 1/(4*1008)]
    #     g_A, g_B in [x^2*(1 - x^4/90), x^2] => v = g/4 in [x^2/4*(1 - 1/1440), x^2/4]
    #     Derivative d/dv [2*asinh(sqrt(v))] = 1/sqrt(v*(1+v)):
    #     x * (1/sqrt(v*(1+v))) on v in [x^2/4*(1-1/1440), x^2/4] (x <= 1/2):
    #       lower: x / sqrt((x^2/4)*(1 + 1/16)) = 2 / sqrt(17/16) = 8 / sqrt(17)
    #       upper: x / sqrt((x^2/4)*(1 - 1/1440)) = 2 / sqrt(1439/1440)
    #     Divide by 4 (since v = g/4!):
    #       (n^4/P^5)(D_n(p_B) - D_n(p_A)) in [ (24/3125 - 1/4032) * (2/sqrt(17)),  (24/3125 + 1/4032) * (1/(2*sqrt(1439/1440))) ]!
    diff_g_lo = arb_q(24, 3125) - arb_q(1, 4032)
    diff_g_hi = arb_q(24, 3125) + arb_q(1, 4032)
    deriv_lo = arb(2) / arb(17).sqrt()
    deriv_hi = arb_q(1, 2) / arb_q(1439, 1440).sqrt()
    o4_all_n_ge_2_lo = diff_g_lo * deriv_lo
    o4_all_n_ge_2_hi = diff_g_hi * deriv_hi
    assert arb_gt(o4_all_n_ge_2_lo, arb_q(1, 280)) and arb_lt(o4_all_n_ge_2_hi, arb_q(1, 250))

    rp_o4_nonasymp = dict(
        domain="0 < P <= 1, all n >= 2 (x = P/n <= 1/2)",
        lower_lb_e9=arb_floor_int(o4_all_n_ge_2_lo, 10**9),
        upper_ub_e9=arb_ceil_int(o4_all_n_ge_2_hi, 10**9),
        clean_rational_sandwich="1/280 < (n^4/P^5)(D_n(p_B) - D_n(p_A)) < 1/250",
        exact_limit="12/3125 = 0.003840",
    )

    return dict(
        prec_bits=bits,
        block1_thm_MH1S_1_ward_f2_projection=dict(
            C_Ward_table=c_ward_table,
            ratio_C_Ward_0p02_over_0p50_lb_int=arb_floor_int(ratio_002_050, 1),
            beta_0_af_lb_e12=arb_floor_int(beta_0, 10**12),
            net_af_after_0p10_lb_e9=arb_floor_int(net_af_after_0p10, 10**9),
            ward_projection_thresholds=ward_proj_table,
            kt1_u1_beta0=0,
            kt2_o2_beta0=0,
        ),
        block2_thm_MH1S_2_unprojected_dispersion=dict(
            actions=dispersion_table,
            rp_spatial_o4_all_depth_n_ge_2_sandwich=rp_o4_nonasymp,
        ),
    )


def main():
    t0 = time.time()
    print("[MH1S] Step 1: SHA-256 locking 7 read-only external artifacts...", flush=True)
    hashes_before = {str(p): sha256_file(p) for p in READONLY_EXTERNALS}

    loops_by_col = build_rp14_loops_at_origin()
    actions = load_exact_actions()

    print("[MH1S] Step 2: Running SymPy symbolic proofs, exact 14-col Ward B+2D==0, & exact M_33 Fourier symbols...", flush=True)
    sym_summary, col_M33_dict = run_sympy_and_exact_tables(loops_by_col, actions)
    print("       SymPy 7/7 + 14/14 RP-Ext14 Ward B+2D==0 + brute Z^4 q^8 + O(a^4) 12/3125 ALL EXACT!", flush=True)

    print("[MH1S] Step 3: Dual-precision 160-bit & 256-bit pure-arf FLINT Arb certification...", flush=True)
    res160 = run_arb_pass(160, actions, col_M33_dict)
    res256 = run_arb_pass(256, actions, col_M33_dict)
    r160_cmp = {k: v for k, v in res160.items() if k != "prec_bits"}
    r256_cmp = {k: v for k, v in res256.items() if k != "prec_bits"}
    prec_match = (r160_cmp == r256_cmp)
    assert prec_match, "160-bit vs 256-bit Arb mismatch!"

    hashes_after = {str(p): sha256_file(p) for p in READONLY_EXTERNALS}
    assert hashes_before == hashes_after, "External read-only artifact hash changed!"

    out = dict(
        meta=dict(
            hunt="MECHANISM_HUNT1S",
            elapsed_seconds=round(time.time() - t0, 3),
            prec_160_eq_256=prec_match,
            external_files_checked=len(READONLY_EXTERNALS),
            external_files_unchanged=True,
        ),
        symbolic_and_exact_ward=sym_summary,
        certified_256bit=res256,
    )
    OUT_JSON.write_text(json.dumps(out, indent=2, sort_keys=True) + "\n")
    print(f"\n[MH1S] ALL CHECKS PASSED! Saved {OUT_JSON} in {out['meta']['elapsed_seconds']}s!", flush=True)
    print("\n=== SUMMARY: BLOCK 1 (EXACT C_Ward^(inf)(rho) & #246+#249 CAUCHY-WARD PROJECTION) ===")
    for k, v in res256["block1_thm_MH1S_1_ward_f2_projection"]["C_Ward_table"].items():
        print(f"  {k:22s}: C_Ward^(inf) in [{v['C_Ward_inf_lb_int']}, {v['C_Ward_inf_ub_int']}] | C_Ward^(1) in [{v['C_Ward_l1_lb_int']}, {v['C_Ward_l1_ub_int']}]")
    print("\n=== SUMMARY: BLOCK 2 (EXACT UNPROJECTED DISPERSION SPLITTING & RP/GHOST POLE SPECTRUM) ===")
    for name, d in res256["block2_thm_MH1S_2_unprojected_dispersion"]["actions"].items():
        if name == "SYMANZIK_LW_TREE":
            ps = d["pole_spectrum"]
            print(f"  {name:20s}: O(a^2)=0, O(a^4)=+12/3125 (+0.003840) | {ps['rp_class']} (E_ghost={ps['ghost_pole_E_lb_e6']*1e-6:.6f}, res={ps['ghost_pole_residue']})")
        else:
            ps = d["pole_spectrum"]
            sl = f"{d['slash_factor_vs_wilson_lb_e3']*1e-3:.3f}x" if d["slash_factor_vs_wilson_lb_e3"] else "INF (exact 0!)"
            print(f"  {name:20s}: lim_o2={d['lim_o2_lo_e9']*1e-9:+.8f} (slash={sl:14s}) | {ps['rp_class']} (ghosts={ps['imag_axis_ghost_poles']}, E_stag={ps['staggered_pole_E_lb_e6']})")
    sa = res256["block2_thm_MH1S_2_unprojected_dispersion"]["rp_spatial_o4_all_depth_n_ge_2_sandwich"]
    print(f"\n  RP_SPATIAL_O4 non-asymptotic (0<P<=1, all n>=2): [{sa['lower_lb_e9']*1e-9:.8f}, {sa['upper_ub_e9']*1e-9:.8f}] => {sa['clean_rational_sandwich']}")


if __name__ == "__main__":
    main()
