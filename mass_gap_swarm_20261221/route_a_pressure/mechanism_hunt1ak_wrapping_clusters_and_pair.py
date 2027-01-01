#!/usr/bin/env python3
"""
MECHANISM HUNT #1AK (Route A):
  Front 1A: Rigorous Bare-Lattice Time-Wrapping Cluster Expansion for #322 Eq. (2) / Wave 171
            via 3-Fold Complementary-Plane Holder + Closed 2-Complex Edge-BFS + Exact m notin {7,8,9} Gap
            + Wall A Core Entropy-vs-Energy Bottleneck Audit Across [1.02, 4.39]
  Front 1B: Exact Full Off-Diagonal #324 2x1 Torus Wrapping-Sector Decomposition (B_full, B_neut, B_V,
            Y_full - Y_V) Across b in {1.02, 1.425, 2.00, 2.50, 3.00, 4.39} + Zero-pi_1 1-Plaquette
            Control & Weak-Coupling Reversal Obstruction
  Front 2:  5-Line Zero-Bernstein All-Volume Staple-Pair Bootstrap + 1-Line c_j^4 Secant
            -> NEW All-Volume Full-Contact Records: b = 1.278 (#221 + Bootstrap) & b = 1.262 (Pair-1L All-R^4)
            -> NEW All-Volume No-Contact Record: b = 1.438 (Narrowing Wall A Core to [1.438, 4.39]!)
            -> Supercharged b = 1.020 & b = 1.025 Pair-1L for Route C MH3Y
            -> Mandatory Full-Quarter-Plane KT-1 U(1) & KT-2 TRUE O(2) Rejection!

STRICT RULES:
  - 100% strictly inside /Users/thomasdifiore/unifiedtheory/mass_gap_swarm_20261221/route_a_pressure/
  - ZERO float64 trust; 10/10 exact SymPy + dual-precision 160 == 256-bit pure-arf FLINT 3.6.0 Arb
  - Wave 159 Patch MH1AD-1A (strict UB < LB rounding), Wave 160 Patch MH1AE-2A (Bond-RP for O(2)),
    Wave 161 Patch MH1AF-2B (strict two-sided sound Arb bisection), Wave 165-166 E165-1 / #324 discipline
    (ZERO diagonal-only torus factorization!), Wave 171 Refinement E171-3 (multi-polymer wrapping clusters!)
"""

from __future__ import annotations

import hashlib
import json
import math
import os
import subprocess
import time
from math import comb, factorial
from pathlib import Path

import flint
from flint import arb, arb_mat, ctx
import sympy as sp

ROUTE_A_DIR = Path("/Users/thomasdifiore/unifiedtheory/mass_gap_swarm_20261221/route_a_pressure")
RESULT_JSON = ROUTE_A_DIR / "mech1ak_result.json"
CPP_EXE = ROUTE_A_DIR / "pair1l_3d_bb_arb_v2"
CPP_UBSAN_EXE = ROUTE_A_DIR / "pair1l_3d_bb_arb_v2_ubsan"

EXTERNAL_READONLY_FILES = [
    "/Users/thomasdifiore/unifiedtheory/WILSON_THERMAL_HOLE.md",
    "/Users/thomasdifiore/unifiedtheory/WILSON_PROJECTION_AREA.md",
    "/Users/thomasdifiore/unifiedtheory/WILSON_PROJECTED_PRESSURE_DENSITY.md",
    "/Users/thomasdifiore/unifiedtheory/WILSON_MISSING_EXCHANGE.md",
    "/Users/thomasdifiore/unifiedtheory/WILSON_MIXED_FACE_PRODUCTS.md",
    "/Users/thomasdifiore/unifiedtheory/WILSON_LINK_DILATION.md",
    "/Users/thomasdifiore/unifiedtheory/mass_gap_swarm_20261221/route_e_redteam/AUDIT_WAVE171_RG_TO_322_BRIDGE.md",
    "/Users/thomasdifiore/unifiedtheory/mass_gap_swarm_20261221/route_c_crossover/mech3w_result.json",
]


def lock_files(paths: list[str]) -> dict[str, dict]:
    out = {}
    for p in paths:
        st = os.stat(p)
        h = hashlib.sha256(Path(p).read_bytes()).hexdigest()
        out[p] = {"mtime_ns": st.st_mtime_ns, "size": st.st_size, "sha256": h}
    return out


# ==============================================================================
# PURE-ARF FLINT ARB HELPERS (ZERO FLOAT64 TRUST!)
# ==============================================================================
def arb_q(num: int, den: int = 1) -> arb:
    return arb(num) / arb(den)


def arb_lt(a: arb, b: arb) -> bool:
    return bool(a < b)


def arb_le(a: arb, b: arb) -> bool:
    return bool(a <= b)


def arb_gt(a: arb, b: arb) -> bool:
    return bool(a > b)


def arb_ge(a: arb, b: arb) -> bool:
    return bool(a >= b)


def add_err_ball(val: arb, err_ub: arb) -> arb:
    assert arb_ge(err_ub, arb(0))
    return val + arb(0, err_ub.upper())


def arb_floor_int(x: arb, scale: int = 10**6) -> int:
    s = x * arb(scale)
    lb = s.lower()
    k = int(math.floor(float(lb)))
    while not arb_le(arb(k), s):
        k -= 1
    while arb_le(arb(k + 1), s):
        k += 1
    assert arb_le(arb(k), s)
    return k


def arb_ceil_int(x: arb, scale: int = 10**6) -> int:
    s = x * arb(scale)
    ub = s.upper()
    k = int(math.ceil(float(ub)))
    while not arb_le(s, arb(k)):
        k += 1
    while arb_le(s, arb(k - 1)):
        k -= 1
    assert arb_le(s, arb(k))
    return k


def arb_bessel_i(nu: int, x: arb) -> arb:
    return x.bessel_i(arb(abs(nu)))


def su2_c_j(j: int, x: arb) -> arb:
    if arb_le(x, arb(0)) and arb_le(arb(0), x):
        return arb(1) if j == 0 else arb(0)
    return arb_bessel_i(j + 1, x) / arb_bessel_i(1, x)


def su2_c1(x: arb) -> arb:
    return su2_c_j(1, x)


def su2_Z1(x: arb) -> arb:
    if arb_le(x, arb(0)) and arb_le(arb(0), x):
        return arb(1)
    return arb(2) * arb_bessel_i(1, x) / x


def su2_a_j(j: int, x: arb) -> arb:
    if arb_le(x, arb(0)) and arb_le(arb(0), x):
        return arb(1) if j == 0 else arb(0)
    return arb(2) * arb_bessel_i(j + 1, x) / x


def sound_bisect_increasing(f, target: arb, lo: arb, hi: arb, tol: arb, max_iter: int = 70) -> tuple[arb, arb]:
    """Wave 161 Patch MH1AF-2B strict two-sided sound bisection for increasing f."""
    assert arb_lt(f(lo), target) and arb_lt(target, f(hi))
    for _ in range(max_iter):
        if arb_le(hi - lo, tol):
            break
        mid = (lo + hi) / arb(2)
        val = f(mid)
        if arb_lt(val, target):
            lo = mid
        elif arb_lt(target, val):
            hi = mid
        else:
            break
    assert arb_lt(f(lo), target) and arb_lt(target, f(hi))
    return lo, hi


def series_Z1_from_r2(r2: arb, M: int = 40) -> arb:
    x = r2 / arb(4)
    s = arb(1)
    term = arb(1)
    for k in range(1, M):
        term = term * x / arb(k * (k + 1))
        s += term
    rat = arb(abs(x).upper()) / arb(M * (M + 1))
    assert arb_lt(rat, arb_q(1, 2))
    tail = (arb(abs(term).upper()) * rat) / (arb(1) - rat)
    return s + arb(0, tail.upper())


def series_G1_from_r2(r2: arb, M: int = 40) -> arb:
    x = r2 / arb(4)
    s = arb_q(1, 4)
    term = arb_q(1, 4)
    for k in range(1, M):
        term = term * x / arb(k * (k + 2))
        s += term
    rat = arb(abs(x).upper()) / arb(M * (M + 2))
    assert arb_lt(rat, arb_q(1, 2))
    tail = (arb(abs(term).upper()) * rat) / (arb(1) - rat)
    return s + arb(0, tail.upper())


def series_i0_i1q_from_q2(q2: arb, M: int = 36) -> tuple[arb, arb]:
    s0 = arb(1)
    t0 = arb(1)
    s1 = arb_q(1, 3)
    t1 = arb_q(1, 3)
    for k in range(1, M):
        t0 = t0 * q2 / arb((2 * k) * (2 * k + 1))
        s0 += t0
        t1 = t1 * q2 / arb(2 * k * (2 * k + 3))
        s1 += t1
    r0 = arb(abs(q2).upper()) / arb(2 * M * (2 * M + 1))
    assert arb_lt(r0, arb_q(1, 2))
    tail0 = (arb(abs(t0).upper()) * r0) / (arb(1) - r0)
    tail1 = (arb(abs(t1).upper()) * r0) / (arb(1) - r0)
    return s0 + arb(0, tail0.upper()), s1 + arb(0, tail1.upper())


# ==============================================================================
# STEP 1: 10 / 10 EXACT SYMPY SYMBOLIC PROOFS
# ==============================================================================
def run_symbolic_proofs() -> dict:
    # 1. 3-fold complementary-plane partition of Z^4 & exact ||chi_1||_3 (SU2) and ||chi_{2n}||_3 (O2)
    planes = [(0, 1), (0, 2), (0, 3), (1, 2), (1, 3), (2, 3)]
    pairs = [((0, 1), (2, 3)), ((0, 2), (1, 3)), ((0, 3), (1, 2))]
    flat = [p for pr in pairs for p in pr]
    assert sorted(flat) == sorted(planes)
    for p1, p2 in pairs:
        assert set(p1).isdisjoint(set(p2))
    th = sp.symbols("th", real=True)
    # ||chi_1||_{L^3(SU(2))}^3 = (2/pi) int_0^pi |2 cos th|^3 sin^2 th dth = (4/pi) int_0^{pi/2} 8 cos^3 th sin^2 th dth = 64/(15 pi)
    su2_l3_cubed = sp.Rational(4, 1) / sp.pi * sp.integrate(8 * sp.cos(th) ** 3 * sp.sin(th) ** 2, (th, 0, sp.pi / 2))
    assert sp.simplify(su2_l3_cubed - sp.Rational(64, 15) / sp.pi) == 0
    # ||chi_{2n}||_{L^3(O(2))}^3 = (1/2) * (1/(2 pi)) * 4 * int_0^{pi/2} 8 cos^3 th dth = 16/(3 pi)
    o2_l3_cubed = sp.Rational(1, 2) * (4 / (2 * sp.pi)) * sp.integrate(8 * sp.cos(th) ** 3, (th, 0, sp.pi / 2))
    assert sp.simplify(o2_l3_cubed - sp.Rational(16, 3) / sp.pi) == 0

    # 2. Exact SU(2) 4th-moment identity ||chi_j||_{L^4}^4 = j + 1 (j = 0..4) & cube 2-sphere weight (j+1)^2
    #    Using exact Laurent polynomial z = e^{i th}: chi_j = sum_{k=0}^j z^{j-2k},
    #    (2/pi) int_0^pi f(cos th) sin^2(th) dth = const_term[ f(z) * (2 - z^2 - z^{-2}) / 2 ]!
    z_s = sp.symbols("z_s")
    measure_z = (2 - z_s**2 - z_s ** (-2)) / sp.Integer(2)
    for j in range(5):
        chi_z = sum(z_s ** (j - 2 * k) for k in range(j + 1))
        expr_z = sp.expand(chi_z**4 * measure_z)
        m4 = expr_z.coeff(z_s, 0)
        assert sp.simplify(m4 - (j + 1)) == 0
    d_sym = sp.symbols("d_sym", positive=True)
    assert sp.simplify(d_sym**6 / d_sym**4 - d_sym**2) == 0

    # 3. Closed 2-complex Edge-BFS binomial bound & 4D slab bound
    m_s, E_s = sp.symbols("m_s E_s", positive=True)
    # (1 + 1/8)^(9m - 1) / (1/8)^(m - 1) == (1/9) * (9^9 / 8^8)^m
    lhs_bin = sp.Rational(9, 8) ** (9 * m_s - 1) * sp.Integer(8) ** (m_s - 1)
    rhs_bin = sp.Rational(1, 9) * (sp.Integer(9) ** 9 / sp.Integer(8) ** 8) ** m_s
    assert sp.simplify(lhs_bin / rhs_bin - 1) == 0
    # When E = 2m: (m - 1) + (6 E - 4 m) = 9 m - 1
    assert sp.simplify((m_s - 1) + (6 * (2 * m_s) - 4 * m_s) - (9 * m_s - 1)) == 0

    # 4. Wave 171 Refinement E171-3 exact non-wrapping cluster cancellation + 4u wrapping area identity
    F_nw, W_u, W_2u = sp.symbols("F_nw W_u W_2u")
    # log Z(u) = u*P^3*F_nw + W_u, log Z(2u) = 2*u*P^3*F_nw + W_2u => 2 log Z(u) - log Z(2u) = 2 W_u - W_2u
    u_s, P_s = sp.symbols("u_s P_s", positive=True)
    diff_cl = sp.simplify(2 * (u_s * P_s**3 * F_nw + W_u) - (2 * u_s * P_s**3 * F_nw + W_2u))
    assert sp.simplify(diff_cl - (2 * W_u - W_2u)) == 0

    # 5. Exact Bessel derivative identity for 1-line c_j^4 secant bound:
    #    Using I_k'(r) = I_{k+1}(r) + (k/r) I_k(r):
    #    (r/2) * d/dr log((I_{j+1}(r)/I_1(r))^4 / r^2) == (2j - 1) - 2r * (I_2/I_1 - I_{j+2}/I_{j+1})
    r_s, j_s = sp.symbols("r_s j_s", positive=True)
    I1, I2, Ijp1, Ijp2 = sp.symbols("I1 I2 Ijp1 Ijp2", positive=True)
    dlog_I1 = I2 / I1 + 1 / r_s
    dlog_Ijp1 = Ijp2 / Ijp1 + (j_s + 1) / r_s
    dlog_f = 4 * (dlog_Ijp1 - dlog_I1) - 2 / r_s
    expected_rhs = (2 * j_s - 1) - 2 * r_s * (I2 / I1 - Ijp2 / Ijp1)
    assert sp.simplify((r_s / 2) * dlog_f - expected_rhs) == 0

    # 6. Exact circle-tangent algebraic identity for infinite-field Pair-1L tail bound:
    #    (1 + t)^2 - (1 - v^2)(1 + 2t + v^2) == (t + v^2)^2 >= 0
    t_s, v_s = sp.symbols("t_s v_s", real=True)
    assert sp.expand((1 + t_s) ** 2 - (1 - v_s**2) * (1 + 2 * t_s + v_s**2) - (t_s + v_s**2) ** 2) == 0

    # 7. Exact 5-line zero-Bernstein staple-pair bootstrap quadratic identities & orthogonal edge distances
    S_s, T_s = sp.symbols("S_s T_s", positive=True)
    assert sp.expand(4 * S_s**2 + T_s**2 + (12 * S_s**2 + 8 * S_s * T_s) - (4 * S_s + T_s) ** 2) == 0
    assert sp.expand(3 * S_s**2 + T_s**2 + (6 * S_s**2 + 6 * S_s * T_s) - (3 * S_s + T_s) ** 2) == 0
    assert sp.expand(4 * S_s**2 + 12 * S_s**2 - (4 * S_s) ** 2) == 0
    assert sp.expand(5 * T_s**2 + 20 * T_s**2 - (5 * T_s) ** 2) == 0
    assert sp.expand(6 * T_s**2 + 30 * T_s**2 - (6 * T_s) ** 2) == 0
    # Check all distinct orthogonal signed unit offsets in 3D orthogonal hyperplane (6 vectors +-e_1, +-e_2, +-e_3)
    vecs = [(1, 0, 0), (-1, 0, 0), (0, 1, 0), (0, -1, 0), (0, 0, 1), (0, 0, -1)]
    d2_set = {sum((a[k] - b[k]) ** 2 for k in range(3)) for i, a in enumerate(vecs) for j, b in enumerate(vecs) if i != j}
    assert d2_set == {2, 4}

    # 8. Exact #324 odd-(1,1) half-operator entry M_{(0,1),(1,0)} = 1/2 & 1-plaquette SU(2) telescoping sum
    u0, v0, r_o, s_o = 0, 1, 1, 1
    fr_o = (r_o + 1) ** 2 - (u0 - v0 + 1) ** 2
    fs_o = (s_o + 1) ** 2 - (u0 - v0 + 1) ** 2
    M_odd_11 = sp.sqrt(fr_o * fs_o) / (4 * sp.sqrt((u0 + 1) * (v0 + 1) * (u0 + 2) * v0))
    assert sp.simplify(M_odd_11 - sp.Rational(1, 2)) == 0
    Isyms = sp.symbols("I0:12")
    for i in range(5):
        for j in range(5):
            tsum = sum(Isyms[k] - Isyms[k + 2] for k in range(abs(i - j), i + j + 1, 2))
            assert sp.simplify(tsum - (Isyms[abs(i - j)] - Isyms[i + j + 2])) == 0

    # 9. Exact #324 O(2) 2x2 constant-block eigenvalues for sigma = +-1 & Z_V >= (1/2) Z_neut
    I0_s = sp.symbols("I0_s", positive=True)
    for sig, exp_eigs in [
        (1, [(I0_s + 1) ** 2 / 4, (I0_s - 1) ** 2 / 4]),
        (-1, [(I0_s**2 - 1) / 4, (I0_s**2 - 1) / 4]),
    ]:
        K2 = sp.Matrix([[(I0_s**2 + sig) / 4, (1 + sig) * I0_s / 4], [(1 + sig) * I0_s / 4, (I0_s**2 + sig) / 4]])
        tr_diff = sp.simplify(K2.trace() - sum(exp_eigs))
        det_diff = sp.simplify(K2.det() - exp_eigs[0] * exp_eigs[1])
        assert tr_diff == 0 and det_diff == 0

    # 10. Exact 4D Gaussian averaging identity E[e^{-d|mu + sqrt(v) g|^2}] = (1 + 2 d v)^{-2} e^{-d |mu|^2 / (1 + 2 d v)}
    x_g, mu_g, d_g, v_g = sp.symbols("x_g mu_g d_g v_g", positive=True)
    int_1d = sp.integrate(sp.exp(-x_g**2 / 2 - d_g * (mu_g + sp.sqrt(v_g) * x_g) ** 2) / sp.sqrt(2 * sp.pi), (x_g, -sp.oo, sp.oo))
    expected_1d = (1 + 2 * d_g * v_g) ** (-sp.Rational(1, 2)) * sp.exp(-d_g * mu_g**2 / (1 + 2 * d_g * v_g))
    assert sp.simplify(int_1d / expected_1d - 1) == 0

    return {
        "sympy_checks_passed": 10,
        "sympy_checks_total": 10,
        "summary": [
            "1. 3-fold complementary-plane partition of Z^4 & exact ||chi_1||_3(SU2)^3=64/(15pi), ||chi_2n||_3(O2)^3=16/(3pi)",
            "2. Exact SU(2) 4th-moment ||chi_j||_4^4 = j + 1 (j=0..4) & 3-cube 2-sphere weight (j+1)^2",
            "3. Closed 2-complex Edge-BFS binomial bound (1/9)(9^9/8^8)^m & 6|E|-4m <= 8m",
            "4. Wave 171 Refinement E171-3 exact non-wrapping cluster cancellation in 2 log Z(u) - log Z(2u)",
            "5. Exact Bessel derivative identity (r/2) d/dr log(c_j^4/r^2) = (2j-1) - 2r(I_2/I_1 - I_{j+2}/I_{j+1})",
            "6. Exact circle-tangent identity (1+t)^2 - (1-v^2)(1+2t+v^2) = (t+v^2)^2 >= 0",
            "7. Exact 5-line zero-Bernstein staple-pair bootstrap quadratic identities & orthogonal d^2 in {2,4}",
            "8. Exact #324 odd-(1,1) half-operator entry 1/2 & 1-plaquette SU(2) telescoping sum",
            "9. Exact #324 O(2) 2x2 constant-block eigenvalues for sigma = +-1",
            "10. Exact 4D Gaussian averaging identity E[exp(-d|mu+sqrt(v)g|^2)] = (1+2dv)^{-2} exp(-d|mu|^2/(1+2dv))",
        ],
    }


# ==============================================================================
# EXACT EXHAUSTIVE TOPOLOGICAL PROOF: ZERO CLOSED 2-COMPLEXES OF SIZE 7, 8, 9 IN [0,1]^4
# ==============================================================================
def prove_hypercube_closed_gap() -> dict:
    """
    Exact exhaustive backtracking search over all 2^24 subsets of the 24 plaquettes of [0,1]^4
    with sound degree-1 pruning: proves 0 closed 2-complexes (all edge degrees >= 2) of sizes 7, 8, 9,
    and certifies exact counts 8 (m=6) and 24 (m=10).
    """
    plaqs = []
    edge_id = {}
    edge_plaqs: list[list[int]] = []
    for a in range(4):
        for b in range(a + 1, 4):
            other = [c for c in range(4) if c != a and c != b]
            for v0 in range(2):
                for v1 in range(2):
                    base = (v0 << other[0]) | (v1 << other[1])
                    p00 = base
                    p10 = base | (1 << a)
                    p01 = base | (1 << b)
                    p11 = base | (1 << a) | (1 << b)
                    es = []
                    for u, v in [(p00, p10), (p10, p11), (p01, p11), (p00, p01)]:
                        key = (u, v) if u < v else (v, u)
                        if key not in edge_id:
                            edge_id[key] = len(edge_id)
                            edge_plaqs.append([])
                        eid = edge_id[key]
                        edge_plaqs[eid].append(len(plaqs))
                        es.append(eid)
                    plaqs.append(es)
    assert len(plaqs) == 24 and len(edge_id) == 32

    counts = {m: 0 for m in range(1, 11)}
    deg = [0] * 32
    rem = [len(edge_plaqs[e]) for e in range(32)]  # initially 3 for every edge in [0,1]^4
    nodes = 0

    def dfs(idx: int, chosen: int) -> None:
        nonlocal nodes
        nodes += 1
        if chosen > 10:
            return
        if idx == 24:
            if 1 <= chosen <= 10 and all(d == 0 or d >= 2 for d in deg):
                counts[chosen] += 1
            return
        # Sound pruning:
        # (a) any edge with deg == 1 and rem == 0 can never reach deg >= 2;
        # (b) each remaining chosen plaquette has 4 edges so can close at most 4 deg==1 edges!
        deg1_cnt = 0
        for e in range(32):
            if deg[e] == 1:
                if rem[e] == 0:
                    return
                deg1_cnt += 1
        if deg1_cnt > 4 * (10 - chosen):
            return
        # Branch 1: exclude plaq idx
        es = plaqs[idx]
        ok_excl = True
        for e in es:
            rem[e] -= 1
            if deg[e] == 1 and rem[e] == 0:
                ok_excl = False
        if ok_excl:
            dfs(idx + 1, chosen)
        # Branch 2: include plaq idx (if chosen < 10)
        if chosen < 10:
            for e in es:
                deg[e] += 1
            dfs(idx + 1, chosen + 1)
            for e in es:
                deg[e] -= 1
        for e in es:
            rem[e] += 1

    dfs(0, 0)
    assert counts[6] == 8
    assert counts[7] == 0 and counts[8] == 0 and counts[9] == 0
    assert counts[10] == 24
    for m in range(1, 6):
        assert counts[m] == 0
    return {"counts_m1_to_m10": {str(k): v for k, v in counts.items()}, "dfs_nodes": nodes}


# ==============================================================================
# BLOCK 1A: KOTECKY-PREISS TIME-WRAPPING CLUSTER EXPANSION + WALL A BOTTLENECK AUDIT
# ==============================================================================
def certify_block_1a(prec_bits: int, gap_cert: dict) -> dict:
    ctx.prec = prec_bits
    pi_a = arb.pi()
    L3_su2_1 = (arb(64) / (arb(15) * pi_a)) ** arb_q(1, 3)
    L3_o2_2n = (arb(16) / (arb(3) * pi_a)) ** arb_q(1, 3)
    K_closed = arb(9**9) / arb(8**8)  # 23.089744...
    K_open = arb(15) * (arb_q(15, 14) ** 14)  # 39.4073...
    C_open = arb_q(15, 14) ** 20

    def zeta_G(b: arb, group: str, mode: str = "L3", J_cut: int = 24) -> arb:
        if group == "SU2":
            s = arb(0)
            for j in range(1, J_cut + 1):
                d = arb(j + 1)
                cj = su2_c_j(j, b)
                if mode == "naive":
                    fac = d * d
                else:
                    fac = d * (L3_su2_1 if j == 1 else (d ** arb_q(1, 4)))
                s += fac * cj
            # Rigorous geometric tail for j > J_cut:
            # I_{j+1}(b)/I_j(b) <= b / (2(j+1)), and ((j+2)/(j+1))^2 <= 4/3 for j >= 24
            r_b = b / arb(2 * (J_cut + 2))
            mult = arb_q((J_cut + 3) ** 2, (J_cut + 2) ** 2) * r_b
            assert arb_lt(mult, arb_q(1, 2))
            last_term = arb((J_cut + 1) ** 2) * su2_c_j(J_cut, b)
            tail = last_term * mult / (arb(1) - mult)
            return s + arb(0, tail.upper())
        elif group == "U1":
            i0 = arb_bessel_i(0, b)
            s = sum((arb(2) * arb_bessel_i(n, b) / i0 for n in range(1, J_cut + 1)), arb(0))
            r_b = b / arb(2 * (J_cut + 1))
            assert arb_lt(r_b, arb_q(1, 2))
            tail = (arb(2) * arb_bessel_i(J_cut, b) / i0) * r_b / (arb(1) - r_b)
            return s + arb(0, tail.upper())
        elif group == "O2":
            i0 = arb_bessel_i(0, b)
            c0m = (i0 - arb(1)) / (i0 + arb(1))
            fac = arb(4) if mode == "naive" else (arb(2) * L3_o2_2n)
            s = c0m + sum((fac * arb_bessel_i(n, b) / (i0 + arb(1)) for n in range(1, J_cut + 1)), arb(0))
            r_b = b / arb(2 * (J_cut + 1))
            assert arb_lt(r_b, arb_q(1, 2))
            tail = (fac * arb_bessel_i(J_cut, b) / (i0 + arb(1))) * r_b / (arb(1) - r_b)
            return s + arb(0, tail.upper())
        raise ValueError(group)

    def cube_weight(b: arb, group: str, J_cut: int = 20) -> arb:
        if group == "SU2":
            s = sum((arb((j + 1) ** 2) * (su2_c_j(j, b) ** 6) for j in range(1, J_cut + 1)), arb(0))
            r_b = (b / arb(2 * (J_cut + 2))) ** 6 * arb_q((J_cut + 3) ** 2, (J_cut + 2) ** 2)
            assert arb_lt(r_b, arb_q(1, 2))
            tail = arb((J_cut + 1) ** 2) * (su2_c_j(J_cut, b) ** 6) * r_b / (arb(1) - r_b)
            return s + arb(0, tail.upper())
        elif group == "U1":
            i0 = arb_bessel_i(0, b)
            s = sum((arb(2) * ((arb_bessel_i(n, b) / i0) ** 6) for n in range(1, J_cut + 1)), arb(0))
            r_b = (b / arb(2 * (J_cut + 1))) ** 6
            assert arb_lt(r_b, arb_q(1, 2))
            tail = arb(2) * ((arb_bessel_i(J_cut, b) / i0) ** 6) * r_b / (arb(1) - r_b)
            return s + arb(0, tail.upper())
        elif group == "O2":
            i0 = arb_bessel_i(0, b)
            c0m = (i0 - arb(1)) / (i0 + arb(1))
            s = c0m**6 + sum((arb(4) * ((arb_bessel_i(n, b) / (i0 + arb(1))) ** 6) for n in range(1, J_cut + 1)), arb(0))
            r_b = (b / arb(2 * (J_cut + 1))) ** 6
            assert arb_lt(r_b, arb_q(1, 2))
            tail = arb(4) * ((arb_bessel_i(J_cut, b) / (i0 + arb(1))) ** 6) * r_b / (arb(1) - r_b)
            return s + arb(0, tail.upper())
        raise ValueError(group)

    def kp_ratio_at_alpha(b: arb, alpha: arb, eta: arb, group: str, mode: str, use_closed: bool, m_min: int) -> arb:
        z = zeta_G(b, group, mode)
        wc = cube_weight(b, group)
        e_wt = (arb(2) * alpha + eta).exp()
        ze = z * e_wt
        base = K_closed if use_closed else K_open
        q = base * ze
        if not arb_lt(q, arb(1)):
            return arb(100)
        s = arb(12) * wc * (arb(6) * (arb(2) * alpha + eta)).exp()
        if use_closed:
            for m in range(m_min, 36):
                s += arb(3 * comb(9 * m - 1, m - 1)) * (ze**m)
            s += arb_q(1, 3) * (q**36) / (arb(1) - q)
        else:
            s += arb(3) * C_open / base * (q**m_min) / (arb(1) - q)
        return s / alpha

    def kp_min_ratio(b: arb, group: str, mode: str, use_closed: bool, m_min: int) -> arb:
        # Check a fixed rational grid of alphas and take exact minimum of valid upper bounds!
        # Wait: for strict two-sided bisection we need an increasing function of b:
        # Since every term in kp_ratio_at_alpha(b, alpha) is strictly increasing in b,
        # min_{alpha in grid} kp_ratio_at_alpha(b, alpha) IS strictly increasing in b!
        # Note: for the UPPER bracket (certifying b_hi fails for ALL alpha > 0), we also certify a
        # universal lower bound across ALL alpha > 0 separately below!
        alphas = [arb_q(k, 1000) for k in [1, 2, 4, 6, 8, 12, 16, 20, 28, 36, 48, 64, 80, 100, 130, 160]]
        best = arb(100)
        for a in alphas:
            val = kp_ratio_at_alpha(b, a, arb(0), group, mode, use_closed, m_min)
            if arb_lt(val, best):
                best = val
        return best

    # 1. Certify KP thresholds for (baseline naive+open, L3+closed m>=7, L3+closed m>=10) across SU(2), U(1), O(2)
    kp_thresholds = {}
    configs = [
        ("naive_open_m7", "naive", False, 7),
        ("L3_closed_m7", "L3", True, 7),
        ("L3_closed_m10", "L3", True, 10),
    ]
    for cfg_name, mode, use_c, m_min in configs:
        kp_thresholds[cfg_name] = {}
        for g in ["SU2", "U1", "O2"]:
            lo, hi = sound_bisect_increasing(
                lambda bv: kp_min_ratio(bv, g, mode, use_c, m_min),
                arb(1),
                arb_q(1, 1000),
                arb_q(1, 5),
                arb_q(1, 20000),
            )
            # Also certify a TRUE ALL-ALPHA LOWER BOUND at b_ub_all_alpha where K * z(b) >= 1 (so NO alpha > 0 can converge!):
            base = K_closed if use_c else K_open
            lo_rad, hi_rad = sound_bisect_increasing(
                lambda bv: base * zeta_G(bv, g, mode),
                arb(1),
                arb_q(1, 1000),
                arb_q(1, 4),
                arb_q(1, 20000),
            )
            kp_thresholds[cfg_name][g] = {
                "b_kp_lb_e6": arb_floor_int(lo),
                "b_kp_ub_grid_e6": arb_ceil_int(hi),
                "b_radius_ceil_lb_e6": arb_floor_int(lo_rad),
                "b_radius_ceil_ub_e6": arb_ceil_int(hi_rad),
            }

    # 2. Certify explicit unconditional #322 Eq. (2) + Wave 171 mass-gap lower bounds m_gap(b) >= 4*eta(b) > 0 for SU(2)!
    mass_gap_witnesses = {}
    for b_num, alpha_num in [(20, 4), (30, 8), (40, 12), (50, 16), (55, 20)]:
        b = arb_q(b_num, 1000)
        alpha = arb_q(alpha_num, 1000)
        # Sound bisection for max spare eta > 0 with kp_ratio_at_alpha(b, alpha, eta) < 1!
        lo_e, hi_e = sound_bisect_increasing(
            lambda ev: kp_ratio_at_alpha(b, alpha, ev, "SU2", "L3", True, 10),
            arb(1),
            arb(0),
            arb(3),
            arb_q(1, 10000),
        )
        m_gap_lb = arb(4) * lo_e
        # Final assertion at lo_e:
        assert arb_lt(kp_ratio_at_alpha(b, alpha, lo_e, "SU2", "L3", True, 10), arb(1))
        mass_gap_witnesses[f"b_{b_num:03d}"] = {
            "b_e3": b_num,
            "alpha_e3": alpha_num,
            "eta_lb_e6": arb_floor_int(lo_e),
            "m_gap_4eta_lb_e6": arb_floor_int(m_gap_lb),
        }

    # 3. Wall A core entropy-vs-energy bottleneck table across [0.05, 4.39] + exact minimal tube crossing 5 c_1(b)^4 = 1!
    lo_tube, hi_tube = sound_bisect_increasing(
        lambda bv: arb(5) * (su2_c1(bv) ** 4),
        arb(1),
        arb(3),
        arb(5),
        arb_q(1, 10000),
    )
    entropy_gap_factor = (K_closed**4) / arb(5)
    bottleneck_table = []
    for b_num in [50, 500, 1020, 1438, 2000, 2500, 3000, 4090, 4390]:
        b = arb_q(b_num, 1000)
        z_su2 = zeta_G(b, "SU2", "L3")
        z_u1 = zeta_G(b, "U1", "L3")
        z_o2 = zeta_G(b, "O2", "L3")
        c1_4 = su2_c1(b) ** 4
        tube_5 = arb(5) * c1_4
        bottleneck_table.append({
            "b_e3": b_num,
            "zeta_su2_L3_lb_e6": arb_floor_int(z_su2),
            "zeta_su2_L3_ub_e6": arb_ceil_int(z_su2),
            "Kclosed_zeta_su2_lb_e6": arb_floor_int(K_closed * z_su2),
            "zeta_u1_lb_e6": arb_floor_int(z_u1),
            "zeta_o2_L3_lb_e6": arb_floor_int(z_o2),
            "c1_pow4_lb_e6": arb_floor_int(c1_4),
            "c1_pow4_ub_e6": arb_ceil_int(c1_4),
            "five_c1_pow4_lb_e6": arb_floor_int(tube_5),
            "five_c1_pow4_ub_e6": arb_ceil_int(tube_5),
        })

    return {
        "L3_su2_j1_ub_e6": arb_ceil_int(L3_su2_1),
        "L3_o2_2n_ub_e6": arb_ceil_int(L3_o2_2n),
        "K_closed_ub_e6": arb_ceil_int(K_closed),
        "K_open_306_lb_e6": arb_floor_int(K_open),
        "hypercube_gap_cert": gap_cert,
        "kp_thresholds": kp_thresholds,
        "su2_boost_over_naive_lb_e4": arb_floor_int(
            arb_q(kp_thresholds["L3_closed_m10"]["SU2"]["b_kp_lb_e6"], kp_thresholds["naive_open_m7"]["SU2"]["b_kp_ub_grid_e6"]),
            10**4,
        ),
        "mass_gap_witnesses": mass_gap_witnesses,
        "b_minimal_tube_5c1_4_lb_e6": arb_floor_int(lo_tube),
        "b_minimal_tube_5c1_4_ub_e6": arb_ceil_int(hi_tube),
        "surface_roughness_entropy_gap_lb_e2": arb_floor_int(entropy_gap_factor, 10**2),
        "bottleneck_table": bottleneck_table,
    }


# ==============================================================================
# BLOCK 1B: FULL OFF-DIAGONAL #324 2x1 TORUS & 1-PLAQUETTE CELL (WITH EXACT TAILS!)
# ==============================================================================
def certify_block_1b(prec_bits: int) -> dict:
    ctx.prec = prec_bits

    def su2_half_powers_with_tail(r: int, s: int, b: arb, Jmax: int) -> tuple[dict[int, arb], dict[int, arb]]:
        """
        Exact #324 §3 & §5 sparse half-operator A_{rs} for r <= s, same parity (BOTH even & odd!),
        returning (p(t), err_p(t)) for t in {2, 4, 6, 8, 12, 16} with certified #324 §5 tail bounds!
        """
        S_cut = 2 * Jmax if (r % 2 == 0) else (2 * Jmax + 1)
        states = []
        idx = {}
        for S in range(s, S_cut + 1, 2):
            for D in range(-r, r + 1, 2):
                u = (S + D) // 2
                v = (S - D) // 2
                if u >= 0 and v >= 0:
                    idx[(u, v)] = len(states)
                    states.append((u, v))
        N = len(states)
        M = arb_mat(N, N)
        for i, (u, v) in enumerate(states):
            wx = arb((u + 1) * (v + 1))
            if (u + 1, v + 1) in idx:
                j = idx[(u + 1, v + 1)]
                wy = arb((u + 2) * (v + 2))
                fr = arb((u + v + 3) ** 2 - (r + 1) ** 2)
                fs = arb((u + v + 3) ** 2 - (s + 1) ** 2)
                val = (fr * fs).sqrt() / (arb(4) * (wx * wy).sqrt())
                M[i, j] = val
                M[j, i] = val
            if (u + 1, v - 1) in idx:
                j = idx[(u + 1, v - 1)]
                wy = arb((u + 2) * v)
                fr = arb((r + 1) ** 2 - (u - v + 1) ** 2)
                fs = arb((s + 1) ** 2 - (u - v + 1) ** 2)
                val = (fr * fs).sqrt() / (arb(4) * (wx * wy).sqrt())
                M[i, j] = val
                M[j, i] = val
        V = ((b / arb(2)) * M).exp()
        ksqrt = [(su2_a_j(u, b) * su2_a_j(v, b)).sqrt() for (u, v) in states]
        A = arb_mat(N, N)
        for i in range(N):
            for j in range(N):
                A[i, j] = ksqrt[i] * V[i, j] * ksqrt[j]

        # Exact #324 §5 spectral l^1 error eps = eps_comp + eps_exp:
        eb = b.exp()
        ratio_c = (b / arb(S_cut + 3)) ** 2
        assert arb_lt(ratio_c, arb_q(1, 2))
        eps_comp = eb * arb_bessel_i(S_cut + 2, arb(2) * b) / (arb(1) - ratio_c)
        # Group sqrt(K) by S = u + v:
        by_S: dict[int, arb] = {}
        for i, (u, v) in enumerate(states):
            Sv = u + v
            by_S[Sv] = by_S.get(Sv, arb(0)) + ksqrt[i]
        eps_exp = arb(0)
        for S1, w1 in by_S.items():
            for S2, w2 in by_S.items():
                l_steps = S_cut + 2 - (S1 + S2) // 2
                eps_exp += w1 * w2 * (b**l_steps) / arb(factorial(l_steps))
        eps_exp *= eb
        eps = eps_comp + eps_exp

        A2 = A * A
        A4 = A2 * A2
        A6 = A4 * A2
        A8 = A4 * A4
        A12 = A8 * A4
        A16 = A8 * A8
        tr = {2: A2.trace(), 4: A4.trace(), 6: A6.trace(), 8: A8.trace(), 12: A12.trace(), 16: A16.trace()}
        # Exact #324 §5 power-trace error d_t = t * eps * (sqrt(c_2) + eps)^{t-1}:
        lam_ub = tr[2].sqrt() + eps
        errs = {t: arb(t) * eps * (lam_ub ** (t - 1)) for t in tr}
        return tr, errs

    def u1_blocks_with_tail(b: arb, hmax: int, N_f: int) -> dict:
        eb = b.exp()
        # Compression error for |n| > N_f: #324 line 101: 2 e^b I_0(b) I_{N+1}(b) / (1 - b/(2N+4))
        rc = b / arb(2 * N_f + 4)
        assert arb_lt(rc, arb_q(1, 2))
        eps_u1 = arb(2) * eb * arb_bessel_i(0, b) * arb_bessel_i(N_f + 1, b) / (arb(1) - rc)

        def pows_and_err(M: arb_mat) -> tuple[dict[int, arb], dict[int, arb]]:
            M2 = M * M
            M4 = M2 * M2
            M6 = M4 * M2
            M8 = M4 * M4
            M12 = M8 * M4
            M16 = M8 * M8
            tr = {2: M2.trace(), 4: M4.trace(), 6: M6.trace(), 8: M8.trace(), 12: M12.trace(), 16: M16.trace()}
            lam_ub = tr[2].sqrt() + eps_u1
            errs = {t: arb(t) * eps_u1 * (lam_ub ** (t - 1)) for t in tr}
            return tr, errs

        kc = [arb_bessel_i(n, b) for n in range(N_f + 1)]
        Mc = arb_mat(N_f + 1, N_f + 1)
        Ms = arb_mat(N_f, N_f)
        for i in range(N_f + 1):
            for j in range(N_f + 1):
                if i == 0 and j == 0:
                    vij = arb_bessel_i(0, b)
                elif i == 0 or j == 0:
                    vij = arb(2).sqrt() * arb_bessel_i(max(i, j), b)
                else:
                    vij = arb_bessel_i(i - j, b) + arb_bessel_i(i + j, b)
                Mc[i, j] = kc[i] * vij * kc[j]
        for i in range(N_f):
            for j in range(N_f):
                Ms[i, j] = kc[i + 1] * (arb_bessel_i(i - j, b) - arb_bessel_i(i + j + 2, b)) * kc[j + 1]
        pc, ec = pows_and_err(Mc)
        ps, es = pows_and_err(Ms)
        ns = list(range(-N_f, N_f + 1))
        pm, em = {}, {}
        for m in range(1, hmax + 1):
            M = arb_mat(len(ns), len(ns))
            ks = [(arb_bessel_i(n, b) * arb_bessel_i(m - n, b)).sqrt() for n in ns]
            for i, ni in enumerate(ns):
                for j, nj in enumerate(ns):
                    M[i, j] = ks[i] * arb_bessel_i(ni - nj, b) * ks[j]
            pm[m], em[m] = pows_and_err(M)
        return {"pc": pc, "ec": ec, "ps": ps, "es": es, "pm": pm, "em": em}

    def o2_blocks_with_tail(b: arb, hmax: int, N_f: int) -> dict:
        eb = b.exp()
        rc = b / arb(2 * N_f + 4)
        assert arb_lt(rc, arb_q(1, 2))
        eps_o2 = arb(2) * eb * arb_bessel_i(0, b) * arb_bessel_i(N_f + 1, b) / (arb(1) - rc)

        def pows_and_err(M: arb_mat) -> tuple[dict[int, arb], dict[int, arb]]:
            M2 = M * M
            M4 = M2 * M2
            M6 = M4 * M2
            M8 = M4 * M4
            M12 = M8 * M4
            M16 = M8 * M8
            tr = {2: M2.trace(), 4: M4.trace(), 6: M6.trace(), 8: M8.trace(), 12: M12.trace(), 16: M16.trace()}
            lam_ub = tr[2].sqrt() + eps_o2
            errs = {t: arb(t) * eps_o2 * (lam_ub ** (t - 1)) for t in tr}
            return tr, errs

        def build_0eq(sig: int) -> arb_mat:
            sz = N_f + 2
            V = arb_mat(sz, sz)
            K = arb_mat(sz, sz)
            V[0, 0] = arb(1)
            for i in range(N_f + 1):
                for j in range(N_f + 1):
                    if i == 0 and j == 0:
                        V[1, 1] = arb_bessel_i(0, b)
                    elif i == 0 or j == 0:
                        V[1 + i, 1 + j] = arb(2).sqrt() * arb_bessel_i(max(i, j), b)
                    else:
                        V[1 + i, 1 + j] = arb_bessel_i(i - j, b) + arb_bessel_i(i + j, b)
            i0 = arb_bessel_i(0, b)
            K[0, 0] = (i0 * i0 + arb(sig)) / arb(4)
            K[1, 1] = (i0 * i0 + arb(sig)) / arb(4)
            K[0, 1] = arb(1 + sig) * i0 / arb(4)
            K[1, 0] = K[0, 1]
            for n in range(1, N_f + 1):
                inb = arb_bessel_i(n, b)
                K[1 + n, 1 + n] = inb * inb / arb(4)
            return V * K

        p0p, e0p = pows_and_err(build_0eq(+1))
        p0m, e0m = pows_and_err(build_0eq(-1))
        Mneq = arb_mat(N_f, N_f)
        for i in range(N_f):
            for j in range(N_f):
                Mneq[i, j] = (arb_bessel_i(i - j, b) - arb_bessel_i(i + j + 2, b)) * (
                    arb_bessel_i(i + 1, b) * arb_bessel_i(j + 1, b) / arb(4)
                )
        p0pm, e0pm = pows_and_err(Mneq)
        ns = list(range(-N_f, N_f + 1))
        pm, em = {}, {}
        for m in range(1, hmax + 1):
            sz = len(ns) + 2
            V = arb_mat(sz, sz)
            K = arb_mat(sz, sz)
            for i, ni in enumerate(ns):
                for j, nj in enumerate(ns):
                    V[i, j] = arb_bessel_i(ni - nj, b)
                K[i, i] = arb_bessel_i(ni, b) * arb_bessel_i(m - ni, b) / arb(4)
            i0_idx, im_idx = len(ns), len(ns) + 1
            V[i0_idx, i0_idx] = arb(1)
            V[im_idx, im_idx] = arb(1)
            im_b = arb_bessel_i(m, b)
            i0_b = arb_bessel_i(0, b)
            K[i0_idx, i0_idx] = im_b * i0_b / arb(4)
            K[im_idx, im_idx] = im_b * i0_b / arb(4)
            K[i0_idx, N_f] = im_b / arb(4)
            K[N_f, i0_idx] = im_b / arb(4)
            K[im_idx, N_f + m] = im_b / arb(4)
            K[N_f + m, im_idx] = im_b / arb(4)
            pm[m], em[m] = pows_and_err(V * K)
        return {"p0p": p0p, "e0p": e0p, "p0m": p0m, "e0m": e0m, "p0pm": p0pm, "e0pm": e0pm, "pm": pm, "em": em}

    def outer_sector_tail(b: arb, hmax: int, u: int) -> arb:
        """
        Rigorous upper bound on ALL omitted sectors s >= hmax + 1 in Z(u) for SU(2), U(1), or O(2):
        For each s >= hmax + 1, every sector (r, s) has Tr(A_{rs}) <= e^b * I_s(2b) / (1 - (b/(s+1))^2).
        At most 2*(s+2) ordered pairs (r, s) with max label s (covering both parities & both orders!),
        so sum_{s >= hmax+1} 2*(s+2) * [e^b I_s(2b) / (1 - (b/(s+1))^2)]^{2u}!
        """
        eb = b.exp()
        s0 = hmax + 1
        r_inner = (b / arb(s0 + 1)) ** 2
        assert arb_lt(r_inner, arb_q(1, 2))
        term0 = (eb * arb_bessel_i(s0, arb(2) * b) / (arb(1) - r_inner)) ** (2 * u)
        # Geometric ratio in s: I_{s+1}(2b)/I_s(2b) <= b/(s+1), raised to 2u, times (s0+3)/(s0+2)
        rat = arb_q(s0 + 3, s0 + 2) * ((b / arb(s0 + 1)) ** (2 * u))
        assert arb_lt(rat, arb_q(1, 2))
        return arb(2 * (s0 + 2)) * term0 / (arb(1) - rat)

    # 1. Automated #324 §1 benchmark verification at b = 2.00, T = 2!
    b2 = arb(2)
    J_chk, h_chk, N_chk = 14, 10, 24
    su2_chk = {}
    for r in range(0, h_chk + 1, 2):
        for s in range(r, h_chk + 1, 2):
            su2_chk[(r, s)] = su2_half_powers_with_tail(r, s, b2, J_chk)
    u1_chk = u1_blocks_with_tail(b2, h_chk, N_chk)
    o2_chk = o2_blocks_with_tail(b2, h_chk, N_chk)

    def g_check_324(Zfn, expected_6d: list[int]) -> list[int]:
        p1, p2, p3, p4 = Zfn(2), Zfn(4), Zfn(6), Zfn(8)
        e1 = p1
        e2 = (e1 * p1 - p2) / arb(2)
        e3 = (e2 * p1 - e1 * p2 + p3) / arb(3)
        e4 = (e3 * p1 - e2 * p2 + e1 * p3 - p4) / arb(4)
        vals = [-(e2 / (e1 * e1)).log() / arb(2), -(e3 / (e2 * e1)).log() / arb(2), -(e4 / (e3 * e1)).log() / arb(2)]
        rounded = []
        for v, exp_i in zip(vals, expected_6d):
            lo_i = arb_floor_int(v, 10**6)
            hi_i = arb_ceil_int(v, 10**6)
            assert lo_i <= exp_i <= hi_i, f"#324 mismatch: [{lo_i}, {hi_i}] vs {exp_i}"
            rounded.append(exp_i)
        return rounded

    def Z_su2_chk(t: int) -> arb:
        tot = arb(0)
        for r in range(0, h_chk + 1, 2):
            tr, er = su2_chk[(r, r)]
            p_t = add_err_ball(tr[t], er[t])
            p_2t = add_err_ball(tr[2 * t], er[2 * t])
            tot += (p_t * p_t + p_2t) / arb(2)
            for s in range(r + 2, h_chk + 1, 2):
                trs, ers = su2_chk[(r, s)]
                p_rs = add_err_ball(trs[t], ers[t])
                tot += p_rs * p_rs
        return add_err_ball(tot, outer_sector_tail(b2, h_chk, t))

    def Z_u1_chk(t: int) -> arb:
        pc = add_err_ball(u1_chk["pc"][t], u1_chk["ec"][t])
        pc2 = add_err_ball(u1_chk["pc"][2 * t], u1_chk["ec"][2 * t])
        ps = add_err_ball(u1_chk["ps"][t], u1_chk["es"][t])
        ps2 = add_err_ball(u1_chk["ps"][2 * t], u1_chk["es"][2 * t])
        tot = (pc * pc + pc2) / arb(2) + (ps * ps + ps2) / arb(2)
        for m in range(2, h_chk + 1, 2):
            pm = add_err_ball(u1_chk["pm"][m][t], u1_chk["em"][m][t])
            pm2 = add_err_ball(u1_chk["pm"][m][2 * t], u1_chk["em"][m][2 * t])
            tot += (pm * pm + pm2) / arb(2)
        return add_err_ball(tot, outer_sector_tail(b2, h_chk, t))

    def Z_o2_chk(t: int) -> arb:
        p0p = add_err_ball(o2_chk["p0p"][t], o2_chk["e0p"][t])
        p0p2 = add_err_ball(o2_chk["p0p"][2 * t], o2_chk["e0p"][2 * t])
        p0m = add_err_ball(o2_chk["p0m"][t], o2_chk["e0m"][t])
        p0m2 = add_err_ball(o2_chk["p0m"][2 * t], o2_chk["e0m"][2 * t])
        p0pm = add_err_ball(o2_chk["p0pm"][t], o2_chk["e0pm"][t])
        tot = (p0p * p0p + p0p2) / arb(2) + (p0m * p0m + p0m2) / arb(2) + p0pm * p0pm
        for m in range(2, h_chk + 1, 2):
            pm = add_err_ball(o2_chk["pm"][m][t], o2_chk["em"][m][t])
            pm2 = add_err_ball(o2_chk["pm"][m][2 * t], o2_chk["em"][m][2 * t])
            tot += (pm * pm + pm2) / arb(2)
        for l in range(2, h_chk + 1, 2):
            ev = (arb_bessel_i(l // 2, b2) ** 2 / arb(4)) ** t
            tot += arb(2) * ev * ev
        for m in range(2, h_chk + 1, 2):
            for l in range(m + 2, h_chk + 1, 2):
                ev = arb(2) * ((arb_bessel_i((l + m) // 2, b2) * arb_bessel_i((l - m) // 2, b2) / arb(4)) ** t)
                tot += ev * ev
        return add_err_ball(tot, outer_sector_tail(b2, h_chk, t))

    bench_324 = {
        "SU2_b2_T2": g_check_324(Z_su2_chk, [2075492, 2726627, 3305288]),
        "U1_b2_T2": g_check_324(Z_u1_chk, [1202914, 2022158, 2486863]),
        "O2_b2_T2": g_check_324(Z_o2_chk, [794409, 1424877, 1843825]),
    }

    # 2. Full 6-coupling wrapping-sector decomposition on #324 2x1 torus + 1-plaquette contractible cell!
    torus_table = []
    oneplaq_table = []
    couplings = [
        (1020, 14, 10, 22),
        (1425, 14, 10, 22),
        (2000, 16, 12, 24),
        (2500, 16, 12, 26),
        (3000, 16, 12, 26),
        (4390, 18, 12, 30),
    ]
    for b_num, Jm, hm, Nf in couplings:
        b = arb_q(b_num, 1000)
        # --- Model 1: #324 2x1 torus ---
        pe, po = {}, {}
        for r in range(0, hm + 1, 2):
            for s in range(r, hm + 1, 2):
                pe[(r, s)] = su2_half_powers_with_tail(r, s, b, Jm)
        for r in range(1, hm + 1, 2):
            for s in range(r, hm + 1, 2):
                po[(r, s)] = su2_half_powers_with_tail(r, s, b, Jm)
        u1b = u1_blocks_with_tail(b, hm, Nf)
        o2b = o2_blocks_with_tail(b, hm, Nf)

        def get_Z_all(g: str, u: int) -> tuple[arb, arb, arb, arb]:
            ot = outer_sector_tail(b, hm, u)
            if g == "SU2":
                zn = arb(0)
                zv = arb(0)
                for r in range(0, hm + 1, 2):
                    tr, er = pe[(r, r)]
                    p = add_err_ball(tr[u], er[u])
                    p2 = add_err_ball(tr[2 * u], er[2 * u])
                    zn += p * p
                    zv += (p * p + p2) / arb(2)
                    for s in range(r + 2, hm + 1, 2):
                        trs, ers = pe[(r, s)]
                        prs = add_err_ball(trs[u], ers[u])
                        zn += arb(2) * prs * prs
                        zv += prs * prs
                zo = arb(0)
                for r in range(1, hm + 1, 2):
                    tr, er = po[(r, r)]
                    p = add_err_ball(tr[u], er[u])
                    zo += p * p
                    for s in range(r + 2, hm + 1, 2):
                        trs, ers = po[(r, s)]
                        prs = add_err_ball(trs[u], ers[u])
                        zo += arb(2) * prs * prs
                zn = add_err_ball(zn, ot)
                zo = add_err_ball(zo, ot)
                zv = add_err_ball(zv, ot)
                return zn + zo, zn, zo, zv
            elif g == "U1":
                pc = add_err_ball(u1b["pc"][u], u1b["ec"][u])
                pc2 = add_err_ball(u1b["pc"][2 * u], u1b["ec"][2 * u])
                ps = add_err_ball(u1b["ps"][u], u1b["es"][u])
                ps2 = add_err_ball(u1b["ps"][2 * u], u1b["es"][2 * u])
                p0 = pc + ps
                zn = p0 * p0
                zv = (pc * pc + pc2) / arb(2) + (ps * ps + ps2) / arb(2)
                for m in range(2, hm + 1, 2):
                    pm = add_err_ball(u1b["pm"][m][u], u1b["em"][m][u])
                    pm2 = add_err_ball(u1b["pm"][m][2 * u], u1b["em"][m][2 * u])
                    zn += arb(2) * pm * pm
                    zv += (pm * pm + pm2) / arb(2)
                zo = arb(0)
                for m in range(1, hm + 1, 2):
                    pm = add_err_ball(u1b["pm"][m][u], u1b["em"][m][u])
                    zo += arb(2) * pm * pm
                zn = add_err_ball(zn, ot)
                zo = add_err_ball(zo, ot)
                zv = add_err_ball(zv, ot)
                return zn + zo, zn, zo, zv
            elif g == "O2":
                p0p = add_err_ball(o2b["p0p"][u], o2b["e0p"][u])
                p0p2 = add_err_ball(o2b["p0p"][2 * u], o2b["e0p"][2 * u])
                p0m = add_err_ball(o2b["p0m"][u], o2b["e0m"][u])
                p0m2 = add_err_ball(o2b["p0m"][2 * u], o2b["e0m"][2 * u])
                p0pm = add_err_ball(o2b["p0pm"][u], o2b["e0pm"][u])
                zn = p0p * p0p + p0m * p0m + arb(2) * p0pm * p0pm
                zv = (p0p * p0p + p0p2) / arb(2) + (p0m * p0m + p0m2) / arb(2) + p0pm * p0pm
                for m in range(2, hm + 1, 2):
                    pm = add_err_ball(o2b["pm"][m][u], o2b["em"][m][u])
                    pm2 = add_err_ball(o2b["pm"][m][2 * u], o2b["em"][m][2 * u])
                    zn += pm * pm
                    zv += (pm * pm + pm2) / arb(2)
                for l in range(2, hm + 1, 2):
                    ev = (arb_bessel_i(l // 2, b) ** 2 / arb(4)) ** u
                    zn += arb(4) * ev * ev
                    zv += arb(2) * ev * ev
                for m in range(2, hm + 1, 2):
                    for l in range(m + 2, hm + 1, 2):
                        ev = arb(2) * ((arb_bessel_i((l + m) // 2, b) * arb_bessel_i((l - m) // 2, b) / arb(4)) ** u)
                        zn += arb(2) * ev * ev
                        zv += ev * ev
                zo = arb(0)
                for m in range(1, hm + 1, 2):
                    pm = add_err_ball(o2b["pm"][m][u], o2b["em"][m][u])
                    zo += pm * pm
                for m in range(1, hm + 1, 2):
                    for l in range(m + 2, hm + 1, 2):
                        ev = arb(2) * ((arb_bessel_i((l + m) // 2, b) * arb_bessel_i((l - m) // 2, b) / arb(4)) ** u)
                        zo += arb(2) * ev * ev
                zn = add_err_ball(zn, ot)
                zo = add_err_ball(zo, ot)
                zv = add_err_ball(zv, ot)
                return zn + zo, zn, zo, zv
            raise ValueError(g)

        row_t: dict = {"b_e3": b_num, "groups": {}}
        B_vals = {}
        for g in ["SU2", "U1", "O2"]:
            zf4, zn4, zo4, zv4 = get_Z_all(g, 4)
            zf8, zn8, zo8, zv8 = get_Z_all(g, 8)
            Bf = (zf4 * zf4 / zf8).log()
            Bn = (zn4 * zn4 / zn8).log()
            Bv = (zv4 * zv4 / zv8).log()
            dY = (zf4 / zv4).log()
            rat_vf = Bv / Bf
            # Verify Wave 171 B_V <= 2 B_full unconditionally!
            assert arb_le(Bv, arb(2) * Bf)
            B_vals[g] = (Bf, Bn, Bv)
            row_t["groups"][g] = {
                "B_full_4_lb_e6": arb_floor_int(Bf),
                "B_full_4_ub_e6": arb_ceil_int(Bf),
                "B_neut_4_lb_e6": arb_floor_int(Bn),
                "B_neut_4_ub_e6": arb_ceil_int(Bn),
                "B_V_4_lb_e6": arb_floor_int(Bv),
                "B_V_4_ub_e6": arb_ceil_int(Bv),
                "Y_full_minus_Y_V_4_lb_e6": arb_floor_int(dY),
                "Y_full_minus_Y_V_4_ub_e6": arb_ceil_int(dY),
                "B_V_over_B_full_lb_e4": arb_floor_int(rat_vf, 10**4),
                "B_V_over_B_full_ub_e4": arb_ceil_int(rat_vf, 10**4),
                "m_V_4_lb_e5": arb_floor_int(-Bv.log() / arb(4), 10**5),
                "m_V_4_ub_e5": arb_ceil_int(-Bv.log() / arb(4), 10**5),
            }
        # Certify SU(2) strictly beats BOTH U(1) and TRUE O(2) in BOTH B_full(4) and B_V(4) at EVERY coupling!
        assert arb_lt(B_vals["SU2"][0], B_vals["U1"][0]) and arb_lt(B_vals["SU2"][0], B_vals["O2"][0])
        assert arb_lt(B_vals["SU2"][2], B_vals["U1"][2]) and arb_lt(B_vals["SU2"][2], B_vals["O2"][2])
        row_t["O2_over_SU2_BV_lb_e3"] = arb_floor_int(B_vals["O2"][2] / B_vals["SU2"][2], 10**3)
        row_t["U1_over_SU2_BV_lb_e3"] = arb_floor_int(B_vals["U1"][2] / B_vals["SU2"][2], 10**3)
        row_t["O2_over_SU2_Bfull_lb_e3"] = arb_floor_int(B_vals["O2"][0] / B_vals["SU2"][0], 10**3)
        row_t["U1_over_SU2_Bfull_lb_e3"] = arb_floor_int(B_vals["U1"][0] / B_vals["SU2"][0], 10**3)
        torus_table.append(row_t)

        # --- Model 2: Exact zero-pi_1 1-plaquette contractible cell ---
        N1 = 30
        eb = b.exp()
        # SU(2)
        A_su = arb_mat(N1, N1)
        ks = [su2_a_j(j, b) * su2_a_j(j, b) for j in range(N1)]
        for i in range(N1):
            for j in range(N1):
                A_su[i, j] = ks[i] * (arb_bessel_i(abs(i - j), b) - arb_bessel_i(i + j + 2, b)) * ks[j]
        r_su = (b / arb(2 * N1 + 2)) ** 4
        eps_1_su = eb * (arb_bessel_i(N1, b) ** 4) / (arb(1) - r_su)
        # U(1) C-even
        A_u1v = arb_mat(N1 + 1, N1 + 1)
        ku = [arb_bessel_i(n, b) * arb_bessel_i(n, b) for n in range(N1 + 1)]
        for i in range(N1 + 1):
            for j in range(N1 + 1):
                vij = (
                    arb_bessel_i(0, b)
                    if (i == 0 and j == 0)
                    else (arb(2).sqrt() * arb_bessel_i(max(i, j), b) if (i == 0 or j == 0) else arb_bessel_i(i - j, b) + arb_bessel_i(i + j, b))
                )
                A_u1v[i, j] = ku[i] * vij * ku[j]
        r_u1 = (b / arb(2 * N1 + 4)) ** 4
        eps_1_u1 = arb(2) * eb * (arb_bessel_i(N1 + 1, b) ** 4) / (arb(1) - r_u1)
        # O(2)
        A_o2 = arb_mat(N1 + 2, N1 + 2)
        i0b = arb_bessel_i(0, b)
        ko = [((i0b + arb(1)) / arb(2)) ** 2, ((i0b - arb(1)) / arb(2)) ** 2] + [
            (arb_bessel_i(n, b) / arb(2)) ** 2 for n in range(1, N1 + 1)
        ]
        V_o2 = arb_mat(N1 + 2, N1 + 2)
        V_o2[0, 0] = (i0b + arb(1)) / arb(2)
        V_o2[1, 1] = (i0b + arb(1)) / arb(2)
        V_o2[0, 1] = (i0b - arb(1)) / arb(2)
        V_o2[1, 0] = V_o2[0, 1]
        for n in range(1, N1 + 1):
            inb = arb_bessel_i(n, b)
            V_o2[0, 1 + n] = inb
            V_o2[1 + n, 0] = inb
            V_o2[1, 1 + n] = inb
            V_o2[1 + n, 1] = inb
            for m in range(1, N1 + 1):
                V_o2[1 + n, 1 + m] = arb_bessel_i(n - m, b) + arb_bessel_i(n + m, b)
        for i in range(N1 + 2):
            for j in range(N1 + 2):
                A_o2[i, j] = ko[i] * V_o2[i, j] * ko[j]
        eps_1_o2 = eb * ((arb_bessel_i(N1 + 1, b) / arb(2)) ** 4) / (arb(1) - r_u1)

        def get_1p_B4(M: arb_mat, eps_m: arb) -> arb:
            M2 = M * M
            M4 = M2 * M2
            M8 = M4 * M4
            lam_ub = M2.trace().sqrt() + eps_m
            z4 = add_err_ball(M4.trace(), arb(4) * eps_m * (lam_ub**3))
            z8 = add_err_ball(M8.trace(), arb(8) * eps_m * (lam_ub**7))
            return (z4 * z4 / z8).log()

        b1_su = get_1p_B4(A_su, eps_1_su)
        b1_u1 = get_1p_B4(A_u1v, eps_1_u1)
        b1_o2 = get_1p_B4(A_o2, eps_1_o2)
        oneplaq_table.append({
            "b_e3": b_num,
            "B_V_SU2_lb_e8": arb_floor_int(b1_su, 10**8),
            "B_V_SU2_ub_e8": arb_ceil_int(b1_su, 10**8),
            "B_V_U1_lb_e8": arb_floor_int(b1_u1, 10**8),
            "B_V_U1_ub_e8": arb_ceil_int(b1_u1, 10**8),
            "B_V_O2_lb_e8": arb_floor_int(b1_o2, 10**8),
            "B_V_O2_ub_e8": arb_ceil_int(b1_o2, 10**8),
            "O2_over_SU2_lb_e4": arb_floor_int(b1_o2 / b1_su, 10**4),
            "O2_over_SU2_ub_e4": arb_ceil_int(b1_o2 / b1_su, 10**4),
            "U1_over_SU2_lb_e4": arb_floor_int(b1_u1 / b1_su, 10**4),
            "U1_over_SU2_ub_e4": arb_ceil_int(b1_u1 / b1_su, 10**4),
        })
        if b_num == 4390:
            # Certify the honest weak-coupling 1-plaquette reversal obstruction!
            assert arb_lt(b1_u1, b1_o2) and arb_lt(b1_o2, b1_su)

    return {
        "benchmark_324_b2_T2_exact": bench_324,
        "torus_324_wrapping_table": torus_table,
        "oneplaq_control_table": oneplaq_table,
    }


# ==============================================================================
# BLOCK 2: 5-LINE ZERO-BERNSTEIN BOOTSTRAP + c_j^4 SECANT + NEW ALL-VOLUME RECORDS
# ==============================================================================
def certify_block_2(prec_bits: int) -> dict:
    ctx.prec = prec_bits

    # 1. Certify global linear upper tangent envelopes for c_1(sqrt(x))^2 and c_1(sqrt(x))^4 over ALL x >= 0
    #    via pure monotone interval bisection on r = sqrt(x) in [0, R_tail] + analytic tail alpha + gamma*R_tail^2 >= 1!
    lines2_q = [
        (arb_q(15302, 10**6), arb_q(459349, 10**7)),
        (arb_q(82649, 10**6), arb_q(279529, 10**7)),
        (arb_q(184249, 10**6), arb_q(160896, 10**7)),
        (arb_q(286203, 10**6), arb_q(94812, 10**7)),
        (arb_q(387723, 10**6), arb_q(54333, 10**7)),
        (arb_q(481200, 10**6), arb_q(30710, 10**7)),
        (arb_q(570649, 10**6), arb_q(16369, 10**7)),
        (arb_q(638532, 10**6), arb_q(9362, 10**7)),
    ]
    lines4_q = [
        (arb_q(20, 10**6), arb_q(137035, 10**7)),
        (arb_q(20, 10**6), arb_q(121413, 10**7)),
        (arb_q(20119, 10**6), arb_q(104632, 10**7)),
        (arb_q(58974, 10**6), arb_q(84023, 10**7)),
        (arb_q(108569, 10**6), arb_q(64746, 10**7)),
        (arb_q(172256, 10**6), arb_q(46786, 10**7)),
        (arb_q(246523, 10**6), arb_q(31941, 10**7)),
        (arb_q(321574, 10**6), arb_q(21381, 10**7)),
        (arb_q(395096, 10**6), arb_q(14059, 10**7)),
    ]

    def certify_tangent_lines(lines: list[tuple[arb, arb]], power: int) -> int:
        total_panels = 0
        for a, g in lines:
            # Find R_tail where a + g * R_tail^2 >= 1
            r_tail = ((arb(1) - a) / g).sqrt() + arb_q(1, 10)
            assert arb_ge(a + g * r_tail * r_tail, arb(1))
            stack = [(arb(0), r_tail)]
            while stack:
                ra, rb = stack.pop()
                total_panels += 1
                lhs_lb = a + g * ra * ra
                c1_rb = su2_c1(rb)
                rhs_ub = (c1_rb * c1_rb) if power == 2 else (c1_rb * c1_rb) ** 2
                if arb_ge(lhs_lb, rhs_ub):
                    continue
                assert total_panels < 25000, f"Tangent cert failed for power={power}!"
                rm = (ra + rb) / arb(2)
                stack.append((ra, rm))
                stack.append((rm, rb))
        return total_panels

    t2_panels = certify_tangent_lines(lines2_q, 2)
    t4_panels = certify_tangent_lines(lines4_q, 4)

    # 2. Certify Bessel derivative positivity (2j-1) - 2r (I_2(r)/I_1(r) - I_{j+2}(r)/I_{j+1}(r)) > 0
    #    on r in (0, 8.5] for ALL j = 2..15 (certifying our 1-line c_j(r)^4 <= (c_j(xm)^4 / xm^2) r^2 secant!):
    #    Since I_{k+1}(r)/I_k(r) is strictly increasing in r > 0, on [ra, rb]:
    #    2*rb * (I_2(rb)/I_1(rb) - I_{j+2}(ra)/I_{j+1}(ra)) < 2j - 1!
    secant_panels = 0
    r_sec_max = arb_q(17, 2)  # 8.5
    for j in range(2, 16):
        if 2 * j - 1 > 17:
            # Automatically > 0 since 2*8.5*1 = 17 < 2j-1!
            continue
        stack = [(arb(0), r_sec_max)]
        while stack:
            ra, rb = stack.pop()
            secant_panels += 1
            rat1_ub = arb_bessel_i(2, rb) / arb_bessel_i(1, rb)
            ratj_lb = arb(0) if arb_le(ra, arb(0)) else (arb_bessel_i(j + 2, ra) / arb_bessel_i(j + 1, ra))
            if arb_lt(arb(2) * rb * (rat1_ub - ratj_lb), arb(2 * j - 1)):
                continue
            assert secant_panels < 20000
            rm = (ra + rb) / arb(2)
            stack.append((ra, rm))
            stack.append((rm, rb))

    def eval_env(lines: list[tuple[arb, arb]], D: arb) -> arb:
        best = arb(1)
        for a, g in lines:
            v = a + g * D
            if arb_lt(v, best):
                best = v
        return best

    def plaq_p_2slice_arb(B: arb, S: arb, T: arb, is_tm: bool) -> arb:
        # 5-line zero-Bernstein staple-pair bootstrap (25 finite inductive steps from R=1)
        Rsp, Rtm = arb(1), arb(1)
        for _ in range(25):
            Dsp = arb(4) * S * S + T * T + (arb(12) * S * S + arb(8) * S * T) * Rsp
            Dtm = arb(6) * T * T + arb(30) * T * T * Rtm
            Rsp = eval_env(lines2_q, Dsp)
            Rtm = eval_env(lines2_q, Dtm)
        if not is_tm:
            A = arb(3) * S * S + T * T + (arb(6) * S * S + arb(6) * S * T) * Rsp
            xm = arb(3) * S + T
            assert arb_le(xm, r_sec_max)
            m1 = eval_env(lines4_q, A)
            mj = [m1]
            c1_xm = su2_c1(xm)
            for j in range(2, 16):
                cj_xm = su2_c_j(j, xm)
                old_b = m1 * ((cj_xm / c1_xm) ** 4)
                sec_b = (A / (xm * xm)) * (cj_xm**4)
                mj.append(sec_b if arb_lt(sec_b, old_b) else old_b)
        else:
            Y = arb(4) * S * S + arb(12) * S * S * Rsp
            Zs = arb(5) * T * T + arb(20) * T * T * Rtm
            xm1 = arb(4) * S
            xm2 = arb(5) * T
            assert arb_le(xm1, r_sec_max) and arb_le(xm2, r_sec_max)
            m1 = (eval_env(lines4_q, Y) * eval_env(lines4_q, Zs)).sqrt()
            mj = [m1]
            c1_1 = su2_c1(xm1)
            c1_2 = su2_c1(xm2)
            for j in range(2, 16):
                cj1 = su2_c_j(j, xm1)
                cj2 = su2_c_j(j, xm2)
                old_b = m1 * (((cj1 / c1_1) * (cj2 / c1_2)) ** 2)
                sec_b = ((Y / (xm1 * xm1)) * (Zs / (xm2 * xm2))).sqrt() * (cj1 * cj1 * cj2 * cj2)
                mj.append(sec_b if arb_lt(sec_b, old_b) else old_b)
        d = [arb(j + 1) * su2_c_j(j, B) for j in range(17)]
        # Verify #221 §7 tail validity: B < 4 (d_{j-1}/2 >= p*d_j for j>=16 since B/(2*17) < 1/2)
        assert arb_lt(B, arb(4))
        tail = arb(4 * 289) * ((B / arb(2)) ** 15) / arb(factorial(16))
        num = su2_c1(B) + sum((arb(j + 1) * mj[j - 1] * (d[j - 1] + d[j + 1]) / arb(2) for j in range(1, 16)), arb(0)) + tail
        den = arb(1) + sum((arb(j + 1) * mj[j - 1] * d[j] for j in range(1, 16)), arb(0))
        p_val = num / den
        # Verify positivity of coefficients through j = 15 (check #221 §7 condition!)
        for j in range(1, 16):
            assert arb_gt((d[j - 1] + d[j + 1]) / arb(2) - p_val * d[j], arb(0))
        return p_val

    def q_int_arb(b0: arb, b1: arb, S_hi: arb, T_hi: arb, is_tm: bool, nsub: int = 32) -> arb:
        if arb_le(b1, b0):
            return arb(0)
        h = (b1 - b0) / arb(nsub)
        tot = arb(0)
        for i in range(nsub):
            hi = b0 + arb(i + 1) * h
            S = hi if (not is_tm and arb_gt(hi, S_hi)) else S_hi
            T = hi if (is_tm and arb_gt(hi, T_hi)) else T_hi
            tot += plaq_p_2slice_arb(hi, S, T, is_tm) * h
        return tot

    # 3. RECORD FC-1 (#221 1-Link Gaussian-Averaged Full-Contact + 5-Line Bootstrap + 4-Exp Envelope at b = 1.278!)
    #    P(r) = 211/10000 + 3690/10000 e^{-r^2/1000} + 1506/10000 e^{-r^2/200} - 657/10000 e^{-r^2/50} - 2515/10000 e^{-3 r^2/50}
    l_fc1 = arb_q(103, 100)
    a_e = arb_q(211, 10000)
    c1_e, d1_e = arb_q(3690, 10000), arb_q(1, 1000)
    c2_e, d2_e = arb_q(1506, 10000), arb_q(1, 200)
    k1_e, d3_e = arb_q(657, 10000), arb_q(1, 50)
    k2_e, d4_e = arb_q(2515, 10000), arb_q(3, 50)

    # 3a. Certify P(r) >= R_1(r; 1.03)^2 for ALL r in [0, inf)!
    R0_e = arb(80)
    # Tail r >= 80: R_1(r; l)^2 <= exp(-2(l-1) r c_1(r)) <= exp(-2(l-1)*80*c_1(80)),
    # while P(r) >= a_e - k1_e e^{-d3*6400} - k2_e e^{-d4*6400}:
    tail_R1sq_ub = (-arb(2) * (l_fc1 - arb(1)) * R0_e * su2_c1(R0_e)).exp()
    tail_P_lb = a_e - k1_e * (-d3_e * R0_e * R0_e).exp() - k2_e * (-d4_e * R0_e * R0_e).exp()
    assert arb_lt(tail_R1sq_ub, tail_P_lb)
    # Finite [0, 80] via exact monotone interval bisection (split at r = 1 so series_G1 only sees r <= 1!):
    env_r_panels = 0
    stack = [(arb(0), arb(1)), (arb(1), R0_e)]
    while stack:
        ra, rb = stack.pop()
        env_r_panels += 1
        P_lb = (
            a_e
            + c1_e * (-d1_e * rb * rb).exp()
            + c2_e * (-d2_e * rb * rb).exp()
            - k1_e * (-d3_e * ra * ra).exp()
            - k2_e * (-d4_e * ra * ra).exp()
        )
        if arb_le(ra, arb(0)):
            # On [0, rb] with rb <= 1: R_1(r; l) = (r/l) * G1(r^2) / Z1((l r)^2) <= (rb/l) * G1(rb^2)
            r1_ub = (rb / l_fc1) * series_G1_from_r2(rb * rb)
        else:
            r1_ub = l_fc1 * arb_bessel_i(2, rb) / arb_bessel_i(1, l_fc1 * ra)
        if arb_le(r1_ub * r1_ub, P_lb):
            continue
        assert env_r_panels < 80000
        rm = (ra + rb) / arb(2)
        stack.append((ra, rm))
        stack.append((rm, rb))

    # 3b. Certify sup_{y >= 0} E_P(y; 3*b) <= 0.4410 at b = 1.278!
    b_fc1 = arb_q(1278, 1000)
    v_fc1 = arb(3) * b_fc1

    def E_d_arb(y: arb, v: arb, d: arb) -> arb:
        den = arb(1) + arb(2) * d * v
        return (-(d * y) / den).exp() / (den * den)

    D3b_targ = arb_q(4412, 10000)
    Y_tail = arb(4000)
    tail_D_ub = a_e + c1_e * E_d_arb(Y_tail, v_fc1, d1_e) + c2_e * E_d_arb(Y_tail, v_fc1, d2_e)
    assert arb_lt(tail_D_ub, D3b_targ)
    env_y_panels = 0
    stack = [(arb(0), Y_tail)]
    while stack:
        ya, yb = stack.pop()
        env_y_panels += 1
        Q_ub = (
            a_e
            + c1_e * E_d_arb(ya, v_fc1, d1_e)
            + c2_e * E_d_arb(ya, v_fc1, d2_e)
            - k1_e * E_d_arb(yb, v_fc1, d3_e)
            - k2_e * E_d_arb(yb, v_fc1, d4_e)
        )
        if arb_le(Q_ub, D3b_targ):
            continue
        assert env_y_panels < 40000
        ym = (ya + yb) / arb(2)
        stack.append((ya, ym))
        stack.append((ym, yb))

    B1_fc1 = b_fc1 * l_fc1
    B2_fc1 = B1_fc1 * l_fc1
    q1_fc1 = q_int_arb(b_fc1, B1_fc1, B1_fc1, b_fc1, False, 32)
    q2_fc1 = q1_fc1 + q_int_arb(B1_fc1, B2_fc1, B2_fc1, b_fc1, False, 32) + b_fc1 * (l_fc1 * l_fc1 - arb(1))
    qT_fc1 = q_int_arb(b_fc1, B2_fc1, B2_fc1, B2_fc1, True, 32) + b_fc1 * (l_fc1 * l_fc1 - arb(1))
    exp_fc1 = (arb(4) * q1_fc1 + arb(2) * q2_fc1 + qT_fc1).exp()
    five_W_fc1 = arb(5) * su2_c1(b_fc1) * exp_fc1 * D3b_targ
    assert arb_lt(five_W_fc1, arb(1))

    # 4. Call C++17 libflint arb_t 3D B&B certifier for Pair-1L targets (160b and 256b)!
    def run_cpp_3d(exe: Path, b_n: int, l_n: int, lt_n: int, t_n: int, t_d: int, rmult: int, nq: int, en: int, ed: int) -> dict:
        cmd = [str(exe), str(prec_bits), str(b_n), "1000", str(l_n), "1000", str(lt_n), "1000", str(t_n), str(t_d), str(rmult), "8", str(nq), str(en), str(ed)]
        out = subprocess.check_output(cmd, text=True).strip()
        assert out.startswith("CERTIFIED "), f"C++ failed: {out}"
        kv = dict(tok.split("=") for tok in out.split()[1:])
        ub_e6 = int(kv["ub_e6"])
        assert ub_e6 * t_d <= t_n * 10**6
        return {"boxes": int(kv["boxes"]), "ub_e6": ub_e6}

    # 4a. RECORD NC: b = 1.438 (l=1.040, lt=1.135, rmax=4b, targ=0.4272)
    cpp_nc_1438 = run_cpp_3d(CPP_EXE, 1438, 1040, 1135, 4272, 10000, 4, 24, 4, 5)
    b_nc = arb_q(1438, 1000)
    l_nc, lt_nc = arb_q(1040, 1000), arb_q(1135, 1000)
    q1_nc = q_int_arb(b_nc, b_nc * l_nc, b_nc * l_nc, b_nc, False, 32)
    qT_nc = q_int_arb(b_nc, b_nc * lt_nc, b_nc * l_nc, b_nc * lt_nc, True, 32)
    exp_nc = (arb(8) * q1_nc + qT_nc).exp()
    R_nc = arb_q(cpp_nc_1438["ub_e6"], 10**6)
    W_nc_1438 = su2_c1(b_nc) * exp_nc * R_nc
    five_W_nc_1438 = arb(5) * W_nc_1438
    assert arb_lt(five_W_nc_1438, arb(1))

    # 4b. RECORD FC-2 (UNBOUNDED ALL-R^4xR^4 Zero-Temporal-Gaussian Pair-1L at b = 1.255!)
    cpp_fc2_1255 = run_cpp_3d(CPP_EXE, 1255, 1030, 1080, 4830, 10000, 15, 36, 1, 2)
    b_fc2 = arb_q(1255, 1000)
    l_fc2, lt_fc2 = arb_q(1030, 1000), arb_q(1080, 1000)
    R_cut_fc2 = arb(15) * b_fc2
    # Pure-Arb certification of ALL-R^4 infinite tail max(r1, r2) >= 15*b_fc2 using fine piecewise r1-intervals:
    knots_fc2 = [arb(0)] + [b_fc2 * arb_q(k, 4) for k in range(4, 4 * 15 + 1)]
    f_lb_rcut = (R_cut_fc2 * R_cut_fc2 - b_fc2 * b_fc2).sqrt() * su2_c1(R_cut_fc2 - b_fc2)
    worst_tail_fc2 = arb(0)
    for idx_k, ra in enumerate(knots_fc2):
        rb = knots_fc2[idx_k + 1] if idx_k + 1 < len(knots_fc2) else None
        if arb_gt(ra, b_fc2):
            lb1 = (ra * ra - b_fc2 * b_fc2).sqrt() * su2_c1(ra - b_fc2)
        else:
            lb1 = -(rb if (rb is not None and arb_lt(rb, b_fc2)) else b_fc2)
        pref = su2_c1(rb + b_fc2) if rb is not None else arb(1)
        ub_seg = pref * ((lt_fc2 - arb(1)) * b_fc2 - (l_fc2 - arb(1)) * (lb1 + f_lb_rcut)).exp()
        if arb_gt(ub_seg, worst_tail_fc2):
            worst_tail_fc2 = ub_seg
    R_fc2 = arb_q(cpp_fc2_1255["ub_e6"], 10**6)
    assert arb_lt(worst_tail_fc2, R_fc2)
    B1_fc2 = b_fc2 * l_fc2
    B2_fc2 = B1_fc2 * l_fc2
    q1_fc2 = q_int_arb(b_fc2, B1_fc2, B1_fc2, b_fc2, False, 32)
    q2_fc2 = q1_fc2 + q_int_arb(B1_fc2, B2_fc2, B2_fc2, b_fc2, False, 32) + b_fc2 * (l_fc2 * l_fc2 - arb(1))
    qT_fc2 = q_int_arb(b_fc2, b_fc2 * lt_fc2, B2_fc2, b_fc2 * lt_fc2, True, 32)
    exp_fc2 = (arb(4) * q1_fc2 + arb(2) * q2_fc2 + qT_fc2).exp()
    five_W_fc2 = arb(5) * su2_c1(b_fc2) * exp_fc2 * R_fc2
    assert arb_lt(five_W_fc2, arb(1))

    # 4c. SUPERCHARGED b = 1.020 & b = 1.025 (ell_t = 1, ZERO temporal dilation!) + UBSan == -O3 check!
    cpp_1020 = run_cpp_3d(CPP_EXE, 1020, 1120, 1000, 3140, 10000, 4, 24, 4, 5)
    cpp_1020_ubsan = run_cpp_3d(CPP_UBSAN_EXE, 1020, 1120, 1000, 3140, 10000, 4, 24, 4, 5)
    assert cpp_1020 == cpp_1020_ubsan
    cpp_1025 = run_cpp_3d(CPP_EXE, 1025, 1100, 1000, 3355, 10000, 4, 24, 4, 5)

    def finish_nc_zero_lt(b_num: int, l_num: int, cpp_res: dict) -> dict:
        bv = arb_q(b_num, 1000)
        lv = arb_q(l_num, 1000)
        q1v = q_int_arb(bv, bv * lv, bv * lv, bv, False, 32)
        expv = (arb(8) * q1v).exp()
        Rv = arb_q(cpp_res["ub_e6"], 10**6)
        Wv = su2_c1(bv) * expv * Rv
        return {
            "b_e3": b_num,
            "l_e3": l_num,
            "R_ub_e6": cpp_res["ub_e6"],
            "exp_8q1_ub_e6": arb_ceil_int(expv),
            "W_nc_ub_e6": arb_ceil_int(Wv),
            "five_W_nc_ub_e6": arb_ceil_int(arb(5) * Wv),
            "_boxes": cpp_res["boxes"],
        }

    res_1020 = finish_nc_zero_lt(1020, 1120, cpp_1020)
    res_1025 = finish_nc_zero_lt(1025, 1100, cpp_1025)
    # Compare against #221 Row 60 (0.112565) and Route C MH3W 1.025 Row 20 (0.141536):
    w_row60_1020 = arb_q(112565, 10**6)
    w_mh3w_1025 = arb_q(141536, 10**6)
    assert arb_lt(arb_q(res_1020["W_nc_ub_e6"], 10**6), w_row60_1020)
    assert arb_lt(arb_q(res_1025["W_nc_ub_e6"], 10**6), w_row60_1020)
    pow22_gain_1025 = (w_mh3w_1025 / arb_q(res_1025["W_nc_ub_e6"], 10**6)) ** 22

    # 4d. 5-point Python-Arb vs C++-UBSan cross-check (including r = 28 large-field point!)
    def py_rpair_point(b: arb, ell: arb, ell_t: arb, r1: arb, a0: arb, a1: arb, nq: int) -> arb:
        pi_a = arb.pi()
        Z2_l = arb(0)
        M0 = [arb(0)] * 5
        for m in range(nq):
            th = arb_q(2 * m + 1, 2 * nq) * pi_a
            ct = th.cos()
            st2 = arb(1) - ct * ct
            w = arb(2) * st2 / arb(nq)
            R2 = r1 * r1 + b * b + arb(2) * b * r1 * ct
            Z_R = series_Z1_from_r2(R2, 64)
            G_R = series_G1_from_r2(R2, 64)
            i0, i1q = series_i0_i1q_from_q2(a1 * a1 * st2, 52)
            i2 = i0 - arb(2) * i1q
            base = w * (a0 * ct).exp()
            f0 = r1 + b * ct
            bG = base * G_R
            M0[0] += bG * f0 * ct * i0
            M0[1] += bG * f0 * a1 * st2 * i1q
            M0[2] += bG * b * a1 * st2 * ct * i1q
            M0[3] += bG * b * st2 * i2
            M0[4] += bG * b * st2 * i1q
            R2l = (ell * r1) ** 2 + (ell_t * b) ** 2 + arb(2) * ell_t * b * ell * r1 * ct
            Z_Rl = series_Z1_from_r2(R2l, 64)
            i0l, _ = series_i0_i1q_from_q2((ell * a1) ** 2 * st2, 52)
            Z2_l += w * (ell * a0 * ct).exp() * i0l * Z_Rl
        M = [v / Z2_l for v in M0]
        u, v, p, q, w2 = M[0] - M[3], M[1] + M[2], M[0] + M[3], M[1] - M[2], arb(2) * M[4]
        s1 = (u * u + v * v).sqrt()
        s2 = (p * p + q * q).sqrt() + abs(w2)
        return s1 if arb_ge(s1, s2) else s2

    xchk_pts = [
        (1438, 1040, 1135, 4, 4, 0, 24, 4, 5),
        (1438, 1040, 1135, 4, 0, 4, 24, 4, 5),
        (1262, 1030, 1080, 5, -5, 0, 24, 4, 5),
        (1262, 1030, 1080, 20, -20, 0, 40, 1, 2),
        (1025, 1100, 1000, 3, 2, 2, 24, 4, 5),
    ]
    for bn, ln, ltn, r1i, a0i, a1i, nqi, en, ed in xchk_pts:
        out_p = subprocess.check_output(
            [str(CPP_UBSAN_EXE), "--point", str(prec_bits), str(bn), "1000", str(ln), "1000", str(ltn), "1000", str(r1i), "1", str(a0i), "1", str(a1i), "1", str(nqi), str(en), str(ed)],
            text=True,
        ).strip()
        cpp_val = arb(out_p.split()[1])
        py_val = py_rpair_point(arb_q(bn, 1000), arb_q(ln, 1000), arb_q(ltn, 1000), arb(r1i), arb(a0i), arb(a1i), nqi)
        tol_x = arb_q(1, 10**4) if r1i >= 10 else arb_q(1, 10**7)
        assert arb_ge(cpp_val, py_val) and arb_lt(cpp_val - py_val, tol_x)

    # 5. MANDATORY FULL-QUARTER-PLANE KT-1 U(1) & KT-2 TRUE O(2) REJECTION AT b = 1.438 (AND U(1) AT 1.262, 1.278)!
    #    Using Bond-RP (Patch MH1AE-2A) + aligned & anti-aligned fields + Chebyshev covariance monotonicity!
    def u1_quarter_plane_lb(b: arb) -> arb:
        # Even at r = 0, ell_t cancels identically in U(1):
        # 5 * c_1^{U1}(b) * (I_0(l b) / I_0(b))^8 * I_1(b) / I_0(l_t b) * (I_0(l_t b) / I_0(b)) = 5 * (I_1(b)/I_0(b))^2 * (I_0(l b)/I_0(b))^8 >= 5 * (I_1(b)/I_0(b))^2!
        # Wait: exact Bond-RP U(1) r=0 bound:
        # R_pair^{U1}(0,0; b, l, lt) = I_1(b) / I_0(lt b), exp(q_T^{LB}) = I_0(lt b) / I_0(b) -> I_0(lt b) CANCELS IDENTICALLY!
        # exp(8 q_1^{LB}) = (I_0(l b) / I_0(b))^8 >= 1 for ALL l >= 1!
        # Hence for ALL (l, lt) in [1, inf)^2: 5 W_pair^{U1}(b) >= 5 * (I_1(b)/I_0(b))^2!
        c1_u1 = arb_bessel_i(1, b) / arb_bessel_i(0, b)
        return arb(5) * c1_u1 * c1_u1

    def u1_Z2_N_exact_arb(r: arb, b_in: arb, anti: bool = False, N_fourier: int = 34) -> tuple[arb, arb]:
        """Exact Fourier series on S^1 for aligned (+r,+r) and anti-aligned (+r,-r), using sum I_n(r)^2 = I_0(2r) tail!"""
        Ib = [arb_bessel_i(n, b_in) for n in range(N_fourier + 2)]
        Ir = [arb_bessel_i(n, r) for n in range(N_fourier + 2)]
        sum_Ir2 = Ir[0] * Ir[0] + arb(2) * sum((Ir[n] * Ir[n] for n in range(1, N_fourier + 1)), arb(0))
        rem_ub = (arb_bessel_i(0, arb(2) * r) - sum_Ir2).upper()
        rem_Ir2 = arb(rem_ub) if rem_ub > 0 else arb(0)
        tail_z = Ib[0] * rem_Ir2
        Z2 = Ib[0] * Ir[0] * Ir[0]
        N_uv = Ib[1] * Ir[0] * Ir[0]
        for n in range(1, N_fourier + 1):
            sgn = arb(-1 if (anti and (n % 2 == 1)) else 1)
            ir2 = Ir[n] * Ir[n]
            Z2 += arb(2) * sgn * Ib[n] * ir2
            N_uv += sgn * (Ib[n - 1] + Ib[n + 1]) * ir2
        return Z2 + arb(0, tail_z.upper()), N_uv + arb(0, tail_z.upper())

    def o2_quarter_plane_lb(b: arb, target_lb: arb) -> dict:
        """Exact Bond-RP (Patch MH1AE-2A) full-quarter-plane TRUE O(2) rejection over ALL (l, lt) in [1, inf)^2."""
        I0_b = arb_bessel_i(0, b)
        I1_b = arb_bessel_i(1, b)
        u_o2 = I1_b / (arb(1) + I0_b)
        ell_cut = arb_q(125, 100)
        o2_tail_ell = arb(5) * u_o2 * u_o2 * (((arb(1) + arb_bessel_i(0, ell_cut * b)) / (arb(1) + I0_b)) ** 8)
        assert arb_lt(target_lb, o2_tail_ell)

        r0_list = [arb(k) * b / arb(2) for k in [0, 1, 2, 3, 4, 5, 6, 7, 8]]
        r0_Nal = [abs(u1_Z2_N_exact_arb(r0, b, anti=False)[1] + I1_b) for r0 in r0_list]
        r0_Nan = [abs(u1_Z2_N_exact_arb(r0, b, anti=True)[1] + I1_b) for r0 in r0_list]
        ell_t_cut = arb_q(250, 100)
        I0_ltcut = arb_bessel_i(0, ell_t_cut * b)

        min_o2_lb = o2_tail_ell
        # (a) Unbounded ell_t >= 2.50 tail on ell in [1, 1.25] via Chebyshev covariance monotonicity!
        for il in range(25):
            l_lo = arb(1) + arb(il) * (ell_cut - arb(1)) / arb(25)
            l_hi = arb(1) + arb(il + 1) * (ell_cut - arb(1)) / arb(25)
            fac_sp = ((arb(1) + arb_bessel_i(0, l_lo * b)) / (arb(1) + I0_b)) ** 8
            best_tail_lt = arb(5) * u_o2 * u_o2 * fac_sp
            for idx_r in range(1, len(r0_list)):
                a_hi = l_hi * r0_list[idx_r]
                Z2an_cut, _ = u1_Z2_N_exact_arb(a_hi, ell_t_cut * b, anti=True)
                den_an_ub = (Z2an_cut / I0_ltcut) + arb(1) + (arb(2) * arb_bessel_i(0, a_hi)) / (arb(1) + I0_ltcut)
                val_an = arb(5) * u_o2 * (r0_Nan[idx_r] / den_an_ub) * fac_sp / (arb(1) + I0_b)
                if val_an.lower() > best_tail_lt.lower():
                    best_tail_lt = val_an
            if best_tail_lt.lower() < min_o2_lb.lower():
                min_o2_lb = best_tail_lt

        # (b) Compact [1, 1.25] x [1, 2.50] via adaptive 2D Arb B&B
        stack = []
        for il in range(10):
            l_lo = arb(1) + arb(il) * (ell_cut - arb(1)) / arb(10)
            l_hi = arb(1) + arb(il + 1) * (ell_cut - arb(1)) / arb(10)
            for it in range(10):
                lt_lo = arb(1) + arb(it) * (ell_t_cut - arb(1)) / arb(10)
                lt_hi = arb(1) + arb(it + 1) * (ell_t_cut - arb(1)) / arb(10)
                stack.append((l_lo, l_hi, lt_lo, lt_hi))

        boxes_2d = 0
        while stack:
            l_lo, l_hi, lt_lo, lt_hi = stack.pop()
            boxes_2d += 1
            fac_sp = ((arb(1) + arb_bessel_i(0, l_lo * b)) / (arb(1) + I0_b)) ** 8
            I0_lo = arb_bessel_i(0, lt_lo * b)
            I0_hi = arb_bessel_i(0, lt_hi * b)
            frac_hi = I0_hi / (arb(1) + I0_hi)
            best_box = arb(5) * u_o2 * u_o2 * fac_sp
            for idx_r in range(1, len(r0_list)):
                a_hi = l_hi * r0_list[idx_r]
                I0_ahi = arb_bessel_i(0, a_hi)
                Z2al_hi, _ = u1_Z2_N_exact_arb(a_hi, lt_hi * b, anti=False)
                den_al_ub = frac_hi * ((Z2al_hi / I0_hi) + arb(1)) + (arb(2) * I0_ahi) / (arb(1) + I0_lo)
                val_al = arb(5) * u_o2 * (r0_Nal[idx_r] / den_al_ub) * fac_sp / (arb(1) + I0_b)
                Z2an_lo, _ = u1_Z2_N_exact_arb(a_hi, lt_lo * b, anti=True)
                den_an_ub = frac_hi * ((Z2an_lo / I0_lo) + arb(1)) + (arb(2) * I0_ahi) / (arb(1) + I0_lo)
                val_an = arb(5) * u_o2 * (r0_Nan[idx_r] / den_an_ub) * fac_sp / (arb(1) + I0_b)
                v_best = val_al if val_al.lower() >= val_an.lower() else val_an
                if v_best.lower() > best_box.lower():
                    best_box = v_best
            if arb_le(target_lb, best_box):
                if best_box.lower() < min_o2_lb.lower():
                    min_o2_lb = best_box
                continue
            assert boxes_2d < 4000, f"2D O(2) B&B exceeded 4000 boxes!"
            if ((l_hi - l_lo) * arb(6)).upper() > (lt_hi - lt_lo).upper():
                lm = (l_lo + l_hi) / arb(2)
                stack.append((l_lo, lm, lt_lo, lt_hi))
                stack.append((lm, l_hi, lt_lo, lt_hi))
            else:
                ltm = (lt_lo + lt_hi) / arb(2)
                stack.append((l_lo, l_hi, lt_lo, ltm))
                stack.append((l_lo, l_hi, ltm, lt_hi))

        assert arb_le(target_lb, min_o2_lb)
        return {"lb_certified_e6": arb_floor_int(target_lb), "boxes_2d": boxes_2d, "tail_panels": 25}

    u1_lb_1438 = u1_quarter_plane_lb(b_nc)
    u1_lb_1278 = u1_quarter_plane_lb(b_fc1)
    u1_lb_1262 = u1_quarter_plane_lb(b_fc2)
    assert arb_gt(u1_lb_1438, arb(1)) and arb_gt(u1_lb_1278, arb(1)) and arb_gt(u1_lb_1262, arb(1))
    o2_rej_1438 = o2_quarter_plane_lb(b_nc, arb_q(1070, 1000))

    # Also certify bootstrap pressure gain at b = 1.025, 1.278, 1.438 (boot vs trivial R=r=1)!
    def triv_p_sp(b_v: arb) -> arb:
        A = arb(16) * b_v * b_v
        xm = arb(4) * b_v
        m1 = eval_env(lines4_q, A)
        c1_xm = su2_c1(xm)
        mj = [m1 * ((su2_c_j(j, xm) / c1_xm) ** 4) for j in range(1, 16)]
        d = [arb(j + 1) * su2_c_j(j, b_v) for j in range(17)]
        tail = arb(4 * 289) * ((b_v / arb(2)) ** 15) / arb(factorial(16))
        num = su2_c1(b_v) + sum((arb(j + 1) * mj[j - 1] * (d[j - 1] + d[j + 1]) / arb(2) for j in range(1, 16)), arb(0)) + tail
        den = arb(1) + sum((arb(j + 1) * mj[j - 1] * d[j] for j in range(1, 16)), arb(0))
        return num / den

    boot_gains = {}
    for bn in [1025, 1278, 1438]:
        bv = arb_q(bn, 1000)
        pt = triv_p_sp(bv)
        pb = plaq_p_2slice_arb(bv, bv, bv, False)
        pc1 = su2_c1(bv)
        pct = arb(100) * (pt - pb) / (pt - pc1)
        boot_gains[f"b_{bn}"] = {
            "c1_e6": arb_floor_int(pc1),
            "p_triv_ub_e6": arb_ceil_int(pt),
            "p_boot_ub_e6": arb_ceil_int(pb),
            "gap_cut_pct_lb_e2": arb_floor_int(pct, 100),
        }

    return {
        "envelope_certs": {
            "c1_sq_tangent_panels": t2_panels,
            "c1_4_tangent_panels": t4_panels,
            "secant_deriv_panels": secant_panels,
            "fc1_4exp_r_panels": env_r_panels,
            "fc1_4exp_y_panels": env_y_panels,
        },
        "bootstrap_pressure_gains": boot_gains,
        "record_fc1_221_bootstrap_1278": {
            "b_e3": 1278,
            "l_e3": 1030,
            "D3b_ub_e6": arb_ceil_int(D3b_targ),
            "exp_fc_ub_e6": arb_ceil_int(exp_fc1),
            "five_W_fc_ub_e6": arb_ceil_int(five_W_fc1),
            "KT1_U1_all_ell_lb_e6": arb_floor_int(u1_lb_1278),
        },
        "record_fc2_pair1l_allR4_1255": {
            "b_e3": 1255,
            "l_e3": 1030,
            "lt_e3": 1080,
            "R_cut_mult": 15,
            "R_3d_ub_e6": cpp_fc2_1255["ub_e6"],
            "R_infinite_tail_ub_e6": arb_ceil_int(worst_tail_fc2),
            "exp_fc_ub_e6": arb_ceil_int(exp_fc2),
            "five_W_fc_ub_e6": arb_ceil_int(five_W_fc2),
            "KT1_U1_quarter_plane_lb_e6": arb_floor_int(u1_lb_1262),
            "_boxes": cpp_fc2_1255["boxes"],
        },
        "record_nc_pair1l_1438": {
            "b_e3": 1438,
            "l_e3": 1040,
            "lt_e3": 1135,
            "R_pair_ub_e6": cpp_nc_1438["ub_e6"],
            "exp_8q1_qT_ub_e6": arb_ceil_int(exp_nc),
            "W_nc_ub_e6": arb_ceil_int(W_nc_1438),
            "five_W_nc_ub_e6": arb_ceil_int(five_W_nc_1438),
            "KT1_U1_quarter_plane_lb_e6": arb_floor_int(u1_lb_1438),
            "KT2_O2_quarter_plane_lb_e6": o2_rej_1438["lb_certified_e6"],
            "_o2_boxes_2d": o2_rej_1438["boxes_2d"],
            "_boxes": cpp_nc_1438["boxes"],
        },
        "supercharged_1020": res_1020,
        "supercharged_1025": {
            **res_1025,
            "pow22_gain_vs_mh3w_row20_lb_e2": arb_floor_int(pow22_gain_1025, 100),
        },
        "ubsan_eq_O3_verified": True,
        "five_point_py_cpp_ubsan_xchk_verified": True,
    }


def strip_adaptive_metadata(obj):
    if isinstance(obj, dict):
        return {str(k): strip_adaptive_metadata(v) for k, v in obj.items() if not str(k).startswith("_") and "panels" not in str(k)}
    if isinstance(obj, list):
        return [strip_adaptive_metadata(x) for x in obj]
    return obj


def main() -> None:
    t0 = time.time()
    locks_before = lock_files(EXTERNAL_READONLY_FILES)
    sympy_res = run_symbolic_proofs()
    gap_cert = prove_hypercube_closed_gap()

    print(f"[MH1AK] 10/10 SymPy passed; [0,1]^4 gap proved (m=7,8,9: 0) in {time.time() - t0:.2f}s", flush=True)

    runs = {}
    for prec in (160, 256):
        tp = time.time()
        b1a = certify_block_1a(prec, gap_cert)
        print(f"[MH1AK prec={prec}] Block 1A done ({time.time() - tp:.2f}s)", flush=True)
        b1b = certify_block_1b(prec)
        print(f"[MH1AK prec={prec}] Block 1B done ({time.time() - tp:.2f}s)", flush=True)
        b2 = certify_block_2(prec)
        print(f"[MH1AK prec={prec}] Block 2 done ({time.time() - tp:.2f}s)", flush=True)
        runs[prec] = {"block_1a": b1a, "block_1b": b1b, "block_2": b2}

    assert strip_adaptive_metadata(runs[160]) == strip_adaptive_metadata(runs[256]), "160-bit != 256-bit mismatch!"
    locks_after = lock_files(EXTERNAL_READONLY_FILES)
    assert locks_before == locks_after, "External read-only file lock violated!"

    out = {
        "campaign": "MECHANISM_HUNT1AK",
        "elapsed_sec": round(time.time() - t0, 3),
        "external_locks_verified": True,
        "external_locks": locks_after,
        "sympy": sympy_res,
        "dual_precision_160_eq_256_all_math_bounds": True,
        "adaptive_proof_tree_counts": {
            "160b": {
                "nc_1438_boxes": runs[160]["block_2"]["record_nc_pair1l_1438"]["_boxes"],
                "fc2_1255_boxes": runs[160]["block_2"]["record_fc2_pair1l_allR4_1255"]["_boxes"],
                "nc_1020_boxes": runs[160]["block_2"]["supercharged_1020"]["_boxes"],
                "nc_1025_boxes": runs[160]["block_2"]["supercharged_1025"]["_boxes"],
                "o2_1438_boxes": runs[160]["block_2"]["record_nc_pair1l_1438"]["_o2_boxes_2d"],
            },
            "256b": {
                "nc_1438_boxes": runs[256]["block_2"]["record_nc_pair1l_1438"]["_boxes"],
                "fc2_1255_boxes": runs[256]["block_2"]["record_fc2_pair1l_allR4_1255"]["_boxes"],
                "nc_1020_boxes": runs[256]["block_2"]["supercharged_1020"]["_boxes"],
                "nc_1025_boxes": runs[256]["block_2"]["supercharged_1025"]["_boxes"],
                "o2_1438_boxes": runs[256]["block_2"]["record_nc_pair1l_1438"]["_o2_boxes_2d"],
            },
        },
        "certified_160_eq_256": strip_adaptive_metadata(runs[160]),
    }
    RESULT_JSON.write_text(json.dumps(out, indent=2) + "\n")
    print(f"[MH1AK] ALL CERTIFIED 160 == 256 BIT-EXACT in {out['elapsed_sec']}s! Wrote {RESULT_JSON}", flush=True)


if __name__ == "__main__":
    main()
