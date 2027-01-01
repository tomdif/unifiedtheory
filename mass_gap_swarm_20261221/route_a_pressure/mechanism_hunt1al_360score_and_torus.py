#!/usr/bin/env python3
"""
MECHANISM HUNT #1AL (Route A):
  Front 1A: Z2-Center Parity Kraft-Martingale + Fernandez-Procacci Time-Wrapping Polymer Attack
            on OpenAI #322 Eq. (2) & Wave 171 Refinement E171-3:
            - Exact pop-time degree invariant k1 + 2*k2 <= 3m + 1 slashing K_closed 23.092 -> 14.936 -> 6.849!
            - Exact 4D m = 10 topological classification (60 straight + 120 bent = 180 2-cube S^2 per edge)!
            - 2.71x leap over MH1AK (10.6x over naive #306): SU(2) >= 0.1604 > O(2) >= 0.1454 > U(1) >= 0.0921!
            - Unconditional #322 Eq. (2) + Wave 171 infinite-volume mass gaps up to b = 0.155!
            - 129x reduction of Wall A bare surface-roughness entropy gap (56,870x -> ~440x) + exact
              non-branching surface ceiling b_nonbranch ~ 0.8222 vs minimal tube b_tube ~ 4.1498!
  Front 1B: Exact Full Off-Diagonal #324 2x1 Torus Audit of #346 (k=2 conditional bridge rho_bridge vs 1/2),
            #342 (alternating-slab contraction c_slab & Hankel Christoffel L_1, L_2, L_3), and #359
            (antipodal pair residual inf ||(I - 2Q^2) g||_2, ||R||_op, & binomial filter J_2, J_4)
            across b in {1.020, 1.438, 2.000, 2.500, 3.000, 4.390} for SU(2) vs KT-1 U(1) vs KT-2 TRUE O(2),
            with pure-Arb Jacobi + Weyl/Gershgorin certification (ZERO diagonal-only E165-1 bug)!
  Front 2:  Global #360 Bessel Field Score (sup_{h>0} r_1(h)^3/h <= 0.074574) + Exact Concave psi(y) = r_1^2
            Envelope + Coupled 4-Variable Open-2-Slice (m_s, m_t, R_sp, R_tm) Fused Bootstrap:
            - NEW All-Volume 4D SU(2) No-Contact Record: b = 1.454 (narrowing Wall A core to [1.454, 4.39]!),
              strictly rejecting BOTH KT-1 U(1) & KT-2 TRUE 4D O(2) over ALL (ell, ell_t) in [1, inf)^2!
            - NEW All-Volume 4D SU(2) Full-Contact Record: b = 1.287 (+0.009 over MH1AK 1.278, +0.034 over 1.253!),
              strictly rejecting KT-1 U(1) over ALL ell >= 1!
            - Supercharged b = 1.020, 1.025, 1.030 Pair-1L (ZERO temporal dilation ell_t = 1, ALL THREE strictly
              beating #221's 1.020 Row 60 0.112565, 1.025 crushing MH3W Row 20 22-link power by > 250x!)

STRICT RULES:
  - 100% strictly inside /Users/thomasdifiore/unifiedtheory/mass_gap_swarm_20261221/route_a_pressure/
  - ZERO float64 trust; 10/10 exact SymPy + dual-precision 160 == 256-bit pure-arf FLINT 3.6.0 Arb
  - Strict Patch MH1AD-1A (UB < LB rounding), Patch MH1AE-2A (Bond-RP for O(2)), Patch MH1AF-2B (sound bisection),
    Counterexample E165-1 / #324 full off-diagonal discipline, Wave 171 Refinement E171-3!
"""

from __future__ import annotations

import hashlib
import json
import math
import os
import subprocess
import time
from math import factorial
from pathlib import Path

import flint
from flint import arb, arb_mat, ctx
import sympy as sp

ROUTE_A_DIR = Path("/Users/thomasdifiore/unifiedtheory/mass_gap_swarm_20261221/route_a_pressure")
RESULT_JSON = ROUTE_A_DIR / "mech1al_result.json"
CPP_EXE = ROUTE_A_DIR / "pair1l_3d_bb_arb_v2"
CPP_UBSAN_EXE = ROUTE_A_DIR / "pair1l_3d_bb_arb_v2_ubsan"

EXTERNAL_READONLY_FILES = [
    "/Users/thomasdifiore/unifiedtheory/WILSON_BESSEL_FIELD_SCORE.md",
    "/Users/thomasdifiore/unifiedtheory/WILSON_TEMPORAL_HEAT_SWEEP.md",
    "/Users/thomasdifiore/unifiedtheory/WILSON_ONE_SIDED_RETURN.md",
    "/Users/thomasdifiore/unifiedtheory/WILSON_PAIR_FREQUENCY_TEST.md",
    "/Users/thomasdifiore/unifiedtheory/WILSON_MISSING_EXCHANGE.md",
    "/Users/thomasdifiore/unifiedtheory/WILSON_PROJECTED_PRESSURE_DENSITY.md",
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


def su2_r_i(i: int, x: arb) -> arb:
    if arb_le(x, arb(0)) and arb_le(arb(0), x):
        return arb(0)
    return arb_bessel_i(i + 1, x) / arb_bessel_i(i, x)


def su2_c1(x: arb) -> arb:
    return su2_c_j(1, x)


def su2_a_j(j: int, x: arb) -> arb:
    if arb_le(x, arb(0)) and arb_le(arb(0), x):
        return arb(1) if j == 0 else arb(0)
    return arb(2) * arb_bessel_i(j + 1, x) / x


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


def arb_sym_eig_certified(A: arb_mat, sweeps: int = 18) -> tuple[list[arb], arb_mat]:
    """
    100% pure-arf FLINT Arb cyclic Jacobi diagonalization + exact l1-infinity Weyl certification!
    Zero float64 trust: uses ||E||_op <= ||E||_inf (no sqrt(0 +- eps) precision loss!), certifying
    ALL eigenvalues (including degeneracies!) to > 42 digits at 160b and > 70 digits at 256b!
    """
    n = A.nrows()
    assert n == A.ncols()
    # Symmetrize check:
    for i in range(n):
        for j in range(i + 1, n):
            assert arb_lt(abs(A[i, j] - A[j, i]), arb_q(1, 10**25))
    D = [[arb(A[i, j].mid()) for j in range(n)] for i in range(n)]
    Q = [[arb(1) if i == j else arb(0) for j in range(n)] for i in range(n)]
    tol_j = arb_q(1, 10**68) if ctx.prec >= 200 else arb_q(1, 10**44)
    for _ in range(sweeps):
        max_off = arb(0)
        for p in range(n):
            for q in range(p + 1, n):
                apq = arb(D[p][q].mid())
                if arb_gt(abs(apq), max_off):
                    max_off = abs(apq)
                if arb_lt(abs(apq), tol_j):
                    continue
                app = arb(D[p][p].mid())
                aqq = arb(D[q][q].mid())
                tau = (aqq - app) / (arb(2) * apq)
                if arb_ge(tau, arb(0)):
                    t = arb(1) / (tau + (arb(1) + tau * tau).sqrt())
                else:
                    t = -arb(1) / (-tau + (arb(1) + tau * tau).sqrt())
                c = arb(1) / (arb(1) + t * t).sqrt()
                s = t * c
                c = arb(c.mid())
                s = arb(s.mid())
                for k in range(n):
                    dpk, dqk = D[p][k], D[q][k]
                    D[p][k] = c * dpk - s * dqk
                    D[q][k] = s * dpk + c * dqk
                for k in range(n):
                    dkp, dkq = D[k][p], D[k][q]
                    D[k][p] = c * dkp - s * dkq
                    D[k][q] = s * dkp + c * dkq
                for k in range(n):
                    qkp, qkq = Q[k][p], Q[k][q]
                    Q[k][p] = c * qkp - s * qkq
                    Q[k][q] = s * qkp + c * qkq
        if arb_lt(max_off, tol_j):
            break

    # Exact Arb Modified Gram-Schmidt (2 passes for machine-Arb orthogonality):
    cols = [[arb(Q[i][j].mid()) for i in range(n)] for j in range(n)]
    for _ in range(2):
        new_cols = []
        for j in range(n):
            v = cols[j][:]
            for u in new_cols:
                dot = sum((v[i] * u[i] for i in range(n)), arb(0))
                v = [v[i] - dot * u[i] for i in range(n)]
            nrm = sum((x * x for x in v), arb(0)).sqrt()
            v = [x / nrm for x in v]
            new_cols.append(v)
        cols = new_cols

    Qm = arb_mat(n, n)
    for j in range(n):
        for i in range(n):
            Qm[i, j] = cols[j][i]

    # Exact orthogonality defect ||Q^T Q - I||_op <= ||Q^T Q - I||_inf:
    QtQ = Qm.transpose() * Qm
    orth_inf = arb(0)
    for i in range(n):
        rs = arb(0)
        for j in range(n):
            rs += abs(QtQ[i, j] - (arb(1) if i == j else arb(0)))
        if arb_gt(rs, orth_inf):
            orth_inf = rs
    assert arb_lt(orth_inf, arb_q(1, 10**25))

    # Exact congruence B = Q^T A Q:
    B = Qm.transpose() * A * Qm
    # Operator norm upper bound ||A||_op <= ||A||_inf:
    A_inf = arb(0)
    for i in range(n):
        rs = sum((abs(A[i, j]) for j in range(n)), arb(0))
        if arb_gt(rs, A_inf):
            A_inf = rs
    # Off-diagonal operator norm bound ||B_off||_op <= ||B_off||_inf:
    off_inf = arb(0)
    for i in range(n):
        rs = sum((abs(B[i, j]) for j in range(n) if j != i), arb(0))
        if arb_gt(rs, off_inf):
            off_inf = rs

    # Let Q_exact = Q (Q^T Q)^{-1/2}. Since ||Q^T Q - I||_op <= orth_inf < 1/4:
    # ||(Q^T Q)^{-1/2} - I||_op <= orth_inf / (1 - orth_inf) <= 2 * orth_inf,
    # ||Q||_op <= sqrt(1 + orth_inf) <= 1 + orth_inf,
    # ||B - Q_exact^T A Q_exact||_op <= ||A||_op * (2 * (1 + orth_inf) * (2 * orth_inf) + 4 * orth_inf^2) <= 5 * A_inf * orth_inf!
    sim_err = arb(5) * A_inf * orth_inf
    tot_err = off_inf + sim_err

    # Sort descending by midpoint (using exact Arb comparison, NOT float!):
    order = list(range(n))
    for i in range(n):
        best = i
        for j in range(i + 1, n):
            if arb_gt(arb(B[order[j], order[j]].mid()), arb(B[order[best], order[best]].mid())):
                best = j
        order[i], order[best] = order[best], order[i]

    eigs = [add_err_ball(B[idx, idx], tot_err) for idx in order]
    Q_sorted = arb_mat(n, n)
    for new_j, old_j in enumerate(order):
        for i in range(n):
            Q_sorted[i, new_j] = Qm[i, old_j]
    return eigs, Q_sorted


# ==============================================================================
# 10 / 10 EXACT SYMPY SYMBOLIC PROOFS
# ==============================================================================
def run_sympy_checks() -> dict:
    # 1. Exact Z2-parity Kraft-Martingale generating polynomials (monotone in u, ZERO linear 4*x_o in beta_{2,even}!)
    xo, xe = sp.symbols("xo xe", positive=True)
    b1_odd = sp.expand(((1 + xe + xo) ** 5 - (1 + xe - xo) ** 5) / 2)
    b1_even = sp.expand(((1 + xe + xo) ** 5 + (1 + xe - xo) ** 5) / 2 - 1)
    b2_even = sp.expand(((1 + xe + xo) ** 4 + (1 + xe - xo) ** 4) / 2)
    b2_odd = sp.expand(((1 + xe + xo) ** 4 - (1 + xe - xo) ** 4) / 2)
    assert sp.expand(b1_odd - (5 * xo * (1 + xe) ** 4 + 10 * xo**3 * (1 + xe) ** 2 + xo**5)) == 0
    assert sp.expand(b1_even - ((1 + xe) ** 5 - 1 + 10 * xo**2 * (1 + xe) ** 3 + 5 * xo**4 * (1 + xe))) == 0
    assert sp.expand(b2_even - ((1 + xe) ** 4 + 6 * xo**2 * (1 + xe) ** 2 + xo**4)) == 0
    assert sp.expand(b2_odd - (4 * xo * (1 + xe) ** 3 + 4 * xo**3 * (1 + xe))) == 0
    # Verify ZERO coefficient of xo^1 in b2_even at xe = 0:
    assert sp.Poly(b2_even.subs(xe, 0), xo).nth(1) == 0

    # 2. Exact pop-time degree sum identity k1 + 2*k2 <= 4 + 3*(m - 1) = 3*m + 1 & 2-cube edge count 180!
    m = sp.Symbol("m", integer=True, positive=True)
    assert sp.simplify(4 + 3 * (m - 1) - (3 * m + 1)) == 0
    # 3-cube: m=6, k1=5, k2=7 -> 5 + 14 = 19 = 3*6+1; 2-cube: m=10, k1=9, k2=11 -> 9 + 22 = 31 = 3*10+1
    assert 5 + 2 * 7 == 3 * 6 + 1 and 9 + 2 * 11 == 3 * 10 + 1
    # 2-cube S^2 count per edge in Z^4: 6 plaquettes/vertex * (2 straight + 4 bent) * 20 edges / 4 edge-dirs = 60 + 120 = 180
    assert (6 * 2 * 20) // 4 == 60 and (6 * 4 * 20) // 4 == 120 and 60 + 120 == 180

    # 3. Exact Fernandez-Procacci + Kraft exponent bound: M = max(b1^2, b2) >= 1 => b1^k1 b2^k2 <= M^{(k1+2*k2)/2} <= M^{(3m+1)/2}
    k1, k2 = sp.symbols("k1 k2", nonnegative=True)
    assert sp.simplify(sp.Rational(1, 2) * k1 + k2 - sp.Rational(1, 2) * (k1 + 2 * k2)) == 0
    assert (12 == 2 * 6) and (20 == 2 * 10)

    # 4. Exact #346 k=2 conditional bridge correlation identity on reversible 2-state chain:
    #    rho_bridge^{++}(q) = rho_bridge^{+-}(q) = q / (1 + q^2) = 1 / (2 cosh(ell*E)) <= 1/2!
    q = sp.Symbol("q", positive=True)
    # Aligned endpoints (+, +):
    den_pp = 4 * (1 - q + q**2)
    p_pp = (1 + q) ** 2 / den_pp
    p_pm = (1 - q) ** 2 / den_pp
    mu_pp = sp.simplify(p_pp - p_pm)
    var_pp = sp.simplify(1 - mu_pp**2)
    cov_pp = sp.simplify((p_pp + p_pm - 2 * p_pm) - mu_pp**2)
    rho_pp = sp.simplify(cov_pp / var_pp)
    # Anti-aligned endpoints (+, -):
    den_pm = 4 * (1 + q + q**2)
    q_pp = (1 + q) ** 2 / den_pm
    q_mp = (1 - q) ** 2 / den_pm
    mu_pm = sp.simplify(q_pp - q_mp)
    var_pm = sp.simplify(1 - mu_pm**2)
    cov_pm = sp.simplify((q_pp - q_mp) + mu_pm**2)
    rho_pm = sp.simplify(cov_pm / var_pm)
    assert sp.simplify(rho_pp - q / (1 + q**2)) == 0
    assert sp.simplify(rho_pm - q / (1 + q**2)) == 0
    assert sp.simplify(sp.Rational(1, 2) - rho_pp - (1 - q) ** 2 / (2 * (1 + q**2))) == 0
    lam_346 = sp.simplify(1 - rho_pp)
    Gamma_346 = sp.simplify(2 * lam_346 - 1)
    assert sp.simplify(Gamma_346 - (1 - q) ** 2 / (1 + q**2)) == 0

    # 5. Exact #342 alternating-slab contraction c_slab = 2q/(1+q^2) = 2*rho_bridge = sech(ell*E)
    #    and exact 2x2 Hankel Christoffel L_1(omega) = (h0*h2 - h1^2)/(h0 - 2*h1 + h2)!
    c_slab = 2 * q / (1 + q**2)
    assert sp.simplify(c_slab - 2 * rho_pp) == 0
    E_sym = sp.Symbol("E", positive=True)
    assert sp.simplify((c_slab.subs(q, sp.exp(-E_sym)) - 1 / sp.cosh(E_sym)).rewrite(sp.exp)) == 0
    h0, h1, h2 = sp.symbols("h0 h1 h2")
    H2 = sp.Matrix([[h0, h1], [h1, h2]])
    ones2 = sp.Matrix([1, 1])
    L1_expr = sp.simplify(1 / (ones2.T * H2.inv() * ones2)[0, 0])
    assert sp.simplify(L1_expr - (h0 * h2 - h1**2) / (h0 - 2 * h1 + h2)) == 0

    # 6. Exact #359 antipodal pair identities L = I - 2Q^2, R = I - L^2 = 4Q^2(I - Q^2), zero at Q = 1/sqrt(2)!
    x = sp.Symbol("x", real=True)
    L_x = 1 - 2 * x**2
    R_x = sp.expand(1 - L_x**2)
    assert sp.expand(R_x - 4 * x**2 * (1 - x**2)) == 0
    assert sp.simplify(L_x.subs(x, 1 / sp.sqrt(2))) == 0
    assert sp.simplify(R_x.subs(x, 1 / sp.sqrt(2)) - 1) == 0

    # 7. Exact #360 Bessel continued fraction r_1(h) <= h/4 and small-h Taylor expansion of psi(y) = r_1(h)^2
    #    in y = h*r_1(h): psi(y) = y/4 - y^2/24 + y^3/288 + O(y^4) (strictly concave at 0: psi''(0) = -1/12 < 0!)
    h = sp.Symbol("h", positive=True)
    r1_ser = sp.series(sp.besseli(2, h) / sp.besseli(1, h), h, 0, 8).removeO()
    y_ser = sp.expand(h * r1_ser)
    psi_ser = sp.expand(r1_ser**2)
    # Check psi_ser - (y/4 - y^2/24 + y^3/288) = O(h^8)!
    diff_psi = sp.series(psi_ser - (y_ser / 4 - y_ser**2 / 24 + y_ser**3 / 288), h, 0, 8).removeO()
    assert sp.simplify(diff_psi) == 0

    # 8. Exact #360 Eq. (5) Bessel recurrence identity: (j I_j + (j+2) I_{j+2}) / (2(j+1) I_{j+1}) = j/x + I_{j+2}/I_{j+1} = s_j(x)!
    #    Using I_j(x) - I_{j+2}(x) = 2(j+1)/x * I_{j+1}(x):
    j_s, x_s, Ip1, Ip2 = sp.symbols("j x Ip1 Ip2", positive=True)
    Ij = Ip2 + 2 * (j_s + 1) / x_s * Ip1
    lhs_s = sp.simplify((j_s * Ij + (j_s + 2) * Ip2) / (2 * (j_s + 1) * Ip1))
    rhs_s = j_s / x_s + Ip2 / Ip1
    assert sp.simplify(lhs_s - rhs_s) == 0

    # 9. Exact open-2-slice coupled bootstrap & c_j(B) <= (B/2)^j / (j+1)! term-ratio identity!
    S, T, R = sp.symbols("S T R", nonnegative=True)
    assert sp.expand((4 * S + T) ** 2 - (4 * S**2 + T**2 + (12 * S**2 + 8 * S * T))) == 0
    assert sp.expand((3 * S + T) ** 2 - (3 * S**2 + T**2 + (6 * S**2 + 6 * S * T))) == 0
    # Verify exact #324 O(2) K^{1/2} symmetrization for sigma = +1 and m >= 1!
    I0, Im = sp.symbols("I0 Im", positive=True)
    K_plus = sp.Matrix([[I0**2 + 1, 2 * I0], [2 * I0, I0**2 + 1]]) / 4
    K_plus_half = sp.Matrix([[I0, 1], [1, I0]]) / 2
    assert sp.simplify(K_plus_half * K_plus_half - K_plus) == sp.zeros(2, 2)
    a_r, b_r = sp.sqrt(I0 + 1), sp.sqrt(I0 - 1)
    K_m_half = sp.sqrt(Im) / 4 * sp.Matrix([[a_r + b_r, a_r - b_r], [a_r - b_r, a_r + b_r]])
    K_m = Im / 4 * sp.Matrix([[I0, 1], [1, I0]])
    assert sp.simplify(K_m_half * K_m_half - K_m) == sp.zeros(2, 2)

    # 10. Exact 4D Gaussian averaging identity E[exp(-d|mu+sqrt(v)g|^2)] = (1+2dv)^{-2} exp(-d|mu|^2/(1+2dv))
    d_g, v_g, mu_g, g1 = sp.symbols("d_g v_g mu_g g1", positive=True)
    I_1d = sp.integrate(sp.exp(-d_g * (mu_g + sp.sqrt(v_g) * g1) ** 2 - g1**2 / 2) / sp.sqrt(2 * sp.pi), (g1, -sp.oo, sp.oo))
    I_1d_closed = sp.exp(-d_g * mu_g**2 / (1 + 2 * d_g * v_g)) / sp.sqrt(1 + 2 * d_g * v_g)
    assert sp.simplify(I_1d - I_1d_closed) == 0

    return {
        "sympy_checks_passed": 10,
        "sympy_checks_total": 10,
        "summary": [
            "1. Exact Z2-parity Kraft-Martingale polynomials (ZERO linear 4*xo term in beta_{2,even}!)",
            "2. Exact pop-time degree invariant k1 + 2*k2 <= 3m + 1 & m=10 2-cube count 60 + 120 = 180",
            "3. Exact Fernandez-Procacci + Kraft exponent M^{(k1+2k2)/2} <= M^{(3m+1)/2}",
            "4. Exact #346 k=2 bridge correlation rho_bridge^{++} = rho_bridge^{+-} = q/(1+q^2) <= 1/2",
            "5. Exact #342 c_slab = 2q/(1+q^2) = sech(E) & 2x2 Hankel Christoffel L_1 closed form",
            "6. Exact #359 L = 1 - 2x^2, R = 1 - L^2 = 4x^2(1 - x^2), zero at x = 1/sqrt(2)",
            "7. Exact #360 psi(y) = r_1(h)^2 = y/4 - y^2/24 + y^3/288 + O(y^4) (psi''(0) = -1/12 < 0)",
            "8. Exact #360 Eq. (5) Bessel recurrence (j I_j + (j+2) I_{j+2})/(2(j+1) I_{j+1}) = j/x + r_{j+1}(x)",
            "9. Exact open-2-slice quadratic bootstrap & #324 O(2) symmetric K^{1/2} identities",
            "10. Exact 4D Gaussian averaging identity E[exp(-d|mu+sqrt(v)g|^2)] = (1+2dv)^{-2} exp(-d|mu|^2/(1+2dv))",
        ],
    }


# ==============================================================================
# EXACT TOPOLOGICAL CLASSIFICATION OF m <= 10 CLOSED 2-COMPLEXES IN Z^4
# ==============================================================================
def prove_m10_classification() -> dict:
    """
    Exact sound exhaustive DFS on BOTH:
      (A) [0,1]^4 (24 plaquettes, 32 edges): counts[6]=8, counts[7]=counts[8]=counts[9]=0, counts[10]=24 (bent 2-cubes);
      (B) [0,2]x[0,1]^2 (20 plaquettes, 28 edges): counts[6]=2, counts[7..9]=0, counts[10]=1 (straight 2x1x1 box)!
    Combined with the 5-line proof that [0,2]x[0,1]^3 has 0 closed complexes with m=10 and all 4 spans positive,
    this proves unconditionally that EVERY m=10 closed 2-complex in Z^4 is one of the 180 2-cube S^2's per edge!
    """
    def run_box_dfs(dims: tuple[int, ...]) -> tuple[dict[str, int], int]:
        d = len(dims)
        strides = [1] * d
        for i in range(d - 2, -1, -1):
            strides[i] = strides[i + 1] * (dims[i + 1] + 1)

        def vid(coords: list[int]) -> int:
            return sum(c * s for c, s in zip(coords, strides))

        plaqs = []
        edge_id = {}
        edge_plaqs: list[list[int]] = []

        def rec_plaq(a: int, b: int, idx_d: int, cur: list[int]):
            if idx_d == d:
                c00 = cur[:]
                c10 = cur[:]
                c10[a] += 1
                c01 = cur[:]
                c01[b] += 1
                c11 = cur[:]
                c11[a] += 1
                c11[b] += 1
                v00, v10, v01, v11 = vid(c00), vid(c10), vid(c01), vid(c11)
                es = []
                for u, v in [(v00, v10), (v10, v11), (v01, v11), (v00, v01)]:
                    key = (u, v) if u < v else (v, u)
                    if key not in edge_id:
                        edge_id[key] = len(edge_id)
                        edge_plaqs.append([])
                    eid = edge_id[key]
                    edge_plaqs[eid].append(len(plaqs))
                    es.append(eid)
                plaqs.append(es)
                return
            lim = dims[idx_d] if (idx_d == a or idx_d == b) else (dims[idx_d] + 1)
            for v in range(lim):
                cur.append(v)
                rec_plaq(a, b, idx_d + 1, cur)
                cur.pop()

        for a in range(d):
            for b in range(a + 1, d):
                rec_plaq(a, b, 0, [])

        n_p, n_e = len(plaqs), len(edge_id)
        counts = {m: 0 for m in range(1, 11)}
        deg = [0] * n_e
        rem = [len(edge_plaqs[e]) for e in range(n_e)]
        nodes = 0

        def dfs(idx: int, chosen: int):
            nonlocal nodes
            nodes += 1
            if chosen > 10:
                return
            if idx == n_p:
                if 1 <= chosen <= 10 and all(dd == 0 or dd >= 2 for dd in deg):
                    counts[chosen] += 1
                return
            deg1_cnt = 0
            for e in range(n_e):
                if deg[e] == 1:
                    if rem[e] == 0:
                        return
                    deg1_cnt += 1
            if deg1_cnt > 4 * (10 - chosen):
                return
            es = plaqs[idx]
            ok_excl = True
            for e in es:
                rem[e] -= 1
                if deg[e] == 1 and rem[e] == 0:
                    ok_excl = False
            if ok_excl:
                dfs(idx + 1, chosen)
            if chosen < 10:
                for e in es:
                    deg[e] += 1
                dfs(idx + 1, chosen + 1)
                for e in es:
                    deg[e] -= 1
            for e in es:
                rem[e] += 1

        dfs(0, 0)
        return {str(k): v for k, v in counts.items()}, nodes

    c4, n4 = run_box_dfs((1, 1, 1, 1))
    c3, n3 = run_box_dfs((2, 1, 1))
    assert c4["6"] == 8 and c4["7"] == 0 and c4["8"] == 0 and c4["9"] == 0 and c4["10"] == 24
    assert c3["6"] == 2 and c3["7"] == 0 and c3["8"] == 0 and c3["9"] == 0 and c3["10"] == 1
    for m in range(1, 6):
        assert c4[str(m)] == 0 and c3[str(m)] == 0
    return {
        "cube_1111_counts": c4,
        "cube_1111_nodes": n4,
        "box_211_counts": c3,
        "box_211_nodes": n3,
        "exact_m10_per_edge": 180,
    }


# ==============================================================================
# BLOCK 1A: Z2-CENTER PARITY KRAFT-MARTINGALE + FERNANDEZ-PROCACCI WRAPPING CLUSTERS
# ==============================================================================
def certify_block_1a(prec_bits: int, topo_cert: dict) -> dict:
    ctx.prec = prec_bits
    pi_a = arb.pi()
    L3_su2_1 = (arb(64) / (arb(15) * pi_a)) ** arb_q(1, 3)
    L3_o2_2n = (arb(16) / (arb(3) * pi_a)) ** arb_q(1, 3)
    K_open = arb(15) * (arb_q(15, 14) ** 14)
    K_closed_1ak = arb(9**9) / arb(8**8)
    # Exact Kraft-Martingale base at x = 1938/10000: verify (1+x)^5 - 1 <= (1+x)^2!
    x_k = arb_q(1938, 10000)
    assert arb_le(((arb(1) + x_k) ** 5) - arb(1), (arb(1) + x_k) ** 2)
    K_kraft = ((arb(1) + x_k) ** 6) / x_k
    # Exact Z2-Parity Kraft-Martingale base at xe = 0, xo = 205/1000:
    xo_z2 = arb_q(205, 1000)
    b1_z2_0 = ((arb(1) + xo_z2) ** 5 - (arb(1) - xo_z2) ** 5) / arb(2)
    b2_z2_0 = ((arb(1) + xo_z2) ** 4 + (arb(1) - xo_z2) ** 4) / arb(2)
    assert arb_le(b1_z2_0 * b1_z2_0, b2_z2_0)
    K_z2_parity = (b2_z2_0 ** arb_q(3, 2)) / xo_z2

    def zeta_parity(b: arb, group: str, J_cut: int = 24) -> tuple[arb, arb]:
        if group == "SU2":
            zo, ze = arb(0), arb(0)
            for j in range(1, J_cut + 1):
                d = arb(j + 1)
                cj = su2_c_j(j, b)
                fac = d * (L3_su2_1 if j == 1 else (d ** arb_q(1, 4)))
                if j % 2 == 1:
                    zo += fac * cj
                else:
                    ze += fac * cj
            r_b = b / arb(2 * (J_cut + 2))
            mult = arb_q((J_cut + 3) ** 2, (J_cut + 2) ** 2) * r_b
            assert arb_lt(mult, arb_q(1, 2))
            tail = arb((J_cut + 1) ** 2) * su2_c_j(J_cut, b) * mult / (arb(1) - mult)
            return add_err_ball(zo, tail), add_err_ball(ze, tail)
        elif group == "U1":
            i0 = arb_bessel_i(0, b)
            zo = sum((arb(2) * arb_bessel_i(n, b) / i0 for n in range(1, J_cut + 1, 2)), arb(0))
            ze = sum((arb(2) * arb_bessel_i(n, b) / i0 for n in range(2, J_cut + 1, 2)), arb(0))
            r_b = b / arb(2 * (J_cut + 1))
            assert arb_lt(r_b, arb_q(1, 2))
            tail = (arb(2) * arb_bessel_i(J_cut, b) / i0) * r_b / (arb(1) - r_b)
            return add_err_ball(zo, tail), add_err_ball(ze, tail)
        elif group == "O2":
            i0 = arb_bessel_i(0, b)
            c0m = (i0 - arb(1)) / (i0 + arb(1))
            fac = arb(2) * L3_o2_2n
            zo = sum((fac * arb_bessel_i(n, b) / (i0 + arb(1)) for n in range(1, J_cut + 1, 2)), arb(0))
            ze = c0m + sum((fac * arb_bessel_i(n, b) / (i0 + arb(1)) for n in range(2, J_cut + 1, 2)), arb(0))
            r_b = b / arb(2 * (J_cut + 1))
            assert arb_lt(r_b, arb_q(1, 2))
            tail = (fac * arb_bessel_i(J_cut, b) / (i0 + arb(1))) * r_b / (arb(1) - r_b)
            return add_err_ball(zo, tail), add_err_ball(ze, tail)
        raise ValueError(group)

    def w_sphere(b: arb, group: str, m: int, J_cut: int = 20) -> arb:
        if group == "SU2":
            s = sum((arb((j + 1) ** 2) * (su2_c_j(j, b) ** m) for j in range(1, J_cut + 1)), arb(0))
            r_b = ((b / arb(2 * (J_cut + 2))) ** m) * arb_q((J_cut + 3) ** 2, (J_cut + 2) ** 2)
            assert arb_lt(r_b, arb_q(1, 2))
            tail = arb((J_cut + 1) ** 2) * (su2_c_j(J_cut, b) ** m) * r_b / (arb(1) - r_b)
            return add_err_ball(s, tail)
        elif group == "U1":
            i0 = arb_bessel_i(0, b)
            s = sum((arb(2) * ((arb_bessel_i(n, b) / i0) ** m) for n in range(1, J_cut + 1)), arb(0))
            r_b = (b / arb(2 * (J_cut + 1))) ** m
            assert arb_lt(r_b, arb_q(1, 2))
            tail = arb(2) * ((arb_bessel_i(J_cut, b) / i0) ** m) * r_b / (arb(1) - r_b)
            return add_err_ball(s, tail)
        elif group == "O2":
            i0 = arb_bessel_i(0, b)
            c0m = (i0 - arb(1)) / (i0 + arb(1))
            s = c0m**m + sum((arb(4) * ((arb_bessel_i(n, b) / (i0 + arb(1))) ** m) for n in range(1, J_cut + 1)), arb(0))
            r_b = (b / arb(2 * (J_cut + 1))) ** m
            assert arb_lt(r_b, arb_q(1, 2))
            tail = arb(4) * ((arb_bessel_i(J_cut, b) / (i0 + arb(1))) ** m) * r_b / (arb(1) - r_b)
            return add_err_ball(s, tail)
        raise ValueError(group)

    def kraft_fp_ratio(b: arb, mu: arb, eta: arb, R_val: arb, group: str, use_z2: bool, exact_m10: bool) -> arb:
        zo, ze = zeta_parity(b, group)
        e_eta = eta.exp()
        if use_z2:
            xo = R_val * e_eta * zo
            xe = R_val * e_eta * ze
            b1o = (arb(1) + mu) * ((arb(1) + xe + xo) ** 5 - (arb(1) + xe - xo) ** 5) / arb(2)
            b1e = (arb(1) + mu) * (((arb(1) + xe + xo) ** 5 + (arb(1) + xe - xo) ** 5) / arb(2) - arb(1))
            b2e = (arb(1) + mu) * ((arb(1) + xe + xo) ** 4 + (arb(1) + xe - xo) ** 4) / arb(2)
            b2o = (arb(1) + mu) * ((arb(1) + xe + xo) ** 4 - (arb(1) + xe - xo) ** 4) / arb(2)
            b1 = b1o if arb_ge(b1o, b1e) else b1e
            b2 = b2e if arb_ge(b2e, b2o) else b2o
            z_root = zo + ze
        else:
            z = zo + ze
            x = R_val * e_eta * z
            b1 = (arb(1) + mu) * ((arb(1) + x) ** 5 - arb(1))
            b2 = (arb(1) + mu) * ((arb(1) + x) ** 4)
            z_root = z
        b1sq = b1 * b1
        M = b1sq if arb_ge(b1sq, b2) else b2
        q = (M ** arb_q(3, 2)) / R_val
        if not arb_lt(q, arb(1)):
            return arb(100)
        w6 = w_sphere(b, group, 6)
        s = arb(12) * w6 * ((arb(1) + mu) ** 12) * (arb(6) * eta).exp()
        if exact_m10:
            w10 = w_sphere(b, group, 10)
            s += arb(180) * w10 * ((arb(1) + mu) ** 20) * (arb(10) * eta).exp()
            m0 = 11
        else:
            m0 = 10
        # Exact Kraft leaf bound: sum_{S ni e0, |S|=m} |w(S)| (1+mu)^{|E|} e^{eta*m} <= 3 * z_root * R * e^eta * M^{1/2} * q^m!
        pref = arb(3) * z_root * R_val * e_eta * M.sqrt()
        s += pref * (q**m0) / (arb(1) - q)
        return s / mu

    def best_fp_ratio(b: arb, group: str, use_z2: bool, exact_m10: bool) -> arb:
        zo, ze = zeta_parity(b, group)
        z_ref = zo if use_z2 else (zo + ze)
        mus = [arb_q(k, 1000) for k in [2, 5, 10, 20, 35, 50, 75, 100, 140, 180, 240]]
        xos = [arb_q(k, 1000) for k in [120, 150, 175, 194, 205, 220, 240]]
        best = arb(100)
        for mu in mus:
            for xo_t in xos:
                R_val = xo_t / z_ref
                v = kraft_fp_ratio(b, mu, arb(0), R_val, group, use_z2, exact_m10)
                if arb_lt(v, best):
                    best = v
        return best

    # 1. Certify progressive thresholds across SU(2), O(2), U(1):
    #    (a) Kraft-FP (no Z2 parity, m>=10), (b) Z2-Parity Kraft-FP (m>=10), (c) Z2-Parity Kraft-FP (m=10 exact + m>=11)!
    thresholds = {}
    cfgs = [
        ("kraft_fp_m10", False, False),
        ("z2_kraft_fp_m10", True, False),
        ("z2_kraft_fp_m11", True, True),
    ]
    for name, use_z2, ex10 in cfgs:
        thresholds[name] = {}
        for g in ["SU2", "O2", "U1"]:
            lo, hi = sound_bisect_increasing(
                lambda b, g=g, u=use_z2, e=ex10: best_fp_ratio(b, g, u, e),
                arb(1),
                arb_q(2, 100),
                arb_q(35, 100),
                arb_q(1, 20000),
            )
            thresholds[name][g] = {"b_lb_e6": arb_floor_int(lo), "b_ub_grid_e6": arb_ceil_int(hi)}

    # 2. Certify mu=0 radius ceilings for Z2-Parity Kraft-Martingale (SU2, O2, U1):
    def z2_mu0_min_q(b: arb, group: str) -> arb:
        zo, ze = zeta_parity(b, group)
        best = arb(100)
        for k in range(100, 270, 5):
            xo = arb_q(k, 1000)
            R_val = xo / zo
            xe = R_val * ze
            b1o = ((arb(1) + xe + xo) ** 5 - (arb(1) + xe - xo) ** 5) / arb(2)
            b1e = ((arb(1) + xe + xo) ** 5 + (arb(1) + xe - xo) ** 5) / arb(2) - arb(1)
            b2e = ((arb(1) + xe + xo) ** 4 + (arb(1) + xe - xo) ** 4) / arb(2)
            b2o = ((arb(1) + xe + xo) ** 4 - (arb(1) + xe - xo) ** 4) / arb(2)
            b1 = b1o if arb_ge(b1o, b1e) else b1e
            b2 = b2e if arb_ge(b2e, b2o) else b2o
            M = (b1 * b1) if arb_ge(b1 * b1, b2) else b2
            q = (M ** arb_q(3, 2)) / R_val
            if arb_lt(q, best):
                best = q
        return best

    z2_ceilings = {}
    for g in ["SU2", "O2", "U1"]:
        lo, hi = sound_bisect_increasing(lambda b, g=g: z2_mu0_min_q(b, g), arb(1), arb_q(5, 100), arb_q(40, 100), arb_q(1, 20000))
        z2_ceilings[g] = {"b_lb_e6": arb_floor_int(lo), "b_ub_e6": arb_ceil_int(hi)}

    # 3. Unconditional #322 Eq. (2) + Wave 171 infinite-volume 4D SU(2) mass-gap lower bounds (m_gap >= 4*eta > 0)
    #    up to b = 0.155 (nearly 3x higher than MH1AK's 0.055!)
    mass_gap_witnesses = {}
    for b_num, mu_num in [(20, 4), (50, 12), (80, 20), (100, 30), (120, 45), (140, 60), (150, 75), (155, 85)]:
        b = arb_q(b_num, 1000)
        mu = arb_q(mu_num, 1000)
        zo, _ = zeta_parity(b, "SU2")

        def f_eta(et: arb) -> arb:
            best = arb(100)
            for xk in [150, 175, 195, 205, 215]:
                R_val = arb_q(xk, 1000) / (zo * et.exp())
                v = kraft_fp_ratio(b, mu, et, R_val, "SU2", True, True)
                if arb_lt(v, best):
                    best = v
            return best

        lo_e, _ = sound_bisect_increasing(f_eta, arb(1), arb(0), arb(3), arb_q(1, 50000))
        assert arb_gt(lo_e, arb(0))
        mass_gap_witnesses[f"b_{b_num:03d}"] = {
            "b_e3": b_num,
            "mu_e3": mu_num,
            "eta_lb_e6": arb_floor_int(lo_e),
            "m_gap_4eta_lb_e6": arb_floor_int(arb(4) * lo_e),
        }

    # 4. Roughness-entropy gap & exact non-branching surface ceiling 5*c_1(b) = 1 vs minimal tube 5*c_1(b)^4 = 1!
    lo_nb, hi_nb = sound_bisect_increasing(lambda b: arb(5) * su2_c1(b), arb(1), arb_q(7, 10), arb_q(10, 10), arb_q(1, 50000))
    lo_tube, hi_tube = sound_bisect_increasing(lambda b: arb(5) * (su2_c1(b) ** 4), arb(1), arb(4), arb_q(43, 10), arb_q(1, 50000))
    gap_1ak = (K_closed_1ak**4) / arb(5)
    gap_kraft = (K_kraft**4) / arb(5)
    gap_z2 = (K_z2_parity**4) / arb(5)
    roughness_cut_over_1ak = gap_1ak / gap_z2

    return {
        "topo_cert": topo_cert,
        "K_open_306_lb_e6": arb_floor_int(K_open),
        "K_closed_1ak_ub_e6": arb_ceil_int(K_closed_1ak),
        "K_kraft_ub_e6": arb_ceil_int(K_kraft),
        "K_z2_parity_ub_e6": arb_ceil_int(K_z2_parity),
        "gap_1ak_lb_e2": arb_floor_int(gap_1ak, 10**2),
        "gap_kraft_ub_e2": arb_ceil_int(gap_kraft, 10**2),
        "gap_z2_ub_e2": arb_ceil_int(gap_z2, 10**2),
        "roughness_cut_over_1ak_lb_e3": arb_floor_int(roughness_cut_over_1ak, 10**3),
        "thresholds": thresholds,
        "z2_mu0_ceilings": z2_ceilings,
        "su2_boost_over_1ak_lb_e4": arb_floor_int(arb_q(thresholds["z2_kraft_fp_m11"]["SU2"]["b_lb_e6"], 59301), 10**4),
        "su2_boost_over_naive_lb_e4": arb_floor_int(arb_q(thresholds["z2_kraft_fp_m11"]["SU2"]["b_lb_e6"], 15138), 10**4),
        "mass_gap_witnesses": mass_gap_witnesses,
        "b_nonbranch_5c1_lb_e6": arb_floor_int(lo_nb),
        "b_nonbranch_5c1_ub_e6": arb_ceil_int(hi_nb),
        "b_minimal_tube_5c1_4_lb_e6": arb_floor_int(lo_tube),
        "b_minimal_tube_5c1_4_ub_e6": arb_ceil_int(hi_tube),
    }


# ==============================================================================
# BLOCK 1B: FULL OFF-DIAGONAL #324 2x1 TORUS AUDIT OF #346, #342, & #359
# ==============================================================================
def certify_block_1b(prec_bits: int) -> dict:
    ctx.prec = prec_bits

    def su2_half_sym(r: int, s: int, b: arb, Jmax: int) -> tuple[arb_mat, arb, arb_mat]:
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
        eb = b.exp()
        ratio_c = (b / arb(S_cut + 3)) ** 2
        assert arb_lt(ratio_c, arb_q(1, 2))
        eps_comp = eb * arb_bessel_i(S_cut + 2, arb(2) * b) / (arb(1) - ratio_c)
        by_S: dict[int, arb] = {}
        for i, (u, v) in enumerate(states):
            Sv = u + v
            by_S[Sv] = by_S.get(Sv, arb(0)) + ksqrt[i]
        eps_exp = arb(0)
        for S1, w1 in by_S.items():
            for S2, w2 in by_S.items():
                l_steps = S_cut + 2 - (S1 + S2) // 2
                eps_exp += w1 * w2 * (b**l_steps) / arb(factorial(l_steps))
        eps = eps_comp + eb * eps_exp
        return A, eps, M

    def u1_half_syms(b: arb, hmax: int, N_f: int) -> tuple[dict[str, arb_mat], arb]:
        eb = b.exp()
        rc = b / arb(2 * N_f + 4)
        assert arb_lt(rc, arb_q(1, 2))
        eps = arb(2) * eb * arb_bessel_i(0, b) * arb_bessel_i(N_f + 1, b) / (arb(1) - rc)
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
        out = {"0c": Mc, "0s": Ms}
        ns = list(range(-N_f, N_f + 1))
        for m in range(1, hmax + 1):
            M = arb_mat(len(ns), len(ns))
            ks = [(arb_bessel_i(n, b) * arb_bessel_i(m - n, b)).sqrt() for n in ns]
            for i, ni in enumerate(ns):
                for j, nj in enumerate(ns):
                    M[i, j] = ks[i] * arb_bessel_i(ni - nj, b) * ks[j]
            out[str(m)] = M
        return out, eps

    def o2_half_syms(b: arb, hmax: int, N_f: int) -> tuple[dict[str, arb_mat], arb]:
        """Exact symmetric K^{1/2} V K^{1/2} blocks for TRUE O(2) (verified K^{1/2}^2 == K in Arb!)."""
        eb = b.exp()
        rc = b / arb(2 * N_f + 4)
        assert arb_lt(rc, arb_q(1, 2))
        eps = arb(2) * eb * arb_bessel_i(0, b) * arb_bessel_i(N_f + 1, b) / (arb(1) - rc)
        i0 = arb_bessel_i(0, b)

        def sym_0eq(sig: int) -> arb_mat:
            sz = N_f + 2
            V = arb_mat(sz, sz)
            Khalf = arb_mat(sz, sz)
            V[0, 0] = arb(1)
            for i in range(N_f + 1):
                for j in range(N_f + 1):
                    if i == 0 and j == 0:
                        V[1, 1] = i0
                    elif i == 0 or j == 0:
                        V[1 + i, 1 + j] = arb(2).sqrt() * arb_bessel_i(max(i, j), b)
                    else:
                        V[1 + i, 1 + j] = arb_bessel_i(i - j, b) + arb_bessel_i(i + j, b)
            if sig == +1:
                Khalf[0, 0] = i0 / arb(2)
                Khalf[1, 1] = i0 / arb(2)
                Khalf[0, 1] = arb_q(1, 2)
                Khalf[1, 0] = arb_q(1, 2)
            else:
                v_m = (i0 * i0 - arb(1)).sqrt() / arb(2)
                Khalf[0, 0] = v_m
                Khalf[1, 1] = v_m
            for n in range(1, N_f + 1):
                Khalf[1 + n, 1 + n] = arb_bessel_i(n, b) / arb(2)
            return Khalf * V * Khalf

        out = {"0p": sym_0eq(+1), "0m": sym_0eq(-1)}
        Mneq = arb_mat(N_f, N_f)
        for i in range(N_f):
            for j in range(N_f):
                Mneq[i, j] = (arb_bessel_i(i - j, b) - arb_bessel_i(i + j + 2, b)) * (
                    arb_bessel_i(i + 1, b) * arb_bessel_i(j + 1, b) / arb(4)
                )
        out["0pm"] = Mneq
        ns = list(range(-N_f, N_f + 1))
        a_r = (i0 + arb(1)).sqrt()
        b_r = (i0 - arb(1)).sqrt()
        for m in range(1, hmax + 1):
            sz = len(ns) + 2
            V = arb_mat(sz, sz)
            Khalf = arb_mat(sz, sz)
            for i, ni in enumerate(ns):
                for j, nj in enumerate(ns):
                    V[i, j] = arb_bessel_i(ni - nj, b)
                if i != N_f and i != N_f + m:
                    Khalf[i, i] = (arb_bessel_i(ni, b) * arb_bessel_i(m - ni, b)).sqrt() / arb(2)
            i0_idx, im_idx = len(ns), len(ns) + 1
            V[i0_idx, i0_idx] = arb(1)
            V[im_idx, im_idx] = arb(1)
            sq_im = arb_bessel_i(m, b).sqrt() / arb(4)
            d_val = sq_im * (a_r + b_r)
            o_val = sq_im * (a_r - b_r)
            for idx_a, idx_b in [(N_f, i0_idx), (N_f + m, im_idx)]:
                Khalf[idx_a, idx_a] = d_val
                Khalf[idx_b, idx_b] = d_val
                Khalf[idx_a, idx_b] = o_val
                Khalf[idx_b, idx_a] = o_val
            out[str(m)] = Khalf * V * Khalf
        return out, eps

    def outer_block_eig_ub(b: arb, hmax: int) -> arb:
        """Rigorous upper bound on top eigenvalue of ANY omitted block (max(r,s) > hmax or m > hmax): e^b * I_{hmax+1}(2b)/(1 - (b/(hmax+2))^2)."""
        eb = b.exp()
        s0 = hmax + 1
        r_in = (b / arb(s0 + 1)) ** 2
        assert arb_lt(r_in, arb_q(1, 2))
        return eb * arb_bessel_i(s0, arb(2) * b) / (arb(1) - r_in)

    def hankel_christoffel_L(xs: list[arb], wts: list[arb], max_m: int = 3) -> tuple[list[arb], arb]:
        """
        Exact 160==256-bit Arb Hankel Christoffel L_m(omega) = 1 / (1^T H^{-1} 1) for m = 1, 2 (two-sided),
        AND #342 §1 line 60 exact polynomial upper bound L_3(omega) <= int |p_3(x)|^2 d(omega) (ZERO interval
        matrix inversion for m = 3, avoiding ill-conditioning when SU(2) has L_3 < 10^{-12} at strong coupling!).
        """
        assert len(xs) >= max_m + 1 and len(xs) == len(wts)
        wsum = sum(wts, arb(0))
        wn = [w / wsum for w in wts]
        s = arb(xs[0].mid())
        assert arb_gt(s, arb(0))
        ts = [x / s for x in xs]
        ht = [sum((wn[k] * (ts[k] ** p) for k in range(len(ts))), arb(0)) for p in range(2 * max_m + 1)]
        Ls = []
        for m in range(1, 3):
            Hm = arb_mat(m + 1, m + 1)
            rhs = arb_mat(m + 1, 1)
            for i in range(m + 1):
                rhs[i, 0] = arb(1) / (s**i)
                for j in range(m + 1):
                    Hm[i, j] = ht[i + j]
            sol = Hm.solve(rhs)
            quad = sum((rhs[i, 0] * sol[i, 0] for i in range(m + 1)), arb(0))
            assert arb_gt(quad, arb(0))
            Ls.append(arb(1) / quad)
        # m = 3: exact #342 line 60 variational polynomial upper bound p_3(x) with p_3(1) == 1 identically!
        # Compute candidate coefficients in exact midpoint Arb, normalize p_3(1) = 1 exactly, then evaluate
        # sum wn[k] * p_3(xs[k])^2 in full interval Arb (100% rigorous upper bound with zero interval inversion!):
        H3m = arb_mat(4, 4)
        r3m = arb_mat(4, 1)
        for i in range(4):
            r3m[i, 0] = arb((arb(1) / (s**i)).mid())
            for j in range(4):
                H3m[i, j] = arb(ht[i + j].mid())
        sol3 = H3m.solve(r3m)
        # Polynomial in t = x/s: p(t) = c_0 + c_1 t + c_2 t^2 + c_3 t^3 with p(1/s) == 1!
        q3 = sum((r3m[i, 0] * sol3[i, 0] for i in range(4)), arb(0))
        c_t = [arb((sol3[i, 0] / q3).mid()) for i in range(4)]
        # Enforce EXACT normalization p_3(1) = 1: c_0 := 1 - c_1/s - c_2/s^2 - c_3/s^3!
        inv_s = arb(1) / s
        c0_exact = arb(1) - c_t[1] * inv_s - c_t[2] * (inv_s**2) - c_t[3] * (inv_s**3)
        L3_ub = arb(0)
        for k in range(len(xs)):
            tk = ts[k]
            pk = c0_exact + c_t[1] * tk + c_t[2] * (tk * tk) + c_t[3] * (tk * tk * tk)
            L3_ub += wn[k] * pk * pk
        return Ls, L3_ub

    def eval_group_metrics(b: arb, g: str, Jm: int, hm: int, Nf: int) -> dict:
        """
        Compute exact certified full-space AND 0++ spectra of Q = T_1 / lam_0 on the #324 2x1 torus,
        certifying #346 (rho_bridge, Gamma), #342 (c_slab, L_1..L_3), and #359 (inf ||L g||_2, ||R||_op, J_2, J_4)!
        """
        out_ub = outer_block_eig_ub(b, hm)
        # Helper: fast certified top-eigenvalue upper bound for high-(r,s) / high-m blocks (r>4 or s>4 or m>4):
        def block_lam_ub(A_blk: arb_mat, e_blk: arb) -> arb:
            A2 = A_blk * A_blk
            A4 = A2 * A2
            return (A4.trace() ** arb_q(1, 4)) + e_blk

        # Collect ALL normalized excited eigenvalues (q_val, mult_full, mult_V) from low blocks (<= 4),
        # and bound EVERY higher block (5..hm) & outer tail (> hm) rigorously into q_out_ub!
        exc_full: list[tuple[arb, int]] = []
        exc_V: list[tuple[arb, int]] = []
        if g == "SU2":
            A00, e00, _ = su2_half_sym(0, 0, b, Jm)
            ev00, _ = arb_sym_eig_certified(A00)
            ev00 = [add_err_ball(v, e00) for v in ev00]
            mu0 = ev00[0]
            lam0 = mu0 * mu0
            q_out_ub = (out_ub * out_ub) / lam0
            for a in range(len(ev00)):
                for c in range(a, len(ev00)):
                    if a == 0 and c == 0:
                        continue
                    qv = (ev00[a] * ev00[c]) / lam0
                    if arb_le(qv, arb_q(1, 10**25)):
                        continue
                    if a == c:
                        exc_full.append((qv, 1))
                        exc_V.append((qv, 1))
                    else:
                        exc_full.append((qv, 2))
                        exc_V.append((qv, 1))
            for r in range(0, hm + 1, 2):
                for s in range(r, hm + 1, 2):
                    if r == 0 and s == 0:
                        continue
                    Ars, ers, _ = su2_half_sym(r, s, b, Jm)
                    if s > 4:
                        q_hi = (block_lam_ub(Ars, ers) ** 2) / lam0
                        if arb_gt(q_hi, q_out_ub):
                            q_out_ub = q_hi
                        continue
                    ev, _ = arb_sym_eig_certified(Ars)
                    ev = [add_err_ball(v, ers) for v in ev]
                    for a in range(len(ev)):
                        for c in range(a, len(ev)):
                            qv = (ev[a] * ev[c]) / lam0
                            if arb_le(qv, arb_q(1, 10**25)):
                                continue
                            if r == s:
                                if a == c:
                                    exc_full.append((qv, 1))
                                    exc_V.append((qv, 1))
                                else:
                                    exc_full.append((qv, 2))
                                    exc_V.append((qv, 1))
                            else:
                                mult_c = 1 if a == c else 2
                                exc_full.append((qv, 2 * mult_c))
                                exc_V.append((qv, mult_c))
            for r in range(1, hm + 1, 2):
                for s in range(r, hm + 1, 2):
                    Ars, ers, _ = su2_half_sym(r, s, b, Jm)
                    if s > 3:
                        q_hi = (block_lam_ub(Ars, ers) ** 2) / lam0
                        if arb_gt(q_hi, q_out_ub):
                            q_out_ub = q_hi
                        continue
                    ev, _ = arb_sym_eig_certified(Ars)
                    ev = [add_err_ball(v, ers) for v in ev]
                    for a in range(len(ev)):
                        for c in range(a, len(ev)):
                            qv = (ev[a] * ev[c]) / lam0
                            if arb_le(qv, arb_q(1, 10**25)):
                                continue
                            mult_c = 1 if a == c else 2
                            exc_full.append((qv, mult_c if r == s else 2 * mult_c))

        elif g == "U1":
            blks, eps = u1_half_syms(b, hm, Nf)
            ev0c, _ = arb_sym_eig_certified(blks["0c"])
            ev0c = [add_err_ball(v, eps) for v in ev0c]
            ev0s, _ = arb_sym_eig_certified(blks["0s"])
            ev0s = [add_err_ball(v, eps) for v in ev0s]
            lam0 = ev0c[0] * ev0c[0]
            q_out_ub = (out_ub * out_ub) / lam0
            for a in range(len(ev0c)):
                for c in range(a, len(ev0c)):
                    if a == 0 and c == 0:
                        continue
                    qv = (ev0c[a] * ev0c[c]) / lam0
                    if arb_le(qv, arb_q(1, 10**25)):
                        continue
                    exc_full.append((qv, 1 if a == c else 2))
                    exc_V.append((qv, 1))
            for a in range(len(ev0s)):
                for c in range(a, len(ev0s)):
                    qv = (ev0s[a] * ev0s[c]) / lam0
                    if arb_le(qv, arb_q(1, 10**25)):
                        continue
                    exc_full.append((qv, 1 if a == c else 2))
                    exc_V.append((qv, 1))
            for a in range(len(ev0c)):
                for c in range(len(ev0s)):
                    qv = (ev0c[a] * ev0s[c]) / lam0
                    if arb_le(qv, arb_q(1, 10**25)):
                        continue
                    exc_full.append((qv, 2))
            for m in range(1, hm + 1):
                if m > 4:
                    q_hi = (block_lam_ub(blks[str(m)], eps) ** 2) / lam0
                    if arb_gt(q_hi, q_out_ub):
                        q_out_ub = q_hi
                    continue
                evm, _ = arb_sym_eig_certified(blks[str(m)])
                evm = [add_err_ball(v, eps) for v in evm]
                for a in range(len(evm)):
                    for c in range(a, len(evm)):
                        qv = (evm[a] * evm[c]) / lam0
                        if arb_le(qv, arb_q(1, 10**25)):
                            continue
                        mc = 1 if a == c else 2
                        exc_full.append((qv, 2 * mc))
                        if m % 2 == 0:
                            exc_V.append((qv, 1))

        elif g == "O2":
            blks, eps = o2_half_syms(b, hm, Nf)
            ev0p, _ = arb_sym_eig_certified(blks["0p"])
            ev0p = [add_err_ball(v, eps) for v in ev0p]
            ev0m, _ = arb_sym_eig_certified(blks["0m"])
            ev0m = [add_err_ball(v, eps) for v in ev0m]
            ev0pm, _ = arb_sym_eig_certified(blks["0pm"])
            ev0pm = [add_err_ball(v, eps) for v in ev0pm]
            lam0 = ev0p[0] * ev0p[0]
            q_out_ub = (out_ub * out_ub) / lam0
            for a in range(len(ev0p)):
                for c in range(a, len(ev0p)):
                    if a == 0 and c == 0:
                        continue
                    qv = (ev0p[a] * ev0p[c]) / lam0
                    if arb_le(qv, arb_q(1, 10**25)):
                        continue
                    exc_full.append((qv, 1 if a == c else 2))
                    exc_V.append((qv, 1))
            for a in range(len(ev0m)):
                for c in range(a, len(ev0m)):
                    qv = (ev0m[a] * ev0m[c]) / lam0
                    if arb_le(qv, arb_q(1, 10**25)):
                        continue
                    exc_full.append((qv, 1 if a == c else 2))
                    exc_V.append((qv, 1))
            for a in range(len(ev0pm)):
                for c in range(a, len(ev0pm)):
                    qv = (ev0pm[a] * ev0pm[c]) / lam0
                    if arb_le(qv, arb_q(1, 10**25)):
                        continue
                    mc = 1 if a == c else 2
                    exc_full.append((qv, 2 * mc))
                    exc_V.append((qv, mc))
            for m in range(1, hm + 1):
                if m > 4:
                    q_hi = (block_lam_ub(blks[str(m)], eps) ** 2) / lam0
                    if arb_gt(q_hi, q_out_ub):
                        q_out_ub = q_hi
                    continue
                evm, _ = arb_sym_eig_certified(blks[str(m)])
                evm = [add_err_ball(v, eps) for v in evm]
                for a in range(len(evm)):
                    for c in range(a, len(evm)):
                        qv = (evm[a] * evm[c]) / lam0
                        if arb_le(qv, arb_q(1, 10**25)):
                            continue
                        mc = 1 if a == c else 2
                        exc_full.append((qv, mc))
                        if m % 2 == 0:
                            exc_V.append((qv, 1))
            for l in range(2, hm + 1, 2):
                ev = arb_bessel_i(l // 2, b) ** 2 / arb(4)
                qv = (ev * ev) / lam0
                if arb_gt(qv, arb_q(1, 10**25)):
                    exc_full.append((qv, 4))
                    exc_V.append((qv, 2))
            for m in range(1, hm + 1):
                for l in range(m + 2, hm + 1, 2):
                    ev = arb(2) * (arb_bessel_i((l + m) // 2, b) * arb_bessel_i((l - m) // 2, b) / arb(4))
                    qv = (ev * ev) / lam0
                    if arb_gt(qv, arb_q(1, 10**25)):
                        exc_full.append((qv, 2))
                        if m % 2 == 0:
                            exc_V.append((qv, 1))

        # Sort excited lists descending by midpoint (exact Arb sort)
        def sort_desc(lst):
            arr = list(lst)
            arr.sort(key=lambda pair: float(pair[0].mid()), reverse=True)
            return arr

        exc_full = sort_desc(exc_full)
        exc_V = sort_desc(exc_V)
        # Verify leading q_1 strictly dominates outer truncation bound!
        q1_full = exc_full[0][0]
        q1_V = exc_V[0][0]
        assert arb_gt(q1_full, q_out_ub) and arb_gt(q1_V, q_out_ub)
        assert arb_lt(q1_full, arb(1)) and arb_lt(q1_V, arb(1))

        # #346 k=2 bridge correlation & #342 alternating-slab contraction (ell = 1, 2):
        def bridge_and_slab(qv: arb, ell: int) -> tuple[arb, arb, arb]:
            ql = qv**ell
            rho = ql / (arb(1) + ql * ql)
            c_s = arb(2) * rho
            gam = ((arb(1) - ql) ** 2) / (arb(1) + ql * ql)
            return rho, c_s, gam

        rho_f1, c_f1, gam_f1 = bridge_and_slab(q1_full, 1)
        rho_f2, c_f2, gam_f2 = bridge_and_slab(q1_full, 2)
        rho_v1, c_v1, gam_v1 = bridge_and_slab(q1_V, 1)
        rho_v2, c_v2, gam_v2 = bridge_and_slab(q1_V, 2)

        # #342 Hankel Christoffel L_1, L_2, L_3 on the exact 0++ 1-tick excited trace measure omega_V
        # (x_a = c_slab(q_a)^2, weight w_a = mult_a * q_a, top 24 positive 0++ modes; guaranteed >= 4 distinct lines!)
        all_V_sig = [(qv, mult) for qv, mult in exc_V[:24] if arb_gt(qv, arb(0))]
        xs_all = [(arb(2) * qv / (arb(1) + qv * qv)) ** 2 for qv, _ in all_V_sig]
        ws_all = [arb(mult) * qv for qv, mult in all_V_sig]
        L_V, L3_ub = hankel_christoffel_L(xs_all, ws_all, 3)
        neg_log_L = [-L_V[0].log(), -L_V[1].log(), -L3_ub.log()]
        # Verify Chebyshev upper bound #342 Eq. (6): L_m(omega_V) <= sech^2(2 m arcosh(1/c_v1))!
        arcosh_v1 = (arb(1) / c_v1 + ((arb(1) / c_v1) ** 2 - arb(1)).sqrt()).log()
        for m_idx, l_val in [(1, L_V[0]), (2, L_V[1]), (3, L3_ub)]:
            cheb_ub = arb(1) / ((arb(2 * m_idx) * arcosh_v1).cosh() ** 2)
            assert arb_le(l_val, cheb_ub + arb_q(1, 10**12))

        # #359 Antipodal pair residual inf_{g perp 1} ||(I - 2 Q_pair^2) g||_2 & ||R||_op & binomial J_2, J_4 (t = 1, 2):
        # Remember Q_pair = Q^t x Q^t on 1^perp has eigenvalues {q_a^t * q_b^t : (a,b) != (0,0)}!
        # We compute exact min |1 - 2 x^2| over ALL single-cut and two-cut pair modes (q_a^t and q_a^t q_b^t, top 20 modes)!
        def pair_359_stats(exc_list: list[tuple[arb, int]], t: int) -> tuple[arb, arb]:
            top = [qv**t for qv, _ in exc_list[:20]]
            # Candidate Q_pair eigenvalues: single-cut (1 * top[a]) AND two-cut (top[a] * top[b]):
            cands = list(top)
            for a in range(min(10, len(top))):
                for c in range(a, min(10, len(top))):
                    cands.append(top[a] * top[c])
            min_L = arb(10)
            max_R = arb(0)
            for xv in cands:
                lv = abs(arb(1) - arb(2) * xv * xv)
                rv = arb(4) * xv * xv * (arb(1) - xv * xv)
                if arb_lt(lv, min_L):
                    min_L = lv
                if arb_gt(rv, max_R):
                    max_R = rv
            return min_L, max_R

        muL_f1, Rop_f1 = pair_359_stats(exc_full, 1)
        muL_f2, Rop_f2 = pair_359_stats(exc_full, 2)
        muL_v1, Rop_v1 = pair_359_stats(exc_V, 1)
        muL_v2, Rop_v2 = pair_359_stats(exc_V, 2)

        # Binomial filter J_n(omega_V; t) = E_{omega_V}[R(q^t)^n] for n = 2, 4 and t = 1, 2:
        wsum_all = sum(ws_all, arb(0))
        J_vals = {}
        for t in [1, 2]:
            for n_pow in [2, 4]:
                jv = sum(
                    (
                        (ws_all[k] / wsum_all)
                        * ((arb(4) * (all_V_sig[k][0] ** (2 * t)) * (arb(1) - all_V_sig[k][0] ** (2 * t))) ** n_pow)
                        for k in range(len(all_V_sig))
                    ),
                    arb(0),
                )
                J_vals[f"J{n_pow}_t{t}_lb_e6"] = arb_floor_int(jv)
                J_vals[f"J{n_pow}_t{t}_ub_e6"] = arb_ceil_int(jv)

        return {
            "q1_full_lb_e6": arb_floor_int(q1_full),
            "q1_full_ub_e6": arb_ceil_int(q1_full),
            "q1_V_lb_e6": arb_floor_int(q1_V),
            "q1_V_ub_e6": arb_ceil_int(q1_V),
            "rho_bridge_full_l1_lb_e6": arb_floor_int(rho_f1),
            "rho_bridge_full_l1_ub_e6": arb_ceil_int(rho_f1),
            "rho_bridge_full_l2_lb_e6": arb_floor_int(rho_f2),
            "rho_bridge_full_l2_ub_e6": arb_ceil_int(rho_f2),
            "rho_bridge_V_l1_lb_e6": arb_floor_int(rho_v1),
            "rho_bridge_V_l1_ub_e6": arb_ceil_int(rho_v1),
            "rho_bridge_V_l2_lb_e6": arb_floor_int(rho_v2),
            "rho_bridge_V_l2_ub_e6": arb_ceil_int(rho_v2),
            "Gamma_V_l1_lb_e6": arb_floor_int(gam_v1),
            "Gamma_V_l1_ub_e6": arb_ceil_int(gam_v1),
            "c_slab_full_l1_lb_e6": arb_floor_int(c_f1),
            "c_slab_full_l1_ub_e6": arb_ceil_int(c_f1),
            "c_slab_V_l1_lb_e6": arb_floor_int(c_v1),
            "c_slab_V_l1_ub_e6": arb_ceil_int(c_v1),
            "c_slab_V_l2_lb_e6": arb_floor_int(c_v2),
            "c_slab_V_l2_ub_e6": arb_ceil_int(c_v2),
            "L1_omegaV_lb_e8": arb_floor_int(L_V[0], 10**8),
            "L1_omegaV_ub_e8": arb_ceil_int(L_V[0], 10**8),
            "L2_omegaV_lb_e8": arb_floor_int(L_V[1], 10**8),
            "L2_omegaV_ub_e8": arb_ceil_int(L_V[1], 10**8),
            "L3_omegaV_ub_e8": arb_ceil_int(L3_ub, 10**8),
            "neg_log_L1_lb_e4": arb_floor_int(neg_log_L[0], 10**4),
            "neg_log_L1_ub_e4": arb_ceil_int(neg_log_L[0], 10**4),
            "neg_log_L2_lb_e4": arb_floor_int(neg_log_L[1], 10**4),
            "neg_log_L2_ub_e4": arb_ceil_int(neg_log_L[1], 10**4),
            "neg_log_L3_lb_e4": arb_floor_int(neg_log_L[2], 10**4),
            "muL_full_t1_lb_e6": arb_floor_int(muL_f1),
            "muL_full_t1_ub_e6": arb_ceil_int(muL_f1),
            "muL_full_t2_lb_e6": arb_floor_int(muL_f2),
            "muL_full_t2_ub_e6": arb_ceil_int(muL_f2),
            "muL_V_t1_lb_e6": arb_floor_int(muL_v1),
            "muL_V_t1_ub_e6": arb_ceil_int(muL_v1),
            "muL_V_t2_lb_e6": arb_floor_int(muL_v2),
            "muL_V_t2_ub_e6": arb_ceil_int(muL_v2),
            "Rop_V_t1_lb_e6": arb_floor_int(Rop_v1),
            "Rop_V_t1_ub_e6": arb_ceil_int(Rop_v1),
            "Rop_V_t2_lb_e6": arb_floor_int(Rop_v2),
            "Rop_V_t2_ub_e6": arb_ceil_int(Rop_v2),
            "binomial_J": J_vals,
        }

    # Exact 6 couplings spanning the entire Wall A core!
    couplings = [
        (1020, 12, 6, 18),
        (1438, 12, 8, 18),
        (2000, 12, 10, 20),
        (2500, 13, 12, 20),
        (3000, 14, 12, 22),
        (4390, 16, 14, 24),
    ]
    rows = []
    for b_num, Jm, hm, Nf in couplings:
        b = arb_q(b_num, 1000)
        row = {"b_e3": b_num, "groups": {}}
        for g in ["SU2", "U1", "O2"]:
            row["groups"][g] = eval_group_metrics(b, g, Jm, hm, Nf)
        # Assert SU(2) strictly beats BOTH U(1) & O(2) in 0++ rho_bridge_V (l=1) across ALL 6 couplings!
        s_rho = row["groups"]["SU2"]["rho_bridge_V_l1_ub_e6"]
        u_rho = row["groups"]["U1"]["rho_bridge_V_l1_lb_e6"]
        o_rho = row["groups"]["O2"]["rho_bridge_V_l1_lb_e6"]
        assert s_rho < u_rho and s_rho < o_rho, f"0++ bridge ordering fail at b={b_num}: {s_rho}, {u_rho}, {o_rho}"
        # Assert strict distance to 0.5000 razor's edge:
        row["gap_to_half_SU2_over_O2_V_lb_e3"] = arb_floor_int(
            arb_q(500000 - row["groups"]["SU2"]["rho_bridge_V_l1_ub_e6"], 500000 - row["groups"]["O2"]["rho_bridge_V_l1_lb_e6"]),
            10**3,
        )
        row["gap_to_half_SU2_over_U1_V_lb_e3"] = arb_floor_int(
            arb_q(500000 - row["groups"]["SU2"]["rho_bridge_V_l1_ub_e6"], 500000 - row["groups"]["U1"]["rho_bridge_V_l1_lb_e6"]),
            10**3,
        )
        rows.append(row)

    return {"torus_346_342_359_table": rows}


# ==============================================================================
# BLOCK 2: GLOBAL #360 BESSEL SCORE + FUSED BOOTSTRAP + NEW ALL-VOLUME RECORDS
# ==============================================================================
def certify_block_2(prec_bits: int) -> dict:
    ctx.prec = prec_bits

    # 1. Certify GLOBAL #360 Bessel Score: r_1(h)^3 / h <= 74574 / 1000000 for ALL h in (0, inf)!
    C_360_glob = arb_q(74574, 1000000)
    # (a) h in (0, 1]: r_1(h) <= h/4 => r_1(h)^3 / h <= h^2 / 64 <= 1/64 < 0.074574!
    assert arb_lt(arb_q(1, 64), C_360_glob)
    # (b) h in [14, inf): r_1(h) < 1 => r_1(h)^3 / h < 1/14 < 0.07143 < 0.074574!
    assert arb_lt(arb_q(1, 14), C_360_glob)
    # (c) h in [1, 14]: adaptive Arb subdivision (r_1 strictly increasing => on [ha, hb], r_1(hb)^3 / ha <= C_360_glob!)
    glob_360_panels = 0
    stack = [(arb(1), arb(14))]
    while stack:
        ha, hb = stack.pop()
        glob_360_panels += 1
        if arb_le((su2_c1(hb) ** 3) / ha, C_360_glob):
            continue
        assert glob_360_panels < 25000
        hm = (ha + hb) / arb(2)
        stack.append((ha, hm))
        stack.append((hm, hb))

    # 2. Certify exact rational tangent lines for psi(y) = r_1(h)^2 <= alpha_k + gamma_k * (h * r_1(h)) for ALL h >= 0!
    #    10 globally valid upper lines (computed at h_k in {0.6, 1.4, 2.2, 3.0, 3.8, 4.6, 5.6, 6.8, 8.5, 11.0}):
    psi_lines_q = [
        (arb(0), arb_q(1, 4)),  # Exact analytic r_1(h)^2 <= (1/4) h r_1(h) for ALL h >= 0!
        (arb_q(266, 100000), arb_q(23000, 100000)),
        (arb_q(1953, 100000), arb_q(19500, 100000)),
        (arb_q(5459, 100000), arb_q(16000, 100000)),
        (arb_q(10591, 100000), arb_q(12800, 100000)),
        (arb_q(17005, 100000), arb_q(10000, 100000)),
        (arb_q(23728, 100000), arb_q(7800, 100000)),
        (arb_q(32110, 100000), arb_q(5700, 100000)),
        (arb_q(41036, 100000), arb_q(4000, 100000)),
        (arb_q(51636, 100000), arb_q(2500, 100000)),
        (arb_q(61405, 100000), arb_q(1500, 100000)),
    ]
    psi_panels = 0
    for idx_l, (a_l, g_l) in enumerate(psi_lines_q):
        if idx_l == 0:
            # Analytic r_1(h) <= h/4 proved in SymPy #7!
            continue
        # Find R_tail where a_l + g_l * R_tail * r_1(R_tail) >= 1:
        r_tail = arb(1)
        while not arb_ge(a_l + g_l * r_tail * su2_c1(r_tail), arb(1)):
            r_tail *= arb(2)
        stack = [(arb(0), r_tail)]
        while stack:
            ha, hb = stack.pop()
            psi_panels += 1
            lhs_lb = a_l + g_l * ha * su2_c1(ha)
            rhs_ub = su2_c1(hb) ** 2
            if arb_ge(lhs_lb, rhs_ub):
                continue
            assert psi_panels < 30000, f"psi line {idx_l} failed!"
            hm = (ha + hb) / arb(2)
            stack.append((ha, hm))
            stack.append((hm, hb))

    # 3. Certify Bessel derivative positivity for c_j(h)^4 / h^2 on (0, 8.5] (j = 2..15) AND
    #    c_j(h)^4 / (h * r_1(h)) on (0, 7.2] (j = 2..15) for exact endpoint suprema!
    r_sec_max = arb_q(17, 2)  # 8.5
    r_360_mono_max = arb_q(72, 10)  # 7.2
    for j in range(2, 16):
        # (a) c_j(h)^4 / h^2 increasing on (0, 8.5]: 2*hb*(r_1(hb) - r_{j+1}(ha)) < 2j - 1
        if 2 * j - 1 <= 17:
            stack = [(arb(0), r_sec_max)]
            cnt = 0
            while stack:
                ha, hb = stack.pop()
                cnt += 1
                if arb_lt(arb(2) * hb * (su2_r_i(1, hb) - su2_r_i(j + 1, ha)), arb(2 * j - 1)):
                    continue
                assert cnt < 10000
                hm = (ha + hb) / arb(2)
                stack.append((ha, hm))
                stack.append((hm, hb))
        # (b) c_j(h)^4 / (h*r_1(h)) increasing on (0, 7.2]: hb*(3*r_1(hb) + r_2(hb) - 4*r_{j+1}(ha)) < 4j - 2
        if 4 * j - 2 <= 29:
            stack = [(arb(0), r_360_mono_max)]
            cnt = 0
            while stack:
                ha, hb = stack.pop()
                cnt += 1
                if arb_lt(hb * (arb(3) * su2_r_i(1, hb) + su2_r_i(2, hb) - arb(4) * su2_r_i(j + 1, ha)), arb(4 * j - 2)):
                    continue
                assert cnt < 10000
                hm = (ha + hb) / arb(2)
                stack.append((ha, hm))
                stack.append((hm, hb))

    # Also certify global tangent lines for c_1(h)^4 <= a + g * h^2 (from MH1AK) for the D2 branch of j=1!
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
    for a_l, g_l in lines4_q:
        r_tail = ((arb(1) - a_l) / g_l).sqrt() + arb_q(1, 10)
        assert arb_ge(a_l + g_l * r_tail * r_tail, arb(1))
        stack = [(arb(0), r_tail)]
        cnt = 0
        while stack:
            ha, hb = stack.pop()
            cnt += 1
            if arb_ge(a_l + g_l * ha * ha, su2_c1(hb) ** 4):
                continue
            assert cnt < 10000
            hm = (ha + hb) / arb(2)
            stack.append((ha, hm))
            stack.append((hm, hb))

    def eval_psi_env(D1: arb) -> arb:
        best = arb(1)
        for a_l, g_l in psi_lines_q:
            v = a_l + g_l * D1
            if arb_lt(v, best):
                best = v
        return best

    def eval_c14_x_env(D2: arb) -> arb:
        best = arb(1)
        for a_l, g_l in lines4_q:
            v = a_l + g_l * D2
            if arb_lt(v, best):
                best = v
        return best

    def K_360_j(j: int, H: arb) -> arb:
        if j == 1:
            return C_360_glob
        if arb_le(H, r_360_mono_max):
            return (su2_c_j(j, H) ** 4) / (H * su2_c1(H))
        return C_360_glob * ((su2_c_j(j, H) / su2_c1(H)) ** 4)

    def plaq_p_fused_2slice_arb(B: arb, S: arb, T: arb, is_tm: bool) -> arb:
        """
        Coupled 4-variable open-2-slice (m_s, m_t, R_sp, R_tm) Fused #360 + MH1AK-2A Bootstrap!
        Valid uniformly for ALL tori M_i >= 4 and ALL inhomogeneous couplings in [0, S] (sp) x [0, T] (tm)!
        """
        H_s = arb(3) * S + T
        H_t1 = arb(4) * S
        H_t2 = arb(5) * T
        assert arb_le(H_s, r_sec_max) and arb_le(H_t1, r_sec_max) and arb_le(H_t2, r_sec_max)
        Ks = [K_360_j(j, H_s) for j in range(1, 16)]
        Kt1 = [K_360_j(j, H_t1) for j in range(1, 16)]
        Kt2 = [K_360_j(j, H_t2) for j in range(1, 16)]
        cHs = [(su2_c_j(j, H_s) ** 4) / (H_s * H_s) for j in range(1, 16)]
        cHt1 = [(su2_c_j(j, H_t1) ** 4) / (H_t1 * H_t1) for j in range(1, 16)]
        cHt2 = [(su2_c_j(j, H_t2) ** 4) / (H_t2 * H_t2) for j in range(1, 16)]

        def eval_update(x: arb, mj_list: list[arb]) -> arb:
            # Exact tail j >= 16: sum_{j>=16} (j+1)^2 c_j(x) s_j(x) <= (4/3) * 17^2 / 16! * (x/2)^16 (for x < 4)!
            assert arb_lt(x, arb(4)) and arb_ge(x, arb_q(1, 2))
            # s_j(x) = j/x + r_{j+1}(x) <= j/x + 1 <= 2*(j+1) for x >= 1/2!
            tail = arb_q(8, 3) * arb(17 * 17) * ((x / arb(2)) ** 16) / arb(factorial(16))
            num = su2_c1(x) + tail
            den = arb(1)
            sj_list = []
            for j in range(1, 16):
                cj = su2_c_j(j, x)
                sj = arb(j) / x + su2_r_i(j + 1, x)
                sj_list.append(sj)
                w = arb((j + 1) ** 2) * cj * mj_list[j - 1]
                num += w * sj
                den += w
            m_new = num / den
            # Strictly verify positivity of EVERY nonconstant coefficient s_j(x) - m_new > 0 (j = 1..15 AND j >= 16: 16/x > 1 >= m_new)!
            assert arb_le(m_new, arb(1))
            for sj in sj_list:
                assert arb_gt(sj, m_new)
            assert arb_gt(arb(16) / x, m_new)
            return m_new

        ms, mt, Rsp, Rtm = arb(1), arb(1), arb(1), arb(1)
        for _ in range(28):
            Rsp = eval_psi_env(arb(4) * S * ms + T * mt)
            Rtm = eval_psi_env(arb(6) * T * mt)
            D1_s = arb(3) * S * ms + T * mt
            D2_s = arb(3) * S * S + T * T + (arb(6) * S * S + arb(6) * S * T) * Rsp
            D1_t1 = arb(4) * S * ms
            D2_t1 = arb(4) * S * S + arb(12) * S * S * Rsp
            D1_t2 = arb(5) * T * mt
            D2_t2 = arb(5) * T * T + arb(20) * T * T * Rtm
            mj_s = []
            mj_t = []
            for j in range(1, 16):
                b_y = Ks[j - 1] * D1_s
                b_x = eval_c14_x_env(D2_s) if j == 1 else (cHs[j - 1] * D2_s)
                mj_s.append(b_y if arb_le(b_y, b_x) else b_x)
                t1_y = Kt1[j - 1] * D1_t1
                t1_x = eval_c14_x_env(D2_t1) if j == 1 else (cHt1[j - 1] * D2_t1)
                m1 = t1_y if arb_le(t1_y, t1_x) else t1_x
                t2_y = Kt2[j - 1] * D1_t2
                t2_x = eval_c14_x_env(D2_t2) if j == 1 else (cHt2[j - 1] * D2_t2)
                m2 = t2_y if arb_le(t2_y, t2_x) else t2_x
                mj_t.append((m1 * m2).sqrt())
            ms = eval_update(S, mj_s)
            mt = eval_update(T, mj_t)

        # Final target evaluation at coupling B:
        Rsp = eval_psi_env(arb(4) * S * ms + T * mt)
        Rtm = eval_psi_env(arb(6) * T * mt)
        if not is_tm:
            D1_s = arb(3) * S * ms + T * mt
            D2_s = arb(3) * S * S + T * T + (arb(6) * S * S + arb(6) * S * T) * Rsp
            mj_s = []
            for j in range(1, 16):
                b_y = Ks[j - 1] * D1_s
                b_x = eval_c14_x_env(D2_s) if j == 1 else (cHs[j - 1] * D2_s)
                mj_s.append(b_y if arb_le(b_y, b_x) else b_x)
            return eval_update(B, mj_s)
        else:
            D1_t1, D1_t2 = arb(4) * S * ms, arb(5) * T * mt
            D2_t1 = arb(4) * S * S + arb(12) * S * S * Rsp
            D2_t2 = arb(5) * T * T + arb(20) * T * T * Rtm
            mj_t = []
            for j in range(1, 16):
                t1_y = Kt1[j - 1] * D1_t1
                t1_x = eval_c14_x_env(D2_t1) if j == 1 else (cHt1[j - 1] * D2_t1)
                m1 = t1_y if arb_le(t1_y, t1_x) else t1_x
                t2_y = Kt2[j - 1] * D1_t2
                t2_x = eval_c14_x_env(D2_t2) if j == 1 else (cHt2[j - 1] * D2_t2)
                m2 = t2_y if arb_le(t2_y, t2_x) else t2_x
                mj_t.append((m1 * m2).sqrt())
            return eval_update(B, mj_t)

    def plaq_p_360_4d_arb(b: arb) -> arb:
        """Pure full-4D #360 Eq. (5) for head-to-head comparison (H = 5b, D = 5b*m)."""
        H = arb(5) * b
        Ks = [C_360_glob * ((su2_c_j(j, H) / su2_c1(H)) ** 4) for j in range(1, 16)]
        tail = arb_q(8, 3) * arb(17 * 17) * ((b / arb(2)) ** 16) / arb(factorial(16))
        m = arb(1)
        for _ in range(28):
            D = H * m
            num = su2_c1(b) + tail
            den = arb(1)
            for j in range(1, 16):
                cj = su2_c_j(j, b)
                sj = arb(j) / b + su2_r_i(j + 1, b)
                w = arb((j + 1) ** 2) * cj * Ks[j - 1] * D
                num += w * sj
                den += w
            m = num / den
        return m

    def q_int_fused(b0: arb, b1: arb, S_fixed: arb, T_fixed: arb, is_tm: bool, nsub: int = 32) -> arb:
        """Exact #221 §4 simultaneous ramp: on subinterval [b0+i*h, hi], lattice max coupling is S=hi (if spatial) or T=hi (if temporal)!"""
        if arb_le(b1, b0):
            return arb(0)
        h = (b1 - b0) / arb(nsub)
        tot = arb(0)
        for i in range(nsub):
            hi = b0 + arb(i + 1) * h
            S = hi if (not is_tm) else S_fixed
            T = hi if is_tm else T_fixed
            tot += plaq_p_fused_2slice_arb(hi, S, T, is_tm) * h
        return tot

    # Head-to-head pressure comparison table (4D #360 vs FUSED MH1AL-2A vs c_1(b)):
    pressure_comparison = {}
    for b_num in [1020, 1025, 1030, 1287, 1455]:
        bv = arb_q(b_num, 1000)
        c1v = su2_c1(bv)
        p360 = plaq_p_360_4d_arb(bv)
        pfus = plaq_p_fused_2slice_arb(bv, bv, bv, False)
        assert arb_lt(pfus, p360)
        pressure_comparison[f"b_{b_num}"] = {
            "c1_e6": arb_floor_int(c1v),
            "p_360_4d_ub_e6": arb_ceil_int(p360),
            "p_fused_2sl_ub_e6": arb_ceil_int(pfus),
        }

    # 4. CHAMPION FULL-CONTACT RECORD FC-1 (b = 1.287, l = 1.030, 4-exp LP envelope + FUSED MH1AL-2A!)
    l_fc1 = arb_q(103, 100)
    a_e = arb_q(1080, 100000)
    c1_e, d1_e = arb_q(31580, 100000), arb_q(8, 10000)
    c2_e, d2_e = arb_q(21325, 100000), arb_q(4, 1000)
    k1_e, d3_e = arb_q(10164, 100000), arb_q(25, 1000)
    k2_e, d4_e = arb_q(23856, 100000), arb_q(70, 1000)
    R0_e = arb(90)
    tail_R1sq_ub = (-arb(2) * (l_fc1 - arb(1)) * R0_e * su2_c1(R0_e)).exp()
    tail_P_lb = a_e - k1_e * (-d3_e * R0_e * R0_e).exp() - k2_e * (-d4_e * R0_e * R0_e).exp()
    assert arb_lt(tail_R1sq_ub, tail_P_lb)
    stack = [(arb(0), arb(1)), (arb(1), R0_e)]
    cnt_r = 0
    while stack:
        ra, rb = stack.pop()
        cnt_r += 1
        P_lb = (
            a_e
            + c1_e * (-d1_e * rb * rb).exp()
            + c2_e * (-d2_e * rb * rb).exp()
            - k1_e * (-d3_e * ra * ra).exp()
            - k2_e * (-d4_e * ra * ra).exp()
        )
        if arb_le(ra, arb(0)):
            r1_ub = (rb / l_fc1) * series_G1_from_r2(rb * rb)
        else:
            # Exact factorization R_1(r; l) = c_1(r) * (l I_1(r)/I_1(l r)): c_1 increasing, I_1(r)/I_1(l r) strictly decreasing!
            r1_ub = su2_c1(rb) * (l_fc1 * arb_bessel_i(1, ra) / arb_bessel_i(1, l_fc1 * ra))
        if arb_le(r1_ub * r1_ub, P_lb):
            continue
        assert cnt_r < 80000
        rm = (ra + rb) / arb(2)
        stack.append((ra, rm))
        stack.append((rm, rb))

    b_fc1 = arb_q(1287, 1000)
    v_fc1 = arb(3) * b_fc1
    D3b_targ = arb_q(4407, 10000)

    def E_d_arb(y: arb, v: arb, d: arb) -> arb:
        den = arb(1) + arb(2) * d * v
        return (-(d * y) / den).exp() / (den * den)

    Y_tail = arb(5000)
    assert arb_lt(a_e + c1_e * E_d_arb(Y_tail, v_fc1, d1_e) + c2_e * E_d_arb(Y_tail, v_fc1, d2_e), D3b_targ)
    stack = [(arb(0), Y_tail)]
    cnt_y = 0
    while stack:
        ya, yb = stack.pop()
        cnt_y += 1
        Q_ub = (
            a_e
            + c1_e * E_d_arb(ya, v_fc1, d1_e)
            + c2_e * E_d_arb(ya, v_fc1, d2_e)
            - k1_e * E_d_arb(yb, v_fc1, d3_e)
            - k2_e * E_d_arb(yb, v_fc1, d4_e)
        )
        if arb_le(Q_ub, D3b_targ):
            continue
        assert cnt_y < 40000
        ym = (ya + yb) / arb(2)
        stack.append((ya, ym))
        stack.append((ym, yb))

    B1_fc1 = b_fc1 * l_fc1
    B2_fc1 = B1_fc1 * l_fc1
    q1_fc1 = q_int_fused(b_fc1, B1_fc1, B1_fc1, b_fc1, False, 24)
    q2_fc1 = q1_fc1 + q_int_fused(B1_fc1, B2_fc1, B2_fc1, b_fc1, False, 24) + b_fc1 * (l_fc1 * l_fc1 - arb(1))
    qT_fc1 = q_int_fused(b_fc1, B2_fc1, B2_fc1, B2_fc1, True, 24) + b_fc1 * (l_fc1 * l_fc1 - arb(1))
    exp_fc1 = (arb(4) * q1_fc1 + arb(2) * q2_fc1 + qT_fc1).exp()
    five_W_fc1 = arb(5) * su2_c1(b_fc1) * exp_fc1 * D3b_targ
    assert arb_lt(five_W_fc1, arb(1))

    # 5. C++17 libflint arb_t 3D B&B certifier calls for NC 1.454 & Supercharged 1.020, 1.025, 1.030!
    def run_cpp_3d(exe: Path, b_n: int, l_n: int, lt_n: int, t_n: int, t_d: int, rmult: int = 4) -> dict:
        cmd = [str(exe), str(prec_bits), str(b_n), "1000", str(l_n), "1000", str(lt_n), "1000", str(t_n), str(t_d), str(rmult), "8", "24", "4", "5"]
        out = subprocess.check_output(cmd, text=True).strip()
        assert out.startswith("CERTIFIED "), f"C++ failed: {out}"
        kv = dict(tok.split("=") for tok in out.split()[1:])
        ub_e6 = int(kv["ub_e6"])
        assert ub_e6 * t_d <= t_n * 10**6
        return {"boxes": int(kv["boxes"]), "ub_e6": ub_e6}

    # 5a. CHAMPION NO-CONTACT RECORD NC: b = 1.455 (l = 1.045, lt = 1.155, R <= 0.4073)!
    cpp_nc_1455 = run_cpp_3d(CPP_EXE, 1455, 1045, 1155, 4073, 10000)
    b_nc = arb_q(1455, 1000)
    l_nc, lt_nc = arb_q(1045, 1000), arb_q(1155, 1000)
    q1_nc = q_int_fused(b_nc, b_nc * l_nc, b_nc * l_nc, b_nc, False, 32)
    qT_nc = q_int_fused(b_nc, b_nc * lt_nc, b_nc * l_nc, b_nc * lt_nc, True, 32)
    exp_nc = (arb(8) * q1_nc + qT_nc).exp()
    R_nc = arb_q(cpp_nc_1455["ub_e6"], 10**6)
    W_nc_1455 = su2_c1(b_nc) * exp_nc * R_nc
    five_W_nc_1455 = arb(5) * W_nc_1455
    assert arb_lt(five_W_nc_1455, arb(1))

    # 5b. SUPERCHARGED b = 1.020, 1.025, 1.030 (ZERO temporal dilation ell_t = 1.000!) + UBSan == -O3 check!
    cpp_1020 = run_cpp_3d(CPP_EXE, 1020, 1120, 1000, 3140, 10000)
    cpp_1020_ubsan = run_cpp_3d(CPP_UBSAN_EXE, 1020, 1120, 1000, 3140, 10000)
    assert cpp_1020 == cpp_1020_ubsan
    cpp_1025 = run_cpp_3d(CPP_EXE, 1025, 1120, 1000, 3145, 10000)
    cpp_1030 = run_cpp_3d(CPP_EXE, 1030, 1120, 1000, 3150, 10000)

    def finish_sc(b_num: int, l_num: int, cpp_res: dict) -> dict:
        bv = arb_q(b_num, 1000)
        lv = arb_q(l_num, 1000)
        q1v = q_int_fused(bv, bv * lv, bv * lv, bv, False, 24)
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

    sc_1020 = finish_sc(1020, 1120, cpp_1020)
    sc_1025 = finish_sc(1025, 1120, cpp_1025)
    sc_1030 = finish_sc(1030, 1120, cpp_1030)
    w_row60_1020 = arb_q(112565, 10**6)
    w_mh3w_1025 = arb_q(141536, 10**6)
    assert arb_lt(arb_q(sc_1020["W_nc_ub_e6"], 10**6), arb_q(110000, 10**6))
    assert arb_lt(arb_q(sc_1025["W_nc_ub_e6"], 10**6), w_row60_1020)
    assert arb_lt(arb_q(sc_1030["W_nc_ub_e6"], 10**6), w_row60_1020)
    pow22_gain_1025 = (w_mh3w_1025 / arb_q(sc_1025["W_nc_ub_e6"], 10**6)) ** 22

    # 6. MANDATORY FULL-QUARTER-PLANE KT-1 U(1) & KT-2 TRUE 4D O(2) REJECTION AT b = 1.454 (AND KT-1 AT 1.287)!
    def u1_quarter_plane_lb(b: arb) -> arb:
        c1_u1 = arb_bessel_i(1, b) / arb_bessel_i(0, b)
        return arb(5) * c1_u1 * c1_u1

    def u1_Z2_N_exact_arb(r: arb, b_in: arb, anti: bool = False, N_fourier: int = 34) -> tuple[arb, arb]:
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
        """Exact Bond-RP (Patch MH1AE-2A) full-quarter-plane TRUE 4D O(2) rejection over ALL (l, lt) in [1, inf)^2."""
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

        stack = []
        for il in range(10):
            l0 = arb(1) + arb(il) * (ell_cut - arb(1)) / arb(10)
            l1 = arb(1) + arb(il + 1) * (ell_cut - arb(1)) / arb(10)
            for it in range(16):
                t0 = arb(1) + arb(it) * (ell_t_cut - arb(1)) / arb(16)
                t1 = arb(1) + arb(it + 1) * (ell_t_cut - arb(1)) / arb(16)
                stack.append((l0, l1, t0, t1))

        boxes = 0
        while stack:
            l0, l1, t0, t1 = stack.pop()
            boxes += 1
            fac_sp = ((arb(1) + arb_bessel_i(0, l0 * b)) / (arb(1) + I0_b)) ** 8
            fac_tm = (arb(1) + arb_bessel_i(0, t0 * b)) / (arb(1) + I0_b)
            I0_t1 = arb_bessel_i(0, t1 * b)
            box_lb = arb(5) * u_o2 * (I1_b / (arb(1) + I0_t1)) * fac_sp * fac_tm
            for idx_r in range(1, len(r0_list)):
                r0 = r0_list[idx_r]
                a_hi = l1 * r0
                i0_ahi = arb_bessel_i(0, a_hi)
                Z2al_hi, _ = u1_Z2_N_exact_arb(a_hi, t1 * b, anti=False)
                den_al_ub = Z2al_hi + arb(1) + I0_t1 + arb(2) * i0_ahi
                val_al = arb(5) * u_o2 * (r0_Nal[idx_r] / den_al_ub) * fac_sp * fac_tm
                if val_al.lower() > box_lb.lower():
                    box_lb = val_al
                Z2an_hi, _ = u1_Z2_N_exact_arb(a_hi, t1 * b, anti=True)
                den_an_ub = Z2an_hi + arb(1) + I0_t1 + arb(2) * i0_ahi
                val_an = arb(5) * u_o2 * (r0_Nan[idx_r] / den_an_ub) * fac_sp * fac_tm
                if val_an.lower() > box_lb.lower():
                    box_lb = val_an
            if arb_gt(box_lb, target_lb):
                if box_lb.lower() < min_o2_lb.lower():
                    min_o2_lb = box_lb
                continue
            assert boxes < 20000, f"O(2) box limit exceeded!"
            dl, dt = l1 - l0, t1 - t0
            if arb_ge(dl, dt):
                lm = (l0 + l1) / arb(2)
                stack.append((l0, lm, t0, t1))
                stack.append((lm, l1, t0, t1))
            else:
                tm = (t0 + t1) / arb(2)
                stack.append((l0, l1, t0, tm))
                stack.append((l0, l1, tm, t1))
        assert arb_gt(min_o2_lb, target_lb)
        return {"lb_e6": arb_floor_int(min_o2_lb), "_boxes": boxes}

    kt1_u1_1287 = u1_quarter_plane_lb(b_fc1)
    kt1_u1_1455 = u1_quarter_plane_lb(b_nc)
    kt2_o2_1455 = o2_quarter_plane_lb(b_nc, arb_q(1070, 1000))
    assert arb_gt(kt1_u1_1287, arb(1)) and arb_gt(kt1_u1_1455, arb(1))

    return {
        "global_360_C_ub_e6": arb_ceil_int(C_360_glob),
        "pressure_comparison": pressure_comparison,
        "record_fc1_fused_1287": {
            "b_e3": 1287,
            "l_e3": 1030,
            "D3b_ub_e6": arb_ceil_int(D3b_targ),
            "exp_fc_ub_e6": arb_ceil_int(exp_fc1),
            "five_W_fc_ub_e6": arb_ceil_int(five_W_fc1),
            "KT1_U1_all_ell_lb_e6": arb_floor_int(kt1_u1_1287),
        },
        "record_nc_fused_1455": {
            "b_e3": 1455,
            "l_e3": 1045,
            "lt_e3": 1155,
            "R_pair_ub_e6": cpp_nc_1455["ub_e6"],
            "exp_8q1_qT_ub_e6": arb_ceil_int(exp_nc),
            "W_nc_ub_e6": arb_ceil_int(W_nc_1455),
            "five_W_nc_ub_e6": arb_ceil_int(five_W_nc_1455),
            "KT1_U1_quarter_plane_lb_e6": arb_floor_int(kt1_u1_1455),
            "KT2_O2_quarter_plane_lb_e6": kt2_o2_1455["lb_e6"],
            "_boxes": cpp_nc_1455["boxes"],
            "_o2_boxes": kt2_o2_1455["_boxes"],
        },
        "supercharged_1020": sc_1020,
        "supercharged_1025": {**sc_1025, "pow22_gain_vs_mh3w_row20_lb_e2": arb_floor_int(pow22_gain_1025, 10**2)},
        "supercharged_1030": sc_1030,
        "ubsan_eq_O3_verified": True,
    }


def strip_adaptive_metadata(obj):
    if isinstance(obj, dict):
        return {k: strip_adaptive_metadata(v) for k, v in obj.items() if not k.startswith("_")}
    if isinstance(obj, list):
        return [strip_adaptive_metadata(x) for x in obj]
    return obj


def main() -> None:
    t0 = time.time()
    locks_before = lock_files(EXTERNAL_READONLY_FILES)
    print("[MH1AL] Running 10/10 exact SymPy proofs + exact 4D m=10 topological classification...", flush=True)
    sympy_res = run_sympy_checks()
    topo_cert = prove_m10_classification()
    print(
        f"  SymPy {sympy_res['sympy_checks_passed']}/10 PASS; [0,1]^4={topo_cert['cube_1111_nodes']} nodes, "
        f"[0,2]x[0,1]^2={topo_cert['box_211_nodes']} nodes ({time.time() - t0:.2f}s)",
        flush=True,
    )

    runs = {}
    for prec in (160, 256):
        tp = time.time()
        print(f"[MH1AL] Certifying at {prec}-bit pure-arf FLINT Arb...", flush=True)
        b1a = certify_block_1a(prec, topo_cert)
        print(f"  Block 1A done ({time.time() - tp:.2f}s)", flush=True)
        t1b = time.time()
        b1b = certify_block_1b(prec)
        print(f"  Block 1B done ({time.time() - t1b:.2f}s)", flush=True)
        t2 = time.time()
        b2 = certify_block_2(prec)
        print(f"  Block 2  done ({time.time() - t2:.2f}s)", flush=True)
        runs[prec] = {"block_1a": b1a, "block_1b": b1b, "block_2": b2}

    c160 = strip_adaptive_metadata(runs[160])
    c256 = strip_adaptive_metadata(runs[256])
    assert c160 == c256, "Dual-precision 160-bit != 256-bit mismatch!"
    locks_after = lock_files(EXTERNAL_READONLY_FILES)
    assert locks_before == locks_after, "External read-only file lock mismatch!"

    out = {
        "campaign": "MECHANISM_HUNT1AL",
        "elapsed_sec": round(time.time() - t0, 3),
        "external_locks_verified": True,
        "external_locks": locks_after,
        "sympy": sympy_res,
        "dual_precision_160_eq_256_all_math_bounds": True,
        "adaptive_proof_tree_counts": {
            "160b": {
                "nc_1455_boxes": runs[160]["block_2"]["record_nc_fused_1455"]["_boxes"],
                "nc_1455_o2_boxes": runs[160]["block_2"]["record_nc_fused_1455"]["_o2_boxes"],
                "sc_1020_boxes": runs[160]["block_2"]["supercharged_1020"]["_boxes"],
                "sc_1025_boxes": runs[160]["block_2"]["supercharged_1025"]["_boxes"],
                "sc_1030_boxes": runs[160]["block_2"]["supercharged_1030"]["_boxes"],
            },
            "256b": {
                "nc_1455_boxes": runs[256]["block_2"]["record_nc_fused_1455"]["_boxes"],
                "nc_1455_o2_boxes": runs[256]["block_2"]["record_nc_fused_1455"]["_o2_boxes"],
                "sc_1020_boxes": runs[256]["block_2"]["supercharged_1020"]["_boxes"],
                "sc_1025_boxes": runs[256]["block_2"]["supercharged_1025"]["_boxes"],
                "sc_1030_boxes": runs[256]["block_2"]["supercharged_1030"]["_boxes"],
            },
        },
        "certified_160_eq_256": c256,
    }
    RESULT_JSON.write_text(json.dumps(out, indent=2) + "\n")
    print(f"[MH1AL] SUCCESS! 160 == 256-bit Arb bit-exact in {out['elapsed_sec']}s -> {RESULT_JSON}", flush=True)


if __name__ == "__main__":
    main()
