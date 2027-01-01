#!/usr/bin/env python3
"""
Wave 10 Verification Script (Agent 2 — Route B):
  Front 1: Breaking the 0.416656 Worst-Case Haar Wall Unconditionally (Zero Computer)
           via Perturbed 4-Ball Steklov + Sharp c=6 Riccati-Bessel Bound + Independent-Star
           & Period-3 Star-Tiling Block-Dobrushin, plus Explicit Global Zero-Staple Obstruction.
  Front 2: Unconditional Non-Abelian (HD-Bulk) on Geodesically Convex Small-Field Slabs
           (Discrete Hardy 1/4, Right-Invariant 2-Link & 4-Link Zeeman Hessians, O'Neill/Ricci
           vs Savvidy R-Cutoff) + Thermalized 4D SU(2) vs Gapless 4D U(1) Soft-Hardy Measurement.

Outputs: verify_wave10.json (strictly inside route_b_affinity/).
"""
import os
os.environ["VECLIB_MAXIMUM_THREADS"] = "1"
os.environ["OMP_NUM_THREADS"] = "1"
os.environ["OPENBLAS_NUM_THREADS"] = "1"
os.environ["MKL_NUM_THREADS"] = "1"

import json
import time
from math import exp, log, pi, sqrt, sin, cos
import numpy as np
import sympy as sp
from scipy.optimize import brentq, minimize_scalar
from scipy.special import iv


# =============================================================================
# PART 1A: LEMMA W10-1A (PERTURBED 4-BALL STEKLOV) & LEMMA W10-1B (c=6 RICCATI)
# =============================================================================

def logZ_s3(r: float) -> float:
    if r < 1e-12:
        return 0.0
    return float(np.log(2.0 * iv(1, r) / r))


def g1_s3(r: float) -> float:
    if r < 1e-10:
        return 0.25 * r - (r ** 3) / 96.0
    return float(iv(2, r) / iv(1, r))


def eps1_rat6(b: float) -> float:
    """3-line purely rational c=6 upper bound on delta_1(u; h, b) for all |h| <= 5, b <= 1/2."""
    return (
        (25.0 * b ** 4) / (12.0 * (8.0 + 26.0 * b ** 2))
        + (53.0 * 625.0 * b ** 8)
        / (540.0 * (8.0 + 26.0 * b ** 2) * (8.0 + 16.0 * b ** 2) * (8.0 + 36.0 * b ** 2))
    )


def eps1_log6(b: float) -> float:
    """Exact closed-form identric-logarithmic c=6 double-integral bound at h = 5."""
    A0 = 8.0 + 26.0 * b ** 2
    t = 10.0 * b ** 2 / A0
    Im = exp(((1.0 + t) * log(1.0 + t) - (1.0 - t) * log(1.0 - t)) / (2.0 * t) - 1.0)
    Psi = Im - (1.0 - t ** 2) / (2.0 * t) * log((1.0 + t) / (1.0 - t))
    return (A0 / 24.0) * Psi


def eps1_true_bessel(b: float) -> float:
    """Exact numerical max_{u in [-1,1]} delta_1(u; h=5, b)."""
    def neg_d(u):
        p = logZ_s3(b * sqrt(26.0 + 10.0 * u))
        lin = 0.5 * (1.0 + u) * logZ_s3(6.0 * b) + 0.5 * (1.0 - u) * logZ_s3(4.0 * b)
        return -(p - lin)
    res = minimize_scalar(neg_d, bounds=(-1.0, 1.0), method="bounded")
    return float(-res.fun)


def verify_part1a_riccati_and_steklov():
    r = sp.Symbol("r", positive=True)
    S2 = r ** 2 + 4 + r ** 4 / (48 + 6 * r ** 2)
    S2p = sp.diff(S2, r)
    rhs_expr = sp.factor(sp.together(4 * S2 - r * S2p))
    lhs_sq = sp.together(4 * (S2 - r ** 2) ** 2 * S2)
    diff_sq = sp.factor(sp.together(lhs_sq - rhs_expr ** 2))
    # Verify exact factorization: r^8 * (r^2 + 6) * (7 r^4 + 128 r^2 + 768) / (54 * (r^2 + 8)^4)
    expected_diff = r ** 8 * (r ** 2 + 6) * (7 * r ** 4 + 128 * r ** 2 + 768) / (54 * (r ** 2 + 8) ** 4)
    assert sp.simplify(diff_sq - expected_diff) == 0

    # Small-r series of w_6(r) - u(r):
    w6_ser = sp.series(sp.sqrt(S2) - 2, r, 0, 11)
    I1 = sum((r / 2) ** (2 * k + 1) / (sp.factorial(k) * sp.factorial(k + 1)) for k in range(6))
    I2 = sum((r / 2) ** (2 * k + 2) / (sp.factorial(k) * sp.factorial(k + 2)) for k in range(6))
    u_ser = sp.series(r * I2 / I1, r, 0, 11)
    diff_ser = sp.series(w6_ser - u_ser, r, 0, 11)
    assert sp.simplify(diff_ser.removeO().coeff(r, 8) - sp.Rational(1, 61440)) == 0
    for k in range(8):
        assert diff_ser.removeO().coeff(r, k) == 0

    # Verify monotonicity of 2nd rational term in h on [0, 5] for b <= 1/2:
    h_s, b_s = sp.symbols("h b", positive=True)
    A0_s = 8 + b_s ** 2 * (h_s ** 2 + 1)
    term2 = h_s ** 4 / (A0_s * (A0_s ** 2 - 4 * b_s ** 4 * h_s ** 2))
    num2, _ = sp.fraction(sp.together(sp.diff(term2, h_s)))
    # Check exact sign factor: 2 h^3 (1024 + 384 b^2 + 192 b^2 h^2 + 48 b^4 + 16 b^4 h^2 + 2 b^6 - b^6 h^2 - b^6 h^6)
    expected_num2 = 2 * h_s ** 3 * (
        1024 + 384 * b_s ** 2 + 192 * b_s ** 2 * h_s ** 2 + 48 * b_s ** 4
        + 16 * b_s ** 4 * h_s ** 2 + 2 * b_s ** 6 - b_s ** 6 * h_s ** 2 - b_s ** 6 * h_s ** 6
    )
    assert sp.simplify(num2 - expected_num2) == 0

    # High-precision (50-digit mpmath) cross-check across r in [1e-3, 50.0] (zero cancellation!):
    import mpmath as mp
    mp.mp.dps = 50
    max_violation = -1.0
    for rv_f in np.logspace(-3, 1.7, 150):
        rv = mp.mpf(str(rv_f))
        u = rv * mp.besseli(2, rv) / mp.besseli(1, rv)
        exact_curv = ((u + 2) ** 2 - (rv ** 2 + 4)) / (rv ** 4)
        bnd = mp.mpf(1) / (48 + 6 * rv ** 2)
        assert exact_curv < bnd
        max_violation = max(max_violation, float(exact_curv - bnd))

    # Verify Lemma W10-1A directly on a concrete q=4 perturbed vMF distribution on S^3 via high-precision Gauss-Legendre!
    # Take h_lin along e_0 with |h_lin| = 1.0, and perturbation psi(U) = 4 * delta_1(U_0; h=5, b=0.42) >= 0.
    # On S^3, integral of f(u_0) dsigma = (2/pi) int_{-1}^1 f(t) sqrt(1-t^2) dt (Chebyshev Type II).
    pts, wts = np.polynomial.chebyshev.chebgauss(256)
    # Wait: chebgauss gives weights for 1/sqrt(1-t^2); for sqrt(1-t^2), multiply by (1 - t^2) and normalize!
    w_s3 = wts * (1.0 - pts ** 2)
    w_s3 /= np.sum(w_s3)
    b_t = 0.418
    h_lin = 1.0
    psi_vals = np.array([
        4.0 * (logZ_s3(b_t * sqrt(26.0 + 10.0 * t))
               - 0.5 * (1.0 + t) * logZ_s3(6.0 * b_t) - 0.5 * (1.0 - t) * logZ_s3(4.0 * b_t))
        for t in pts
    ])
    M_psi = float(np.max(psi_vals))
    w_vmf = w_s3 * np.exp(h_lin * pts)
    w_vmf /= np.sum(w_vmf)
    Z_psi = float(np.sum(w_vmf * np.exp(psi_vals)))
    w_mu = w_vmf * np.exp(psi_vals) / Z_psi
    mean_vmf = float(np.sum(w_vmf * pts))
    mean_mu = float(np.sum(w_mu * pts))
    var_vmf = float(np.sum(w_vmf * (pts - mean_vmf) ** 2))
    var_mu = float(np.sum(w_mu * (pts - mean_mu) ** 2))
    # 1-Lipschitz test function f(t) = t (longitudinal) and f(t) = |t - 0.2| (nonsmooth):
    f_ns = np.abs(pts - 0.2)
    cov_ns = abs(float(np.sum(w_mu * (f_ns - np.sum(w_mu * f_ns)) * (pts - mean_mu))))
    steklov_bnd = (exp(M_psi) / Z_psi) * (g1_s3(h_lin) / h_lin)
    assert var_mu <= (exp(M_psi) / Z_psi) * var_vmf + 1e-12
    assert var_mu <= steklov_bnd + 1e-12
    assert cov_ns <= steklov_bnd + 1e-12

    return {
        "riccati_c6_lhs2_minus_rhs2_exact": str(diff_sq),
        "riccati_c6_small_r_leading_term": "r^8 / 61440",
        "riccati_c6_max_num_violation_r_0p01_to_20": float(max_violation),
        "eps1_at_b_0p418": {
            "true_bessel_h5": round(eps1_true_bessel(0.418), 8),
            "exact_log6_c6": round(eps1_log6(0.418), 8),
            "three_line_rational_c6": round(eps1_rat6(0.418), 8),
        },
        "lemma_w10_1a_numerical_check": {
            "M_psi": round(M_psi, 8),
            "Z_psi": round(Z_psi, 8),
            "var_mu": round(var_mu, 8),
            "cov_nonsmooth": round(cov_ns, 8),
            "steklov_upper_bound": round(steklov_bnd, 8),
            "passed": True,
        },
    }


# =============================================================================
# PART 1B: THEOREM W10-1C (SINGLE-STAR 1x1 CLOSED FORM & PERIOD-3 STAR TILING)
# =============================================================================

def I_fourier(a: float, g: float, m: int) -> float:
    s = sqrt(a * a - 4.0 * g * g)
    r = (a - s) / (2.0 * g)
    return (r ** abs(m)) / s


def G0_inf(g: float, dz: int, rel: str) -> float:
    i4 = I_fourier(1.0 - 4.0 * g, g, dz)
    im2 = I_fourier(1.0 + 2.0 * g, g, dz)
    i0 = I_fourier(1.0, g, dz)
    if rel == "same":
        return i4 / 6.0 + im2 / 3.0 + i0 / 2.0
    if rel == "opp":
        return i4 / 6.0 + im2 / 3.0 - i0 / 2.0
    return i4 / 6.0 - im2 / 6.0


def alpha_inf_single_star(b: float, eps_fn, c_ch: float = 0.25):
    """Exact 1x1 closed-form Single-Star Block-Dobrushin coefficient on B_inf^line."""
    g = c_ch * b
    eps1 = eps_fn(b)
    g_same0 = G0_inf(g, 0, "same")
    g_perp0 = G0_inf(g, 0, "perp")
    g_same1 = G0_inf(g, 1, "same")
    g_perp1 = G0_inf(g, 1, "perp")
    g_same2 = G0_inf(g, 2, "same")
    rs = 1.0 / (1.0 - 6.0 * g)

    # Type P (24/30 of exterior edges): q = 4 leaves {(0,+-3), (+-1,+2)}
    cP = g_perp0 / g_same0
    u_src_P = g_same0 - cP * g_perp0
    sum_uk_P = 2.0 * (1.0 - cP) * g_perp0 + 2.0 * (g_same1 - cP * g_perp1)
    E4 = exp(4.0 * eps1)
    E3 = exp(3.0 * eps1)
    L4 = E3 * exp((b ** 2 / 8.0) * E3)
    den_P = E4 + (1.0 - E4 + 4.0 * L4 * g ** 2) * u_src_P + (E4 - L4) * g * sum_uk_P
    gamma_P = E4 / den_P
    sum_u_P = (1.0 - cP) * rs

    # Type Z (6/30 of exterior edges): q = 3 leaves {(0,+-2), (-1,+1)}
    cZ = g_same1 / g_same0
    u_src_Z = g_same0 - cZ * g_same1
    sum_uk_Z = 2.0 * (g_perp0 - cZ * g_perp1) + (g_same1 - cZ * g_same2)
    E2 = exp(2.0 * eps1)
    L3 = E2 * exp((b ** 2 / 8.0) * E2)
    den_Z = E3 + (1.0 - E3 + 3.0 * L3 * g ** 2) * u_src_Z + (E3 - L3) * g * sum_uk_Z
    gamma_Z = E3 / den_Z
    sum_u_Z = (1.0 - cZ) * rs

    alpha_w9 = (g / 7.0) * (24.0 * sum_u_P + 6.0 * sum_u_Z)
    alpha_st = (g / 7.0) * (24.0 * gamma_P * sum_u_P + 6.0 * gamma_Z * sum_u_Z)
    return alpha_st, alpha_w9, gamma_P, gamma_Z


def build_finite_line_data(k: int):
    V_set = {(j, 0, 0, 0) for j in range(k)}
    E_B = sorted({
        tuple(sorted((v, tuple(v[d] + (s if d == mu else 0) for d in range(4)))))
        for v in V_set for mu in range(4) for s in (-1, 1)
    })
    E_B_set = set(E_B)
    plaqs = set()
    for v, w in E_B:
        mu = [d for d in range(4) if v[d] != w[d]][0]
        base = v if v[mu] < w[mu] else w
        for nu in range(4):
            if nu == mu:
                continue
            for sgn in (-1, 1):
                b2 = list(base)
                if sgn == -1:
                    b2[nu] -= 1
                p0 = tuple(b2)
                p1 = list(p0); p1[mu] += 1; p1 = tuple(p1)
                p2 = list(p1); p2[nu] += 1; p2 = tuple(p2)
                p3 = list(p0); p3[nu] += 1; p3 = tuple(p3)
                pe = tuple(sorted([
                    tuple(sorted((p0, p1))), tuple(sorted((p1, p2))),
                    tuple(sorted((p2, p3))), tuple(sorted((p3, p0))),
                ]))
                plaqs.add(pe)
    plaqs = sorted(plaqs)
    T_int = {e for e in E_B if (e[0] in V_set) and (e[1] in V_set)}
    act0 = [e for e in E_B if e not in T_int]
    aidx0 = {e: i for i, e in enumerate(act0)}
    n0 = len(act0)
    A0 = np.zeros((n0, n0), dtype=int)
    for pe in plaqs:
        in_a = [aidx0[e] for e in pe if e in aidx0]
        assert len(in_a) == 2
        A0[in_a[0], in_a[1]] = 1
        A0[in_a[1], in_a[0]] = 1
    assert np.all(A0.sum(axis=1) == 6)

    ext_pairs = []
    for pe in plaqs:
        in_a = [aidx0[e] for e in pe if e in aidx0]
        out_e = [e for e in pe if e not in E_B_set]
        for _ in out_e:
            best = None
            for leg, src in [(in_a[0], in_a[1]), (in_a[1], in_a[0])]:
                nbrs = [j for j in range(n0) if j != leg and A0[src, j] == 1]
                best_ind = []
                for mask in range(1 << len(nbrs)):
                    sub = [nbrs[i] for i in range(len(nbrs)) if (mask >> i) & 1]
                    if len(sub) <= len(best_ind):
                        continue
                    if all(A0[sub[x], sub[y]] == 0 for x in range(len(sub)) for y in range(x + 1, len(sub))):
                        best_ind = sub
                if best is None or len(best_ind) > len(best[2]):
                    best = (leg, src, best_ind)
            ext_pairs.append(best)
    return len(E_B), n0, A0, ext_pairs


def eval_finite_line_single_star(k: int, b: float, eps_fn, check_bruteforce: bool = False):
    nE, n0, A0, ep = build_finite_line_data(k)
    g = b / 4.0
    eps1 = eps_fn(b)
    G0 = np.linalg.inv(np.eye(n0) - g * A0)
    rs = 1.0 / (1.0 - 6.0 * g)
    tot_1x1 = 0.0
    max_bf_err = 0.0
    for leg, src, ind in ep:
        q = len(ind)
        Eq = exp(q * eps1)
        Eqm1 = exp((q - 1) * eps1)
        Lq = Eqm1 * exp((b ** 2 / 8.0) * Eqm1)
        c = G0[leg, src] / G0[leg, leg]
        u_src = G0[src, src] - c * G0[src, leg]
        sum_uk = sum(G0[j, src] - c * G0[j, leg] for j in ind)
        den = Eq + (1.0 - Eq + q * Lq * g ** 2) * u_src + (Eq - Lq) * g * sum_uk
        val_1x1 = (Eq * g / den) * (1.0 - c) * rs
        tot_1x1 += val_1x1

        if check_bruteforce:
            act = [i for i in range(n0) if i != leg]
            pos = {i: idx for idx, i in enumerate(act)}
            m = len(act)
            M = np.zeros((m, m))
            v = np.zeros(m)
            S_set = {src} | set(ind)
            R_set = set(act) - S_set
            row_a = np.zeros(m)
            for r in R_set:
                if A0[src, r]:
                    row_a[pos[r]] += Eq * g
                for j in ind:
                    if A0[j, r]:
                        row_a[pos[r]] += Lq * g ** 2
            M[pos[src], :] = row_a
            v[pos[src]] = Eq * g
            for j in ind:
                row_j = g * row_a.copy()
                for r in R_set:
                    if A0[j, r]:
                        row_j[pos[r]] += g
                M[pos[j], :] = row_j
                v[pos[j]] = Eq * g ** 2
            for r in R_set:
                for j in act:
                    if A0[r, j]:
                        M[pos[r], pos[j]] = g
            assert float(np.max(np.abs(np.linalg.eigvals(M)))) < 1.0
            sol = np.linalg.solve(np.eye(m) - M, v)
            max_bf_err = max(max_bf_err, abs(float(np.sum(sol)) - val_1x1))
    return tot_1x1 / nE, max_bf_err


def eval_period3_tiling(L: int, b: float, eps_fn, check_bruteforce: bool = False):
    """Exact Period-3 Perfect Disjoint Star Tiling (2 x q=4 + 2 x q=3 stars per 3 slices) on L-slice ring."""
    assert L % 3 == 0
    verts = [(z, s) for z in range(L) for s in (1, -1, 2, -2, 3, -3)]
    vidx = {v: i for i, v in enumerate(verts)}
    n0 = len(verts)
    A0 = np.zeros((n0, n0), dtype=int)
    for z in range(L):
        for s1 in (1, -1, 2, -2, 3, -3):
            i = vidx[(z, s1)]
            for s2 in (1, -1, 2, -2, 3, -3):
                if abs(s1) != abs(s2):
                    A0[i, vidx[(z, s2)]] = 1
            A0[i, vidx[((z + 1) % L, s1)]] = 1
            A0[i, vidx[((z - 1) % L, s1)]] = 1

    stars_base = []
    covered = set()
    for m in range(L // 3):
        z0, z1, z2 = 3 * m, 3 * m + 1, 3 * m + 2
        zm = (z0 - 1) % L
        for c, ind in [
            ((z0, 1), [(zm, 1), (z1, 1), (z0, 2), (z0, -2)]),
            ((z0, -1), [(zm, -1), (z1, -1), (z0, 3), (z0, -3)]),
            ((z1, 2), [(z1, 3), (z1, -3), (z2, 2)]),
            ((z2, -2), [(z2, 3), (z2, -3), (z1, -2)]),
        ]:
            ci = vidx[c]
            ii = [vidx[u] for u in ind]
            for j in ii:
                assert A0[ci, j] == 1
            for x in range(len(ii)):
                for y in range(x + 1, len(ii)):
                    assert A0[ii[x], ii[y]] == 0
            for u in [ci] + ii:
                assert u not in covered
                covered.add(u)
            stars_base.append((ci, ii))
    assert len(covered) == n0

    g = b / 4.0
    eps1 = eps_fn(b)
    G0 = np.linalg.inv(np.eye(n0) - g * A0)
    max_bf_err = 0.0

    def solve_case(leg_v, src_v):
        nonlocal max_bf_err
        leg = vidx[leg_v]
        src = vidx[src_v]
        use_stars = []
        for c_i, ind_i in stars_base:
            assert c_i != leg
            use_stars.append((c_i, [j for j in ind_i if j != leg]))
        centers = [c for c, _ in use_stars]
        supp = [leg] + centers
        ns = len(supp)
        Mat = np.zeros((ns, ns))
        rhs = np.zeros(ns)
        Mat[0, :] = G0[leg, supp]
        for idx_s, (c_i, ind_i) in enumerate(use_stars):
            q = len(ind_i)
            Eq = exp(q * eps1)
            Eqm1 = exp((q - 1) * eps1)
            Lq = Eqm1 * exp((b ** 2 / 8.0) * Eqm1)
            row = np.zeros(ns)
            row[idx_s + 1] += Eq
            row += (1.0 - Eq + q * Lq * g ** 2) * G0[c_i, supp]
            if q > 0:
                row += (Eq - Lq) * g * np.sum(G0[ind_i, :][:, supp], axis=0)
            Mat[idx_s + 1, :] = row
            if c_i == src:
                rhs[idx_s + 1] = Eq * g
        y_supp = np.linalg.solve(Mat, rhs)
        x_all = G0[:, supp] @ y_supp
        assert float(np.min(x_all)) >= -1e-12
        val = float(np.sum(y_supp)) / (1.0 - 6.0 * g)

        if check_bruteforce:
            act = [i for i in range(n0) if i != leg]
            pos = {i: idx for idx, i in enumerate(act)}
            m_act = len(act)
            M = np.zeros((m_act, m_act))
            v = np.zeros(m_act)
            for c_i, ind_i in use_stars:
                q = len(ind_i)
                Eq = exp(q * eps1)
                Eqm1 = exp((q - 1) * eps1)
                Lq = Eqm1 * exp((b ** 2 / 8.0) * Eqm1)
                S_set = {c_i} | set(ind_i)
                R_set = set(act) - S_set
                row_c = np.zeros(m_act)
                for r in R_set:
                    if A0[c_i, r]:
                        row_c[pos[r]] += Eq * g
                    for j in ind_i:
                        if A0[j, r]:
                            row_c[pos[r]] += Lq * g ** 2
                M[pos[c_i], :] = row_c
                if c_i == src:
                    v[pos[c_i]] = Eq * g
                for j in ind_i:
                    row_j = g * row_c.copy()
                    for r in R_set:
                        if A0[j, r]:
                            row_j[pos[r]] += g
                    M[pos[j], :] = row_j
                    if c_i == src:
                        v[pos[j]] = Eq * g ** 2
            assert float(np.max(np.abs(np.linalg.eigvals(M)))) < 1.0
            sol = np.linalg.solve(np.eye(m_act) - M, v)
            max_bf_err = max(max_bf_err, abs(float(np.sum(sol)) - val))
        return val

    sP = solve_case((0, 3), (0, 1))
    sZ = solve_case((1, 1), (0, 1))
    return (24.0 * sP + 6.0 * sZ) / 7.0, max_bf_err


def verify_part1b_single_star_and_tiling():
    # Exact brute-force vs 1x1 verification on finite k = 1, 2, 3:
    bf_checks = {}
    for k in (1, 2, 3):
        val, err = eval_finite_line_single_star(k, 0.40, eps1_rat6, check_bruteforce=True)
        assert err < 1e-12
        bf_checks[f"k={k}"] = {"alpha_at_0p40": round(val, 10), "max_bruteforce_err": err}

    # Exact brute-force vs reduced verification for Period-3 Tiling on L = 6 ring:
    val_p3_6, err_p3_6 = eval_period3_tiling(6, 0.41, eps1_rat6, check_bruteforce=True)
    assert err_p3_6 < 1e-12

    # Exact k = inf thresholds:
    b_w9 = brentq(lambda b: alpha_inf_single_star(b, eps1_rat6)[1] - 1.0, 0.35, 0.45)
    b_star_rat6 = brentq(lambda b: alpha_inf_single_star(b, eps1_rat6)[0] - 1.0, 0.35, 0.45)
    b_star_log6 = brentq(lambda b: alpha_inf_single_star(b, eps1_log6)[0] - 1.0, 0.35, 0.45)
    b_star_true = brentq(lambda b: alpha_inf_single_star(b, eps1_true_bessel)[0] - 1.0, 0.35, 0.45)
    b_tiling_rat6 = brentq(lambda b: eval_period3_tiling(30, b, eps1_rat6)[0] - 1.0, 0.35, 0.45)
    b_tiling_true = brentq(lambda b: eval_period3_tiling(30, b, eps1_true_bessel)[0] - 1.0, 0.35, 0.45)

    # Verify breaking the Haar Wall 0.41665632 and Simple FP 0.3978!
    haar_wall = 0.41665632
    assert b_star_rat6 > haar_wall
    assert b_tiling_rat6 > b_star_rat6

    # Finite-k convergence table (k = 1, 2, 5, 10, 20, 40, 80) for Single-Star with 3-line rational c=6:
    conv_table = []
    for k in (1, 2, 5, 10, 20, 40, 80):
        nE, n0, A0, ep = build_finite_line_data(k)
        def alpha_k(bv):
            g = bv / 4.0; eps1 = eps1_rat6(bv)
            G0 = np.linalg.inv(np.eye(n0) - g * A0)
            rs = 1.0 / (1.0 - 6.0 * g)
            tot = 0.0
            for leg, src, ind in ep:
                q = len(ind)
                Eq = exp(q * eps1); Eqm1 = exp((q - 1) * eps1)
                Lq = Eqm1 * exp((bv ** 2 / 8.0) * Eqm1)
                c = G0[leg, src] / G0[leg, leg]
                u_src = G0[src, src] - c * G0[src, leg]
                sum_uk = sum(G0[j, src] - c * G0[j, leg] for j in ind)
                den = Eq + (1.0 - Eq + q * Lq * g ** 2) * u_src + (Eq - Lq) * g * sum_uk
                tot += (Eq * g / den) * (1.0 - c) * rs
            return tot / nE
        bc = brentq(lambda b: alpha_k(b) - 1.0, 0.30, 0.44)
        conv_table.append({
            "k": k,
            "E_B": nE,
            "b_crit_single_star_rat6": round(bc, 8),
            "alpha_at_0p4137": round(alpha_k(0.4137), 6),
            "alpha_at_0p4167": round(alpha_k(0.4167), 6),
        })

    # Explicit 4D OS mass gap lower bounds past Wave 9 (at b = 0.3978, 0.4137, 0.4167, 0.4170):
    # Using finite k = 80 (or k = 200 for b = 0.4170) with Agent 5's sharp log(1/alpha_0)/(k + 0.5) bound:
    gap_past_w9 = []
    for b_val, k_use in [(0.3978, 10), (0.4137, 40), (0.4167, 80), (0.4170, 120)]:
        a_val, _ = eval_finite_line_single_star(k_use, b_val, eps1_rat6, check_bruteforce=False)
        assert a_val < 1.0
        eta = log(1.0 / a_val) / (k_use + 0.5)
        gap_past_w9.append({
            "b": b_val,
            "k": k_use,
            "alpha_0": round(a_val, 8),
            "gamma_OS_lower": round(eta, 8),
        })

    # KT-1 control: EXACT 4D U(1) (S^1 = B^2 boundary: c_ch^{U(1)} = 1/2, Var_{S^1} <= 1/2 => b^2/4, Z_{S^1}(r) = I_0(r))!
    def eps1_u1_exact(beta):
        def logI0(r): return 0.0 if r < 1e-12 else float(np.log(iv(0, r)))
        def neg_d(u):
            p = logI0(beta * sqrt(26.0 + 10.0 * u))
            lin = 0.5 * (1.0 + u) * logI0(6.0 * beta) + 0.5 * (1.0 - u) * logI0(4.0 * beta)
            return -(p - lin)
        res = minimize_scalar(neg_d, bounds=(-1.0, 1.0), method="bounded")
        return float(-res.fun)

    def alpha_inf_single_star_u1(beta):
        g = 0.5 * beta  # exact S^1 chordal Steklov constant c_ch^{U(1)} = 1/2
        e1 = eps1_u1_exact(beta)
        g_same0 = G0_inf(g, 0, "same"); g_perp0 = G0_inf(g, 0, "perp")
        g_same1 = G0_inf(g, 1, "same"); g_perp1 = G0_inf(g, 1, "perp"); g_same2 = G0_inf(g, 2, "same")
        rs = 1.0 / (1.0 - 6.0 * g)
        cP = g_perp0 / g_same0; u_src_P = g_same0 - cP * g_perp0
        sum_uk_P = 2.0 * (1.0 - cP) * g_perp0 + 2.0 * (g_same1 - cP * g_perp1)
        E4 = exp(4.0 * e1); E3 = exp(3.0 * e1); L4 = E3 * exp((beta ** 2 / 4.0) * E3)
        gamma_P = E4 / (E4 + (1.0 - E4 + 4.0 * L4 * g ** 2) * u_src_P + (E4 - L4) * g * sum_uk_P)
        cZ = g_same1 / g_same0; u_src_Z = g_same0 - cZ * g_same1
        sum_uk_Z = 2.0 * (g_perp0 - cZ * g_perp1) + (g_same1 - cZ * g_same2)
        E2 = exp(2.0 * e1); L3 = E2 * exp((beta ** 2 / 4.0) * E2)
        gamma_Z = E3 / (E3 + (1.0 - E3 + 3.0 * L3 * g ** 2) * u_src_Z + (E3 - L3) * g * sum_uk_Z)
        return (g / 7.0) * (24.0 * gamma_P * (1.0 - cP) * rs + 6.0 * gamma_Z * (1.0 - cZ) * rs)

    b_u1_single_link = b_w9 / 2.0  # exact Wave 9 S^1 chordal bound = 0.20683741
    b_u1_control = brentq(lambda b: alpha_inf_single_star_u1(b) - 1.0, 0.15, 0.30)
    assert b_u1_control < 0.25  # deeply inside confined phase (<< beta_c^{U(1)} = 1.011)!

    _, _, gP, gZ = alpha_inf_single_star(b_star_rat6, eps1_rat6)
    return {
        "bruteforce_checks_1x1": bf_checks,
        "period3_tiling_L6_bruteforce_err": err_p3_6,
        "thresholds": {
            "simple_FP_4D": 0.3978,
            "wave9_single_link_B_inf": round(b_w9, 8),
            "haar_wall_single_link": haar_wall,
            "wave10_single_star_3line_rat6_UNCOND": round(b_star_rat6, 8),
            "wave10_single_star_log6_UNCOND": round(b_star_log6, 8),
            "wave10_single_star_exact_bessel": round(b_star_true, 8),
            "wave10_period3_tiling_3line_rat6_UNCOND": round(b_tiling_rat6, 8),
            "wave10_period3_tiling_exact_bessel": round(b_tiling_true, 8),
            "KT1_U1_control_single_link_beta_crit": round(b_u1_single_link, 6),
            "KT1_U1_control_single_star_beta_crit": round(b_u1_control, 6),
        },
        "backtracking_factors_at_b_crit": {"gamma_P_q4": round(gP, 6), "gamma_Z_q3": round(gZ, 6)},
        "finite_k_convergence": conv_table,
        "explicit_os_mass_gap_past_wave9": gap_past_w9,
    }


# =============================================================================
# PART 1C: THEOREM W10-1D (GLOBAL ZERO-STAPLE OBSTRUCTION + THERMAL AVERAGING)
# =============================================================================

def su2_mul(A, B):
    a0, a1, a2, a3 = A[..., 0], A[..., 1], A[..., 2], A[..., 3]
    b0, b1, b2, b3 = B[..., 0], B[..., 1], B[..., 2], B[..., 3]
    return np.stack([
        a0 * b0 - a1 * b1 - a2 * b2 - a3 * b3,
        a0 * b1 + a1 * b0 - a2 * b3 + a3 * b2,
        a0 * b2 + a2 * b0 - a3 * b1 + a1 * b3,
        a0 * b3 + a3 * b0 - a1 * b2 + a2 * b1,
    ], axis=-1)


def su2_dag(A):
    B = A.copy()
    B[..., 1:] *= -1.0
    return B


def staple_sum_4d(U, mu):
    H = np.zeros_like(U[mu])
    for nu in range(4):
        if nu == mu:
            continue
        U_mu_pnu = np.roll(U[mu], -1, axis=nu)
        U_nu_pmu = np.roll(U[nu], -1, axis=mu)
        S_fwd = su2_mul(su2_mul(U[nu], U_mu_pnu), su2_dag(U_nu_pmu))
        U_nu_mnu = np.roll(U[nu], +1, axis=nu)
        U_mu_mnu = np.roll(U[mu], +1, axis=nu)
        U_nu_pmu_mnu = np.roll(U_nu_pmu, +1, axis=nu)
        S_bwd = su2_mul(su2_mul(su2_dag(U_nu_mnu), U_mu_mnu), U_nu_pmu_mnu)
        H += S_fwd + S_bwd
    return H


def sample_vmf_s3(rng, H, b):
    normH = np.linalg.norm(H, axis=-1, keepdims=True)
    kappa = b * normH[..., 0]
    shape = kappa.shape
    kap = kappa.ravel()
    n = kap.size
    a0 = np.empty(n)
    done = np.zeros(n, dtype=bool)
    small = kap < 1e-8
    if np.any(small):
        g4 = rng.normal(size=(int(np.sum(small)), 4))
        g4 /= np.linalg.norm(g4, axis=-1, keepdims=True)
        a0[small] = g4[:, 0]
        done[small] = True
    while not np.all(done):
        idx = np.where(~done)[0]
        k = kap[idx]
        r1 = rng.uniform(1e-12, 1.0, size=len(idx))
        r2 = rng.uniform(1e-12, 1.0, size=len(idx))
        r3 = rng.uniform(0.0, 2.0 * np.pi, size=len(idx))
        r4 = rng.uniform(0.0, 1.0, size=len(idx))
        lam2 = -(np.log(r1) + np.cos(r3) ** 2 * np.log(r2)) / (2.0 * k)
        acc = (r4 ** 2 <= 1.0 - lam2) & (lam2 <= 1.0)
        a0[idx[acc]] = 1.0 - 2.0 * lam2[acc]
        done[idx[acc]] = True
    a0 = a0.reshape(shape)
    v3 = rng.normal(size=shape + (3,))
    v3 /= np.linalg.norm(v3, axis=-1, keepdims=True)
    s = np.sqrt(np.maximum(0.0, 1.0 - a0 ** 2))
    U_loc = np.concatenate([a0[..., None], s[..., None] * v3], axis=-1)
    Hhat = np.where(normH > 1e-12, H / np.maximum(normH, 1e-12), np.array([1.0, 0.0, 0.0, 0.0]))
    return su2_mul(U_loc, Hhat)


def verify_part1c_zero_staple_and_thermal_avg():
    # 1. Verify explicit global zero-staple Z_2 configuration U* on 4^4 and 8^4 tori!
    zero_staple_checks = {}
    for L in (4, 8):
        U = np.zeros((4, L, L, L, L, 4))
        xs = np.indices((L, L, L, L))
        for nu in range(4):
            exp_sum = np.zeros((L, L, L, L), dtype=int)
            for mu in range(nu):
                exp_sum += (xs[mu] * (xs[mu] - 1)) // 2 + xs[mu] * xs[nu]
            U[nu, ..., 0] = np.where(exp_sum % 2 == 0, 1.0, -1.0)
        max_H = max(float(np.max(np.linalg.norm(staple_sum_4d(U, mu), axis=-1))) for mu in range(4))
        assert max_H == 0.0
        # Also verify exact plaquette field W_{mu,nu}(x) = (-1)^{x_mu + x_nu}:
        max_Wp_err = 0.0
        for mu in range(4):
            for nu in range(mu + 1, 4):
                Wp = (
                    U[mu, ..., 0]
                    * np.roll(U[nu, ..., 0], -1, axis=mu)
                    * np.roll(U[mu, ..., 0], -1, axis=nu)
                    * U[nu, ..., 0]
                )
                target = np.where((xs[mu] + xs[nu]) % 2 == 0, 1.0, -1.0)
                max_Wp_err = max(max_Wp_err, float(np.max(np.abs(Wp - target))))
        assert max_Wp_err == 0.0
        zero_staple_checks[f"{L}^4"] = {"max_staple_norm": max_H, "max_plaq_err": max_Wp_err}

    # 2. Thermalized 4D SU(2) 4^4 measurement of E[|H|] and E[g_1(b|H|)/(b|H|)] across b in [0.40, 0.50]:
    rng = np.random.default_rng(2026)
    L = 4
    coords = np.indices((L, L, L, L))
    parity = (coords[0] + coords[1] + coords[2] + coords[3]) % 2
    g_inf = 0.10341870  # exact Wave 9 B_inf^line critical g = 0.41367481 / 4
    thermal_rows = []
    for b in (0.40, 0.42, 0.4335, 0.45, 0.50):
        U = np.zeros((4, L, L, L, L, 4)); U[..., 0] = 1.0
        def sweep():
            for mu in range(4):
                for p in (0, 1):
                    H = staple_sum_4d(U, mu)
                    mask = (parity == p)
                    U[mu][mask] = sample_vmf_s3(rng, H[mask], b)
        for _ in range(25):
            sweep()
        norms = []
        for _ in range(40):
            sweep()
            for mu in range(4):
                norms.append(np.linalg.norm(staple_sum_4d(U, mu), axis=-1).ravel())
        all_H = np.concatenate(norms)
        r_arr = b * all_H
        g_eff = np.where(r_arr < 1e-8, 0.25, iv(2, r_arr) / (iv(1, r_arr) * np.maximum(r_arr, 1e-12)))
        e_H = float(np.mean(all_H))
        e_geff = float(np.mean(g_eff))
        thermal_rows.append({
            "b": b,
            "mean_staple_norm": round(e_H, 5),
            "mean_g1_over_r": round(e_geff, 6),
            "b_times_mean_g1_over_r": round(b * e_geff, 6),
            "below_g_inf": bool(b * e_geff < g_inf),
        })

    # 3. Block surface-to-volume taxonomy (B_1, B_inf^line, B_sq, B_Q3, B_Q4):
    def block_geom(V_set):
        E_B = sorted({
            tuple(sorted((v, tuple(v[d] + (s if d == mu else 0) for d in range(4)))))
            for v in V_set for mu in range(4) for s in (-1, 1)
        })
        E_set = set(E_B)
        ext = {}
        plaqs = set()
        for v, w in E_B:
            mu = [d for d in range(4) if v[d] != w[d]][0]
            base = v if v[mu] < w[mu] else w
            for nu in range(4):
                if nu == mu: continue
                for sgn in (-1, 1):
                    b2 = list(base)
                    if sgn == -1: b2[nu] -= 1
                    p0 = tuple(b2); p1 = list(p0); p1[mu] += 1; p1 = tuple(p1)
                    p2 = list(p1); p2[nu] += 1; p2 = tuple(p2); p3 = list(p0); p3[nu] += 1; p3 = tuple(p3)
                    pe = tuple(sorted([tuple(sorted((p0, p1))), tuple(sorted((p1, p2))),
                                       tuple(sorted((p2, p3))), tuple(sorted((p3, p0)))]))
                    plaqs.add(pe)
        for pe in plaqs:
            out_e = [e for e in pe if e not in E_set]
            for oe in out_e:
                ext[oe] = ext.get(oe, 0) + 1
        return {
            "V_int": len(V_set),
            "E_B": len(E_B),
            "dE_B": len(ext),
            "max_ext_mult": max(ext.values()),
            "ratio_dE_over_E": round(len(ext) / len(E_B), 4),
        }

    taxonomy = {
        "B_1_star": block_geom({(0, 0, 0, 0)}),
        "B_inf_line_per_site": {"V_int": 1, "E_B": 7, "dE_B": 30, "max_ext_mult": 1, "ratio_dE_over_E": round(30.0 / 7.0, 4)},
        "B_sq_plaq": block_geom({(a, b, 0, 0) for a in (0, 1) for b in (0, 1)}),
        "B_Q3_cube": block_geom({(a, b, c, 0) for a in (0, 1) for b in (0, 1) for c in (0, 1)}),
        "B_Q4_hcube": block_geom({(a, b, c, d) for a in (0, 1) for b in (0, 1) for c in (0, 1) for d in (0, 1)}),
    }

    return {
        "global_zero_staple_counterexample": zero_staple_checks,
        "thermal_averaged_contraction_4D_SU2": thermal_rows,
        "block_surface_to_volume_taxonomy": taxonomy,
    }


# =============================================================================
# PART 2A: THEOREM W10-2A (NON-ABELIAN (HD-BULK) ON FINITE UV SLABS)
# =============================================================================

def verify_part2a_nonabelian_hd_bulk():
    # 1. Exact Discrete Hardy inequality sum_{r=0}^{R-1} (w_{r+1}-w_r)^2 >= (1/4) sum_{r=1}^R w_r^2 / r^2:
    hardy_rows = []
    for R in (1, 2, 3, 5, 10, 50):
        D = np.zeros((R, R))
        for i in range(R):
            D[i, i] = 2.0 if i < R - 1 else 1.0
            if i > 0: D[i, i - 1] = -1.0
            if i < R - 1: D[i, i + 1] = -1.0
        r_arr = np.arange(1, R + 1, dtype=float)
        c_hardy = float(np.min(np.linalg.eigvalsh(np.diag(r_arr) @ D @ np.diag(r_arr))))
        lam1 = float(np.min(np.linalg.eigvalsh(D)))
        lam1_ex = 4.0 * sin(pi / (2.0 * (2 * R + 1))) ** 2
        assert c_hardy >= 0.25 - 1e-12
        assert abs(lam1 - lam1_ex) < 1e-13
        hardy_rows.append({"R": R, "exact_hardy_const": round(c_hardy, 6), "lam1_DirNeu": round(lam1, 6)})

    # 2. Exact right-invariant 2-link temporal plaquette Hessian & 4-link spatial plaquette Zeeman bound!
    def su2_exp(v):
        th = np.linalg.norm(v)
        if th < 1e-12:
            return np.array([1.0, v[0], v[1], v[2]])
        return np.concatenate([[np.cos(th)], np.sin(th) * v / th])

    rng = np.random.default_rng(77)
    max_2link_fd_err = 0.0
    max_4link_fd_err = 0.0
    for _ in range(10):
        Vr = rng.normal(size=4); Vr /= np.linalg.norm(Vr)
        Vrp = rng.normal(size=4); Vrp /= np.linalg.norm(Vrp)
        wr = rng.normal(size=3); wrp = rng.normal(size=3)
        def f2(t):
            return 1.0 - su2_mul(su2_mul(Vr, su2_exp(t * wr)), su2_dag(su2_mul(Vrp, su2_exp(t * wrp))))[0]
        eps = 1e-5
        h_fd = (f2(eps) - 2.0 * f2(0.0) + f2(-eps)) / (eps ** 2)
        Up = su2_mul(su2_dag(Vrp), Vr)
        h_ex = Up[0] * np.dot(wr - wrp, wr - wrp) + 2.0 * np.dot(Up[1:], np.cross(wr, wrp))
        max_2link_fd_err = max(max_2link_fd_err, abs(h_fd - h_ex))

        # Verify 2-link quadratic lower bound for delta = 1/4 whenever Up[0] > 0:
        if Up[0] > 0.1:
            sin_a = float(np.linalg.norm(Up[1:]))
            cos_a = float(Up[0])
            lb = 0.75 * cos_a * np.dot(wr - wrp, wr - wrp) - (sin_a ** 2 / (0.5 * cos_a)) * (np.dot(wr, wr) + np.dot(wrp, wrp))
            assert h_ex >= lb - 1e-12

        # 4-link plaquette exact Hessian FD check:
        alpha = float(rng.uniform(0.05, 0.5))
        n_hat = rng.normal(size=3); n_hat /= np.linalg.norm(n_hat)
        Up0 = np.concatenate([[cos(alpha)], sin(alpha) * n_hat])
        zs = [rng.normal(size=3) for _ in range(4)]
        def f4(t):
            P = Up0.copy()
            for z in reversed(zs):
                P = su2_mul(su2_exp(t * z), P)
            return 1.0 - P[0]
        h4_fd = (f4(eps) - 2.0 * f4(0.0) + f4(-eps)) / (eps ** 2)
        S = sum(zs)
        C = sum(np.cross(zs[j], zs[k]) for j in range(4) for k in range(j + 1, 4))
        h4_ex = cos(alpha) * np.dot(S, S) - 2.0 * sin(alpha) * np.dot(n_hat, C)
        max_4link_fd_err = max(max_4link_fd_err, abs(h4_fd - h4_ex))
        # Verify spatial Zeeman lower bound -(sin a + 5 sin^2 a / (4 cos a)) sum |z_j|^2:
        lam_z = sin(alpha) + 5.0 * (sin(alpha) ** 2) / (4.0 * cos(alpha))
        assert h4_ex >= -lam_z * sum(np.dot(z, z) for z in zs) - 1e-12

    assert max_2link_fd_err < 1e-5
    assert max_4link_fd_err < 1e-5

    # 3. Verify exact 4D SU(2) Savvidy/Zeeman R-cutoff table at b_eff = 216 (b_RG) and b_eff = 1000:
    # Condition for bracket >= 0 (with delta = 1/4):
    #   b_eff * mu_Z(alpha, 1/4) <= 2 + 2 * b_eff * (3/4) * cos(alpha) * sin^2(pi / (2(2R+1)))
    # where mu_Z(alpha, 1/4) = 4*(sin a + 5 sin^2 a / (4 cos a)) + 4 * sin^2 a / cos a (4 spatial plaquettes + 2 temporal plaquettes per spatial link!).
    # Wait: check factor on temporal plaquettes! Each bulk spatial link belongs to 2 temporal plaquettes,
    # each contributing -(sin^2 a / (2 delta cos a)) * |w_r|^2 = -(2 sin^2 a / cos a) * |w_r|^2 => sum over 2 temporal plaquettes = -(4 sin^2 a / cos a) |w_r|^2!
    def mu_Z(alpha, delta=0.25):
        return 4.0 * (sin(alpha) + 5.0 * sin(alpha) ** 2 / (4.0 * cos(alpha))) + (sin(alpha) ** 2) / (delta * cos(alpha))

    slab_table = []
    for b_eff, alpha in [(216.0, 0.002), (216.0, 0.02), (216.0, 0.05), (1000.0, 0.01), (1000.0, 0.03)]:
        mz = mu_Z(alpha, 0.25)
        shielded_all_R = bool(b_eff * mz <= 2.0)
        if shielded_all_R:
            R_max = "ALL R >= 1 (Ricci-shielded!)"
        else:
            # Find max integer R >= 1 with bracket >= 0:
            R_best = 0
            for R_t in range(1, 500):
                rhs = 2.0 + 1.5 * b_eff * cos(alpha) * sin(pi / (2.0 * (2 * R_t + 1))) ** 2
                if b_eff * mz <= rhs:
                    R_best = R_t
                else:
                    break
            R_max = R_best
        slab_table.append({
            "b_eff": b_eff,
            "alpha_max": alpha,
            "b_eff_mu_Z": round(b_eff * mz, 4),
            "R_max_uncond": R_max,
            "C_NA_hardy_const": round(8.0 / (0.75 * cos(alpha)), 4),
        })

    # 4. FULL OPEN-SLAB MATRIX PSD VERIFICATION of Theorem W10-2A on random non-abelian SU(2) open slab
    #    (half-slab r = 1..R with R = 2, spatial torus 2^3 => 2 * 8 * 3 = 48 bulk spatial links => 144x144 exact Hessian!):
    R_test, Ls = 2, 2
    # Index bulk links (r, x, y, z, i) for r in {1, 2}, x,y,z in {0,1}, i in {0,1,2} (spatial dirs 1,2,3):
    n_blk = R_test * (Ls ** 3) * 3
    def blk_idx(r_val, x, y, z, i):
        return ((((r_val - 1) * Ls + (x % Ls)) * Ls + (y % Ls)) * Ls + (z % Ls)) * 3 + i

    # Generate small-field non-abelian background V_r = exp(i * amp * g_{r,x,i} . sigma) with V_0 = I (pinned)
    full_slab_checks = []
    for label, b_eff_t, amp_t in [("Regime1_Ricci_shielded", 216.0, 0.0004), ("Regime2_Balaban_R2", 216.0, 0.004)]:
        V_arr = np.zeros((R_test + 1, Ls, Ls, Ls, 3, 4))
        V_arr[..., 0] = 1.0
        for r_v in range(1, R_test + 1):
            for x in range(Ls):
                for y in range(Ls):
                    for z in range(Ls):
                        for i in range(3):
                            V_arr[r_v, x, y, z, i] = su2_exp(rng.normal(size=3) * amp_t)
        # Measure max plaquette angle alpha_max across ALL temporal (2-link) and spatial (4-link) plaquettes:
        alphas = []
        # Temporal plaquettes (r-1, r) for r = 1..R_test:
        for r_v in range(1, R_test + 1):
            for x in range(Ls):
                for y in range(Ls):
                    for z in range(Ls):
                        for i in range(3):
                            Up = su2_mul(su2_dag(V_arr[r_v, x, y, z, i]), V_arr[r_v - 1, x, y, z, i])
                            alphas.append(float(np.arccos(np.clip(Up[0], -1.0, 1.0))))
        # Spatial plaquettes at r = 1..R_test:
        for r_v in range(1, R_test + 1):
            for x in range(Ls):
                for y in range(Ls):
                    for z in range(Ls):
                        for i, j in ((0, 1), (0, 2), (1, 2)):
                            c0 = [x, y, z]
                            c1 = list(c0); c1[i] = (c1[i] + 1) % Ls
                            c2 = list(c0); c2[j] = (c2[j] + 1) % Ls
                            U1 = V_arr[r_v, c0[0], c0[1], c0[2], i]
                            U2 = V_arr[r_v, c1[0], c1[1], c1[2], j]
                            U3 = V_arr[r_v, c2[0], c2[1], c2[2], i]
                            U4 = V_arr[r_v, c0[0], c0[1], c0[2], j]
                            Up = su2_mul(su2_mul(U1, U2), su2_mul(su2_dag(U3), su2_dag(U4)))
                            alphas.append(float(np.arccos(np.clip(Up[0], -1.0, 1.0))))
        a_max = max(alphas)
        # Assemble exact 144x144 right-invariant Hessian H_W of S_W^bulk(V) analytically (and spot-check!):
        H_W = np.zeros((3 * n_blk, 3 * n_blk))
        def skew(v):
            return np.array([[0.0, -v[2], v[1]], [v[2], 0.0, -v[0]], [-v[1], v[0], 0.0]])
        # Add 2-link temporal plaquettes: Hess = cos_a |w_{r-1} - w_r|^2 + 2 sin_n . (w_{r-1} x w_r)
        # Note w_{r-1} x w_r . sin_n = w_{r-1}^T (-skew(sin_n)) w_r  (check: a . (b x c) = b . (c x a) = b^T skew(c) a => sin_n.(a x b) = a^T (-skew(sin_n)) b? Check: (b x c)_i = eps_ijk b_j c_k; a.(b x c) = b^T (-skew(a)) c! Check a=(0,0,1), b=(1,0,0), c=(0,1,0): a.(b x c)=1; -skew(a) = [[0,1,0],[-1,0,0],[0,0,0]], b^T(-skew(a))c = +1! YES!)
        for r_v in range(1, R_test + 1):
            for x in range(Ls):
                for y in range(Ls):
                    for z in range(Ls):
                        for i in range(3):
                            Up = su2_mul(su2_dag(V_arr[r_v, x, y, z, i]), V_arr[r_v - 1, x, y, z, i])
                            ca = float(Up[0]); sn = Up[1:]
                            idx_r = blk_idx(r_v, x, y, z, i)
                            sl_r = slice(3 * idx_r, 3 * idx_r + 3)
                            H_W[sl_r, sl_r] += ca * np.eye(3)
                            if r_v > 1:
                                idx_rm = blk_idx(r_v - 1, x, y, z, i)
                                sl_rm = slice(3 * idx_rm, 3 * idx_rm + 3)
                                H_W[sl_rm, sl_rm] += ca * np.eye(3)
                                off = -ca * np.eye(3) - skew(sn)  # note 2 * w_rm^T (-skew(sn)) w_r => symmetric matrix has -skew(sn) in (rm, r) and +skew(sn) in (r, rm)!
                                H_W[sl_rm, sl_r] += off
                                H_W[sl_r, sl_rm] += off.T
        # Add 4-link spatial plaquettes using exact transport to basepoint!
        def su2_ad_mat(q):
            # 3x3 SO(3) matrix R such that q (i v.s) q^dag = i (R v).s
            R = np.zeros((3, 3))
            for k in range(3):
                e = np.zeros(4); e[k + 1] = 1.0
                R[:, k] = su2_mul(su2_mul(q, e), su2_dag(q))[1:]
            return R
        for r_v in range(1, R_test + 1):
            for x in range(Ls):
                for y in range(Ls):
                    for z in range(Ls):
                        for i, j in ((0, 1), (0, 2), (1, 2)):
                            c0 = [x, y, z]
                            c1 = list(c0); c1[i] = (c1[i] + 1) % Ls
                            c2 = list(c0); c2[j] = (c2[j] + 1) % Ls
                            U1 = V_arr[r_v, c0[0], c0[1], c0[2], i]
                            U2 = V_arr[r_v, c1[0], c1[1], c1[2], j]
                            U3 = V_arr[r_v, c2[0], c2[1], c2[2], i]
                            U4 = V_arr[r_v, c0[0], c0[1], c0[2], j]
                            # In right-invariant coords U_a(t) = U_a exp(i t w_a.s):
                            # P(t) = U1 e^{iw1} U2 e^{iw2} e^{-iw3} U3^dag e^{-iw4} U4^dag
                            # Move all exp to the left of Up = U1 U2 U3^dag U4^dag:
                            # z1 = Ad_{U1} w1, z2 = Ad_{U1 U2} w2, z3 = -Ad_{U1 U2} w3, z4 = -Ad_{U1 U2 U3^dag} w4!
                            Q1 = U1
                            Q12 = su2_mul(U1, U2)
                            Q123 = su2_mul(Q12, su2_dag(U3))
                            Up = su2_mul(Q123, su2_dag(U4))
                            ca = float(Up[0]); sn = Up[1:]
                            Rs = [su2_ad_mat(Q1), su2_ad_mat(Q12), -su2_ad_mat(Q12), -su2_ad_mat(Q123)]
                            idxs = [
                                blk_idx(r_v, c0[0], c0[1], c0[2], i),
                                blk_idx(r_v, c1[0], c1[1], c1[2], j),
                                blk_idx(r_v, c2[0], c2[1], c2[2], i),
                                blk_idx(r_v, c0[0], c0[1], c0[2], j),
                            ]
                            # Hess = ca |sum z_a|^2 - 2 sn . sum_{a<b} (z_a x z_b)
                            # Note -2 sn.(z_a x z_b) = 2 z_a^T skew(sn) z_b => +skew(sn) in (a,b) and -skew(sn) in (b,a)!
                            for a in range(4):
                                sl_a = slice(3 * idxs[a], 3 * idxs[a] + 3)
                                for b_i in range(4):
                                    sl_b = slice(3 * idxs[b_i], 3 * idxs[b_i] + 3)
                                    blk = ca * (Rs[a].T @ Rs[b_i])
                                    if a < b_i:
                                        blk += Rs[a].T @ skew(sn) @ Rs[b_i]
                                    elif a > b_i:
                                        blk -= Rs[a].T @ skew(sn) @ Rs[b_i]
                                    H_W[sl_a, sl_b] += blk
        # Verify H_W is symmetric and check full Bakry-Emery vs Hardy lower bound!
        assert float(np.max(np.abs(H_W - H_W.T))) < 1e-13
        BE = 2.0 * np.eye(3 * n_blk) + b_eff_t * H_W
        hardy_diag = np.zeros(3 * n_blk)
        for r_v in range(1, R_test + 1):
            for x in range(Ls):
                for y in range(Ls):
                    for z in range(Ls):
                        for i in range(3):
                            ii = blk_idx(r_v, x, y, z, i)
                            hardy_diag[3 * ii:3 * ii + 3] = b_eff_t * (3.0 * cos(a_max) / 32.0) / (r_v ** 2)
        min_margin = float(np.min(np.linalg.eigvalsh(BE - np.diag(hardy_diag))))
        assert min_margin > 0.0
        full_slab_checks.append({
            "regime": label,
            "b_eff": b_eff_t,
            "alpha_max": round(a_max, 6),
            "min_eig_BE_minus_Hardy": round(min_margin, 4),
            "PSD_passed": True,
        })

    return {
        "discrete_hardy_check": hardy_rows,
        "max_2link_right_inv_hess_fd_err": float(max_2link_fd_err),
        "max_4link_spatial_hess_fd_err": float(max_4link_fd_err),
        "nonabelian_slab_R_cutoff_table": slab_table,
        "full_open_slab_144x144_PSD_checks": full_slab_checks,
    }


# =============================================================================
# PART 2B: DIAGNOSTIC W10-2B (THERMALIZED 4D SU(2) vs 4D U(1) SOFT-HARDY ON 12x4^3)
# =============================================================================

def analyze_soft_hardy_timeseries(F_fine, V_coarse):
    """
    Given samples F_fine (shape N,) and coarse slices V_coarse (shape N, R_c=6) on Z/6Z:
    Compute the Gaussian-linear Schur decomposition of Var(F | V_0) into:
      Term 1 (fine fiber):  Var(F | V_0, ..., V_5)
      Term 2 (coarse bulk): Var(E[F | V_0..V_5] | V_0)
      Exact:                Var(F | V_0) = Term 1 + Term 2
    and the bulk Hardy/Unweighted variance ratio sum_r Var(V_r|V_0)/d(r)^2 / sum_r Var(V_r|V_0).
    """
    N, Rc = V_coarse.shape
    X = np.column_stack([F_fine, V_coarse])
    Xc = X - np.mean(X, axis=0, keepdims=True)
    Cov = (Xc.T @ Xc) / (N - 1)
    # Index 0 = F, indices 1..Rc = V_0..V_{Rc-1}
    var_F = float(Cov[0, 0])
    cov_F_V0 = float(Cov[0, 1])
    var_V0 = max(float(Cov[1, 1]), 1e-12)
    var_F_given_V0 = max(var_F - cov_F_V0 ** 2 / var_V0, 1e-12)

    Cov_VV = Cov[1:, 1:] + 1e-10 * np.eye(Rc)
    cov_F_V = Cov[0, 1:]
    beta = np.linalg.solve(Cov_VV, cov_F_V)
    var_F_given_allV = max(var_F - float(cov_F_V @ beta), 0.0)
    term2 = max(var_F_given_V0 - var_F_given_allV, 0.0)

    # Bulk covariance of V_1..V_5 given V_0:
    C_bulk = Cov[2:, 2:] - np.outer(Cov[2:, 1], Cov[1, 2:]) / var_V0
    dists = np.array([min(r, Rc - r) for r in range(1, Rc)], dtype=float)
    tr_unw = max(float(np.trace(C_bulk)), 1e-12)
    tr_hrd = float(np.sum(np.diag(C_bulk) / (dists ** 2)))

    # Empirical Soft-Hardy ratio: Term2 / [ (sum_{r=1}^5 beta_r^2 d(r)^2) * mean_r(Var(V_r|V_0)/d(r)^2) ]
    # Better: compute exact quadratic form ratio beta_bulk^T C_bulk beta_bulk / sum_{r=1}^5 beta_r^2 d(r)^2 * (1/C_bulk_scale)
    corr_V0 = Cov[1, 1:] / var_V0
    return {
        "term2_over_exact": round(term2 / var_F_given_V0, 4),
        "hardy_over_unw_bulk": round(tr_hrd / tr_unw, 4),
        "V_corr_r0_to_r5": [round(float(c), 3) for c in corr_V0],
        "abs_beta_bulk_r1_to_r5": [round(float(abs(b_i)), 4) for b_i in beta[1:]],
    }


def verify_part2b_thermal_soft_hardy():
    # 1. Thermalized 4D SU(2) on 12 x 4^3 (L = 2 => R_c = 6 coarse slices) at b in {2.5, 3.0, 4.0, 6.0}:
    T, L = 12, 4
    coords = np.indices((T, L, L, L))
    parity = (coords[0] + coords[1] + coords[2] + coords[3]) % 2
    su2_rows = []
    for idx_b, b in enumerate((2.5, 3.0, 4.0, 6.0)):
        rng = np.random.default_rng(500 + idx_b)
        U = np.zeros((4, T, L, L, L, 4)); U[..., 0] = 1.0
        def sweep():
            for mu in range(4):
                for p in (0, 1):
                    H = staple_sum_4d(U, mu)
                    mask = (parity == p)
                    U[mu][mask] = sample_vmf_s3(rng, H[mask], b)
        for _ in range(30):
            sweep()
        wps = []
        F_p0 = []; V_2x2 = []
        F_w1 = []; V_w = []
        for _ in range(80):
            sweep(); sweep()
            H0 = staple_sum_4d(U, 0)
            wps.append(float(np.mean(np.sum(U[0] * H0, axis=-1)) / 6.0))
            # Fine 1x1 spatial plaquette at t = 0:
            p1_vals = []
            for mu, nu in ((1, 2), (1, 3), (2, 3)):
                lp = su2_mul(
                    su2_mul(U[mu][0], np.roll(U[nu][0], -1, axis=mu - 1)),
                    su2_mul(su2_dag(np.roll(U[mu][0], -1, axis=nu - 1)), su2_dag(U[nu][0])),
                )
                p1_vals.append(float(np.mean(lp[..., 0])))
            F_p0.append(float(np.mean(p1_vals)))
            # Coarse 2x2 spatial plaquette at t = 2r (r = 0..5):
            w2r = np.zeros(6)
            for r in range(6):
                t = 2 * r
                vs = []
                for mu, nu in ((1, 2), (1, 3), (2, 3)):
                    Umu2 = su2_mul(U[mu][t], np.roll(U[mu][t], -1, axis=mu - 1))
                    Unu2 = su2_mul(U[nu][t], np.roll(U[nu][t], -1, axis=nu - 1))
                    lp = su2_mul(
                        su2_mul(Umu2, np.roll(Unu2, -2, axis=mu - 1)),
                        su2_mul(su2_dag(np.roll(Umu2, -2, axis=nu - 1)), su2_dag(Unu2)),
                    )
                    vs.append(float(np.mean(lp[..., 0])))
                w2r[r] = float(np.mean(vs))
            V_2x2.append(w2r)
            # Gauge-invariant adjoint spatial Polyakov winding loop along x:
            P_t = U[1][:, 0, :, :, :]
            for x in range(1, L):
                P_t = su2_mul(P_t, U[1][:, x, :, :, :])
            p_adj_t = np.mean((4.0 * P_t[..., 0] ** 2 - 1.0) / 3.0, axis=(1, 2))
            F_w1.append(float(p_adj_t[1]))  # fine slice t = 1 between r=0 and r=1
            V_w.append(p_adj_t[0::2])       # coarse slices r = 0..5 at t = 2r
        su2_rows.append({
            "b": b,
            "mean_plaquette": round(float(np.mean(wps)), 4),
            "fine_plaq_t0_vs_coarse_2x2": analyze_soft_hardy_timeseries(np.array(F_p0), np.array(V_2x2)),
            "fine_adj_wind_t1_vs_coarse_adj_wind": analyze_soft_hardy_timeseries(np.array(F_w1), np.array(V_w)),
        })

    # 2. Thermalized 4D U(1) Control on 12 x 4^3 at beta in {0.8 (confined), 1.5, 2.5, 4.0 (Coulomb!)}:
    u1_rows = []
    for idx_b, beta in enumerate((0.8, 1.5, 2.5, 4.0)):
        rng = np.random.default_rng(700 + idx_b)
        th = np.zeros((4, T, L, L, L))
        def u1_staple(mu):
            cs = np.zeros_like(th[mu]); sn = np.zeros_like(th[mu])
            for nu in range(4):
                if nu == mu: continue
                ang_f = th[nu] + np.roll(th[mu], -1, axis=nu) - np.roll(th[nu], -1, axis=mu)
                ang_b = -np.roll(th[nu], 1, axis=nu) + np.roll(th[mu], 1, axis=nu) + np.roll(np.roll(th[nu], -1, axis=mu), 1, axis=nu)
                cs += np.cos(ang_f) + np.cos(ang_b)
                sn += np.sin(ang_f) + np.sin(ang_b)
            return cs, sn
        def sweep_u1():
            for mu in range(4):
                for p in (0, 1):
                    cs, sn = u1_staple(mu)
                    mask = (parity == p)
                    amp = np.sqrt(cs[mask] ** 2 + sn[mask] ** 2)
                    phi = np.arctan2(sn[mask], cs[mask])
                    # Metropolis-within-heatbath (3 hits fast vectorized!)
                    cur = th[mu][mask]
                    for _ in range(3):
                        prop = cur + rng.uniform(-1.0, 1.0, size=cur.shape) * min(pi, 2.2 / sqrt(max(beta, 0.2)))
                        dS = beta * amp * (np.cos(prop - phi) - np.cos(cur - phi))
                        acc = np.log(rng.uniform(1e-12, 1.0, size=cur.shape)) < dS
                        cur = np.where(acc, prop, cur)
                    th[mu][mask] = (cur + pi) % (2.0 * pi) - pi
        for _ in range(40):
            sweep_u1()
        F_w1 = []; V_w = []; wps = []
        for _ in range(100):
            sweep_u1(); sweep_u1()
            cs0, sn0 = u1_staple(0)
            wps.append(float(np.mean(np.cos(th[0]) * cs0 + np.sin(th[0]) * sn0) / 6.0))
            # Exact gauge-invariant spatial winding loop sin(sum_x th_1(t, x, y, z)):
            w_t = np.mean(np.sin(np.sum(th[1], axis=1)), axis=(1, 2))
            F_w1.append(float(w_t[1]))
            V_w.append(w_t[0::2])
        u1_rows.append({
            "beta": beta,
            "phase": "confined" if beta < 1.011 else "Coulomb_gapless",
            "mean_plaquette": round(float(np.mean(wps)), 4),
            "fine_wind_t1_vs_coarse_wind": analyze_soft_hardy_timeseries(np.array(F_w1), np.array(V_w)),
        })

    return {
        "su2_12x4_3_soft_hardy": su2_rows,
        "u1_12x4_3_control_soft_hardy": u1_rows,
    }


def main():
    t0 = time.time()
    out = {
        "part1a_riccati_and_perturbed_steklov": verify_part1a_riccati_and_steklov(),
        "part1b_single_star_and_period3_tiling": verify_part1b_single_star_and_tiling(),
        "part1c_zero_staple_obstruction_and_thermal": verify_part1c_zero_staple_and_thermal_avg(),
        "part2a_nonabelian_hd_bulk_theory": verify_part2a_nonabelian_hd_bulk(),
        "part2b_thermal_soft_hardy_su2_vs_u1": verify_part2b_thermal_soft_hardy(),
    }
    out["runtime_seconds"] = round(time.time() - t0, 3)

    out_path = os.path.join(os.path.dirname(os.path.abspath(__file__)), "verify_wave10.json")
    with open(out_path, "w") as f:
        json.dump(out, f, indent=2)

    print(f"ALL WAVE 10 CHECKS PASSED in {out['runtime_seconds']}s!")
    print("Headline thresholds:", json.dumps(out["part1b_single_star_and_period3_tiling"]["thresholds"], indent=2))
    print("Zero-staple checks:", json.dumps(out["part1c_zero_staple_obstruction_and_thermal"]["global_zero_staple_counterexample"]))
    print("Non-abelian slab R-cutoffs:", json.dumps(out["part2a_nonabelian_hd_bulk_theory"]["nonabelian_slab_R_cutoff_table"], indent=2))
    print("SU(2) vs U(1) Soft-Hardy summary:")
    for row in out["part2b_thermal_soft_hardy_su2_vs_u1"]["su2_12x4_3_soft_hardy"]:
        print(f"  SU(2) b={row['b']}: <Wp>={row['mean_plaquette']}, plaq Term2/Ex={row['fine_plaq_t0_vs_coarse_2x2']['term2_over_exact']}, wind Term2/Ex={row['fine_adj_wind_t1_vs_coarse_adj_wind']['term2_over_exact']}, Hardy/Unw={row['fine_adj_wind_t1_vs_coarse_adj_wind']['hardy_over_unw_bulk']}")
    for row in out["part2b_thermal_soft_hardy_su2_vs_u1"]["u1_12x4_3_control_soft_hardy"]:
        print(f"  U(1)  beta={row['beta']} ({row['phase']}): <Wp>={row['mean_plaquette']}, wind Term2/Ex={row['fine_wind_t1_vs_coarse_wind']['term2_over_exact']}, Hardy/Unw={row['fine_wind_t1_vs_coarse_wind']['hardy_over_unw_bulk']}")


if __name__ == "__main__":
    main()
