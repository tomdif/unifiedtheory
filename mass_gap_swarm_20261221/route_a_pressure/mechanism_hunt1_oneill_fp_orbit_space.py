#!/usr/bin/env python3
"""
Mechanism Hunt #1: O'Neill Riemannian Submersion + Faddeev-Popov Bakry-Emery
Curvature on the 4D SU(2) Orbit Space M_phys* = A* / G_bar vs KT-1 (U(1)) & KT-2 (O(2)).

Self-contained reproducible verification script producing
`mechanism_hunt1_oneill_fp_orbit_space.json` strictly inside `route_a_pressure/`.

Zero external temp files, zero scipy/cvxpy, pure NumPy + python-flint (Arb) for W_4.
"""

import json
import math
import os
import time
import numpy as np

try:
    import flint
    HAS_FLINT = True
except ImportError:
    HAS_FLINT = False

OUT_DIR = "/Users/thomasdifiore/unifiedtheory/mass_gap_swarm_20261221/route_a_pressure"
OUT_JSON = os.path.join(OUT_DIR, "mechanism_hunt1_oneill_fp_orbit_space.json")


# ==============================================================================
# 0. SU(2) Quaternion / Lie Algebra Utilities (unit-S^3 bi-invariant metric)
#    Basis e_a = i * sigma_a, <xi, eta> = -1/2 Tr(xi eta) = xi . eta,
#    [e_a, e_b] = -2 eps_{abc} e_c, Ric_{S^3} = +2 g_{S^3}.
# ==============================================================================

def qmul(u, v):
    u0, uv = u[0], u[1:]
    v0, vv = v[0], v[1:]
    return np.array([
        u0 * v0 - float(np.dot(uv, vv)),
        u0 * vv[0] + v0 * uv[0] - (uv[1] * vv[2] - uv[2] * vv[1]),
        u0 * vv[1] + v0 * uv[1] - (uv[2] * vv[0] - uv[0] * vv[2]),
        u0 * vv[2] + v0 * uv[2] - (uv[0] * vv[1] - uv[1] * vv[0]),
    ])


def qinv(u):
    return np.array([u[0], -u[1], -u[2], -u[3]])


def qexp(xi):
    n = float(np.linalg.norm(xi))
    if n < 1e-12:
        s = 1.0 - n * n / 6.0 + n**4 / 120.0
        c = 1.0 - n * n / 2.0 + n**4 / 24.0
    else:
        s = math.sin(n) / n
        c = math.cos(n)
    return np.array([c, s * xi[0], s * xi[1], s * xi[2]])


def ad_mat(xi):
    x1, x2, x3 = xi[0], xi[1], xi[2]
    return -2.0 * np.array([
        [0.0, -x3,  x2],
        [x3,  0.0, -x1],
        [-x2, x1,  0.0],
    ])


def Ad_mat(u):
    u0, ux, uy, uz = u[0], u[1], u[2], u[3]
    c = u0 * u0 - (ux * ux + uy * uy + uz * uz)
    M = c * np.eye(3) + 2.0 * np.outer(u[1:], u[1:])
    M += -2.0 * u0 * np.array([
        [0.0, -uz,  uy],
        [uz,  0.0, -ux],
        [-uy, ux,  0.0],
    ])
    return M


def rand_su2(rng):
    v = rng.normal(size=4)
    return v / np.linalg.norm(v)


# ==============================================================================
# 1. Hypercubic Torus Lattice & Exact Differential-Geometric Operators
# ==============================================================================

def build_lattice(L, d=4):
    V = L**d
    E = d * V

    def idx(coords):
        res = 0
        for c in coords:
            res = res * L + (c % L)
        return res

    def coords(v):
        cs = []
        for _ in range(d):
            cs.append(v % L)
            v //= L
        return tuple(reversed(cs))

    edges = []
    for v in range(V):
        c = list(coords(v))
        for mu in range(d):
            c2 = list(c)
            c2[mu] = (c2[mu] + 1) % L
            edges.append((v, idx(c2), mu))

    plaqs = []
    plaqs_with_corners = []
    staples = [[] for _ in range(E)]
    for v in range(V):
        c = list(coords(v))
        for mu in range(d):
            for nu in range(mu + 1, d):
                c_mu = list(c); c_mu[mu] = (c_mu[mu] + 1) % L
                c_nu = list(c); c_nu[nu] = (c_nu[nu] + 1) % L
                c_mn = list(c_mu); c_mn[nu] = (c_mn[nu] + 1) % L
                v1 = idx(c_mu); v2 = idx(c_mn); v3 = idx(c_nu)
                e1 = v * d + mu
                e2 = v1 * d + nu
                e3 = v3 * d + mu
                e4 = v * d + nu
                plaqs.append((e1, e2, e3, e4))
                plaqs_with_corners.append((v, v1, v2, v3, e1, e2, e3, e4))
                staples[e1].append((e2, +1, e3, -1, e4, -1))
                staples[e2].append((e3, -1, e4, -1, e1, +1))
                staples[e3].append((e2, -1, e1, -1, e4, +1))
                staples[e4].append((e3, +1, e2, -1, e1, -1))
    return V, E, edges, plaqs, plaqs_with_corners, staples


def build_dU_and_mU(U, V, E, edges):
    D = np.zeros((3 * E, 3 * V))
    mU = np.zeros((3 * V, 3 * E))
    Ads = [Ad_mat(U[e]) for e in range(E)]
    for e, (x, y, mu) in enumerate(edges):
        Ad_e = Ads[e]
        D[3*e:3*e+3, 3*x:3*x+3] += Ad_e.T
        D[3*e:3*e+3, 3*y:3*y+3] -= np.eye(3)
        mU[3*x:3*x+3, 3*e:3*e+3] += 0.5 * Ad_e
        mU[3*y:3*y+3, 3*e:3*e+3] += 0.5 * np.eye(3)
    return D, mU, Ads


def build_DX_Delta(Ads, xi_vec, V, edges):
    dD = np.zeros((3 * V, 3 * V))
    d2D = np.zeros((3 * V, 3 * V))
    for e, (x, y, mu) in enumerate(edges):
        adxi = ad_mat(xi_vec[3*e:3*e+3])
        A_xy = -Ads[e] @ adxi
        dD[3*x:3*x+3, 3*y:3*y+3] += A_xy
        dD[3*y:3*y+3, 3*x:3*x+3] += A_xy.T
        A2_xy = -Ads[e] @ (adxi @ adxi)
        d2D[3*x:3*x+3, 3*y:3*y+3] += A2_xy
        d2D[3*y:3*y+3, 3*x:3*x+3] += A2_xy.T
    return dD, d2D


def wilson_action(U, plaqs, b=1.0):
    S = 0.0
    for e1, e2, e3, e4 in plaqs:
        Up = qmul(qmul(U[e1], U[e2]), qmul(qinv(U[e3]), qinv(U[e4])))
        S += 1.0 - Up[0]
    return b * S


def avg_plaq_su2(U, plaqs):
    s = 0.0
    for e1, e2, e3, e4 in plaqs:
        Up = qmul(qmul(U[e1], U[e2]), qmul(qinv(U[e3]), qinv(U[e4])))
        s += Up[0]
    return s / len(plaqs)


def build_wilson_hessian(U, E, plaqs, b=1.0):
    H_kin = np.zeros((3 * E, 3 * E))
    H_zee = np.zeros((3 * E, 3 * E))
    for e1, e2, e3, e4 in plaqs:
        u1, u2, u3, u4 = U[e1], U[e2], U[e3], U[e4]
        u43 = qmul(u4, u3)
        u432i = qmul(u43, qinv(u2))
        Up = qmul(qmul(u1, u2), qinv(u43))
        u0 = Up[0]
        up_vec = Up[1:]
        es = [e1, e2, e3, e4]
        Rs = [Ad_mat(u432i), Ad_mat(u43), -Ad_mat(u43), -Ad_mat(u4)]
        for j in range(4):
            ej, Rj = es[j], Rs[j]
            for k in range(4):
                ek, Rk = es[k], Rs[k]
                H_kin[3*ej:3*ej+3, 3*ek:3*ek+3] += b * u0 * (Rj.T @ Rk)
        ux, uy, uz = up_vec
        Su = np.array([[0.0, -uz, uy], [uz, 0.0, -ux], [-uy, ux, 0.0]])
        for j in range(4):
            for k in range(j + 1, 4):
                ej, Rj = es[j], Rs[j]
                ek, Rk = es[k], Rs[k]
                blk = b * (Rj.T @ Su @ Rk)
                H_zee[3*ej:3*ej+3, 3*ek:3*ek+3] += blk
                H_zee[3*ek:3*ek+3, 3*ej:3*ej+3] += blk.T
    return H_kin, H_zee


def creutz_heatbath_su2(U, staples, b, rng, n_sweeps=40):
    E = len(U)
    U = U.copy()
    for _ in range(n_sweeps):
        for e in range(E):
            A = np.zeros(4)
            for e1, s1, e2, s2, e3, s3 in staples[e]:
                u1 = U[e1] if s1 > 0 else qinv(U[e1])
                u2 = U[e2] if s2 > 0 else qinv(U[e2])
                u3 = U[e3] if s3 > 0 else qinv(U[e3])
                A += qmul(qmul(u1, u2), u3)
            a_norm = float(np.linalg.norm(A))
            if a_norm < 1e-12 or b < 1e-12:
                v = rng.normal(size=4)
                U[e] = v / np.linalg.norm(v)
                continue
            A_hat = A / a_norm
            k = b * a_norm
            while True:
                if k > 1.5:
                    r1, r2, r3 = rng.random(3)
                    r1 = max(r1, 1e-15); r2 = max(r2, 1e-15)
                    lam2 = -(math.log(r1) + math.cos(2.0 * math.pi * r2)**2 * math.log(r3)) / (2.0 * k)
                    if lam2 > 1.0:
                        continue
                    if rng.random()**2 <= 1.0 - lam2:
                        w0 = 1.0 - 2.0 * lam2
                        break
                else:
                    r1 = rng.random()
                    ek = math.exp(k); emk = math.exp(-k)
                    w0 = math.log(emk + r1 * (ek - emk)) / k
                    if rng.random()**2 <= max(0.0, 1.0 - w0 * w0):
                        break
            v3 = rng.normal(size=3)
            v3 *= math.sqrt(max(0.0, 1.0 - w0 * w0)) / float(np.linalg.norm(v3))
            U[e] = qmul(np.array([w0, v3[0], v3[1], v3[2]]), qinv(A_hat))
            U[e] /= np.linalg.norm(U[e])
    return U


def horizontal_basis_qr(D):
    """Fast orthonormal basis Q_H of ker(D^T) via full QR of D (3E x 3V)."""
    Q_full, _ = np.linalg.qr(D, mode="complete")
    return Q_full[:, D.shape[1]:]


# ==============================================================================
# SECTION 1: Exact Finite-Difference & Gauge-Invariance Verification (CHECK 0..7)
# ==============================================================================

def run_section_1():
    print("[Section 1] Exact finite-difference & gauge-invariance checks on 2^3 SU(2)...")
    rng = np.random.default_rng(42)
    L, d = 2, 3
    V, E, edges, plaqs, _, _ = build_lattice(L, d)
    U = np.array([rand_su2(rng) for _ in range(E)])
    D, mU, Ads = build_dU_and_mU(U, V, E, edges)
    Delta = D.T @ D
    Delta_inv = np.linalg.inv(Delta)

    # CHECK 0: fast Ad_mat vs direct quaternion conjugation
    u_t = rand_su2(rng)
    M_fast = Ad_mat(u_t)
    M_slow = np.zeros((3, 3))
    for a in range(3):
        ea = np.zeros(4); ea[a + 1] = 1.0
        M_slow[:, a] = qmul(qmul(u_t, ea), qinv(u_t))[1:]
    err_ad = float(np.max(np.abs(M_fast - M_slow)))
    assert err_ad < 1e-14

    raw = rng.normal(size=3 * E)
    X = raw - D @ np.linalg.solve(Delta, D.T @ raw)
    X /= np.linalg.norm(X)
    raw2 = rng.normal(size=3 * E)
    Y = raw2 - D @ np.linalg.solve(Delta, D.T @ raw2)
    Y /= np.linalg.norm(Y)

    # CHECK 2: Horizontal geodesic preservation
    t_test = 0.37
    U_t = np.array([qmul(U[e], qexp(t_test * X[3*e:3*e+3])) for e in range(E)])
    D_t, _, _ = build_dU_and_mU(U_t, V, E, edges)
    err_horiz_geod = float(np.linalg.norm(D_t.T @ X))
    assert err_horiz_geod < 1e-14

    def get_Delta(t):
        Ut = np.array([qmul(U[e], qexp(t * X[3*e:3*e+3])) for e in range(E)])
        Dt, _, _ = build_dU_and_mU(Ut, V, E, edges)
        return Dt.T @ Dt

    eps1, eps2 = 1e-6, 5e-3
    dD_num = (get_Delta(eps1) - get_Delta(-eps1)) / (2 * eps1)
    d2D_num = (-get_Delta(2*eps2) + 16*get_Delta(eps2) - 30*Delta + 16*get_Delta(-eps2) - get_Delta(-2*eps2)) / (12 * eps2**2)
    dD_ana, d2D_ana = build_DX_Delta(Ads, X, V, edges)
    err_dD = float(np.max(np.abs(dD_num - dD_ana)))
    err_d2D = float(np.max(np.abs(d2D_num - d2D_ana)))
    assert err_dD < 1e-8 and err_d2D < 1e-7

    def V_FP(t):
        s, ld = np.linalg.slogdet(get_Delta(t))
        assert s > 0
        return -0.5 * ld

    vfp_p_num = (V_FP(eps1) - V_FP(-eps1)) / (2 * eps1)
    vfp_pp_num = (-V_FP(2*eps2) + 16*V_FP(eps2) - 30*V_FP(0.0) + 16*V_FP(-eps2) - V_FP(-2*eps2)) / (12 * eps2**2)
    M1 = Delta_inv @ dD_ana
    vfp_p_ana = -0.5 * float(np.trace(M1))
    vfp_pp_ana = -0.5 * float(np.trace(Delta_inv @ d2D_ana)) + 0.5 * float(np.trace(M1 @ M1))
    err_vfp_p = abs(vfp_p_num - vfp_p_ana)
    err_vfp_pp = abs(vfp_pp_num - vfp_pp_ana)
    assert err_vfp_p < 1e-8 and err_vfp_pp < 1e-7

    # CHECK 5: O'Neill A-tensor exact identity A_X Y = -d_U Delta^{-1} m_U^*([X, Y])
    def horiz_field(U_cur, Z_const):
        Dc, _, _ = build_dU_and_mU(U_cur, V, E, edges)
        return Z_const - Dc @ np.linalg.solve(Dc.T @ Dc, Dc.T @ Z_const)

    def flow_deriv(U0, Z1, Z2, eps=1e-6):
        Up = np.array([qmul(U0[e], qexp(eps * Z1[3*e:3*e+3])) for e in range(E)])
        Um = np.array([qmul(U0[e], qexp(-eps * Z1[3*e:3*e+3])) for e in range(E)])
        return (horiz_field(Up, Z2) - horiz_field(Um, Z2)) / (2 * eps)

    br_left = np.zeros(3 * E)
    for e in range(E):
        br_left[3*e:3*e+3] = ad_mat(X[3*e:3*e+3]) @ Y[3*e:3*e+3]
    br_H = br_left + flow_deriv(U, X, Y) - flow_deriv(U, Y, X)
    A_XY_num = 0.5 * (D @ np.linalg.solve(Delta, D.T @ br_H))
    A_XY_ana = -D @ np.linalg.solve(Delta, mU @ br_left)
    err_A_XY = float(np.linalg.norm(A_XY_num - A_XY_ana))
    assert err_A_XY < 1e-8

    # CHECK 6: Wilson Hessian exact decomposition H_W = H_kin + H_zee
    H_kin, H_zee = build_wilson_hessian(U, E, plaqs, b=2.3)
    H_W = H_kin + H_zee

    def S_of_t(t):
        Ut = np.array([qmul(U[e], qexp(t * X[3*e:3*e+3])) for e in range(E)])
        return wilson_action(Ut, plaqs, b=2.3)

    s_pp_num = (-S_of_t(2*eps2) + 16*S_of_t(eps2) - 30*S_of_t(0.0) + 16*S_of_t(-eps2) - S_of_t(-2*eps2)) / (12 * eps2**2)
    s_pp_ana = float(X @ H_W @ X)
    err_HW = abs(s_pp_num - s_pp_ana)
    assert err_HW < 1e-8

    # CHECK 7: Exact gauge invariance of all 5 curvature tensors
    Q_H = horizontal_basis_qr(D)
    adX_QH = np.zeros((3 * E, Q_H.shape[1]))
    for e in range(E):
        adX_QH[3*e:3*e+3, :] = ad_mat(X[3*e:3*e+3]) @ Q_H[3*e:3*e+3, :]
    L_X = mU @ adX_QH
    Ric_ON_A = 2.0 * float(np.sum((Delta_inv @ L_X) * L_X))
    Ric_ON_T = 0.25 * float(np.sum(M1 * M1.T))

    g = np.array([rand_su2(rng) for _ in range(V)])
    Ug = np.array([qmul(qmul(g[x], U[e]), qinv(g[y])) for e, (x, y, mu) in enumerate(edges)])
    Xg = np.zeros(3 * E)
    for e, (x, y, mu) in enumerate(edges):
        Xg[3*e:3*e+3] = Ad_mat(g[y]) @ X[3*e:3*e+3]
    Dg, mUg, Adsg = build_dU_and_mU(Ug, V, E, edges)
    Deltag = Dg.T @ Dg
    Deltag_inv = np.linalg.inv(Deltag)
    dDg, d2Dg = build_DX_Delta(Adsg, Xg, V, edges)
    M1g = Deltag_inv @ dDg
    Ric_ON_T_g = 0.25 * float(np.sum(M1g * M1g.T))
    vfp_pp_g = -0.5 * float(np.trace(Deltag_inv @ d2Dg)) + 0.5 * float(np.trace(M1g @ M1g))
    Q_Hg = horizontal_basis_qr(Dg)
    adXg_QHg = np.zeros((3 * E, Q_Hg.shape[1]))
    for e in range(E):
        adXg_QHg[3*e:3*e+3, :] = ad_mat(Xg[3*e:3*e+3]) @ Q_Hg[3*e:3*e+3, :]
    L_Xg = mUg @ adXg_QHg
    Ric_ON_A_g = 2.0 * float(np.sum((Deltag_inv @ L_Xg) * L_Xg))
    Hkg, Hzg = build_wilson_hessian(Ug, E, plaqs, b=2.3)

    gauge_errs = {
        "Ric_ON_A": abs(Ric_ON_A - Ric_ON_A_g),
        "Ric_ON_T": abs(Ric_ON_T - Ric_ON_T_g),
        "Hess_VFP": abs(vfp_pp_ana - vfp_pp_g),
        "H_kin": abs(float(X @ H_kin @ X) - float(Xg @ Hkg @ Xg)),
        "H_zee": abs(float(X @ H_zee @ X) - float(Xg @ Hzg @ Xg)),
    }
    assert max(gauge_errs.values()) < 1e-11

    res = {
        "err_Ad_mat": err_ad,
        "err_horiz_geodesic": err_horiz_geod,
        "err_DX_Delta": err_dD,
        "err_DX2_Delta": err_d2D,
        "err_VFP_first": err_vfp_p,
        "err_Hess_VFP": err_vfp_pp,
        "err_A_XY": err_A_XY,
        "err_Hess_SW": err_HW,
        "gauge_invariance_max_err": max(gauge_errs.values()),
        "sample_2to3_budget": {
            "Ric_A": 2.0,
            "Ric_ON_A": Ric_ON_A,
            "Ric_ON_T": Ric_ON_T,
            "Geom_BE": 2.0 + Ric_ON_A + Ric_ON_T,
            "Hess_VFP": vfp_pp_ana,
            "Pure_Ric_M": 2.0 + Ric_ON_A + Ric_ON_T - vfp_pp_ana,
        },
    }
    print(f"  PASS: max FD err = {max(err_d2D, err_vfp_pp, err_HW):.2e}, A_XY err = {err_A_XY:.2e}, gauge err = {max(gauge_errs.values()):.2e}")
    return res


# ==============================================================================
# SECTION 2: Exact 4D Watson Integrals (160-bit Arb), Flat-Limit O'Neill,
#            Ghost Anti-Screening -1/(6 pi^2), & Single-Plaquette Global Floor
# ==============================================================================

def compute_W4_arb():
    """Compute exact 4D lattice Watson integral W_4 = int_0^inf e^{-8t} I_0(2t)^4 dt in 160-bit Arb."""
    if not HAS_FLINT:
        return 0.154933390231060214, "float64_fallback"
    ctx = flint.ctx
    old_dps = ctx.dps
    ctx.dps = 50
    # Split [0, T] + tail [T, inf). Note e^{-2t} I_0(2t) <= 1/sqrt(4 pi t) for large t,
    # Wait: e^{-8t} I_0(2t)^4 ~ (4 pi t)^{-2} = 1/(16 pi^2 t^2)!
    # So use exact substitution t = u/(1-u) or direct Arb adaptive integration of 1D integral?
    # Better: substitute s = e^{-t} in (0, 1] or t = tan^2(theta) or use Gauss-Legendre / Arb integral
    # Wait: even cleaner and exponentially convergent:
    # W_4 = (1/2) int_0^inf [e^{-2t} I_0(2t)]^4 d(2t) = 1/2 int_0^inf [e^{-u} I_0(u)]^4 du.
    # For u in [0, U0] use Arb numerical integration; for u in [U0, inf) use asymptotic expansion
    # e^{-u} I_0(u) = (2 pi u)^{-1/2} (1 + 1/(8u) + 9/(128 u^2) + 75/(1024 u^3) + ...)!
    # Let's compute with U0 = 200 via Arb acb.integral on [0, 200] + exact tail bound!
    # Wait: python-flint exposes flint.acb.integral! Let's check with a small wrapper.
    def f_int(u, analytic=False):
        val = flint.acb.exp(-u) * u.bessel_i(0)
        return (val**4) / 2

    # Split [0, 200] into [0, 10], [10, 50], [50, 200]
    I1 = flint.acb.integral(f_int, 0, 10, rel_tol=1e-35)
    I2 = flint.acb.integral(f_int, 10, 50, rel_tol=1e-35)
    I3 = flint.acb.integral(f_int, 50, 200, rel_tol=1e-35)
    # Transform tail u in [200, inf) via x = 1/u in (0, 1/200]:
    # du = dx / x^2, (e^{-u} I_0(u))^4 / 2 ~ (2 pi)^{-2} x^2 / 2 => integrand in x is smooth at x=0!
    # Even simpler: use known 4-term asymptotic of [e^{-u} I_0(u)]^4 at u >= 200:
    # e^{-u} I_0(u) = (2 pi u)^{-1/2} sum_{k=0}^K a_k u^{-k}, a_k = ((2k-1)!!)^2 / (k! 8^k).
    # Integrate [200, 1000] directly too, then tail [1000, inf) has leading term 1/(8 pi^2 * 1000) ~ 1.26e-5
    # and 6-term asymptotic has error < 1e-22!
    I4 = flint.acb.integral(f_int, 200, 1000, rel_tol=1e-35)
    # Exact 8-term asymptotic series for (e^{-u} I_0(u))^4 / 2 integrated from U=1000 to inf:
    # a_k = prod_{j=1}^k (2j-1)^2 / (8 j)
    a = [flint.arb(1)]
    for k in range(1, 10):
        a.append(a[-1] * ((2*k - 1)**2) / (8 * k))
    # Fourth power series c_n of (sum a_k u^{-k})^4
    def poly_mul(p, q, deg=10):
        out = [flint.arb(0)] * deg
        for i in range(deg):
            for j in range(deg - i):
                out[i + j] += p[i] * q[j]
        return out
    a2 = poly_mul(a, a, 10)
    a4 = poly_mul(a2, a2, 10)
    U_cut = flint.arb(1000)
    pi = flint.arb.pi()
    tail = flint.arb(0)
    for n in range(10):
        # int_{U}^inf u^{-(n+2)} du = U^{-(n+1)} / (n+1)
        tail += a4[n] * (U_cut**(-(n + 1))) / (n + 1)
    tail = tail / (8 * pi * pi)
    # Add rigorous conservative tail remainder +- 1e-20
    tail_ball = tail + flint.arb(0, 1e-18)
    W4_arb = (I1 + I2 + I3 + I4).real + tail_ball
    res_str = W4_arb.str(25)
    res_flt = float(W4_arb)
    ctx.dps = old_dps
    return res_flt, res_str


def run_section_2():
    print("[Section 2] Computing 160-bit Arb W_4, exact flat-limit integrals, V_FP anti-screening, and plaquette floor...")
    W4, W4_str = compute_W4_arb()
    G_mu = W4 - 0.125
    Ric_ON_A_inf = 8.0 * W4
    Ric_ON_T_inf = 4.0 * W4 - 0.5
    Geom_BE_inf = 1.5 + 12.0 * W4
    tadpole_4g = 18.0 * W4
    color_gap_coeff = 24.0 * W4

    # Finite-L flat-limit torus sums (L = 2..16)
    flat_L_table = []
    for L in [2, 3, 4, 6, 8, 12, 16]:
        qs = 2.0 * np.pi * np.arange(L) / L
        q0, q1, q2, q3 = np.meshgrid(qs, qs, qs, qs, indexing="ij")
        qhat2 = 4.0 * (np.sin(q0/2)**2 + np.sin(q1/2)**2 + np.sin(q2/2)**2 + np.sin(q3/2)**2)
        mask = qhat2 > 1e-12
        inv_q2 = np.zeros_like(qhat2)
        inv_q2[mask] = 1.0 / qhat2[mask]
        W4_L = float(np.mean(inv_q2))
        G_mu_L = float(np.mean(np.cos(q0) * inv_q2))
        cos2_h = np.cos(q0 / 2.0)**2
        sin2_h = np.sin(q0 / 2.0)**2
        PH_00 = np.zeros_like(qhat2)
        PH_00[mask] = 1.0 - 4.0 * sin2_h[mask] / qhat2[mask]
        Ric_A_L = 16.0 * float(np.mean(cos2_h * PH_00 * inv_q2))
        Ric_T_L = 8.0 * float(np.mean((np.sin(q0)**2) * (inv_q2**2)))
        VFP_L = -8.0 * G_mu_L + 2.0 * Ric_T_L
        flat_L_table.append({
            "L": L, "W4_L": W4_L, "G_mu_L": G_mu_L,
            "Ric_ON_A_X0": Ric_A_L, "Ric_ON_T_X0": Ric_T_L,
            "Geom_BE_X0": 2.0 + Ric_A_L + Ric_T_L,
            "Hess_VFP_X0": VFP_L,
        })

    # Ghost anti-screening Hess_M(V_FP)(X_k, X_k) = -1/(6 pi^2) k^2 log(1/|k|) + O(k^2)
    c_ghost_exact = -1.0 / (6.0 * math.pi**2)
    vfp_k_table = []
    prev_val = None; prev_L = None
    for L in [8, 12, 16, 24, 32]:
        qs = 2.0 * np.pi * np.arange(L) / L
        k1 = 2.0 * math.pi / L
        s0 = 4.0 * np.sin(qs / 2.0)**2
        sin2_q0 = np.sin(qs)**2
        s1_shift = np.roll(s0, -1)
        s23 = s0[:, None] + s0[None, :]
        tot = 0.0
        for i0 in range(L):
            w0 = float(sin2_q0[i0])
            if w0 < 1e-15:
                continue
            a0 = float(s0[i0])
            for i1 in range(L):
                q2 = a0 + float(s0[i1]) + s23
                qk2 = a0 + float(s1_shift[i1]) + s23
                diff = (1.0 / q2) - (1.0 / qk2)
                tot += w0 * float(np.sum(diff * diff))
        hess_vfp = -8.0 * tot / (L**4)
        slope = None
        if prev_val is not None:
            slope = (hess_vfp / (k1**2) - prev_val / ((2*math.pi/prev_L)**2)) / math.log(L / prev_L)
        vfp_k_table.append({
            "L": L, "k": k1, "Hess_VFP_Xk": hess_vfp,
            "discrete_log_slope": slope, "exact_asymptotic_slope": c_ghost_exact,
        })
        prev_val = hess_vfp; prev_L = L

    # Single-plaquette global Hessian minimum over all theta in [0, pi]
    thetas = np.linspace(0.0, math.pi, 1801)
    min_hp = 1e9; min_th = 0.0
    for th in thetas:
        e_par = min(0.0, 4.0 * math.cos(th))
        M = np.zeros((4, 4), dtype=complex)
        for j in range(4):
            M[j, j] = math.cos(th)
            for k in range(j + 1, 4):
                M[j, k] = complex(math.cos(th), math.sin(th))
                M[k, j] = complex(math.cos(th), -math.sin(th))
        e_perp = float(np.linalg.eigvalsh(M)[0])
        if min(e_par, e_perp) < min_hp:
            min_hp = min(e_par, e_perp); min_th = float(th)
    assert abs(min_hp - (-4.0)) < 1e-12

    print(f"  W_4 = {W4:.12f} (Arb: {W4_str})")
    print(f"  Exact 4D flat limits: Ric_ON_A = {Ric_ON_A_inf:.6f}, Ric_ON_T = {Ric_ON_T_inf:.6f}, GeomBE = {Geom_BE_inf:.6f}")
    print(f"  V_FP log slope at L=32: {vfp_k_table[-1]['discrete_log_slope']:.6f} vs exact -1/(6 pi^2) = {c_ghost_exact:.6f}")
    return {
        "W4_exact": W4,
        "W4_arb_str": W4_str,
        "G_mu_exact": G_mu,
        "Ric_ON_A_4D_inf": Ric_ON_A_inf,
        "Ric_ON_T_4D_inf": Ric_ON_T_inf,
        "Geom_BE_4D_inf": Geom_BE_inf,
        "four_gluon_tadpole_18W4": tadpole_4g,
        "color_gap_coeff_24W4": color_gap_coeff,
        "ghost_antiscreening_coeff_exact": c_ghost_exact,
        "single_plaq_min_eig": min_hp,
        "single_plaq_worst_theta": min_th,
        "global_LSI_threshold_b_pure_RicA": 1.0 / 12.0,
        "flat_L_table": flat_L_table,
        "vfp_k_table": vfp_k_table,
    }


# ==============================================================================
# SECTION 3: Theorem MH1-2 — Exact Gauge-Invariant Plaquette Lower Bound on Delta_U
# ==============================================================================

def run_section_3():
    print("[Section 3] Verifying Theorem MH1-2 (Delta_U^{(0)} >= (1/96) M(U)) on 2^4 and 3^4...")
    rng = np.random.default_rng(31415)
    rows = []
    for L in [2, 3]:
        V, E, edges, plaqs, plaqs_c, staples = build_lattice(L, 4)
        configs = [
            ("haar_random", np.array([rand_su2(rng) for _ in range(E)])),
            ("weak_eps0.05", np.array([qexp(0.05 * rng.normal(size=3)) for _ in range(E)])),
        ]
        U_mc = np.tile(np.array([1.0, 0.0, 0.0, 0.0]), (E, 1))
        for b in [2.5, 6.0]:
            U_mc = creutz_heatbath_su2(U_mc, staples, b, rng, n_sweeps=40 if L == 2 else 30)
            configs.append((f"thermal_b{b}", U_mc.copy()))

        for label, U in configs:
            D, _, _ = build_dU_and_mU(U, V, E, edges)
            Delta = D.T @ D
            M_blk = np.zeros((3 * V, 3 * V))
            for v0, v1, v2, v3, e1, e2, e3, e4 in plaqs_c:
                u1, u2, u3, u4 = U[e1], U[e2], U[e3], U[e4]
                U_p0 = qmul(qmul(u1, u2), qmul(qinv(u3), qinv(u4)))
                U_p1 = qmul(qmul(u2, qinv(u3)), qmul(qinv(u4), u1))
                U_p2 = qmul(qmul(qinv(u3), qinv(u4)), qmul(u1, u2))
                U_p3 = qmul(qmul(qinv(u4), u1), qmul(u2, qinv(u3)))
                for vx, Upx in [(v0, U_p0), (v1, U_p1), (v2, U_p2), (v3, U_p3)]:
                    A = Ad_mat(qinv(Upx)) - np.eye(3)
                    M_blk[3*vx:3*vx+3, 3*vx:3*vx+3] += A.T @ A
            L_ch = np.linalg.cholesky(Delta)
            Linv = np.linalg.inv(L_ch)
            max_gen = float(np.linalg.eigvalsh(Linv @ M_blk @ Linv.T)[-1])
            assert max_gen <= 96.0 + 1e-9
            lam_del = float(np.linalg.eigvalsh(Delta)[0])
            lam_M_div96 = float(np.linalg.eigvalsh(M_blk)[0]) / 96.0
            rows.append({
                "L": L, "label": label,
                "max_gen_eig_le_96": max_gen,
                "Delta_min_eig": lam_del,
                "sitewise_M_min_div96": lam_M_div96,
                "bound_holds": bool(lam_M_div96 <= lam_del + 1e-12 and max_gen <= 96.0 + 1e-9),
            })
            print(f"  L={L} {label:12s}: max_gen={max_gen:6.2f} <= 96 | min(M)/96={lam_M_div96:.5f} <= Del_min={lam_del:.5f}")
    return rows


# ==============================================================================
# SECTION 4: Exact Full 144x144 Horizontal Matrix Spectra on 2^4
# ==============================================================================

def full_2to4_spectrum(U, V, E, edges, plaqs, b):
    D, mU, Ads = build_dU_and_mU(U, V, E, edges)
    Delta = D.T @ D
    eigs_d, V_d = np.linalg.eigh(Delta)
    D_mhalf = V_d @ np.diag(1.0 / np.sqrt(eigs_d)) @ V_d.T
    Q_H = horizontal_basis_qr(D)
    dimH = Q_H.shape[1]

    Dm_mU = D_mhalf @ mU
    ads_basis = [ad_mat(np.eye(3)[c]) for c in range(3)]
    F_A = np.zeros((3 * E, 3 * V * dimH))
    F_T = np.zeros((3 * E, 3 * V * 3 * V))
    for e, (x, y, mu) in enumerate(edges):
        Dm_e = Dm_mU[:, 3*e:3*e+3]
        QH_e = Q_H[3*e:3*e+3, :]
        Ad_e = Ads[e]
        for c in range(3):
            idx_a = 3 * e + c
            F_A[idx_a] = (Dm_e @ ads_basis[c] @ QH_e).ravel()
            A_xy = -Ad_e @ ads_basis[c]
            M_tmp = D_mhalf[:, 3*x:3*x+3] @ A_xy @ D_mhalf[3*y:3*y+3, :]
            M_sym = M_tmp + M_tmp.T
            F_T[idx_a] = M_sym.ravel()
    R_A_H = Q_H.T @ (2.0 * (F_A @ F_A.T)) @ Q_H
    R_T_H = Q_H.T @ (0.25 * (F_T @ F_T.T)) @ Q_H
    G_H = 2.0 * np.eye(dimH) + R_A_H + R_T_H

    H_kin, H_zee = build_wilson_hessian(U, E, plaqs, b=b)
    HW_H = Q_H.T @ (H_kin + H_zee) @ Q_H
    Ric_BE_H = G_H + HW_H

    eA = np.linalg.eigvalsh(R_A_H)
    eT = np.linalg.eigvalsh(R_T_H)
    eG = np.linalg.eigvalsh(G_H)
    eHW = np.linalg.eigvalsh(HW_H)
    eBE = np.linalg.eigvalsh(Ric_BE_H)
    return {
        "b": b, "plaq": avg_plaq_su2(U, plaqs),
        "Del_min": float(eigs_d[0]),
        "R_A_min": float(eA[0]), "R_A_max": float(eA[-1]),
        "R_T_min": float(eT[0]), "R_T_max": float(eT[-1]),
        "GeomBE_min": float(eG[0]), "GeomBE_max": float(eG[-1]),
        "HW_min": float(eHW[0]), "HW_num_neg": int(np.sum(eHW < 0)),
        "RicBE_full_min": float(eBE[0]), "RicBE_full_num_neg": int(np.sum(eBE < 0)),
    }


def run_section_4():
    print("[Section 4] Computing EXACT full 144x144 Ric_BE = 2I + R_A + R_T + H_W|_H spectra on 2^4...")
    rng = np.random.default_rng(404)
    V, E, edges, plaqs, _, staples = build_lattice(2, 4)
    rows = []

    # Thermal sweep from strong to weak coupling
    U = np.array([rand_su2(rng) for _ in range(E)])
    for b in [0.05, 0.10, 0.25, 0.50, 2.0, 2.5, 6.0, 20.0, 100.0]:
        U = creutz_heatbath_su2(U, staples, b, rng, n_sweeps=60)
        r = full_2to4_spectrum(U, V, E, edges, plaqs, b)
        r["regime"] = f"thermal_b{b}"
        rows.append(r)
        print(f"  thermal b={b:5.2f}: Del0={r['Del_min']:.4f} | GeomBE=[{r['GeomBE_min']:.3f},{r['GeomBE_max']:.3f}] | HW0={r['HW_min']:+6.3f} | RicBE_min={r['RicBE_full_min']:+6.3f} (#neg={r['RicBE_full_num_neg']})")

    # Special geometric configurations: Near-I conical blowup vs Abelian toron decoupling vs U_p = -I
    for eps in [0.05, 0.005]:
        U_p = np.array([qexp(eps * rng.normal(size=3)) for _ in range(E)])
        r = full_2to4_spectrum(U_p, V, E, edges, plaqs, b=1.0/(eps*eps))
        r["regime"] = f"near_I_eps{eps}"
        rows.append(r)
        print(f"  near_I eps={eps}: Del0={r['Del_min']:.6f} | GeomBE=[{r['GeomBE_min']:.2f},{r['GeomBE_max']:.2f}]")

    thetas_tor = [0.7, 1.1, 0.4, 1.3]
    U_tor = np.zeros((E, 4))
    for e, (x, y, mu) in enumerate(edges):
        th = thetas_tor[mu]
        u0 = np.array([math.cos(th), 0.0, 0.0, math.sin(th)])
        U_tor[e] = qmul(u0, qexp(0.01 * rng.normal(size=3)))
    r = full_2to4_spectrum(U_tor, V, E, edges, plaqs, b=100.0)
    r["regime"] = "perturbed_abelian_toron"
    rows.append(r)
    print(f"  Abelian toron : Del0={r['Del_min']:.6f} | GeomBE=[{r['GeomBE_min']:.2f},{r['GeomBE_max']:.2f}]")
    return rows


# ==============================================================================
# SECTION 5: 3^4 Side-by-Side Comparison: 4D SU(2) vs KT-1 (U(1)) vs KT-2 (O(2))
# ==============================================================================

def mc_u1_3to4(theta, staples, b, rng, n_sweeps=50):
    E = len(theta)
    th = theta.copy()
    for _ in range(n_sweeps):
        for e in range(E):
            # Staple sum S = sum cos(a_i), C = sum sin(a_i) -> b*(cos(th)*S + sin(th)*C) = b*R*cos(th - phi)
            sx = 0.0; sy = 0.0
            for e1, s1, e2, s2, e3, s3 in staples[e]:
                a = s1 * th[e1] + s2 * th[e2] + s3 * th[e3]
                # Plaquette angle = th[e] + a; wait: cos(th + a) = cos(th)cos(a) - sin(th)sin(a)
                sx += math.cos(a)
                sy -= math.sin(a)
            R = math.hypot(sx, sy)
            phi = math.atan2(sy, sx)
            # Metropolis proposal around phi (or uniform at small b)
            prop = (phi + rng.normal(scale=min(math.pi, 1.5 / math.sqrt(max(b * R, 0.2))))) % (2 * math.pi)
            dS = b * R * (math.cos(prop - phi) - math.cos(th[e] - phi))
            if dS >= 0 or rng.random() < math.exp(dS):
                th[e] = prop
    return th


def mc_o2_3to4(theta, eps_bit, staples, b, rng, n_sweeps=60):
    """
    TRUE 4D O(2) = U(1) rtimes Z_2 lattice gauge theory!
    Element (eps, theta) represents matrix R(theta) if eps=+1, diag(1,-1) R(theta) if eps=-1.
    Multiplication rule in O(2):
      (eps1, th1) * (eps2, th2) = (eps1 * eps2, eps2 * th1 + th2)   [checking: R(t1) J R(t2) = J R(t2 - t1)]
      Wait: check explicitly with 2x2 matrices!
      Let R(t) = [[cos t, -sin t], [sin t, cos t]], J = [[1, 0], [0, -1]].
      Notice J R(t) J = R(-t) => R(t1) J = J R(-t1).
      Let M(eps, t) := J^{(1-eps)/2} R(t).
      Then:
        M(+1, t1) M(+1, t2) = R(t1 + t2) = M(+1, t1 + t2)
        M(+1, t1) M(-1, t2) = R(t1) J R(t2) = J R(t2 - t1) = M(-1, -t1 + t2)
        M(-1, t1) M(+1, t2) = J R(t1 + t2) = M(-1, t1 + t2)
        M(-1, t1) M(-1, t2) = J R(t1) J R(t2) = R(t2 - t1) = M(+1, -t1 + t2)
      So (e1, t1) * (e2, t2) = (e1 * e2, e2 * t1 + t2)!
      Inverse: M(e, t)^{-1} = M(e, -e * t)! Check: (e, t)*(e, -e t) = (e^2, e t - e t) = (+1, 0)! EXACT!
      Trace: 1/2 Tr(M(+1, t)) = cos(t); 1/2 Tr(M(-1, t)) = 0!
    """
    def omul(a, b_):
        return (a[0] * b_[0], b_[0] * a[1] + b_[1])

    def oinv(a):
        return (a[0], -a[0] * a[1])

    E = len(theta)
    th = theta.copy()
    eb = eps_bit.copy()
    for _ in range(n_sweeps):
        for e in range(E):
            # Compute staple list of O(2) elements A_k so U_p = U_e * A_k
            st_el = []
            for e1, s1, e2, s2, e3, s3 in staples[e]:
                u1 = (int(eb[e1]), float(th[e1]))
                if s1 < 0: u1 = oinv(u1)
                u2 = (int(eb[e2]), float(th[e2]))
                if s2 < 0: u2 = oinv(u2)
                u3 = (int(eb[e3]), float(th[e3]))
                if s3 < 0: u3 = oinv(u3)
                st_el.append(omul(omul(u1, u2), u3))

            def local_weight(ec, tc):
                tot = 0.0
                for ea, ta in st_el:
                    pe, pt = omul((ec, tc), (ea, ta))
                    if pe == 1:
                        tot += math.cos(pt)
                return b * tot

            cur_w = local_weight(int(eb[e]), float(th[e]))
            # Proposal 1: angle update
            prop_th = (th[e] + rng.normal(scale=min(math.pi, 1.5 / math.sqrt(max(b, 0.2))))) % (2 * math.pi)
            w1 = local_weight(int(eb[e]), prop_th)
            if w1 >= cur_w or rng.random() < math.exp(w1 - cur_w):
                th[e] = prop_th
                cur_w = w1
            # Proposal 2: Z_2 flip + fresh angle
            prop_e = -int(eb[e])
            prop_th2 = rng.random() * 2.0 * math.pi
            w2 = local_weight(prop_e, prop_th2)
            if w2 >= cur_w or rng.random() < math.exp(w2 - cur_w):
                eb[e] = prop_e
                th[e] = prop_th2
    return th, eb


def run_section_5():
    print("[Section 5] 3^4 side-by-side MC comparison: 4D SU(2) vs KT-1 (U(1)) vs KT-2 (TRUE O(2))...")
    rng = np.random.default_rng(505)
    L = 3; d = 4
    V, E, edges, plaqs, _, staples = build_lattice(L, d)
    bs = [0.5, 1.0, 2.0, 2.5, 4.0, 6.0, 20.0, 100.0]

    su2_rows = []
    U = np.tile(np.array([1.0, 0.0, 0.0, 0.0]), (E, 1))
    for b in bs:
        U = creutz_heatbath_su2(U, staples, b, rng, n_sweeps=45)
        D, mU, Ads = build_dU_and_mU(U, V, E, edges)
        Delta = D.T @ D
        eigs_Del = np.linalg.eigvalsh(Delta)
        Delta_inv = np.linalg.inv(Delta)
        Q_H = horizontal_basis_qr(D)
        dimH = Q_H.shape[1]
        H_kin, H_zee = build_wilson_hessian(U, E, plaqs, b=b)
        HW_H = Q_H.T @ (H_kin + H_zee) @ Q_H
        Hk_H = Q_H.T @ H_kin @ Q_H
        Hz_H = Q_H.T @ H_zee @ Q_H
        eigs_HW, vecs_HW = np.linalg.eigh(HW_H)
        eigs_Hk, vecs_Hk = np.linalg.eigh(Hk_H)
        eigs_Hz = np.linalg.eigvalsh(Hz_H)

        def eval_mode(X):
            dD, d2D = build_DX_Delta(Ads, X, V, edges)
            adX_QH = np.zeros((3 * E, dimH))
            for e in range(E):
                adX_QH[3*e:3*e+3, :] = ad_mat(X[3*e:3*e+3]) @ Q_H[3*e:3*e+3, :]
            L_X = mU @ adX_QH
            RA = 2.0 * float(np.sum((Delta_inv @ L_X) * L_X))
            M1 = Delta_inv @ dD
            RT = 0.25 * float(np.sum(M1 * M1.T))
            VFP = -0.5 * float(np.sum(Delta_inv * d2D.T)) + 0.5 * float(np.sum(M1 * M1.T))
            return RA, RT, VFP

        X_w = Q_H @ vecs_HW[:, 0]
        X_s = Q_H @ vecs_Hk[:, 0]
        Aw, Tw, Vw = eval_mode(X_w)
        As, Ts, Vs = eval_mode(X_s)
        row = {
            "b": b, "plaq": avg_plaq_su2(U, plaqs),
            "Del_min": float(eigs_Del[0]), "b_times_Del_min": b * float(eigs_Del[0]),
            "Hk_min": float(eigs_Hk[0]), "Hz_min": float(eigs_Hz[0]),
            "HW_min": float(eigs_HW[0]), "HW_4th": float(eigs_HW[3]), "HW_5th": float(eigs_HW[4]),
            "HW_num_neg": int(np.sum(eigs_HW < 0)),
            "worst_Ric_ON_A": Aw, "worst_Ric_ON_T": Tw, "worst_GeomBE": 2.0 + Aw + Tw,
            "worst_Hess_VFP": Vw, "worst_TOT_BE": 2.0 + Aw + Tw + float(eigs_HW[0]),
            "slow_Ric_ON_A": As, "slow_Ric_ON_T": Ts, "slow_GeomBE": 2.0 + As + Ts,
            "slow_Hess_VFP": Vs, "slow_HW": float(X_s @ (H_kin + H_zee) @ X_s),
        }
        su2_rows.append(row)
        print(f"  SU(2) b={b:5.1f}: <P>={row['plaq']:.4f} Del0={row['Del_min']:.4f} (b*Del0={row['b_times_Del_min']:.2f}) | GeomBE={row['worst_GeomBE']:.3f} HW0={row['HW_min']:+6.2f} (#neg={row['HW_num_neg']:2d}) TOT={row['worst_TOT_BE']:+6.2f}")

    # KT-1 (4D U(1)) & KT-2 (TRUE 4D O(2)) exact control verification on 3^4
    D_u1 = np.zeros((E, V))
    for e, (x, y, mu) in enumerate(edges):
        D_u1[e, x] += 1.0
        D_u1[e, y] -= 1.0
    Del_u1 = D_u1.T @ D_u1
    eigs_Del_u1 = np.linalg.eigvalsh(Del_u1)
    # Horizontal space of U(1): ker(D_u1^T) (dim E - (V - 1) = 324 - 80 = 244)
    u_d, s_d, vh_d = np.linalg.svd(D_u1.T, full_matrices=True)
    Q_H_u1 = vh_d[V - 1:, :].T

    u1_rows = []
    th_u1 = np.zeros(E)
    for b in [0.5, 1.0, 2.0, 4.0, 6.0]:
        th_u1 = mc_u1_3to4(th_u1, staples, b, rng, n_sweeps=50)
        # Plaquette cosines and Wilson Hessian on U(1): H_kin only (H_zee === 0!)
        H_u1 = np.zeros((E, E))
        p_sum = 0.0
        for e1, e2, e3, e4 in plaqs:
            tp = th_u1[e1] + th_u1[e2] - th_u1[e3] - th_u1[e4]
            cp = math.cos(tp)
            p_sum += cp
            es = [e1, e2, e3, e4]; sgn = [1.0, 1.0, -1.0, -1.0]
            for j in range(4):
                for k in range(4):
                    H_u1[es[j], es[k]] += b * cp * sgn[j] * sgn[k]
        eHW_u1 = np.linalg.eigvalsh(Q_H_u1.T @ H_u1 @ Q_H_u1)
        u1_rows.append({
            "b": b, "plaq": p_sum / len(plaqs),
            "Del_0": float(eigs_Del_u1[0]), "Del_1": float(eigs_Del_u1[1]),
            "Ric_A": 0.0, "Ric_ON_A": 0.0, "Ric_ON_T": 0.0, "Hess_VFP": 0.0, "H_zee": 0.0,
            "HW_min": float(eHW_u1[0]), "HW_5th": float(eHW_u1[4]),
            "HW_num_neg": int(np.sum(eHW_u1 < -1e-9)),
        })
        print(f"  U(1)  b={b:5.1f}: <P>={p_sum/len(plaqs):.4f} Del=[{eigs_Del_u1[0]:.1e},{eigs_Del_u1[1]:.4f}] | GeomBE=0.000 HW0={eHW_u1[0]:+6.3f} HW[4]={eHW_u1[4]:+6.3f} (#neg={int(np.sum(eHW_u1<-1e-9))})")

    o2_rows = []
    th_o2 = np.zeros(E)
    eb_o2 = np.ones(E, dtype=int)
    for b in [0.5, 1.0, 2.0, 4.0, 6.0]:
        th_o2, eb_o2 = mc_o2_3to4(th_o2, eb_o2, staples, b, rng, n_sweeps=60)
        # Covariant differential on O(2) continuous SO(2) gauge action: (d_U alpha)_e = alpha_x - eps_e * alpha_y
        # (independent of continuous angle theta_e => D_X Delta === 0, T === 0, Hess(V_FP) === 0, A === 0!)
        D_o2 = np.zeros((E, V))
        for e, (x, y, mu) in enumerate(edges):
            D_o2[e, x] += 1.0
            D_o2[e, y] -= float(eb_o2[e])
        eigs_Del_o2 = np.linalg.eigvalsh(D_o2.T @ D_o2)
        # Count frustrated Z_2 plaquettes
        n_vort = 0; p_sum = 0.0
        for e1, e2, e3, e4 in plaqs:
            pe = eb_o2[e1] * eb_o2[e2] * eb_o2[e3] * eb_o2[e4]
            if pe == -1:
                n_vort += 1
            else:
                # Compute exact O(2) product
                def omul(a, b_): return (a[0]*b_[0], b_[0]*a[1] + b_[1])
                def oinv(a): return (a[0], -a[0]*a[1])
                u1 = (int(eb_o2[e1]), float(th_o2[e1]))
                u2 = (int(eb_o2[e2]), float(th_o2[e2]))
                u3 = oinv((int(eb_o2[e3]), float(th_o2[e3])))
                u4 = oinv((int(eb_o2[e4]), float(th_o2[e4])))
                _, pt = omul(omul(u1, u2), omul(u3, u4))
                p_sum += math.cos(pt)
        o2_rows.append({
            "b": b, "plaq": p_sum / len(plaqs),
            "z2_vortex_plaq_frac": n_vort / len(plaqs),
            "Del_0": float(eigs_Del_o2[0]), "Del_1": float(eigs_Del_o2[1]),
            "Ric_A": 0.0, "Ric_ON_A": 0.0, "Ric_ON_T": 0.0, "Hess_VFP": 0.0, "H_zee": 0.0,
        })
        print(f"  O(2)  b={b:5.1f}: <P>={p_sum/len(plaqs):.4f} z2_vort={n_vort/len(plaqs):.4f} Del=[{eigs_Del_o2[0]:.4f},{eigs_Del_o2[1]:.4f}] | GeomBE=0.000 H_zee=0.000")

    return {"su2_3to4": su2_rows, "kt1_u1_3to4": u1_rows, "kt2_o2_3to4": o2_rows}


# ==============================================================================
# SECTION 6: Fast QR 4^4 UV Fluctuation-Shell Conditional Hessian & Polyakov No-Go
# ==============================================================================

def run_section_6():
    print("[Section 6] Fast QR 4^4 UV-shell conditional Hessian + Polyakov Diffusion-Rayleigh ceiling...")
    rng = np.random.default_rng(606)
    L = 4; d = 4
    V, E, edges, plaqs, _, staples = build_lattice(L, d)

    def idx4(c):
        return ((c[0] % L) * L + (c[1] % L)) * L * L + (c[2] % L) * L + (c[3] % L)

    def build_coarse_constraints(U):
        C_rows = []
        for x0 in range(2):
            for x1 in range(2):
                for x2 in range(2):
                    for x3 in range(2):
                        Xbase = [2*x0, 2*x1, 2*x2, 2*x3]
                        for mu in range(4):
                            row = np.zeros((3, 3 * E))
                            other = [nu for nu in range(4) if nu != mu]
                            for b0 in range(2):
                                for b1 in range(2):
                                    for b2 in range(2):
                                        c1 = list(Xbase)
                                        c1[other[0]] += b0; c1[other[1]] += b1; c1[other[2]] += b2
                                        c2 = list(c1); c2[mu] = (c2[mu] + 1) % L
                                        e1 = idx4(c1) * 4 + mu
                                        e2 = idx4(c2) * 4 + mu
                                        row[:, 3*e1:3*e1+3] += Ad_mat(qinv(U[e2]))
                                        row[:, 3*e2:3*e2+3] += np.eye(3)
                            C_rows.append(row)
        return np.vstack(C_rows)  # 192 x 3072

    uv_rows = []
    U = np.tile(np.array([1.0, 0.0, 0.0, 0.0]), (E, 1))
    for b in [2.0, 2.5, 3.0, 4.0, 6.0, 10.0, 20.0]:
        t0 = time.time()
        U = creutz_heatbath_su2(U, staples, b, rng, n_sweeps=30)
        D, _, _ = build_dU_and_mU(U, V, E, edges)
        C_blk = build_coarse_constraints(U)
        # Fast QR of D (3072 x 768) for Q_H (3072 x 2304), then QR of [D, C_blk.T] (3072 x 960) for Q_UV!
        Q_H = horizontal_basis_qr(D)
        # Project C_blk^T onto Q_H: M_c = Q_H^T @ C_blk^T (2304 x 192), QR gives UV complement inside Q_H!
        M_c = Q_H.T @ C_blk.T
        Qc_full, Rc = np.linalg.qr(M_c, mode="complete")
        rank_C = int(np.sum(np.abs(np.diag(Rc)) > 1e-8))
        Q_UV = Q_H @ Qc_full[:, rank_C:]

        H_kin, H_zee = build_wilson_hessian(U, E, plaqs, b=b)
        H_W = H_kin + H_zee
        e_full = np.linalg.eigvalsh(Q_H.T @ H_W @ Q_H)
        e_uv = np.linalg.eigvalsh(Q_UV.T @ H_W @ Q_UV)
        e_uv_k = np.linalg.eigvalsh(Q_UV.T @ H_kin @ Q_UV)
        row = {
            "b": b, "plaq": avg_plaq_su2(U, plaqs),
            "rank_C": rank_C, "dim_UV": int(Q_UV.shape[1]),
            "full_HW_min": float(e_full[0]), "full_HW_num_neg": int(np.sum(e_full < 0)),
            "uv_HW_min": float(e_uv[0]), "uv_HW_2nd": float(e_uv[1]),
            "uv_HW_num_neg": int(np.sum(e_uv < 0)),
            "uv_Hkin_min": float(e_uv_k[0]),
            "uv_HW_min_plus_GeomBE_inf": float(e_uv[0]) + 3.359200682773,
        }
        uv_rows.append(row)
        print(f"  4^4 b={b:4.1f} ({time.time()-t0:.1f}s): FULL HW0={row['full_HW_min']:+6.2f} (#neg={row['full_HW_num_neg']:3d}) | UV HW0={row['uv_HW_min']:+6.2f} (#neg={row['uv_HW_num_neg']:3d}, +3.36=>{row['uv_HW_min_plus_GeomBE_inf']:+6.2f}) | UV Hk0={row['uv_Hkin_min']:+6.2f}")

    # Polyakov-loop Diffusion-Rayleigh ceiling on 4^4
    poly_rows = []
    for b in [1.0, 2.0, 2.5, 4.0, 6.0, 20.0]:
        U_p = np.tile(np.array([1.0, 0.0, 0.0, 0.0]), (E, 1))
        U_p = creutz_heatbath_su2(U_p, staples, b, rng, n_sweeps=40)
        pbar2s = []; grad2s = []
        for _ in range(80):
            U_p = creutz_heatbath_su2(U_p, staples, b, rng, n_sweeps=2)
            Ps = []
            for x1 in range(L):
                for x2 in range(L):
                    for x3 in range(L):
                        W = np.array([1.0, 0.0, 0.0, 0.0])
                        for x0 in range(L):
                            W = qmul(W, U_p[idx4([x0, x1, x2, x3]) * 4 + 0])
                        Ps.append(W[0])
            Ps = np.array(Ps)
            pbar = float(np.mean(Ps))
            pbar2s.append(pbar * pbar)
            grad2s.append(float(np.mean(1.0 - Ps * Ps)) / (L**2))
        Ep2 = float(np.mean(pbar2s))
        Eg2 = float(np.mean(grad2s))
        ratio = Eg2 / Ep2
        poly_rows.append({
            "b": b, "E_Pbar2": Ep2, "E_grad_Pbar2": Eg2,
            "lambda1_upper_bound": ratio,
        })
        print(f"  Polyakov 4^4 b={b:4.1f}: E[Pbar^2]={Ep2:.5f}, E[|grad Pbar|^2]={Eg2:.5f} => lambda_1(L_M) <= {ratio:.5f}")

    return {"uv_shell_4to4": uv_rows, "polyakov_rayleigh_4to4": poly_rows}


def main():
    t_start = time.time()
    out = {
        "meta": {
            "script": "mechanism_hunt1_oneill_fp_orbit_space.py",
            "has_flint": HAS_FLINT,
            "convention": "SU(2) unit-S^3 metric (e_a = i sigma_a, Ric_{S^3}=+2, S_W = b sum_p (1 - 1/2 Tr U_p), b = beta = 4/g_0^2)",
        },
        "section_1_finite_diff_identities": run_section_1(),
        "section_2_exact_watson_and_vfp_asymptotics": run_section_2(),
        "section_3_plaquette_laplacian_bound": run_section_3(),
        "section_4_full_matrix_geom_be_2to4": run_section_4(),
        "section_5_thermal_scaling_3to4_and_controls": run_section_5(),
        "section_6_uv_shell_4to4_and_polyakov_nogo": run_section_6(),
        "elapsed_sec": None,
    }
    out["elapsed_sec"] = time.time() - t_start
    with open(OUT_JSON, "w") as f:
        json.dump(out, f, indent=2)
    print(f"\nALL CHECKS PASSED. Wrote {OUT_JSON} in {out['elapsed_sec']:.1f}s.")


if __name__ == "__main__":
    main()
