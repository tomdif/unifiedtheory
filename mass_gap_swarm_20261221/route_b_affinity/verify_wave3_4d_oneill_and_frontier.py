#!/usr/bin/env python3
"""
Verification script for Route B Wave 3 Attack:
1. Exact 4D Wilson plaquette Hessian on (S^3)^E verified against finite differences
   and gauge invariance.
2. Theorem W3-1A: Exact block-diagonal O'Neill sum identity
      Q_A + Q_T == P_H (oplus_e (Tr(M_e) I_3 - M_e)) P_H,  M_e = (M_U G M_U^T)_{ee}
   verified to ~1e-15 across C_4, Q_3, Q_4, T(3,3,3), T(2,2,2,2).
3. Theorem W3-1B: Universal volume-uniform O'Neill curvature floor
      M_e >= (2/(d-1)) I_3  =>  2I + 2Q_A + Q_T >= (2 + 4/(d-1)) I + Q_A
   verified on Q_3 (d=3), Q_4 (d=4), T(3,3,3) (d=6), and SIMPLE 4D torus T(3,3,3,3) (d=8, floor 18/7),
   plus exact 1-plaquette threshold b_1p* = 3*sqrt(3) = 5.1961524 (10.39x naive 0.5).
4. Theorem W3-1C: Universal Z_2-vortex / ALL-ANTI(-I) cone-tip shielding
   (complementary eps^{-2} divergence of 2Q_A on angular modes and Q_T on radial mode)
   and adversarial worst-case b_ON on Q_3, Q_4, T_2^4 + Metropolis non-convexity & fine-mode checks
   + exact comparison against U(1) / O(2) (where 2I + 2Q_A + Q_T === 0).
5. Theorem W3-2A & Obstruction W3-2B: Jeffreys-Hellinger affinity bound 1 - A <= J/8
   (plus counterexample to A >= exp(-J/8)), WILSON_SWAP_COUPLING Eq. (13) sharpening
   for 1 fair sign, 3 spatial Polyakov signs, and median-centered 0++ glueball sign
   against Agent 1's Theorem 1A (0.93680) and Theorem 1B thresholds.
6. Theorems W3-2C & W3-2D: Optimal two-period self-sharpening of WILSON_SLAB_PERIODS
   Eq. (1)-(2) with a* in {sqrt(P_L), 1}, buffered vs unbuffered block-sum Y_q UV suppression,
   and 4D lattice Maxwell vs massive scalar purity P_L on (L,L,L,L) vs (L,2L,2L,2L).
"""

import json
import time
from math import asin, cos, exp, log, pi, sin, sqrt
from pathlib import Path
import numpy as np
from scipy.optimize import brentq


# ---------------------------------------------------------------------------
# Standard Hamilton Quaternion / SU(2) = S^3 Utilities
# ---------------------------------------------------------------------------

def qmul(a, b):
    w1, x1, y1, z1 = a
    w2, x2, y2, z2 = b
    return np.array([
        w1 * w2 - x1 * x2 - y1 * y2 - z1 * z2,
        w1 * x2 + x1 * w2 + y1 * z2 - z1 * y2,
        w1 * y2 - x1 * z2 + y1 * w2 + z1 * x2,
        w1 * z2 + x1 * y2 - y1 * x2 + z1 * w2,
    ])


def qinv(a):
    return np.array([a[0], -a[1], -a[2], -a[3]])


def qexp(v):
    th = float(np.linalg.norm(v))
    if th < 1e-12:
        return np.array([1.0 - 0.5 * th * th, v[0], v[1], v[2]])
    return np.array([cos(th), *(sin(th) / th * v)])


def ad_rot(q):
    w, x, y, z = q
    return np.array([
        [1 - 2 * (y * y + z * z), 2 * (x * y - z * w),     2 * (x * z + y * w)],
        [2 * (x * y + z * w),     1 - 2 * (x * x + z * z), 2 * (y * z - x * w)],
        [2 * (x * z - y * w),     2 * (y * z + x * w),     1 - 2 * (x * x + y * y)],
    ])


# ---------------------------------------------------------------------------
# Lattice Builders
# ---------------------------------------------------------------------------

def build_hypercube(dim):
    V = 1 << dim
    edges, em, dirs = [], {}, []
    for v in range(V):
        for mu in range(dim):
            if ((v >> mu) & 1) == 0:
                w = v | (1 << mu)
                em[(v, w)] = len(edges)
                edges.append((v, w))
                dirs.append(mu)
    plaqs = []
    for v in range(V):
        for mu in range(dim):
            if ((v >> mu) & 1) != 0:
                continue
            for nu in range(mu + 1, dim):
                if ((v >> nu) & 1) != 0:
                    continue
                vm = v | (1 << mu)
                vn = v | (1 << nu)
                vmn = vm | (1 << nu)
                plaqs.append([
                    (em[(v, vm)], 1),
                    (em[(vm, vmn)], 1),
                    (em[(vn, vmn)], -1),
                    (em[(v, vn)], -1),
                ])
    return V, edges, plaqs, dirs


def build_torus(shape):
    dim = len(shape)
    V = int(np.prod(shape))
    strides = [1] * dim
    for d in range(dim - 2, -1, -1):
        strides[d] = strides[d + 1] * shape[d + 1]

    def idx(c):
        return sum((c[d] % shape[d]) * strides[d] for d in range(dim))

    def cof(v):
        return [(v // strides[d]) % shape[d] for d in range(dim)]

    edges, eidx, dirs = [], {}, []
    for v in range(V):
        c = cof(v)
        for mu in range(dim):
            c2 = list(c)
            c2[mu] = (c2[mu] + 1) % shape[mu]
            eidx[(v, mu)] = len(edges)
            edges.append((v, idx(c2)))
            dirs.append(mu)
    plaqs = []
    for v in range(V):
        c = cof(v)
        for mu in range(dim):
            cm = list(c)
            cm[mu] = (cm[mu] + 1) % shape[mu]
            vm = idx(cm)
            for nu in range(mu + 1, dim):
                cn = list(c)
                cn[nu] = (cn[nu] + 1) % shape[nu]
                vn = idx(cn)
                plaqs.append([
                    (eidx[(v, mu)], 1),
                    (eidx[(vm, nu)], 1),
                    (eidx[(vn, mu)], -1),
                    (eidx[(v, nu)], -1),
                ])
    return V, edges, plaqs, dirs


# ---------------------------------------------------------------------------
# Exact Wilson Hessian & O'Neill Operators
# ---------------------------------------------------------------------------

def plaquette_hessian_A(E, plaquettes, U_list):
    H = np.zeros((3 * E, 3 * E))
    for pl in plaquettes:
        steps = [U_list[ei] if s == 1 else qinv(U_list[ei]) for ei, s in pl]
        U_p = np.array([1.0, 0.0, 0.0, 0.0])
        for st in steps:
            U_p = qmul(U_p, st)
        R = [None] * 4
        R[3] = np.array([1.0, 0.0, 0.0, 0.0])
        for j in (2, 1, 0):
            R[j] = qmul(steps[j + 1], R[j + 1])
        M = []
        for j, (ei, s) in enumerate(pl):
            Rinv_rot = ad_rot(qinv(R[j]))
            M.append((ei, Rinv_rot if s == 1 else -Rinv_rot @ ad_rot(U_list[ei])))
        wp, vp = U_p[0], U_p[1:]
        S_vp = np.array([
            [0.0, vp[2], -vp[1]],
            [-vp[2], 0.0, vp[0]],
            [vp[1], -vp[0], 0.0],
        ])
        for j in range(4):
            ej, Mj = M[j]
            for k in range(4):
                ek, Mk = M[k]
                block = wp * (Mj.T @ Mk)
                if j < k:
                    block = block + (Mj.T @ S_vp @ Mk)
                elif j > k:
                    block = block + (Mk.T @ S_vp @ Mj).T
                H[3 * ej:3 * ej + 3, 3 * ek:3 * ek + 3] += block
    return 0.5 * (H + H.T)


def compute_oneill_exact(V, edges, U_list, include_direct_QT=False):
    E = len(edges)
    dU = np.zeros((3 * E, 3 * V))
    MU = np.zeros((3 * E, 3 * V))
    Ad_inv = [ad_rot(qinv(q)) for q in U_list]
    for ei, (v, w) in enumerate(edges):
        dU[3 * ei:3 * ei + 3, 3 * v:3 * v + 3] += Ad_inv[ei]
        dU[3 * ei:3 * ei + 3, 3 * w:3 * w + 3] -= np.eye(3)
        MU[3 * ei:3 * ei + 3, 3 * v:3 * v + 3] += Ad_inv[ei]
        MU[3 * ei:3 * ei + 3, 3 * w:3 * w + 3] += np.eye(3)

    U_svd, S_svd, Vt_svd = np.linalg.svd(dU, full_matrices=True)
    rank_V = int(np.sum(S_svd > 1e-10))
    H_basis = U_svd[:, rank_V:]
    dim_V, dim_H = rank_V, H_basis.shape[1]
    xi_basis = (Vt_svd[:rank_V, :].T) / S_svd[:rank_V]
    G = xi_basis @ xi_basis.T

    # Closed-form block-diagonal W_full for Q_A + Q_T (Theorem W3-1A)
    W_full = np.zeros((3 * E, 3 * E))
    min_Me = 1e9
    for ei, (v, w) in enumerate(edges):
        R = Ad_inv[ei]
        Gvv = G[3 * v:3 * v + 3, 3 * v:3 * v + 3]
        Gww = G[3 * w:3 * w + 3, 3 * w:3 * w + 3]
        Gvw = G[3 * v:3 * v + 3, 3 * w:3 * w + 3]
        Me = R @ Gvv @ R.T + Gww + R @ Gvw + (R @ Gvw).T
        Me = 0.5 * (Me + Me.T)
        min_Me = min(min_Me, float(np.linalg.eigvalsh(Me)[0]))
        W_full[3 * ei:3 * ei + 3, 3 * ei:3 * ei + 3] = np.trace(Me) * np.eye(3) - Me
    W_hor = 0.5 * (H_basis.T @ W_full @ H_basis + (H_basis.T @ W_full @ H_basis).T)

    # Exact Q_A
    C = 0.5 * (xi_basis.T @ MU.T)
    H_3d = H_basis.reshape(E, 3, dim_H)
    Q_A = np.zeros((dim_H, dim_H))
    for j in range(dim_H):
        Y = H_3d[:, :, j]
        br = (2.0 * np.cross(Y[:, :, None], H_3d, axis=1)).reshape(3 * E, dim_H)
        Mj = C @ br
        Q_A += Mj.T @ Mj
    Q_A = 0.5 * (Q_A + Q_A.T)

    if include_direct_QT:
        ad_xi = np.zeros((dim_V, E, 3))
        w_xi = np.zeros((dim_V, E, 3))
        for a in range(dim_V):
            xa = xi_basis[:, a].reshape(V, 3)
            for ei, (v, w) in enumerate(edges):
                ad_xi[a, ei] = Ad_inv[ei] @ xa[v]
                w_xi[a, ei] = xa[w]
        Q_T = np.zeros((dim_H, dim_H))
        for a in range(dim_V):
            t_ab = (
                np.cross(w_xi[a:], ad_xi[a][None, :, :], axis=2)
                + np.cross(w_xi[a][None, :, :], ad_xi[a:], axis=2)
            )
            proj = t_ab.reshape(-1, 3 * E) @ H_basis
            Q_T += np.outer(proj[0], proj[0])
            if proj.shape[0] > 1:
                Q_T += 2.0 * (proj[1:].T @ proj[1:])
        Q_T = 0.5 * (Q_T + Q_T.T)
    else:
        Q_T = W_hor - Q_A

    return dim_H, dim_V, H_basis, Q_A, Q_T, W_hor, min_Me, S_svd


def b_crit_from_K0_H(K0, H_hor):
    L = np.linalg.cholesky(K0)
    Linv = np.linalg.inv(L)
    M = Linv @ (-H_hor) @ Linv.T
    M = 0.5 * (M + M.T)
    mg = float(np.max(np.linalg.eigvalsh(M)))
    return (1.0 / mg) if mg > 0 else float("inf")


def build_coarse_nullspace(V, edges, dirs, U_list, H_basis):
    adj = [[] for _ in range(V)]
    for ei, (v, w) in enumerate(edges):
        adj[v].append((w, ei, 1))
        adj[w].append((v, ei, -1))
    pt = [None] * V
    pt[0] = np.array([1.0, 0.0, 0.0, 0.0])
    queue = [0]
    while queue:
        u = queue.pop(0)
        for nxt, ei, s in adj[u]:
            if pt[nxt] is None:
                step = U_list[ei] if s == 1 else qinv(U_list[ei])
                pt[nxt] = qmul(pt[u], step)
                queue.append(nxt)
    C_c = np.zeros((12, 3 * len(edges)))
    for ei, (v, w) in enumerate(edges):
        mu = dirs[ei]
        C_c[3 * mu:3 * mu + 3, 3 * ei:3 * ei + 3] = ad_rot(pt[w])
    M_c = C_c @ H_basis
    _, S_c, Vt_c = np.linalg.svd(M_c, full_matrices=True)
    r_c = int(np.sum(S_c > 1e-10))
    return Vt_c[r_c:, :].T


def metropolis_samples(E, plaqs, b, n_therm=40, n_samples=10, sep=4, seed=42):
    rng = np.random.default_rng(seed)
    inc = [[] for _ in range(E)]
    for pi, pl in enumerate(plaqs):
        for ei, _ in pl:
            inc[ei].append(pi)
    U = [q / np.linalg.norm(q) for q in rng.normal(size=(E, 4))]

    def loc_S(ei):
        s_val = 0.0
        for pi in inc[ei]:
            pl = plaqs[pi]
            u0 = U[pl[0][0]] if pl[0][1] == 1 else qinv(U[pl[0][0]])
            u1 = U[pl[1][0]] if pl[1][1] == 1 else qinv(U[pl[1][0]])
            u2 = U[pl[2][0]] if pl[2][1] == 1 else qinv(U[pl[2][0]])
            u3 = U[pl[3][0]] if pl[3][1] == 1 else qinv(U[pl[3][0]])
            s_val += 1.0 - qmul(qmul(qmul(u0, u1), u2), u3)[0]
        return s_val

    step = min(1.5, 1.5 / sqrt(max(b, 0.25)))
    samps = []
    for sw in range(n_therm + n_samples * sep):
        for ei in range(E):
            old_u = U[ei]
            old_s = loc_S(ei)
            cand = qmul(old_u, qexp(step * rng.normal(size=3)))
            cand /= np.linalg.norm(cand)
            U[ei] = cand
            new_s = loc_S(ei)
            if new_s > old_s and rng.random() > exp(-b * (new_s - old_s)):
                U[ei] = old_u
        if sw >= n_therm and (sw - n_therm) % sep == 0:
            samps.append([u.copy() for u in U])
    return samps


# ---------------------------------------------------------------------------
# Test Suites
# ---------------------------------------------------------------------------

def test_hessian_and_exact_identity():
    rng = np.random.default_rng(42)
    # 1. Finite-difference Hessian verification
    U_t = [q / np.linalg.norm(q) for q in rng.normal(size=(4, 4))]
    pl_t = [[(0, 1), (1, 1), (2, -1), (3, -1)]]
    H_ana = plaquette_hessian_A(4, pl_t, U_t)
    X = rng.normal(size=12)
    eps = 1e-4

    def S_f(Ul):
        u = np.array([1.0, 0.0, 0.0, 0.0])
        for ei, s in pl_t[0]:
            u = qmul(u, Ul[ei] if s == 1 else qinv(Ul[ei]))
        return 1.0 - u[0]

    Up = [qmul(U_t[i], qexp(eps * X[3 * i:3 * i + 3])) for i in range(4)]
    Um = [qmul(U_t[i], qexp(-eps * X[3 * i:3 * i + 3])) for i in range(4)]
    fd = (S_f(Up) - 2.0 * S_f(U_t) + S_f(Um)) / (eps ** 2)
    ana = float(X @ H_ana @ X)
    fd_err = abs(ana - fd)
    assert fd_err < 1e-6, fd_err

    # 2. Exact Q_A + Q_T === W_hor identity (Theorem W3-1A) and floor (Theorem W3-1B)
    id_rows = []
    geoms = [
        ("C4 (d=2)", 4, [(0, 1), (1, 2), (2, 3), (3, 0)], 2, True, False),
        ("Q3 (d=3)", *build_hypercube(3)[:2], 3, True, True),
        ("Q4 (d=4)", *build_hypercube(4)[:2], 4, True, True),
        ("T(3,3,3) (d=6)", *build_torus((3, 3, 3))[:2], 6, True, True),
        ("T(2,2,2,2) (d=8)", *build_torus((2, 2, 2, 2))[:2], 8, False, True),
    ]
    for name, V, edges, d_reg, simple, invertible in geoms:
        E = len(edges)
        Ul = [q / np.linalg.norm(q) for q in rng.normal(size=(E, 4))]
        dH, dV, _, Q_A, Q_T, W_hor, min_Me, _ = compute_oneill_exact(
            V, edges, Ul, include_direct_QT=True
        )
        max_err = float(np.max(np.abs((Q_A + Q_T) - W_hor)))
        assert max_err < 1e-12, (name, max_err)
        min_sum = float(np.linalg.eigvalsh(Q_A + Q_T)[0])
        min_K0 = float(np.linalg.eigvalsh(2.0 * np.eye(dH) + 2.0 * Q_A + Q_T)[0])
        floor_Me = (2.0 / (d_reg - 1)) if simple else (2.0 / d_reg)
        floor_K0 = 2.0 + 2.0 * floor_Me
        if invertible:
            assert min_Me >= floor_Me - 1e-12, (name, min_Me, floor_Me)
        assert 2.0 + min_sum >= floor_K0 - 1e-12, (name, 2.0 + min_sum, floor_K0)
        id_rows.append({
            "geometry": name,
            "V": V, "E": E, "dimH": dH, "dimV": dV,
            "identity_max_err": float(f"{max_err:.2e}"),
            "min_Me": round(min_Me, 6),
            "analytic_floor_Me": round(floor_Me, 6),
            "min_2_plus_QA_QT": round(2.0 + min_sum, 6),
            "analytic_floor_K0": round(floor_K0, 6),
            "min_2_plus_2QA_QT": round(min_K0, 6),
        })

    # 3. Simple 4D torus T(3,3,3,3) (V=81, E=324, d=8): fast exact block-diagonal floor check!
    V3, e3, _, _ = build_torus((3, 3, 3, 3))
    E3 = len(e3)
    U3 = [q / np.linalg.norm(q) for q in rng.normal(size=(E3, 4))]
    Delta0 = np.zeros((3 * V3, 3 * V3))
    Ad_inv = [ad_rot(qinv(q)) for q in U3]
    for ei, (v, w) in enumerate(e3):
        R = Ad_inv[ei]
        Delta0[3 * v:3 * v + 3, 3 * v:3 * v + 3] += np.eye(3)
        Delta0[3 * w:3 * w + 3, 3 * w:3 * w + 3] += np.eye(3)
        Delta0[3 * v:3 * v + 3, 3 * w:3 * w + 3] -= R.T
        Delta0[3 * w:3 * w + 3, 3 * v:3 * v + 3] -= R
    G3 = np.linalg.inv(Delta0)
    min_Me3, min_We3 = 1e9, 1e9
    for ei, (v, w) in enumerate(e3):
        R = Ad_inv[ei]
        Me = (
            R @ G3[3 * v:3 * v + 3, 3 * v:3 * v + 3] @ R.T
            + G3[3 * w:3 * w + 3, 3 * w:3 * w + 3]
            + R @ G3[3 * v:3 * v + 3, 3 * w:3 * w + 3]
            + (R @ G3[3 * v:3 * v + 3, 3 * w:3 * w + 3]).T
        )
        Me = 0.5 * (Me + Me.T)
        min_Me3 = min(min_Me3, float(np.linalg.eigvalsh(Me)[0]))
        min_We3 = min(min_We3, float(np.linalg.eigvalsh(np.trace(Me) * np.eye(3) - Me)[0]))
    assert min_Me3 >= 2.0 / 7.0 - 1e-12
    assert 2.0 + min_We3 >= 18.0 / 7.0 - 1e-12

    # 4. Exact 1-plaquette threshold b_1p* = 3*sqrt(3)
    b_1p_exact = 3.0 * sqrt(3.0)
    cs = np.linspace(-0.9999, 0.9999, 20001)
    min_at_crit = float(np.min(8.0 / (1.0 - cs ** 2) + 4.0 * b_1p_exact * cs))
    assert abs(min_at_crit) < 1e-6, min_at_crit

    return {
        "hessian_fd_err": float(f"{fd_err:.2e}"),
        "exact_1p_b_crit": round(b_1p_exact, 8),
        "exact_1p_jump_over_naive": round(b_1p_exact / 0.5, 4),
        "block_diagonal_identity": id_rows,
        "T3333_simple_4d_torus": {
            "V": V3, "E": E3, "d": 8,
            "min_Me": round(min_Me3, 6),
            "floor_Me_2_over_7": round(2.0 / 7.0, 6),
            "min_2_plus_We": round(2.0 + min_We3, 6),
            "floor_18_over_7": round(18.0 / 7.0, 6),
            "unconditional_b_LSI_3_over_28": round(3.0 / 28.0, 6),
            "naive_b_LSI_1_over_12": round(1.0 / 12.0, 6),
        },
    }


def test_cone_tip_shielding_and_geometries():
    rng = np.random.default_rng(101)
    shield_rows = []
    for name, geom in [
        ("Q3", build_hypercube(3)),
        ("Q4", build_hypercube(4)),
        ("T4_2", build_torus((2, 2, 2, 2))),
    ]:
        V, edges, plaqs, _ = geom
        E = len(edges)
        U_aa = []
        for v, w in edges:
            if name.startswith("Q"):
                mu = int(round(np.log2(w ^ v)))
                sgn = -1.0 if (bin(v & ((1 << mu) - 1)).count("1") % 2 == 1) else 1.0
            else:
                cv = [(v >> (3 - d)) & 1 for d in range(4)]
                cw = [(w >> (3 - d)) & 1 for d in range(4)]
                mu = [d for d in range(4) if cv[d] != cw[d]][0]
                sgn = -1.0 if (sum(cv[:mu]) % 2 == 1) else 1.0
            U_aa.append(np.array([sgn, 0.0, 0.0, 0.0]))
        # Verify ALL plaquettes == -I
        for pl in plaqs:
            up = np.array([1.0, 0.0, 0.0, 0.0])
            for ei, s in pl:
                up = qmul(up, U_aa[ei] if s == 1 else qinv(U_aa[ei]))
            assert abs(up[0] + 1.0) < 1e-12

        eps_rows = {}
        for eps in (1e-3, 1e-1, 0.3):
            Up = [qmul(U_aa[i], qexp(eps * rng.normal(size=3))) for i in range(E)]
            Up = [q / np.linalg.norm(q) for q in Up]
            dH, _, Hb, QA, QT, W_hor, _, _ = compute_oneill_exact(V, edges, Up, include_direct_QT=False)
            K0 = 2.0 * np.eye(dH) + W_hor + QA
            H_A = plaquette_hessian_A(E, plaqs, Up)
            H_hor = 0.5 * (Hb.T @ H_A @ Hb + (Hb.T @ H_A @ Hb).T)
            min_K0 = float(np.linalg.eigvalsh(K0)[0])
            min_2QA = float(np.linalg.eigvalsh(2.0 * QA)[0])
            min_QT = float(np.linalg.eigvalsh(QT)[0])
            min_H = float(np.linalg.eigvalsh(H_hor)[0])
            b_ON = b_crit_from_K0_H(K0, H_hor)
            b_no = 2.0 / (-min_H)
            if eps == 1e-3:
                assert min_K0 > 1e4, (name, min_K0)  # Cone-tip shielding blowup!
                assert b_ON > 1e3, (name, b_ON)
            eps_rows[f"eps={eps}"] = {
                "min_2QA": round(min_2QA, 4),
                "min_QT": round(min_QT, 4),
                "min_K0": round(min_K0, 3),
                "min_Hhor": round(min_H, 4),
                "b_noON": round(b_no, 4),
                "b_ON": round(b_ON, 4),
            }
        shield_rows.append({"geometry": name, "ALL_ANTI_perturbation": eps_rows})

    # Fast Metropolis scan on Q4 (full & fine modes, n=12) and T4_2 (n=6) across key b values
    V4, e4, p4, d4 = build_hypercube(4)
    E4 = len(e4)
    q4_scan = []
    for b in (0.3, 0.5, 0.815, 1.0, 1.5, 2.0, 2.5, 3.0):
        samps = metropolis_samples(E4, p4, b, n_therm=35, n_samples=12, sep=3, seed=int(1000 * b) + 32)
        n_nA = n_no = n_ON = n_fON = 0
        m_no, m_ON, m_fON = [], [], []
        for U in samps:
            dH, _, Hb, QA, _, W_hor, _, _ = compute_oneill_exact(V4, e4, U)
            H_A = plaquette_hessian_A(E4, p4, U)
            H_hor = 0.5 * (Hb.T @ H_A @ Hb + (Hb.T @ H_A @ Hb).T)
            K_no = 2.0 * np.eye(dH) + b * H_hor
            K_ON = 2.0 * np.eye(dH) + W_hor + QA + b * H_hor
            F_sub = build_coarse_nullspace(V4, e4, d4, U, Hb)
            l_nA = float(np.linalg.eigvalsh(2.0 * np.eye(3 * E4) + b * H_A)[0])
            l_no = float(np.linalg.eigvalsh(K_no)[0])
            l_ON = float(np.linalg.eigvalsh(K_ON)[0])
            l_fON = float(np.linalg.eigvalsh(F_sub.T @ K_ON @ F_sub)[0])
            if l_nA <= 0: n_nA += 1
            if l_no <= 0: n_no += 1
            if l_ON <= 0: n_ON += 1
            if l_fON <= 0: n_fON += 1
            m_no.append(l_no); m_ON.append(l_ON); m_fON.append(l_fON)
        if b <= 1.0:
            assert n_ON == 0, (b, n_ON)
        if b == 0.815:
            assert n_nA == 12 and n_ON == 0
        q4_scan.append({
            "b": b,
            "frac_naive_neg": round(n_nA / 12.0, 4),
            "frac_hor_noON_neg": round(n_no / 12.0, 4),
            "frac_full_ON_neg": round(n_ON / 12.0, 4),
            "frac_fine_ON_neg": round(n_fON / 12.0, 4),
            "mean_lmin_noON": round(float(np.mean(m_no)), 4),
            "mean_lmin_ON": round(float(np.mean(m_ON)), 4),
            "mean_lmin_fine_ON": round(float(np.mean(m_fON)), 4),
        })

    Vt, et, pt, _ = build_torus((2, 2, 2, 2))
    Et = len(et)
    t4_scan = []
    for b in (0.2, 0.3, 0.4, 0.5, 0.815, 1.5, 2.5):
        samps = metropolis_samples(Et, pt, b, n_therm=30, n_samples=5, sep=3, seed=int(1000 * b) + 64)
        n_nA = n_no = n_ON = 0
        m_no, m_ON = [], []
        for U in samps:
            dH, _, Hb, QA, _, W_hor, _, _ = compute_oneill_exact(Vt, et, U)
            H_A = plaquette_hessian_A(Et, pt, U)
            H_hor = 0.5 * (Hb.T @ H_A @ Hb + (Hb.T @ H_A @ Hb).T)
            l_nA = float(np.linalg.eigvalsh(2.0 * np.eye(3 * Et) + b * H_A)[0])
            l_no = float(np.linalg.eigvalsh(2.0 * np.eye(dH) + b * H_hor)[0])
            l_ON = float(np.linalg.eigvalsh(2.0 * np.eye(dH) + W_hor + QA + b * H_hor)[0])
            if l_nA <= 0: n_nA += 1
            if l_no <= 0: n_no += 1
            if l_ON <= 0: n_ON += 1
            m_no.append(l_no); m_ON.append(l_ON)
        if b == 0.3:
            assert n_nA == 5 and n_ON == 0
        if b == 0.815:
            assert n_ON == 5  # Honest ceiling: bare periodic T4_2 does NOT cross 0.815!
        t4_scan.append({
            "b": b,
            "frac_naive_neg": round(n_nA / 5.0, 4),
            "frac_hor_noON_neg": round(n_no / 5.0, 4),
            "frac_full_ON_neg": round(n_ON / 5.0, 4),
            "mean_lmin_noON": round(float(np.mean(m_no)), 4),
            "mean_lmin_ON": round(float(np.mean(m_ON)), 4),
        })

    return {
        "cone_tip_shielding": shield_rows,
        "Q4_metropolis_scan": q4_scan,
        "T4_2_metropolis_scan": t4_scan,
    }


def test_swap_coupling_and_jeffreys():
    def eq13_bound(p_vec, q_vec, I0):
        p = np.asarray(p_vec, dtype=float)
        q = np.asarray(q_vec, dtype=float)
        mask = p > 0
        p, q = p[mask], q[mask]
        c = np.log(p / q)
        I_c = float(np.sum(p * c))
        if I0 < I_c - 1e-14:
            return None
        if I0 <= I_c + 1e-14:
            return float(np.sum(np.sqrt(p * q)))
        lam = brentq(
            lambda l: float(np.sum(p * np.maximum(c, l))) - I0,
            float(np.min(c)) - 1.0,
            max(float(np.max(c)), I0) + 1.0,
            xtol=1e-14,
        )
        return float(np.sum(p * np.exp(-0.5 * np.maximum(c, lam))))

    # 1. Exact check of Jeffreys-Hellinger bound A >= 1 - J/8 and counterexample to A >= exp(-J/8)
    rng = np.random.default_rng(2026)
    min_lin = 1e9
    for _ in range(3000):
        k = int(rng.integers(2, 10))
        a = rng.exponential(scale=rng.choice([0.1, 1.0, 5.0]), size=k)
        b = rng.exponential(scale=rng.choice([0.1, 1.0, 5.0]), size=k)
        p, q = a / np.sum(a), b / np.sum(b)
        A = float(np.sum(np.sqrt(p * q)))
        J = float(np.sum((p - q) * np.log(p / q)))
        min_lin = min(min_lin, A - (1.0 - J / 8.0))
    assert min_lin >= -1e-13

    # Explicit counterexample to A >= exp(-J/8)
    p_cx = np.array([0.99, 0.01])
    q_cx = np.array([0.01, 0.99])
    A_cx = float(np.sum(np.sqrt(p_cx * q_cx)))
    J_cx = float(np.sum((p_cx - q_cx) * np.log(p_cx / q_cx)))
    assert A_cx < exp(-J_cx / 8.0) - 0.1  # Strict counterexample!

    # 2. Agent 1 threshold table with Eq. (13) (1-sign, 3-sign, Jeffreys)
    rows = []
    for label, tau in [
        ("Agent1_Thm1A_0.93680", 0.93680),
        ("Repo_target_0.93690", 0.93690),
        ("Agent1_Thm1B_0.94650", 0.94650),
        ("Agent1_Thm1B_0.95000", 0.95000),
        ("Agent1_Thm1B_0.95500", 0.95500),
    ]:
        I_plain = -0.5 * log(tau)
        A_req = tau ** 0.25
        delta_opt = sqrt(A_req ** 2 * (1.0 - A_req ** 2))
        s_opt = 0.5 + delta_opt
        I_1opt = s_opt * log(2.0 * s_opt) + (1.0 - s_opt) * log(2.0 * (1.0 - s_opt))
        I_1s60 = brentq(
            lambda I: eq13_bound([0.6, 0.4], [0.5, 0.5], I) - A_req,
            0.6 * log(1.2) + 0.4 * log(0.8), 0.2, xtol=1e-13,
        )
        p3_58 = [0.58 ** 3, 3 * 0.58 ** 2 * 0.42, 3 * 0.58 * 0.42 ** 2, 0.42 ** 3]
        q3 = [1 / 8, 3 / 8, 3 / 8, 1 / 8]
        I_3c58 = sum(pj * log(pj / qj) for pj, qj in zip(p3_58, q3))
        I_3s58 = brentq(lambda I: eq13_bound(p3_58, q3, I) - A_req, I_3c58, 0.2, xtol=1e-13)
        I_jeff_sym = 4.0 * (1.0 - A_req)
        assert I_1s60 > I_plain and I_3s58 > I_1s60 and I_1opt > I_3s58
        rows.append({
            "threshold": label, "tau": tau,
            "I0_plain": round(I_plain, 6),
            "I0_1sign_s060": round(I_1s60, 6),
            "gain_1sign_s060_pct": round((I_1s60 / I_plain - 1.0) * 100.0, 2),
            "I0_3sign_s058": round(I_3s58, 6),
            "gain_3sign_s058_pct": round((I_3s58 / I_plain - 1.0) * 100.0, 2),
            "s_opt_1sign": round(s_opt, 5),
            "I0_1sign_opt": round(I_1opt, 6),
            "gain_1sign_opt_pct": round((I_1opt / I_plain - 1.0) * 100.0, 2),
            "I0_jeffreys_sym": round(I_jeff_sym, 6),
        })

    # 3. Median-centered 0++ glueball sign at tau = 0.93680
    A_req = 0.93680 ** 0.25
    I_plain = -0.5 * log(0.93680)
    glue_rows = []
    for alpha in (0.25, 0.50, 0.75, 1.00):
        I_g = brentq(
            lambda I: eq13_bound(
                [0.5 + asin(sqrt(1.0 - exp(-2.0 * alpha * I))) / pi,
                 0.5 - asin(sqrt(1.0 - exp(-2.0 * alpha * I))) / pi],
                [0.5, 0.5], I
            ) - A_req,
            I_plain, 0.1, xtol=1e-13,
        )
        r_g = sqrt(1.0 - exp(-2.0 * alpha * I_g))
        s_g = 0.5 + asin(r_g) / pi
        assert log(2.0 * s_g) > I_g and I_g > I_plain
        glue_rows.append({
            "alpha_in_0pp_mode": alpha,
            "corr_r": round(r_g, 5),
            "agreement_s": round(s_g, 5),
            "log_2s": round(log(2.0 * s_g), 5),
            "I0_max": round(I_g, 6),
            "gain_pct": round((I_g / I_plain - 1.0) * 100.0, 2),
        })

    return {
        "jeffreys_min_margin": float(f"{min_lin:.2e}"),
        "exp_J8_counterexample": {
            "p": [0.99, 0.01], "q": [0.01, 0.99],
            "A": round(A_cx, 6), "J": round(J_cx, 6), "exp_minus_J_over_8": round(exp(-J_cx / 8.0), 6),
        },
        "agent1_threshold_table": rows,
        "median_centered_glueball_sign": glue_rows,
    }


def test_slab_periods_and_maxwell_control():
    # 1. Verify Theorem W3-2C optimal a* in {sqrt(P_L), 1} on random spectra and slow-mode table
    rng = np.random.default_rng(314)
    for _ in range(200):
        # Random 6-level spectrum with 1 = lam_1 > lam_2 >= ... > 0
        E_lev = np.concatenate([[0.0], np.sort(rng.uniform(0.02, 2.5, size=5))])
        L = 8
        lam = np.exp(-E_lev)
        zL = float(np.sum(lam ** L))
        z2L = float(np.sum(lam ** (2 * L)))
        P_L = z2L / (zL ** 2)
        pL = (lam ** L) / zL
        # Random symmetric insertion matrix A (w = 0 multiplication operator in eigenbasis)
        M = rng.normal(size=(6, 6))
        A = 0.5 * (M + M.T)
        mL = float(np.sum(pL * np.diag(A)))
        p2L = (lam ** (2 * L)) / z2L
        m2L = float(np.sum(p2L * np.diag(A)))
        Q = np.zeros((6, 6))
        for i in range(6):
            for j in range(6):
                Q[i, j] = pL[j] * ((A[i, j] - (mL if i == j else 0.0)) ** 2)
        CL = float(np.sum(Q))
        C2L_tilde = float(np.sum(pL[None, :] * Q)) / P_L  # exact rho*(C_{2L}+(m2L-mL)^2) = sum p_j Q_ij
        mu = 0.125  # L*mu = 1.0
        # Exact B_L(mu): pairs with E_i - E_j < mu
        B_L = sum(Q[i, j] for i in range(6) for j in range(6) if E_lev[i] - E_lev[j] < mu)
        U1 = (1.0 + exp(L * mu)) * (CL - P_L * C2L_tilde)
        sp = sqrt(P_L)
        r = 1.0 / (1.0 + exp(-L * mu))
        U2 = (sp / (sp - r)) * (CL - sp * C2L_tilde) if sp > r else float("inf")
        assert B_L <= min(U1, U2) + 1e-12, (B_L, U1, U2)

    # Slow-mode sharpening table at L*mu = 1.0
    sharpen_rows = []
    r = 1.0 / (1.0 + exp(-1.0))
    for P in (0.80, 0.90, 0.9368, 0.98, 0.999):
        f1 = (1.0 + exp(1.0)) * (1.0 - P)
        sp = sqrt(P)
        f2 = (sp / (sp - r)) * (1.0 - sp)
        sharpen_rows.append({
            "P_L": P,
            "Eq1_over_CL": round(f1, 6),
            "Eq2_sqrtP_over_CL": round(f2, 6),
            "sharpening_ratio": round(f1 / f2, 4),
        })

    # 2. Exact 4D lattice Maxwell vs massive scalar purity P_L on (L,L,L,L) vs (L,2L,2L,2L)
    def maxwell_P(L, M):
        ks = 2.0 * pi * np.arange(M) / M
        kx, ky, kz = np.meshgrid(ks, ks, ks, indexing="ij")
        lsq = 4.0 * (np.sin(kx / 2) ** 2 + np.sin(ky / 2) ** 2 + np.sin(kz / 2) ** 2)
        E = 2.0 * np.arcsinh(0.5 * np.sqrt(lsq[lsq > 1e-14]))
        lzL = float(-2.0 * np.sum(np.log1p(-np.exp(-L * E))))
        lz2L = float(-2.0 * np.sum(np.log1p(-np.exp(-2 * L * E))))
        return exp(lz2L - 2.0 * lzL)

    def massive_P(L, M, m):
        ks = 2.0 * pi * np.arange(M) / M
        kx, ky, kz = np.meshgrid(ks, ks, ks, indexing="ij")
        lsq = m ** 2 + 4.0 * (np.sin(kx / 2) ** 2 + np.sin(ky / 2) ** 2 + np.sin(kz / 2) ** 2)
        E = 2.0 * np.arcsinh(0.5 * np.sqrt(lsq))
        lzL = float(-np.sum(np.log1p(-np.exp(-L * E))))
        lz2L = float(-np.sum(np.log1p(-np.exp(-2 * L * E))))
        return exp(lz2L - 2.0 * lzL)

    maxwell_rows = []
    for L in (4, 8, 16, 32):
        p_cube = maxwell_P(L, L)
        p_2x = maxwell_P(L, 2 * L)
        p_m4 = massive_P(L, 2 * L, 4.0 / L)
        maxwell_rows.append({
            "L": L,
            "Maxwell_P_LLLL": round(p_cube, 6),
            "Maxwell_P_L_2L": round(p_2x, 6),
            "Massive_mL4_P_L_2L": round(p_m4, 6),
        })
    assert maxwell_rows[-1]["Maxwell_P_LLLL"] > 0.945  # Exceeds 0.93680 on hypercube!
    assert maxwell_rows[-1]["Maxwell_P_L_2L"] < 0.15   # Well below 0.93680 on (L, 2L, 2L, 2L)!

    # 3. Buffered vs unbuffered UV suppression check
    buf_rows = []
    sp = sqrt(0.90)
    coeff = (sp / (sp - r)) * (1.0 - sp)
    for q in (4, 8, 16, 32):
        unbuf = coeff * (q ** 2 + q ** 3) / (q ** 2)
        buf = coeff * (q ** 2 * exp(-1.0 / 6.0) + q ** 3 * exp(-2.0 * q)) / (q ** 2)
        buf_rows.append({"q": q, "unbuf_over_q2": round(unbuf, 4), "buffered_over_q2": round(buf, 6)})
    assert buf_rows[-1]["buffered_over_q2"] < 0.2 and buf_rows[-1]["unbuf_over_q2"] > 7.0

    return {
        "random_spectrum_checks_passed": 200,
        "slow_mode_sharpening_Lmu_1": sharpen_rows,
        "maxwell_vs_massive_aspect_ratio": maxwell_rows,
        "buffered_vs_unbuffered_UV": buf_rows,
    }


def main():
    t0 = time.time()
    report = {
        "part1_exact_identities_and_floor": test_hessian_and_exact_identity(),
        "part2_cone_tip_and_metropolis": test_cone_tip_shielding_and_geometries(),
        "part3_swap_coupling_and_jeffreys": test_swap_coupling_and_jeffreys(),
        "part4_slab_periods_and_maxwell": test_slab_periods_and_maxwell_control(),
    }
    report["runtime_sec"] = round(time.time() - t0, 2)
    report["all_assertions_passed"] = True
    out_path = Path(__file__).with_suffix(".json")
    out_path.write_text(json.dumps(report, indent=2) + "\n")
    print(json.dumps(report, indent=2))
    print(f"\nALL WAVE 3 ASSERTIONS PASSED in {report['runtime_sec']}s -> {out_path}")


if __name__ == "__main__":
    main()
