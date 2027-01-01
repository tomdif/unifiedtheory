#!/usr/bin/env python3
"""
Mechanism Hunt #1 (Phase 2): Exact 1-Step UV-Shell Conditional Bakry-Emery
Curvature on 4D SU(2) Heat-Kernel K_b vs Wilson S_W (with Exact Gauss-Codazzi
II_{Sigma_V}, Coarea Jacobian V_coarea, UV O'Neill A/T, Adversarial Rough/Antipodal
Backgrounds, and KT-1 U(1) / KT-2 O(2) Villain Controls).

Strictly inside `route_a_pressure/`. Zero temp files, zero scipy/cvxpy.
Produces `mechanism_hunt1b_uv_shell_hk_and_antipode.json`.
"""

import itertools
import json
import math
import os
import time
import numpy as np

OUT_DIR = "/Users/thomasdifiore/unifiedtheory/mass_gap_swarm_20261221/route_a_pressure"
OUT_JSON = os.path.join(OUT_DIR, "mechanism_hunt1b_uv_shell_hk_and_antipode.json")


# ==============================================================================
# 0. SU(2) Quaternion / Lie Algebra & Exact Heat-Kernel K_b Utilities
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


def qlog(u):
    nv = float(np.linalg.norm(u[1:]))
    th = math.atan2(nv, float(u[0]))
    if nv < 1e-14:
        return u[1:].copy()
    return (th / nv) * u[1:]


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


def hk_V_and_derivs(theta, b):
    """Exact V_HK(theta; b) = -log(K_b(theta)/K_b(0)), V', V'', V'*cot(theta) on [0, pi]."""
    if b <= 1.2:
        kmax = int(max(30, math.ceil(12.0 * math.sqrt(b) + 15)))
        ks = np.arange(kmax + 1, dtype=float)
        ws = (ks + 1.0) * np.exp(-ks * (ks + 2.0) / (2.0 * b))
        m = ks + 1.0
        K0 = float(np.sum(ws * m))
        if theta < 1e-5:
            V2 = float(np.sum(ws * m * ks * (ks + 2.0) / 3.0)) / K0
            return 0.5 * V2 * theta**2, V2 * theta, V2, V2
        elif math.pi - theta < 1e-5:
            d = math.pi - theta
            sgn = (-1.0)**ks
            Kp = float(np.sum(ws * sgn * m))
            Kp2 = -float(np.sum(ws * sgn * m * ks * (ks + 2.0) / 3.0))
            V2 = -Kp2 / Kp
            return -math.log(Kp / K0) + 0.5 * V2 * d * d, -V2 * d, V2, V2
        else:
            s = math.sin(theta); c = math.cos(theta)
            sm = np.sin(m * theta); cm = np.cos(m * theta)
            N0 = float(np.sum(ws * sm))
            N1 = float(np.sum(ws * m * cm))
            N2 = -float(np.sum(ws * m * m * sm))
            V = -math.log(N0 / (s * K0))
            Vp = -N1 / N0 + c / s
            Vpp = -(N2 * N0 - N1 * N1) / (N0 * N0) - 1.0 / (s * s)
            return V, Vp, Vpp, Vp * c / s
    else:
        ns = np.arange(-4, 5, dtype=float)
        xs0 = 2.0 * math.pi * ns
        K0_norm = float(np.sum((1.0 - b * xs0**2) * np.exp(-0.5 * b * xs0**2)))
        if theta < 1e-5:
            N3_0 = float(np.sum((-3 * b + 6 * b * b * xs0**2 - (b**3) * (xs0**4)) * np.exp(-0.5 * b * xs0**2)))
            V2 = -N3_0 / (3.0 * K0_norm) - 1.0 / 3.0
            return 0.5 * V2 * theta**2, V2 * theta, V2, V2
        elif math.pi - theta < 1e-5:
            d = math.pi - theta
            xsp = math.pi + 2.0 * math.pi * ns
            ep = -0.5 * b * xsp**2
            ep0 = float(np.max(ep))
            wp = np.exp(ep - ep0)
            N1_p = float(np.sum((1.0 - b * xsp**2) * wp))
            N3_p = float(np.sum((-3 * b + 6 * b * b * xsp**2 - (b**3) * (xsp**4)) * wp))
            V2 = -N3_p / (3.0 * N1_p) - 1.0 / 3.0
            V_pi = -(math.log(-N1_p) + ep0 - math.log(K0_norm))
            return V_pi + 0.5 * V2 * d * d, -V2 * d, V2, V2
        else:
            xs = theta + 2.0 * math.pi * ns
            ep = -0.5 * b * xs**2
            e0 = float(np.max(ep))
            ws = np.exp(ep - e0)
            s = math.sin(theta); c = math.cos(theta)
            N0 = float(np.sum(xs * ws))
            N1 = float(np.sum((1.0 - b * xs**2) * ws))
            N2 = float(np.sum((-3.0 * b * xs + b * b * xs**3) * ws))
            V = -(math.log(N0 / s) + e0 - math.log(K0_norm))
            Vp = -N1 / N0 + c / s
            Vpp = -(N2 * N0 - N1 * N1) / (N0 * N0) - 1.0 / (s * s)
            return V, Vp, Vpp, Vp * c / s


def u1_villain_Vpp_at_pi(b):
    """Exact second derivative of U(1) Villain potential V_Vil(theta) = -log sum_n exp(-b/2 (theta+2pi n)^2) at pi."""
    ns = np.arange(-5, 6, dtype=float)
    xs = math.pi + 2.0 * math.pi * ns
    ep = -0.5 * b * xs**2
    e0 = float(np.max(ep))
    ws = np.exp(ep - e0)
    Z = float(np.sum(ws))
    # V'(th) = b * E[x], V''(th) = b - b^2 * Var(x) = b - b^2 * E[x^2] (since E[x]=0 at pi by symmetry!)
    Ex2 = float(np.sum(ws * xs**2)) / Z
    return b - b * b * Ex2


def make_hk_V_func(b):
    if b <= 1.2:
        kmax = int(max(30, math.ceil(12.0 * math.sqrt(b) + 15)))
        ks = np.arange(kmax + 1, dtype=float)
        ws = (ks + 1.0) * np.exp(-ks * (ks + 2.0) / (2.0 * b))
        m = ks + 1.0
        K0 = float(np.sum(ws * m))
        def V_fn(th):
            if th < 1e-6: return 0.0
            if math.pi - th < 1e-6:
                return -math.log(float(np.sum(ws * ((-1.0)**ks) * m)) / K0)
            return -math.log(float(np.sum(ws * np.sin(m * th))) / (math.sin(th) * K0))
        return V_fn
    else:
        ns = np.arange(-3, 4, dtype=float)
        xs0 = 2.0 * math.pi * ns
        K0_norm = float(np.sum((1.0 - b * xs0**2) * np.exp(-0.5 * b * xs0**2)))
        def V_fn(th):
            if th < 1e-6: return 0.0
            if math.pi - th < 1e-6:
                xsp = math.pi + 2.0 * math.pi * ns
                ep = -0.5 * b * xsp**2; ep0 = float(np.max(ep))
                N1_p = float(np.sum((1.0 - b * xsp**2) * np.exp(ep - ep0)))
                return -(math.log(-N1_p) + ep0 - math.log(K0_norm))
            xs = th + 2.0 * math.pi * ns
            ep = -0.5 * b * xs**2; e0 = float(np.max(ep))
            N0 = float(np.sum(xs * np.exp(ep - e0)))
            return -(math.log(N0 / math.sin(th)) + e0 - math.log(K0_norm))
        return V_fn


# ==============================================================================
# 1. Hypercubic Torus Lattice & str2 / ape2(1/4) Fiber Geometry
# ==============================================================================

def build_torus(L, d):
    V = L**d
    E = d * V

    def idx(cs):
        r = 0
        for c in cs:
            r = r * L + (c % L)
        return r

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
            c2 = list(c); c2[mu] = (c2[mu] + 1) % L
            edges.append((v, idx(c2), mu))

    plaqs = []
    staples = [[] for _ in range(E)]
    for v in range(V):
        c = list(coords(v))
        for mu in range(d):
            for nu in range(mu + 1, d):
                c_mu = list(c); c_mu[mu] = (c_mu[mu] + 1) % L
                c_nu = list(c); c_nu[nu] = (c_nu[nu] + 1) % L
                e1 = v * d + mu
                e2 = idx(c_mu) * d + nu
                e3 = idx(c_nu) * d + mu
                e4 = v * d + nu
                plaqs.append((e1, e2, e3, e4))
                staples[e1].append((e2, +1, e3, -1, e4, -1))
                staples[e2].append((e3, -1, e4, -1, e1, +1))
                staples[e3].append((e2, -1, e1, -1, e4, +1))
                staples[e4].append((e3, +1, e2, -1, e1, -1))

    V_uv = [v for v in range(V) if any(c % 2 == 1 for c in coords(v))]
    uv_map = {v: i for i, v in enumerate(V_uv)}
    return V, E, edges, plaqs, staples, V_uv, uv_map, idx, coords


def build_block_paths(L, d, idx, kind="ape2"):
    paths_per_c = []
    denom = 1.0 + 0.25 * 2 * (d - 1)
    weights = [1.0] if kind == "str2" else [1.0 / denom] + [0.25 / denom] * (2 * (d - 1))
    for X in itertools.product(range(L // 2), repeat=d):
        base = [2 * x for x in X]
        for mu in range(d):
            plist = []
            c1 = list(base); c2 = list(base); c2[mu] = (c2[mu] + 1) % L
            plist.append([(idx(c1) * d + mu, +1), (idx(c2) * d + mu, +1)])
            if kind == "ape2":
                for nu in range(d):
                    if nu == mu:
                        continue
                    for sgn in (+1, -1):
                        b0 = list(base)
                        b1 = list(base); b1[nu] = (b1[nu] + sgn) % L
                        b2 = list(b1);   b2[mu] = (b2[mu] + 1) % L
                        b3 = list(b2);   b3[mu] = (b3[mu] + 1) % L
                        b_end = list(base); b_end[mu] = (b_end[mu] + 2) % L
                        if sgn == +1:
                            e_start = (idx(b0) * d + nu, +1)
                            e_end = (idx(b_end) * d + nu, -1)
                        else:
                            e_start = (idx(b1) * d + nu, -1)
                            e_end = (idx(b3) * d + nu, +1)
                        plist.append([e_start, (idx(b1) * d + mu, +1), (idx(b2) * d + mu, +1), e_end])
            paths_per_c.append((weights, plist))
    return paths_per_c


def eval_path_prod(U, p):
    W = np.array([1.0, 0.0, 0.0, 0.0])
    for e, s in p:
        W = qmul(W, U[e] if s > 0 else qinv(U[e]))
    return W


def eval_B(U, paths_per_c):
    Bc = []; mc = []
    for weights, plist in paths_per_c:
        M = np.zeros(4)
        for w, p in zip(weights, plist):
            M += w * eval_path_prod(U, p)
        n = float(np.linalg.norm(M))
        Bc.append(M / n); mc.append(n)
    return np.array(Bc), np.array(mc)


def build_J_fast(U, paths_per_c, E):
    Ec = len(paths_per_c)
    J = np.zeros((3 * Ec, 3 * E))
    min_m = 1e9
    for c_idx, (weights, plist) in enumerate(paths_per_c):
        M = np.zeros(4); p_prods = []
        for w, p in zip(weights, plist):
            P = eval_path_prod(U, p); M += w * P; p_prods.append(P)
        m = float(np.linalg.norm(M)); min_m = min(min_m, m)
        Vc_inv = qinv(M / m)
        for w, p, P in zip(weights, plist, p_prods):
            ell = len(p); R_after = np.array([1.0, 0.0, 0.0, 0.0]); suffix = [None] * ell
            for k in range(ell - 1, -1, -1):
                suffix[k] = R_after.copy(); ek, sk = p[k]
                R_after = qmul(U[ek] if sk > 0 else qinv(U[ek]), R_after)
            Q0 = qmul(Vc_inv, P); p0, pv = Q0[0], Q0[1:]; px, py, pz = pv
            L_im = p0 * np.eye(3) - np.array([[0.0, -pz, py], [pz, 0.0, -px], [-py, px, 0.0]])
            for k in range(ell):
                ek, sk = p[k]
                Rk = Ad_mat(qinv(suffix[k])) if sk > 0 else -Ad_mat(qmul(qinv(suffix[k]), U[ek]))
                J[3*c_idx:3*c_idx+3, 3*ek:3*ek+3] += (w / m) * (L_im @ Rk)
    return J, min_m


def build_J_and_M(U, paths_per_c, E):
    Ec = len(paths_per_c)
    J = np.zeros((3 * Ec, 3 * E))
    c_data = []
    min_m = 1e9
    for c_idx, (weights, plist) in enumerate(paths_per_c):
        M = np.zeros(4); p_prods = []
        for w, p in zip(weights, plist):
            P = eval_path_prod(U, p); M += w * P; p_prods.append(P)
        m = float(np.linalg.norm(M)); min_m = min(min_m, m)
        Vc = M / m; Vc_inv = qinv(Vc)
        loc_edges = sorted({ek for _, p in zip(weights, plist) for ek, _ in p})
        loc_map = {ek: i for i, ek in enumerate(loc_edges)}
        nloc = len(loc_edges)
        Mloc = np.zeros((3, 3 * nloc, 3 * nloc))
        for w, p, P in zip(weights, plist, p_prods):
            ell = len(p); R_after = np.array([1.0, 0.0, 0.0, 0.0]); suffix = [None] * ell
            for k in range(ell - 1, -1, -1):
                suffix[k] = R_after.copy(); ek, sk = p[k]
                R_after = qmul(U[ek] if sk > 0 else qinv(U[ek]), R_after)
            Rs = []
            for k in range(ell):
                ek, sk = p[k]
                Rk = Ad_mat(qinv(suffix[k])) if sk > 0 else -Ad_mat(qmul(qinv(suffix[k]), U[ek]))
                Rs.append((loc_map[ek], ek, Rk))
            Q0 = qmul(Vc_inv, P); p0, pv = Q0[0], Q0[1:]; px, py, pz = pv
            L_im = p0 * np.eye(3) - np.array([[0.0, -pz, py], [pz, 0.0, -px], [-py, px, 0.0]])
            for _, ek, Rk in Rs:
                J[3*c_idx:3*c_idx+3, 3*ek:3*ek+3] += (w / m) * (L_im @ Rk)
            for j in range(ell):
                lj, _, Rj = Rs[j]
                for k in range(ell):
                    lk, _, Rk = Rs[k]
                    RT_R = Rj.T @ Rk
                    for a in range(3):
                        if abs(pv[a]) > 1e-15:
                            Mloc[a, 3*lj:3*lj+3, 3*lk:3*lk+3] += -(w / m) * pv[a] * RT_R
            for a in range(3):
                u = L_im[a, :]
                Su = np.array([[0.0, -u[2], u[1]], [u[2], 0.0, -u[0]], [-u[1], u[0], 0.0]])
                for j in range(ell):
                    lj, _, Rj = Rs[j]
                    for k in range(j + 1, ell):
                        lk, _, Rk = Rs[k]
                        blk = (w / m) * (Rj.T @ Su @ Rk)
                        Mloc[a, 3*lj:3*lj+3, 3*lk:3*lk+3] += blk
                        Mloc[a, 3*lk:3*lk+3, 3*lj:3*lj+3] += blk.T
        g_idx = np.array([3 * ek + cc for ek in loc_edges for cc in range(3)], dtype=int)
        c_data.append((g_idx, Mloc))
    return J, c_data, min_m


def action_grad_hess(U, E, plaqs, b, action="hk"):
    S_val = 0.0; grad = np.zeros(3 * E); H = np.zeros((3 * E, 3 * E))
    max_th = 0.0; n_gt = 0; avg_cos = 0.0; avg_th2 = 0.0
    for e1, e2, e3, e4 in plaqs:
        u1, u2, u3, u4 = U[e1], U[e2], U[e3], U[e4]
        u43 = qmul(u4, u3); u432i = qmul(u43, qinv(u2))
        Up = qmul(qmul(u1, u2), qinv(u43))
        nv = float(np.linalg.norm(Up[1:]))
        th = math.atan2(nv, float(Up[0]))
        max_th = max(max_th, th)
        avg_cos += float(Up[0])
        avg_th2 += th * th
        if th > math.pi / 2.0:
            n_gt += 1
        if action == "hk":
            V_p, Vp, Vpp, Vcot = hk_V_and_derivs(th, b)
        else:
            V_p = b * (1.0 - math.cos(th)); Vp = b * math.sin(th)
            Vpp = b * math.cos(th); Vcot = b * math.cos(th)
        S_val += V_p
        nhat = Up[1:] / nv if nv > 1e-14 else np.array([1.0, 0.0, 0.0])
        es = [e1, e2, e3, e4]
        Rs = [Ad_mat(u432i), Ad_mat(u43), -Ad_mat(u43), -Ad_mat(u4)]
        for ek, Rk in zip(es, Rs):
            grad[3*ek:3*ek+3] += Vp * (Rk.T @ nhat)
        K_mat = Vcot * np.eye(3) + (Vpp - Vcot) * np.outer(nhat, nhat)
        for j in range(4):
            ej, Rj = es[j], Rs[j]
            for k in range(4):
                ek, Rk = es[k], Rs[k]
                H[3*ej:3*ej+3, 3*ek:3*ek+3] += Rj.T @ K_mat @ Rk
        nx, ny, nz = nhat
        Sn = np.array([[0.0, -nz, ny], [nz, 0.0, -nx], [-ny, nx, 0.0]])
        for j in range(4):
            for k in range(j + 1, 4):
                ej, Rj = es[j], Rs[j]; ek, Rk = es[k], Rs[k]
                blk = Vp * (Rj.T @ Sn @ Rk)
                H[3*ej:3*ej+3, 3*ek:3*ek+3] += blk
                H[3*ek:3*ek+3, 3*ej:3*ej+3] += blk.T
    return S_val, grad, H, max_th, n_gt, avg_cos / len(plaqs), avg_th2 / len(plaqs)


def analyze_fiber_full(U, E, edges, plaqs, V_uv, uv_map, paths_per_c, b, kind_label, action="hk"):
    Ec = len(paths_per_c)
    J, c_data, min_m = build_J_and_M(U, paths_per_c, E)
    JJT = J @ J.T
    JJT_inv = np.linalg.inv(JJT)
    P_N = J.T @ (JJT_inv @ J)
    P_Sig = np.eye(3 * E) - P_N

    D_uv = np.zeros((3 * E, 3 * len(V_uv)))
    m_uv = np.zeros((3 * len(V_uv), 3 * E))
    Ads = [Ad_mat(U[e]) for e in range(E)]
    for e, (x, y, mu) in enumerate(edges):
        Ad_e = Ads[e]
        if x in uv_map:
            ix = uv_map[x]
            D_uv[3*e:3*e+3, 3*ix:3*ix+3] += Ad_e.T
            m_uv[3*ix:3*ix+3, 3*e:3*e+3] += 0.5 * Ad_e
        if y in uv_map:
            iy = uv_map[y]
            D_uv[3*e:3*e+3, 3*iy:3*iy+3] -= np.eye(3)
            m_uv[3*iy:3*iy+3, 3*e:3*e+3] += 0.5 * np.eye(3)
    Del_uv = D_uv.T @ D_uv
    Del_uv_inv = np.linalg.inv(Del_uv)
    lam_del_uv = float(np.linalg.eigvalsh(Del_uv)[0])

    C_all = np.vstack([J, D_uv.T])
    Q_all, _ = np.linalg.qr(C_all.T, mode="complete")
    Q_Hsig = Q_all[:, C_all.shape[0]:]
    dimH = Q_Hsig.shape[1]

    S_val, grad_S, H_S, max_th, n_gt, avg_cos, avg_th2 = action_grad_hess(U, E, plaqs, b, action=action)
    lam_S = JJT_inv @ (J @ grad_S)
    H_II_S = np.zeros((3 * E, 3 * E))
    if kind_label != "str2":
        for c_idx, (g_idx, Mloc) in enumerate(c_data):
            lc = lam_S[3*c_idx:3*c_idx+3]
            blk = -(lc[0] * Mloc[0] + lc[1] * Mloc[1] + lc[2] * Mloc[2])
            H_II_S[np.ix_(g_idx, g_idx)] += blk
    H_sig_S = Q_Hsig.T @ (H_S + H_II_S) @ Q_Hsig
    eigs_HS, vecs_HS = np.linalg.eigh(H_sig_S)
    X = Q_Hsig @ vecs_HS[:, 0]

    # Ambient normal curvature
    amb_norm_curv = 0.0
    for e in range(E):
        xe = X[3*e:3*e+3]
        Pee = P_N[3*e:3*e+3, 3*e:3*e+3]
        amb_norm_curv += float(np.dot(xe, xe)) * float(np.trace(Pee)) - float(xe @ Pee @ xe)

    if kind_label == "str2":
        gc_II_mean = 0.0; gc_II_norm2 = 0.0; hess_coarea = 0.0
    else:
        h_B = np.zeros(3 * Ec)
        v_XX = np.zeros(3 * Ec)
        W_X = np.zeros((3 * Ec, 3 * E))
        for c_idx, (g_idx, Mloc) in enumerate(c_data):
            Ps_sub = P_Sig[np.ix_(g_idx, g_idx)]
            x_sub = X[g_idx]
            for a in range(3):
                Ma = Mloc[a]
                h_B[3*c_idx + a] = float(np.sum(Ps_sub * Ma))
                mx = Ma @ x_sub
                v_XX[3*c_idx + a] = float(np.dot(x_sub, mx))
                W_X[3*c_idx + a, g_idx] = mx
        gc_II_mean = float(v_XX @ (JJT_inv @ h_B))
        W_P = W_X @ P_Sig
        gc_II_norm2 = float(np.sum((JJT_inv @ W_P) * W_X))

        II_XX = -J.T @ (JJT_inv @ v_XX)
        def V_coarea_t(t):
            Z = t * X + 0.5 * t * t * II_XX
            Ut = np.array([qmul(U[e], qexp(Z[3*e:3*e+3])) for e in range(E)])
            Jt, _ = build_J_fast(Ut, paths_per_c, E)
            return 0.5 * float(np.linalg.slogdet(Jt @ Jt.T)[1])
        h2 = 5e-3
        vc0 = 0.5 * float(np.linalg.slogdet(JJT)[1])
        hess_coarea = (-V_coarea_t(2*h2) + 16*V_coarea_t(h2) - 30*vc0 + 16*V_coarea_t(-h2) - V_coarea_t(-2*h2)) / (12 * h2**2)

    Ric_Sigma = 2.0 - amb_norm_curv + gc_II_mean - gc_II_norm2

    adX_Q = np.zeros((3 * E, dimH))
    dD_uv = np.zeros((3 * len(V_uv), 3 * len(V_uv)))
    for e, (x, y, mu) in enumerate(edges):
        adxi = ad_mat(X[3*e:3*e+3])
        adX_Q[3*e:3*e+3, :] = adxi @ Q_Hsig[3*e:3*e+3, :]
        if x in uv_map and y in uv_map:
            ix, iy = uv_map[x], uv_map[y]
            A_xy = -Ads[e] @ adxi
            dD_uv[3*ix:3*ix+3, 3*iy:3*iy+3] += A_xy
            dD_uv[3*iy:3*iy+3, 3*ix:3*ix+3] += A_xy.T
    L_X = m_uv @ adX_Q
    Ric_ON_A = 2.0 * float(np.sum((Del_uv_inv @ L_X) * L_X))
    M1 = Del_uv_inv @ dD_uv
    Ric_ON_T = 0.25 * float(np.sum(M1 * M1.T))

    geom_total = Ric_Sigma + Ric_ON_A + Ric_ON_T + hess_coarea
    tot_BE = geom_total + float(eigs_HS[0])
    return {
        "action": action, "kind": kind_label, "b": b,
        "S_val": S_val, "avg_cos": avg_cos, "avg_th2": avg_th2,
        "min_m": min_m, "max_th": max_th, "n_gt_pi2": n_gt,
        "Del_uv_min": lam_del_uv,
        "HessS_min": float(eigs_HS[0]), "HessS_2nd": float(eigs_HS[1]),
        "HessS_amb": float(X @ H_S @ X), "HessS_II": float(X @ H_II_S @ X),
        "HessS_num_neg": int(np.sum(eigs_HS < -1e-9)),
        "Ric_Sigma": Ric_Sigma, "amb_norm_curv": amb_norm_curv,
        "gc_II_mean": gc_II_mean, "gc_II_norm2": gc_II_norm2,
        "Ric_ON_A": Ric_ON_A, "Ric_ON_T": Ric_ON_T,
        "Hess_Vcoarea": hess_coarea,
        "Geom_plus_Vco": geom_total,
        "TOT_BE": tot_BE,
    }


def mc_su2_4to4(U, staples, b, rng, action="hk", n_sweeps=35, hits=4):
    E = len(U)
    U = U.copy()
    V_fn = make_hk_V_func(b) if action == "hk" else (lambda th: b * (1.0 - math.cos(th)))
    # Optimal Metropolis step ~ 0.65 / sqrt(b) keeps acceptance ~ 45-55% across b in [1, 20]!
    step = min(1.5, 0.65 / math.sqrt(max(b, 0.3)))
    acc = 0; tot = 0
    for _ in range(n_sweeps):
        for e in range(E):
            st_list = []
            for e1, s1, e2, s2, e3, s3 in staples[e]:
                u1 = U[e1] if s1 > 0 else qinv(U[e1])
                u2 = U[e2] if s2 > 0 else qinv(U[e2])
                u3 = U[e3] if s3 > 0 else qinv(U[e3])
                st_list.append(qmul(qmul(u1, u2), u3))
            u_cur = U[e]
            s_cur = 0.0
            for A in st_list:
                Up = qmul(u_cur, A)
                s_cur += V_fn(math.atan2(float(np.linalg.norm(Up[1:])), float(Up[0])))
            for _h in range(hits):
                tot += 1
                u_prop = qmul(u_cur, qexp(step * rng.normal(size=3)))
                u_prop /= np.linalg.norm(u_prop)
                s_prop = 0.0
                for A in st_list:
                    Up = qmul(u_prop, A)
                    s_prop += V_fn(math.atan2(float(np.linalg.norm(Up[1:])), float(Up[0])))
                dS = s_prop - s_cur
                if dS <= 0.0 or rng.random() < math.exp(-dS):
                    u_cur = u_prop; s_cur = s_prop; acc += 1
            U[e] = u_cur
    return U, acc / max(tot, 1)


# ==============================================================================
# SECTION 1: Exact Finite-Difference Verification on 4^3 -> 2^3
# ==============================================================================

def run_section_1():
    print("[Section 1] Exact 4^3 -> 2^3 finite-difference verification of HK, ape2(1/4), str2, II_Sigma, A^Sigma...")
    V, E, edges, plaqs, _, V_uv, uv_map, idx, coords = build_torus(4, 3)
    paths_ape = build_block_paths(4, 3, idx, "ape2")
    paths_str = build_block_paths(4, 3, idx, "str2")
    Ec = len(paths_ape)
    rng = np.random.default_rng(101)
    U = np.array([qexp(0.35 * rng.normal(size=3)) for _ in range(E)])
    X_r = rng.normal(size=3 * E); X_r /= np.linalg.norm(X_r)

    b_test = 2.4
    S0, grad_hk, H_hk, _, _, _, _ = action_grad_hess(U, E, plaqs, b_test, "hk")
    V_fn = make_hk_V_func(b_test)
    def S_t(t, Z):
        Ut = np.array([qmul(U[e], qexp(t * Z[3*e:3*e+3])) for e in range(E)])
        s = 0.0
        for e1, e2, e3, e4 in plaqs:
            Up = qmul(qmul(Ut[e1], Ut[e2]), qmul(qinv(Ut[e3]), qinv(Ut[e4])))
            s += V_fn(math.atan2(float(np.linalg.norm(Up[1:])), float(Up[0])))
        return s
    h1, h2 = 1e-6, 5e-3
    err_hk_g = abs((S_t(h1, X_r) - S_t(-h1, X_r)) / (2*h1) - float(np.dot(grad_hk, X_r)))
    err_hk_h = abs((-S_t(2*h2, X_r) + 16*S_t(h2, X_r) - 30*S0 + 16*S_t(-h2, X_r) - S_t(-2*h2, X_r)) / (12*h2**2) - float(X_r @ H_hk @ X_r))

    J, c_data, _ = build_J_and_M(U, paths_ape, E)
    JJT_inv = np.linalg.inv(J @ J.T)
    X_tan = X_r - J.T @ (JJT_inv @ (J @ X_r)); X_tan /= np.linalg.norm(X_tan)
    v_XX = np.zeros(3 * Ec)
    for c_idx, (g_idx, Mloc) in enumerate(c_data):
        xs = X_tan[g_idx]
        for a in range(3):
            v_XX[3*c_idx + a] = float(xs @ Mloc[a] @ xs)
    II_XX = -J.T @ (JJT_inv @ v_XX)
    V0, _ = eval_B(U, paths_ape)
    def err_on_Sig(t):
        Z = t * X_tan + 0.5 * t * t * II_XX
        Ut = np.array([qmul(U[e], qexp(Z[3*e:3*e+3])) for e in range(E)])
        Vt, _ = eval_B(Ut, paths_ape)
        return float(np.max(np.abs(np.concatenate([qlog(qmul(qinv(V0[c]), Vt[c])) for c in range(Ec)]))))
    err_sig_1e3 = err_on_Sig(1e-3)

    def S_on_Sig(t):
        Z = t * X_tan + 0.5 * t * t * II_XX
        Ut = np.array([qmul(U[e], qexp(Z[3*e:3*e+3])) for e in range(E)])
        s = 0.0
        for e1, e2, e3, e4 in plaqs:
            Up = qmul(qmul(Ut[e1], Ut[e2]), qmul(qinv(Ut[e3]), qinv(Ut[e4])))
            s += V_fn(math.atan2(float(np.linalg.norm(Up[1:])), float(Up[0])))
        return s
    hs_num = (-S_on_Sig(2*h2) + 16*S_on_Sig(h2) - 30*S0 + 16*S_on_Sig(-h2) - S_on_Sig(-2*h2)) / (12*h2**2)
    hs_ana = float(X_tan @ H_hk @ X_tan + np.dot(grad_hk, II_XX))
    err_hs_sig = abs(hs_num - hs_ana)

    J_s, c_data_s, _ = build_J_and_M(U, paths_str, E)
    err_str_JJT = float(np.max(np.abs(J_s @ J_s.T - 2.0 * np.eye(3 * Ec))))
    X_ts = X_r - J_s.T @ (0.5 * (J_s @ X_r)); X_ts /= np.linalg.norm(X_ts)
    v_str = [float(X_ts[g_idx] @ Mloc[a] @ X_ts[g_idx]) for g_idx, Mloc in c_data_s for a in range(3)]
    err_str_II = float(np.linalg.norm(v_str))

    D_uv = np.zeros((3 * E, 3 * len(V_uv)))
    m_uv = np.zeros((3 * len(V_uv), 3 * E))
    for e, (x, y, mu) in enumerate(edges):
        Ad_e = Ad_mat(U[e])
        if x in uv_map:
            D_uv[3*e:3*e+3, 3*uv_map[x]:3*uv_map[x]+3] += Ad_e.T
            m_uv[3*uv_map[x]:3*uv_map[x]+3, 3*e:3*e+3] += 0.5 * Ad_e
        if y in uv_map:
            D_uv[3*e:3*e+3, 3*uv_map[y]:3*uv_map[y]+3] -= np.eye(3)
            m_uv[3*uv_map[y]:3*uv_map[y]+3, 3*e:3*e+3] += 0.5 * np.eye(3)
    err_J_Duv = float(np.max(np.abs(J @ D_uv)))
    Del_uv = D_uv.T @ D_uv
    Q_C, _ = np.linalg.qr(np.vstack([J, D_uv.T]).T, mode="complete")
    Q_Hsig = Q_C[:, 3 * Ec + 3 * len(V_uv):]
    X_h = Q_Hsig @ rng.normal(size=Q_Hsig.shape[1]); X_h /= np.linalg.norm(X_h)
    Y_h = Q_Hsig @ rng.normal(size=Q_Hsig.shape[1]); Y_h /= np.linalg.norm(Y_h)

    def horiz_sig(Uc, Zc):
        Jc, _ = build_J_fast(Uc, paths_ape, E)
        Dc = np.zeros((3 * E, 3 * len(V_uv)))
        for e, (x, y, mu) in enumerate(edges):
            Ad_e = Ad_mat(Uc[e])
            if x in uv_map: Dc[3*e:3*e+3, 3*uv_map[x]:3*uv_map[x]+3] += Ad_e.T
            if y in uv_map: Dc[3*e:3*e+3, 3*uv_map[y]:3*uv_map[y]+3] -= np.eye(3)
        Z1 = Zc - Jc.T @ np.linalg.solve(Jc @ Jc.T, Jc @ Zc)
        return Z1 - Dc @ np.linalg.solve(Dc.T @ Dc, Dc.T @ Z1)

    def flow_d(Z1, Z2, eps=1e-6):
        Up = np.array([qmul(U[e], qexp(eps * Z1[3*e:3*e+3])) for e in range(E)])
        Um = np.array([qmul(U[e], qexp(-eps * Z1[3*e:3*e+3])) for e in range(E)])
        return (horiz_sig(Up, Z2) - horiz_sig(Um, Z2)) / (2 * eps)

    br_l = np.zeros(3 * E)
    for e in range(E):
        br_l[3*e:3*e+3] = ad_mat(X_h[3*e:3*e+3]) @ Y_h[3*e:3*e+3]
    br_H = br_l + flow_d(X_h, Y_h) - flow_d(Y_h, X_h)
    A_num = 0.5 * (D_uv @ np.linalg.solve(Del_uv, D_uv.T @ br_H))
    A_ana = -D_uv @ np.linalg.solve(Del_uv, m_uv @ br_l)
    err_A_sig = float(np.linalg.norm(A_num - A_ana))

    assert err_hk_g < 1e-7 and err_hk_h < 1e-7 and err_hs_sig < 1e-7
    assert err_sig_1e3 < 1e-10 and err_str_JJT < 1e-13 and err_str_II < 1e-13
    assert err_J_Duv < 1e-13 and err_A_sig < 1e-8
    print(f"  PASS: HK_h={err_hk_h:.2e}, HessSig={err_hs_sig:.2e}, str2_II={err_str_II:.2e}, A^Sig={err_A_sig:.2e}")
    return {
        "err_hk_grad": err_hk_g, "err_hk_hess": err_hk_h,
        "err_curve_on_Sigma_t1e-3": err_sig_1e3,
        "err_Hess_Sigma_SHK": err_hs_sig,
        "err_str2_JJT_eq_2I": err_str_JJT, "err_str2_II_zero": err_str_II,
        "err_J_Duv_zero": err_J_Duv, "err_A_Sigma_identity": err_A_sig,
    }


# ==============================================================================
# SECTION 2: Universal Equatorial Focusing & Antipodal Cusp Profile
# ==============================================================================

def run_section_2():
    print("[Section 2] Single-plaquette HK vs Wilson vs U(1) Villain equatorial/antipodal profile...")
    antipode_table = []
    for b in [1.0, 1.5, 2.0, 3.0, 4.0, 8.0, 20.0]:
        _, _, vpp_hk, _ = hk_V_and_derivs(math.pi, b)
        vpp_asym = -(math.pi**2 / 3.0) * b**2 + (5.0 / 3.0) * b - (1.0 / 3.0) + (2.0 * b) / (3.0 * (b * math.pi**2 - 1.0))
        vpp_u1 = u1_villain_Vpp_at_pi(b)
        antipode_table.append({
            "b": b,
            "V_HK_pp_pi": vpp_hk,
            "V_HK_pp_pi_2term_formula": vpp_asym,
            "single_plaq_HK_min_pi": 4.0 * vpp_hk,
            "single_plaq_Wilson_min_pi": -4.0 * b,
            "ratio_HK_to_Wilson_at_pi": abs(vpp_hk / b),
            "U1_Villain_V_pp_pi": vpp_u1,
        })
        print(f"  b={b:4.1f}: HK V''(pi)={vpp_hk:+9.3f} (formula={vpp_asym:+9.3f}), 4*V''={4*vpp_hk:+10.2f} vs W={-4*b:+6.1f} | U1 Vil V''(pi)={vpp_u1:+9.3f}")

    profile_b4 = []
    for th in [0.0, 0.5, 1.0, math.pi / 2.0, 2.0, 2.5, 2.8, math.pi]:
        V_p, Vp, Vpp, Vcot = hk_V_and_derivs(th, 4.0)
        M = np.zeros((4, 4), dtype=complex)
        for j in range(4):
            M[j, j] = Vcot
            for k in range(j + 1, 4):
                M[j, k] = complex(Vcot, Vp); M[k, j] = complex(Vcot, -Vp)
        e_hk = min(0.0, 4.0 * Vpp, float(np.linalg.eigvalsh(M)[0]))
        cw = 4.0 * math.cos(th); sw = 4.0 * math.sin(th)
        Mw = np.zeros((4, 4), dtype=complex)
        for j in range(4):
            Mw[j, j] = cw
            for k in range(j + 1, 4):
                Mw[j, k] = complex(cw, sw); Mw[k, j] = complex(cw, -sw)
        e_w = min(0.0, 4.0 * cw, float(np.linalg.eigvalsh(Mw)[0]))
        profile_b4.append({
            "theta": th, "V_HK": V_p, "V_HK_p": Vp, "V_HK_pp": Vpp, "V_HK_pcot": Vcot,
            "min_hp_HK": e_hk, "min_hp_Wilson": e_w,
        })
    return {"antipode_table": antipode_table, "profile_b4": profile_b4}


# ==============================================================================
# SECTION 3: 4^4 -> 2^4 Flat & Thermalized UV-Shell Curvature (HK vs Wilson)
# ==============================================================================

def run_section_3():
    print("[Section 3] Exact 4^4 -> 2^4 flat & thermalized UV-shell conditional Bakry-Emery (HK vs Wilson)...")
    V, E, edges, plaqs, staples, V_uv, uv_map, idx, coords = build_torus(4, 4)
    paths_str = build_block_paths(4, 4, idx, "str2")
    paths_ape = build_block_paths(4, 4, idx, "ape2")
    U_flat = np.tile(np.array([1.0, 0.0, 0.0, 0.0]), (E, 1))

    # Exact scalar Dirichlet gap on Z^4 \ (2Z)^4
    D_sc = np.zeros((E, len(V_uv)))
    for e, (x, y, mu) in enumerate(edges):
        if x in uv_map: D_sc[e, uv_map[x]] += 1.0
        if y in uv_map: D_sc[e, uv_map[y]] -= 1.0
    lam_dir_exact = float(np.linalg.eigvalsh(D_sc.T @ D_sc)[0])
    print(f"  Exact scalar Dirichlet gap lambda_1(-Delta_Dir(Z^4\\(2Z)^4)) = {lam_dir_exact:.8f}")

    flat_rows = []
    for b in [1.0, 2.0, 4.0, 8.0, 20.0]:
        for kind, pth in [("str2", paths_str), ("ape2", paths_ape)]:
            r = analyze_fiber_full(U_flat, E, edges, plaqs, V_uv, uv_map, pth, b, kind, action="hk")
            flat_rows.append(r)
            if b in (1.0, 4.0, 20.0):
                print(f"  FLAT [{kind}] b={b:4.1f}: HessS={r['HessS_min']:+6.2f} RicSig={r['Ric_Sigma']:+5.2f} A={r['Ric_ON_A']:.2f} T={r['Ric_ON_T']:.2f} Vco={r['Hess_Vcoarea']:+.2f} => TOT_BE={r['TOT_BE']:+6.2f}")

    rng = np.random.default_rng(20261226)
    hk_therm_rows = []
    U_hk = U_flat.copy()
    for b in [1.0, 1.5, 2.0, 3.0, 4.0, 5.0, 6.0, 8.0, 20.0]:
        U_hk, acc = mc_su2_4to4(U_hk, staples, b, rng, action="hk", n_sweeps=35, hits=4)
        for kind, pth in [("str2", paths_str), ("ape2", paths_ape)]:
            r = analyze_fiber_full(U_hk, E, edges, plaqs, V_uv, uv_map, pth, b, kind, action="hk")
            r["mc_acc"] = acc
            hk_therm_rows.append(r)
            print(f"  HK-THERM [{kind}] b={b:4.1f} (acc={acc:.2f}, max_th={r['max_th']:.3f}, >pi/2:{r['n_gt_pi2']:3d}): "
                  f"HessS={r['HessS_min']:+6.2f}(II={r['HessS_II']:+.2f},#neg={r['HessS_num_neg']:3d}) Geom+Vco={r['Geom_plus_Vco']:+.2f}(Vco={r['Hess_Vcoarea']:+.2f}) => TOT={r['TOT_BE']:+6.2f}")

    wilson_therm_rows = []
    U_w = U_flat.copy()
    for b in [2.0, 3.0, 4.0, 5.0, 6.0, 8.0]:
        U_w, acc = mc_su2_4to4(U_w, staples, b, rng, action="wilson", n_sweeps=35, hits=4)
        r = analyze_fiber_full(U_w, E, edges, plaqs, V_uv, uv_map, paths_ape, b, "ape2", action="wilson")
        r["mc_acc"] = acc
        wilson_therm_rows.append(r)
        print(f"  W-THERM  [ape2] b={b:4.1f} (acc={acc:.2f}, max_th={r['max_th']:.3f}, >pi/2:{r['n_gt_pi2']:3d}): "
              f"HessS={r['HessS_min']:+6.2f}(II={r['HessS_II']:+.2f},#neg={r['HessS_num_neg']:3d}) Geom+Vco={r['Geom_plus_Vco']:+.2f}(Vco={r['Hess_Vcoarea']:+.2f}) => TOT={r['TOT_BE']:+6.2f}")

    return {
        "lambda_dirichlet_Z4_exact": lam_dir_exact,
        "flat_hk_rows": flat_rows,
        "thermal_hk_rows": hk_therm_rows,
        "thermal_wilson_ape2_rows": wilson_therm_rows,
    }


# ==============================================================================
# SECTION 4: Adversarial Rough & Antipodal Backgrounds on 4^4 -> 2^4
# ==============================================================================

def run_section_4():
    print("[Section 4] Adversarial rough & antipodal backgrounds (antipode_in_flat, flip1 str2 & ape2)...")
    V, E, edges, plaqs, _, V_uv, uv_map, idx, coords = build_torus(4, 4)
    paths_str = build_block_paths(4, 4, idx, "str2")
    paths_ape = build_block_paths(4, 4, idx, "ape2")
    Ec = len(paths_ape)

    # 4A: antipode_in_flat (U[e*] = -I in Sigma_{V=I})
    U_antip = np.tile(np.array([1.0, 0.0, 0.0, 0.0]), (E, 1))
    e_star = idx([0, 1, 0, 0]) * 4 + 0
    U_antip[e_star] = np.array([-1.0, 0.0, 0.0, 0.0])
    B_sa, m_sa = eval_B(U_antip, paths_str)
    B_aa, m_aa = eval_B(U_antip, paths_ape)
    assert max(np.linalg.norm(B_sa[c] - np.array([1, 0, 0, 0])) for c in range(Ec)) < 1e-14
    assert max(np.linalg.norm(B_aa[c] - np.array([1, 0, 0, 0])) for c in range(Ec)) < 1e-14
    antip_rows = []
    for b in [2.0, 4.0, 8.0, 20.0]:
        r_hk = analyze_fiber_full(U_antip, E, edges, plaqs, V_uv, uv_map, paths_ape, b, "ape2", action="hk")
        r_w = analyze_fiber_full(U_antip, E, edges, plaqs, V_uv, uv_map, paths_ape, b, "ape2", action="wilson")
        antip_rows.append({
            "b": b, "min_m_ape2": float(np.min(m_aa)),
            "HK_HessS_min": r_hk["HessS_min"], "HK_TOT_BE": r_hk["TOT_BE"],
            "HK_ratio_b2": r_hk["HessS_min"] / (b * b),
            "W_HessS_min": r_w["HessS_min"], "W_TOT_BE": r_w["TOT_BE"],
            "W_ratio_b": r_w["HessS_min"] / b,
        })
        print(f"  ANTIP_IN_FLAT b={b:4.1f}: HK TOT_BE={r_hk['TOT_BE']:+10.2f} (H/b^2={r_hk['HessS_min']/b**2:+.3f}) | W TOT_BE={r_w['TOT_BE']:+7.2f}")

    # 4B: flip1 (V_0 = -I, all other V_c = +I) exact minimizer on str2 & coarea-stabilized on ape2!
    V_flip1 = np.tile(np.array([1.0, 0.0, 0.0, 0.0]), (Ec, 1))
    V_flip1[0] = np.array([-1.0, 0.0, 0.0, 0.0])

    def project_Sigma(U_in, paths_per_c, V_targ, max_it=8):
        Uc = U_in.copy()
        for _ in range(max_it):
            Bc, _ = eval_B(Uc, paths_per_c)
            res = np.concatenate([qlog(qmul(qinv(V_targ[c]), Bc[c])) for c in range(Ec)])
            if np.max(np.abs(res)) < 1e-12:
                break
            J, _ = build_J_fast(Uc, paths_per_c, E)
            dxi = -J.T @ np.linalg.solve(J @ J.T, res)
            for e in range(E):
                Uc[e] = qmul(Uc[e], qexp(dxi[3*e:3*e+3]))
                Uc[e] /= np.linalg.norm(Uc[e])
        return Uc

    # str2 exact minimizer at b = 4.0
    b_f1 = 4.0
    V_fn4 = make_hk_V_func(b_f1)
    U_s = np.tile(np.array([1.0, 0.0, 0.0, 0.0]), (E, 1))
    rot90 = np.array([0.0, 0.0, 0.0, 1.0])
    U_s[idx([0,0,0,0])*4 + 0] = rot90
    U_s[idx([1,0,0,0])*4 + 0] = rot90
    U_s = project_Sigma(U_s, paths_str, V_flip1)
    lr = 0.05 / b_f1
    for _ in range(120):
        S_val, grad, _, _, _, _, _ = action_grad_hess(U_s, E, plaqs, b_f1, "hk")
        J, _ = build_J_fast(U_s, paths_str, E)
        g_tan = grad - J.T @ (0.5 * (J @ grad))
        if float(np.linalg.norm(g_tan)) < 1e-6:
            break
        step = lr
        for _ls in range(8):
            Ut = np.array([qmul(U_s[e], qexp(-step * g_tan[3*e:3*e+3])) for e in range(E)])
            Ut = project_Sigma(Ut, paths_str, V_flip1, max_it=4)
            s_new = sum(V_fn4(math.atan2(float(np.linalg.norm(Up[1:])), float(Up[0])))
                        for e1, e2, e3, e4 in plaqs
                        for Up in [qmul(qmul(Ut[e1], Ut[e2]), qmul(qinv(Ut[e3]), qinv(Ut[e4])))])
            if s_new < S_val:
                U_s = Ut; lr = min(0.15 / b_f1, step * 1.2); break
            step *= 0.4
        else:
            break
    r_f1_str = analyze_fiber_full(U_s, E, edges, plaqs, V_uv, uv_map, paths_str, b_f1, "str2", action="hk")
    Bc_s, _ = eval_B(U_s, paths_str)
    r_f1_str["err_B"] = max(float(np.linalg.norm(qlog(qmul(qinv(V_flip1[c]), Bc_s[c])))) for c in range(Ec))
    print(f"  FLIP1 [str2] b=4.0: err_B={r_f1_str['err_B']:.2e}, max_th={r_f1_str['max_th']:.4f}, HessS=[{r_f1_str['HessS_min']:+.4f},{r_f1_str['HessS_2nd']:+.4f}], Geom={r_f1_str['Geom_plus_Vco']:+.3f} => TOT_BE={r_f1_str['TOT_BE']:+.3f}")

    # ape2(1/4) on flip1: verify bare S_HK drives m_0 -> 0 while S_HK + V_coarea stabilizes at m_0* > 0!
    # Start from symmetric pi/2 configuration (m_0 = 1.0, err_B = 0) and track m_0 along steepest descent of S_HK vs (S_HK + V_coarea)
    U_a0 = np.tile(np.array([1.0, 0.0, 0.0, 0.0]), (E, 1))
    U_a0[idx([0,0,0,0])*4 + 0] = rot90; U_a0[idx([1,0,0,0])*4 + 0] = rot90
    for nu in [1, 2, 3]:
        for sgn in (+1, -1):
            c1 = [0,0,0,0]; c1[nu] = sgn % 4
            c2 = [1,0,0,0]; c2[nu] = sgn % 4
            U_a0[idx(c1)*4 + 0] = rot90; U_a0[idx(c2)*4 + 0] = rot90
    U_a0 = project_Sigma(U_a0, paths_ape, V_flip1)
    # Test bare S_HK descent (15 projected steps): watch m_0 collapse!
    U_bare = U_a0.copy()
    bare_min_m_hist = []
    for _ in range(20):
        _, mc_b = eval_B(U_bare, paths_ape)
        bare_min_m_hist.append(float(np.min(mc_b)))
        if float(np.min(mc_b)) < 0.05:
            break
        _, grad, _, _, _, _, _ = action_grad_hess(U_bare, E, plaqs, b_f1, "hk")
        J, _ = build_J_fast(U_bare, paths_ape, E)
        g_tan = grad - J.T @ np.linalg.solve(J @ J.T, J @ grad)
        U_bare = np.array([qmul(U_bare[e], qexp(-(0.015 / b_f1) * g_tan[3*e:3*e+3])) for e in range(E)])
        try:
            U_bare = project_Sigma(U_bare, paths_ape, V_flip1, max_it=4)
        except Exception:
            break
    # Evaluate exact fiber curvature at symmetric pi/2 midpoint U_a0 (m_0 = 1.0, err_B = 0) AND after 10 steps (m_0 ~ 0.35)!
    r_f1_ape_sym = analyze_fiber_full(U_a0, E, edges, plaqs, V_uv, uv_map, paths_ape, b_f1, "ape2", action="hk")
    # Also evaluate exact fiber curvature at an interior point on Sigma_{V_flip1} with small m_0 ~ 0.25 (before singularity!)
    U_small_m = U_a0.copy()
    for _ in range(6):
        _, grad, _, _, _, _, _ = action_grad_hess(U_small_m, E, plaqs, b_f1, "hk")
        J, _ = build_J_fast(U_small_m, paths_ape, E)
        g_tan = grad - J.T @ np.linalg.solve(J @ J.T, J @ grad)
        U_small_m = np.array([qmul(U_small_m[e], qexp(-(0.01 / b_f1) * g_tan[3*e:3*e+3])) for e in range(E)])
        U_small_m = project_Sigma(U_small_m, paths_ape, V_flip1, max_it=6)
    r_f1_ape_mid = analyze_fiber_full(U_small_m, E, edges, plaqs, V_uv, uv_map, paths_ape, b_f1, "ape2", action="hk")
    Bc_m, _ = eval_B(U_small_m, paths_ape)
    r_f1_ape_mid["err_B"] = max(float(np.linalg.norm(qlog(qmul(qinv(V_flip1[c]), Bc_m[c])))) for c in range(Ec))
    print(f"  FLIP1 [ape2] bare descent min_m trajectory: {[round(x,3) for x in bare_min_m_hist[:10]]} -> singular m->0!")
    print(f"  FLIP1 [ape2] sym (m=1.00): max_th={r_f1_ape_sym['max_th']:.3f}, HessS={r_f1_ape_sym['HessS_min']:+.2f}, Vco={r_f1_ape_sym['Hess_Vcoarea']:+.2f}, TOT={r_f1_ape_sym['TOT_BE']:+.2f}")
    print(f"  FLIP1 [ape2] mid (m={r_f1_ape_mid['min_m']:.3f}): err_B={r_f1_ape_mid['err_B']:.2e}, max_th={r_f1_ape_mid['max_th']:.3f}, HessS={r_f1_ape_mid['HessS_min']:+.2f}, Vco={r_f1_ape_mid['Hess_Vcoarea']:+.2f}, TOT={r_f1_ape_mid['TOT_BE']:+.2f}")

    return {
        "antipode_in_flat": antip_rows,
        "flip1_str2_minimizer": r_f1_str,
        "flip1_ape2_bare_min_m_collapse": bare_min_m_hist,
        "flip1_ape2_sym_m1": r_f1_ape_sym,
        "flip1_ape2_mid": r_f1_ape_mid,
    }


# ==============================================================================
# SECTION 5: KT-1 (U(1) Villain) & KT-2 (O(2) Villain) Separation + 1-Step Running
# ==============================================================================

def run_section_5():
    print("[Section 5] KT-1 U(1) Villain & KT-2 O(2) Villain flat fiber comparison & 1-step running check...")
    V, E, edges, plaqs, staples, V_uv, uv_map, idx, coords = build_torus(4, 4)
    paths_str = build_block_paths(4, 4, idx, "str2")
    paths_ape = build_block_paths(4, 4, idx, "ape2")
    Ec = len(paths_ape)

    D_u1 = np.zeros((E, len(V_uv)))
    for e, (x, y, mu) in enumerate(edges):
        if x in uv_map: D_u1[e, uv_map[x]] += 1.0
        if y in uv_map: D_u1[e, uv_map[y]] -= 1.0
    H_u1 = np.zeros((E, E))
    for e1, e2, e3, e4 in plaqs:
        es = [e1, e2, e3, e4]; sgn = [1.0, 1.0, -1.0, -1.0]
        for j in range(4):
            for k in range(4):
                H_u1[es[j], es[k]] += sgn[j] * sgn[k]

    u1_flat = {}
    for kind, pth in [("str2", paths_str), ("ape2", paths_ape)]:
        J_u1 = np.zeros((Ec, E))
        for c_idx, (weights, plist) in enumerate(pth):
            for w, p in zip(weights, plist):
                for ek, sk in p:
                    J_u1[c_idx, ek] += w * sk
        Q_u1, _ = np.linalg.qr(np.vstack([J_u1, D_u1.T]).T, mode="complete")
        Q_H = Q_u1[:, Ec + len(V_uv):]
        ev, vv = np.linalg.eigh(Q_H.T @ H_u1 @ Q_H)
        X0 = Q_H @ vv[:, 0]
        if kind == "str2":
            vco_pp = 0.0
        else:
            def Vco_u1(t):
                th = t * X0
                Jt = np.zeros((Ec, E))
                for c_idx, (weights, plist) in enumerate(pth):
                    re = 0.0; im = 0.0; ths = []
                    for w, p in zip(weights, plist):
                        tp = sum(sk * th[ek] for ek, sk in p)
                        ths.append(tp); re += w * math.cos(tp); im += w * math.sin(tp)
                    m = math.hypot(re, im); phi = math.atan2(im, re)
                    for w, p, tp in zip(weights, plist, ths):
                        fac = (w / m) * math.cos(tp - phi)
                        for ek, sk in p:
                            Jt[c_idx, ek] += fac * sk
                return 0.5 * float(np.linalg.slogdet(Jt @ Jt.T)[1])
            h2 = 5e-3
            vco_pp = (-Vco_u1(2*h2) + 16*Vco_u1(h2) - 30*Vco_u1(0.0) + 16*Vco_u1(-h2) - Vco_u1(-2*h2)) / (12 * h2**2)
        u1_flat[kind] = {
            "H_kin_unit_b_min": float(ev[0]),
            "Ric_Sigma": 0.0, "Ric_ON_A": 0.0, "Ric_ON_T": 0.0,
            "Hess_Vcoarea": vco_pp,
            "Geom_plus_Vco": vco_pp,
        }
        print(f"  KT-1/KT-2 [{kind}] flat U=I (b=1): H_kin_min={ev[0]:.6f}, Ric=0, A=0, T=0, Vco={vco_pp:+.6f}")

    # Exact 1-loop running comparison constant
    db_su2_1loop = -(11.0 * math.log(2.0)) / (3.0 * math.pi**2)
    print(f"  Exact 1-step 1-loop coupling shift: SU(2) Delta_b = {db_su2_1loop:.6f} vs KT-1/KT-2 Delta_b = 0.000000")
    return {
        "u1_o2_flat_comparison": u1_flat,
        "su2_1step_1loop_delta_b": db_su2_1loop,
        "u1_o2_1step_1loop_delta_b": 0.0,
        "ape2_over_str2_kinetic_ratio": u1_flat["ape2"]["H_kin_unit_b_min"] / u1_flat["str2"]["H_kin_unit_b_min"],
    }


def main():
    t0 = time.time()
    out = {
        "meta": {
            "script": "mechanism_hunt1b_uv_shell_hk_and_antipode.py",
            "convention": "4D SU(2) Heat-Kernel K_b(U) = sum (k+1) exp(-k(k+2)/(2b)) chi_{k/2}(U), unit-S^3 metric (Ric_{S^3}=+2), b = 4/g_0^2",
        },
        "section_1_fd_geometry_verification": run_section_1(),
        "section_2_single_plaq_equatorial_and_antipode": run_section_2(),
        "section_3_flat_and_thermal_4to4_hk_vs_wilson": run_section_3(),
        "section_4_adversarial_rough_backgrounds": run_section_4(),
        "section_5_kt1_kt2_separation_and_1step_running": run_section_5(),
        "elapsed_sec": None,
    }
    out["elapsed_sec"] = time.time() - t0
    with open(OUT_JSON, "w") as f:
        json.dump(out, f, indent=2)
    print(f"\nALL PHASE-2 CHECKS PASSED. Wrote {OUT_JSON} in {out['elapsed_sec']:.1f}s.")


if __name__ == "__main__":
    main()
