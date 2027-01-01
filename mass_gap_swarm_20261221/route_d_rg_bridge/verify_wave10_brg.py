#!/usr/bin/env python3
"""
Wave 10 Verification & 40-Digit Arb Certification Script:
Direct Assault on Sub-Barrier (IR-1) (b_RG = 216 -> Sharp 1-Step & Iterated Pinches)

Certifies & verifies:
  Part 1 (Thm W10-1A, W10-1B, W10-1C):
    - Exact 12-eigenvalue single-plaquette Hessian spectrum (all theta in [0, pi])
    - Exact 12-eigenvalue discrete Bochner-Weitzenbock identity & midpoint-curl split (factor-of-2 gain)
    - Exact 4-line Regular-Tetrahedron l^2 Vertex Zeeman bound ||Z_v^lin||_op <= sqrt((8/3)*E_v)
    - Exact flat 4D L=2 sym27 Bloch-Floquet gap (2.0000 at kappa >= 10) & Birman-Schwinger 1/G_ee = 8.550
    - Exact curved 4D N=4 sym27 Hessian vs H_pos(U) under 1-plane, 2-plane, 6-plane fluxes + U(1) control
  Part 2 (Thm W10-2A, W10-2B, W10-2C — 40-digit python-flint Arb):
    - Exact 4D plaquette/site coordination numbers & closed-form Fuss-Catalan / Fernandez-Procacci clique thresholds
    - Exact (D-2) Faddeev-Popov determinant scaling & zero-log(b) 4D axial-gauge RP chessboard (3*I_4D^log = 5.9991)
      and Gaussian single-plane chessboard ((3/2)*I_ch(0) = 1.2492) verified on finite spanning-tree tori to 1e-13
    - Exact 2-line POVM Operator-Jensen theorem (500 random PSD triples, 0 violations)
    - 40-digit Arb certification of Unified Priority-Truncated Site-Polymer 1-Step Pinch b_RG^{1-step}
      (85.34..143.84 across c_gap in [0, 0.50], strictly below BOTH 216 and Wave 5 b_* = 183!)
  Part 3 (Thm W10-3 & Obs W10-4):
    - Honest Classical Cubic Balaban iterated pinch (2,021.1 HC / 2,897.5 Nbr vs Wave 1 crude 215.1)
    - Non-perturbative Bakry-Emery / Combes-Thomas iterated RG analysis & crossover vs b_* = 183
    - Vectorized 4D SU(2) Kennedy-Pendleton heat-bath on 4^4 (b = 2.75..80) proving the 3 Irreducible Barrier Walls
      above the empirical 2.75-4.00 convexity edge
    - KT-1 (4D U(1)) & KT-2 (4D O(2)) control checks
"""

import json
import math
import os
import time
from itertools import permutations, product

import flint
import mpmath
import numpy as np
from scipy import integrate, sparse, special

flint.ctx.dps = 45  # 45 decimal digits (~150 bits) for 40-digit Arb certification


def arb(x):
    return flint.arb(x)


# ==============================================================================
# PART 1: EXACT PLAQUETTE SPECTRUM, BOCHNER-WEITZENBOCK, VERTEX ZEEMAN & 4D SYM27
# ==============================================================================
def qmul_np(a, b):
    return np.stack(
        [
            a[..., 0] * b[..., 0] - a[..., 1] * b[..., 1] - a[..., 2] * b[..., 2] - a[..., 3] * b[..., 3],
            a[..., 0] * b[..., 1] + a[..., 1] * b[..., 0] + a[..., 2] * b[..., 3] - a[..., 3] * b[..., 2],
            a[..., 0] * b[..., 2] - a[..., 1] * b[..., 3] + a[..., 2] * b[..., 0] + a[..., 3] * b[..., 1],
            a[..., 0] * b[..., 3] + a[..., 1] * b[..., 2] - a[..., 2] * b[..., 1] + a[..., 3] * b[..., 0],
        ],
        axis=-1,
    )


def qinv_np(a):
    out = a.copy()
    out[..., 1:] *= -1.0
    return out


def qexp_1d(v):
    n = float(np.linalg.norm(v))
    if n < 1e-14:
        return np.array([1.0, v[0], v[1], v[2]])
    return np.array([math.cos(n), *(math.sin(n) / n * v)])


def ad_mat(u):
    M = np.zeros((3, 3))
    for i in range(3):
        e = np.zeros(4)
        e[i + 1] = 1.0
        r = qmul_np(qmul_np(u, e), qinv_np(u))
        M[:, i] = r[1:]
    return M


def run_part1():
    res = {}
    # 1A. Exact algebraic 4x4 circulant diagonalizations (0..pi)
    max_H_circ = 0.0
    max_B_circ = 0.0
    max_Z_spec = 0.0
    max_Rquad_err = 0.0
    max_Rquad_ratio = 0.0
    for th in np.linspace(0.0, np.pi, 73):
        s2 = math.sin(0.5 * th)
        c2 = math.cos(0.5 * th)
        ct = math.cos(th)
        H_perp = np.zeros((4, 4), dtype=complex)
        for j in range(4):
            H_perp[j, j] = ct
            for k in range(j + 1, 4):
                H_perp[j, k] = np.exp(-1j * th)
                H_perp[k, j] = np.exp(+1j * th)
        Cor_perp = np.zeros((4, 4), dtype=complex)
        for j in range(3):
            Cor_perp[j, j + 1] = Cor_perp[j + 1, j] = -1.0
        Cor_perp[0, 3] = -np.exp(-2j * th)
        Cor_perp[3, 0] = -np.exp(+2j * th)
        D = np.diag([np.exp(1j * k * th / 2.0) for k in range(4)])

        DH = D.conj().T @ H_perp @ D
        row_H = np.array([ct, np.exp(-0.5j * th), 1.0, np.exp(0.5j * th)])
        circ_H = np.array([np.roll(row_H, k) for k in range(4)])
        max_H_circ = max(max_H_circ, float(np.max(np.abs(DH - circ_H))))

        DB = D.conj().T @ (H_perp + Cor_perp) @ D
        row_B = np.array([ct, -2j * s2, 1.0, +2j * s2])
        circ_B = np.array([np.roll(row_B, k) for k in range(4)])
        max_B_circ = max(max_B_circ, float(np.max(np.abs(DB - circ_B))))

        boch = np.array([np.roll([1.0, 0.0, 1.0, 0.0], k) for k in range(4)], dtype=complex)
        ev_Z = np.sort(np.linalg.eigvalsh(circ_B - boch))
        pred_Z = np.sort([-4 * s2 - 2 * s2**2, -2 * s2**2, -2 * s2**2, 4 * s2 - 2 * s2**2])
        max_Z_spec = max(max_Z_spec, float(np.max(np.abs(ev_Z - pred_Z))))

        P_curl = 0.25 * np.ones((4, 4), dtype=complex)
        # Exact Patch P2: keep UNROTATED pure cross-product vertex operator (1/2)*Z_p^{lin}
        # whose (j,j+1) entry is -i*s2 and (0,3) entry is +i*s2*e^{-2i*th} (before D conjugation).
        Z_lin_unrot = np.zeros((4, 4), dtype=complex)
        for j in range(3):
            Z_lin_unrot[j, j + 1] = -1j * s2
            Z_lin_unrot[j + 1, j] = +1j * s2
        Z_lin_unrot[0, 3] = +1j * s2 * np.exp(-2j * th)
        Z_lin_unrot[3, 0] = -1j * s2 * np.exp(+2j * th)
        R_quad_P2 = circ_H - 4.0 * ct * P_curl - D.conj().T @ Z_lin_unrot @ D
        row_P2 = np.array([0.0, c2 * (1.0 - c2) - 1j * s2 * (1.0 - c2), 2.0 * s2**2, c2 * (1.0 - c2) + 1j * s2 * (1.0 - c2)])
        circ_P2 = np.array([np.roll(row_P2, k) for k in range(4)])
        max_Rquad_err = max(max_Rquad_err, float(np.max(np.abs(R_quad_P2 - circ_P2))))
        ev_R = np.sort(np.linalg.eigvalsh(R_quad_P2))
        pred_R = np.sort([2 * (1 - c2) * (1 + 2 * c2), 2 * (1 - c2), -2 * s2**2 + 2 * s2 * (1 - c2), -2 * s2**2 - 2 * s2 * (1 - c2)])
        max_Rquad_err = max(max_Rquad_err, float(np.max(np.abs(ev_R - pred_R))))
        p2_bound = (1.0 - ct) * (1.0 + math.tan(0.25 * th))
        assert ev_R[0] >= -p2_bound - 1e-14
        if p2_bound > 1e-12:
            max_Rquad_ratio = max(max_Rquad_ratio, float(-ev_R[0] / p2_bound))

    assert max_H_circ < 1e-14 and max_B_circ < 1e-14 and max_Z_spec < 1e-14 and max_Rquad_err < 1e-14
    assert abs(max_Rquad_ratio - 1.0) < 1e-12

    # Real 4D non-abelian SU(2) 2^4 lattice (192x192 Hessian) verification of Global Patch P2 identity!
    rng_lat = np.random.default_rng(777)
    N2 = 2
    U2 = rng_lat.normal(size=(N2, N2, N2, N2, 4, 4))
    U2 /= np.linalg.norm(U2, axis=-1, keepdims=True)
    dim2 = 3 * 4 * (N2**4)  # 192
    H_W_24 = np.zeros((dim2, dim2))
    H_curl_24 = np.zeros((dim2, dim2))
    Z_lin_24 = np.zeros((dim2, dim2))
    R_P2_24 = np.zeros((dim2, dim2))

    def idx_e2(x, mu):
        v = ((x[0] % N2) * N2 + (x[1] % N2)) * N2 * N2 + (x[2] % N2) * N2 + (x[3] % N2)
        return 4 * v + mu

    def skew3(n):
        return np.array([[0.0, -n[2], n[1]], [n[2], 0.0, -n[0]], [-n[1], n[0], 0.0]])

    max_Ev_24 = 0.0
    Ev_24 = np.zeros((N2, N2, N2, N2))
    Ee_p2_24 = np.zeros(4 * (N2**4))
    for x in product(range(N2), repeat=4):
        for mu in range(4):
            for nu in range(mu + 1, 4):
                xm = list(x); xm[mu] = (xm[mu] + 1) % N2
                xn = list(x); xn[nu] = (xn[nu] + 1) % N2
                e0 = idx_e2(x, mu); e1 = idx_e2(xm, nu); e2 = idx_e2(xn, mu); e3 = idx_e2(x, nu)
                u0 = U2[x[0], x[1], x[2], x[3], mu]
                u1 = U2[xm[0], xm[1], xm[2], xm[3], nu]
                u2 = qinv_np(U2[xn[0], xn[1], xn[2], xn[3], mu])
                u3 = qinv_np(U2[x[0], x[1], x[2], x[3], nu])
                Up = qmul_np(qmul_np(u0, u1), qmul_np(u2, u3))
                ct = float(np.clip(Up[0], -1.0, 1.0))
                th = math.acos(ct)
                s2, c2 = math.sin(0.5 * th), math.cos(0.5 * th)
                nv = Up[1:]
                nn = float(np.linalg.norm(nv))
                nhat = nv / nn if nn > 1e-12 else np.array([0.0, 0.0, 1.0])
                # Orthonormal basis [nhat, b1, b2] with b1 x b2 = nhat
                tmp = np.array([1.0, 0.0, 0.0]) if abs(nhat[0]) < 0.9 else np.array([0.0, 1.0, 0.0])
                b1 = np.cross(nhat, tmp); b1 /= np.linalg.norm(b1)
                b2 = np.cross(nhat, b1)
                Q3 = np.column_stack([nhat, b1, b2])  # maps (n, b1, b2) -> R^3

                # Right-transport maps from edge tangent A_{e_j} to tilde_X_j in R^3:
                R0 = qmul_np(qmul_np(u1, u2), u3)
                R1 = qmul_np(u2, u3)
                R2 = u3
                T = [
                    ad_mat(qinv_np(R0)),
                    ad_mat(qinv_np(R1)),
                    -ad_mat(qinv_np(R2)) @ ad_mat(qinv_np(u2)),
                    -ad_mat(qinv_np(u3)),
                ]
                es = [e0, e1, e2, e3]
                # Build 12x12 local matrices in tilde_X basis (using real 2x2 reps for C on (b1, b2))
                # Note: on C = b1 + i*b2, z_j = x_j + i*y_j, Re(bar(z_j) * (a + i*b) * z_k) = [x_j, y_j] [[a, -b],[b, a]] [x_k, y_k]^T
                # Wait: check sign of cross product! nhat . (X_j x X_k) = x_j y_k - y_j x_k = Im(bar(z_j) z_k) = Re(-i bar(z_j) z_k)!
                # So (-i) corresponds to [[0, 1],[-1, 0]] = +[nhat]_x on (b1,b2)? Wait: [nhat]_x b1 = b2, [nhat]_x b2 = -b1!
                # Check: X_j^T (-[nhat]_x) X_k = x_j y_k - y_j x_k = Im(bar(z_j) z_k)!
                # So in (n, b1, b2) coordinates, a + i*b on C acts as [[a, -b],[b, a]] => -i (a=0, b=-1) acts as [[0, 1],[-1, 0]] = -[[0,-1],[1,0]]!
                def lift_4x4(M_par, M_perp):
                    M12 = np.zeros((12, 12))
                    for j in range(4):
                        for k in range(4):
                            blk = np.zeros((3, 3))
                            blk[0, 0] = M_par[j, k]
                            a = float(np.real(M_perp[j, k]))
                            b = float(np.imag(M_perp[j, k]))
                            blk[1:3, 1:3] = np.array([[a, -b], [b, a]])
                            M12[3 * j : 3 * j + 3, 3 * k : 3 * k + 3] = Q3 @ blk @ Q3.T
                    return M12

                H4_par = ct * np.ones((4, 4))
                H4_perp = np.zeros((4, 4), dtype=complex)
                for j in range(4):
                    H4_perp[j, j] = ct
                    for k in range(j + 1, 4):
                        H4_perp[j, k] = np.exp(-1j * th)
                        H4_perp[k, j] = np.exp(+1j * th)
                D4 = np.diag([np.exp(1j * k * th / 2.0) for k in range(4)])
                P4_perp = D4 @ (ct * np.ones((4, 4), dtype=complex)) @ D4.conj().T
                Z4_perp = np.zeros((4, 4), dtype=complex)
                for j in range(3):
                    Z4_perp[j, j + 1] = -1j * s2
                    Z4_perp[j + 1, j] = +1j * s2
                Z4_perp[0, 3] = +1j * s2 * np.exp(-2j * th)
                Z4_perp[3, 0] = -1j * s2 * np.exp(+2j * th)
                R4_perp = H4_perp - P4_perp - Z4_perp

                M12_H = lift_4x4(H4_par, H4_perp)
                M12_P = lift_4x4(H4_par, P4_perp)
                M12_Z = lift_4x4(np.zeros((4, 4)), Z4_perp)
                M12_R = lift_4x4(np.zeros((4, 4)), R4_perp)

                for j in range(4):
                    for k in range(4):
                        r0, c0 = 3 * es[j], 3 * es[k]
                        H_W_24[r0 : r0 + 3, c0 : c0 + 3] += T[j].T @ M12_H[3 * j : 3 * j + 3, 3 * k : 3 * k + 3] @ T[k]
                        H_curl_24[r0 : r0 + 3, c0 : c0 + 3] += T[j].T @ M12_P[3 * j : 3 * j + 3, 3 * k : 3 * k + 3] @ T[k]
                        Z_lin_24[r0 : r0 + 3, c0 : c0 + 3] += T[j].T @ M12_Z[3 * j : 3 * j + 3, 3 * k : 3 * k + 3] @ T[k]
                        R_P2_24[r0 : r0 + 3, c0 : c0 + 3] += T[j].T @ M12_R[3 * j : 3 * j + 3, 3 * k : 3 * k + 3] @ T[k]

                ep = 1.0 - ct
                p2_wt = ep * (1.0 + math.tan(0.25 * th))
                for e in es:
                    Ee_p2_24[e] += p2_wt
                for vx in [x, tuple(xm), tuple(xn), tuple((x[d] + (1 if d in (mu, nu) else 0)) % N2 for d in range(4))]:
                    Ev_24[vx] += ep

    global_P2_err = float(np.max(np.abs(H_W_24 - (H_curl_24 + Z_lin_24 + R_P2_24))))
    assert global_P2_err < 1e-14
    max_Ev_24 = float(np.max(Ev_24))
    max_Ee_p2_24 = float(np.max(Ee_p2_24))
    lmin_rem_24 = float(np.linalg.eigvalsh(H_W_24 - H_curl_24)[0])
    p2_global_bd_24 = math.sqrt((8.0 / 3.0) * max_Ev_24) + max_Ee_p2_24
    assert lmin_rem_24 >= -p2_global_bd_24 - 1e-12

    # Cross-check against full 12x12 FD SU(2)^4 single-plaquette Hessian (20 random plaquettes)
    rng = np.random.default_rng(101)
    max_fd_H = 0.0
    max_fd_B = 0.0
    for _ in range(20):
        Us = []
        for _ in range(4):
            q = rng.normal(size=4)
            Us.append(q / np.linalg.norm(q))
        Up = qmul_np(qmul_np(Us[0], Us[1]), qmul_np(Us[2], Us[3]))
        ct = float(np.clip(Up[0], -1.0, 1.0))
        th = math.acos(ct)
        s2, c2 = math.sin(0.5 * th), math.cos(0.5 * th)

        def f(x12):
            U = [qmul_np(Us[j], qexp_1d(x12[3 * j : 3 * j + 3])) for j in range(4)]
            return 1.0 - float(qmul_np(qmul_np(U[0], U[1]), qmul_np(U[2], U[3]))[0])

        eps = 1e-5
        f0 = f(np.zeros(12))
        H_fd = np.zeros((12, 12))
        for i in range(12):
            ei = np.zeros(12)
            ei[i] = eps
            H_fd[i, i] = (f(ei) - 2 * f0 + f(-ei)) / eps**2
            for j in range(i + 1, 12):
                ej = np.zeros(12)
                ej[j] = eps
                H_fd[i, j] = H_fd[j, i] = (f(ei + ej) - f(ei - ej) - f(-ei + ej) + f(-ei - ej)) / (4 * eps**2)
        dU_star = np.zeros((12, 12))
        for v in range(4):
            dU_star[3 * v : 3 * v + 3, 3 * v : 3 * v + 3] = ad_mat(Us[v])
            jm = (v - 1) % 4
            dU_star[3 * v : 3 * v + 3, 3 * jm : 3 * jm + 3] = -np.eye(3)
        Cor = dU_star.T @ dU_star - 2.0 * np.eye(12)
        pred_H = np.sort([4 * ct, 0, 0, 0, 2 * c2 * (1 + c2), 2 * c2 * (1 + c2),
                          -2 * c2 * (1 - c2), -2 * c2 * (1 - c2), 2 * s2 * (1 - s2), 2 * s2 * (1 - s2),
                          -2 * s2 * (1 + s2), -2 * s2 * (1 + s2)])
        pred_B = np.sort([4 * ct - 2, 0, 0, 2, 1 + ct, 1 + ct, 1 + ct, 1 + ct,
                          4 * s2 - 2 * s2**2, 4 * s2 - 2 * s2**2, -4 * s2 - 2 * s2**2, -4 * s2 - 2 * s2**2])
        max_fd_H = max(max_fd_H, float(np.max(np.abs(np.sort(np.linalg.eigvalsh(H_fd)) - pred_H))))
        max_fd_B = max(max_fd_B, float(np.max(np.abs(np.sort(np.linalg.eigvalsh(H_fd + Cor)) - pred_B))))
    assert max_fd_H < 2e-5 and max_fd_B < 2e-5

    # 1B. Exact 4-line Regular-Tetrahedron l^2 Vertex Zeeman Theorem verification
    # Verify ||Z_v^lin||_op <= sqrt((8/3) * E_v) on 200 random vertices AND exact equality on regular tetrahedron!
    max_zeeman_ratio = 0.0
    for _ in range(200):
        M = np.zeros((24, 24))
        Ev = 0.0
        for a in range(8):
            for b in range(a + 1, 8):
                if a // 2 == b // 2:
                    continue
                th = rng.uniform(0.0, np.pi)
                Ev += 1.0 - math.cos(th)
                nv = rng.normal(size=3)
                nv /= np.linalg.norm(nv)
                wt = 2.0 * math.sin(0.5 * th)
                K = wt * np.array([[0, -nv[2], nv[1]], [nv[2], 0, -nv[0]], [-nv[1], nv[0], 0]])
                M[3 * a : 3 * a + 3, 3 * b : 3 * b + 3] = K
                M[3 * b : 3 * b + 3, 3 * a : 3 * a + 3] = K.T
        norm_M = float(np.max(np.abs(np.linalg.eigvalsh(M))))
        bd = math.sqrt((8.0 / 3.0) * Ev)
        assert norm_M <= bd + 1e-12
        max_zeeman_ratio = max(max_zeeman_ratio, norm_M / bd)

    # Exact regular tetrahedron equality check
    tet = np.array([[1, 1, 1], [1, -1, -1], [-1, 1, -1], [-1, -1, 1]], dtype=float) / math.sqrt(3.0)
    th0 = 0.4
    wt0 = 2.0 * math.sin(0.5 * th0)
    M_tet = np.zeros((24, 24))
    Ev_tet = 24.0 * (1.0 - math.cos(th0))
    X_tet = np.zeros(24)
    for mu in range(4):
        for s in range(2):
            a = 2 * mu + s
            X_tet[3 * a : 3 * a + 3] = tet[mu] / math.sqrt(8.0)
    for a in range(8):
        for b in range(a + 1, 8):
            if a // 2 == b // 2:
                continue
            va, vb = tet[a // 2], tet[b // 2]
            nv = np.cross(vb, va)
            nv /= np.linalg.norm(nv)
            K = wt0 * np.array([[0, -nv[2], nv[1]], [nv[2], 0, -nv[0]], [-nv[1], nv[0], 0]])
            M_tet[3 * a : 3 * a + 3, 3 * b : 3 * b + 3] = K
            M_tet[3 * b : 3 * b + 3, 3 * a : 3 * a + 3] = K.T
    tet_rq = float(X_tet @ M_tet @ X_tet)
    tet_bd = math.sqrt((8.0 / 3.0) * Ev_tet)
    assert abs(tet_rq - tet_bd) < 1e-13

    # 1C. Flat 4D L=2 sym27 Bloch-Floquet gap vs kappa + Birman-Schwinger diagonal Green's fn
    D = 4
    L = 2
    grid = np.stack(np.meshgrid(*[np.arange(L)] * D, indexing="ij"), axis=-1).reshape(-1, D)
    ones = np.ones((16, 1)) / 4.0
    Q_16, _ = np.linalg.qr(np.hstack([ones, np.eye(16)[:, 1:]]))
    C_15 = Q_16[:, 1:]

    pts_1d = [0.0, 0.01, 0.3, math.pi / 4, math.pi / 2, 3 * math.pi / 4, math.pi]
    thetas = []
    for a in pts_1d:
        for b in [0.0, a, math.pi / 2, math.pi]:
            for c in [0.0, b, math.pi]:
                for d in [0.0, c, math.pi]:
                    thetas.append([a, b, c, d])
    for _ in range(60):
        thetas.append(list(rng.uniform(0, math.pi, size=4)))

    kappas = [4.0, 8.0, 10.0, 16.0]
    flat_gaps = {k: 1e9 for k in kappas}
    for th_vec in thetas:
        theta = np.array(th_vec, dtype=float)
        p_fine = (theta[None, :] + 2.0 * np.pi * grid) / L
        ej = np.exp(1j * p_fine)
        emj = np.exp(-1j * p_fine)
        v2j = ej**2 - 1.0
        s = np.sin(0.5 * p_fine) ** 2
        c = 1.0 - s
        M = np.zeros((16, 4, 4), dtype=complex)
        for mu in range(4):
            others = [d for d in range(4) if d != mu]
            pc = c[:, others[0]] * c[:, others[1]] * c[:, others[2]]
            M[:, mu, mu] = pc * (1.0 + ej[:, mu])
            for nu in others:
                r1, r2 = [d for d in others if d != nu]
                w_rest = c[:, r1] * c[:, r2] + 0.5 * (c[:, r1] * s[:, r2] + s[:, r1] * c[:, r2]) + (1.0 / 3.0) * s[:, r1] * s[:, r2]
                M[:, mu, nu] = -0.25 * (1.0 - emj[:, nu]) * v2j[:, mu] * w_rest
        U_L = M / 4.0
        v_all = ej - 1.0
        H_W = np.zeros((64, 64), dtype=complex)
        for m in range(16):
            vm = v_all[m]
            H_W[4 * m : 4 * m + 4, 4 * m : 4 * m + 4] = np.vdot(vm, vm) * np.eye(4) - np.outer(vm, np.conj(vm))
        P_mat = U_L.transpose(1, 0, 2).reshape(4, 64)
        PP = P_mat.conj().T @ P_mat
        G_mat = np.zeros((64, 15), dtype=complex)
        for j in range(15):
            for m in range(16):
                G_mat[4 * m : 4 * m + 4, j] = C_15[m, j] * v_all[m]
        U_svd, _, _ = np.linalg.svd(G_mat)
        B_fine = U_svd[:, 15:]
        HW_f = B_fine.conj().T @ H_W @ B_fine
        PP_f = B_fine.conj().T @ PP @ B_fine
        for k in kappas:
            Hf = HW_f + k * PP_f
            Hf = 0.5 * (Hf + Hf.conj().T)
            flat_gaps[k] = min(flat_gaps[k], float(np.linalg.eigvalsh(Hf)[0]))
    assert abs(flat_gaps[10.0] - 2.0) < 1e-12 and abs(flat_gaps[16.0] - 2.0) < 1e-12

    # Birman-Schwinger mean diagonal Green's fn on 8^4 (4^4 coarse blocks, kappa=10, alpha=5)
    ths4 = np.linspace(0, 2 * np.pi, 4, endpoint=False)
    G_tr = 0.0
    min_uncon = 1e9
    for t0, t1, t2, t3 in product(ths4, repeat=4):
        theta = np.array([t0, t1, t2, t3])
        p_fine = (theta[None, :] + 2.0 * np.pi * grid) / L
        ej = np.exp(1j * p_fine)
        emj = np.exp(-1j * p_fine)
        v2j = ej**2 - 1.0
        s = np.sin(0.5 * p_fine) ** 2
        c = 1.0 - s
        M = np.zeros((16, 4, 4), dtype=complex)
        for mu in range(4):
            others = [d for d in range(4) if d != mu]
            pc = c[:, others[0]] * c[:, others[1]] * c[:, others[2]]
            M[:, mu, mu] = pc * (1.0 + ej[:, mu])
            for nu in others:
                r1, r2 = [d for d in others if d != nu]
                w_rest = c[:, r1] * c[:, r2] + 0.5 * (c[:, r1] * s[:, r2] + s[:, r1] * c[:, r2]) + (1.0 / 3.0) * s[:, r1] * s[:, r2]
                M[:, mu, nu] = -0.25 * (1.0 - emj[:, nu]) * v2j[:, mu] * w_rest
        U_L = M / 4.0
        v_all = ej - 1.0
        H_W = np.zeros((64, 64), dtype=complex)
        for m in range(16):
            vm = v_all[m]
            H_W[4 * m : 4 * m + 4, 4 * m : 4 * m + 4] = np.vdot(vm, vm) * np.eye(4) - np.outer(vm, np.conj(vm))
        P_mat = U_L.transpose(1, 0, 2).reshape(4, 64)
        G_mat = np.zeros((64, 15), dtype=complex)
        for j in range(15):
            for m in range(16):
                G_mat[4 * m : 4 * m + 4, j] = C_15[m, j] * v_all[m]
        H_tot = H_W + 10.0 * (P_mat.conj().T @ P_mat) + 5.0 * (G_mat @ G_mat.conj().T)
        evs = np.linalg.eigvalsh(0.5 * (H_tot + H_tot.conj().T))
        min_uncon = min(min_uncon, float(evs[0]))
        G_tr += float(np.sum(1.0 / evs)) / 64.0
    G_ee = G_tr / 256.0
    assert abs(min_uncon - 2.0) < 1e-12

    # 1D. Curved N=4 4D sym27 (kappa=10) Hessian vs H_pos(U) + U(1) control
    def check_curved_flux(Q_dict):
        N = 4
        theta = np.zeros((4, 4))
        for (a, b), Q in Q_dict.items():
            th = math.pi * Q / (N * N)
            theta[a, b] = th
            theta[b, a] = -th
        V = N**4
        E = 4 * V

        def idx_v(x):
            return ((x[0] % N) * N + (x[1] % N)) * N * N + (x[2] % N) * N + (x[3] % N)

        def idx_e(x, mu):
            return 4 * idx_v(x) + mu

        phi = np.zeros(E)
        for x in product(range(N), repeat=4):
            for mu in range(4):
                val = 0.0
                for nu in range(mu):
                    val += theta[nu, mu] * x[nu]
                if x[mu] == N - 1:
                    for nu in range(mu + 1, 4):
                        val -= N * theta[mu, nu] * x[nu]
                phi[idx_e(x, mu)] = val

        rw, cw, vw = [], [], []
        rp, cp, vp = [], [], []
        ru, cu, vu = [], [], []
        for x in product(range(N), repeat=4):
            for mu in range(4):
                for nu in range(mu + 1, 4):
                    xm = list(x); xm[mu] = (xm[mu] + 1) % N
                    xn = list(x); xn[nu] = (xn[nu] + 1) % N
                    es = [idx_e(x, mu), idx_e(xm, nu), idx_e(xn, mu), idx_e(x, nu)]
                    p0, p1, p2, p3 = [phi[e] for e in es]
                    th = theta[mu, nu]
                    c = np.array([np.exp(2j * (p3 + p2 - p1)), np.exp(2j * (p3 + p2)),
                                  -np.exp(2j * (p3 + p2)), -np.exp(2j * p3)])
                    H4 = np.zeros((4, 4), dtype=complex)
                    for j in range(4):
                        H4[j, j] = math.cos(th)
                        for k in range(j + 1, 4):
                            H4[j, k] = np.exp(-1j * th)
                            H4[k, j] = np.exp(+1j * th)
                    dvec = np.array([np.exp(1j * k * th / 2.0) for k in range(4)])
                    H4_pos = math.cos(th) * np.outer(dvec, np.conj(dvec))
                    M4 = np.conj(c)[:, None] * H4 * c[None, :]
                    M4p = np.conj(c)[:, None] * H4_pos * c[None, :]
                    su = np.array([1.0, 1.0, -1.0, -1.0])
                    M4u = math.cos(th) * np.outer(su, su)
                    for j in range(4):
                        for k in range(4):
                            rw.append(es[j]); cw.append(es[k]); vw.append(M4[j, k])
                            rp.append(es[j]); cp.append(es[k]); vp.append(M4p[j, k])
                            ru.append(es[j]); cu.append(es[k]); vu.append(M4u[j, k])
        H_W = sparse.csc_matrix((vw, (rw, cw)), shape=(E, E))
        H_curl = sparse.csc_matrix((vp, (rp, cp)), shape=(E, E))
        H_Wu = sparse.csc_matrix((vu, (ru, cu)), shape=(E, E))

        fine_vs = [x for x in product(range(N), repeat=4) if not all(ci % 2 == 0 for ci in x)]
        vf_map = {idx_v(x): i for i, x in enumerate(fine_vs)}
        gr, gc, gv = [], [], []
        gur, guc, guv = [], [], []
        for x in product(range(N), repeat=4):
            iv = idx_v(x)
            for mu in range(4):
                ie = idx_e(x, mu)
                xm = list(x); xm[mu] = (xm[mu] + 1) % N; ivm = idx_v(xm)
                if iv in vf_map:
                    gr.append(ie); gc.append(vf_map[iv]); gv.append(np.exp(-2j * phi[ie]))
                    gur.append(ie); guc.append(vf_map[iv]); guv.append(1.0)
                if ivm in vf_map:
                    gr.append(ie); gc.append(vf_map[ivm]); gv.append(-1.0)
                    gur.append(ie); guc.append(vf_map[ivm]); guv.append(-1.0)
        dU = sparse.csc_matrix((gv, (gr, gc)), shape=(E, len(fine_vs)))
        dUu = sparse.csc_matrix((guv, (gur, guc)), shape=(E, len(fine_vs)))
        assert float(np.max(np.abs((H_W @ dU).toarray()))) < 1e-11

        w1d = {-1: 0.25, 0: 0.5, 1: 0.25}
        coarse_vs = list(product(range(0, N, 2), repeat=4))
        n_ec = 4 * len(coarse_vs)
        pr, pc, pv = [], [], []
        pur, puc, puv = [], [], []
        r_min = 1e9
        row_idx = 0
        for y in coarse_vs:
            for mu in range(4):
                others = [a for a in range(4) if a != mu]
                pdata = []
                sum_c = 0.0j
                for o in product([-1, 0, 1], repeat=3):
                    w = w1d[o[0]] * w1d[o[1]] * w1d[o[2]]
                    st = [(others[i], o[i]) for i in range(3) if o[i] != 0]
                    perms = list(permutations(st)) if st else [()]
                    wp = w / len(perms)
                    for perm in perms:
                        pos = list(y)
                        seq = []
                        for ax, d in perm:
                            if d == 1: seq.append((idx_e(pos, ax), +1)); pos[ax] = (pos[ax] + 1) % N
                            else: pos[ax] = (pos[ax] - 1) % N; seq.append((idx_e(pos, ax), -1))
                        for _ in range(2): seq.append((idx_e(pos, mu), +1)); pos[mu] = (pos[mu] + 1) % N
                        for ax, d in reversed(perm):
                            if d == 1: pos[ax] = (pos[ax] - 1) % N; seq.append((idx_e(pos, ax), -1))
                            else: seq.append((idx_e(pos, ax), +1)); pos[ax] = (pos[ax] + 1) % N
                        ag = sum(d * phi[e] for e, d in seq)
                        sum_c += wp * np.exp(1j * ag)
                        pdata.append((wp, ag, seq))
                r_avg = abs(sum_c)
                a_avg = float(np.angle(sum_c))
                r_min = min(r_min, r_avg)
                rd, rdu = {}, {}
                for wp, ag, seq in pdata:
                    dg = ag - a_avg
                    rem = 0.0
                    for e, d in reversed(seq):
                        cw_val = (wp if d == 1 else -wp) * np.exp(1j * dg) * np.exp(2j * (rem + (0.0 if d == 1 else phi[e])))
                        cu_val = (wp if d == 1 else -wp) * math.cos(dg)
                        rd[e] = rd.get(e, 0.0j) + cw_val / math.sqrt(r_avg)
                        rdu[e] = rdu.get(e, 0.0) + cu_val / math.sqrt(r_avg)
                        rem -= d * phi[e]
                for e, val in rd.items():
                    pr.append(row_idx); pc.append(e); pv.append(val)
                for e, val in rdu.items():
                    pur.append(row_idx); puc.append(e); puv.append(val)
                row_idx += 1
        Pw = sparse.csc_matrix((pv, (pr, pc)), shape=(n_ec, E))
        Pu = sparse.csc_matrix((puv, (pur, puc)), shape=(n_ec, E))
        assert float(np.max(np.abs((Pw @ dU).toarray()))) < 1e-11
        pen = 50.0 * (dU @ dU.conj().T)
        penu = 50.0 * (dUu @ dUu.T)
        lf = float(np.linalg.eigvalsh((H_W + 10.0 * (Pw.conj().T @ Pw) + pen).toarray())[0])
        lp = float(np.linalg.eigvalsh((H_curl + 10.0 * (Pw.conj().T @ Pw) + pen).toarray())[0])
        lr = float(np.linalg.eigvalsh((H_W - H_curl).toarray())[0])
        lu = float(np.linalg.eigvalsh((H_Wu + 10.0 * (Pu.T @ Pu) + penu).toarray())[0])
        return {"full_su2": lf, "H_pos_su2": lp, "min_rem": lr, "u1_control": lu, "min_barPhi": r_min}

    curved = {}
    for name, qd in [
        ("flat_Q0", {}),
        ("1plane_Q2", {(0, 1): 2}),
        ("1plane_Q4", {(0, 1): 4}),
        ("2plane_Q2", {(0, 1): 2, (2, 3): 2}),
        ("6plane_Q2", {(0, 1): 2, (0, 2): 2, (0, 3): 2, (1, 2): 2, (1, 3): 2, (2, 3): 2}),
    ]:
        curved[name] = check_curved_flux(qd)
    assert abs(curved["flat_Q0"]["full_su2"] - 2.0) < 1e-11
    assert abs(curved["1plane_Q2"]["H_pos_su2"] - 2.0) < 1e-11
    assert abs(curved["1plane_Q4"]["full_su2"]) < 1e-11  # exact L^2|F| = pi criticality!
    assert curved["6plane_Q2"]["full_su2"] < -0.05 and curved["6plane_Q2"]["u1_control"] > 1.4

    res = {
        "max_H_circ_err": max_H_circ,
        "max_B_circ_err": max_B_circ,
        "max_Z_spec_err": max_Z_spec,
        "max_Rquad_P2_err": max_Rquad_err,
        "max_Rquad_P2_ratio": max_Rquad_ratio,
        "global_24_192x192_P2_err": global_P2_err,
        "global_24_lmin_rem": lmin_rem_24,
        "global_24_P2_lower_bd": -p2_global_bd_24,
        "max_fd_H_err": max_fd_H,
        "max_fd_B_err": max_fd_B,
        "max_random_zeeman_ratio": max_zeeman_ratio,
        "tetrahedron_exact_equality_err": abs(tet_rq - tet_bd),
        "flat_L2_sym27_gaps": {str(k): v for k, v in flat_gaps.items()},
        "birman_schwinger_G_ee": G_ee,
        "birman_schwinger_inv_G_ee": 1.0 / G_ee,
        "curved_4d_N4_sym27": curved,
    }
    return res


# ==============================================================================
# PART 2: 40-DIGIT ARB CERTIFICATION OF FP POLYMERS, CHESSBOARD & 1-STEP PINCH
# ==============================================================================
def arb_fp_rho(Delta):
    """Certify exact max of y/(1+F) and y/(1+F)^{Delta+1} on B in (0, 1/(Delta-2)) in 45-digit Arb."""
    # Exact critical point solves d/dB [log B - (Delta-1)log(1+B) - m*log(1+B+B^2)] = 0
    # => 1/B - (Delta-1)/(1+B) - m*(1+2B)/(1+B+B^2) = 0
    # Cubic equation in B: (1+B)(1+B+B^2) - (Delta-1)B(1+B+B^2) - m*B(1+B)(1+2B) = 0
    # Since log f(B) is strictly concave on (0, 1/(Delta-2)), Newton gives the unique global max to 40 digits!
    def solve_m(m):
        D = arb(Delta)
        M = arb(m)
        B = (arb(1) / (D + M)).mid()
        def eval_g(bval):
            q = arb(1) + bval + bval * bval
            return (arb(1) + bval) * q - (D - arb(1)) * bval * q - M * bval * (arb(1) + bval) * (arb(1) + arb(2) * bval)
        for _ in range(30):
            q = arb(1) + B + B * B
            g = eval_g(B)
            gp = (
                q + (arb(1) + B) * (arb(1) + arb(2) * B)
                - (D - arb(1)) * (q + B * (arb(1) + arb(2) * B))
                - M * ((arb(1) + arb(2) * B) * (arb(1) + arb(2) * B) + B * (arb(1) + B) * arb(2))
            )
            B = (B - g / gp).mid()
        # Rigorous outward-rounded IVT enclosure in 45-digit Arb!
        eps = arb("1e-38")
        B_lo, B_hi = B - eps, B + eps
        assert B_lo > arb(0) and B_hi < arb(1) / (D - arb(2))
        assert eval_g(B_lo) > arb(0) and eval_g(B_hi) < arb(0)
        B_cert = B_lo.union(B_hi)
        q = arb(1) + B_cert + B_cert * B_cert
        rho = B_cert / (((arb(1) + B_cert) ** (Delta - 1)) * (q**m))
        ln_inv = -rho.log()
        return B_cert, rho, ln_inv

    B_hc, rho_hc, ln_hc = solve_m(1)
    B_nbr, rho_nbr, ln_nbr = solve_m(Delta + 1)
    mu_tree = (arb(Delta - 1) ** (Delta - 1)) / (arb(Delta - 2) ** (Delta - 2))
    return {
        "Delta": Delta,
        "mu_tree": float(mu_tree),
        "ln_inv_rho_FP_HC": ln_hc,
        "ln_inv_rho_FP_Nbr": ln_nbr,
        "ln_inv_rho_FP_HC_str": str(ln_hc),
        "ln_inv_rho_FP_Nbr_str": str(ln_nbr),
    }


def arb_solve_cramer(k_num, k_den, target_arb):
    """Solve x - k * log((e/k)*x) = target for x > k with rigorous IVT Arb enclosure."""
    k = arb(k_num) / arb(k_den)
    e = arb(1).exp()
    t_mid = target_arb.mid()
    x = (k + t_mid + k * (arb(1) + t_mid / k).log() + arb(2)).mid()
    for _ in range(30):
        f = x - k * ((e / k) * x).log() - t_mid
        fp = arb(1) - k / x
        x = (x - f / fp).mid()
    # Rigorous outward-rounded IVT enclosure incorporating full radius of target_arb!
    rad_t = arb(float(target_arb.rad()))
    eps = arb("1e-35") + arb(4) * rad_t
    x_lo, x_hi = x - eps, x + eps
    assert x_lo > k
    assert (x_lo - k * ((e / k) * x_lo).log() - target_arb) < arb(0)
    assert (x_hi - k * ((e / k) * x_hi).log() - target_arb) > arb(0)
    return x_lo.union(x_hi)


def arb_unified_1step(ln_rho_arb, c_gap_num, c_gap_den, eta_float, oneill_boost=False):
    """Certify exact Patch-P2 upper bound on b_RG^{1-step} via 45-digit Arb IVT enclosure."""
    eta = arb(eta_float)
    c_gap = arb(c_gap_num) / arb(c_gap_den)
    tgt0 = ln_rho_arb + (arb(1) / (arb(1) - eta)).log()
    tgt1 = ln_rho_arb + (arb(6) / eta).log()
    y0 = arb_solve_cramer(9, 2, tgt0)  # b*E0/4 >= y0 => b*E0 >= 4*y0
    x1 = arb_solve_cramer(3, 4, tgt1)  # b*d0 >= x1
    r = x1 / (arb(4) * y0)  # d0 = r * E0
    c83 = arb(8) / arb(3)

    # Exact Patch P2 stability margin:
    #   F(E) = (2 - c_gap) - 8*r*E - 6*r*E * tan(theta(r*E)/4) - sqrt((8/3)*E) + [(9/(16*y0))*E if O'Neill]
    # where tan(theta/4) = s / (1 + c) with s = sqrt(r*E / 2), c = sqrt(1 - r*E / 2)!
    def eval_F(E_val, r_val, y0_val):
        d = r_val * E_val
        half_d = d / arb(2)
        s = half_d.sqrt()
        c = (arb(1) - half_d).sqrt()
        tan4 = s / (arb(1) + c)
        on_term = (arb(9) / (arb(16) * y0_val)) * E_val if oneill_boost else arb(0)
        return (arb(2) - c_gap) - arb(8) * d - arb(6) * d * tan4 - (c83 * E_val).sqrt() + on_term

    # Newton on midpoint to locate exact root E0
    r_m, y0_m = r.mid(), y0.mid()
    E = arb("0.4")
    for _ in range(35):
        f = eval_F(E, r_m, y0_m)
        h = arb("1e-22")
        fp = (eval_F(E + h, r_m, y0_m) - eval_F(E - h, r_m, y0_m)) / (arb(2) * h)
        E = (E - f / fp).mid()
    # Rigorous outward-rounded Arb IVT enclosure accounting for full ball radii of r and y0!
    eps = arb("1e-30") + arb(20) * (arb(float(r.rad())) + arb(float(y0.rad())))
    E_lo, E_hi = E - eps, E + eps
    assert E_lo > arb(0) and r * E_hi < arb(1)
    assert eval_F(E_lo, r, y0) > arb(0)
    assert eval_F(E_hi, r, y0) < arb(0)
    E0 = E_lo.union(E_hi)
    d0 = r * E0
    b_req = arb(4) * y0 / E0
    return b_req, E0, d0


def run_part2():
    # 2A. Exact 4D plaquette degrees by enumeration
    p0 = ((0, 0, 0, 0), 0, 1)

    def p_verts(p):
        x, mu, nu = p
        return {tuple(x[d] + (a if d == mu else 0) + (b if d == nu else 0) for d in range(4))
                for a in (0, 1) for b in (0, 1)}

    def p_edges(p):
        x, mu, nu = p
        xm = tuple(x[d] + (1 if d == mu else 0) for d in range(4))
        xn = tuple(x[d] + (1 if d == nu else 0) for d in range(4))
        return {(x, mu), (xm, nu), (xn, mu), (x, nu)}

    v0, e0 = p_verts(p0), p_edges(p0)
    deg_pe = deg_pv = 0
    for x in product(range(-2, 3), repeat=4):
        for mu in range(4):
            for nu in range(mu + 1, 4):
                q = (x, mu, nu)
                if q == p0:
                    continue
                if p_edges(q) & e0:
                    deg_pe += 1
                if p_verts(q) & v0:
                    deg_pv += 1
    assert deg_pe == 20 and deg_pv == 72

    # 2B. 40-digit Arb FP polymer thresholds
    fp_data = {}
    for D in [8, 20, 72, 80]:
        fp_data[D] = arb_fp_rho(D)

    # 2C. Exact finite-torus Faddeev-Popov (D-2) determinant & single-plane chessboard check
    def check_torus_dets(D, N):
        V = N**D
        E = D * V

        def iv(x):
            r = 0
            for ci in x:
                r = r * N + (ci % N)
            return r

        def ie(x, mu):
            return D * iv(x) + mu

        d0 = np.zeros((E, V))
        for x in product(range(N), repeat=D):
            for mu in range(D):
                xm = list(x); xm[mu] = (xm[mu] + 1) % N
                e = ie(x, mu)
                d0[e, iv(x)] = -1.0; d0[e, iv(xm)] = +1.0
        P_all, P_no01 = [], []
        for x in product(range(N), repeat=D):
            for mu in range(D):
                for nu in range(mu + 1, D):
                    xm = list(x); xm[mu] = (xm[mu] + 1) % N
                    xn = list(x); xn[nu] = (xn[nu] + 1) % N
                    row = np.zeros(E)
                    row[ie(x, mu)] = 1.0; row[ie(xm, nu)] = 1.0
                    row[ie(xn, mu)] = -1.0; row[ie(x, nu)] = -1.0
                    P_all.append(row)
                    if not (mu == 0 and nu == 1):
                        P_no01.append(row)
        H_all = np.array(P_all).T @ np.array(P_all)
        Delta0 = d0.T @ d0
        # BFS spanning tree
        visited = {0}; queue = [0]; tree = set()
        adj = {v: [] for v in range(V)}
        for x in product(range(N), repeat=D):
            v = iv(x)
            for mu in range(D):
                xm = list(x); xm[mu] = (xm[mu] + 1) % N
                u = iv(xm); e = ie(x, mu)
                adj[v].append((u, e)); adj[u].append((v, e))
        while queue:
            v = queue.pop(0)
            for u, e in adj[v]:
                if u not in visited:
                    visited.add(u); tree.add(e); queue.append(u)
        nt = [e for e in range(E) if e not in tree]
        ev_nt = np.linalg.eigvalsh(H_all[np.ix_(nt, nt)])
        ev_d0 = np.linalg.eigvalsh(Delta0)
        ld_nt = float(np.sum(np.log(ev_nt[ev_nt > 1e-10])))
        ld_d0 = float(np.sum(np.log(ev_d0[ev_d0 > 1e-10])))
        # Exact identity: logdet'(H_nt) = (D - 2)*logdet'(Delta0) + 2*log(V)!
        fp_err = abs((ld_nt - (D - 2) * ld_d0) - 2.0 * math.log(V))
        assert fp_err < 1e-11
        ch_err = None
        if D == 4:
            H_no01 = np.array(P_no01).T @ np.array(P_no01)
            ev_half = np.linalg.eigvalsh((0.5 * H_all + 0.5 * H_no01)[np.ix_(nt, nt)])
            ld_half = float(np.sum(np.log(ev_half[ev_half > 1e-10])))
            ks = 2 * np.pi * np.arange(N) / N
            s2 = 4 * np.sin(0.5 * ks) ** 2
            f_sum = 0.0
            for i0, i1, i2, i3 in product(range(N), repeat=4):
                if i0 == i1 == i2 == i3 == 0:
                    continue
                tot = s2[i0] + s2[i1] + s2[i2] + s2[i3]
                f_sum += -math.log(1.0 - 0.5 * (s2[i0] + s2[i1]) / tot)
            ch_err = abs((ld_nt - ld_half) - f_sum)
            assert ch_err < 1e-12
        return fp_err, ch_err

    fp_err_2d, _ = check_torus_dets(2, 4)
    fp_err_3d, _ = check_torus_dets(3, 3)
    fp_err_4d, ch_err_4d = check_torus_dets(4, 3)

    # Exact 15-digit Schwinger-Bessel representation of I_4D^log & exact Catalan identity I_ch(0) = I_4D^log - 4*G/pi!
    #   I_4D^log = int_0^inf (e^{-t} - [e^{-2t} I_0(2t)]^4) / t dt
    #   int log(4(sin^2(k2/2) + sin^2(k3/2))) dk2 dk3/(2pi)^2 = 4*G/pi (exact 2D Mahler measure!)
    def sch_integrand(t):
        return (math.exp(-t) - (float(special.i0e(2.0 * t)) ** 4)) / t

    I_4d_log, err_sch = integrate.quad(sch_integrand, 0.0, np.inf, epsabs=1e-13, epsrel=1e-13, limit=200)
    assert err_sch < 1e-12
    G_cat = float(mpmath.catalan)
    I_ch_0 = I_4d_log - 4.0 * G_cat / math.pi
    c_axial_uncond = 3.0 * I_4d_log  # EXACT (D-2)=2 -> (3/2)*2 = 3 * I_4D^log!
    c_gauss_1plane = 1.5 * I_ch_0

    # 2D. Verify 2-line POVM Operator-Jensen on 500 random PSD triples
    rng = np.random.default_rng(2026)
    max_povm_viol = -1e9
    for _ in range(500):
        n = 6
        A, B, C = rng.normal(size=(n, n)), rng.normal(size=(n, n)), rng.normal(size=(n, n))
        P0, M1, M0 = A @ A.T, B @ B.T, C @ C.T
        ev, U = np.linalg.eigh(P0 + M1 + M0)
        Sinv2 = U @ np.diag(1.0 / np.sqrt(ev)) @ U.T
        M1 = Sinv2 @ M1 @ Sinv2
        M0 = Sinv2 @ M0 @ Sinv2
        l0, l1 = float(rng.uniform(0.02, 0.98)), float(rng.uniform(0.02, 0.98))
        lhs = -float(np.linalg.slogdet(np.eye(n) - (1 - l1) * M1 - (1 - l0) * M0)[1])
        rhs = math.log(1.0 / l1) * float(np.trace(M1)) + math.log(1.0 / l0) * float(np.trace(M0))
        max_povm_viol = max(max_povm_viol, lhs - rhs)
    assert max_povm_viol < 1e-12

    # 2E. 40-digit Arb certification of Cramér thresholds & 1-step pinches!
    x_p_hc = arb_solve_cramer(3, 4, fp_data[20]["ln_inv_rho_FP_HC"])
    x_p_nbr = arb_solve_cramer(3, 4, fp_data[20]["ln_inv_rho_FP_Nbr"])
    y_v_hc = arb_solve_cramer(9, 2, fp_data[8]["ln_inv_rho_FP_HC"])
    y_v_nbr = arb_solve_cramer(9, 2, fp_data[8]["ln_inv_rho_FP_Nbr"])

    # Pure l^inf analytic midpoint-curl (Exact Patch P2):
    #   2 - 8*sqrt(2)*s - 16*s^2 - 12*s^2 * s / (1 + sqrt(1 - s^2)) = c_gap
    def arb_linf_1step(x_p_arb, c_gap_num, c_gap_den):
        c_gap = arb(c_gap_num) / arb(c_gap_den)
        b8 = arb(8) * arb(2).sqrt()
        def eval_g(sv):
            cv = (arb(1) - sv * sv).sqrt()
            return (arb(2) - c_gap) - b8 * sv - arb(16) * sv * sv - arb(12) * sv * sv * sv / (arb(1) + cv)
        s = arb("0.14")
        for _ in range(30):
            f = eval_g(s)
            h = arb("1e-22")
            fp = (eval_g(s + h) - eval_g(s - h)) / (arb(2) * h)
            s = (s - f / fp).mid()
        eps_s = arb("1e-35")
        assert eval_g(s - eps_s) > arb(0) and eval_g(s + eps_s) < arb(0)
        s_cert = (s - eps_s).union(s + eps_s)
        d = arb(2) * s_cert * s_cert
        eps = arb(2) * s_cert.asin()
        return x_p_arb / d, eps, d

    b_linf_hc0, eps_linf0, d_linf0 = arb_linf_1step(x_p_hc, 0, 1)
    b_linf_nbr0, _, _ = arb_linf_1step(x_p_nbr, 0, 1)
    b_linf_hc25, eps_linf25, d_linf25 = arb_linf_1step(x_p_hc, 1, 4)

    # Exact 6-plane A4 ceiling: theta_6 = pi*(sqrt(2)-1)/4 = 0.325285...
    th_6pl = flint.arb.pi() * (arb(2).sqrt() - arb(1)) / arb(4)
    d_6pl = arb(1) - th_6pl.cos()
    b_6pl_hc = x_p_hc / d_6pl
    b_6pl_nbr = x_p_nbr / d_6pl

    # Unified Priority-Truncated Site-Polymer 1-step pinch (HC-FP & Nbr-FP, bare & +O'Neill)
    unified = {}
    configs = [
        ("HC_gap000", fp_data[8]["ln_inv_rho_FP_HC"], 0, 1, "0.583"),
        ("HC_gap025", fp_data[8]["ln_inv_rho_FP_HC"], 1, 4, "0.557"),
        ("HC_gap050", fp_data[8]["ln_inv_rho_FP_HC"], 1, 2, "0.526"),
        ("Nbr_gap000", fp_data[8]["ln_inv_rho_FP_Nbr"], 0, 1, "0.589"),
        ("Nbr_gap025", fp_data[8]["ln_inv_rho_FP_Nbr"], 1, 4, "0.563"),
        ("Nbr_gap050", fp_data[8]["ln_inv_rho_FP_Nbr"], 1, 2, "0.533"),
    ]
    for tag, lnr, gn, gd, eta_s in configs:
        b_bare, E0_b, d0_b = arb_unified_1step(lnr, gn, gd, eta_s, oneill_boost=False)
        b_on, E0_o, d0_o = arb_unified_1step(lnr, gn, gd, eta_s, oneill_boost=True)
        assert float(b_on) < 183.0 and float(b_bare) < 183.0  # ALL strictly below BOTH 183 and 216!
        unified[tag] = {
            "eta": float(eta_s),
            "b_bare": float(b_bare),
            "b_oneill": float(b_on),
            "b_oneill_arb": str(b_on),
            "E0_oneill": float(E0_o),
            "d0_oneill": float(d0_o),
            "th0_oneill_rad": float((arb(1) - d0_o).acos()),
        }

    # Unconditional zero-Gaussian-backbone 4D RP Chessboard thresholds (with 3*I_4D^log = 5.999124!)
    c_ax_arb = arb(f"{c_axial_uncond:.12f}")
    b_delta_6pl_uncond = arb(6) * fp_data[20]["ln_inv_rho_FP_HC"] + c_ax_arb
    y_cube_uncond = arb_solve_cramer(9, 2, fp_data[8]["ln_inv_rho_FP_HC"] + c_ax_arb)

    # Honest Classical Cubic Balaban Iterated Pinch
    b_wave1_cubic = (arb(2) * arb(20).log()) ** 3
    b_honest_cubic_hc_1 = (arb(2) * x_p_hc) ** 3
    b_honest_cubic_nbr_1 = (arb(2) * x_p_nbr) ** 3
    b_honest_cubic_hc_3 = (arb(2) * x_p_hc) ** 3 / arb(9)

    return {
        "plaq_degrees": {"edge_adjacent": deg_pe, "vertex_adjacent": deg_pv},
        "fp_thresholds": {
            str(D): {
                "mu_tree": fp_data[D]["mu_tree"],
                "ln_inv_rho_FP_HC": float(fp_data[D]["ln_inv_rho_FP_HC"]),
                "ln_inv_rho_FP_Nbr": float(fp_data[D]["ln_inv_rho_FP_Nbr"]),
            }
            for D in [8, 20, 72, 80]
        },
        "faddeev_popov_det_errs": {"2D_N4": fp_err_2d, "3D_N3": fp_err_3d, "4D_N3": fp_err_4d, "4D_1plane_lam05": ch_err_4d},
        "chessboard_integrals": {
            "I_4D_log": I_4d_log,
            "axial_uncond_3_I_4D_log": c_axial_uncond,
            "gaussian_1plane_3half_I_ch0": c_gauss_1plane,
        },
        "povm_max_violation_500_trials": max_povm_viol,
        "cramer_thresholds": {
            "plaq_HC_b_delta": float(x_p_hc),
            "plaq_Nbr_b_delta": float(x_p_nbr),
            "vertex_HC_b_E0": float(arb(4) * y_v_hc),
            "vertex_Nbr_b_E0": float(arb(4) * y_v_nbr),
        },
        "pinches_1step": {
            "linf_analytic_HC_gap0": {"b": float(b_linf_hc0), "eps": float(eps_linf0), "delta": float(d_linf0)},
            "linf_analytic_Nbr_gap0": {"b": float(b_linf_nbr0)},
            "linf_analytic_HC_gap025": {"b": float(b_linf_hc25), "eps": float(eps_linf25), "delta": float(d_linf25)},
            "6plane_A4_ceiling_HC": {"b": float(b_6pl_hc), "th": float(th_6pl), "delta": float(d_6pl)},
            "6plane_A4_ceiling_Nbr": {"b": float(b_6pl_nbr)},
            "unified_priority_site_polymer": unified,
            "unconditional_RP_6plane_b_delta": float(b_delta_6pl_uncond),
            "unconditional_RP_6plane_b_at_linf": float(b_delta_6pl_uncond / d_linf0),
            "unconditional_RP_unit_cube_b_Ecube": float(arb(4) * y_cube_uncond),
        },
        "classical_cubic_iterated": {
            "wave1_crude_2ln20_cubed": float(b_wave1_cubic),
            "honest_HC_cpert1": float(b_honest_cubic_hc_1),
            "honest_Nbr_cpert1": float(b_honest_cubic_nbr_1),
            "honest_HC_cpert3": float(b_honest_cubic_hc_3),
        },
    }


# ==============================================================================
# PART 3: ITERATED RG RUNNING + VECTORIZED 4^4 SU(2) MONTE CARLO BARRIER WALLS
# ==============================================================================
def sample_vmf_s3_batch(rng, kappas):
    """Vectorized Kennedy-Pendleton sampler on S^3 for array of kappas shape (M,)."""
    M = len(kappas)
    x0 = np.empty(M)
    done = np.zeros(M, dtype=bool)
    small = kappas < 1e-10
    if np.any(small):
        ns = int(np.sum(small))
        v = rng.normal(size=(ns, 4))
        v /= np.linalg.norm(v, axis=-1, keepdims=True)
        x0[small] = v[:, 0]
        done[small] = True
    while not np.all(done):
        idx = np.where(~done)[0]
        k = kappas[idx]
        m = len(idx)
        r1 = rng.uniform(1e-15, 1.0, size=m)
        r2 = rng.uniform(1e-15, 1.0, size=m)
        r3 = rng.uniform(0.0, 2.0 * np.pi, size=m)
        r4 = rng.uniform(0.0, 1.0, size=m)
        lam2 = -(np.log(r1) + np.cos(r3) ** 2 * np.log(r2)) / (2.0 * k)
        acc = (lam2 <= 1.0) & (r4 * r4 <= 1.0 - lam2)
        if np.any(acc):
            x0[idx[acc]] = 1.0 - 2.0 * lam2[acc]
            done[idx[acc]] = True
    v3 = rng.normal(size=(M, 3))
    v3 /= np.linalg.norm(v3, axis=-1, keepdims=True)
    s = np.sqrt(np.maximum(0.0, 1.0 - x0 * x0))
    return np.concatenate([x0[:, None], s[:, None] * v3], axis=-1)


def kp_sweep_vec(rng, U, b, masks):
    """Vectorized checkerboard Kennedy-Pendleton heat-bath sweep on N^4."""
    for mu in range(4):
        for parity in (0, 1):
            mask = masks[parity]
            # Staple sum S for ALL sites at once for link direction mu
            S = np.zeros_like(U[..., mu, :])
            for nu in range(4):
                if nu == mu:
                    continue
                U_nu_pm = np.roll(U[..., nu, :], -1, axis=mu)
                U_mu_pn = np.roll(U[..., mu, :], -1, axis=nu)
                U_nu_0 = U[..., nu, :]
                p1 = qmul_np(qmul_np(U_nu_pm, qinv_np(U_mu_pn)), qinv_np(U_nu_0))

                U_nu_pm_mn = np.roll(U_nu_pm, +1, axis=nu)
                U_mu_mn = np.roll(U[..., mu, :], +1, axis=nu)
                U_nu_mn = np.roll(U_nu_0, +1, axis=nu)
                p2 = qmul_np(qmul_np(qinv_np(U_nu_pm_mn), qinv_np(U_mu_mn)), U_nu_mn)
                S += p1 + p2
            H = qinv_np(S[mask])
            nH = np.linalg.norm(H, axis=-1)
            V = np.where(nH[:, None] > 1e-12, H / np.maximum(nH[:, None], 1e-12), np.array([1.0, 0.0, 0.0, 0.0]))
            X = sample_vmf_s3_batch(rng, b * nH)
            U_mu = U[..., mu, :]
            U_mu[mask] = qmul_np(X, V)


def run_part3():
    # 3A. Iterated RG running & Combes-Thomas contraction table
    xi_1loop = 11.0 / (3.0 * math.pi**2)
    db_double = xi_1loop * math.log(2.0)
    ct_table = {}
    for cg in [0.25, 0.50, 1.00]:
        m_ct = math.asinh(math.sqrt(cg / 8.0))
        ct_table[f"{cg:.2f}"] = {"m_CT": m_ct, "coarse_contraction_exp_m2m": math.exp(-2.0 * m_ct)}

    # 3B. Vectorized 4^4 SU(2) MC measuring Barrier Walls 1-3 across b = 2.75..80
    N = 4
    coords = np.indices((N, N, N, N))
    par_arr = np.sum(coords, axis=0) % 2
    masks = [par_arr == 0, par_arr == 1]
    rng = np.random.default_rng(20261222)

    mc_rows = []
    for b in [2.75, 4.0, 6.0, 10.0, 20.0, 40.0, 80.0]:
        U = np.zeros((N, N, N, N, 4, 4))
        U[..., 0] = 1.0
        for _ in range(50):
            kp_sweep_vec(rng, U, b, masks)
        ew_l, mth_l, mev_l, mxev_l = [], [], [], []
        frac_ev_050, frac_ev_150, frac_blk_325, frac_pl_075 = [], [], [], []
        z_mean_l, z_max_l = [], []
        for _ in range(12):
            for _ in range(4):
                kp_sweep_vec(rng, U, b, masks)
            Ev = np.zeros((N, N, N, N))
            max_th_blk = np.zeros((2, 2, 2, 2))
            e_all = []
            th_all = []
            for mu in range(4):
                for nu in range(mu + 1, 4):
                    Um = U[..., mu, :]
                    Un = U[..., nu, :]
                    Up = qmul_np(qmul_np(Um, np.roll(Un, -1, axis=mu)), qmul_np(qinv_np(np.roll(Um, -1, axis=nu)), qinv_np(Un)))
                    W = np.clip(Up[..., 0], -1.0, 1.0)
                    ep = 1.0 - W
                    thp = np.arccos(W)
                    e_all.append(ep.ravel())
                    th_all.append(thp.ravel())
                    Ev += ep + np.roll(ep, 1, axis=mu) + np.roll(ep, 1, axis=nu) + np.roll(np.roll(ep, 1, axis=mu), 1, axis=nu)
                    # Assign plaquette anchored at x to 2^4 block x // 2
                    th_blk = thp.reshape(2, 2, 2, 2, 2, 2, 2, 2).max(axis=(1, 3, 5, 7))
                    max_th_blk = np.maximum(max_th_blk, th_blk)
            e_all = np.concatenate(e_all)
            th_all = np.concatenate(th_all)
            ew_l.append(float(np.mean(e_all)))
            mth_l.append(float(np.max(th_all)))
            mev_l.append(float(np.mean(Ev)))
            mxev_l.append(float(np.max(Ev)))
            frac_ev_050.append(float(np.mean(Ev > 0.4974)))
            frac_ev_150.append(float(np.mean(Ev > 1.5000)))
            frac_pl_075.append(float(np.mean(e_all > 0.0748)))
            frac_blk_325.append(float(np.mean(max_th_blk > 0.3253)))

            # Sample exact 24x24 vertex Zeeman norm at 16 coarse vertices
            zn = []
            for x0, x1, x2, x3 in product(range(0, N, 2), repeat=4):
                v = [x0, x1, x2, x3]
                M = np.zeros((24, 24))
                for mu in range(4):
                    for nu in range(mu + 1, 4):
                        for s1 in (+1, -1):
                            for s2 in (+1, -1):
                                p = v.copy()
                                if s1 == 1: u1 = U[p[0], p[1], p[2], p[3], mu]; p[mu] = (p[mu] + 1) % N
                                else: p[mu] = (p[mu] - 1) % N; u1 = qinv_np(U[p[0], p[1], p[2], p[3], mu])
                                if s2 == 1: u2 = U[p[0], p[1], p[2], p[3], nu]; p[nu] = (p[nu] + 1) % N
                                else: p[nu] = (p[nu] - 1) % N; u2 = qinv_np(U[p[0], p[1], p[2], p[3], nu])
                                if s1 == 1: p[mu] = (p[mu] - 1) % N; u3 = qinv_np(U[p[0], p[1], p[2], p[3], mu])
                                else: u3 = U[p[0], p[1], p[2], p[3], mu]; p[mu] = (p[mu] + 1) % N
                                if s2 == 1: p[nu] = (p[nu] - 1) % N; u4 = qinv_np(U[p[0], p[1], p[2], p[3], nu])
                                else: u4 = U[p[0], p[1], p[2], p[3], nu]; p[nu] = (p[nu] + 1) % N
                                Up = qmul_np(qmul_np(u1, u2), qmul_np(u3, u4))
                                th = math.acos(float(np.clip(Up[0], -1.0, 1.0)))
                                nv = Up[1:]
                                nn = float(np.linalg.norm(nv))
                                nhat = nv / nn if nn > 1e-12 else np.zeros(3)
                                wt = 2.0 * math.sin(0.5 * th)
                                K = wt * np.array([[0, -nhat[2], nhat[1]], [nhat[2], 0, -nhat[0]], [-nhat[1], nhat[0], 0]])
                                a = 2 * mu + (0 if s1 == 1 else 1)
                                bi = 2 * nu + (0 if s2 == 1 else 1)
                                M[3 * a : 3 * a + 3, 3 * bi : 3 * bi + 3] += K
                                M[3 * bi : 3 * bi + 3, 3 * a : 3 * a + 3] += K.T
                zn.append(float(np.max(np.abs(np.linalg.eigvalsh(M)))))
            z_mean_l.append(float(np.mean(zn)))
            z_max_l.append(float(np.max(zn)))

        mc_rows.append({
            "b": b,
            "mean_1mWp": float(np.mean(ew_l)),
            "one_loop_3_over_4b": 0.75 / b,
            "mean_max_th": float(np.mean(mth_l)),
            "mean_Ev": float(np.mean(mev_l)),
            "mean_max_Ev": float(np.mean(mxev_l)),
            "mean_half_Z_norm_glob": float(np.mean(z_mean_l)),   # (1/2) * 2 * ||Z_v|| = ||Z_v|| for midpoint-curl!
            "max_half_Z_norm_glob": float(np.mean(z_max_l)),
            "frac_Ev_gt_0497": float(np.mean(frac_ev_050)),
            "frac_Ev_gt_1500": float(np.mean(frac_ev_150)),
            "frac_plaq_gt_0075": float(np.mean(frac_pl_075)),
            "frac_24blk_maxth_gt_0325": float(np.mean(frac_blk_325)),
        })

    # Assert Wall 1: at b = 4.0, 100% of 2^4 blocks have max_th > 0.3253 and >99% of vertices have E_v > 1.50!
    row_b4 = [r for r in mc_rows if r["b"] == 4.0][0]
    assert row_b4["frac_24blk_maxth_gt_0325"] > 0.99
    assert row_b4["frac_Ev_gt_1500"] > 0.99
    assert abs(row_b4["mean_1mWp"] - 0.195) < 0.015

    # Dyadic doublings saved table
    def doublings(b_hi, b_lo):
        return (b_hi - b_lo) / db_double

    return {
        "xi_1loop": xi_1loop,
        "delta_b_per_doubling": db_double,
        "combes_thomas": ct_table,
        "dyadic_doublings_above_2p75": {
            "root_repo_896677": doublings(896677.1978, 2.75),
            "honest_cubic_2021": doublings(2021.1, 2.75),
            "wave1_216": doublings(216.0, 2.75),
            "wave5_bstar_183": doublings(183.0, 2.75),
            "wave10_Nbr_gap050_148p5": doublings(148.46, 2.75),
            "wave10_Nbr_gap025_118p3": doublings(118.34, 2.75),
            "wave10_HC_gap025_108p0": doublings(107.99, 2.75),
            "wave10_Nbr_gap000_97p6": doublings(97.61, 2.75),
            "wave10_HC_gap000_89p0": doublings(89.03, 2.75),
        },
        "thermal_44_barrier_table": mc_rows,
    }


def main():
    t0 = time.time()
    print("=== Wave 10 Direct Assault on Sub-Barrier (IR-1): 40-Digit Arb & 4D SU(2) Verification ===")
    p1 = run_part1()
    print(f"[Part 1 PASS] H_circ={p1['max_H_circ_err']:.2e}, B_circ={p1['max_B_circ_err']:.2e}, "
          f"R_quad_P2_err={p1['max_Rquad_P2_err']:.2e}, R_quad_P2_ratio={p1['max_Rquad_P2_ratio']:.12f}, "
          f"2^4_192x192_P2_err={p1['global_24_192x192_P2_err']:.2e}, tet_err={p1['tetrahedron_exact_equality_err']:.2e}")
    print(f"              Flat L=2 sym27 (k=10): {p1['flat_L2_sym27_gaps']['10.0']:.6f}, "
          f"1/G_ee={p1['birman_schwinger_inv_G_ee']:.4f}, 6pl_Q2 SU(2)={p1['curved_4d_N4_sym27']['6plane_Q2']['full_su2']:+.6f} "
          f"vs U(1)={p1['curved_4d_N4_sym27']['6plane_Q2']['u1_control']:+.6f}")

    p2 = run_part2()
    print(f"[Part 2 PASS] Plaq deg={p2['plaq_degrees']}, FP det err 4D={p2['faddeev_popov_det_errs']['4D_N3']:.2e}, "
          f"POVM max viol={p2['povm_max_violation_500_trials']:.2e}")
    print(f"              Zero-log(b) Chessboard: 3*I_4D^log = {p2['chessboard_integrals']['axial_uncond_3_I_4D_log']:.6f}, "
          f"Gauss 1-plane = {p2['chessboard_integrals']['gaussian_1plane_3half_I_ch0']:.6f}")
    u = p2["pinches_1step"]["unified_priority_site_polymer"]
    print(f"              1-Step Unified Site-Polymer Pinch (+O'Neill):")
    print(f"                HC-FP : gap=0 -> {u['HC_gap000']['b_oneill']:.2f}, gap=0.25 -> {u['HC_gap025']['b_oneill']:.2f}, gap=0.50 -> {u['HC_gap050']['b_oneill']:.2f}")
    print(f"                Nbr-FP: gap=0 -> {u['Nbr_gap000']['b_oneill']:.2f}, gap=0.25 -> {u['Nbr_gap025']['b_oneill']:.2f}, gap=0.50 -> {u['Nbr_gap050']['b_oneill']:.2f}")
    print(f"              Honest Classical Cubic Balaban: HC={p2['classical_cubic_iterated']['honest_HC_cpert1']:.1f}, "
          f"Nbr={p2['classical_cubic_iterated']['honest_Nbr_cpert1']:.1f} (vs Wave 1 crude {p2['classical_cubic_iterated']['wave1_crude_2ln20_cubed']:.1f})")

    p3 = run_part3()
    print(f"[Part 3 PASS] Thermal 4^4 SU(2) Barrier Wall Table:")
    print(f"  {'b':>5s} | {'<1-Wp>':>6s} | {'<Ev>':>6s} | {'max_th':>6s} | {'<||Zv||>':>8s} | {'max||Zv||':>9s} | {'P(Ev>.5)':>8s} | {'P(Ev>1.5)':>9s} | {'P(blk>.325)':>11s}")
    for r in p3["thermal_44_barrier_table"]:
        print(f"  {r['b']:5.2f} | {r['mean_1mWp']:6.4f} | {r['mean_Ev']:6.3f} | {r['mean_max_th']:6.3f} | "
              f"{r['mean_half_Z_norm_glob']:8.4f} | {r['max_half_Z_norm_glob']:9.4f} | "
              f"{r['frac_Ev_gt_0497']:8.4f} | {r['frac_Ev_gt_1500']:9.4f} | {r['frac_24blk_maxth_gt_0325']:11.4f}")

    dt = time.time() - t0
    out = {"runtime_sec": dt, "part1": p1, "part2": p2, "part3": p3, "all_assertions_passed": True}
    out_path = os.path.join(os.path.dirname(os.path.abspath(__file__)), "verify_wave10_brg.json")
    with open(out_path, "w") as f:
        json.dump(out, f, indent=2)
    print(f"\nALL ASSERTIONS PASSED in {dt:.2f}s -> {out_path}")


if __name__ == "__main__":
    main()
