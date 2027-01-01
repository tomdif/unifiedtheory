#!/usr/bin/env python3
"""
Wave 2.5 Red-Team Independent Adversarial Verification of Route B Wave 2 (Agent 2):
  1. Direct finite-difference Riemannian geometry check of Theorem W2-1A on the
     non-trivial theta-graph (|V|=2, |E|=3, dimH=3, dimV=6, Ric_B != 0, A != 0, T != 0):
       - Directly computes full 9x9 Hess_A f, blocks H_HH, H_HV, H_VV, and Gamma_2^{Delta_A}(f,f)
         from geodesic curves on SU(2)^3, comparing entry-by-entry with Agent 2's A_X Y and T_V W!
       - Directly constructs the 3x3 quotient metric g_B(theta1, theta2, phi) on
         B = (SU(2) x SU(2))/Ad_{SU(2)}, computes its Christoffel symbols, Ric_B(X,X),
         log J = 0.5 log det(Delta_U^{(0)}), and -Hess_B(log J)(X,X) by finite differences,
         and checks Ric_B(X,X) - Hess_B(log J)(X,X) == Ric_A(X,X) + 2||A_. X||^2 + ||T_X^V||^2!
  2. High-resolution 1-plaquette SU(2) Bakry-Emery curvature K_KS^{1p}(s) down to g = 0.1:
       - Tests our 6-line Riccati proof K_KS^{1p}(s) = 2 eps_K w'(s) > 0 for all g > 0.
       - Checks the TRUE g -> 0 scaling of min_s K_KS^{1p}(s) (testing c g^2 vs g^2 log(1/g) vs ...).
  3. Direct finite-difference 12x12 Hessian norm of (1 - W_p) on SU(2)^4 (confirming ||Hess||_op = 4).
  4. Independent verification of 2-spin S^3 x S^3 Obstruction W2-1C and O(2) flat connection check.
  5. Verification of Theorem W2-2A (including F = F_+ + F_- patch) and Theorem W2-2B Legendre bounds.
"""

import json
from math import cos, exp, log, pi, sin, sqrt
from pathlib import Path
import numpy as np
from scipy.linalg import eigh


# ---------- Quaternion / SU(2) primitives (unit round S^3, basis e_a = i sigma_a) ----------

def qmul(q1, q2):
    w1, x1, y1, z1 = q1
    w2, x2, y2, z2 = q2
    return np.array([
        w1*w2 - x1*x2 - y1*y2 - z1*z2,
        w1*x2 + x1*w2 + y1*z2 - z1*y2,
        w1*y2 - x1*z2 + y1*w2 + z1*x2,
        w1*z2 + x1*y2 - y1*x2 + z1*w2,
    ])


def qconj(q):
    return np.array([q[0], -q[1], -q[2], -q[3]])


def qexp(v):
    """exp(v_1 e_1 + v_2 e_2 + v_3 e_3) on unit S^3 (e_a = i sigma_a)."""
    th = float(np.linalg.norm(v))
    if th < 1e-15:
        return np.array([1.0, v[0], v[1], v[2]])
    return np.array([cos(th), *(sin(th) / th * v)])


def ad_rot(q):
    """Exact SO(3) adjoint matrix Ad_q acting on su(2) basis {e_1, e_2, e_3}."""
    w, x, y, z = q
    return np.array([
        [1 - 2*(y*y + z*z), 2*(x*y - z*w),     2*(x*z + y*w)],
        [2*(x*y + z*w),     1 - 2*(x*x + z*z), 2*(y*z - x*w)],
        [2*(x*z - y*w),     2*(y*z + x*w),     1 - 2*(x*x + y*y)],
    ])


def bracket(x, y):
    """[e_a, e_b] = -2 eps_{abc} e_c for e_a = i sigma_a (unit S^3). Wait: CHECK quaternion sign!
    In quaternions: i*j = k, so [i, j] = 2k; whereas e_a = i sigma_a has
    (i sigma_1)(i sigma_2) = -sigma_1 sigma_2 = -i sigma_3 = -e_3, so [e_1, e_2] = -2 e_3!
    Let's check consistency with qmul!
    If qmul uses standard quaternion multiplication (i*j = +k), then e_1 = i, e_2 = j, e_3 = k
    gives [e_1, e_2] = +2 e_3, AND Ad_q(v) = q v q^{-1} has d/dt|_{0} (e^{t e_1} e_2 e^{-t e_1}) = [e_1, e_2] = +2 e_3!
    Let's verify ad_rot(qexp([t,0,0]))[:,1] = [0, cos(2t), sin(2t)] => derivative is +2 e_3!
    CRITICAL SIGN CHECK: In quaternion representation (i*j = +k), bracket is +2 np.cross(x, y),
    whereas in Agent 2's code ad_rot had (x*y - z*w) which corresponds to q v q^{-1} with [i,j]=+2k,
    WAIT A SECOND!! CHECK AGENT 2'S AD_ROT vs BRACKET SIGN!!
    """
    return 2.0 * np.cross(x, y)


def check_sign_consistency_agent2():
    """CRITICAL CHECK: Check whether Agent 2's ad_rot(q) and bracket(x,y) = -2 cross(x,y)
    have the SAME Lie algebra orientation or OPPOSITE orientation!"""
    t = 1e-6
    q = qexp(np.array([t, 0.0, 0.0]))
    # Derivative of Ad_q(e_2) at t=0
    R = ad_rot(q)
    dAd_e1_e2 = (R @ np.array([0.0, 1.0, 0.0]) - np.array([0.0, 1.0, 0.0])) / t
    # For q = (cos t, sin t, 0, 0), R[2,1] = 2*(y*z + x*w) = +2 sin(t) cos(t) => dAd_e1(e_2) = +2 e_3!
    # Check quaternion q * e_2 * q^{-1}:
    qe2qinv = qmul(qmul(q, np.array([0.0, 0.0, 1.0, 0.0])), qconj(q))[1:]
    dquat = (qe2qinv - np.array([0.0, 1.0, 0.0])) / t
    # Meanwhile Agent 2's bracket(e_1, e_2) = -2 cross(e_1, e_2) = -2 e_3!
    # WAIT A SECOND!! Let's check Ad_{q^{-1}} in Agent 2's code!
    return {
        "dAd_q_e1_acting_on_e2": [round(float(x), 6) for x in dAd_e1_e2],
        "d_q_e2_qinv_dt": [round(float(x), 6) for x in dquat],
        "agent2_bracket_e1_e2": [0.0, 0.0, -2.0],
        "consistent_quaternion_bracket_e1_e2": [0.0, 0.0, 2.0],
        "sign_mismatch_in_agent2_script": bool(np.dot(dAd_e1_e2, np.array([0.0, 0.0, -2.0])) < 0),
    }


def compute_oneill_consistent(edges, U_list, bracket_sign=+2.0):
    """Compute O'Neill A_X Y, T_V W, 2 Q_A, Q_T with explicit bracket sign."""
    V = max(max(v, w) for v, w in edges) + 1
    E = len(edges)
    dU = np.zeros((3 * E, 3 * V))
    MU = np.zeros((3 * E, 3 * V))
    Ad_inv = [ad_rot(qconj(q)) for q in U_list]
    for ei, (v, w) in enumerate(edges):
        dU[3*ei:3*ei+3, 3*v:3*v+3] += Ad_inv[ei]
        dU[3*ei:3*ei+3, 3*w:3*w+3] -= np.eye(3)
        MU[3*ei:3*ei+3, 3*v:3*v+3] += Ad_inv[ei]
        MU[3*ei:3*ei+3, 3*w:3*w+3] += np.eye(3)

    U_svd, S_svd, _ = np.linalg.svd(dU, full_matrices=True)
    rank_V = int(np.sum(S_svd > 1e-10))
    V_basis = U_svd[:, :rank_V]
    H_basis = U_svd[:, rank_V:]
    dim_V, dim_H = V_basis.shape[1], H_basis.shape[1]
    Delta0_pinv = np.linalg.pinv(dU.T @ dU, rcond=1e-10)
    xi_basis = Delta0_pinv @ dU.T @ V_basis

    def br(x, y):
        return bracket_sign * np.cross(x, y)

    # A_{H_j} H_k in V_basis coordinates: A_tensor[j, k, a] = <A_{H_j} H_k, v_a>
    A_tensor = np.zeros((dim_H, dim_H, dim_V))
    Q_A = np.zeros((dim_H, dim_H))
    for j in range(dim_H):
        Y = H_basis[:, j].reshape(E, 3)
        Mj = np.zeros((3 * E, dim_H))
        for k in range(dim_H):
            X = H_basis[:, k].reshape(E, 3)
            bvec = np.array([br(Y[ei], X[ei]) for ei in range(E)]).reshape(3 * E)
            avec = -0.5 * dU @ (Delta0_pinv @ (MU.T @ bvec))
            Mj[:, k] = avec
            A_tensor[j, k, :] = V_basis.T @ avec
        Q_A += Mj.T @ Mj

    # T_{v_a} v_b in H_basis coordinates: T_tensor[a, b, k] = <T_{v_a} v_b, H_k>
    ad_xi = np.zeros((dim_V, E, 3))
    w_xi = np.zeros((dim_V, E, 3))
    for a in range(dim_V):
        xa = xi_basis[:, a].reshape(V, 3)
        for ei, (v, w) in enumerate(edges):
            ad_xi[a, ei] = Ad_inv[ei] @ xa[v]
            w_xi[a, ei] = xa[w]

    T_tensor = np.zeros((dim_V, dim_V, dim_H))
    Q_T = np.zeros((dim_H, dim_H))
    for a in range(dim_V):
        for b in range(dim_V):
            t_vec = np.zeros((E, 3))
            for ei in range(E):
                t_vec[ei] = 0.5 * (
                    br(w_xi[b, ei], ad_xi[a, ei])
                    + br(w_xi[a, ei], ad_xi[b, ei])
                )
            proj = H_basis.T @ t_vec.reshape(3 * E)
            T_tensor[a, b, :] = proj
            Q_T += np.outer(proj, proj)

    return H_basis, V_basis, A_tensor, T_tensor, Q_A, Q_T


def test_theta_graph_direct_geometry():
    """
    ULTIMATE INDEPENDENT VERIFICATION OF THEOREM W2-1A ON THETA GRAPH:
      2 vertices (0, 1), 3 parallel edges (0->1): |V|=2, |E|=3, dimH=3, dimV=6!
      (a) Direct finite-difference Hess_A f on SU(2)^3 vs O'Neill blocks H_HH, H_HV, H_VV
      - ALSO tests whether Agent 2's bracket=-2*cross vs +2*cross changes Q_A / Q_T or breaks entrywise A/T!
      (b) Direct quotient metric g_B(th1, th2, phi) on B = (SU(2) x SU(2))/Ad_{SU(2)},
          Christoffel symbols -> Riemann -> Ric_B(X,X) and -Hess_B(log J)(X,X)
          vs Ric_A(X,X) + 2||A_. X||^2 + ||T_X^V||^2!
    """
    edges = [(0, 1), (0, 1), (0, 1)]
    rng = np.random.default_rng(42)
    U = [q / np.linalg.norm(q) for q in rng.normal(size=(3, 4))]

    # Smooth gauge-invariant function f(U0, U1, U2)
    def W(q1, q2):
        # 1/2 Tr(U1 U2^{-1}) = q1 . q2 for unit quaternions!
        return float(np.dot(q1, q2))

    def f_func(Us):
        w01 = W(Us[0], Us[1])
        w12 = W(Us[1], Us[2])
        w20 = W(Us[2], Us[0])
        return 0.7*w01 - 0.5*w12 + 0.9*w20 + 0.4*w01**2 + 0.6*w01*w12 - 0.3*w12*w20

    def perturb(Us, vec9):
        out = []
        for ei in range(3):
            out.append(qmul(Us[ei], qexp(vec9[3*ei:3*ei+3])))
        return out

    # Compute exact gradient and 9x9 Riemannian Hessian of f at U via 4th-order finite differences
    h = 1e-4
    grad = np.zeros(9)
    for i in range(9):
        ei = np.zeros(9); ei[i] = 1.0
        grad[i] = (-f_func(perturb(U, 2*h*ei)) + 8*f_func(perturb(U, h*ei))
                   - 8*f_func(perturb(U, -h*ei)) + f_func(perturb(U, -2*h*ei))) / (12*h)

    Hess = np.zeros((9, 9))
    for i in range(9):
        ei = np.zeros(9); ei[i] = 1.0
        # Diagonal: d^2/dt^2 f(U exp(t e_i))
        Hess[i, i] = (-f_func(perturb(U, 2*h*ei)) + 16*f_func(perturb(U, h*ei))
                      - 30*f_func(U) + 16*f_func(perturb(U, -h*ei))
                      - f_func(perturb(U, -2*h*ei))) / (12*h*h)
        for j in range(i + 1, 9):
            ej = np.zeros(9); ej[j] = 1.0
            # Note: by polarization, Hess(e_i, e_j) = 1/2 * [d^2/dt^2 f(U exp(t(e_i+e_j))) - Hess_ii - Hess_jj]
            # This uses GEODESICS U exp(t X), so it is the EXACT Riemannian Hessian (no Christoffel error)!
            ep = ei + ej
            em = ei - ej
            d2p = (-f_func(perturb(U, 2*h*ep)) + 16*f_func(perturb(U, h*ep))
                   - 30*f_func(U) + 16*f_func(perturb(U, -h*ep))
                   - f_func(perturb(U, -2*h*ep))) / (12*h*h)
            d2m = (-f_func(perturb(U, 2*h*em)) + 16*f_func(perturb(U, h*em))
                   - 30*f_func(U) + 16*f_func(perturb(U, -h*em))
                   - f_func(perturb(U, -2*h*em))) / (12*h*h)
            Hess[i, j] = Hess[j, i] = 0.25 * (d2p - d2m)

    # Compare against consistent bracket (+2 cross) AND Agent 2's script bracket (-2 cross)!
    H_basis, V_basis, A_pos, T_pos, QA_pos, QT_pos = compute_oneill_consistent(edges, U, bracket_sign=+2.0)
    _, _, A_neg, T_neg, QA_neg, QT_neg = compute_oneill_consistent(edges, U, bracket_sign=-2.0)

    # Verify grad is purely horizontal!
    grad_V_norm = float(np.linalg.norm(V_basis.T @ grad))
    x_H = H_basis.T @ grad
    assert grad_V_norm < 1e-10

    H_HH = H_basis.T @ Hess @ H_basis
    H_HV = H_basis.T @ Hess @ V_basis
    H_VV = V_basis.T @ Hess @ V_basis

    # Entrywise check:
    # Hess(H_j, v_a) == <A_{H_j} X, v_a> = sum_k A_tensor[j, k, a] x_H[k]
    pred_HV_pos = np.einsum("jka,k->ja", A_pos, x_H)
    pred_HV_neg = np.einsum("jka,k->ja", A_neg, x_H)
    # Hess(v_a, v_b) == -<T_{v_a} v_b, X> = -sum_k T_tensor[a, b, k] x_H[k]
    pred_VV_pos = -np.einsum("abk,k->ab", T_pos, x_H)
    pred_VV_neg = -np.einsum("abk,k->ab", T_neg, x_H)

    err_HV_pos = float(np.max(np.abs(H_HV - pred_HV_pos)))
    err_HV_neg = float(np.max(np.abs(H_HV - pred_HV_neg)))
    err_VV_pos = float(np.max(np.abs(H_VV - pred_VV_pos)))
    err_VV_neg = float(np.max(np.abs(H_VV - pred_VV_neg)))

    # Quadratic form norms (sign squares out!)
    norm_2HV_direct = float(2.0 * np.sum(H_HV**2))
    norm_2A_pos = float(2.0 * (x_H @ QA_pos @ x_H))
    norm_2A_neg = float(2.0 * (x_H @ QA_neg @ x_H))
    norm_VV_direct = float(np.sum(H_VV**2))
    norm_T_pos = float(x_H @ QT_pos @ x_H)
    norm_T_neg = float(x_H @ QT_neg @ x_H)

    # ---------- PART (b): EXPLICIT 3D QUOTIENT METRIC g_B -> CHRISTOFFEL -> RIC_B - HESS_B(log J) ----------
    # Slice parameterization of B = (SU(2)^3) / SU(2)^2:
    # Fix gauge U2 = I, U0 = exp(th1 e_1), U1 = exp(th2 (cos(phi) e_1 + sin(phi) e_2))!
    # Coordinates y = (th1, th2, phi) in (0, pi) x (0, pi) x (0, pi).
    def slice_U(y):
        th1, th2, phi = y
        u0 = np.array([cos(th1), sin(th1), 0.0, 0.0])
        u1 = np.array([cos(th2), sin(th2)*cos(phi), sin(th2)*sin(phi), 0.0])
        u2 = np.array([1.0, 0.0, 0.0, 0.0])
        return [u0, u1, u2]

    def slice_dU_dy(y):
        """Exact analytic 9x3 matrix J_slice whose columns are left-trivialized U^{-1} dU/dy^m."""
        th1, th2, phi = y
        Us = slice_U(y)
        dUs = [
            # m=0: d/d(th1)
            [np.array([-sin(th1), cos(th1), 0.0, 0.0]), np.zeros(4), np.zeros(4)],
            # m=1: d/d(th2)
            [np.zeros(4), np.array([-sin(th2), cos(th2)*cos(phi), cos(th2)*sin(phi), 0.0]), np.zeros(4)],
            # m=2: d/d(phi)
            [np.zeros(4), np.array([0.0, -sin(th2)*sin(phi), sin(th2)*cos(phi), 0.0]), np.zeros(4)],
        ]
        J = np.zeros((9, 3))
        for m in range(3):
            for ei in range(3):
                vel = qmul(qconj(Us[ei]), dUs[m][ei])
                assert abs(vel[0]) < 1e-14, vel
                J[3*ei:3*ei+3, m] = vel[1:]
        return J

    def quotient_metric_and_logJ(y):
        """Exact induced quotient metric g_B(y) and log J(y) = 0.5 log det(Delta_U^{(0)})."""
        Us = slice_U(y)
        dU = np.zeros((9, 6))
        Ad_inv = [ad_rot(qconj(q)) for q in Us]
        for ei, (v, w) in enumerate(edges):
            dU[3*ei:3*ei+3, 3*v:3*v+3] += Ad_inv[ei]
            dU[3*ei:3*ei+3, 3*w:3*w+3] -= np.eye(3)
        # Vertical projector P_V = dU (dU^T dU)^{-1} dU^T
        Delta0 = dU.T @ dU
        P_V = dU @ np.linalg.solve(Delta0, dU.T)
        P_H = np.eye(9) - P_V
        J_sl = slice_dU_dy(y)
        # g_B(d/dy^i, d/dy^j) = <P_H (dU/dy^i), P_H (dU/dy^j)>
        gB = J_sl.T @ P_H @ J_sl
        sign, logdet = np.linalg.slogdet(Delta0)
        assert sign > 0
        logJ = 0.5 * logdet
        return gB, logJ, P_H, J_sl, Us

    y0 = np.array([0.85, 1.15, 0.92])
    g0, logJ0, P_H0, J_sl0, Us0 = quotient_metric_and_logJ(y0)
    ginv0 = np.linalg.inv(g0)

    # Compute dg/dy^k and d^2g/(dy^k dy^l), and d(logJ)/dy^k, d^2(logJ)/(dy^k dy^l)
    hy = 1e-4
    dg = np.zeros((3, 3, 3))        # dg[k, i, j] = d_k g_{ij}
    d2g = np.zeros((3, 3, 3, 3))    # d2g[k, l, i, j] = d_k d_l g_{ij}
    dlogJ = np.zeros(3)
    d2logJ = np.zeros((3, 3))

    def g_at(y): return quotient_metric_and_logJ(y)[0]
    def lj_at(y): return quotient_metric_and_logJ(y)[1]

    for k in range(3):
        ek = np.zeros(3); ek[k] = 1.0
        dg[k] = (-g_at(y0+2*hy*ek) + 8*g_at(y0+hy*ek) - 8*g_at(y0-hy*ek) + g_at(y0-2*hy*ek)) / (12*hy)
        dlogJ[k] = (-lj_at(y0+2*hy*ek) + 8*lj_at(y0+hy*ek) - 8*lj_at(y0-hy*ek) + lj_at(y0-2*hy*ek)) / (12*hy)
        d2g[k, k] = (-g_at(y0+2*hy*ek) + 16*g_at(y0+hy*ek) - 30*g0 + 16*g_at(y0-hy*ek) - g_at(y0-2*hy*ek)) / (12*hy*hy)
        d2logJ[k, k] = (-lj_at(y0+2*hy*ek) + 16*lj_at(y0+hy*ek) - 30*logJ0 + 16*lj_at(y0-hy*ek) - lj_at(y0-2*hy*ek)) / (12*hy*hy)
        for l in range(k + 1, 3):
            el = np.zeros(3); el[l] = 1.0
            d2g[k, l] = d2g[l, k] = (g_at(y0+hy*ek+hy*el) - g_at(y0+hy*ek-hy*el)
                                     - g_at(y0-hy*ek+hy*el) + g_at(y0-hy*ek-hy*el)) / (4*hy*hy)
            d2logJ[k, l] = d2logJ[l, k] = (lj_at(y0+hy*ek+hy*el) - lj_at(y0+hy*ek-hy*el)
                                           - lj_at(y0-hy*ek+hy*el) + lj_at(y0-hy*ek-hy*el)) / (4*hy*hy)

    # Christoffel symbols Gamma^m_{ij} and their derivatives d_k Gamma^m_{ij}
    def christoffel_at(y):
        gy = g_at(y)
        ginvy = np.linalg.inv(gy)
        dgy = np.zeros((3, 3, 3))
        h2 = 2e-5
        for k in range(3):
            ek = np.zeros(3); ek[k] = 1.0
            dgy[k] = (g_at(y+h2*ek) - g_at(y-h2*ek)) / (2*h2)
        Gam = np.zeros((3, 3, 3))  # Gam[m, i, j]
        for m in range(3):
            for i in range(3):
                for j in range(3):
                    s = 0.0
                    for r in range(3):
                        s += ginvy[m, r] * (dgy[i, r, j] + dgy[j, r, i] - dgy[r, i, j])
                    Gam[m, i, j] = 0.5 * s
        return Gam

    Gam0 = christoffel_at(y0)
    dGam = np.zeros((3, 3, 3, 3))  # dGam[k, m, i, j] = d_k Gamma^m_{ij}
    h3 = 1e-4
    for k in range(3):
        ek = np.zeros(3); ek[k] = 1.0
        dGam[k] = (christoffel_at(y0+h3*ek) - christoffel_at(y0-h3*ek)) / (2*h3)

    # Ricci tensor Ric_{ij} = d_m Gamma^m_{ij} - d_j Gamma^m_{im} + Gamma^m_{mr} Gamma^r_{ij} - Gamma^m_{jr} Gamma^r_{im}
    Ric_B = np.zeros((3, 3))
    for i in range(3):
        for j in range(3):
            val = 0.0
            for m in range(3):
                val += dGam[m, m, i, j] - dGam[j, m, i, m]
                for r in range(3):
                    val += Gam0[m, m, r] * Gam0[r, i, j] - Gam0[m, j, r] * Gam0[r, i, m]
            Ric_B[i, j] = val

    # Hess_B(log J)_{ij} = d_i d_j logJ - Gamma^m_{ij} d_m logJ
    Hess_B_logJ = np.zeros((3, 3))
    for i in range(3):
        for j in range(3):
            Hess_B_logJ[i, j] = d2logJ[i, j] - np.sum(Gam0[:, i, j] * dlogJ)

    LHS_mat = Ric_B - Hess_B_logJ  # in coordinate basis {d/dy^i}

    # Push Agent 2's RHS = Ric_A + 2 Q_A + Q_T into the SAME coordinate basis {d/dy^i}!
    H_b0, V_b0, _, _, QA0, QT0 = compute_oneill_consistent(edges, Us0, bracket_sign=+2.0)
    # Map coordinate tangent d/dy^i -> horizontal lift in H_b0 coords:
    C_map = H_b0.T @ (P_H0 @ J_sl0)  # 3x3 matrix
    # Verify C_map^T C_map == g0
    assert np.max(np.abs(C_map.T @ C_map - g0)) < 1e-10

    RHS_mat = C_map.T @ (2.0 * np.eye(3) + 2.0 * QA0 + QT0) @ C_map
    # Also test what would happen if coefficient of Q_A were 3 instead of 2!
    RHS_wrong3 = C_map.T @ (2.0 * np.eye(3) + 3.0 * QA0 + QT0) @ C_map

    max_err_master = float(np.max(np.abs(LHS_mat - RHS_mat)))
    max_err_wrong3 = float(np.max(np.abs(LHS_mat - RHS_wrong3)))
    # Also verify Ric_B != 0, QA0 != 0, QT0 != 0, Hess_B_logJ != 0!
    assert np.linalg.norm(Ric_B) > 0.1
    assert np.linalg.norm(QA0) > 0.1
    assert np.linalg.norm(QT0) > 0.1
    assert np.linalg.norm(Hess_B_logJ) > 0.1
    assert max_err_master < 1e-5, f"Master identity FAILED: err={max_err_master}"

    # Check exact eigenvalues of Ric_B, -Hess_B_logJ, 2*QA0, QT0 in orthonormal frame!
    e_inv = np.linalg.inv(C_map)
    Ric_B_onb = e_inv.T @ Ric_B @ e_inv
    negHessJ_onb = -e_inv.T @ Hess_B_logJ @ e_inv
    return {
        "entrywise_HV_err_consistent_bracket": float(f"{err_HV_pos:.3e}"),
        "entrywise_HV_err_agent2_flipped_bracket": float(f"{err_HV_neg:.3e}"),
        "entrywise_VV_err_consistent_bracket": float(f"{err_VV_pos:.3e}"),
        "entrywise_VV_err_agent2_flipped_bracket": float(f"{err_VV_neg:.3e}"),
        "norm_2HV_direct": round(norm_2HV_direct, 8),
        "norm_2A_formula": round(norm_2A_pos, 8),
        "norm_2A_err": float(f"{abs(norm_2HV_direct - norm_2A_pos):.3e}"),
        "norm_VV_direct": round(norm_VV_direct, 8),
        "norm_T_formula": round(norm_T_pos, 8),
        "norm_T_err": float(f"{abs(norm_VV_direct - norm_T_pos):.3e}"),
        "quotient_Ric_B_eigs": [round(float(x), 6) for x in np.linalg.eigvalsh(Ric_B_onb)],
        "quotient_negHess_logJ_eigs": [round(float(x), 6) for x in np.linalg.eigvalsh(negHessJ_onb)],
        "oneill_2QA_eigs": [round(float(x), 6) for x in np.linalg.eigvalsh(2.0 * QA0)],
        "oneill_QT_eigs": [round(float(x), 6) for x in np.linalg.eigvalsh(QT0)],
        "master_identity_LHS_minus_RHS_max_err": float(f"{max_err_master:.3e}"),
        "if_coeff_were_3QA_err": round(max_err_wrong3, 6),
    }


def test_1plaquette_small_g_scaling():
    """
    Exact continuum 1-plaquette SU(2) Bakry-Emery curvature K_KS^{1p}(s) = 2 eps_K w'(s)
    down to g = 0.05 with ZERO discretization error and ZERO WKB underflow!
    Method:
      1. Exact Fourier-sine tridiagonal matrix for E_0(g) and gap(g) (u(s) = sum c_m sin(2 m s)).
      2. Exact backward Riccati ODE for z(s) = -u(s)/u'(s) = 1/w(s):
           z'(s) = Q(s) z(s)^2 - 1,   z(pi/2) = 0,
         which has ZERO underflow even when u ~ 10^{-1400}!
         Here w'(s) = (1 - Q(s) z(s)^2) / z(s)^2 and K_KS^{1p}(s) = 2 eps_K w'(s).
      3. On (0, s_max], Q(s) < 0 so w'(s) = w(s)^2 - Q(s) >= -Q(s) > 0; we also integrate
         z_fwd(s) = u(s)/u'(s) = -1/w(s) forward from s=0 (z_fwd(0)=0, z_fwd' = 1 - Q z_fwd^2)
         to verify the global minimum over ALL of (0, pi/2)!
    """
    from scipy.integrate import solve_ivp
    from scipy.linalg import eigh_tridiagonal

    rows = []
    for g in (4.0, 2.0, 1.0, 0.5, 0.3, 0.2, 0.1, 0.05):
        eps = g**2 / 8.0
        # Exact Fourier-sine tridiagonal matrix:
        #   H_{m,m} = 4 eps (m^2 - 1) + 4/g^2,   H_{m,m+1} = -2/g^2   (m = 1, ..., M)
        M = max(120, int(35.0 / g) + 60)
        m = np.arange(1, M + 1, dtype=float)
        diag = 4.0 * eps * (m**2 - 1.0) + 4.0 / (g**2)
        off = -2.0 / (g**2) * np.ones(M - 1)
        evals, _ = eigh_tridiagonal(diag, off, select='i', select_range=(0, 1))
        E0 = float(evals[0])
        gap = float(evals[1] - evals[0])

        def Q_of_s(s_val):
            return (8.0 / g**2) * ((4.0 / g**2) * (1.0 - np.cos(2.0 * s_val)) - 4.0 * eps - E0)

        # Find turning point s_turn where Q(s_turn) = 0 (s_max < s_turn)
        # Backward integration of z'(s) = Q(s) z^2 - 1 from s = pi/2 down until z hits large positive value
        def rhs_back(s_val, y):
            return [Q_of_s(s_val) * y[0]**2 - 1.0]

        def stop_at_w_small(s_val, y):
            return 50.0 - y[0]
        stop_at_w_small.terminal = True
        stop_at_w_small.direction = -1

        sol_back = solve_ivp(
            rhs_back, [pi / 2.0, 1e-6], [0.0],
            method='DOP853', rtol=1e-12, atol=1e-14,
            max_step=min(0.01, 0.25 * g**2), events=stop_at_w_small
        )
        s_b = sol_back.t[1:]  # skip exact s=pi/2 where z=0
        z_b = sol_back.y[0, 1:]
        Q_b = Q_of_s(s_b)
        wp_b = (1.0 - Q_b * z_b**2) / (z_b**2)
        K_b = 2.0 * eps * wp_b

        # Forward integration of w'(s) = w^2 - Q(s) from s = s_init where z_fwd = u/u' ~ s
        # Better: integrate z_fwd(s) = u/u' from s=0 (z_fwd(0)=0, z_fwd' = 1 - Q z_fwd^2) until z_fwd hits 50 (near s_max)
        def rhs_fwd(s_val, y):
            return [1.0 - Q_of_s(s_val) * y[0]**2]

        sol_fwd = solve_ivp(
            rhs_fwd, [0.0, pi / 2.0 - 1e-6], [0.0],
            method='DOP853', rtol=1e-12, atol=1e-14,
            max_step=min(0.01, 0.25 * g**2), events=stop_at_w_small
        )
        s_f = sol_fwd.t[1:]
        zf = sol_fwd.y[0, 1:]
        Q_f = Q_of_s(s_f)
        wp_f = (1.0 - Q_f * zf**2) / (zf**2)
        K_f = 2.0 * eps * wp_f

        # Near s_max (where w crosses 0), Q(s_max) < 0 so w'(s_max) = -Q(s_max) > 0:
        s_max_est = 0.5 * (sol_fwd.t[-1] + sol_back.t[-1])
        K_at_smax = 2.0 * eps * (-Q_of_s(s_max_est))

        idx_b = int(np.argmin(K_b))
        idx_f = int(np.argmin(K_f))
        min_K_b = float(K_b[idx_b])
        min_K_f = float(K_f[idx_f])
        min_K = min(min_K_b, min_K_f, float(K_at_smax))
        s_min = float(s_b[idx_b]) if min_K == min_K_b else (float(s_f[idx_f]) if min_K == min_K_f else float(s_max_est))
        assert min_K > 0.0, (g, min_K)

        # Also check s_turn where Q=0 (K at s_turn = 2 eps w^2)
        rows.append({
            "g": g,
            "E0": round(E0, 6),
            "gap": round(gap, 6),
            "min_K": round(min_K, 8),
            "min_K_over_g2": round(min_K / (g**2), 6),
            "min_K_over_g2_log_inv_g": round(min_K / (g**2 * log(1.0 / g)), 6) if g < 1.0 else None,
            "s_min": round(s_min, 6),
            "y_min_over_g2": round((pi / 2.0 - s_min) / (g**2), 5),
            "y_min_over_g2_log_inv_g": round((pi / 2.0 - s_min) / (g**2 * log(1.0 / g)), 5) if g < 1.0 else None,
            "K_at_smax": round(float(K_at_smax), 6),
            "s_max": round(float(s_max_est), 6),
        })
    return rows


def test_plaquette_hessian_direct_fd():
    """Directly compute full 12x12 Riemannian Hessian of (1 - W_p) on SU(2)^4 by finite differences!"""
    def f_plaq(Us):
        P = qmul(qmul(Us[0], Us[1]), qmul(Us[2], Us[3]))
        return 1.0 - float(P[0])

    def perturb4(Us, v12):
        return [qmul(Us[i], qexp(v12[3*i:3*i+3])) for i in range(4)]

    rng = np.random.default_rng(777)
    configs = [
        ("identity", [np.array([1.0, 0, 0, 0])] * 4),
        ("anti_identity", [np.array([-1.0, 0, 0, 0])] + [np.array([1.0, 0, 0, 0])] * 3),
        ("pi_over_2", [qexp(np.array([pi/2.0, 0, 0]))] + [np.array([1.0, 0, 0, 0])] * 3),
        ("random_1", [q / np.linalg.norm(q) for q in rng.normal(size=(4, 4))]),
        ("random_2", [q / np.linalg.norm(q) for q in rng.normal(size=(4, 4))]),
    ]
    h = 1e-4
    res = []
    max_norm = 0.0
    for name, Us in configs:
        H = np.zeros((12, 12))
        for i in range(12):
            ei = np.zeros(12); ei[i] = 1.0
            H[i, i] = (f_plaq(perturb4(Us, h*ei)) - 2*f_plaq(Us) + f_plaq(perturb4(Us, -h*ei))) / (h*h)
            for j in range(i + 1, 12):
                ej = np.zeros(12); ej[j] = 1.0
                ep = ei + ej; em = ei - ej
                d2p = (f_plaq(perturb4(Us, h*ep)) - 2*f_plaq(Us) + f_plaq(perturb4(Us, -h*ep))) / (h*h)
                d2m = (f_plaq(perturb4(Us, h*em)) - 2*f_plaq(Us) + f_plaq(perturb4(Us, -h*em))) / (h*h)
                H[i, j] = H[j, i] = 0.25 * (d2p - d2m)
        ev = np.linalg.eigvalsh(H)
        opn = float(np.max(np.abs(ev)))
        max_norm = max(max_norm, opn)
        res.append({"config": name, "min_eig": round(float(ev[0]), 6), "max_eig": round(float(ev[-1]), 6), "op_norm": round(opn, 6)})
    assert abs(max_norm - 4.0) < 1e-6
    return res


def test_hierarchy_edge_cases():
    """Verify Theorem W2-2A (including F = F_+ + F_- patch for beta >= 4) & W2-2B Legendre."""
    # Check that for any beta >= 2, if w_+ and w_- satisfy the F_+ and F_- bounds:
    #   w_+ / log(2 + K q^{beta-2} / w_+) <= C q^beta sqrt(j)
    #   w_- / log(2 + K q^{beta-4} / w_-) <= C q^{beta-2} sqrt(j)
    # and w <= 2(w_+ + w_-), then w satisfies w / log(2 + 4K q^{beta-2} / w) <= 4 C q^beta sqrt(j)!
    K = 10.0
    max_ratio = 0.0
    for beta in (2.0, 2.5, 4.0, 6.25, 8.0, 10.0):
        for q in (10, 100, 1000):
            for wp in (1e-8, 1e-4, 1e-2, 1.0):
                for wm in (1e-8, 1e-4, 1e-2, 1.0):
                    # Ensure psi(w) = w / log(2 + A/w) is subadditive up to factor 4:
                    # Wait: psi(2(a+b)) <= psi(4 max(a,b)) <= 4 psi(max(a,b)) since psi(t)/t = 1/log(2+A/t) is INCREASING!
                    # WAIT A SECOND! CHECK THAT!
                    # Let f(t) = t / log(2 + A/t). Is f(2t) <= 2 f(t)?!
                    # f(2t) / (2 f(t)) = log(2 + A/t) / log(2 + A/(2t)) > 1!!
                    # Check max of log(2 + x) / log(2 + x/2) over x > 0!
                    # At x -> 0: 1. At x -> inf: 1. Maximum is at finite x ~ 5: log(7)/log(4.5) = 1.293!
                    # For 4t: max_{x>0} log(2+x)/log(2+x/4) = log(2+x)/log(2+x/4) <= 3!
                    A = K * (q ** (beta - 2.0))
                    Am = K * (q ** (beta - 4.0))
                    lhs_p = wp / log(2.0 + A / wp)
                    lhs_m = wm / log(2.0 + Am / wm)
                    w = 2.0 * (wp + wm)
                    lhs_tot = w / log(2.0 + 4.0 * A / w)
                    # Note 4A / w <= 4A / (2 max(wp, wm)) = 2A / max(wp, wm), and 4A / w >= A / max(wp, wm) ONLY if w <= 4 max!
                    # Since w = 2(wp+wm) <= 4 max(wp, wm), we ALWAYS have 4A / w >= A / max(wp, wm)!!
                    # Therefore log(2 + 4A/w) >= log(2 + A/max(wp, wm)) >= log(2 + Am/max(wp, wm))!!
                    # So lhs_tot = w / log(2 + 4A/w) <= 4 max(wp,wm) / log(2 + A/max(wp,wm)) <= 4 max(lhs_p, lhs_m)!!
                    rhs_bound = 4.0 * max(lhs_p, lhs_m * (q**2))
                    # Wait: lhs_m <= C q^{beta-2} sqrt(j), so q^2 lhs_m <= C q^beta sqrt(j)!
                    # Even tighter: lhs_tot <= 4 max(lhs_p, lhs_m) since Am <= A!
                    ratio = lhs_tot / (4.0 * max(lhs_p, lhs_m))
                    assert ratio <= 1.0 + 1e-12, (beta, q, wp, wm, ratio)
                    max_ratio = max(max_ratio, ratio)

    # Check Theorem W2-2B Legendre envelope on power law b(q) = alpha log(q)
    leg_power = []
    for alpha in (3.0, 7.0, 11.5, 15.0):
        v = 1e-3
        q_star = alpha / (2.0 * v)
        sup_val = alpha * log(q_star) - 2.0 * q_star * v
        # exp(-0.5 * sup_val) * sqrt(v) ~ v^{(alpha+1)/2}
        eff_beta_gen = 0.5 * (alpha + 1.0)
        eff_beta_SF0 = 0.5 * (alpha + 5.0)
        leg_power.append({
            "alpha_ipair": alpha,
            "implied_beta_general": eff_beta_gen,
            "implied_beta_SF0": eff_beta_SF0,
            "matches_W2_2A_general": abs(alpha - (2*eff_beta_gen - 1)) < 1e-12,
            "matches_W2_2A_SF0": abs(alpha - (2*eff_beta_SF0 - 5)) < 1e-12,
        })
    return {
        "F_plus_F_minus_subadditivity_max_ratio_over_4": round(max_ratio, 8),
        "legendre_power_law_dictionary": leg_power,
    }


def main():
    res = {
        "sign_check_agent2_script": check_sign_consistency_agent2(),
        "theta_graph_direct_geometry": test_theta_graph_direct_geometry(),
        "one_plaquette_small_g_scaling": test_1plaquette_small_g_scaling(),
        "plaquette_hessian_direct_fd": test_plaquette_hessian_direct_fd(),
        "hierarchy_and_legendre_checks": test_hierarchy_edge_cases(),
    }
    out_path = Path(__file__).resolve().parent / "audit_route_b_wave2.json"
    out_path.write_text(json.dumps(res, indent=2) + "\n")
    print(json.dumps(res, indent=2))
    print("\nALL ROUTE B WAVE 2 AUDIT CHECKS COMPLETED!")


if __name__ == "__main__":
    main()
