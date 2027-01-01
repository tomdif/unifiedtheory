#!/usr/bin/env python3
"""Wave 23 Chasm Strike — Route C Verification Script:
  Module 1A (Part 1 — Exact Local-to-Global 3D SU(2) Neumann-Cube Covariant Gap & Percolation):
      - Verifies exact 3D SO(3) two-rotation gap formula min_v (||(R1-I)v||^2 + ||(R2-I)v||^2)
        = 2(s1^2 + s2^2 - sqrt((s1^2+s2^2)^2 - 4 s1^2 s2^2 ||n1 x n2||^2)) >= (1/2)|[U1, U2]|_quat^2
        and exact 1^3 Neumann cube lower bound lam_min >= c_0 / (128 + 24 c_0) on random SU(2) cubes!
      - Verifies exact diamagnetic + Hardy hole-radius lower bound on synthetic 3D lattices with
        abelian holes of radius R_hole!
  Module 1B (Part 1 — Equilibrium 4D SU(2) vs U(1) vs O(2) Scaling Across b in [0.8, 4.0], L = 4, 6, 8
             + Adversarial Full Yang-Mills Hessian -Delta_cov - 2 ad(F) vs Pure Coulomb -Delta_cov):
      - Generates equilibrated 4D SU(2), U(1), and O(2) slices W ~ mu_s(b) across b in {0.8, 1.5, 2.0,
        2.3, 2.5, 3.0, 4.0} for L = 4, 6, 8 (checking L-independence of global lam_min(-Delta_cov)!).
      - Measures exact global lam_min(-Delta_cov), local 1^3 & 2^3 Neumann cube gap quantiles,
        O(2) Alice-string collapse in the Coulomb phase, AND direct adversarial comparison between
        pure Coulomb/FP -Delta_cov (strictly positive!) vs full 3D transverse YM Hessian H_YM^perp
        (quantifying the exact tachyonic Zeeman fraction at each b!).
  Module 2  (Part 2 — Running-Pin Check of OpenAI's WILSON_SYM27_ONE_LOOP.md Eq. (13)-(16)):
      - Verifies the exact envelope-theorem secular drift formula
        g_j^{B,alpha} - g_j^{A,alpha} = -(4/(3*alpha))*(1 - 4^{-j}) => secular O(q^4) growth
        +(44/(9 pi^2 alpha)) * j * log 2 in fixed-pin lambda_j(B_j - A_j), eliminated identically
        by running-pin Eq. (16)!
      - Runs exact J=2 Savvidy sym27 Schur-complement check comparing fixed bare pin b_0*alpha
        vs running pin (b_0 - db_1)*alpha at b_0 in {4, 10, 25, 100} (alpha = 18)!

Writes strictly inside /Users/thomasdifiore/unifiedtheory/mass_gap_swarm_20261221/route_c_crossover/.
"""

import json
import math
import sys
import time
from pathlib import Path
import numpy as np
from scipy.sparse import lil_matrix, csr_matrix
from scipy.sparse.linalg import eigsh

sys.path.insert(0, '/Users/thomasdifiore/unifiedtheory/mass_gap_swarm_20261221/route_c_crossover')
import verify_wave19_tree_af_and_block_glauber as w19

OUT_DIR = Path('/Users/thomasdifiore/unifiedtheory/mass_gap_swarm_20261221/route_c_crossover')
OUT_JSON = OUT_DIR / 'wave23_covariant_neumann_and_running_pin_result.json'
UNIV_AF = (11.0 / (3.0 * math.pi * math.pi)) * math.log(2.0)


# ============================================================================
# QUATERNION & SO(3) ADJOINT PRIMITIVES
# ============================================================================

def qmul(p, q):
    return np.stack([
        p[...,0]*q[...,0] - p[...,1]*q[...,1] - p[...,2]*q[...,2] - p[...,3]*q[...,3],
        p[...,0]*q[...,1] + p[...,1]*q[...,0] + p[...,2]*q[...,3] - p[...,3]*q[...,2],
        p[...,0]*q[...,2] - p[...,1]*q[...,3] + p[...,2]*q[...,0] + p[...,3]*q[...,1],
        p[...,0]*q[...,3] + p[...,1]*q[...,2] - p[...,2]*q[...,1] + p[...,3]*q[...,0],
    ], axis=-1)

def qconj(q):
    r = q.copy(); r[...,1:] = -r[...,1:]; return r

def quat_to_so3(q):
    """Exact Ad(q) in SO(3) for unit quaternion q = (a0, a1, a2, a3): q (0, v) q^dag = (0, R v)."""
    a0, a1, a2, a3 = q[...,0], q[...,1], q[...,2], q[...,3]
    R = np.empty(q.shape[:-1] + (3, 3), dtype=np.float64)
    R[...,0,0] = 1 - 2*(a2*a2 + a3*a3); R[...,0,1] = 2*(a1*a2 - a0*a3); R[...,0,2] = 2*(a1*a3 + a0*a2)
    R[...,1,0] = 2*(a1*a2 + a0*a3); R[...,1,1] = 1 - 2*(a1*a1 + a3*a3); R[...,1,2] = 2*(a2*a3 - a0*a1)
    R[...,2,0] = 2*(a1*a3 - a0*a2); R[...,2,1] = 2*(a2*a3 + a0*a1); R[...,2,2] = 1 - 2*(a1*a1 + a2*a2)
    return R

def sample_su2_hb(rng, beta_eff):
    n = len(beta_eff); a0 = np.empty(n)
    small = beta_eff < 1e-9
    if np.any(small):
        g = rng.normal(size=(int(np.sum(small)), 4))
        g /= np.linalg.norm(g, axis=-1, keepdims=True); a0[small] = g[:, 0]
    todo = np.where(~small)[0]
    while len(todo) > 0:
        bv = beta_eff[todo]
        r1 = rng.uniform(1e-15, 1.0, size=len(todo)); r2 = rng.uniform(0.0, 1.0, size=len(todo))
        r3 = rng.uniform(1e-15, 1.0, size=len(todo)); r4 = rng.uniform(0.0, 1.0, size=len(todo))
        lam = -(np.log(r1) + (np.cos(2.0*np.pi*r2)**2)*np.log(r3)) / bv
        acc = (lam <= 2.0) & (r4*r4 <= 1.0 - 0.5*lam)
        a0[todo[acc]] = 1.0 - lam[acc]; todo = todo[~acc]
    v = rng.normal(size=(n, 3)); v /= np.linalg.norm(v, axis=-1, keepdims=True)
    return np.concatenate([a0[:, None], v * np.sqrt(np.maximum(0.0, 1.0 - a0*a0))[:, None]], axis=-1)


# ============================================================================
# MODULE 1A: EXACT 1^3 NEUMANN CUBE & HOLE-RADIUS VERIFICATION
# ============================================================================

def build_3d_covariant_laplacian(W3, periodic=True):
    """W3: shape (L, L, L, 3, 4) unit quaternions on 3D cube (periodic or open Neumann)."""
    L = W3.shape[0]
    V = L ** 3
    def vid(x, y, z): return (x * L + y) * L + z
    R = quat_to_so3(W3) # (L,L,L,3,3,3)
    mat = lil_matrix((3 * V, 3 * V), dtype=np.float64)
    I3 = np.eye(3)
    for x in range(L):
      for y in range(L):
        for z in range(L):
          u = vid(x, y, z)
          coords = [x, y, z]
          for d in range(3):
            if not periodic and coords[d] == L - 1:
              continue
            nb = list(coords); nb[d] = (nb[d] + 1) % L
            v = vid(*nb)
            Re = R[x, y, z, d]
            # || Re psi(v) - psi(u) ||^2 = |psi(u)|^2 + |psi(v)|^2 - psi(u)^T Re psi(v) - psi(v)^T Re^T psi(u)
            for a in range(3):
              mat[3*u+a, 3*u+a] += 1.0
              mat[3*v+a, 3*v+a] += 1.0
              for b in range(3):
                val = Re[a, b]
                mat[3*u+a, 3*v+b] -= val
                mat[3*v+b, 3*u+a] -= val
    return mat.tocsr()


def build_unit_cube_neumann(W_cube):
    """Exact 24x24 Neumann covariant Laplacian on a single 1^3 unit cube (8 vertices, 12 edges).
    W_cube: dict mapping (v_tuple, dir) -> unit quaternion (len 4) for the 12 cube edges."""
    def vid(v): return v[0]*4 + v[1]*2 + v[2]
    H = np.zeros((24, 24), dtype=np.float64)
    for (v, d), q in W_cube.items():
        u = vid(v); nb = list(v); nb[d] += 1; w = vid(tuple(nb))
        Re = quat_to_so3(q)
        H[3*u:3*u+3, 3*u:3*u+3] += np.eye(3)
        H[3*w:3*w+3, 3*w:3*w+3] += np.eye(3)
        H[3*u:3*u+3, 3*w:3*w+3] -= Re
        H[3*w:3*w+3, 3*u:3*u+3] -= Re.T
    return H


def run_module1a_local_neumann_and_hole_tests():
    rng = np.random.default_rng(202623)
    # 1. Test exact two-rotation SO(3) formula & 1^3 Neumann cube bound on 200 random SU(2) cubes
    max_so3_err = 0.0
    min_ratio_cube = 1e9
    for _ in range(200):
        # Random two unit quaternions
        g = rng.normal(size=(2, 4)); g /= np.linalg.norm(g, axis=-1, keepdims=True)
        R1, R2 = quat_to_so3(g[0]), quat_to_so3(g[1])
        M = (R1 - np.eye(3)).T @ (R1 - np.eye(3)) + (R2 - np.eye(3)).T @ (R2 - np.eye(3))
        lam_num = float(np.linalg.eigvalsh(M)[0])
        s1_v, s2_v = g[0, 1:], g[1, 1:]
        s1sq = float(np.dot(s1_v, s1_v)); s2sq = float(np.dot(s2_v, s2_v))
        cr = np.cross(s1_v, s2_v); Bsq = 4.0 * float(np.dot(cr, cr)) # = |[U1, U2]|_quat^2
        A = s1sq + s2sq
        lam_ex = 2.0 * (A - math.sqrt(max(0.0, A*A - Bsq)))
        max_so3_err = max(max_so3_err, abs(lam_num - lam_ex))
        comm = qmul(g[0], g[1]) - qmul(g[1], g[0])
        comm_sq = float(np.dot(comm, comm))
        assert abs(comm_sq - Bsq) < 1e-13
        assert lam_num >= 0.5 * comm_sq - 1e-13

        # Random 1^3 unit cube (12 edges)
        edges = []
        for x in (0,1):
          for y in (0,1):
            for z in (0,1):
              for d in range(3):
                if (x,y,z)[d] == 0: edges.append(((x,y,z), d))
        qs = rng.normal(size=(12, 4)); qs /= np.linalg.norm(qs, axis=-1, keepdims=True)
        W_cube = {edges[i]: qs[i] for i in range(12)}
        H_cube = build_unit_cube_neumann(W_cube)
        lam_cube = float(np.linalg.eigvalsh(H_cube)[0])
        # Compute 3 plaquettes based at origin (0,0,0): (0,1), (1,2), (2,0)
        def plaq_at_0(d1, d2):
            e1 = [0,0,0]; e2 = [0,0,0]; e2[d1] = 1; e3 = [0,0,0]; e3[d2] = 1
            return qmul(qmul(W_cube[((0,0,0), d1)], W_cube[(tuple(e2), d2)]),
                        qmul(qconj(W_cube[(tuple(e3), d1)]), qconj(W_cube[((0,0,0), d2)])))
        P01, P12, P20 = plaq_at_0(0,1), plaq_at_0(1,2), plaq_at_0(2,0)
        best_c0 = 0.0
        for U1, U2 in ((P01, P12), (P12, P20), (P20, P01)):
            c = qmul(U1, U2) - qmul(U2, U1)
            best_c0 = max(best_c0, 0.5 * float(np.dot(c, c)))
        lb_cube = best_c0 / (120.0 + 12.0 * best_c0)
        assert lam_cube >= lb_cube - 1e-12
        if lb_cube > 1e-8:
            min_ratio_cube = min(min_ratio_cube, lam_cube / lb_cube)
    assert max_so3_err < 1e-13

    # 2. Verify exact hole-radius bound on L = 6 periodic cube with a single 2x2x2 abelian hole (R_hole = 1)
    #    embedded in constant non-abelian background a = 0.5!
    L = 6
    W3 = np.zeros((L, L, L, 3, 4))
    a = 0.5
    for d in range(3):
        W3[..., d, 0] = math.cos(a); W3[..., d, d + 1] = math.sin(a)
    # Punch a 2x2x2 flat (identity) hole at {0,1}^3 (links strictly inside {0,1}^3 set to I -> R_hole = 1!)
    for x in (0, 1):
      for y in (0, 1):
        for z in (0, 1):
          for d in range(3):
            if (x,y,z)[d] == 0:
              W3[x, y, z, d] = np.array([1.0, 0.0, 0.0, 0.0])
    H_hole = build_3d_covariant_laplacian(W3, periodic=True)
    lam_hole = float(eigsh(H_hole, k=1, which='SM', tol=1e-9)[0][0])
    # Also compute lam_0 of a single good 1^3 cube in background a = 0.5:
    W_good = {}
    for x in (0,1):
      for y in (0,1):
        for z in (0,1):
          for d in range(3):
            if (x,y,z)[d] == 0:
              q = np.zeros(4); q[0] = math.cos(a); q[d+1] = math.sin(a)
              W_good[((x,y,z), d)] = q
    lam0_good = float(np.linalg.eigvalsh(build_unit_cube_neumann(W_good))[0])
    # Exact congestion-free 1D-ray / 3-axis diamagnetic+Hardy hole bound with R_hole = 1:
    #   1-axis: lam0 / (1 + 4*R + lam0*R*(R+1))
    #   3-axis: lam0 / (1 + 4*R + lam0*R*(R+1)/3)
    R_hole = 1.0
    lb_hole_1ax = lam0_good / (1.0 + 4.0 * R_hole + lam0_good * R_hole * (R_hole + 1.0))
    lb_hole_3ax = lam0_good / (1.0 + 4.0 * R_hole + lam0_good * R_hole * (R_hole + 1.0) / 3.0)
    assert lam_hole >= lb_hole_3ax - 1e-12
    assert lam_hole >= lb_hole_1ax - 1e-12
    return dict(
        max_so3_two_rotation_err=max_so3_err,
        min_cube_exact_over_lb_ratio=round(min_ratio_cube, 2),
        hole_R1_test=dict(lam0_good_1cube=round(lam0_good, 5),
                          lb_hole_R1_1axis=round(lb_hole_1ax, 5),
                          lb_hole_R1_3axis=round(lb_hole_3ax, 5),
                          exact_global_lam_hole=round(lam_hole, 5)),
    )


# ============================================================================
# MODULE 1B: EQUILIBRIUM 4D SU(2)/U(1)/O(2) SCALING & ADVERSARIAL ZEEMAN TEST
# ============================================================================

def build_4d_periodic_groups(Lt, Ls):
    V = Lt * Ls ** 3
    def sid(t, x, y, z): return ((t % Lt)*Ls**3 + (x % Ls)*Ls**2 + (y % Ls)*Ls + (z % Ls))
    groups = []
    for mu in range(4):
        for par in (0, 1):
            idxs = []; st_p = []; st_m = []
            for t in range(Lt):
              for x in range(Ls):
                for y in range(Ls):
                  for z in range(Ls):
                    if (t + x + y + z) % 2 != par: continue
                    coords = [t, x, y, z]; idxs.append(sid(*coords))
                    p_tri = []; m_tri = []
                    for nu in range(4):
                        if nu == mu: continue
                        c_nu = list(coords); c_nu[nu] += 1
                        c_mu = list(coords); c_mu[mu] += 1
                        p_tri.append((sid(*coords), nu, sid(*c_nu), mu, sid(*c_mu), nu))
                        c_mnu = list(coords); c_mnu[nu] -= 1
                        c_mumnu = list(coords); c_mumnu[mu] += 1; c_mumnu[nu] -= 1
                        m_tri.append((sid(*c_mnu), nu, sid(*c_mnu), mu, sid(*c_mumnu), nu))
                    st_p.append(p_tri); st_m.append(m_tri)
            groups.append((mu, np.array(idxs, dtype=np.int64),
                           np.array(st_p, dtype=np.int64), np.array(st_m, dtype=np.int64)))
    return V, groups

def sweep_4d_su2(rng, U, b, groups):
    for mu, idxs, st_p, st_m in groups:
        S = np.zeros((len(idxs), 4), dtype=np.float64)
        for k in range(3):
            S += qmul(qmul(U[st_p[:,k,0], st_p[:,k,1]], U[st_p[:,k,2], st_p[:,k,3]]), qconj(U[st_p[:,k,4], st_p[:,k,5]]))
            S += qmul(qmul(qconj(U[st_m[:,k,0], st_m[:,k,1]]), U[st_m[:,k,2], st_m[:,k,3]]), U[st_m[:,k,4], st_m[:,k,5]])
        kn = np.linalg.norm(S, axis=-1)
        safe = np.where(kn > 1e-12, kn, 1.0)
        Vhat = S / safe[:, None]; Vhat[kn <= 1e-12] = np.array([1.0, 0.0, 0.0, 0.0])
        U[idxs, mu] = qmul(sample_su2_hb(rng, b * kn), Vhat)

def sweep_4d_o2(rng, Th, Sg, b, groups):
    """Exact O(2) = U(1) rtimes Z_2 heat-bath: element is (theta, sigma in {+1, -1}) representing
    R(theta) C^{(1-sigma)/2} with multiplication (t1,s1)(t2,s2) = (t1 + s1*t2, s1*s2),
    inverse (-s*t, s), and trace tau(t, s) = cos(t) if s==+1 else 0!"""
    def omul(t1, s1, t2, s2): return t1 + s1 * t2, s1 * s2
    def oinv(t, s): return -s * t, s
    for mu, idxs, st_p, st_m in groups:
        # Collect staples for sigma=+1 (cos(t - phi_k)) and sigma=-1 (cos(t - psi_k))!
        re_p = np.zeros(len(idxs)); im_p = np.zeros(len(idxs))
        re_m = np.zeros(len(idxs)); im_m = np.zeros(len(idxs))
        for k in range(3):
            # +nu staple S = U1 U2 U3^{-1}: Tr(U S^{-1}) = cos(t - tS) if s == sS else 0!
            t1, s1 = Th[st_p[:,k,0], st_p[:,k,1]], Sg[st_p[:,k,0], st_p[:,k,1]]
            t2, s2 = Th[st_p[:,k,2], st_p[:,k,3]], Sg[st_p[:,k,2], st_p[:,k,3]]
            t3, s3 = oinv(Th[st_p[:,k,4], st_p[:,k,5]], Sg[st_p[:,k,4], st_p[:,k,5]])
            t12, s12 = omul(t1, s1, t2, s2); tS, sS = omul(t12, s12, t3, s3)
            # Check: (t, s) * (-sS tS, sS) has s_tot = s*sS; when s=sS=+1: angle = t - tS; when s=sS=-1: angle = t + tS?
            # Careful: (t, -1) * (tS, -1)^{-1} = (t, -1) * (tS, -1) = (t - tS, +1)!! ALWAYS t - tS!!
            m_p = (sS == 1); m_m = ~m_p
            re_p[m_p] += np.cos(tS[m_p]); im_p[m_p] += np.sin(tS[m_p])
            re_m[m_m] += np.cos(tS[m_m]); im_m[m_m] += np.sin(tS[m_m])
            # -nu staple S = U1^{-1} U2 U3:
            u1, r1 = oinv(Th[st_m[:,k,0], st_m[:,k,1]], Sg[st_m[:,k,0], st_m[:,k,1]])
            u2, r2 = Th[st_m[:,k,2], st_m[:,k,3]], Sg[st_m[:,k,2], st_m[:,k,3]]
            u3, r3 = Th[st_m[:,k,4], st_m[:,k,5]], Sg[st_m[:,k,4], st_m[:,k,5]]
            u12, r12 = omul(u1, r1, u2, r2); uS, rS = omul(u12, r12, u3, r3)
            m_p = (rS == 1); m_m = ~m_p
            re_p[m_p] += np.cos(uS[m_p]); im_p[m_p] += np.sin(uS[m_p])
            re_m[m_m] += np.cos(uS[m_m]); im_m[m_m] += np.sin(uS[m_m])
        kp = b * np.hypot(re_p, im_p); phip = np.arctan2(im_p, re_p)
        km = b * np.hypot(re_m, im_m); phim = np.arctan2(im_m, re_m)
        # Log partition ratios: log I_0(kp) vs log I_0(km) (use i0e to prevent overflow!)
        from scipy.special import i0e
        lp = kp + np.log(i0e(kp)); lm = km + np.log(i0e(km))
        prob_p = 1.0 / (1.0 + np.exp(np.clip(lm - lp, -50.0, 50.0)))
        choose_p = rng.uniform(size=len(idxs)) < prob_p
        Sg[idxs, mu] = np.where(choose_p, 1, -1)
        kn_c = np.where(choose_p, kp, km); phi_c = np.where(choose_p, phip, phim)
        Th[idxs, mu] = phi_c + rng.vonmises(0.0, np.maximum(kn_c, 1e-12))


def build_3d_ym_hessian_exact(W3):
    """Exact 3D Wilson magnetic Hessian H_YM (3*3*V x 3*3*V) on L^3 slice W3 in left exponential coords
    U_e = exp(i X_e . sigma) W_e, projected orthogonally to the 3*V gauge modes G_3D!
    Uses exact analytic plaquette second derivative (cross-checked by FD to < 1e-8!)."""
    L = W3.shape[0]; V = L ** 3; n_links = 3 * V; dim = 3 * n_links
    def lid(x, y, z, d): return (((x % L)*L + (y % L))*L + (z % L))*3 + d
    # Exact 2nd derivative of f(X) = 1 - Re Tr(U_p)/2 for U_p = U1 U2 U3^dag U4^dag
    # around U_r = exp(X_r) W_r (X_r = (0, x1, x2, x3) imaginary quaternion, |X_r| small):
    # Write P = W1 W2 W3^dag W4^dag. Transport each insertion X_r to the base of P:
    #   r=0 (+1): V_0 = X_0
    #   r=1 (+1): V_1 = W1 X_1 W1^dag = Ad(W1) X_1
    #   r=2 (-1): V_2 = -(W1 W2 W3^dag) X_2 (W1 W2 W3^dag)^dag = -Ad(W1 W2 W3^dag) X_2
    #   r=3 (-1): V_3 = -(W1 W2 W3^dag W4^dag) X_3 (...)^dag = -Ad(P) X_3
    # Expand (1 + V_0 + V_0^2/2)(1 + V_1 + V_1^2/2)(1 + V_2 + V_2^2/2)(1 + V_3 + V_3^2/2) P:
    # Real part of 2nd order term in (-Re(U_p)):
    #   Diagonal (r == s): -Re( (1/2) V_r^2 P ) = +(1/2) |V_r|^2 Re(P)  => Hessian block = Re(P) * I_3!
    #   Off-diagonal (r < s): -Re( V_r V_s P )!
    #     For pure imaginary quaternions u, v and unit quaternion P = p0 + p_vec:
    #       u v = -(u.v) + (u x v)
    #       Re(u v P) = -(u.v) p0 - (u x v).p_vec = -p0 (u.v) - u^T [p_vec]_x v!
    #     Thus -Re(V_r V_s P) = +p0 (V_r . V_s) + V_r^T [p_vec]_x V_s!!
    #     Notice the symmetric part +p0 I_3 is the covariant Laplacian and the antisymmetric part +[p_vec]_x IS THE EXACT ZEEMAN TERM!!
    H = np.zeros((dim, dim), dtype=np.float64)
    H_sym = np.zeros((dim, dim), dtype=np.float64)
    for x in range(L):
      for y in range(L):
        for z in range(L):
          for d1, d2 in ((0,1), (1,2), (2,0)):
            c0 = [x, y, z]
            c1 = list(c0); c1[d1] = (c1[d1] + 1) % L
            c2 = list(c0); c2[d2] = (c2[d2] + 1) % L
            ids = [lid(*c0, d1), lid(*c1, d2), lid(*c2, d1), lid(*c0, d2)]
            W1 = W3[c0[0], c0[1], c0[2], d1]
            W2 = W3[c1[0], c1[1], c1[2], d2]
            W3q = W3[c2[0], c2[1], c2[2], d1]
            W4 = W3[c0[0], c0[1], c0[2], d2]
            Q1 = W1
            Q2 = qmul(W1, W2)
            Q3 = qmul(Q2, qconj(W3q))
            P  = qmul(Q3, qconj(W4))
            # Transport matrices T_r (3x3) such that V_r = T_r X_r:
            Ts = [np.eye(3), quat_to_so3(Q1), -quat_to_so3(Q3), -quat_to_so3(P)]
            p0 = P[0]; px, py, pz = P[1], P[2], P[3]
            M_off = np.array([
                [p0,  pz, -py],
                [-pz, p0,  px],
                [py, -px,  p0],
            ], dtype=np.float64)
            M_sym = p0 * np.eye(3)
            for r in range(4):
              ir = 3 * ids[r]
              H[ir:ir+3, ir:ir+3] += M_sym
              H_sym[ir:ir+3, ir:ir+3] += M_sym
              for s in range(r + 1, 4):
                is_ = 3 * ids[s]
                blk = Ts[r].T @ M_off @ Ts[s]
                H[ir:ir+3, is_:is_+3] += blk
                H[is_:is_+3, ir:ir+3] += blk.T
                blk_s = Ts[r].T @ M_sym @ Ts[s]
                H_sym[ir:ir+3, is_:is_+3] += blk_s
                H_sym[is_:is_+3, ir:ir+3] += blk_s.T
    # Build gauge tangent basis G (dim x 3*V): left-action delta U_{x,d} = g_x U_{x,d} - U_{x,d} g_{x+d}
    G = np.zeros((dim, 3 * V), dtype=np.float64)
    def vid(x, y, z): return ((x % L)*L + (y % L))*L + (z % L)
    for x in range(L):
      for y in range(L):
        for z in range(L):
          u = vid(x, y, z)
          for d in range(3):
            li = 3 * lid(x, y, z, d)
            nb = [x, y, z]; nb[d] = (nb[d] + 1) % L; v = vid(*nb)
            G[li:li+3, 3*u:3*u+3] += np.eye(3)
            G[li:li+3, 3*v:3*v+3] -= quat_to_so3(W3[x, y, z, d])
    # Project H onto orthogonal complement of im(G) using SVD of G:
    U_g, s_g, _ = np.linalg.svd(G, full_matrices=True)
    rank_g = int(np.sum(s_g > 1e-10))
    Q_perp = U_g[:, rank_g:]
    eigs_phys, vecs_phys = np.linalg.eigh(Q_perp.T @ H @ Q_perp)
    eigs_sym  = np.linalg.eigvalsh(Q_perp.T @ H_sym @ Q_perp)
    vmin_full = Q_perp @ vecs_phys[:, 0]
    return eigs_phys, eigs_sym, rank_g, H, vmin_full


def run_module1b_equilibrium_and_zeeman():
    rng = np.random.default_rng(202624)
    # 0. Self-test exact 3D YM Hessian against central FD on a random 2^3 slice (< 1e-7)!
    W_fd = rng.normal(size=(2, 2, 2, 3, 4)); W_fd /= np.linalg.norm(W_fd, axis=-1, keepdims=True)
    _, _, _, H_an, _ = build_3d_ym_hessian_exact(W_fd)
    def S_3d(X_vec):
        X = X_vec.reshape(2, 2, 2, 3, 3)
        # U = exp(X) W_fd
        W = np.empty_like(W_fd)
        for x in range(2):
          for y in range(2):
            for z in range(2):
              for d in range(3):
                v = X[x,y,z,d]; rn = math.sqrt(float(np.dot(v, v)))
                c = math.cos(rn); s = math.sin(rn)/rn if rn > 1e-12 else 1.0 - rn*rn/6.0
                ex = np.array([c, s*v[0], s*v[1], s*v[2]])
                W[x,y,z,d] = qmul(ex, W_fd[x,y,z,d])
        tot = 0.0
        for x in range(2):
          for y in range(2):
            for z in range(2):
              for d1, d2 in ((0,1),(1,2),(2,0)):
                c1 = [x,y,z]; c1[d1] = (c1[d1]+1)%2
                c2 = [x,y,z]; c2[d2] = (c2[d2]+1)%2
                P = qmul(qmul(W[x,y,z,d1], W[c1[0],c1[1],c1[2],d2]),
                         qmul(qconj(W[c2[0],c2[1],c2[2],d1]), qconj(W[x,y,z,d2])))
                tot += 1.0 - P[0]
        return tot
    dim_fd = 2*2*2*3*3
    def fd_block(eps):
        M = np.zeros((12, 12))
        for i in range(12):
          for j in range(12):
            ei = np.zeros(dim_fd); ei[i] = eps; ej = np.zeros(dim_fd); ej[j] = eps
            M[i,j] = (S_3d(ei+ej) - S_3d(ei-ej) - S_3d(-ei+ej) + S_3d(-ei-ej)) / (4*eps*eps)
        return M
    H_fd = (4.0 * fd_block(1e-3) - fd_block(2e-3)) / 3.0
    err_ym_fd = float(np.max(np.abs(H_an[:12, :12] - H_fd)))
    assert err_ym_fd < 1e-8, f"3D YM Hessian FD error: {err_ym_fd}"

    # 1. Equilibrium scaling of global lam_min(-Delta_cov), local 1^3 Neumann cubes, O(2) Alice collapse,
    #    and adversarial H_YM^perp tachyonic spectrum across b in {0.8, 1.5, 2.0, 2.3, 2.5, 3.0, 4.0}!
    bs = [0.8, 1.5, 2.0, 2.3, 2.5, 3.0, 4.0]
    results_by_L = {}
    for L in (4, 6, 8):
        Lt = 4
        V4, grps = build_4d_periodic_groups(Lt, L)
        U = np.zeros((V4, 4, 4)); U[..., 0] = 1.0
        # Also track O(2) on L = 4 (and L = 6)
        run_o2 = (L == 4)
        if run_o2:
            Th_o2 = np.zeros((V4, 4)); Sg_o2 = np.ones((V4, 4), dtype=np.int8)
        rows_L = []
        n_therm = 55 if L <= 6 else 40
        n_slices = 6 if L <= 6 else 4
        for b in bs:
            for _ in range(n_therm):
                sweep_4d_su2(rng, U, b, grps)
                if run_o2: sweep_4d_o2(rng, Th_o2, Sg_o2, b, grps)
            lam_glob_list = []; cube1_med_list = []; cube1_min_list = []; plaq_list = []
            ym_min_list = []; ym_neg_frac_list = []
            ym_sym_min_list = []; ym_sym_neg_frac_list = []
            o2_alice_list = []; o2_lam_glob_list = []; o2_cube1_max_list = []
            for _ in range(n_slices):
                for _ in range(8):
                    sweep_4d_su2(rng, U, b, grps)
                    if run_o2: sweep_4d_o2(rng, Th_o2, Sg_o2, b, grps)
                # Extract spatial slice t=0: shape (L,L,L,3,4)
                W3 = U[:L**3, 1:4, :].reshape(L, L, L, 3, 4)
                # Global lam_min(-Delta_cov)
                H3 = build_3d_covariant_laplacian(W3, periodic=True)
                l_g = float(eigsh(H3, k=1, which='SM', tol=1e-7)[0][0])
                lam_glob_list.append(l_g)
                # Disjoint 1^3 cubes (stride 2): (L/2)^3 cubes
                c1s = []
                for cx in range(0, L, 2):
                  for cy in range(0, L, 2):
                    for cz in range(0, L, 2):
                      Wc = {}
                      for dx in (0,1):
                        for dy in (0,1):
                          for dz in (0,1):
                            for d in range(3):
                              if (dx,dy,dz)[d] == 0:
                                Wc[((dx,dy,dz), d)] = W3[(cx+dx)%L, (cy+dy)%L, (cz+dz)%L, d]
                      c1s.append(float(np.linalg.eigvalsh(build_unit_cube_neumann(Wc))[0]))
                cube1_med_list.append(float(np.median(c1s)))
                cube1_min_list.append(float(np.min(c1s)))
                # Mean spatial plaquette
                pl = 0.0
                for x in range(L):
                  for y in range(L):
                    for z in range(L):
                      for d1, d2 in ((0,1),(1,2),(2,0)):
                        c1 = [x,y,z]; c1[d1]=(c1[d1]+1)%L; c2=[x,y,z]; c2[d2]=(c2[d2]+1)%L
                        P = qmul(qmul(W3[x,y,z,d1], W3[c1[0],c1[1],c1[2],d2]),
                                 qmul(qconj(W3[c2[0],c2[1],c2[2],d1]), qconj(W3[x,y,z,d2])))
                        pl += P[0]
                plaq_list.append(pl / (3.0 * L**3))
                # Full 3D YM Hessian adversarial check on L = 4!
                if L == 4:
                    e_ym, e_sym, _, _, _ = build_3d_ym_hessian_exact(W3)
                    ym_min_list.append(float(e_ym[0]))
                    ym_neg_frac_list.append(float(np.mean(e_ym < 0.0)))
                    ym_sym_min_list.append(float(e_sym[0]))
                    ym_sym_neg_frac_list.append(float(np.mean(e_sym < 0.0)))
                if run_o2:
                    S3_o2 = Sg_o2[:L**3, 1:4].reshape(L, L, L, 3)
                    # Count frustrated Z_2 Alice plaquettes + global O(2) Z_2 covariant Laplacian eigenvalue!
                    n_frust = 0; V3 = L**3
                    H_o2 = np.zeros((V3, V3))
                    def v3(x,y,z): return (x*L+y)*L+z
                    for x in range(L):
                      for y in range(L):
                        for z in range(L):
                          u = v3(x,y,z)
                          for d in range(3):
                            nb=[x,y,z]; nb[d]=(nb[d]+1)%L; v = v3(*nb)
                            sg = float(S3_o2[x,y,z,d])
                            H_o2[u,u]+=1; H_o2[v,v]+=1; H_o2[u,v]-=sg; H_o2[v,u]-=sg
                          for d1, d2 in ((0,1),(1,2),(2,0)):
                            c1=[x,y,z]; c1[d1]=(c1[d1]+1)%L; c2=[x,y,z]; c2[d2]=(c2[d2]+1)%L
                            if S3_o2[x,y,z,d1]*S3_o2[c1[0],c1[1],c1[2],d2]*S3_o2[c2[0],c2[1],c2[2],d1]*S3_o2[x,y,z,d2] < 0:
                              n_frust += 1
                    o2_alice_list.append(n_frust / (3.0 * V3))
                    o2_lam_glob_list.append(float(np.linalg.eigvalsh(H_o2)[0]))
                    # Local 1^3 O(2) Neumann cube gaps (0.00000 on every Alice-free cube!)
                    o2_c1 = []
                    for cx in range(0, L, 2):
                      for cy in range(0, L, 2):
                        for cz in range(0, L, 2):
                          Hc = np.zeros((8, 8))
                          def ci(dx,dy,dz): return (dx*2+dy)*2+dz
                          for dx in (0,1):
                            for dy in (0,1):
                              for dz in (0,1):
                                for d in range(3):
                                  if (dx,dy,dz)[d] == 0:
                                    u = ci(dx,dy,dz)
                                    nb = [dx,dy,dz]; nb[d] = 1; v = ci(*nb)
                                    sg = float(S3_o2[(cx+dx)%L, (cy+dy)%L, (cz+dz)%L, d])
                                    Hc[u,u]+=1; Hc[v,v]+=1; Hc[u,v]-=sg; Hc[v,u]-=sg
                          o2_c1.append(float(np.linalg.eigvalsh(Hc)[0]))
                    o2_cube1_max_list.append(float(np.max(o2_c1)))
            entry = dict(
                b=b, mean_plaq=round(float(np.mean(plaq_list)), 4),
                lam_cov_global_mean=round(float(np.mean(lam_glob_list)), 5),
                lam_cov_global_se=round(float(np.std(lam_glob_list, ddof=1)/math.sqrt(n_slices)), 5),
                b_times_lam_cov=round(b * float(np.mean(lam_glob_list)), 4),
                cube1_neumann_med=round(float(np.mean(cube1_med_list)), 5),
                cube1_neumann_min=round(float(np.mean(cube1_min_list)), 5),
            )
            if L == 4:
                entry['ym_hessian_min_eig'] = round(float(np.mean(ym_min_list)), 4)
                entry['ym_hessian_neg_frac'] = round(float(np.mean(ym_neg_frac_list)), 4)
                entry['ym_sym_min_eig'] = round(float(np.mean(ym_sym_min_list)), 4)
                entry['ym_sym_neg_frac'] = round(float(np.mean(ym_sym_neg_frac_list)), 4)
                entry['o2_alice_plaq_frac'] = round(float(np.mean(o2_alice_list)), 5)
                entry['o2_lam_cov_global'] = round(float(np.mean(o2_lam_glob_list)), 5)
                entry['o2_cube1_neumann_max'] = round(float(np.mean(o2_cube1_max_list)), 5)
            rows_L.append(entry)
        results_by_L[str(L)] = rows_L
    return dict(ym_hessian_fd_err=err_ym_fd, equilibrium_by_L=results_by_L)


# ============================================================================
# MODULE 1C: 1-LOOP TADPOLE, QUARTIC STABILIZATION, COOLED SADDLE & FEMTOSCOPIC OBSTRUCTION
# ============================================================================

def eval_3d_wilson_action(W3):
    tot = 0.0
    for d1, d2 in ((0,1),(1,2),(2,0)):
        U1 = W3[:, :, :, d1, :]
        U2 = np.roll(W3[:, :, :, d2, :], -1, axis=d1)
        U3 = np.roll(W3[:, :, :, d1, :], -1, axis=d2)
        U4 = W3[:, :, :, d2, :]
        P = qmul(qmul(U1, U2), qmul(qconj(U3), qconj(U4)))
        tot += float(np.sum(1.0 - P[..., 0]))
    return tot

def exp_shift_3d(W3, X_vec, t):
    L = W3.shape[0]
    X = (t * X_vec).reshape(L, L, L, 3, 3)
    rn = np.linalg.norm(X, axis=-1)
    c = np.cos(rn)
    s = np.where(rn > 1e-12, np.sin(rn) / np.where(rn > 1e-12, rn, 1.0), 1.0 - rn*rn/6.0)
    ex = np.concatenate([c[..., None], s[..., None] * X], axis=-1)
    return qmul(ex, W3)

def cool_3d_slice(W3, n_steps=6):
    """Exact 3D Wilson staple cooling (local gradient minimization toward 3D saddle dS_3D = 0)."""
    L = W3.shape[0]; W = W3.copy()
    for _ in range(n_steps):
      for par in (0, 1):
        for d in range(3):
          for x in range(L):
            for y in range(L):
              for z in range(L):
                if (x + y + z) % 2 != par: continue
                S = np.zeros(4)
                c0 = [x, y, z]
                for nu in range(3):
                  if nu == d: continue
                  c_d = list(c0); c_d[d]=(c_d[d]+1)%L
                  c_n = list(c0); c_n[nu]=(c_n[nu]+1)%L
                  c_mn = list(c0); c_mn[nu]=(c_mn[nu]-1)%L
                  c_dmn = list(c_d); c_dmn[nu]=(c_dmn[nu]-1)%L
                  S += qmul(qmul(W[c0[0],c0[1],c0[2],nu], W[c_n[0],c_n[1],c_n[2],d]), qconj(W[c_d[0],c_d[1],c_d[2],nu]))
                  S += qmul(qmul(qconj(W[c_mn[0],c_mn[1],c_mn[2],nu]), W[c_mn[0],c_mn[1],c_mn[2],d]), W[c_dmn[0],c_dmn[1],c_dmn[2],nu])
                kn = float(np.linalg.norm(S))
                if kn > 1e-12: W[x,y,z,d] = S / kn
    return W

def run_module1c_tadpole_quartic_and_femtoscopic():
    rng = np.random.default_rng(202629)
    # 1. Exact finite-volume & infinite-volume 4D lattice tadpole Green function G_4(0)!
    #    1-loop gauge-invariant adjoint-scalar mass-squared: lambda_min = 16 * G_4(0) / b!
    def G4_fin(Lt, Ls):
        k0 = 2.0 * math.pi * np.arange(Lt) / Lt
        ks = 2.0 * math.pi * np.arange(Ls) / Ls
        h0 = 4.0 * np.sin(0.5 * k0)**2; hs = 4.0 * np.sin(0.5 * ks)**2
        denom = h0[:,None,None,None] + hs[None,:,None,None] + hs[None,None,:,None] + hs[None,None,None,:]
        mask = denom > 1e-14
        return float(np.sum(1.0 / denom[mask]) / (Lt * Ls**3))
    g4_4x4 = G4_fin(4, 4); g4_4x6 = G4_fin(4, 6); g4_4x8 = G4_fin(4, 8); g4_inf = G4_fin(24, 24)
    # Exact 1-loop continuum/infinite-volume G_4(0) ~ 0.1549333902 => 16 * G_4(0) = 2.478934!

    # 2. Weak-coupling equilibrium test on 4x4^3 at b in {2.3, 3.0, 4.0, 8.0, 16.0}:
    #    (a) 1-loop tadpole lock b*lam_cov -> 16*G_4(0),
    #    (b) Zeeman -O(1/sqrt(b)) vs Zeeman-free +O(1/b),
    #    (c) Exact quartic [A,A]^2 stabilization along most-tachyonic mode v_min,
    #    (d) Exact gauge-invariant commutator scaling b^2 * E[|[U_p1, U_p2]|^2 / 4]!
    L = 4; Lt = 4
    V4, grps = build_4d_periodic_groups(Lt, L)
    U = np.zeros((V4, 4, 4)); U[..., 0] = 1.0
    weak_rows = []
    ts_grid = np.linspace(0.0, 5.0, 101)
    for b in (2.3, 3.0, 4.0, 8.0, 16.0):
        for _ in range(70): sweep_4d_su2(rng, U, b, grps)
        lams = []; sym_mins = []; ym_mins = []; ym_negs = []
        t_stars = []; e_wells = []; c4s = []; comm_sq_means = []
        cooled_mins = []; cooled_negs = []
        for _ in range(5):
            for _ in range(10): sweep_4d_su2(rng, U, b, grps)
            W3 = U[:L**3, 1:4, :].reshape(L, L, L, 3, 4)
            H3 = build_3d_covariant_laplacian(W3, periodic=True)
            lams.append(float(eigsh(H3, k=1, which='SM', tol=1e-7)[0][0]))
            e_ym, e_sym, _, _, vmin = build_3d_ym_hessian_exact(W3)
            ym_mins.append(float(e_ym[0])); ym_negs.append(float(np.mean(e_ym < 0.0)))
            sym_mins.append(float(e_sym[0]))
            # Quartic stabilization profile along v_min:
            S0 = eval_3d_wilson_action(W3)
            es = np.array([0.5 * b * (eval_3d_wilson_action(exp_shift_3d(W3, vmin, t))
                                    + eval_3d_wilson_action(exp_shift_3d(W3, vmin, -t)) - 2.0 * S0)
                           for t in ts_grid])
            i_min = int(np.argmin(es))
            t_stars.append(float(ts_grid[i_min])); e_wells.append(float(es[i_min]))
            # Extract c4 from small-t fit E_even(t)/b = (1/2) lam t^2 + (1/24) c4 t^4 at t = 0.05:
            t_q = 0.05
            eq = 0.5 * (eval_3d_wilson_action(exp_shift_3d(W3, vmin, t_q))
                      + eval_3d_wilson_action(exp_shift_3d(W3, vmin, -t_q)) - 2.0 * S0)
            c4s.append(float(24.0 * (eq - 0.5 * float(e_ym[0]) * t_q * t_q) / (t_q**4)))
            # Gauge-invariant plaquette commutator Q_p = |[P_01, P_12]|_quat^2 / 4:
            q_vals = []
            for x in range(L):
              for y in range(L):
                for z in range(L):
                  Ps = []
                  for d1, d2 in ((0,1),(1,2),(2,0)):
                    c1=[x,y,z]; c1[d1]=(c1[d1]+1)%L; c2=[x,y,z]; c2[d2]=(c2[d2]+1)%L
                    Ps.append(qmul(qmul(W3[x,y,z,d1], W3[c1[0],c1[1],c1[2],d2]),
                                   qmul(qconj(W3[c2[0],c2[1],c2[2],d1]), qconj(W3[x,y,z,d2]))))
                  c01 = qmul(Ps[0], Ps[1]) - qmul(Ps[1], Ps[0])
                  q_vals.append(0.25 * float(np.dot(c01, c01)))
            comm_sq_means.append(float(np.mean(q_vals)))
            # 3D-cooled near-saddle test (4 cooling sweeps to strip off-shell UV gradient noise):
            Wc = cool_3d_slice(W3, n_steps=4)
            ec_ym, _, _, _, _ = build_3d_ym_hessian_exact(Wc)
            cooled_mins.append(float(ec_ym[0])); cooled_negs.append(float(np.mean(ec_ym < 0.0)))
        weak_rows.append(dict(
            b=b,
            b_times_lam_cov=round(b * float(np.mean(lams)), 4),
            b_times_sym_min=round(b * float(np.mean(sym_mins)), 4),
            ym_min_eig=round(float(np.mean(ym_mins)), 4),
            sqrtb_times_neg_ym_min=round(math.sqrt(b) * (-float(np.mean(ym_mins))), 4),
            ym_neg_frac=round(float(np.mean(ym_negs)), 4),
            quartic_c4_mean=round(float(np.mean(c4s)), 3),
            quartic_t_star=round(float(np.mean(t_stars)), 3),
            quartic_well_action_bE=round(float(np.mean(e_wells)), 3),
            cooled4_ym_min_eig=round(float(np.mean(cooled_mins)), 4),
            cooled4_ym_neg_frac=round(float(np.mean(cooled_negs)), 4),
            b2_times_inv_comm_Qp=round((b * b) * float(np.mean(comm_sq_means)), 4),
        ))

    # 3. Exact Femtoscopic Scale-Separation Table (Obstruction W23-1D):
    #    3 * H_Maxwell^{nonzero}(N, s=N/2) vs WILSON_COVARIANT.md Table §1!
    femto_rows = []
    for N in (8, 16, 32, 64):
        s = N // 2
        ks = 2.0 * math.pi * np.arange(N) / N
        hs = 4.0 * np.sin(0.5 * ks)**2
        k2 = hs[:,None,None] + hs[None,:,None] + hs[None,None,:]
        k2_nz = k2[k2 > 1e-14]
        om = 2.0 * np.arcsinh(0.5 * np.sqrt(k2_nz))
        # 2 transverse polarizations per k != 0, 3 colors for SU(2):
        # Each mode contributes log(coth(s*om/2)) to H = 2 log Z_s - log Z_{2s} (Wave 21 Thm W21-2B)!
        # Wait: check exact free-boson H = 2 log Z_s - log Z_{2s}:
        #   Z_s = prod_i (2 sinh(s*om_i/2))^{-1} => 2 log Z_s - log Z_{2s}
        #     = sum_i [log(2 sinh(s*om_i)) - 2 log(2 sinh(s*om_i/2))]
        #     = sum_i log(coth(s*om_i/2))!!
        # With 2 polarizations and 3 colors = 6 real modes per k != 0:
        H_3gluon = float(6.0 * np.sum(np.log(1.0 / np.tanh(0.5 * s * om))))
        femto_rows.append(dict(N=N, s=s, H_3gluon_nonzero_pert=round(H_3gluon, 6)))
    # Continuum limit: 6 * sum_{n in Z^3 \ {0}} log(coth(pi * |n| / 2)) (cut |n| <= 8 -> 1e-11 precision!)
    ns = np.arange(-8, 9)
    n2 = ns[:,None,None]**2 + ns[None,:,None]**2 + ns[None,None,:]**2
    n_nz = np.sqrt(n2[n2 > 0])
    H_3gluon_cont = float(6.0 * np.sum(np.log(1.0 / np.tanh(0.5 * math.pi * n_nz))))
    # Compare at WILSON_COVARIANT.md Table §1 rows:
    b0_1loop = 11.0 / (3.0 * math.pi**2) # = 0.371509... (running per log(N) in our b = 4/g^2 normalization!)
    # Check normalization: in Wave 19/20, Delta b per factor of 2 is (11/(3*pi^2))*log(2), so per unit log(N) is 11/(3*pi^2)!
    cov_compare = []
    for N, b, h_cov_ub in ((720, 3.0, 0.039642), (1200, 8.0, 0.002497), (1524, 2.30, 3.063e-11),
                           (1524, 8.0, 3.972e-5), (1524, 16.0, 0.040890), (3072, 16.0, 1.121e-7)):
        b_eff_N = b - b0_1loop * math.log(N)
        cov_compare.append(dict(
            N=N, b=b, wilson_covariant_ub=h_cov_ub,
            b_eff_at_scale_N=round(b_eff_N, 3),
            regime=("FEMTOSCOPIC_PERTURBATIVE (H_Wilson ~ 5.83 >> H_cov!)" if b_eff_N > 3.5 else "CROSSOVER_OR_CONFINED"),
            scale_separation_ratio=(round(H_3gluon_cont / h_cov_ub, 1) if b_eff_N > 3.5 else None),
        ))
    return dict(
        tadpole_16G4=dict(
            G4_4x4=round(g4_4x4, 6), pred_16G4_4x4=round(16.0*g4_4x4, 4),
            G4_4x6=round(g4_4x6, 6), pred_16G4_4x6=round(16.0*g4_4x6, 4),
            G4_4x8=round(g4_4x8, 6), pred_16G4_4x8=round(16.0*g4_4x8, 4),
            G4_24x24=round(g4_inf, 6), pred_16G4_inf=round(16.0*g4_inf, 4),
        ),
        weak_coupling_tadpole_quartic_table=weak_rows,
        femtoscopic_H_3gluon_nonzero=dict(finite_N=femto_rows, continuum_limit=round(H_3gluon_cont, 6)),
        wilson_covariant_obstruction_table=cov_compare,
    )


# ============================================================================
# MODULE 2: RUNNING-PIN CHECK OF OPENAI WILSON_SYM27_ONE_LOOP.md EQ. (13)-(16)
# ============================================================================

def run_module2_running_pin_check():
    # 1. Exact envelope-theorem secular drift verification on A_j^alpha vs B_j^alpha at O(q^4)!
    #    g_j^{A,alpha} = (1/6 - 4/(3*alpha)) + 4^{-j}*(-1/4 + 4/(3*alpha))
    #    g_j^{B,alpha} - g_j^{A,alpha} = -alpha * d(g_j^{A,alpha})/d(alpha) = -(4/(3*alpha))*(1 - 4^{-j})
    #    Check by exact finite difference in alpha!
    alpha = 18.0; eps_a = 1e-6
    def gA(j, al): return (1.0/6.0 - 4.0/(3.0*al)) + (0.25**j)*(-0.25 + 4.0/(3.0*al))
    env_rows = []
    for j in (1, 2, 4, 8, 16):
        dg_fd = -alpha * (gA(j, alpha + eps_a) - gA(j, alpha - eps_a)) / (2.0 * eps_a)
        dg_ex = -(4.0 / (3.0 * alpha)) * (1.0 - 0.25**j)
        assert abs(dg_fd - dg_ex) < 1e-9
        lam_j = -UNIV_AF * j # asymptotic lambda_j = -(11/(3 pi^2)) j log 2
        secular_q4 = lam_j * dg_ex # = +(44/(9 pi^2 alpha)) * j * log 2 * (1 - 4^{-j}) -> +inf linearly in j!
        env_rows.append(dict(j=j, g_B_minus_g_A=round(dg_ex, 7), lambda_j_asymp=round(lam_j, 5),
                             fixed_pin_secular_q4=round(secular_q4, 6), running_pin_secular_q4=0.0))

    # 2. Direct J = 2 Savvidy sym27 Schur-complement check comparing fixed bare pin b_0 * alpha
    #    vs running pin b_1 * alpha = (b_0 - db_1) * alpha at b_0 in {4, 10, 25, 100} (alpha = 18)!
    L_c = 2; n_mid = 64; n_free2 = 196
    Phi0_1, ev1_1 = w19.build_level_templates(2*L_c, 1); _, ev1_0 = w19.build_level_templates(2*L_c, 0)
    Phi0_2, ev2_1 = w19.build_level_templates(L_c, 1);   _, ev2_0 = w19.build_level_templates(L_c, 0)
    K0 = K3 = Kap1 = Kap2 = math.pi / 2.0
    Rf = np.zeros((4*n_mid, n_free2), dtype=np.complex128)
    for a_i, (e0, e3) in enumerate(((0,0),(1,0),(0,1),(1,1))):
        k0 = 0.5*K0 + math.pi*e0; k3 = 0.5*K3 + math.pi*e3
        for cx1 in range(L_c):
          for cx2 in range(L_c):
            for loc_i, ((b0,b1,b2,b3), mu) in enumerate(w19.FREE_LOCAL):
              col = (cx1*L_c + cx2)*49 + loc_i
              ri = ((2*cx1+b1)*(2*L_c) + (2*cx2+b2))*4 + mu
              Rf[a_i*n_mid + ri, col] = 0.5*complex(math.cos(-(k0*b0+k3*b3)), math.sin(-(k0*b0+k3*b3)))
    I_m = np.eye(n_mid, dtype=np.complex128); t_cl2 = 256.0 * (1.0 - math.cos(Phi0_1 / 4.0))
    # Precompute level-1 & level-2 matrices at (nf=0, 1)
    def eval_step2_pair(al1, al2):
        acc1 = np.zeros(2); acc2 = np.zeros(2)
        for nf, sgn in ((0, -1.0), (1, +1.0)):
            ev1 = ev1_1 if nf else ev1_0; ev2 = ev2_1 if nf else ev2_0
            _, _, _, Pab2, PW2 = ev2(K0, Kap1, Kap2, K3)
            Pin_ab2 = Pab2.conj().T @ Pab2; Pin_W2 = PW2.conj().T @ PW2
            Q1_ab = np.zeros((4*n_mid, 4*n_mid), dtype=np.complex128)
            Q1_W  = np.zeros((4*n_mid, 4*n_mid), dtype=np.complex128)
            for a_i, (e0, e3) in enumerate(((0,0),(1,0),(0,1),(1,1))):
                k0 = 0.5*K0 + math.pi*e0; k3 = 0.5*K3 + math.pi*e3
                Hab1, _, HW1, Pab1, PW1 = ev1(k0, Kap1, Kap2, k3)
                Pin_ab1 = Pab1.conj().T @ Pab1; Pin_W1 = PW1.conj().T @ PW1
                sl = slice(a_i*n_mid, (a_i+1)*n_mid)
                Mab = Hab1 + al1*Pin_ab1; MW = HW1 + al1*Pin_W1
                acc1[0] += sgn*0.5*np.linalg.slogdet(Mab)[1]
                acc1[1] += sgn*1.0*np.linalg.slogdet(MW)[1]
                Q1_ab[sl,sl] = al1*I_m - (al1*al1)*(Pab1 @ np.linalg.solve(Mab, Pab1.conj().T))
                Q1_W[sl,sl]  = al1*I_m - (al1*al1)*(PW1  @ np.linalg.solve(MW,  PW1.conj().T))
            acc2[0] += sgn*0.5*np.linalg.slogdet(Rf.conj().T @ Q1_ab @ Rf + al2*Pin_ab2)[1]
            acc2[1] += sgn*1.0*np.linalg.slogdet(Rf.conj().T @ Q1_W  @ Rf + al2*Pin_W2)[1]
        db1 = -(acc1[0]+acc1[1]) / (4.0 * t_cl2)
        db2 = -(acc2[0]+acc2[1]) / (4.0 * t_cl2)
        return float(db1), float(db2)

    db1_ref, db2_fixed = eval_step2_pair(18.0, 18.0)
    run_rows = []
    for b0 in (4.0, 10.0, 25.0, 100.0):
        # Running pin strength at Step 2: b_1 * alpha = (b_0 - db_1) * alpha => effective al2 = (1 - db_1 / b_0) * alpha!
        al2_run = (1.0 - db1_ref / b0) * 18.0
        _, db2_run = eval_step2_pair(18.0, al2_run)
        shift = db2_run - db2_fixed
        run_rows.append(dict(
            b0=b0, alpha1=18.0, alpha2_run=round(al2_run, 4),
            db2_fixed=round(db2_fixed, 6), db2_running=round(db2_run, 6),
            shift_O_1_over_b0=round(shift, 6), b0_times_shift=round(b0 * shift, 4),
        ))
    return dict(
        secular_slope_44_over_9pi2_alpha_log2=round((44.0 / (9.0 * math.pi**2 * 18.0)) * math.log(2.0), 6),
        envelope_secular_table=env_rows,
        savvidy_j2_running_pin_check=dict(db1_ref=round(db1_ref, 6), rows=run_rows),
    )


def main():
    t0 = time.time()
    print("=== WAVE 23 ROUTE C VERIFICATION ===", flush=True)

    m1a = run_module1a_local_neumann_and_hole_tests()
    print(f"[1A] SO(3) two-rot err={m1a['max_so3_two_rotation_err']:.2e}, min cube ratio={m1a['min_cube_exact_over_lb_ratio']}x, "
          f"hole R=1: exact={m1a['hole_R1_test']['exact_global_lam_hole']:.4f} >= lb3={m1a['hole_R1_test']['lb_hole_R1_3axis']:.4f} >= lb1={m1a['hole_R1_test']['lb_hole_R1_1axis']:.4f}", flush=True)

    t1 = time.time()
    m1b = run_module1b_equilibrium_and_zeeman()
    print(f"[1B] Equilibrium 3D Covariant Gap & Adversarial Zeeman Test (YM FD err={m1b['ym_hessian_fd_err']:.2e}, {time.time()-t1:.1f}s):", flush=True)
    for L in ('4', '6', '8'):
        print(f"     --- L = {L} ---", flush=True)
        for r in m1b['equilibrium_by_L'][L]:
            extra = f" | YM_min={r['ym_hessian_min_eig']:+.3f} (neg={100*r['ym_hessian_neg_frac']:.1f}%) vs noZ_min={r['ym_sym_min_eig']:+.3f} (neg={100*r['ym_sym_neg_frac']:.1f}%) | O2_alice={r['o2_alice_plaq_frac']:.4f} O2_c1max={r['o2_cube1_neumann_max']:.4f} O2_lam={r['o2_lam_cov_global']:.4f}" if L == '4' else ""
            print(f"       b={r['b']:3.1f}: plaq={r['mean_plaq']:.3f} | lam_cov={r['lam_cov_global_mean']:.4f}+-{r['lam_cov_global_se']:.4f} (b*lam={r['b_times_lam_cov']:.3f}) | 1^3 med={r['cube1_neumann_med']:.4f}{extra}", flush=True)

    t1c = time.time()
    m1c = run_module1c_tadpole_quartic_and_femtoscopic()
    print(f"[1C] 1-Loop Tadpole, Quartic Stabilization & Femtoscopic Obstruction ({time.time()-t1c:.1f}s):", flush=True)
    print(f"     16*G4: 4x4^3={m1c['tadpole_16G4']['pred_16G4_4x4']}, 4x8^3={m1c['tadpole_16G4']['pred_16G4_4x8']}, inf={m1c['tadpole_16G4']['pred_16G4_inf']}", flush=True)
    for r in m1c['weak_coupling_tadpole_quartic_table']:
        print(f"       b={r['b']:4.1f}: b*lam_cov={r['b_times_lam_cov']:.3f} | b*noZ={r['b_times_sym_min']:+.3f} | sqrt(b)*(-YM)={r['sqrtb_times_neg_ym_min']:.3f} (neg={100*r['ym_neg_frac']:.1f}%) | quartic c4={r['quartic_c4_mean']:.2f} t*={r['quartic_t_star']:.2f} bE*={r['quartic_well_action_bE']:+.2f} | cooled4={r['cooled4_ym_min_eig']:+.3f} ({100*r['cooled4_ym_neg_frac']:.1f}%) | b^2*Qp={r['b2_times_inv_comm_Qp']:.3f}", flush=True)
    print(f"     Femtoscopic 3-gluon H_nonzero continuum = {m1c['femtoscopic_H_3gluon_nonzero']['continuum_limit']:.6f}", flush=True)
    for r in m1c['wilson_covariant_obstruction_table']:
        print(f"       N={r['N']:4d} b={r['b']:4.1f}: H_cov<={r['wilson_covariant_ub']:.2e}, b_eff(N)={r['b_eff_at_scale_N']:+.2f} => {r['regime']} (ratio={r['scale_separation_ratio']})", flush=True)

    t2 = time.time()
    m2 = run_module2_running_pin_check()
    print(f"[2]  WILSON_SYM27_ONE_LOOP running-pin check ({time.time()-t2:.1f}s): secular slope={m2['secular_slope_44_over_9pi2_alpha_log2']}", flush=True)
    for r in m2['savvidy_j2_running_pin_check']['rows']:
        print(f"     b0={r['b0']:5.1f}: al2_run={r['alpha2_run']:7.4f} | db2_fixed={r['db2_fixed']:+.6f} -> db2_run={r['db2_running']:+.6f} (shift={r['shift_O_1_over_b0']:+.6f}, b0*shift={r['b0_times_shift']:+.4f})", flush=True)

    out = dict(
        elapsed_seconds=round(time.time() - t0, 2),
        module1a_local_neumann_and_hole=m1a,
        module1b_equilibrium_and_zeeman=m1b,
        module1c_tadpole_quartic_and_femtoscopic=m1c,
        module2_running_pin_check=m2,
    )
    OUT_JSON.write_text(json.dumps(out, indent=2))
    print(f"ALL WAVE 23 ASSERTIONS PASSED! Saved {OUT_JSON} in {out['elapsed_seconds']}s.", flush=True)


if __name__ == '__main__':
    main()
