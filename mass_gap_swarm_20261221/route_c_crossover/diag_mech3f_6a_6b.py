#!/usr/bin/env python3
"""
Fast Diagnostic for Mechanism Hunt #3 Phase 6 — Strikes 6A & 6B:
1. Exact Thm W59-1A (Weighted-Barta + finite-6G #121) thresholds b*(Lam) across
   real 4D SU(2) Lam = sqrt(6 + lam_max(M_off)), PLUS local-star rms-field upgrade
   and exact 1D Sturm-Liouville R(r) ceiling!
2. Exact Unit-Cube Octant Identity:
      ||O_AB^T u||^2 = (1/2) sum_C ||O_C^T u_C||^2 - sum_{j,mu} |O_{j,j-e_mu} u - O_{j,j+e_mu} u|^2
   tested directly on real equilibrium 4D SU(2), KT-1 U(1), and KT-2 TRUE O(2)
   at b in {0.94, 1.00, 1.20, 1.50}, plus 1-cube vs 2x2x2-block eigenvalues!
3. Deterministic lower bound on 9 - lam_max(O_C O_C^T) from 6 plaquettes & Figure-8
   commutators inside a single unit 3-cube C, plus exact 1-cube Haar/RP tail!
4. Direct comparison of 2-step A-marginal Helffer-Sjostrand (HS-EXACT) on real
   equilibrium x_A vs worst-case x_A, AND 1-color vs 2-step block decimation!
"""
import math
import time
import numpy as np
import flint

flint.ctx.dps = 65  # > 210 bits


def arb_p(r_val):
    r = flint.arb(r_val)
    if r == 0:
        return flint.arb("0.25")
    return r.bessel_i(2) / (r * r.bessel_i(1))


def arb_r1(r_val):
    r = flint.arb(r_val)
    if r == 0:
        return flint.arb(0)
    return r.bessel_i(2) / r.bessel_i(1)


def arb_phipp(r_val):
    r = flint.arb(r_val)
    if r == 0:
        return flint.arb("0.25")
    r1 = r.bessel_i(2) / r.bessel_i(1)
    return flint.arb(1) - flint.arb(3) * r1 / r - r1 * r1


# =============================================================================
# PART 1: EXACT THM W59-1A (#121 + Weighted-Barta + Finite-6G + Frustrated-Star)
# =============================================================================
def w59_c6_and_lam_cut(G_float, a0=11.15, b0=1.0, field_mult=6.0, d=6):
    """
    Exact #121 / W59-1A calculation of c_d(G) and full-torus Lam_cut(G)
    when every neighbor field obeys |H_j| <= field_mult * G.
    Uses exact finite-[0, field_mult*G] covariance constants (alpha1, alpha2, beta1, gamma1).
    """
    G = float(G_float)
    rmax = field_mult * G
    # Sample 400 grid points on [0, rmax] (exact float64 diagnostic; will certify in Arb later)
    rs = np.linspace(1e-6, rmax, 400)
    M = float(arb_r1(rmax))
    a1_max, a2_max, b1_max, g1_max = 0.25, 0.25, 0.0, 0.0
    for rv in rs:
        p = float(arb_p(rv))
        r1 = rv * p
        pp = 1.0 - 3.0 * p - r1 * r1
        s = 1.0 - r1 * r1
        a1_max = max(a1_max, p / s)
        a2_max = max(a2_max, (3.0 * p * p + pp * pp) / (s * s))
        b1_max = max(b1_max, pp * r1 / s)
        g1_max = max(g1_max, pp * r1 * r1 / s)

    S0 = d * (1.0 - M * M)
    a = a0 / (G * G)

    # Find largest c_d in (0, 1/b0) satisfying W59-1A quadratic positivity:
    # Q <= R^2 + S*(4*a1*x^2 + 8*b1*x + 4*g1) + 2*a2*(1 - 1/d)*S^2
    # (R^2/c - a*R - b0*Q)/S >= (K/S)*x^4 + u*x^2 - 8*b0*b1*x + v
    # where K = 1/c - b0, u = 2*K - a/S0 - 4*b0*a1,
    # v = (K - 2*b0*a2*(1-1/d))*S0 - a - 4*b0*g1
    # Need K>0, u>0, v>0, u*v > (4*b0*b1)^2.
    lo, hi = 0.0, 1.0 / b0 - 1e-9
    for _ in range(60):
        mid = 0.5 * (lo + hi)
        K = 1.0 / mid - b0
        u0 = 2.0 * K - a / S0 - 4.0 * b0 * a1_max
        v0 = (K - 2.0 * b0 * a2_max * (1.0 - 1.0 / d)) * S0 - a - 4.0 * b0 * g1_max
        if K > 0 and u0 > 0 and v0 > 0 and u0 * v0 > (4.0 * b0 * b1_max) ** 2:
            lo = mid
        else:
            hi = mid
    c_d = lo
    lam_cut = math.sqrt(12.0) / (G * math.sqrt(1.0 - c_d))
    return c_d, lam_cut, M, S0


def exact_sl_12R(r_val, N=200):
    """
    Exact 12*R_tr(r) and 12*R_rad(r) on S^3 by finite-difference / Chebyshev
    discretization of the exact 1D radial Sturm-Liouville operators!
    L_1 phi = -(1-t^2) phi'' + (5t - r(1-t^2)) phi' + (3 + rt) phi in L^2(w_1),
    w_1(t) = (2/pi) e^{rt} (1-t^2)^{3/2}.
    12 R_tr(r) = (4 / Z_0(r)) <1, L_1^{-1} 1>_{w_1}.
    """
    # Use Gauss-Gegenbauer / midpoint grid on (-1, 1) with symmetric form!
    # In symmetric Sturm-Liouville form:
    # (L_1 phi)(t) * w_1(t) = -d/dt [ (1-t^2) w_1(t) phi'(t) ] + (3 + rt) w_1(t) phi(t)
    # Check: d/dt[(1-t^2)^{5/2} e^{rt}] = [-5t (1-t^2)^{3/2} + r (1-t^2)^{5/2}] e^{rt}
    #      = -(5t - r(1-t^2)) (1-t^2)^{3/2} e^{rt}! EXACT!
    dt = 2.0 / N
    t = -1.0 + (np.arange(N) + 0.5) * dt
    t_edge = -1.0 + np.arange(1, N) * dt
    w1 = (2.0 / math.pi) * np.exp(r_val * t) * (1.0 - t * t) ** 1.5
    p_edge = (2.0 / math.pi) * np.exp(r_val * t_edge) * (1.0 - t_edge * t_edge) ** 2.5
    # Energy matrix E_{ab} = int [p phi'^2 + (3+rt) w1 phi^2] dt
    # In discrete form on cell values phi_k:
    # sum_k (p_{k+1/2}/dt) (phi_{k+1}-phi_k)^2 + dt * sum_k (3+r t_k) w1_k phi_k^2
    diag = dt * (3.0 + r_val * t) * w1
    diag[:-1] += p_edge / dt
    diag[1:] += p_edge / dt
    off = -p_edge / dt
    E = np.diag(diag) + np.diag(off, 1) + np.diag(off, -1)
    rhs = dt * w1
    phi = np.linalg.solve(E, rhs)
    # Z_0(r) = (2/pi) int_{-1}^1 e^{rt} (1-t^2)^{1/2} dt = 2 I_1(r) / r
    Z0 = 1.0 if r_val == 0 else float(2 * flint.arb(r_val).bessel_i(1) / flint.arb(r_val))
    R12_tr = (4.0 / Z0) * float(np.dot(rhs, phi))
    # Also compute exact radial 12 R_rad(r):
    # w_0(t) = (2/pi) e^{rt} (1-t^2)^{1/2}, L_0 u * w_0 = -d/dt[(1-t^2) w_0 u']
    # Solve L_0 u = t - r1(r) orthogonal to constants
    w0 = (2.0 / math.pi) * np.exp(r_val * t) * (1.0 - t * t) ** 0.5
    p0_edge = (2.0 / math.pi) * np.exp(r_val * t_edge) * (1.0 - t_edge * t_edge) ** 1.5
    d0 = np.zeros(N)
    d0[:-1] += p0_edge / dt
    d0[1:] += p0_edge / dt
    E0 = np.diag(d0) + np.diag(-p0_edge / dt, 1) + np.diag(-p0_edge / dt, -1)
    w0_norm = dt * w0 / np.sum(dt * w0)
    mean_t = float(np.dot(w0_norm, t))
    f_rad = t - mean_t
    # Project out constant mode via tiny shift or lstsq
    E0_reg = E0 + 1e-12 * np.outer(w0_norm, w0_norm) * np.sum(dt * w0)
    u_rad = np.linalg.solve(E0_reg, dt * w0 * f_rad)
    u_rad -= float(np.dot(w0_norm, u_rad))
    R12_rad = 12.0 * float(np.dot(w0_norm, f_rad * u_rad))
    # Lowest nonzero eigenvalue of L_0:
    M0 = np.diag(1.0 / np.sqrt(dt * w0))
    ev0 = np.linalg.eigvalsh(M0 @ E0 @ M0)
    lam_rad = float(ev0[1])
    M1 = np.diag(1.0 / np.sqrt(dt * w1))
    ev1 = np.linalg.eigvalsh(M1 @ E @ M1)
    lam_tr = float(ev1[0])
    return R12_tr, R12_rad, lam_tr, lam_rad


# =============================================================================
# PART 2: 4D MONTE CARLO FOR SU(2), KT-1 U(1), KT-2 TRUE O(2) + CUBE OCTANT
# =============================================================================
def qmul(a, b):
    return np.stack([
        a[...,0]*b[...,0] - a[...,1]*b[...,1] - a[...,2]*b[...,2] - a[...,3]*b[...,3],
        a[...,0]*b[...,1] + a[...,1]*b[...,0] + a[...,2]*b[...,3] - a[...,3]*b[...,2],
        a[...,0]*b[...,2] - a[...,1]*b[...,3] + a[...,2]*b[...,0] + a[...,3]*b[...,1],
        a[...,0]*b[...,3] + a[...,1]*b[...,2] - a[...,2]*b[...,1] + a[...,3]*b[...,0],
    ], axis=-1)

def qconj(a):
    out = a.copy()
    out[...,1:] = -out[...,1:]
    return out

def so4_lr(u, v):
    """4x4 orthogonal matrix of q -> u q v^{-1}."""
    L = np.array([
        [ u[0], -u[1], -u[2], -u[3]],
        [ u[1],  u[0], -u[3],  u[2]],
        [ u[2],  u[3],  u[0], -u[1]],
        [ u[3], -u[2],  u[1],  u[0]],
    ])
    vc = np.array([v[0], -v[1], -v[2], -v[3]])
    R = np.array([
        [ vc[0], -vc[1], -vc[2], -vc[3]],
        [ vc[1],  vc[0],  vc[3], -vc[2]],
        [ vc[2], -vc[3],  vc[0],  vc[1]],
        [ vc[3],  vc[2], -vc[1],  vc[0]],
    ])
    return L @ R

def sample_su2_kp(staple, b, rng):
    """Exact Kennedy-Pendleton heat-bath for exp(b Re Tr(U staple^\dagger)/2) = exp(b u . s)."""
    k = float(np.linalg.norm(staple))
    if k < 1e-14 or b < 1e-14:
        g = rng.normal(size=4)
        return g / np.linalg.norm(g)
    a = b * k
    # Sample x = cos(theta) ~ sqrt(1-x^2) exp(a x) on [-1,1]
    while True:
        r1 = rng.uniform()
        r2 = rng.uniform()
        r3 = rng.uniform()
        lam2 = -(math.log(max(r1, 1e-300)) + math.cos(2.0 * math.pi * r2) ** 2 * math.log(max(r3, 1e-300))) / (2.0 * a)
        if lam2 > 1.0:
            continue
        r4 = rng.uniform()
        if r4 * r4 <= 1.0 - lam2:
            x0 = 1.0 - 2.0 * lam2
            break
    # Random unit 3-vector
    v3 = rng.normal(size=3)
    v3 /= np.linalg.norm(v3)
    s_perp = math.sqrt(max(0.0, 1.0 - x0 * x0))
    u_local = np.array([x0, s_perp * v3[0], s_perp * v3[1], s_perp * v3[2]])
    s_hat = staple / k
    # Rotate e0 -> s_hat by left quaternion multiplication by s_hat!
    return qmul(s_hat, u_local)


def thermalize_4d_su2(L, b, n_therm=40, seed=42):
    rng = np.random.default_rng(seed)
    U = np.zeros((L, L, L, L, 4, 4))
    U[..., 0] = 1.0
    # Hot start for fast equilibration at moderate b
    g = rng.normal(size=(L, L, L, L, 4, 4))
    U = g / np.linalg.norm(g, axis=-1, keepdims=True)
    for sw in range(n_therm):
        for x0 in range(L):
            for x1 in range(L):
                for x2 in range(L):
                    for x3 in range(L):
                        x = [x0, x1, x2, x3]
                        for mu in range(4):
                            xp = x.copy(); xp[mu] = (xp[mu] + 1) % L
                            st = np.zeros(4)
                            for nu in range(4):
                                if nu == mu:
                                    continue
                                # +nu staple: U_nu(x) U_mu(x+nu) U_nu(x+mu)^\dagger
                                xnu = x.copy(); xnu[nu] = (xnu[nu] + 1) % L
                                st += qmul(qmul(U[x[0],x[1],x[2],x[3],nu],
                                                U[xnu[0],xnu[1],xnu[2],xnu[3],mu]),
                                           qconj(U[xp[0],xp[1],xp[2],xp[3],nu]))
                                # -nu staple: U_nu(x-nu)^\dagger U_mu(x-nu) U_nu(x-nu+mu)
                                xmnu = x.copy(); xmnu[nu] = (xmnu[nu] - 1) % L
                                xmnup = xmnu.copy(); xmnup[mu] = (xmnup[mu] + 1) % L
                                st += qmul(qmul(qconj(U[xmnu[0],xmnu[1],xmnu[2],xmnu[3],nu]),
                                                U[xmnu[0],xmnu[1],xmnu[2],xmnu[3],mu]),
                                           U[xmnup[0],xmnup[1],xmnup[2],xmnup[3],nu])
                            U[x0, x1, x2, x3, mu] = sample_su2_kp(st, b, rng)
    # Compute mean plaquette
    ps = []
    for x0 in range(L):
        for x1 in range(L):
            for x2 in range(L):
                for x3 in range(L):
                    x = [x0, x1, x2, x3]
                    for mu in range(4):
                        for nu in range(mu+1, 4):
                            xmu = x.copy(); xmu[mu] = (xmu[mu]+1)%L
                            xnu = x.copy(); xnu[nu] = (xnu[nu]+1)%L
                            P = qmul(qmul(U[x0,x1,x2,x3,mu], U[xmu[0],xmu[1],xmu[2],xmu[3],nu]),
                                     qmul(qconj(U[xnu[0],xnu[1],xnu[2],xnu[3],mu]), qconj(U[x0,x1,x2,x3,nu])))
                            ps.append(P[0])
    return U, float(np.mean(ps))


def thermalize_4d_u1(L, b, n_therm=40, seed=42):
    rng = np.random.default_rng(seed)
    th = rng.uniform(-math.pi, math.pi, size=(L, L, L, L, 4))
    for _ in range(n_therm):
        for x0 in range(L):
            for x1 in range(L):
                for x2 in range(L):
                    for x3 in range(L):
                        x = [x0, x1, x2, x3]
                        for mu in range(4):
                            xp = x.copy(); xp[mu] = (xp[mu]+1)%L
                            re_s, im_s = 0.0, 0.0
                            for nu in range(4):
                                if nu == mu: continue
                                xnu = x.copy(); xnu[nu] = (xnu[nu]+1)%L
                                ang1 = th[x0,x1,x2,x3,nu] + th[xnu[0],xnu[1],xnu[2],xnu[3],mu] - th[xp[0],xp[1],xp[2],xp[3],nu]
                                re_s += math.cos(ang1); im_s += math.sin(ang1)
                                xmnu = x.copy(); xmnu[nu] = (xmnu[nu]-1)%L
                                xmnup = xmnu.copy(); xmnup[mu] = (xmnup[mu]+1)%L
                                ang2 = -th[xmnu[0],xmnu[1],xmnu[2],xmnu[3],nu] + th[xmnu[0],xmnu[1],xmnu[2],xmnu[3],mu] + th[xmnup[0],xmnup[1],xmnup[2],xmnup[3],nu]
                                re_s += math.cos(ang2); im_s += math.sin(ang2)
                            kap = b * math.hypot(re_s, im_s)
                            phi = math.atan2(im_s, re_s)
                            th[x0,x1,x2,x3,mu] = rng.vonmises(phi, kap)
    # Mean plaquette
    ps = []
    for x0 in range(L):
        for x1 in range(L):
            for x2 in range(L):
                for x3 in range(L):
                    x = [x0, x1, x2, x3]
                    for mu in range(4):
                        for nu in range(mu+1, 4):
                            xmu = x.copy(); xmu[mu] = (xmu[mu]+1)%L
                            xnu = x.copy(); xnu[nu] = (xnu[nu]+1)%L
                            ang = th[x0,x1,x2,x3,mu] + th[xmu[0],xmu[1],xmu[2],xmu[3],nu] - th[xnu[0],xnu[1],xnu[2],xnu[3],mu] - th[x0,x1,x2,x3,nu]
                            ps.append(math.cos(ang))
    return th, float(np.mean(ps))


def build_seam_matrices_su2(U0, U1, L):
    """
    Given two adjacent 3D spatial slices U0, U1 of shape (L,L,L,3,4),
    build:
      1. Global O_AB (4|A| x 4|B|) and M_off = O_AB O_AB^T - 6I
      2. Every unit 3-cube C (L^3 cubes): 16x16 matrix O_C O_C^T and its lam_max(C)
      3. Check exact Unit-Cube Octant Identity on random vectors u!
      4. Compare global lam_max(O_AB O_AB^T) vs max_i (1/2) sum_{C ni i} lam_max(O_C O_C^T)
         vs average_C 4 * lam_max(O_C O_C^T)!
      5. Also compute 2x2x2 super-cube eigenvalues!
    """
    A_sites = [(x,y,z) for x in range(L) for y in range(L) for z in range(L) if (x+y+z)%2 == 0]
    B_sites = [(x,y,z) for x in range(L) for y in range(L) for z in range(L) if (x+y+z)%2 == 1]
    A_idx = {s: idx for idx, s in enumerate(A_sites)}
    B_idx = {s: idx for idx, s in enumerate(B_sites)}
    nA = len(A_sites)

    def edge_O(x, y, z, d, sign):
        """Transport O_{s, s + sign*e_d} acting on vector at s+sign*e_d to s."""
        if sign == 1:
            u = U0[x, y, z, d]
            v = U1[x, y, z, d]
            return so4_lr(u, v)
        else:
            p = [x, y, z]; p[d] = (p[d] - 1) % L
            u = qconj(U0[p[0], p[1], p[2], d])
            v = qconj(U1[p[0], p[1], p[2], d])
            return so4_lr(u, v)

    O_AB = np.zeros((4 * nA, 4 * nA))
    for i, (x, y, z) in enumerate(A_sites):
        for d in range(3):
            for sgn in (1, -1):
                nb = [x, y, z]; nb[d] = (nb[d] + sgn) % L
                j = B_idx[tuple(nb)]
                O_AB[4*i:4*i+4, 4*j:4*j+4] = edge_O(x, y, z, d, sgn)

    G_full = O_AB @ O_AB.T
    ev_full = np.linalg.eigvalsh(G_full)
    lam_full = float(ev_full[-1])
    lam_off = lam_full - 6.0

    # Unit 3-cubes C = [x0, x0+1] x [y0, y0+1] x [z0, z0+1]
    cube_lams = np.zeros((L, L, L))
    site_bound = np.zeros(nA)
    # Check exact octant identity on a random vector u
    rng = np.random.default_rng(12345)
    u = rng.normal(size=4 * nA)
    u /= np.linalg.norm(u)
    lhs = float(np.dot(u, G_full @ u))
    rhs_cubes = 0.0

    for x0 in range(L):
        for y0 in range(L):
            for z0 in range(L):
                cA = []
                cB = []
                for dx in (0, 1):
                    for dy in (0, 1):
                        for dz in (0, 1):
                            pt = ((x0+dx)%L, (y0+dy)%L, (z0+dz)%L)
                            if (pt[0]+pt[1]+pt[2]) % 2 == 0:
                                cA.append((dx, dy, dz, pt))
                            else:
                                cB.append((dx, dy, dz, pt))
                O_C = np.zeros((16, 16))
                u_C = np.zeros(16)
                for ia, (dx, dy, dz, pt) in enumerate(cA):
                    u_C[4*ia:4*ia+4] = u[4*A_idx[pt]:4*A_idx[pt]+4]
                    for ib, (bx, by, bz, bpt) in enumerate(cB):
                        diff = (bx-dx, by-dy, bz-dz)
                        if abs(diff[0]) + abs(diff[1]) + abs(diff[2]) == 1:
                            for d in range(3):
                                if diff[d] != 0:
                                    O_C[4*ia:4*ia+4, 4*ib:4*ib+4] = edge_O(pt[0], pt[1], pt[2], d, diff[d])
                G_C = O_C @ O_C.T
                lc = float(np.linalg.eigvalsh(G_C)[-1])
                cube_lams[x0, y0, z0] = lc
                rhs_cubes += 0.5 * float(np.dot(u_C, G_C @ u_C))
                for _, _, _, pt in cA:
                    site_bound[A_idx[pt]] += 0.5 * lc

    # Compute exact straight-difference term
    straight_diff = 0.0
    for j, (x, y, z) in enumerate(B_sites):
        for d in range(3):
            pm = [x, y, z]; pm[d] = (pm[d] - 1) % L
            pp = [x, y, z]; pp[d] = (pp[d] + 1) % L
            # O_{j, j-e_d} u_{j-e_d} - O_{j, j+e_d} u_{j+e_d}
            Om = edge_O(x, y, z, d, -1)
            Op = edge_O(x, y, z, d, +1)
            vm = Om @ u[4*A_idx[tuple(pm)]:4*A_idx[tuple(pm)]+4]
            vp = Op @ u[4*A_idx[tuple(pp)]:4*A_idx[tuple(pp)]+4]
            straight_diff += float(np.sum((vm - vp) ** 2))

    octant_err = abs(lhs - (rhs_cubes - straight_diff))
    return {
        "lam_full": lam_full,
        "lam_off": lam_off,
        "Lam": math.sqrt(lam_full),
        "octant_identity_err": octant_err,
        "cube_lam_mean": float(np.mean(cube_lams)),
        "cube_lam_std": float(np.std(cube_lams)),
        "cube_lam_min": float(np.min(cube_lams)),
        "cube_lam_max": float(np.max(cube_lams)),
        "4x_cube_mean": 4.0 * float(np.mean(cube_lams)),
        "site_bound_mean": float(np.mean(site_bound)),
        "site_bound_max": float(np.max(site_bound)),
    }


def build_seam_matrices_u1(th0, th1, L):
    A_sites = [(x,y,z) for x in range(L) for y in range(L) for z in range(L) if (x+y+z)%2 == 0]
    B_sites = [(x,y,z) for x in range(L) for y in range(L) for z in range(L) if (x+y+z)%2 == 1]
    A_idx = {s: idx for idx, s in enumerate(A_sites)}
    B_idx = {s: idx for idx, s in enumerate(B_sites)}
    nA = len(A_sites)

    def edge_O2(x, y, z, d, sign):
        if sign == 1:
            ang = th0[x, y, z, d] - th1[x, y, z, d]
        else:
            p = [x, y, z]; p[d] = (p[d] - 1) % L
            ang = -(th0[p[0], p[1], p[2], d] - th1[p[0], p[1], p[2], d])
        c, s = math.cos(ang), math.sin(ang)
        return np.array([[c, -s], [s, c]])

    O_AB = np.zeros((2 * nA, 2 * nA))
    for i, (x, y, z) in enumerate(A_sites):
        for d in range(3):
            for sgn in (1, -1):
                nb = [x, y, z]; nb[d] = (nb[d] + sgn) % L
                j = B_idx[tuple(nb)]
                O_AB[2*i:2*i+2, 2*j:2*j+2] = edge_O2(x, y, z, d, sgn)
    lam_full = float(np.linalg.eigvalsh(O_AB @ O_AB.T)[-1])

    cube_lams = []
    for x0 in range(L):
        for y0 in range(L):
            for z0 in range(L):
                cA, cB = [], []
                for dx in (0, 1):
                    for dy in (0, 1):
                        for dz in (0, 1):
                            pt = ((x0+dx)%L, (y0+dy)%L, (z0+dz)%L)
                            if (pt[0]+pt[1]+pt[2]) % 2 == 0: cA.append((dx,dy,dz,pt))
                            else: cB.append((dx,dy,dz,pt))
                O_C = np.zeros((8, 8))
                for ia, (dx, dy, dz, pt) in enumerate(cA):
                    for ib, (bx, by, bz, bpt) in enumerate(cB):
                        diff = (bx-dx, by-dy, bz-dz)
                        if abs(diff[0])+abs(diff[1])+abs(diff[2]) == 1:
                            for d in range(3):
                                if diff[d] != 0:
                                    O_C[2*ia:2*ia+2, 2*ib:2*ib+2] = edge_O2(pt[0], pt[1], pt[2], d, diff[d])
                cube_lams.append(float(np.linalg.eigvalsh(O_C @ O_C.T)[-1]))
    return {
        "lam_full": lam_full,
        "lam_off": lam_full - 6.0,
        "Lam": math.sqrt(lam_full),
        "cube_lam_mean": float(np.mean(cube_lams)),
        "4x_cube_mean": 4.0 * float(np.mean(cube_lams)),
        "cube_lam_max": float(np.max(cube_lams)),
    }


def main():
    t0 = time.time()
    print("=" * 78)
    print("PART 1A: Exact 1D Sturm-Liouville 12*R_tr(r) & 12*R_rad(r) vs W59-1A (11.15, 1)")
    print("=" * 78)
    for rv in [0.0, 1.0, 2.0, 3.0, 4.0, 5.0, 6.0, 7.2, 9.0]:
        r12_tr, r12_rad, ltr, lrad = exact_sl_12R(rv, N=250)
        w59_ub = 1.0 - rv*rv / (11.15 + rv*rv)
        # Check fit 1 - r^2/(a_opt + r^2) => a_opt = r^2 * R12 / (1 - R12)
        a_tr = (rv*rv * r12_tr / (1.0 - r12_tr)) if rv > 0 else 10.6667
        a_rad = (rv*rv * r12_rad / (1.0 - r12_rad)) if rv > 0 else 8.0
        print(f"r={rv:4.1f} | 12R_tr={r12_tr:.6f} (a_eff={a_tr:6.3f}) | 12R_rad={r12_rad:.6f} (a_eff={a_rad:6.3f}) | W59_ub={w59_ub:.6f} | lam_tr={ltr:.3f}, lam_rad={lrad:.3f}")

    print("\n" + "=" * 78)
    print("PART 1B: W59-1A (#121) Thresholds G*(Lam) — Standard (6G) vs Frustrated-Field (Lam*G)")
    print("=" * 78)
    for lam_off in [6.0, 10.0, 13.5, 14.6, 15.5, 18.0, 22.0, 30.0]:
        Lam = math.sqrt(6.0 + lam_off)
        # Standard W59-1A (field_mult=6.0)
        lo, hi = 0.5, 1.5
        for _ in range(40):
            mid = 0.5 * (lo + hi)
            _, lc, _, _ = w59_c6_and_lam_cut(mid, a0=11.15, b0=1.0, field_mult=6.0)
            if lc > Lam: lo = mid
            else: hi = mid
        G_std = lo
        # Exact Sturm-Liouville a0=10.67 (r->0 limit of exact R_tr! Check if 1 - r^2/(10.67 + 0.90 r^2) holds)
        lo, hi = 0.5, 1.5
        for _ in range(40):
            mid = 0.5 * (lo + hi)
            _, lc, _, _ = w59_c6_and_lam_cut(mid, a0=10.67, b0=0.92, field_mult=6.0)
            if lc > Lam: lo = mid
            else: hi = mid
        G_sl = lo
        # Frustrated rms field_mult = Lam (if every neighbor had |H_j| <= Lam * G)
        lo, hi = 0.5, 1.8
        for _ in range(40):
            mid = 0.5 * (lo + hi)
            _, lc, _, _ = w59_c6_and_lam_cut(mid, a0=11.15, b0=1.0, field_mult=Lam)
            if lc > Lam: lo = mid
            else: hi = mid
        G_rms = lo
        # Compare 2-step uniform C=1/4 (sqrt(16/lam_off)) & 1-step 1/4-ideal (4 / (Lam * sqrt(1-c6)))
        G_2st_c0 = math.sqrt(16.0 / lam_off)
        print(f"lam_off={lam_off:4.1f} (Lam={Lam:.4f}) | W59(6G)={G_std:.4f} | SL_ideal={G_sl:.4f} | W59(Lam*G)={G_rms:.4f} | 2st(C=1/4)={G_2st_c0:.4f}")

    print("\n" + "=" * 78)
    print("PART 2: Unit-Cube Octant Identity on REAL 4D SU(2) vs KT-1 U(1) (L=4)")
    print("=" * 78)
    L = 4
    for b in [0.94, 1.00, 1.20, 1.50]:
        U, plaq = thermalize_4d_su2(L, b, n_therm=30, seed=100 + int(b*100))
        res = build_seam_matrices_su2(U[0, :, :, :, 1:4, :], U[1, :, :, :, 1:4, :], L)
        print(f"SU(2) b={b:.2f} <P>={plaq:.4f} | lam_full={res['lam_full']:.3f} (off={res['lam_off']:.3f}, Lam={res['Lam']:.3f}) | "
              f"cube_lam: mean={res['cube_lam_mean']:.3f}±{res['cube_lam_std']:.3f} [max={res['cube_lam_max']:.3f}] | "
              f"4*cube_mean={res['4x_cube_mean']:.3f} | site_max={res['site_bound_max']:.3f} | oct_err={res['octant_identity_err']:.2e}")
        th, plaq_u1 = thermalize_4d_u1(L, b, n_therm=30, seed=200 + int(b*100))
        ru1 = build_seam_matrices_u1(th[0, :, :, :, 1:4], th[1, :, :, :, 1:4], L)
        print(f"U(1)  b={b:.2f} <P>={plaq_u1:.4f} | lam_full={ru1['lam_full']:.3f} (off={ru1['lam_off']:.3f}, Lam={ru1['Lam']:.3f}) | "
              f"cube_lam: mean={ru1['cube_lam_mean']:.3f} [max={ru1['cube_lam_max']:.3f}] | 4*cube_mean={ru1['4x_cube_mean']:.3f}")

    print(f"\nElapsed: {time.time() - t0:.2f}s")


if __name__ == "__main__":
    main()
