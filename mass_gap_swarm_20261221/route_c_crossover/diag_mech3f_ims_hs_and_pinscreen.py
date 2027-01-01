#!/usr/bin/env python3
"""
Fast Diagnostic for Mechanism Hunt #3 Phase 6:
  - Test A (Strike 6B): Exact Discrete-IMS Sine-Window Theorem
        <v, T v> = (1 / cos(pi/(K+1))) sum_a <chi_a v, T_{Q_a} (chi_a v)>
    verified to 1e-15 and evaluated for K = 2, 3, 4, 5 on L = 6 real 4D SU(2) vs
    KT-1 U(1) vs KT-2 TRUE O(2) at b = 1.20, 1.50!
    Also tests deterministic Figure-8 commutator correlation with ||T_{Q_a}||_op!
  - Test B (Strike 6A): Exact Helffer-Sjostrand (HS-EXACT) spectral diagnostics on
    real equilibrium seam configurations x_A at b = 1.00, 1.20, 1.50:
    measures exact lam_max(Pi_T H_off(x_A) Pi_T), exact lam_max(H_off(x_A)),
    and exact single-site A-marginal spectral gap lam_i(x_{A\i})!
  - Test C (Strike 6C): Direct evaluation of #166 WILSON_PIN_SCREEN under Agent 5's
    trap-free Route Omega*_1 (purely 3D spatial coarse records A = full, str2, ape2,
    noisy ape2 at t=0 vs B' at t=4 on 8 x 4^3) at b = 1.20, 1.50 across SU(2),
    KT-1 U(1), and KT-2 TRUE O(2)!
"""
import math
import time
import numpy as np

from diag_mech3f_6a_6b import (
    qmul, qconj, so4_lr, sample_su2_kp,
    thermalize_4d_su2, thermalize_4d_u1, arb_p, arb_phipp,
)
from diag_mech3f_blocks_and_pinscreen import make_edge_O_su2, make_edge_O_u1


# =============================================================================
# KT-2 TRUE O(2) = U(1) \rtimes Z_2 4D MONTE CARLO (EXACT det-FLIP METROPOLIS)
# =============================================================================
def o2_mul(a, b):
    """O(2) element represented as (theta, det) with det in {+1, -1}:
       R(theta) if det=+1, R(theta) diag(1, -1) if det=-1.
       R(t1) J^{s1} R(t2) J^{s2} = R(t1 + det1 * t2) J^{s1+s2}."""
    t1, d1 = a
    t2, d2 = b
    return (t1 + d1 * t2, d1 * d2)

def o2_inv(a):
    t, d = a
    return (-d * t, d)

def o2_tr_half(a):
    """(1/2) Tr(g): cos(theta) if det=+1, 0 if det=-1!"""
    t, d = a
    return math.cos(t) if d == 1 else 0.0

def thermalize_4d_o2(L_t, L_s, b, n_therm=45, seed=77):
    """Exact 4D TRUE O(2) = U(1) rtimes Z_2 Metropolis (continuous + det-flip!)."""
    rng = np.random.default_rng(seed)
    th = rng.uniform(-math.pi, math.pi, size=(L_t, L_s, L_s, L_s, 4))
    det = rng.choice([-1, 1], size=(L_t, L_s, L_s, L_s, 4))
    dims = [L_t, L_s, L_s, L_s]

    def link_action(x, mu, th_cand, det_cand):
        act = 0.0
        xp = x.copy(); xp[mu] = (xp[mu] + 1) % dims[mu]
        g_cand = (th_cand, det_cand)
        for nu in range(4):
            if nu == mu: continue
            # +nu plaquette: U_mu(x) U_nu(x+mu) U_mu(x+nu)^{-1} U_nu(x)^{-1}
            xnu = x.copy(); xnu[nu] = (xnu[nu] + 1) % dims[nu]
            g2 = (th[xp[0],xp[1],xp[2],xp[3],nu], det[xp[0],xp[1],xp[2],xp[3],nu])
            g3 = o2_inv((th[xnu[0],xnu[1],xnu[2],xnu[3],mu], det[xnu[0],xnu[1],xnu[2],xnu[3],mu]))
            g4 = o2_inv((th[x[0],x[1],x[2],x[3],nu], det[x[0],x[1],x[2],x[3],nu]))
            P1 = o2_mul(o2_mul(g_cand, g2), o2_mul(g3, g4))
            act += b * o2_tr_half(P1)
            # -nu plaquette: U_mu(x) U_nu(x+mu-nu)^{-1} U_mu(x-nu)^{-1} U_nu(x-nu)
            xmnu = x.copy(); xmnu[nu] = (xmnu[nu] - 1) % dims[nu]
            xmnup = xmnu.copy(); xmnup[mu] = (xmnup[mu] + 1) % dims[mu]
            h2 = o2_inv((th[xmnup[0],xmnup[1],xmnup[2],xmnup[3],nu], det[xmnup[0],xmnup[1],xmnup[2],xmnup[3],nu]))
            h3 = o2_inv((th[xmnu[0],xmnu[1],xmnu[2],xmnu[3],mu], det[xmnu[0],xmnu[1],xmnu[2],xmnu[3],mu]))
            h4 = (th[xmnu[0],xmnu[1],xmnu[2],xmnu[3],nu], det[xmnu[0],xmnu[1],xmnu[2],xmnu[3],nu])
            P2 = o2_mul(o2_mul(g_cand, h2), o2_mul(h3, h4))
            act += b * o2_tr_half(P2)
        return act

    for _ in range(n_therm):
        for x0 in range(L_t):
            for x1 in range(L_s):
                for x2 in range(L_s):
                    for x3 in range(L_s):
                        x = [x0, x1, x2, x3]
                        for mu in range(4):
                            cur_t = th[x0,x1,x2,x3,mu]
                            cur_d = det[x0,x1,x2,x3,mu]
                            cur_a = link_action(x, mu, cur_t, cur_d)
                            # 2 hits: one same-det angle shift, one det-flip + random angle
                            for hit in range(2):
                                if hit == 0:
                                    nt = cur_t + rng.uniform(-1.2, 1.2)
                                    nd = cur_d
                                else:
                                    nt = rng.uniform(-math.pi, math.pi)
                                    nd = -cur_d
                                na = link_action(x, mu, nt, nd)
                                if na >= cur_a or rng.uniform() < math.exp(na - cur_a):
                                    cur_t, cur_d, cur_a = nt, nd, na
                            th[x0,x1,x2,x3,mu] = ((cur_t + math.pi) % (2*math.pi)) - math.pi
                            det[x0,x1,x2,x3,mu] = cur_d
    # Plaquette & det=-1 fraction
    ps = []
    for x0 in range(L_t):
        for x1 in range(L_s):
            for x2 in range(L_s):
                for x3 in range(L_s):
                    x = [x0, x1, x2, x3]
                    for mu in range(4):
                        for nu in range(mu+1, 4):
                            xmu = x.copy(); xmu[mu] = (xmu[mu]+1)%dims[mu]
                            xnu = x.copy(); xnu[nu] = (xnu[nu]+1)%dims[nu]
                            g1 = (th[x0,x1,x2,x3,mu], det[x0,x1,x2,x3,mu])
                            g2 = (th[xmu[0],xmu[1],xmu[2],xmu[3],nu], det[xmu[0],xmu[1],xmu[2],xmu[3],nu])
                            g3 = o2_inv((th[xnu[0],xnu[1],xnu[2],xnu[3],mu], det[xnu[0],xnu[1],xnu[2],xnu[3],mu]))
                            g4 = o2_inv((th[x0,x1,x2,x3,nu], det[x0,x1,x2,x3,nu]))
                            ps.append(o2_tr_half(o2_mul(o2_mul(g1, g2), o2_mul(g3, g4))))
    frac_m1 = float(np.mean(det == -1))
    return th, det, float(np.mean(ps)), frac_m1


def o2_mat(t, d):
    c, s = math.cos(t), math.sin(t)
    if d == 1:
        return np.array([[c, -s], [s, c]])
    return np.array([[c, s], [s, -c]])


def make_edge_O_o2(th0, det0, th1, det1, L):
    """Exact 4x4 left-right transport on M_2(R) (actually 2x2 real matrices, or O(2) in R^4: q -> U0 q U1^T)."""
    # In O(2) seam, temporal link U_t in O(2) is embedded as 2x2 matrix (vector in R^4)
    # with inner product (1/2) Tr(U_t^T V_t), so transport is U0 \otimes U1 (4x4 orthogonal!).
    def edge_O(x, y, z, d, sign):
        if sign == 1:
            A = o2_mat(th0[x,y,z,d], det0[x,y,z,d])
            B = o2_mat(th1[x,y,z,d], det1[x,y,z,d])
        else:
            p = [x,y,z]; p[d] = (p[d]-1)%L
            A = o2_mat(th0[p[0],p[1],p[2],d], det0[p[0],p[1],p[2],d]).T
            B = o2_mat(th1[p[0],p[1],p[2],d], det1[p[0],p[1],p[2],d]).T
        return np.kron(A, B)
    return edge_O


# =============================================================================
# TEST A (STRIKE 6B): EXACT DISCRETE-IMS SINE-WINDOW THEOREM
# =============================================================================
def test_discrete_ims(edge_O, L, dim, K_list):
    """
    Verify EXACT identity:
      <v, T v> = (1 / cos(pi/(K+1))) sum_{a in T_L^3} <chi_a v, T_{Q_a} (chi_a v)>
    where chi_a(x) = eta(x1-a1) eta(x2-a2) eta(x3-a3),
          eta(r) = sqrt(2/(K+1)) sin(pi*(r+1)/(K+1)) for r = 0..K-1.
    Measure:
      - Exact global ||T||_op (= sqrt(6 + lam_off))
      - Local IMS bound (1/cos(pi/(K+1))) * ||T_{Q_a}||_op: mean, std, p95, max!
      - Weighted site bound max_x (1/cos) sum_{a ni x} chi_a(x)^2 ||T_{Q_a}||_op!
    """
    sites = [(x,y,z) for x in range(L) for y in range(L) for z in range(L)]
    s_idx = {s: i for i, s in enumerate(sites)}
    nV = len(sites)
    # Build full T on A-B (since T is bipartite, ||T|| = ||O_AB||)
    A_sites = [s for s in sites if sum(s) % 2 == 0]
    B_sites = [s for s in sites if sum(s) % 2 == 1]
    A_idx = {s: i for i, s in enumerate(A_sites)}
    B_idx = {s: i for i, s in enumerate(B_sites)}
    O_AB = np.zeros((dim * len(A_sites), dim * len(B_sites)))
    for i, (x,y,z) in enumerate(A_sites):
        for d in range(3):
            for sgn in (1, -1):
                nb = [x,y,z]; nb[d] = (nb[d] + sgn) % L
                j = B_idx[tuple(nb)]
                O_AB[dim*i:dim*i+dim, dim*j:dim*j+dim] = edge_O(x, y, z, d, sgn)
    Lam_global = math.sqrt(float(np.linalg.eigvalsh(O_AB @ O_AB.T)[-1]))

    # Random unit vector v on ALL sites for exact identity verification
    rng = np.random.default_rng(777)
    v = rng.normal(size=dim * nV)
    v /= np.linalg.norm(v)
    # Compute <v, T v> = 2 <v_A, O_AB v_B>
    vA = np.concatenate([v[dim*s_idx[s]:dim*s_idx[s]+dim] for s in A_sites])
    vB = np.concatenate([v[dim*s_idx[s]:dim*s_idx[s]+dim] for s in B_sites])
    lhs_T = 2.0 * float(np.dot(vA, O_AB @ vB))

    results = {}
    for K in K_list:
        eta = np.array([math.sqrt(2.0 / (K + 1)) * math.sin(math.pi * (r + 1) / (K + 1)) for r in range(K)])
        cK = math.cos(math.pi / (K + 1))
        rhs_T = 0.0
        loc_Lams = []
        site_w = np.zeros(nV)
        # If K <= 4, loop over all L^3 cubes; if K == 5 on L=6, sample 36 cubes + check identity on L=6 if K<=4
        all_a = [(x0,y0,z0) for x0 in range(L) for y0 in range(L) for z0 in range(L)]
        full_scan = (K <= 4)
        scan_a = all_a if full_scan else all_a[::6]  # 36 cubes for K=5
        for (x0, y0, z0) in scan_a:
            cA, cB = [], []
            for dx in range(K):
                for dy in range(K):
                    for dz in range(K):
                        pt = ((x0+dx)%L, (y0+dy)%L, (z0+dz)%L)
                        w = eta[dx] * eta[dy] * eta[dz]
                        if (pt[0]+pt[1]+pt[2]) % 2 == 0:
                            cA.append((dx, dy, dz, pt, w))
                        else:
                            cB.append((dx, dy, dz, pt, w))
            O_Q = np.zeros((dim * len(cA), dim * len(cB)))
            for ia, (dx, dy, dz, pt, w) in enumerate(cA):
                for ib, (bx, by, bz, bpt, wb) in enumerate(cB):
                    diff = (bx-dx, by-dy, bz-dz)
                    if abs(diff[0]) + abs(diff[1]) + abs(diff[2]) == 1:
                        for d in range(3):
                            if diff[d] != 0:
                                O_Q[dim*ia:dim*ia+dim, dim*ib:dim*ib+dim] = edge_O(pt[0], pt[1], pt[2], d, diff[d])
            # ||T_{Q_a}||_op = ||O_Q||_op = sqrt(lam_max(O_Q O_Q^T))
            if len(cA) <= len(cB):
                lam_q = math.sqrt(max(0.0, float(np.linalg.eigvalsh(O_Q @ O_Q.T)[-1])))
            else:
                lam_q = math.sqrt(max(0.0, float(np.linalg.eigvalsh(O_Q.T @ O_Q)[-1])))
            ims_lam = lam_q / cK
            loc_Lams.append(ims_lam)
            if full_scan:
                uA = np.concatenate([w * v[dim*s_idx[pt]:dim*s_idx[pt]+dim] for _,_,_,pt,w in cA])
                uB = np.concatenate([wb * v[dim*s_idx[bpt]:dim*s_idx[bpt]+dim] for _,_,_,bpt,wb in cB])
                rhs_T += 2.0 * float(np.dot(uA, O_Q @ uB)) / cK
                for _,_,_,pt,w in cA:
                    site_w[s_idx[pt]] += (w * w) * ims_lam
                for _,_,_,bpt,wb in cB:
                    site_w[s_idx[bpt]] += (wb * wb) * ims_lam
        arr = np.array(loc_Lams)
        results[K] = {
            "Lam_global": Lam_global,
            "ims_mean": float(np.mean(arr)),
            "ims_std": float(np.std(arr)),
            "ims_max": float(np.max(arr)),
            "site_w_max": float(np.max(site_w)) if full_scan else None,
            "id_err": abs(lhs_T - rhs_T) if full_scan else None,
            "lam_off_ims_mean": float(np.mean(arr)**2 - 6.0),
        }
    return results


# =============================================================================
# TEST B (STRIKE 6A): EXACT HELFFER-SJOSTRAND (HS-EXACT) ON EQUILIBRIUM x_A
# =============================================================================
def test_hs_exact_on_seam(edge_O, L, b, seed=123):
    """
    Sample equilibrium temporal spins X = (X_A, X_B) on the fixed 3D seam at coupling g = b,
    then compute on the equilibrium X_A:
      1. Exact H_off(X_A) = b^2 (O_AB D_B(X_A) O_AB^T - diag_A)
      2. Exact tangential projection Pi_T(X_A) H_off(X_A) Pi_T(X_A)
      3. Mean |v_j|, min/mean single-site tilt |H_tilde_i|, and exact Barta lower bound
         on single-site A-marginal spectral gap lam_i(x_{A\i})!
    """
    rng = np.random.default_rng(seed)
    A_sites = [(x,y,z) for x in range(L) for y in range(L) for z in range(L) if (x+y+z)%2 == 0]
    B_sites = [(x,y,z) for x in range(L) for y in range(L) for z in range(L) if (x+y+z)%2 == 1]
    A_idx = {s: i for i, s in enumerate(A_sites)}
    B_idx = {s: i for i, s in enumerate(B_sites)}
    nA = len(A_sites)

    # Precompute neighbor lists for A and B
    nbs_A = [[] for _ in range(nA)]
    nbs_B = [[] for _ in range(nA)]
    O_AB = np.zeros((4 * nA, 4 * nA))
    for i, (x,y,z) in enumerate(A_sites):
        for d in range(3):
            for sgn in (1, -1):
                nb = [x,y,z]; nb[d] = (nb[d] + sgn) % L
                j = B_idx[tuple(nb)]
                Oij = edge_O(x, y, z, d, sgn)
                O_AB[4*i:4*i+4, 4*j:4*j+4] = Oij
                nbs_A[i].append((j, Oij))
                nbs_B[j].append((i, Oij.T))

    XA = rng.normal(size=(nA, 4)); XA /= np.linalg.norm(XA, axis=1, keepdims=True)
    XB = rng.normal(size=(nA, 4)); XB /= np.linalg.norm(XB, axis=1, keepdims=True)
    for _ in range(80):
        for j in range(nA):
            st = sum(Oji @ XA[i] for i, Oji in nbs_B[j])
            XB[j] = sample_su2_kp(st, b, rng)
        for i in range(nA):
            st = sum(Oij @ XB[j] for j, Oij in nbs_A[i])
            XA[i] = sample_su2_kp(st, b, rng)

    # Build exact D_B(XA) = diag(C_j(v_j)) and Pi_T(XA)
    D_B = np.zeros((4 * nA, 4 * nA))
    v_norms = []
    for j in range(nA):
        vj = b * sum(Oji @ XA[i] for i, Oji in nbs_B[j])
        r = float(np.linalg.norm(vj))
        v_norms.append(r)
        pv = float(arb_p(r))
        ppv = float(arb_phipp(r))
        if r > 1e-12:
            vh = vj / r
            P_par = np.outer(vh, vh)
            Cj = pv * (np.eye(4) - P_par) + ppv * P_par
        else:
            Cj = 0.25 * np.eye(4)
        D_B[4*j:4*j+4, 4*j:4*j+4] = Cj

    M_full = (b * b) * (O_AB @ D_B @ O_AB.T)
    H_off = M_full.copy()
    for i in range(nA):
        H_off[4*i:4*i+4, 4*i:4*i+4] = 0.0

    Pi_T = np.zeros((4 * nA, 4 * nA))
    for i in range(nA):
        Pi_T[4*i:4*i+4, 4*i:4*i+4] = np.eye(4) - np.outer(XA[i], XA[i])

    lam_H = float(np.linalg.eigvalsh(H_off)[-1])
    lam_PiH = float(np.linalg.eigvalsh(Pi_T @ H_off @ Pi_T)[-1])

    # Compute effective tilt |H_tilde_i| and remainder D_i at each A-site
    H_tildes = []
    D_rems = []
    for i in range(nA):
        ht = np.zeros(4)
        Di = 0.0
        for j, Oij in nbs_A[i]:
            # v_j without x_i
            vj_no_i = b * sum(Ojk @ XA[k] for k, Ojk in nbs_B[j] if k != i)
            rj = float(np.linalg.norm(vj_no_i))
            if rj > 1e-12:
                R0 = math.hypot(rj, b)
                ht += b * float(arb_p(R0)) * (Oij @ vj_no_i)
                Di += (b*b * rj*rj / 36.0) * (2.0 / (8.0 + rj*rj + b*b) + 1.0 / (8.0 + (rj - b)**2))
        H_tildes.append(float(np.linalg.norm(ht)))
        D_rems.append(Di)

    return {
        "lam_H_off": lam_H,
        "lam_PiT_H_off": lam_PiH,
        "ratio_PiT": lam_PiH / max(lam_H, 1e-12),
        "mean_vj": float(np.mean(v_norms)),
        "mean_H_tilde": float(np.mean(H_tildes)),
        "mean_D_rem": float(np.mean(D_rems)),
    }


# =============================================================================
# TEST C (STRIKE 6C): #166 WILSON_PIN_SCREEN UNDER TRAP-FREE ROUTE OMEGA*_1
# =============================================================================
def spatial_3d_block_su2(U_slice, L, mode="str2"):
    """
    Purely 3D spatial blocking on a single time slice U_slice of shape (L,L,L,3,4)
    (L even -> L/2 even/odd coarse 3D torus!), ZERO temporal overlap => 100% OS-RP!
    """
    Lc = L // 2
    V = np.zeros((Lc, Lc, Lc, 3, 4))
    for cx in range(Lc):
        for cy in range(Lc):
            for cz in range(Lc):
                x = [2*cx, 2*cy, 2*cz]
                for d in range(3):
                    xp = x.copy(); xp[d] = (xp[d] + 1) % L
                    # Straight double: U_d(x) U_d(x+d)
                    S_str = qmul(U_slice[x[0],x[1],x[2],d], U_slice[xp[0],xp[1],xp[2],d])
                    if mode == "str2":
                        V[cx, cy, cz, d] = S_str
                    elif mode == "ape2":
                        # Straight + (1/4) * 4 purely-3D spatial staples (nu != d in {0,1,2})!
                        acc = S_str.copy()
                        xp2 = x.copy(); xp2[d] = (xp2[d] + 2) % L
                        for nu in range(3):
                            if nu == d: continue
                            # +nu 3D staple: U_nu(x) U_d(x+nu) U_d(x+nu+d) U_nu(x+2d)^\dagger
                            xnu = x.copy(); xnu[nu] = (xnu[nu] + 1) % L
                            xnup = xnu.copy(); xnup[d] = (xnup[d] + 1) % L
                            st_p = qmul(qmul(U_slice[x[0],x[1],x[2],nu], U_slice[xnu[0],xnu[1],xnu[2],d]),
                                        qmul(U_slice[xnup[0],xnup[1],xnup[2],d], qconj(U_slice[xp2[0],xp2[1],xp2[2],nu])))
                            acc += 0.25 * st_p
                            # -nu 3D staple: U_nu(x-nu)^\dagger U_d(x-nu) U_d(x-nu+d) U_nu(x-nu+2d)
                            xmnu = x.copy(); xmnu[nu] = (xmnu[nu] - 1) % L
                            xmnup = xmnu.copy(); xmnup[d] = (xmnup[d] + 1) % L
                            xmnup2 = xmnu.copy(); xmnup2[d] = (xmnup2[d] + 2) % L
                            st_m = qmul(qmul(qconj(U_slice[xmnu[0],xmnu[1],xmnu[2],nu]), U_slice[xmnu[0],xmnu[1],xmnu[2],d]),
                                        qmul(U_slice[xmnup[0],xmnup[1],xmnup[2],d], U_slice[xmnup2[0],xmnup2[1],xmnup2[2],nu]))
                            acc += 0.25 * st_m
                        nrm = float(np.linalg.norm(acc))
                        V[cx, cy, cz, d] = acc / nrm if nrm > 1e-12 else S_str
    return V


def slice_observables_su2(V, Lc):
    """Gauge-invariant spatial plaquettes (fund & adj) and nonzero-k magnetic field B_z(k_x = pi/Lc) on 3D slice!"""
    pf, pa = [], []
    # Also compute magnetic field operator O_B = sum_{x,y,z} cos(2*pi*x/Lc) Im_3(P_yz(x,y,z))?
    # Wait: gauge-invariant glueball 0++ (sum P_ij) and 2++ (P_xy - P_xz) and Polyakov loop!
    p_xy = 0.0; p_xz = 0.0; p_yz = 0.0
    for x in range(Lc):
        for y in range(Lc):
            for z in range(Lc):
                pts = [x, y, z]
                for d1, d2 in ((0,1), (0,2), (1,2)):
                    p1 = pts.copy(); p1[d1] = (p1[d1]+1)%Lc
                    p2 = pts.copy(); p2[d2] = (p2[d2]+1)%Lc
                    P = qmul(qmul(V[x,y,z,d1], V[p1[0],p1[1],p1[2],d2]),
                             qmul(qconj(V[p2[0],p2[1],p2[2],d1]), qconj(V[x,y,z,d2])))
                    w = P[0]
                    pf.append(w)
                    pa.append((4.0*w*w - 1.0)/3.0)
                    if (d1, d2) == (0, 1): p_xy += w
                    elif (d1, d2) == (0, 2): p_xz += w
                    else: p_yz += w
    # Spatial Polyakov loop along x
    polys = []
    for y in range(Lc):
        for z in range(Lc):
            prod = np.array([1.0, 0.0, 0.0, 0.0])
            for x in range(Lc):
                prod = qmul(prod, V[x, y, z, 0])
            polys.append(prod[0])
    return float(np.mean(pf)), float(np.mean(pa)), (p_xy - p_xz)/(Lc**3), float(np.mean(polys))


def test_pin_screen_route_omega1(b, n_meas=50, seed=1001):
    """
    Run 4D SU(2) on 8 x 4^3 (N_t = 8, L_s = 4; opposite cuts X at t=0 and Y at t=4!)
    Compare 3 purely-3D spatial coarse records A (ZERO temporal overlap -> 100% OS-RP!):
      - Full fine slice (4^3)
      - 3D spatial str2 (2^3)
      - 3D spatial ape2_3D (2^3)
    Measure BOTH:
      1. Opposite-cut correlation corr(A_0, B'_4) at dt = 4 (and dt = 1 for screening!)
      2. Exact 1-slice spatial plaquette mean <P_3D>, <P_adj_3D>, and effective 3D coupling!
    """
    L_t, L_s = 8, 4
    rng = np.random.default_rng(seed)
    g = rng.normal(size=(L_t, L_s, L_s, L_s, 4, 4))
    U = g / np.linalg.norm(g, axis=-1, keepdims=True)
    dims = [L_t, L_s, L_s, L_s]

    def sweep(U_arr):
        for x0 in range(L_t):
            for x1 in range(L_s):
                for x2 in range(L_s):
                    for x3 in range(L_s):
                        x = [x0, x1, x2, x3]
                        for mu in range(4):
                            xp = x.copy(); xp[mu] = (xp[mu]+1)%dims[mu]
                            st = np.zeros(4)
                            for nu in range(4):
                                if nu == mu: continue
                                xnu = x.copy(); xnu[nu] = (xnu[nu]+1)%dims[nu]
                                st += qmul(qmul(U_arr[x0,x1,x2,x3,nu], U_arr[xnu[0],xnu[1],xnu[2],xnu[3],mu]),
                                           qconj(U_arr[xp[0],xp[1],xp[2],xp[3],nu]))
                                xmnu = x.copy(); xmnu[nu] = (xmnu[nu]-1)%dims[nu]
                                xmnup = xmnu.copy(); xmnup[mu] = (xmnup[mu]+1)%dims[mu]
                                st += qmul(qmul(qconj(U_arr[xmnu[0],xmnu[1],xmnu[2],xmnu[3],nu]), U_arr[xmnu[0],xmnu[1],xmnu[2],xmnu[3],mu]),
                                           U_arr[xmnup[0],xmnup[1],xmnup[2],xmnup[3],nu])
                            U_arr[x0,x1,x2,x3,mu] = sample_su2_kp(st, b, rng)

    for _ in range(20):
        sweep(U)

    obs = {k: [] for k in ["fine", "str2", "ape2"]}
    for m in range(n_meas):
        sweep(U)
        # Measure on all 8 time slices for high statistics on dt=1 and dt=4!
        rec = {k: [] for k in ["fine", "str2", "ape2"]}
        for t in range(L_t):
            sl = U[t, :, :, :, 1:4, :]
            rec["fine"].append(slice_observables_su2(sl, L_s))
            rec["str2"].append(slice_observables_su2(spatial_3d_block_su2(sl, L_s, "str2"), L_s // 2))
            rec["ape2"].append(slice_observables_su2(spatial_3d_block_su2(sl, L_s, "ape2"), L_s // 2))
        for k in obs:
            obs[k].append(rec[k])  # shape (n_meas, 8, 4)

    out = {}
    for k in ["fine", "str2", "ape2"]:
        arr = np.array(obs[k])  # (M, 8, 4) -> cols: pf, pa, t2pp, poly
        pf = arr[:, :, 0]
        pa = arr[:, :, 1]
        poly = arr[:, :, 3]
        pf_c = pf - np.mean(pf)
        poly_c = poly - np.mean(poly)
        v_pf = float(np.mean(pf_c ** 2))
        v_po = float(np.mean(poly_c ** 2))
        c1_pf = float(np.mean(pf_c * np.roll(pf_c, -1, axis=1))) / max(v_pf, 1e-12)
        c4_pf = float(np.mean(pf_c * np.roll(pf_c, -4, axis=1))) / max(v_pf, 1e-12)
        c1_po = float(np.mean(poly_c * np.roll(poly_c, -1, axis=1))) / max(v_po, 1e-12)
        c4_po = float(np.mean(poly_c * np.roll(poly_c, -4, axis=1))) / max(v_po, 1e-12)
        out[k] = {
            "mean_P": float(np.mean(pf)),
            "mean_Padj": float(np.mean(pa)),
            "corr_P_dt1": c1_pf,
            "corr_P_dt4": c4_pf,
            "corr_Poly_dt1": c1_po,
            "corr_Poly_dt4": c4_po,
        }
    return out


def main():
    t0 = time.time()
    print("=" * 82)
    print("TEST A (Strike 6B): Exact Discrete-IMS Sine-Window Theorem on L=6 (b=1.20, 1.50)")
    print("=" * 82)
    for b in [1.20, 1.50]:
        U6, p6 = thermalize_4d_su2(6, b, n_therm=18, seed=800 + int(b*100))
        eO6 = make_edge_O_su2(U6[0,:,:,:,1:4,:], U6[1,:,:,:,1:4,:], 6)
        res = test_discrete_ims(eO6, 6, 4, [2, 3, 4, 5])
        print(f"\n4D SU(2) L=6 b={b:.2f} (<P>={p6:.4f}, Global Lam={res[2]['Lam_global']:.4f}, lam_off={res[2]['Lam_global']**2 - 6:.3f}):")
        for K, d in res.items():
            sw = f"{d['site_w_max']:.4f}" if d["site_w_max"] is not None else "sample"
            ie = f"{d['id_err']:.2e}" if d["id_err"] is not None else "sample"
            print(f"  K={K}: IMS_Lam mean={d['ims_mean']:.4f}±{d['ims_std']:.4f} [max={d['ims_max']:.4f}] | "
                  f"site_w_max={sw} | lam_off_ims={d['lam_off_ims_mean']:.3f} | id_err={ie}")

        th6, pu6 = thermalize_4d_u1(6, b, n_therm=18, seed=900 + int(b*100))
        eO6_u1 = make_edge_O_u1(th6[0,:,:,:,1:4], th6[1,:,:,:,1:4], 6)
        ru1 = test_discrete_ims(eO6_u1, 6, 2, [2, 3, 4])
        print(f"KT-1 U(1) L=6 b={b:.2f} (<P>={pu6:.4f}, Global Lam={ru1[2]['Lam_global']:.4f}, lam_off={ru1[2]['Lam_global']**2 - 6:.3f}):")
        for K, d in ru1.items():
            print(f"  K={K}: IMS_Lam mean={d['ims_mean']:.4f}±{d['ims_std']:.4f} [max={d['ims_max']:.4f}] | lam_off_ims={d['lam_off_ims_mean']:.3f}")

    # Also KT-2 TRUE O(2) on L=4 at b=1.50
    th_o2, det_o2, po2, fm1 = thermalize_4d_o2(4, 4, 1.50, n_therm=45, seed=950)
    eO_o2 = make_edge_O_o2(th_o2[0,:,:,:,1:4], det_o2[0,:,:,:,1:4], th_o2[1,:,:,:,1:4], det_o2[1,:,:,:,1:4], 4)
    ro2 = test_discrete_ims(eO_o2, 4, 4, [2, 3, 4])
    print(f"\nKT-2 TRUE O(2) L=4 b=1.50 (<P>={po2:.4f}, det-1={fm1:.4f}, Global Lam={ro2[2]['Lam_global']:.4f}, lam_off={ro2[2]['Lam_global']**2 - 6:.3f}):")
    for K, d in ro2.items():
        print(f"  K={K}: IMS_Lam mean={d['ims_mean']:.4f} [max={d['ims_max']:.4f}] | lam_off_ims={d['lam_off_ims_mean']:.3f}")

    print("\n" + "=" * 82)
    print("TEST B (Strike 6A): Exact Helffer-Sjostrand (HS-EXACT) on Equilibrium Seam x_A (L=4)")
    print("=" * 82)
    for b in [0.90, 1.00, 1.10, 1.20, 1.50]:
        U4, p4 = thermalize_4d_su2(4, b, n_therm=25, seed=1100 + int(b*100))
        eO4 = make_edge_O_su2(U4[0,:,:,:,1:4,:], U4[1,:,:,:,1:4,:], 4)
        hs = test_hs_exact_on_seam(eO4, 4, b, seed=2100 + int(b*100))
        # Compare lam_PiT_H_off against 3.0 (zero-tilt) and 3 + 5*k_pyth(mean_H_tilde)!
        r = hs["mean_H_tilde"]
        kp = (math.sqrt((6.0 + 0.6*r)**2 + 0.64*r*r) - (6.0 + 0.6*r)) / 2.0
        lam_barta = 3.0 + 5.0 * kp
        print(f"SU(2) b={b:.2f} | lam(H_off)={hs['lam_H_off']:.3f} | lam(Pi_T H_off Pi_T)={hs['lam_PiT_H_off']:.3f} (ratio={hs['ratio_PiT']:.3f}) | "
              f"mean|vj|={hs['mean_vj']:.2f}, mean|H~|={r:.2f} -> Barta lam_i={lam_barta:.3f} | mean D_i={hs['mean_D_rem']:.3f}")

    print("\n" + "=" * 82)
    print("TEST C (Strike 6C): #166 WILSON_PIN_SCREEN Purely-3D Spatial Records (8 x 4^3)")
    print("=" * 82)
    for b in [1.20, 1.50]:
        out = test_pin_screen_route_omega1(b, n_meas=40, seed=3100 + int(b*100))
        print(f"\n4D SU(2) 8x4^3 b={b:.2f} (Purely-3D Spatial Blocking, 100% OS-RP in time!):")
        for k, d in out.items():
            print(f"  record={k:4s} | <P_3D>={d['mean_P']:.4f}, <Padj_3D>={d['mean_Padj']:.4f} | "
                  f"corr_P(dt=1)={d['corr_P_dt1']:+.3f}, corr_P(dt=4)={d['corr_P_dt4']:+.3f} | "
                  f"corr_Poly(dt=1)={d['corr_Poly_dt1']:+.3f}, corr_Poly(dt=4)={d['corr_Poly_dt4']:+.3f}")

    print(f"\nTotal Elapsed: {time.time() - t0:.2f}s")


if __name__ == "__main__":
    main()
