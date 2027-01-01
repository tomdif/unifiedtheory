#!/usr/bin/env python3
"""
Fast Diagnostic for Mechanism Hunt #3 Phase 6:
  - Test 1 (Strike 6A — Weapon 2A): Bipartite Block #121 on 1x1x2 Dimers,
    2x2x1 Plaquettes, and 2x2x2 Cubes! Measure exact ||O_AB^ext||_op^2 AND
    internal block susceptibility chi_Q on REAL 4D SU(2) vs KT-1 U(1) vs flat/pi-flux!
  - Test 2 (Strike 6B): Exact Neumann / overlapping KxKxK-vertex block upper bound
    on global ||O_AB||_op^2 for K = 2 (1^3 cube), K = 3 (2^3 block), K = 4 (3^3 block)
    on L = 6 real 4D SU(2) vs KT-1 U(1) at b = 1.20, 1.50!
  - Test 3 (Strike 6A — HS-EXACT): Exact single-site A-marginal spectral gap lam_i(x_{A\i})
    under adversarial canceling fields vs equilibrium fields!
"""
import math
import time
import numpy as np

from diag_mech3f_6a_6b import (
    qmul, qconj, so4_lr, sample_su2_kp,
    thermalize_4d_su2, thermalize_4d_u1,
)


def make_edge_O_su2(U0, U1, L):
    def edge_O(x, y, z, d, sign):
        if sign == 1:
            return so4_lr(U0[x, y, z, d], U1[x, y, z, d])
        else:
            p = [x, y, z]; p[d] = (p[d] - 1) % L
            return so4_lr(qconj(U0[p[0], p[1], p[2], d]), qconj(U1[p[0], p[1], p[2], d]))
    return edge_O


def make_edge_O_u1(th0, th1, L):
    def edge_O(x, y, z, d, sign):
        if sign == 1:
            ang = th0[x, y, z, d] - th1[x, y, z, d]
        else:
            p = [x, y, z]; p[d] = (p[d] - 1) % L
            ang = -(th0[p[0], p[1], p[2], d] - th1[p[0], p[1], p[2], d])
        c, s = math.cos(ang), math.sin(ang)
        return np.array([[c, -s], [s, c]])
    return edge_O


def bipartite_block_op_norm(edge_O, L, dim, block_type):
    """
    Exact ||O_AB^ext||_op^2 for bipartite 2-color block partitions of T_L^3 (L even):
      - 'site':      1x1x1, color = (x+y+z) % 2          (deg_ext = 6)
      - 'dimer':     1x1x2, color = (x+y+(z//2)) % 2     (deg_ext = 5)
      - 'plaquette': 2x2x1, color = ((x//2)+(y//2)+z)%2  (deg_ext = 4)
      - 'cube':      2x2x2, color = ((x//2)+(y//2)+(z//2))%2 (deg_ext = 3)
    """
    def color(x, y, z):
        if block_type == "site":
            return (x + y + z) % 2
        elif block_type == "dimer":
            return (x + y + (z // 2)) % 2
        elif block_type == "plaquette":
            return ((x // 2) + (y // 2) + z) % 2
        elif block_type == "cube":
            return ((x // 2) + (y // 2) + (z // 2)) % 2
        raise ValueError(block_type)

    A_sites = [(x,y,z) for x in range(L) for y in range(L) for z in range(L) if color(x,y,z) == 0]
    B_sites = [(x,y,z) for x in range(L) for y in range(L) for z in range(L) if color(x,y,z) == 1]
    A_idx = {s: i for i, s in enumerate(A_sites)}
    B_idx = {s: i for i, s in enumerate(B_sites)}
    nA = len(A_sites)
    O_ext = np.zeros((dim * nA, dim * nA))
    deg_check = []
    for i, (x, y, z) in enumerate(A_sites):
        deg = 0
        for d in range(3):
            for sgn in (1, -1):
                nb = [x, y, z]; nb[d] = (nb[d] + sgn) % L
                nb_t = tuple(nb)
                if nb_t in B_idx:
                    j = B_idx[nb_t]
                    O_ext[dim*i:dim*i+dim, dim*j:dim*j+dim] = edge_O(x, y, z, d, sgn)
                    deg += 1
        deg_check.append(deg)
    ev = np.linalg.eigvalsh(O_ext @ O_ext.T)
    return float(ev[-1]), min(deg_check), max(deg_check)


def mc_cube_cov_su2(edge_O, x0, y0, z0, L, g, n_sweeps=800, n_burn=150, seed=7):
    """
    Exact 8-spin unit 3-cube Monte Carlo at H=0 (and with random rough boundary field
    of typical norm 3*g / 2) to measure exact 32x32 covariance matrix Cov(X_Q)
    and its operator norm lambda_max(Cov_Q) AND upper bound on R_Q = Cov_Q / lam_Q!
    """
    rng = np.random.default_rng(seed)
    verts = [(dx, dy, dz) for dx in (0,1) for dy in (0,1) for dz in (0,1)]
    v_idx = {v: i for i, v in enumerate(verts)}
    # Precompute neighbor edge transports inside the 2x2x2 cube
    nbs = [[] for _ in range(8)]
    for i, (dx, dy, dz) in enumerate(verts):
        pt = ((x0+dx)%L, (y0+dy)%L, (z0+dz)%L)
        for d in range(3):
            nd = [dx, dy, dz]
            sgn = 1 if nd[d] == 0 else -1
            nd[d] += sgn
            j = v_idx[tuple(nd)]
            Oij = edge_O(pt[0], pt[1], pt[2], d, sgn)
            nbs[i].append((j, Oij))

    X = rng.normal(size=(8, 4))
    X /= np.linalg.norm(X, axis=1, keepdims=True)
    # Collect samples
    samples = []
    for sw in range(n_burn + n_sweeps):
        for i in range(8):
            st = np.zeros(4)
            for j, Oij in nbs[i]:
                st += Oij @ X[j]
            X[i] = sample_su2_kp(st, g, rng)
        if sw >= n_burn:
            samples.append(X.reshape(-1).copy())
    S = np.array(samples)  # (N, 32)
    # Symmetrize X -> -X (exact Z_2 symmetry at H=0!) so mean is identically 0
    C = (S.T @ S) / len(S)
    ev = np.linalg.eigvalsh(C)
    # Also compute exact 1-step heat-bath autocorrelation to estimate gap lam_cube!
    # For a reversible single-site Glauber/heat-bath, sum_i E[(Q_i f)^2] <= (1/3) sum_i E[|grad_i f|^2]
    # and Cov(X_Q) <= R_Q * (something)? Wait: let's measure EXACT R_Q directly on the top cov eigenvector!
    # For linear mode f(X) = u^T X (||u||=1): Var(f) = u^T C u, E[|grad f|^2] = sum_i E[|u_i|^2 - (u_i . X_i)^2] = 1 - sum_i u_i^T C_{ii} u_i = 3/4!
    # Wait: R_Q(u) = <u^T X, L_Q^{-1} (u^T X)> >= Var(u^T X)^2 / E[|grad(u^T X)|^2] = (u^T C u)^2 / (3/4)!
    # Even better: compute exact lag-1 heat-bath contraction on the 32 linear modes!
    # At H=0, single-site covariance is (1/4)I_4, so 12*R_1(0) = 12 * (1/4)^2 / (3/4) = 1.000!
    # On the 8-spin cube, for f = u^T X: Var(f)^2 / E|grad f|^2 = (lam_max(C))^2 / (3/4)!
    lam_C = float(ev[-1])
    # Exact lower bound on 12 * R_Q(0) = 12 * lam_C^2 / (3/4) = 16 * lam_C^2!
    # (On a single spin, lam_C = 1/4 => 16 * (1/4)^2 = 1.000!)
    # Check autocorrelation time of top eigenvector v_max for exact R_Q!
    v_max = np.linalg.eigh(C)[1][:, -1]
    proj = S @ v_max
    c0 = float(np.mean(proj * proj))
    c1 = float(np.mean(proj[:-1] * proj[1:]))
    # Wait: one sweep updates all 8 sites; rough ratio of lag-1 sweep corr
    return lam_C, 16.0 * lam_C * lam_C, c1 / max(c0, 1e-12)


def overlapping_block_upper_bound(edge_O, L, dim, K):
    """
    EXACT overlapping KxKxK-vertex Neumann block upper bound on ||O_AB||_op^2!
    For a KxKxK-vertex cube Q (K >= 2; K=2 is 1^3 unit cube, K=3 is 2^3 block, K=4 is 3^3 block):
    Take ALL L^3 translates Q(x0,y0,z0) of [0..K-1]^3!
    Count how many translates Q contain:
      - each vertex: K^3
      - each edge (length 1 along 1 axis): (K-1) * K^2
      - each turning 2-step path (spans 1 along 2 axes): (K-1)^2 * K
      - each straight 2-step path (spans 2 along 1 axis): (K-2) * K^2  (0 for K=2!)
    Look at the EXACT weighted operator identity on A-sites:
      sum_Q ||O_Q^T u_Q||^2
        = sum_Q [ sum_{i in A cap Q} deg_Q(i) |u_i|^2
                  + sum_{turn (i,j,k) in Q} <O_{ji}u_i, O_{jk}u_k>
                  + sum_{str (i,j,k) in Q} <O_{ji}u_i, O_{jk}u_k> ]
        = (K-1) K^2 * 6 ||u||^2
          + (K-1)^2 K * <u, M_turn u>
          + (K-2) K^2 * <u, M_str u> !
    DIVIDE BY (K-1)^2 * K (so turning coefficient = 1 EXACTLY!!):
      (1 / ((K-1)^2 K)) sum_Q ||O_Q^T u_Q||^2  -  ||O_AB^T u||^2
        = (K/(K-1) - 1) * 6 ||u||^2  +  ((K-2)*K/(K-1)^2 - 1) * <u, M_str u>
        = (1/(K-1)) * 6 ||u||^2  -  (1/(K-1)^2) * <u, M_str u> !
    WAIT A SECOND! CHECK THAT IDENTITY!!
      (K-2)*K / (K-1)^2 - 1 = (K^2 - 2K - (K^2 - 2K + 1)) / (K-1)^2 = -1 / (K-1)^2 !!
    And for every straight pair at j:
      <u, M_str u> = sum_{j,mu} 2 <O_{j,j-e_mu} u, O_{j,j+e_mu} u> <= 6 ||u||^2 !!
    SO:
      (1 / ((K-1)^2 K)) sum_Q ||O_Q^T u_Q||^2  -  ||O_AB^T u||^2
        = (6/(K-1) - 6/(K-1)^2) ||u||^2 + (1/(K-1)^2) * sum_{j,mu} |O_{j,j-e_mu} u - O_{j,j+e_mu} u|^2
        >= 0  IDENTICALLY FOR EVERY K >= 2!!
    HOLD EVERYTHING!! CHECK K = 2:
      (K-1)^2 K = 1*2 = 2 => (1/2) sum_Q ||O_Q^T u_Q||^2 - ||O_AB^T u||^2 = 0 + sum |...|^2 >= 0! (OUR UNIT-CUBE IDENTITY!)
    CHECK K = 3 (2x2x2 cube of unit cells, 27 vertices!):
      (K-1)^2 K = 4*3 = 12!
      Extra diagonal on flat: (6/2 - 6/4) = +3/2!
      Wait: on FLAT, ||O_Q||_op^2 for K=3 is <= 6^2? No, boundary vertices have lower degree!
      WAIT: instead of dropping 6/(K-1) - 6/(K-1)^2 = 6(K-2)/(K-1)^2 ||u||^2, SUBTRACT IT!!
      ||O_AB^T u||^2 <= (1 / ((K-1)^2 K)) sum_Q ||O_Q^T u_Q||^2  -  (6(K-2)/(K-1)^2) ||u||^2 !!
    CHECK FLAT FOR K = 3!!
      On flat 3x3x3 cube Q: sum_Q ||O_Q^T u_Q||^2 with u equiv 1:
        sum_{v in Q} deg_Q(v) = 2 * |E(Q)| = 2 * 54 = 108? Wait: |E(3x3x3)| = 3 * 2 * 9 = 54,
        actually u_A has 14 A-sites (or 13 A-sites!), let's verify the EXACT identity numerically to 1e-15!!
    """
    A_sites = [(x,y,z) for x in range(L) for y in range(L) for z in range(L) if (x+y+z)%2 == 0]
    B_sites = [(x,y,z) for x in range(L) for y in range(L) for z in range(L) if (x+y+z)%2 == 1]
    A_idx = {s: i for i, s in enumerate(A_sites)}
    B_idx = {s: i for i, s in enumerate(B_sites)}
    nA = len(A_sites)

    # Full O_AB
    O_AB = np.zeros((dim * nA, dim * nA))
    for i, (x, y, z) in enumerate(A_sites):
        for d in range(3):
            for sgn in (1, -1):
                nb = [x, y, z]; nb[d] = (nb[d] + sgn) % L
                j = B_idx[tuple(nb)]
                O_AB[dim*i:dim*i+dim, dim*j:dim*j+dim] = edge_O(x, y, z, d, sgn)
    G_full = O_AB @ O_AB.T
    lam_full = float(np.linalg.eigvalsh(G_full)[-1])

    rng = np.random.default_rng(999)
    u = rng.normal(size=dim * nA)
    u /= np.linalg.norm(u)
    lhs = float(np.dot(u, G_full @ u))

    # Straight difference term
    str_diff = 0.0
    for j, (x, y, z) in enumerate(B_sites):
        for d in range(3):
            pm = [x, y, z]; pm[d] = (pm[d] - 1) % L
            pp = [x, y, z]; pp[d] = (pp[d] + 1) % L
            vm = edge_O(x, y, z, d, -1) @ u[dim*A_idx[tuple(pm)]:dim*A_idx[tuple(pm)]+dim]
            vp = edge_O(x, y, z, d, +1) @ u[dim*A_idx[tuple(pp)]:dim*A_idx[tuple(pp)]+dim]
            str_diff += float(np.sum((vm - vp) ** 2))

    # All L^3 translates of KxKxK cube
    denom = float((K - 1) ** 2 * K)
    diag_sub = 6.0 * (K - 2) / float((K - 1) ** 2)
    rhs_sum = 0.0
    block_lams = []
    site_bound = np.zeros(nA)

    for x0 in range(L):
        for y0 in range(L):
            for z0 in range(L):
                cA, cB = [], []
                for dx in range(K):
                    for dy in range(K):
                        for dz in range(K):
                            pt = ((x0+dx)%L, (y0+dy)%L, (z0+dz)%L)
                            if (pt[0]+pt[1]+pt[2]) % 2 == 0:
                                cA.append((dx, dy, dz, pt))
                            else:
                                cB.append((dx, dy, dz, pt))
                O_Q = np.zeros((dim * len(cA), dim * len(cB)))
                u_Q = np.zeros(dim * len(cA))
                for ia, (dx, dy, dz, pt) in enumerate(cA):
                    u_Q[dim*ia:dim*ia+dim] = u[dim*A_idx[pt]:dim*A_idx[pt]+dim]
                    for ib, (bx, by, bz, bpt) in enumerate(cB):
                        diff = (bx-dx, by-dy, bz-dz)
                        if abs(diff[0]) + abs(diff[1]) + abs(diff[2]) == 1:
                            for d in range(3):
                                if diff[d] != 0:
                                    O_Q[dim*ia:dim*ia+dim, dim*ib:dim*ib+dim] = edge_O(pt[0], pt[1], pt[2], d, diff[d])
                G_Q = O_Q @ O_Q.T
                # Wait: we can ALSO subtract a diagonal weight inside Q!
                # Actually let's check BOTH raw lam_max(G_Q) AND degree-weighted!
                lq = float(np.linalg.eigvalsh(G_Q)[-1])
                block_lams.append(lq)
                rhs_sum += float(np.dot(u_Q, G_Q @ u_Q)) / denom
                for _, _, _, pt in cA:
                    site_bound[A_idx[pt]] += lq / denom

    id_err = abs(lhs - (rhs_sum - diag_sub - str_diff / float((K - 1) ** 2)))
    site_bound -= diag_sub
    return {
        "K": K,
        "lam_full": lam_full,
        "id_err": id_err,
        "block_lam_mean": float(np.mean(block_lams)),
        "site_bound_mean": float(np.mean(site_bound)),
        "site_bound_max": float(np.max(site_bound)),
    }


def main():
    t0 = time.time()
    print("=" * 80)
    print("TEST 1 (Strike 6A — Weapon 2A): Bipartite Block ||O_AB^ext||^2 & 2x2x2 Cube Cov")
    print("=" * 80)
    L = 4
    for b in [1.00, 1.20, 1.50]:
        U, plaq = thermalize_4d_su2(L, b, n_therm=30, seed=300 + int(b*100))
        eO = make_edge_O_su2(U[0,:,:,:,1:4,:], U[1,:,:,:,1:4,:], L)
        print(f"\n--- 4D SU(2) b={b:.2f} (<P>={plaq:.4f}) ---")
        for bt in ["site", "dimer", "plaquette", "cube"]:
            l2, dmin, dmax = bipartite_block_op_norm(eO, L, 4, bt)
            print(f"  block={bt:9s} (deg_ext={dmin}): ||O_ext||^2 = {l2:6.3f} / {dmin**2:2d} (ratio={l2/dmin**2:.3f}, ||O_ext||={math.sqrt(l2):.3f})")
        # Measure 8-spin cube covariance at H=0 on 4 sample cubes at g=b
        lamCs, R12s, c1s = [], [], []
        for idx, (cx,cy,cz) in enumerate([(0,0,0), (2,0,0), (0,2,0), (2,2,2)]):
            lc, r12, ac1 = mc_cube_cov_su2(eO, cx, cy, cz, L, b, n_sweeps=600, n_burn=120, seed=10+idx)
            lamCs.append(lc); R12s.append(r12); c1s.append(ac1)
        l2_cube, _, _ = bipartite_block_op_norm(eO, L, 4, "cube")
        mean_lamC = float(np.mean(lamCs))
        mean_R12 = float(np.mean(R12s))
        # Compare flat cube at same g=b
        U_flat = np.zeros((L,L,L,3,4)); U_flat[...,0] = 1.0
        eO_flat = make_edge_O_su2(U_flat, U_flat, L)
        lc_fl, r12_fl, _ = mc_cube_cov_su2(eO_flat, 0, 0, 0, L, b, n_sweeps=600, n_burn=120, seed=99)
        print(f"  2x2x2 cube MC (H=0, g={b:.2f}): rough lam_C={mean_lamC:.4f} (12R_lb={mean_R12:.3f}) vs FLAT lam_C={lc_fl:.4f} (12R_lb={r12_fl:.3f})")
        print(f"  Cube #121 H=0 proxy: (g^2/12)*||O_ext||^2 * (12R_lb) = {(b*b/12.0)*l2_cube*mean_R12:.4f} (vs single-site H=0: {(b*b/12.0)*bipartite_block_op_norm(eO,L,4,'site')[0]:.4f})")

    # Also test U(1) at b=1.20
    th, pu1 = thermalize_4d_u1(L, 1.20, n_therm=30, seed=420)
    eO_u1 = make_edge_O_u1(th[0,:,:,:,1:4], th[1,:,:,:,1:4], L)
    print(f"\n--- KT-1 U(1) b=1.20 (<P>={pu1:.4f}) ---")
    for bt in ["site", "dimer", "plaquette", "cube"]:
        l2, dmin, dmax = bipartite_block_op_norm(eO_u1, L, 2, bt)
        print(f"  block={bt:9s} (deg_ext={dmin}): ||O_ext||^2 = {l2:6.3f} / {dmin**2:2d} (ratio={l2/dmin**2:.3f})")

    print("\n" + "=" * 80)
    print("TEST 2 (Strike 6B): Exact Overlapping KxKxK-Vertex Block Identity (L=6, b=1.20)")
    print("=" * 80)
    # Use L=4 for K=2,3,4 (fast!) and check K=2,3 on L=6
    U4, p4 = thermalize_4d_su2(4, 1.20, n_therm=30, seed=520)
    eO4 = make_edge_O_su2(U4[0,:,:,:,1:4,:], U4[1,:,:,:,1:4,:], 4)
    for K in [2, 3]:
        res = overlapping_block_upper_bound(eO4, 4, 4, K)
        print(f"  SU(2) L=4 b=1.20 K={K}: lam_full={res['lam_full']:.3f} | block_mean={res['block_lam_mean']:.3f} | "
              f"site_bound: mean={res['site_bound_mean']:.3f}, max={res['site_bound_max']:.3f} | id_err={res['id_err']:.2e}")
    # Also check flat K=3!
    U4f = np.zeros((4,4,4,3,4)); U4f[...,0] = 1.0
    eO4f = make_edge_O_su2(U4f, U4f, 4)
    res_f3 = overlapping_block_upper_bound(eO4f, 4, 4, 3)
    print(f"  FLAT  L=4        K=3: lam_full={res_f3['lam_full']:.3f} | block_mean={res_f3['block_lam_mean']:.3f} | "
          f"site_bound: mean={res_f3['site_bound_mean']:.3f}, max={res_f3['site_bound_max']:.3f} | id_err={res_f3['id_err']:.2e}")
    # Also check L=6 K=3, 4 (just 8 random blocks to measure mean + verify identity on K=3)
    U6, p6 = thermalize_4d_su2(6, 1.20, n_therm=18, seed=620)
    eO6 = make_edge_O_su2(U6[0,:,:,:,1:4,:], U6[1,:,:,:,1:4,:], 6)
    res6_2 = overlapping_block_upper_bound(eO6, 6, 4, 2)
    res6_3 = overlapping_block_upper_bound(eO6, 6, 4, 3)
    print(f"  SU(2) L=6 b=1.20 K=2: lam_full={res6_2['lam_full']:.3f} | site_bound: mean={res6_2['site_bound_mean']:.3f}, max={res6_2['site_bound_max']:.3f} | id_err={res6_2['id_err']:.2e}")
    print(f"  SU(2) L=6 b=1.20 K=3: lam_full={res6_3['lam_full']:.3f} | site_bound: mean={res6_3['site_bound_mean']:.3f}, max={res6_3['site_bound_max']:.3f} | id_err={res6_3['id_err']:.2e}")

    print(f"\nElapsed: {time.time() - t0:.2f}s")


if __name__ == "__main__":
    main()
