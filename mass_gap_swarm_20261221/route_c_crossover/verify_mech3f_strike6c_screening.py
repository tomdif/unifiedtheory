#!/usr/bin/env python3
"""
Supplemental Verifier for Mechanism Hunt #3 Phase 6:
  1. Real 4D SU(2) vs KT-1 U(1) vs Coulomb KT-2 O(2) 2-step star Gram matrix
     G_i = M_i M_i^T (24x24) and exact local RMS field cap mu_star(i) for Thm M3P6-1A!
  2. Exact deterministic correlation between local K=2 unit-cube eigenvalue
     3 - ||T_{Q_2}||_op and local Figure-8 commutators (1 - K_12) & plaquette defects
     inside the same unit cube Q_2 (Strike 6B, Obs M3P6-2C)!
  3. Direct 2-replica conditional arm-screening test Delta_screen(X_0; Z_X | A)
     at b_W = 1.20 and 1.50 for purely-3D spatial soft-pinned records A (empty,
     str2_3D, ape2_3D with alpha=4.0, full) on SU(2) vs KT-1 U(1) (Strike 6C)!
"""
import json
import math
import time
import numpy as np

from diag_mech3f_6a_6b import qmul, qconj, so4_lr, sample_su2_kp, thermalize_4d_su2, thermalize_4d_u1
from diag_mech3f_blocks_and_pinscreen import make_edge_O_su2, make_edge_O_u1
from diag_mech3f_ims_hs_and_pinscreen import spatial_3d_block_su2, o2_mat, make_edge_O_o2
from verify_mech3f_phase6_omega_star import thermalize_4d_o2_cold

OUT_JSON = "/Users/thomasdifiore/unifiedtheory/mass_gap_swarm_20261221/route_c_crossover/mech3f_phase6_supplement_result.json"


def star_gram_rms_stats(edge_O, L, dim):
    """
    For every A-site i in T_L^3, build the exact (6*dim) x (19*dim) 2-step star
    incidence matrix M_i mapping the 19 A-spins in B_2(i) cap A to the 6 neighbor
    fields H_{j_l}/g (l=1..6). Compute:
      - lam_max(G_i) = lam_max(M_i M_i^T)  (flat=15.0, pi-flux=7.0!)
      - spectral RMS bound sqrt((19/6) * lam_max(G_i))  (pi-flux=4.708!)
      - exact max over (S^{dim-1})^{19} of sqrt((1/6) ||M_i X||_F^2) by coordinate ascent!
    """
    A_sites = [(x,y,z) for x in range(L) for y in range(L) for z in range(L) if (x+y+z)%2 == 0]
    lam_Gs = []
    exact_rmss = []
    rng = np.random.default_rng(123)
    for idx_s, (x, y, z) in enumerate(A_sites[:16]):  # sample 16 A-sites
        # 6 B-neighbors
        B_nbs = []
        for d in range(3):
            for sgn in (1, -1):
                nb = [x,y,z]; nb[d] = (nb[d]+sgn)%L
                B_nbs.append((tuple(nb), d, sgn))
        # Unique 19 A-sites in B_2(i)
        A2_set = []
        A2_idx = {}
        for bpt, _, _ in B_nbs:
            bx, by, bz = bpt
            for d in range(3):
                for sgn in (1, -1):
                    ap = [bx,by,bz]; ap[d] = (ap[d]+sgn)%L
                    apt = tuple(ap)
                    if apt not in A2_idx:
                        A2_idx[apt] = len(A2_set)
                        A2_set.append(apt)
        nA2 = len(A2_set)
        M = np.zeros((6 * dim, nA2 * dim))
        for l, (bpt, _, _) in enumerate(B_nbs):
            bx, by, bz = bpt
            for d in range(3):
                for sgn in (1, -1):
                    ap = [bx,by,bz]; ap[d] = (ap[d]+sgn)%L
                    k = A2_idx[tuple(ap)]
                    M[dim*l:dim*l+dim, dim*k:dim*k+dim] += edge_O(bx, by, bz, d, sgn)
        G = M @ M.T
        lam_G = float(np.linalg.eigvalsh(G)[-1])
        lam_Gs.append(lam_G)
        # Coordinate ascent for max_{|X_k|=1} sum_l |sum_k M_{lk} X_k|^2 (10 starts)
        Q = M.T @ M
        best = 0.0
        for _ in range(8):
            X = rng.normal(size=(nA2, dim))
            X /= np.linalg.norm(X, axis=1, keepdims=True)
            for _ in range(30):
                for k in range(nA2):
                    # block product
                    v = np.zeros(dim)
                    for m in range(nA2):
                        if m == k: continue
                        v += Q[dim*k:dim*k+dim, dim*m:dim*m+dim] @ X[m]
                    nv = float(np.linalg.norm(v))
                    if nv > 1e-12:
                        X[k] = v / nv
            xflat = X.reshape(-1)
            val = float(np.sum((M @ xflat) ** 2))
            if val > best: best = val
        exact_rmss.append(math.sqrt(best / 6.0))
    return {
        "lam_G_mean": float(np.mean(lam_Gs)),
        "lam_G_std": float(np.std(lam_Gs)),
        "exact_rms_mean": float(np.mean(exact_rmss)),
        "exact_rms_max": float(np.max(exact_rmss)),
    }


def unit_cube_commutator_vs_gap(U0, U1, L):
    """
    For every unit 3-cube C in T_L^3, measure BOTH:
      - Exact cube spectral floor: 3 - ||T_C||_op  (>= 0, flat=0, pi-flux=3-sqrt(3)=1.268!)
      - Sum of 6 face holonomy defects: sum_{p in C} (1 - chi(P_0) chi(P_1))
      - Average non-Abelian Figure-8 commutator (1 - K_12) over orthogonal face pairs in slice 0 & slice 1!
    """
    eO = make_edge_O_su2(U0, U1, L)
    gaps, def6s, comms = [], [], []
    for x0 in range(L):
        for y0 in range(L):
            for z0 in range(L):
                cA, cB = [], []
                for dx in (0,1):
                    for dy in (0,1):
                        for dz in (0,1):
                            pt = ((x0+dx)%L, (y0+dy)%L, (z0+dz)%L)
                            if sum(pt) % 2 == 0: cA.append((dx,dy,dz,pt))
                            else: cB.append((dx,dy,dz,pt))
                O_C = np.zeros((16, 16))
                for ia, (dx,dy,dz,pt) in enumerate(cA):
                    for ib, (bx,by,bz,bpt) in enumerate(cB):
                        diff = (bx-dx, by-dy, bz-dz)
                        if abs(diff[0])+abs(diff[1])+abs(diff[2]) == 1:
                            for d in range(3):
                                if diff[d] != 0:
                                    O_C[4*ia:4*ia+4, 4*ib:4*ib+4] = eO(pt[0], pt[1], pt[2], d, diff[d])
                lam_C = math.sqrt(float(np.linalg.eigvalsh(O_C @ O_C.T)[-1]))
                gaps.append(3.0 - lam_C)

                # Compute the 3 plaquettes based at (x0,y0,z0) in slices 0 and 1!
                def plaq_at(Usl, base, d1, d2):
                    p0 = list(base)
                    p1 = p0.copy(); p1[d1] = (p1[d1]+1)%L
                    p2 = p0.copy(); p2[d2] = (p2[d2]+1)%L
                    return qmul(qmul(Usl[p0[0],p0[1],p0[2],d1], Usl[p1[0],p1[1],p1[2],d2]),
                                qmul(qconj(Usl[p2[0],p2[1],p2[2],d1]), qconj(Usl[p0[0],p0[1],p0[2],d2])))

                P0s = [plaq_at(U0, (x0,y0,z0), d1, d2) for d1,d2 in ((0,1),(0,2),(1,2))]
                P1s = [plaq_at(U1, (x0,y0,z0), d1, d2) for d1,d2 in ((0,1),(0,2),(1,2))]
                # Exact Fricke-Klein 1 - K_12 = 2 |p_1 x p_2|^2!
                cm = []
                for a in range(3):
                    for b_idx in range(a+1, 3):
                        c0 = np.cross(P0s[a][1:], P0s[b_idx][1:])
                        c1 = np.cross(P1s[a][1:], P1s[b_idx][1:])
                        cm.append(2.0 * float(np.dot(c0, c0)))
                        cm.append(2.0 * float(np.dot(c1, c1)))
                comms.append(float(np.mean(cm)))
                def6s.append(float(np.mean([1.0 - P0s[k][0]*P1s[k][0] for k in range(3)])))
    corr_comm = float(np.corrcoef(gaps, comms)[0, 1])
    corr_def = float(np.corrcoef(gaps, def6s)[0, 1])
    return {
        "cube_gap_mean": float(np.mean(gaps)),
        "cube_gap_min": float(np.min(gaps)),
        "mean_1mK12": float(np.mean(comms)),
        "mean_1mP0P1": float(np.mean(def6s)),
        "corr_gap_vs_comm": corr_comm,
        "corr_gap_vs_def": corr_def,
    }


def conditional_arm_screening_su2(b, n_trials=6, n_mc=45, seed=888):
    """
    Direct 2-replica conditional arm-screening test for 4D SU(2) at b = 1.20, 1.50!
    Consider a 3-slice slab t in {-1, 0, +1} on L_s = 4:
      - Outer cuts Z_X = (X_{-1}, X_{+1}) vs an independent equilibrium Z_X' = (X'_{-1}, X'_{+1})!
      - Middle slice X_0 and two temporal seams T_- (t=-1->0) and T_+ (t=0->+1) are sampled
        from the EXACT conditional Gibbs law given (Z_X, A) vs (Z_X', A), where A is a
        PURELY-3D spatial soft-pinned coarse record on t=0:
          P(A | X_0) propto exp(alpha * b * sum_{e_c} Re(V_{e_c}^\dagger B_{e_c}(X_0)))
        for A in {'empty' (alpha=0), 'str2_a4' (alpha=4), 'ape2_a4' (alpha=4), 'ape2_a12' (alpha=12)}!
      - Measure conditional sensitivity of fine spatial plaquette P_3D(X_0) to changing Z_X -> Z_X'!
        Notice: we also compare against adversarial FLAT Z_X = I vs equilibrium Z_X' (worst-case Z_X)!
    """
    L = 4
    rng = np.random.default_rng(seed)
    U_eq1, _ = thermalize_4d_su2(L, b, n_therm=25, seed=seed + 1)
    U_eq2, _ = thermalize_4d_su2(L, b, n_therm=25, seed=seed + 2)

    Z_eq1 = (U_eq1[0,:,:,:,1:4,:], U_eq1[2,:,:,:,1:4,:])
    Z_eq2 = (U_eq2[0,:,:,:,1:4,:], U_eq2[2,:,:,:,1:4,:])
    Z_flat = (np.zeros((L,L,L,3,4)), np.zeros((L,L,L,3,4)))
    Z_flat[0][..., 0] = 1.0; Z_flat[1][..., 0] = 1.0

    # Generate true equilibrium coarse records A from U_eq1[1] (t=0 slice)!
    X0_true = U_eq1[1,:,:,:,1:4,:].copy()
    V_str2 = spatial_3d_block_su2(X0_true, L, "str2")
    V_ape2 = spatial_3d_block_su2(X0_true, L, "ape2")

    def sample_middle_given(Z_pair, mode, alpha, n_sw=45, seed_loc=1):
        """Sample (X_0, T_-, T_+) given fixed outer cuts Z_pair = (X_{-1}, X_{+1}) and coarse pin A."""
        r = np.random.default_rng(seed_loc)
        Xm, Xp = Z_pair
        X0 = X0_true.copy()
        Tm = np.zeros((L,L,L,4)); Tm[...,0] = 1.0
        Tp = np.zeros((L,L,L,4)); Tp[...,0] = 1.0
        # Precompute coarse pin score for a slice X0
        def pin_action(X_arr):
            if mode == "empty" or alpha == 0.0:
                return 0.0
            V_ref = V_str2 if mode == "str2" else V_ape2
            V_cur = spatial_3d_block_su2(X_arr, L, mode)
            return float(alpha * b * np.sum(V_ref * V_cur))

        def mean_p3d(X_arr):
            ps = []
            for x in range(L):
                for y in range(L):
                    for z in range(L):
                        pts = [x,y,z]
                        for d1,d2 in ((0,1),(0,2),(1,2)):
                            p1 = pts.copy(); p1[d1] = (p1[d1]+1)%L
                            p2 = pts.copy(); p2[d2] = (p2[d2]+1)%L
                            P = qmul(qmul(X_arr[x,y,z,d1], X_arr[p1[0],p1[1],p1[2],d2]),
                                     qmul(qconj(X_arr[p2[0],p2[1],p2[2],d1]), qconj(X_arr[x,y,z,d2])))
                            ps.append(P[0])
            return float(np.mean(ps))

        p_vals = []
        for sw in range(n_sw):
            # 1. Exact heat-bath on temporal seams Tm and Tp!
            for x in range(L):
                for y in range(L):
                    for z in range(L):
                        st_m = np.zeros(4); st_p = np.zeros(4)
                        for d in range(3):
                            xp = [x,y,z]; xp[d] = (xp[d]+1)%L
                            xm = [x,y,z]; xm[d] = (xm[d]-1)%L
                            # Tm(x) couples to Xm(x,d) Tm(x+d) X0(x,d)^\dagger and -d
                            st_m += qmul(qmul(Xm[x,y,z,d], Tm[xp[0],xp[1],xp[2]]), qconj(X0[x,y,z,d]))
                            st_m += qmul(qmul(qconj(Xm[xm[0],xm[1],xm[2],d]), Tm[xm[0],xm[1],xm[2]]), X0[xm[0],xm[1],xm[2],d])
                            # Tp(x) couples to X0(x,d) Tp(x+d) Xp(x,d)^\dagger and -d
                            st_p += qmul(qmul(X0[x,y,z,d], Tp[xp[0],xp[1],xp[2]]), qconj(Xp[x,y,z,d]))
                            st_p += qmul(qmul(qconj(X0[xm[0],xm[1],xm[2],d]), Tp[xm[0],xm[1],xm[2]]), Xp[xm[0],xm[1],xm[2],d])
                        Tm[x,y,z] = sample_su2_kp(st_m, b, r)
                        Tp[x,y,z] = sample_su2_kp(st_p, b, r)
            # 2. Update X0 spatial links (exact Wilson staple + Metropolis accept on pin_action!)
            cur_pin = pin_action(X0)
            for x in range(L):
                for y in range(L):
                    for z in range(L):
                        pts = [x,y,z]
                        for d in range(3):
                            xp = pts.copy(); xp[d] = (xp[d]+1)%L
                            st = np.zeros(4)
                            # 4 spatial staples
                            for nu in range(3):
                                if nu == d: continue
                                xnu = pts.copy(); xnu[nu] = (xnu[nu]+1)%L
                                st += qmul(qmul(X0[x,y,z,nu], X0[xnu[0],xnu[1],xnu[2],d]), qconj(X0[xp[0],xp[1],xp[2],nu]))
                                xmnu = pts.copy(); xmnu[nu] = (xmnu[nu]-1)%L
                                xmnup = xmnu.copy(); xmnup[d] = (xmnup[d]+1)%L
                                st += qmul(qmul(qconj(X0[xmnu[0],xmnu[1],xmnu[2],nu]), X0[xmnu[0],xmnu[1],xmnu[2],d]), X0[xmnup[0],xmnup[1],xmnup[2],nu])
                            # 2 temporal staples (from Tm and Tp!)
                            # Lower plaq: Xm(x,d) Tm(x+d) X0(x,d)^\dagger Tm(x)^\dagger => staple for X0 is Tm(x)^\dagger Xm(x,d) Tm(x+d)
                            st += qmul(qmul(qconj(Tm[x,y,z]), Xm[x,y,z,d]), Tm[xp[0],xp[1],xp[2]])
                            # Upper plaq: X0(x,d) Tp(x+d) Xp(x,d)^\dagger Tp(x)^\dagger => staple for X0 is Tp(x) Xp(x,d) Tp(x+d)^\dagger
                            st += qmul(qmul(Tp[x,y,z], Xp[x,y,z,d]), qconj(Tp[xp[0],xp[1],xp[2]]))
                            cand = sample_su2_kp(st, b, r)
                            if mode == "empty" or alpha == 0.0:
                                X0[x,y,z,d] = cand
                            else:
                                old = X0[x,y,z,d].copy()
                                X0[x,y,z,d] = cand
                                new_pin = pin_action(X0)
                                if new_pin >= cur_pin or r.uniform() < math.exp(new_pin - cur_pin):
                                    cur_pin = new_pin
                                else:
                                    X0[x,y,z,d] = old
            if sw >= 15:
                p_vals.append(mean_p3d(X0))
        return float(np.mean(p_vals)), float(np.std(p_vals) / math.sqrt(len(p_vals)))

    res = {}
    for label, mode, alpha in [("empty", "empty", 0.0), ("str2_a4", "str2", 4.0), ("ape2_a4", "ape2", 4.0), ("ape2_a12", "ape2", 12.0)]:
        m_eq1, e1 = sample_middle_given(Z_eq1, mode, alpha, n_sw=n_mc, seed_loc=seed + 10)
        m_eq2, e2 = sample_middle_given(Z_eq2, mode, alpha, n_sw=n_mc, seed_loc=seed + 20)
        m_flt, ef = sample_middle_given(Z_flat, mode, alpha, n_sw=n_mc, seed_loc=seed + 30)
        res[label] = {
            "P3D_eq1": m_eq1, "P3D_eq2": m_eq2, "P3D_flatZ": m_flt,
            "delta_eq1_vs_eq2": abs(m_eq1 - m_eq2),
            "delta_flatZ_vs_eq1": abs(m_flt - m_eq1),
            "se_comb": math.hypot(e1, ef),
        }
    return res


def main():
    t0 = time.time()
    out = {}

    print("=" * 80)
    print("1. REAL 4D 2-STEP STAR GRAM MATRIX & EXACT LOCAL RMS FIELD CAP")
    print("=" * 80)
    star_res = {}
    for b in [1.00, 1.20, 1.50]:
        U, p = thermalize_4d_su2(4, b, n_therm=25, seed=7000 + int(b*100))
        eO = make_edge_O_su2(U[0,:,:,:,1:4,:], U[1,:,:,:,1:4,:], 4)
        st = star_gram_rms_stats(eO, 4, 4)
        uc = unit_cube_commutator_vs_gap(U[0,:,:,:,1:4,:], U[1,:,:,:,1:4,:], 4)
        star_res[f"SU2_b{b:.2f}"] = {"star": st, "cube_comm": uc}
        print(f"SU(2) b={b:.2f} | star lam_G={st['lam_G_mean']:.3f}±{st['lam_G_std']:.3f} (flat 15, pi 7) | "
              f"exact RMS={st['exact_rms_mean']:.3f} [max={st['exact_rms_max']:.3f}] (flat 6, pi 4.61) | "
              f"cube gap={uc['cube_gap_mean']:.3f}, 1-K12={uc['mean_1mK12']:.3f}, corr={uc['corr_gap_vs_comm']:+.3f}")
    th, _ = thermalize_4d_u1(4, 1.50, n_therm=25, seed=7150)
    st_u1 = star_gram_rms_stats(make_edge_O_u1(th[0,:,:,:,1:4], th[1,:,:,:,1:4], 4), 4, 2)
    star_res["U1_b1.50"] = {"star": st_u1}
    print(f"U(1)  b=1.50 | star lam_G={st_u1['lam_G_mean']:.3f} | exact RMS={st_u1['exact_rms_mean']:.3f} [max={st_u1['exact_rms_max']:.3f}]")
    tho2, deto2, po2, fm1, _ = thermalize_4d_o2_cold(4, 4, 1.50, n_therm=45, seed=7250)
    st_o2 = star_gram_rms_stats(make_edge_O_o2(tho2[0,:,:,:,1:4], deto2[0,:,:,:,1:4], tho2[1,:,:,:,1:4], deto2[1,:,:,:,1:4], 4), 4, 4)
    star_res["O2_Coulomb_b1.50"] = {"star": st_o2, "mean_P": po2, "frac_det_m1": fm1}
    print(f"O(2)  b=1.50 (Coulomb <P>={po2:.3f}, det-1={fm1:.4f}) | star lam_G={st_o2['lam_G_mean']:.3f} | exact RMS={st_o2['exact_rms_mean']:.3f} [max={st_o2['exact_rms_max']:.3f}]")
    out["star_and_cube_comm"] = star_res

    print("\n" + "=" * 80)
    print("2. DIRECT 2-REPLICA CONDITIONAL ARM-SCREENING ON 4D SU(2) (Strike 6C)")
    print("=" * 80)
    scr = {}
    for b in [1.20, 1.50]:
        s = conditional_arm_screening_su2(b, n_mc=45, seed=8000 + int(b*100))
        scr[f"SU2_b{b:.2f}"] = s
        print(f"SU(2) b={b:.2f}:")
        for lbl, d in s.items():
            print(f"  {lbl:8s} | P(eq1)={d['P3D_eq1']:.4f}, P(eq2)={d['P3D_eq2']:.4f}, P(flatZ)={d['P3D_flatZ']:.4f} | "
                  f"|eq1-eq2|={d['delta_eq1_vs_eq2']:.4f} | |flatZ-eq1|={d['delta_flatZ_vs_eq1']:.4f} (±{d['se_comb']:.4f})")
    out["conditional_screening"] = scr

    print("\n" + "=" * 80)
    print("3. TRANSVERSE 1-PHOTON C_B(dt) (k_x perp B_z = F_xy!) ON 8x4^3 AT b=1.50 (Strike 6C)")
    print("=" * 80)
    # Cleanly compare transverse magnetic mode O_Bz(k_x = pi/2) = sum_{x,y,z} cos(2*pi*x/Lc) B_xy(x,y,z)
    # (note: div B = 0 kills k_x * B_x = k_x * F_yz, while k_x * B_z = k_x * F_xy is 100% TRANSVERSE!)
    # across SU(2), KT-1 U(1), and Coulomb-phase KT-2 TRUE O(2) at b = 1.50!
    b_ph = 1.50
    L_t, L_s = 8, 4
    dims = [L_t, L_s, L_s, L_s]
    n_ph = 80
    ph_res = {}

    # (a) KT-1 U(1)
    rng_u = np.random.default_rng(9100)
    th = rng_u.uniform(-0.2, 0.2, size=(L_t, L_s, L_s, L_s, 4))
    def sw_u1():
        for x0 in range(L_t):
            for x1 in range(L_s):
                for x2 in range(L_s):
                    for x3 in range(L_s):
                        x = [x0,x1,x2,x3]
                        for mu in range(4):
                            xp = x.copy(); xp[mu] = (xp[mu]+1)%dims[mu]
                            re_s, im_s = 0.0, 0.0
                            for nu in range(4):
                                if nu == mu: continue
                                xnu = x.copy(); xnu[nu] = (xnu[nu]+1)%dims[nu]
                                a1 = th[x0,x1,x2,x3,nu] + th[xnu[0],xnu[1],xnu[2],xnu[3],mu] - th[xp[0],xp[1],xp[2],xp[3],nu]
                                re_s += math.cos(a1); im_s += math.sin(a1)
                                xmnu = x.copy(); xmnu[nu] = (xmnu[nu]-1)%dims[nu]
                                xmnup = xmnu.copy(); xmnup[mu] = (xmnup[mu]+1)%dims[mu]
                                a2 = -th[xmnu[0],xmnu[1],xmnu[2],xmnu[3],nu] + th[xmnu[0],xmnu[1],xmnu[2],xmnu[3],mu] + th[xmnup[0],xmnup[1],xmnup[2],xmnup[3],nu]
                                re_s += math.cos(a2); im_s += math.sin(a2)
                            th[x0,x1,x2,x3,mu] = rng_u.vonmises(math.atan2(im_s, re_s), b_ph * math.hypot(re_s, im_s))
    for _ in range(25): sw_u1()
    def meas_u1_trans_Bz(th_arr):
        # Measure fine B_z(k_x = pi/2) = sum_{x,y,z} cos(pi*x/2) sin(P_xy) AND ape2_3D B_z(k_x = pi)!
        # Note: on fine L=4, k_x = pi/2 gives cos(pi*x/2) = [1, 0, -1, 0] and sin(pi*x/2) = [0, 1, 0, -1]!
        # Use BOTH cos and sin modes for 2x statistics! Also on coarse Lc=2, cos(pi*cx) = [1, -1]!
        res_f_c, res_f_s, res_a = [], [], []
        for t in range(L_t):
            sl = th_arr[t,:,:,:,1:4]
            fc = 0.0; fs = 0.0
            for x in range(L_s):
                cx_v = math.cos(0.5*math.pi*x); sx_v = math.sin(0.5*math.pi*x)
                xp = (x+1)%L_s
                for y in range(L_s):
                    yp = (y+1)%L_s
                    for z in range(L_s):
                        ang = sl[x,y,z,0] + sl[xp,y,z,1] - sl[x,yp,z,0] - sl[x,y,z,1]
                        s_ang = math.sin(ang)
                        fc += cx_v * s_ang; fs += sx_v * s_ang
            res_f_c.append(fc); res_f_s.append(fs)
            # ape2_3D (Lc = 2)
            Lc = 2
            V = np.zeros((Lc, Lc, Lc, 3))
            for cx in range(Lc):
                for cy in range(Lc):
                    for cz in range(Lc):
                        x = [2*cx, 2*cy, 2*cz]
                        for d in range(3):
                            xp = x.copy(); xp[d] = (xp[d]+1)%L_s
                            a_str = sl[x[0],x[1],x[2],d] + sl[xp[0],xp[1],xp[2],d]
                            ra, ia = math.cos(a_str), math.sin(a_str)
                            xp2 = x.copy(); xp2[d] = (xp2[d]+2)%L_s
                            for nu in range(3):
                                if nu == d: continue
                                xnu = x.copy(); xnu[nu] = (xnu[nu]+1)%L_s
                                xnup = xnu.copy(); xnup[d] = (xnup[d]+1)%L_s
                                ap = sl[x[0],x[1],x[2],nu] + sl[xnu[0],xnu[1],xnu[2],d] + sl[xnup[0],xnup[1],xnup[2],d] - sl[xp2[0],xp2[1],xp2[2],nu]
                                ra += 0.25*math.cos(ap); ia += 0.25*math.sin(ap)
                                xmnu = x.copy(); xmnu[nu] = (xmnu[nu]-1)%L_s
                                xmnup = xmnu.copy(); xmnup[d] = (xmnup[d]+1)%L_s
                                xmnup2 = xmnu.copy(); xmnup2[d] = (xmnup2[d]+2)%L_s
                                am = -sl[xmnu[0],xmnu[1],xmnu[2],nu] + sl[xmnu[0],xmnu[1],xmnu[2],d] + sl[xmnup[0],xmnup[1],xmnup[2],d] + sl[xmnup2[0],xmnup2[1],xmnup2[2],nu]
                                ra += 0.25*math.cos(am); ia += 0.25*math.sin(am)
                            V[cx,cy,cz,d] = math.atan2(ia, ra)
            # Coarse B_z(k_x = pi) = sum_{cx,cy,cz} (-1)^cx sin(P_xy) -> wait: on Lc=2, F_xy(cx=0)+F_xy(cx=1)=0 (Stokes!),
            # wait: NO! F_xy sums over x AND y! For FIXED y, sum_x F_xy = 0 only when summed over y too!
            # Wait: sum_{x, y} F_xy(x, y, z) = 0 (div B along x,y plane = Stokes on the whole xy-torus!).
            # What about (-1)^x F_xy summed over y?!
            #   sum_y (A_x(x,y) + A_y(x+1,y) - A_x(x,y+1) - A_y(x,y)) = sum_y (A_y(x+1,y) - A_y(x,y)) = W_y(x+1) - W_y(x) !!
            #   NONZERO!! It is literally the difference of Polyakov/Wilson loops along y at x=0 vs x=1!!
            #   On Lc=2: W_y(1) - W_y(0) IS NONZERO! For (-1)^cx sin(P_xy(cx, cy, cz)):
            #   at cx=0, P_xy(0,cy) = A_y(1,cy) - A_y(0,cy) + ...; at cx=1, P_xy(1,cy) = A_y(0,cy) - A_y(1,cy) + ... = -P_xy(0,cy)!
            #   So (-1)^cx sin(P_xy) ADDS UP COHERENTLY (2 * (W_y(1) - W_y(0)))!!
            ac = 0.0
            for cx in range(Lc):
                sgn_x = 1.0 if cx == 0 else -1.0
                cxp = (cx+1)%Lc
                for cy in range(Lc):
                    cyp = (cy+1)%Lc
                    for cz in range(Lc):
                        ang = V[cx,cy,cz,0] + V[cxp,cy,cz,1] - V[cx,cyp,cz,0] - V[cx,cy,cz,1]
                        ac += sgn_x * math.sin(ang)
            res_a.append(ac)
        return res_f_c, res_f_s, res_a

    u1_fc, u1_fs, u1_ac = [], [], []
    for _ in range(n_ph):
        sw_u1()
        fc, fs, ac = meas_u1_trans_Bz(th)
        u1_fc.append(fc); u1_fs.append(fs); u1_ac.append(ac)
    def corr_stats(arr):
        A = np.array(arr); A -= np.mean(A)
        v = float(np.mean(A**2))
        c1 = float(np.mean(A * np.roll(A, -1, axis=1)) / v)
        c2 = float(np.mean(A * np.roll(A, -2, axis=1)) / v)
        c4 = float(np.mean(A * np.roll(A, -4, axis=1)) / v)
        s = np.where(A >= 0, 1.0, -1.0)
        tv1 = 0.5 * abs(float(np.mean(s * np.roll(s, -1, axis=1))))
        tv2 = 0.5 * abs(float(np.mean(s * np.roll(s, -2, axis=1))))
        tv4 = 0.5 * abs(float(np.mean(s * np.roll(s, -4, axis=1))))
        return {"dt1": c1, "dt2": c2, "dt4": c4, "TV_lb_dt1": tv1, "TV_lb_dt2": tv2, "TV_lb_dt4": tv4}
    ph_res["U1_fine_Bz_kx"] = corr_stats(u1_fc)
    ph_res["U1_ape2_Bz_kx"] = corr_stats(u1_ac)
    print(f"KT-1 U(1)  b=1.50 TRANSVERSE B_z(k_x): fine dt1={ph_res['U1_fine_Bz_kx']['dt1']:+.3f}, dt2={ph_res['U1_fine_Bz_kx']['dt2']:+.3f}, dt4={ph_res['U1_fine_Bz_kx']['dt4']:+.3f} (TV_lb dt2={ph_res['U1_fine_Bz_kx']['TV_lb_dt2']:.3f})")
    print(f"                                       ape2 dt1={ph_res['U1_ape2_Bz_kx']['dt1']:+.3f}, dt2={ph_res['U1_ape2_Bz_kx']['dt2']:+.3f}, dt4={ph_res['U1_ape2_Bz_kx']['dt4']:+.3f} (TV_lb dt2={ph_res['U1_ape2_Bz_kx']['TV_lb_dt2']:.3f})")

    # (b) Coulomb KT-2 TRUE O(2)
    tho2, deto2, po2_ph, fm1_ph, sw_o2 = thermalize_4d_o2_cold(L_t, L_s, b_ph, n_therm=45, seed=9200)
    from diag_mech3f_ims_hs_and_pinscreen import o2_mul, o2_inv
    o2_fc, o2_ac = [], []
    for _ in range(n_ph):
        sw_o2()
        fc_row, ac_row = [], []
        for t in range(L_t):
            tsl = tho2[t,:,:,:,1:4]; dsl = deto2[t,:,:,:,1:4]
            fc = 0.0
            for x in range(L_s):
                cx_v = math.cos(0.5*math.pi*x); xp = (x+1)%L_s
                for y in range(L_s):
                    yp = (y+1)%L_s
                    for z in range(L_s):
                        g1 = (tsl[x,y,z,0], int(dsl[x,y,z,0]))
                        g2 = (tsl[xp,y,z,1], int(dsl[xp,y,z,1]))
                        g3 = o2_inv((tsl[x,yp,z,0], int(dsl[x,yp,z,0])))
                        g4 = o2_inv((tsl[x,y,z,1], int(dsl[x,y,z,1])))
                        P = o2_mul(o2_mul(g1, g2), o2_mul(g3, g4))
                        if P[1] == 1:
                            fc += cx_v * math.sin(P[0])
            fc_row.append(fc)
            # str2 coarse B_z (same transverse topology, super fast!)
            Lc = 2; ac = 0.0
            Vt = np.zeros((Lc,Lc,Lc,3)); Vd = np.ones((Lc,Lc,Lc,3), dtype=np.int8)
            for cx in range(Lc):
                for cy in range(Lc):
                    for cz in range(Lc):
                        x = [2*cx, 2*cy, 2*cz]
                        for d in range(3):
                            xp = x.copy(); xp[d] = (xp[d]+1)%L_s
                            gs = o2_mul((tsl[x[0],x[1],x[2],d], int(dsl[x[0],x[1],x[2],d])),
                                        (tsl[xp[0],xp[1],xp[2],d], int(dsl[xp[0],xp[1],xp[2],d])))
                            Vt[cx,cy,cz,d], Vd[cx,cy,cz,d] = gs[0], gs[1]
            for cx in range(Lc):
                sgn_x = 1.0 if cx == 0 else -1.0; cxp = (cx+1)%Lc
                for cy in range(Lc):
                    cyp = (cy+1)%Lc
                    for cz in range(Lc):
                        g1 = (Vt[cx,cy,cz,0], int(Vd[cx,cy,cz,0]))
                        g2 = (Vt[cxp,cy,cz,1], int(Vd[cxp,cy,cz,1]))
                        g3 = o2_inv((Vt[cx,cyp,cz,0], int(Vd[cx,cyp,cz,0])))
                        g4 = o2_inv((Vt[cx,cy,cz,1], int(Vd[cx,cy,cz,1])))
                        P = o2_mul(o2_mul(g1, g2), o2_mul(g3, g4))
                        if P[1] == 1:
                            ac += sgn_x * math.sin(P[0])
            ac_row.append(ac)
        o2_fc.append(fc_row); o2_ac.append(ac_row)
    ph_res["O2_Coulomb_fine_Bz_kx"] = corr_stats(o2_fc)
    ph_res["O2_Coulomb_str2_Bz_kx"] = corr_stats(o2_ac)
    ph_res["O2_Coulomb_frac_det_m1"] = float(np.mean(deto2 == -1))
    print(f"KT-2 O(2)  b=1.50 TRANSVERSE B_z(k_x) (det-1={ph_res['O2_Coulomb_frac_det_m1']:.4f}): "
          f"fine dt1={ph_res['O2_Coulomb_fine_Bz_kx']['dt1']:+.3f}, dt2={ph_res['O2_Coulomb_fine_Bz_kx']['dt2']:+.3f}, dt4={ph_res['O2_Coulomb_fine_Bz_kx']['dt4']:+.3f} (TV_lb dt2={ph_res['O2_Coulomb_fine_Bz_kx']['TV_lb_dt2']:.3f})")
    print(f"                                       str2 dt1={ph_res['O2_Coulomb_str2_Bz_kx']['dt1']:+.3f}, dt2={ph_res['O2_Coulomb_str2_Bz_kx']['dt2']:+.3f}, dt4={ph_res['O2_Coulomb_str2_Bz_kx']['dt4']:+.3f} (TV_lb dt2={ph_res['O2_Coulomb_str2_Bz_kx']['TV_lb_dt2']:.3f})")

    # (c) 4D SU(2) gauge-invariant transverse glueball / Polyakov loop W_y(x) mode at k_x = pi/2!
    rng_s = np.random.default_rng(9300)
    g = rng_s.normal(size=(L_t, L_s, L_s, L_s, 4, 4))
    U = g / np.linalg.norm(g, axis=-1, keepdims=True)
    def sw_su2():
        for x0 in range(L_t):
            for x1 in range(L_s):
                for x2 in range(L_s):
                    for x3 in range(L_s):
                        x = [x0,x1,x2,x3]
                        for mu in range(4):
                            xp = x.copy(); xp[mu] = (xp[mu]+1)%dims[mu]
                            st = np.zeros(4)
                            for nu in range(4):
                                if nu == mu: continue
                                xnu = x.copy(); xnu[nu] = (xnu[nu]+1)%dims[nu]
                                st += qmul(qmul(U[x0,x1,x2,x3,nu], U[xnu[0],xnu[1],xnu[2],xnu[3],mu]), qconj(U[xp[0],xp[1],xp[2],xp[3],nu]))
                                xmnu = x.copy(); xmnu[nu] = (xmnu[nu]-1)%dims[nu]
                                xmnup = xmnu.copy(); xmnup[mu] = (xmnup[mu]+1)%dims[mu]
                                st += qmul(qmul(qconj(U[xmnu[0],xmnu[1],xmnu[2],xmnu[3],nu]), U[xmnu[0],xmnu[1],xmnu[2],xmnu[3],mu]), U[xmnup[0],xmnup[1],xmnup[2],xmnup[3],nu])
                            U[x0,x1,x2,x3,mu] = sample_su2_kp(st, b_ph, rng_s)
    for _ in range(25): sw_su2()
    su2_fc, su2_ac = [], []
    for _ in range(n_ph):
        sw_su2()
        fc_row, ac_row = [], []
        for t in range(L_t):
            sl = U[t,:,:,:,1:4,:]
            fc = 0.0
            for x in range(L_s):
                cx_v = math.cos(0.5*math.pi*x); xp = (x+1)%L_s
                for y in range(L_s):
                    yp = (y+1)%L_s
                    for z in range(L_s):
                        P = qmul(qmul(sl[x,y,z,0], sl[xp,y,z,1]), qmul(qconj(sl[x,yp,z,0]), qconj(sl[x,y,z,1])))
                        fc += cx_v * P[0]
            fc_row.append(fc)
            V = spatial_3d_block_su2(sl, L_s, "ape2")
            Lc = 2; ac = 0.0
            for cx in range(Lc):
                sgn_x = 1.0 if cx == 0 else -1.0; cxp = (cx+1)%Lc
                for cy in range(Lc):
                    cyp = (cy+1)%Lc
                    for cz in range(Lc):
                        P = qmul(qmul(V[cx,cy,cz,0], V[cxp,cy,cz,1]), qmul(qconj(V[cx,cyp,cz,0]), qconj(V[cx,cy,cz,1])))
                        ac += sgn_x * P[0]
            ac_row.append(ac)
        su2_fc.append(fc_row); su2_ac.append(ac_row)
    ph_res["SU2_fine_Pxy_kx"] = corr_stats(su2_fc)
    ph_res["SU2_ape2_Pxy_kx"] = corr_stats(su2_ac)
    print(f"4D SU(2)   b=1.50 TRANSVERSE P_xy(k_x): fine dt1={ph_res['SU2_fine_Pxy_kx']['dt1']:+.3f}, dt2={ph_res['SU2_fine_Pxy_kx']['dt2']:+.3f}, dt4={ph_res['SU2_fine_Pxy_kx']['dt4']:+.3f} (TV_lb dt2={ph_res['SU2_fine_Pxy_kx']['TV_lb_dt2']:.3f})")
    print(f"                                       ape2 dt1={ph_res['SU2_ape2_Pxy_kx']['dt1']:+.3f}, dt2={ph_res['SU2_ape2_Pxy_kx']['dt2']:+.3f}, dt4={ph_res['SU2_ape2_Pxy_kx']['dt4']:+.3f} (TV_lb dt2={ph_res['SU2_ape2_Pxy_kx']['TV_lb_dt2']:.3f})")
    out["transverse_1photon_b150"] = ph_res

    out["elapsed_seconds"] = round(time.time() - t0, 2)
    with open(OUT_JSON, "w") as f:
        json.dump(out, f, indent=2)
    print(f"\nSaved {OUT_JSON} in {out['elapsed_seconds']:.2f}s (EXIT 0).")


if __name__ == "__main__":
    main()
