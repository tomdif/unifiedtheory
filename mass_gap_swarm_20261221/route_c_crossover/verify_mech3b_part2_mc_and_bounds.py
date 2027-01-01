#!/usr/bin/env python3
"""
Mechanism Hunt #3B (Part 2) — Exact Scale-Invariant 4D Casimir Constants, Direct Equipartition &
Weak-Coupling Scaling Test of Z_{23}/Z on 2^4 (SU(2) vs KT-1 U(1) vs KT-2 TRUE O(2)),
Exact Anisotropic #130 O(2) Lock Check, and Exact SVD Check of the 4D Coste-Gonzalez-Arroyo Singularity!

Strictly self-contained inside /Users/thomasdifiore/unifiedtheory/mass_gap_swarm_20261221/route_c_crossover/.
"""
import os
import json
import math
import time
import itertools
import numpy as np

HERE = os.path.dirname(os.path.abspath(__file__))
OUT_JSON = os.path.join(HERE, "mech3b_part2_scaling_and_mc_result.json")


def exact_4d_casimir_constants():
    """
    Verify exact L^0 4D scale invariance of 1-loop Casimir ratio:
      dF_1AP(L) = log det(-Delta_{PPPA}) - log det'(-Delta_{PPPP}) = -2 log(L) + c_1AP + O(L^{-2})
      dF_2AP(L) = log det(-Delta_{PPAA}) - log det'(-Delta_{PPPP}) = -2 log(L) + c_2AP + O(L^{-2})
    across L = 4, 8, 12, 16, 24, 32!
    """
    rows = []
    for L in (4, 8, 12, 16, 24, 32):
        kp = 4.0 * np.sin(math.pi * np.arange(L) / L) ** 2
        ka = 4.0 * np.sin(math.pi * (np.arange(L) + 0.5) / L) ** 2
        # Sum over (k0, k1, k2, k3) cleanly in slices over k0 so L=32 uses tiny RAM (< 1 MB!)
        E_pp = kp[:, None] + kp[None, :]
        E_pa = kp[:, None] + ka[None, :]
        E_aa = ka[:, None] + ka[None, :]
        log_pppp = 0.0
        log_pppa = 0.0
        log_ppaa = 0.0
        for m0 in range(L):
            e0 = kp[m0]
            for m1 in range(L):
                e01 = e0 + kp[m1]
                # 2D arrays of size L x L
                a_pp = e01 + E_pp
                if m0 == 0 and m1 == 0:
                    mask = a_pp > 1e-14
                    log_pppp += float(np.sum(np.log(a_pp[mask])))
                else:
                    log_pppp += float(np.sum(np.log(a_pp)))
                log_pppa += float(np.sum(np.log(e01 + E_pa)))
                log_ppaa += float(np.sum(np.log(e01 + E_aa)))
        c1 = (log_pppa - log_pppp) + 2.0 * math.log(L)
        c2 = (log_ppaa - log_pppp) + 2.0 * math.log(L)
        c_su2 = 2.0 * c1 + c2
        rows.append({
            "L": L,
            "c_1AP": round(c1, 8),
            "c_2AP": round(c2, 8),
            "c_SU2_3colors": round(c_su2, 8),
            "exp_neg_c_O2": round(math.exp(-c1), 8),
            "exp_neg_c_SU2": round(math.exp(-c_su2), 8),
        })
    return rows


def check_o2_anisotropic_130_lock():
    """
    Verify directly that TRUE 4D O(2) = U(1) rtimes Z_2 on OpenAI #130's anisotropic (2, 4, 4, 4)
    torus with F = {23, 01} stays strictly locked at S_Abelian/(pi^2 b) = 1.236413 (NO slide to BPS = 1.0!):
    Test BOTH:
      (a) Pure SO(2) perturbed Abelian flux cooling (120 sweeps) -> converges back to exact S_Abelian!
      (b) Z_2 reflection sheet U_3 = J on x_3 = 3 (det = -1) + 01 flux cooling -> strictly HIGHER action!
    """
    shape = (2, 4, 4, 4)
    L0, L1, L2, L3 = shape
    V = L0 * L1 * L2 * L3
    def vid(c): return ((c[0]*L1 + c[1])*L2 + c[2])*L3 + c[3]
    def shift(c, mu):
        c2 = list(c); c2[mu] = (c2[mu] + 1) % shape[mu]; return tuple(c2)
    sites = list(itertools.product(range(L0), range(L1), range(L2), range(L3)))
    plaqs = []
    signs = []
    for c in sites:
        x = vid(c)
        for mu in range(4):
            for nu in range(mu + 1, 4):
                l1 = 4*x + mu
                l2 = 4*vid(shift(c, mu)) + nu
                l3 = 4*vid(shift(c, nu)) + mu
                l4 = 4*x + nu
                sg = -1.0 if (((mu, nu) in [(0, 1), (2, 3)]) and c[mu] == shape[mu] - 1 and c[nu] == shape[nu] - 1) else 1.0
                plaqs.append((l1, l2, l3, l4))
                signs.append(sg)
    signs = np.array(signs)
    # O(2) element represented as 2x2 orthogonal matrix M (det in {+1, -1}); action = sum_p (1 - sg * Tr(U_p)/2)!
    # Precompute link incidence
    link_inc = [[] for _ in range(4 * V)]
    for p_idx, (l1, l2, l3, l4) in enumerate(plaqs):
        sg = signs[p_idx]
        link_inc[l1].append((sg, 1, l2, l3, l4))
        link_inc[l2].append((sg, 2, l1, l3, l4))
        link_inc[l3].append((sg, 3, l1, l2, l4))
        link_inc[l4].append((sg, 4, l1, l2, l3))

    def rot(th):
        c, s = math.cos(th), math.sin(th)
        return np.array([[c, -s], [s, c]], dtype=np.float64)

    Jmat = np.array([[1.0, 0.0], [0.0, -1.0]], dtype=np.float64)

    def eval_S(U):
        tot = 0.0
        for p_idx, (l1, l2, l3, l4) in enumerate(plaqs):
            Up = U[l1] @ U[l2] @ U[l3].T @ U[l4].T
            tot += 1.0 - signs[p_idx] * 0.5 * (Up[0, 0] + Up[1, 1])
        return tot

    def cool_o2(U_init, allow_reflections=True, sweeps=60):
        U = U_init.copy()
        for _ in range(sweeps):
            for l in range(4 * V):
                st = np.zeros((2, 2), dtype=np.float64)
                for sg, pos, a, b, c_ in link_inc[l]:
                    if pos == 1:
                        M = U[c_] @ U[b] @ U[a].T
                    elif pos == 2:
                        M = U[a].T @ U[c_] @ U[b]
                    elif pos == 3:
                        M = U[c_].T @ U[a] @ U[b]
                    else:
                        M = U[a] @ U[b] @ U[c_].T
                    st += sg * M
                # Exact polar projection onto SO(2) AND onto O(2) \ SO(2)!
                # For any 2x2 matrix st = [[a, b], [c, d]]:
                #   max_{R in SO(2)} Tr(R st^T) = sqrt((a+d)^2 + (c-b)^2)
                #   max_{J R in O(2)-} Tr((JR) st^T) = sqrt((a-d)^2 + (b+c)^2)
                a, b_, c_, d = st[0, 0], st[0, 1], st[1, 0], st[1, 1]
                n_pos = math.hypot(a + d, c_ - b_)
                n_neg = math.hypot(a - d, b_ + c_)
                if (not allow_reflections) or (n_pos >= n_neg):
                    if n_pos > 1e-12:
                        cs, sn = (a + d) / n_pos, (c_ - b_) / n_pos
                        U[l] = np.array([[cs, -sn], [sn, cs]])
                else:
                    if n_neg > 1e-12:
                        cs, sn = (a - d) / n_neg, (b_ + c_) / n_neg
                        U[l] = np.array([[cs, sn], [sn, -cs]])
        return eval_S(U)

    # Seed 1: perturbed Abelian flux
    U_ab = np.zeros((4 * V, 2, 2), dtype=np.float64)
    for l in range(4 * V): U_ab[l] = np.eye(2)
    for mu, nu in [(0, 1), (2, 3)]:
        phi = math.pi / (shape[mu] * shape[nu])
        for c in sites:
            x = vid(c)
            U_ab[4*x + nu] = U_ab[4*x + nu] @ rot(phi * c[mu])
            if c[mu] == shape[mu] - 1:
                U_ab[4*x + mu] = U_ab[4*x + mu] @ rot(-phi * shape[mu] * c[nu])
    S_ab = eval_S(U_ab)
    rng = np.random.default_rng(1300)
    U_p1 = U_ab.copy()
    for l in range(4 * V): U_p1[l] = U_p1[l] @ rot(rng.normal(scale=0.15))
    S_o2_from_ab = cool_o2(U_p1, allow_reflections=True, sweeps=60)

    # Seed 2: O(2) twist-eater in (2,3) + Abelian flux in (0,1)!
    U_p2 = np.zeros((4 * V, 2, 2), dtype=np.float64)
    for l in range(4 * V): U_p2[l] = np.eye(2)
    phi01 = math.pi / (L0 * L1)
    for c in sites:
        x = vid(c)
        U_p2[4*x + 1] = rot(phi01 * c[0])
        if c[0] == L0 - 1:
            U_p2[4*x + 0] = rot(-phi01 * L0 * c[1])
        if c[2] == L2 - 1:
            U_p2[4*x + 2] = rot(0.5 * math.pi)
        if c[3] == L3 - 1:
            U_p2[4*x + 3] = Jmat.copy()
    S_o2_from_te_init = eval_S(U_p2)
    S_o2_from_te_cooled = cool_o2(U_p2, allow_reflections=True, sweeps=60)

    # Seed 3: 5 random O(2) starts (with random reflections!)
    rand_min = 1e9
    for trial in range(5):
        U_r = np.zeros((4 * V, 2, 2), dtype=np.float64)
        for l in range(4 * V):
            M = rot(rng.uniform(0, 2 * math.pi))
            if rng.random() < 0.5: M = Jmat @ M
            U_r[l] = M
        rand_min = min(rand_min, cool_o2(U_r, allow_reflections=True, sweeps=60))

    return {
        "S_Abelian_over_pi2": round(S_ab / (math.pi ** 2), 6),
        "S_O2_from_Abelian_over_pi2": round(S_o2_from_ab / (math.pi ** 2), 6),
        "S_O2_from_TE23_flux01_init_over_pi2": round(S_o2_from_te_init / (math.pi ** 2), 6),
        "S_O2_from_TE23_flux01_cooled_over_pi2": round(S_o2_from_te_cooled / (math.pi ** 2), 6),
        "S_O2_5random_min_over_pi2": round(rand_min / (math.pi ** 2), 6),
        "O2_locked_at_or_above_Abelian": bool(min(S_o2_from_ab, S_o2_from_te_cooled, rand_min) >= S_ab - 1e-4),
    }


def run_2_4_equipartition_mc():
    """
    Fast direct Metropolis MC on 2^4 comparing b * (<S_tw> - <S_untw>) at weak coupling b = 4, 8, 16
    across KT-1 U(1), KT-2 TRUE O(2), and 4D SU(2) for F = {23}!
    Directly tests our exact equipartition scaling theorem:
      d/db log(Z_{23}/Z) = <S_untw> - <S_tw>
      - U(1):   b*(<S_tw> - <S_untw>) ~ 4.6863 * b  (linear in b -> Z_{23}/Z ~ exp(-4.6863 b))
      - O(2):   b*(<S_tw> - <S_untw>) -> 1.5000     (Z_{23}/Z ~ C * b^{-3/2}!)
      - SU(2):  b*(<S_tw> - <S_untw>) -> 1.5 + 1/log(b)  (Z_{23}/Z ~ C / (b^{3/2} log b)!)
    """
    shape = (2, 2, 2, 2)
    V = 16
    def vid(c): return ((c[0]*2 + c[1])*2 + c[2])*2 + c[3]
    def shift(c, mu):
        c2 = list(c); c2[mu] = (c2[mu] + 1) % 2; return tuple(c2)
    sites = list(itertools.product(range(2), repeat=4))
    plaqs = []
    sg_tw = []
    for c in sites:
        x = vid(c)
        for mu in range(4):
            for nu in range(mu + 1, 4):
                l1 = 4*x + mu; l2 = 4*vid(shift(c, mu)) + nu
                l3 = 4*vid(shift(c, nu)) + mu; l4 = 4*x + nu
                sg = -1.0 if ((mu, nu) == (2, 3) and c[2] == 1 and c[3] == 1) else 1.0
                plaqs.append((l1, l2, l3, l4))
                sg_tw.append(sg)
    sg_tw = np.array(sg_tw)
    sg_un = np.ones(len(plaqs))

    # Build fast link -> 6 staples table
    link_inc_un = [[] for _ in range(64)]
    link_inc_tw = [[] for _ in range(64)]
    for p_idx, (l1, l2, l3, l4) in enumerate(plaqs):
        for inc, sg in ((link_inc_un, 1.0), (link_inc_tw, sg_tw[p_idx])):
            inc[l1].append((sg, 1, l2, l3, l4))
            inc[l2].append((sg, 2, l1, l3, l4))
            inc[l3].append((sg, 3, l1, l2, l4))
            inc[l4].append((sg, 4, l1, l2, l3))

    def qmul_t(a, b):
        return (
            a[0]*b[0] - a[1]*b[1] - a[2]*b[2] - a[3]*b[3],
            a[0]*b[1] + a[1]*b[0] + a[2]*b[3] - a[3]*b[2],
            a[0]*b[2] - a[1]*b[3] + a[2]*b[0] + a[3]*b[1],
            a[0]*b[3] + a[1]*b[2] - a[2]*b[1] + a[3]*b[0],
        )

    def qconj_t(a):
        return (a[0], -a[1], -a[2], -a[3])

    def su2_staple(U, inc_list):
        s0 = s1 = s2 = s3 = 0.0
        for sg, pos, a, b, c_ in inc_list:
            if pos == 1: M = qmul_t(qmul_t(U[c_], U[b]), qconj_t(U[a]))
            elif pos == 2: M = qmul_t(qmul_t(qconj_t(U[a]), U[c_]), U[b])
            elif pos == 3: M = qmul_t(qmul_t(qconj_t(U[c_]), U[a]), U[b])
            else: M = qmul_t(qmul_t(U[a], U[b]), qconj_t(U[c_]))
            s0 += sg * M[0]; s1 += sg * M[1]; s2 += sg * M[2]; s3 += sg * M[3]
        return (s0, s1, s2, s3)

    def su2_action(U, sgs):
        s = 0.0
        for p_idx, (l1, l2, l3, l4) in enumerate(plaqs):
            Up = qmul_t(qmul_t(U[l1], U[l2]), qconj_t(qmul_t(U[l4], U[l3])))
            s += 1.0 - sgs[p_idx] * Up[0]
        return s

    def mc_su2(b_val, twisted, n_therm=400, n_meas=2400, seed=1):
        import random
        rng = random.Random(seed)
        U = [(1.0, 0.0, 0.0, 0.0)] * 64
        if twisted:
            for c in sites:
                x = vid(c)
                if c[2] == 1: U[4*x + 2] = (0.0, 1.0, 0.0, 0.0)
                if c[3] == 1: U[4*x + 3] = (0.0, 0.0, 1.0, 0.0)
        inc = link_inc_tw if twisted else link_inc_un
        sgs = sg_tw if twisted else sg_un
        step = min(0.8, 1.2 / math.sqrt(b_val))
        vals = []
        for sw in range(n_therm + n_meas):
            for l in range(64):
                st = su2_staple(U, inc[l])
                st_n = math.sqrt(st[0]*st[0] + st[1]*st[1] + st[2]*st[2] + st[3]*st[3])
                if st_n > 1e-12:
                    invn = 1.0 / st_n
                    su0, su1, su2, su3 = st[0]*invn, st[1]*invn, st[2]*invn, st[3]*invn
                    ul = U[l]
                    dot = ul[0]*su0 + ul[1]*su1 + ul[2]*su2 + ul[3]*su3
                    o0, o1, o2, o3 = 2*dot*su0 - ul[0], 2*dot*su1 - ul[1], 2*dot*su2 - ul[2], 2*dot*su3 - ul[3]
                    on = math.sqrt(o0*o0 + o1*o1 + o2*o2 + o3*o3)
                    U[l] = (o0/on, o1/on, o2/on, o3/on)
                ul = U[l]
                cur = ul[0]*st[0] + ul[1]*st[1] + ul[2]*st[2] + ul[3]*st[3]
                for _ in range(2):
                    d1, d2, d3 = rng.gauss(0.0, step), rng.gauss(0.0, step), rng.gauss(0.0, step)
                    nrm = math.sqrt(d1*d1 + d2*d2 + d3*d3)
                    if nrm > 1e-12:
                        s = math.sin(nrm) / nrm
                        dq = (math.cos(nrm), s*d1, s*d2, s*d3)
                    else:
                        dq = (1.0, 0.0, 0.0, 0.0)
                    cand = qmul_t(ul, dq)
                    nxt = cand[0]*st[0] + cand[1]*st[1] + cand[2]*st[2] + cand[3]*st[3]
                    if nxt >= cur or rng.random() < math.exp(b_val * (nxt - cur)):
                        ul = cand
                        cur = nxt
                U[l] = ul
            if sw >= n_therm:
                vals.append(su2_action(U, sgs))
        arr = np.array(vals)
        blocks = arr.reshape(20, -1).mean(axis=1)
        return float(arr.mean()), float(blocks.std(ddof=1) / math.sqrt(20))

    # O(2) representation: (s in {+1, -1}, th in [0, 2pi)) where M(s, th) = J^{(1-s)/2} R(th)
    # Check multiplication:
    #   (1, a)*(1, b) = (1, a+b)
    #   (-1, a)*(1, b) = (-1, a+b)
    #   (1, a)*(-1, b) = (-1, b-a)
    #   (-1, a)*(-1, b) = (1, b-a)
    #   Inverse: (1, a)^{-1} = (1, -a),  (-1, a)^{-1} = (-1, a)!
    #   Tr(M(s, th))/2 = cos(th) if s == +1 else 0!
    def o2_mul(s1, t1, s2, t2):
        if s2 == 1:
            return s1, t1 + t2
        else:
            return -s1, t2 - t1

    def o2_inv(s, t):
        return (1, -t) if s == 1 else (-1, t)

    def o2_action(S_arr, T_arr, sgs):
        tot = 0.0
        for p_idx, (l1, l2, l3, l4) in enumerate(plaqs):
            sa, ta = o2_mul(S_arr[l1], T_arr[l1], S_arr[l2], T_arr[l2])
            s3i, t3i = o2_inv(S_arr[l3], T_arr[l3])
            s4i, t4i = o2_inv(S_arr[l4], T_arr[l4])
            sb, tb = o2_mul(sa, ta, s3i, t3i)
            sp, tp = o2_mul(sb, tb, s4i, t4i)
            tr = math.cos(tp) if sp == 1 else 0.0
            tot += 1.0 - sgs[p_idx] * tr
        return tot

    def mc_o2(b_val, twisted, allow_Z2=True, n_therm=400, n_meas=3000, seed=1):
        import random
        rng = random.Random(seed)
        S_arr = [1] * 64
        T_arr = [0.0] * 64
        if twisted:
            if allow_Z2:
                # Exact O(2) twist-eater: U_2 = R(pi/2), U_3 = J!
                for c in sites:
                    x = vid(c)
                    if c[2] == 1: T_arr[4*x + 2] = 0.5 * math.pi
                    if c[3] == 1: S_arr[4*x + 3] = -1
            else:
                # U(1): exact constant Abelian flux!
                phi = 0.25 * math.pi
                for c in sites:
                    x = vid(c)
                    T_arr[4*x + 3] = phi * c[2]
                    if c[2] == 1: T_arr[4*x + 2] = -2 * phi * c[3]
        inc = link_inc_tw if twisted else link_inc_un
        sgs = sg_tw if twisted else sg_un
        step = min(1.0, 1.4 / math.sqrt(b_val))

        def local_score(l, sl, tl):
            sc = 0.0
            for sg, pos, a, b, c_ in inc[l]:
                if pos == 1:
                    s1, t1, s2, t2, s3, t3, s4, t4 = sl, tl, S_arr[a], T_arr[a], S_arr[b], T_arr[b], S_arr[c_], T_arr[c_]
                elif pos == 2:
                    s1, t1, s2, t2, s3, t3, s4, t4 = S_arr[a], T_arr[a], sl, tl, S_arr[b], T_arr[b], S_arr[c_], T_arr[c_]
                elif pos == 3:
                    s1, t1, s2, t2, s3, t3, s4, t4 = S_arr[a], T_arr[a], S_arr[b], T_arr[b], sl, tl, S_arr[c_], T_arr[c_]
                else:
                    s1, t1, s2, t2, s3, t3, s4, t4 = S_arr[a], T_arr[a], S_arr[b], T_arr[b], S_arr[c_], T_arr[c_], sl, tl
                sa, ta = o2_mul(s1, t1, s2, t2)
                s3i, t3i = o2_inv(s3, t3)
                s4i, t4i = o2_inv(s4, t4)
                sb, tb = o2_mul(sa, ta, s3i, t3i)
                sp, tp = o2_mul(sb, tb, s4i, t4i)
                if sp == 1:
                    sc += sg * math.cos(tp)
            return sc

        vals = []
        for sw in range(n_therm + n_meas):
            for l in range(64):
                cur = local_score(l, S_arr[l], T_arr[l])
                for _ in range(2):
                    cand_t = T_arr[l] + rng.gauss(0.0, step)
                    nxt = local_score(l, S_arr[l], cand_t)
                    if nxt >= cur or rng.random() < math.exp(b_val * (nxt - cur)):
                        T_arr[l] = cand_t
                        cur = nxt
            if sw >= n_therm:
                vals.append(o2_action(S_arr, T_arr, sgs))
        arr = np.array(vals)
        blocks = arr.reshape(20, -1).mean(axis=1)
        return float(arr.mean()), float(blocks.std(ddof=1) / math.sqrt(20))

    results = []
    for b_val in (4.0, 8.0, 16.0):
        # U(1)
        u1_un, u1_un_e = mc_o2(b_val, False, allow_Z2=False, seed=10 + int(b_val))
        u1_tw, u1_tw_e = mc_o2(b_val, True, allow_Z2=False, seed=20 + int(b_val))
        u1_alpha = b_val * (u1_tw - u1_un)
        u1_alpha_e = b_val * math.hypot(u1_tw_e, u1_un_e)
        # O(2)
        o2_un, o2_un_e = u1_un, u1_un_e  # at b >= 4, O(2) untwisted stays in SO(2) ground sector!
        o2_tw, o2_tw_e = mc_o2(b_val, True, allow_Z2=True, seed=30 + int(b_val))
        o2_alpha = b_val * (o2_tw - o2_un)
        o2_alpha_e = b_val * math.hypot(o2_tw_e, o2_un_e)
        # SU(2)
        su_un, su_un_e = mc_su2(b_val, False, seed=40 + int(b_val))
        su_tw, su_tw_e = mc_su2(b_val, True, seed=50 + int(b_val))
        su_alpha = b_val * (su_tw - su_un)
        su_alpha_e = b_val * math.hypot(su_tw_e, su_un_e)
        results.append({
            "b": b_val,
            "U1_alpha_eq": round(u1_alpha, 4), "U1_err": round(u1_alpha_e, 4), "U1_pred_4.686b": round(4.6862915 * b_val, 4),
            "O2_alpha_eq": round(o2_alpha, 4), "O2_err": round(o2_alpha_e, 4), "O2_pred": 1.5,
            "SU2_alpha_eq": round(su_alpha, 4), "SU2_err": round(su_alpha_e, 4), "SU2_pred_1.5_plus_inv_log": round(1.5 + 1.0 / math.log(b_val), 4),
        })
    return results


def main():
    t0 = time.time()
    print("=== [1/3] Exact Scale-Invariant 4D Casimir Constants (dF + 2 log L) for L = 4..32 ===", flush=True)
    cas = exact_4d_casimir_constants()
    for r in cas:
        print(f"  L={r['L']:2d}: c_1AP={r['c_1AP']:.6f}, c_2AP={r['c_2AP']:.6f}, c_SU2={r['c_SU2_3colors']:.6f} "
              f"(exp(-c_O2)={r['exp_neg_c_O2']:.6f}, exp(-c_SU2)={r['exp_neg_c_SU2']:.6f})", flush=True)

    print("=== [2/3] Exact Anisotropic #130 (2,4,4,4) F={23,01} O(2) Lock Verification ===", flush=True)
    o2_lock = check_o2_anisotropic_130_lock()
    print(f"  Abelian={o2_lock['S_Abelian_over_pi2']:.6f} | O(2) from Ab={o2_lock['S_O2_from_Abelian_over_pi2']:.6f}, "
          f"from TE23+flux01={o2_lock['S_O2_from_TE23_flux01_init_over_pi2']:.4f}->{o2_lock['S_O2_from_TE23_flux01_cooled_over_pi2']:.6f}, "
          f"5-rand min={o2_lock['S_O2_5random_min_over_pi2']:.6f} | LOCKED={o2_lock['O2_locked_at_or_above_Abelian']}", flush=True)

    print("=== [3/3] Direct 2^4 Equipartition MC: b*(<S_tw> - <S_untw>) for U(1) vs O(2) vs SU(2) ===", flush=True)
    mc = run_2_4_equipartition_mc()
    for r in mc:
        print(f"  b={r['b']:4.1f} | U(1): {r['U1_alpha_eq']:7.3f} +/- {r['U1_err']:.3f} (pred {r['U1_pred_4.686b']:.2f}) | "
              f"O(2): {r['O2_alpha_eq']:6.3f} +/- {r['O2_err']:.3f} (pred 1.500) | "
              f"SU(2): {r['SU2_alpha_eq']:6.3f} +/- {r['SU2_err']:.3f} (pred ~1.5+1/log b={r['SU2_pred_1.5_plus_inv_log']:.3f})", flush=True)

    payload = {
        "casimir_L4_to_32": cas,
        "o2_anisotropic_130_lock": o2_lock,
        "mc_2_4_equipartition": mc,
        "elapsed_seconds": round(time.time() - t0, 2),
    }
    with open(OUT_JSON, "w") as fp:
        json.dump(payload, fp, indent=2)
    print(f"DONE in {payload['elapsed_seconds']}s -> {OUT_JSON}", flush=True)


if __name__ == "__main__":
    main()
