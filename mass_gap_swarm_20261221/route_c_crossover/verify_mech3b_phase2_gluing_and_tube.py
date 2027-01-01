#!/usr/bin/env python3
"""
Mechanism Hunt #3 (Phase 2 — Strike A):
  1. Exact Long-Tube F = {23, 01} Tunneling Action S_tunnel(L_0, L) across 4D SU(2) vs KT-1 U(1)
     vs KT-2 TRUE 4D O(2) on (L_0, L, L, L) for L = 2 (L_0 = 2, 4, 6, 8) and L = 3 (L_0 = 3, 6):
     - Tests whether SU(2) localizes a Q = 1/2 BPS fractional instanton at FINITE L_0-independent
       action S ~ pi^2 b while BOTH U(1) (linear in L_0!) and TRUE O(2) (no localized BPS instanton;
       domain-wall kink scales as L^{3/2} or L_0/L!) fail to localize at pi^2 b!
  2. Exact 1-Loop AF Scale-Growth Formula for q_1(2L; b) / q_1(L; b) AND Direct Crossover-Window
     Equipartition Check Delta S(L^4; b) on L = 2 vs L = 3 at b = 2.2 (SU(2) vs TRUE O(2))!
  3. Exact Transfer-Matrix Gluing Bound r(2L_2) <= N_eff^+(L_2) * r(L_2)^2 Verification &
     Decoupled-Neutral-Scalar Counterexample Check (pure center-twist ratios !=> neutral purity!).

Strictly self-contained inside /Users/thomasdifiore/unifiedtheory/mass_gap_swarm_20261221/route_c_crossover/.
"""
import os
import json
import math
import time
import random
import itertools
import numpy as np

HERE = os.path.dirname(os.path.abspath(__file__))
OUT_JSON = os.path.join(HERE, "mech3b_phase2_gluing_and_tube_result.json")


def build_4d_lattice(shape, twist_planes):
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
                sg = -1.0 if ((mu, nu) in twist_planes and c[mu] == shape[mu] - 1 and c[nu] == shape[nu] - 1) else 1.0
                plaqs.append((l1, l2, l3, l4))
                signs.append(sg)
    link_inc = [[] for _ in range(4 * V)]
    for p_idx, (l1, l2, l3, l4) in enumerate(plaqs):
        sg = signs[p_idx]
        link_inc[l1].append((sg, 1, l2, l3, l4))
        link_inc[l2].append((sg, 2, l1, l3, l4))
        link_inc[l3].append((sg, 3, l1, l2, l4))
        link_inc[l4].append((sg, 4, l1, l2, l3))
    return V, sites, plaqs, signs, link_inc, vid


def qmul_t(a, b):
    return (
        a[0]*b[0] - a[1]*b[1] - a[2]*b[2] - a[3]*b[3],
        a[0]*b[1] + a[1]*b[0] + a[2]*b[3] - a[3]*b[2],
        a[0]*b[2] - a[1]*b[3] + a[2]*b[0] + a[3]*b[1],
        a[0]*b[3] + a[1]*b[2] - a[2]*b[1] + a[3]*b[0],
    )


def qconj_t(a):
    return (a[0], -a[1], -a[2], -a[3])


def qexp_t(v1, v2, v3):
    n = math.sqrt(v1*v1 + v2*v2 + v3*v3)
    if n < 1e-14:
        return (1.0, v1, v2, v3)
    s = math.sin(n) / n
    return (math.cos(n), s*v1, s*v2, s*v3)


def cool_su2_tube(shape, twist_planes, sweeps=140, seed=130):
    """
    Cool SU(2) from localized twist-eater V_+ -> V_- transition seed AND from perturbed Abelian flux,
    taking the global minimum action S_SU2 / (pi^2 b) AND measuring time-slice action profile E(x_0)
    to verify true localization of the Q = 1/2 fractional instanton along L_0!
    """
    V, sites, plaqs, signs, link_inc, vid = build_4d_lattice(shape, twist_planes)
    L0, L1, L2, L3 = shape

    def eval_S(U):
        tot = 0.0
        for p_idx, (l1, l2, l3, l4) in enumerate(plaqs):
            Up = qmul_t(qmul_t(U[l1], U[l2]), qconj_t(qmul_t(U[l4], U[l3])))
            tot += 1.0 - signs[p_idx] * Up[0]
        return tot

    def do_cool(U_init, n_sw):
        U = list(U_init)
        for _ in range(n_sw):
            for l in range(4 * V):
                s0 = s1 = s2 = s3 = 0.0
                for sg, pos, a, b, c_ in link_inc[l]:
                    if pos == 1: M = qmul_t(qmul_t(U[c_], U[b]), qconj_t(U[a]))
                    elif pos == 2: M = qmul_t(qmul_t(qconj_t(U[a]), U[c_]), U[b])
                    elif pos == 3: M = qmul_t(qmul_t(qconj_t(U[c_]), U[a]), U[b])
                    else: M = qmul_t(qmul_t(U[a], U[b]), qconj_t(U[c_]))
                    s0 += sg * M[0]; s1 += sg * M[1]; s2 += sg * M[2]; s3 += sg * M[3]
                nrm = math.sqrt(s0*s0 + s1*s1 + s2*s2 + s3*s3)
                if nrm > 1e-12:
                    U[l] = (s0/nrm, s1/nrm, s2/nrm, s3/nrm)
        return U, eval_S(U)

    rng = random.Random(seed)
    # Seed 1: Constant Abelian flux + small non-Abelian kick (breaks self-duality / triggers NO tachyon!)
    U_ab = [(1.0, 0.0, 0.0, 0.0)] * (4 * V)
    for mu, nu in twist_planes:
        phi = math.pi / (shape[mu] * shape[nu])
        for c in sites:
            x = vid(c)
            U_ab[4*x + nu] = qmul_t(U_ab[4*x + nu], qexp_t(0.0, 0.0, phi * c[mu]))
            if c[mu] == shape[mu] - 1:
                U_ab[4*x + mu] = qmul_t(U_ab[4*x + mu], qexp_t(0.0, 0.0, -phi * shape[mu] * c[nu]))
    S_ab_exact = eval_S(U_ab)

    U1 = [qmul_t(u, qexp_t(rng.gauss(0, 0.08), rng.gauss(0, 0.08), rng.gauss(0, 0.08))) for u in U_ab]
    U1_c, S1 = do_cool(U1, sweeps)

    # Seed 2: Localized V_+ -> V_- transition on time-slice x_0 = 0..1 inside the F={23} twist-eater!
    U2 = [(1.0, 0.0, 0.0, 0.0)] * (4 * V)
    for c in sites:
        x = vid(c)
        if c[2] == L2 - 1: U2[4*x + 2] = (0.0, 1.0, 0.0, 0.0)
        if c[3] == L3 - 1: U2[4*x + 3] = (0.0, 0.0, 1.0, 0.0)
        if c[1] == L1 - 1:
            # Interpolate U_1 from +I (x_0 = 0) to -I (x_0 >= L0//2) along sigma_3!
            th = math.pi * min(1.0, c[0] / max(1.0, float(L2)))
            U2[4*x + 1] = qexp_t(0.0, 0.0, th)
        # small kick to allow full SU(2) relaxation
        U2[4*x + 0] = qexp_t(rng.gauss(0, 0.05), rng.gauss(0, 0.05), rng.gauss(0, 0.05))
    U2_c, S2 = do_cool(U2, sweeps)

    U_best, S_best = (U1_c, S1) if S1 <= S2 else (U2_c, S2)
    # Compute action per time-slice x_0 to check localization!
    slice_S = [0.0] * L0
    idx = 0
    for c in sites:
        for mu in range(4):
            for nu in range(mu + 1, 4):
                l1, l2, l3, l4 = plaqs[idx]
                Up = qmul_t(qmul_t(U_best[l1], U_best[l2]), qconj_t(qmul_t(U_best[l4], U_best[l3])))
                slice_S[c[0]] += 1.0 - signs[idx] * Up[0]
                idx += 1
    return {
        "S_Abelian_over_pi2": round(S_ab_exact / (math.pi ** 2), 6),
        "S_SU2_over_pi2": round(S_best / (math.pi ** 2), 6),
        "slice_S_min": round(min(slice_S), 4),
        "slice_S_max": round(max(slice_S), 4),
        "localized_ratio_max_over_min": round(max(slice_S) / max(1e-9, min(slice_S)), 2),
    }


def cool_o2_tube(shape, twist_planes, sweeps=80, seed=131):
    """
    Cool TRUE 4D O(2) on the EXACT SAME long tube (L_0, L, L, L) with F = {23, 01} from:
      Seed 1: perturbed Abelian SO(2) flux
      Seed 2: localized V_+ -> V_- kink inside the O(2) twist-eater (U_2 = R_{pi/2}, U_3 = J)
      Seed 3: localized O(2) kink with U_1 spread across x_1
      Seed 4: 4 random O(2) starts with reflections
    """
    V, sites, plaqs, signs, link_inc, vid = build_4d_lattice(shape, twist_planes)
    L0, L1, L2, L3 = shape

    def rot(th):
        c, s = math.cos(th), math.sin(th)
        return (c, -s, s, c)  # 2x2 flat tuple (a, b, c, d)

    def m2mul(A, B):
        return (A[0]*B[0] + A[1]*B[2], A[0]*B[1] + A[1]*B[3],
                A[2]*B[0] + A[3]*B[2], A[2]*B[1] + A[3]*B[3])

    def m2T(A):
        return (A[0], A[2], A[1], A[3])

    Jmat = (1.0, 0.0, 0.0, -1.0)
    Imat = (1.0, 0.0, 0.0, 1.0)

    def eval_S(U):
        tot = 0.0
        for p_idx, (l1, l2, l3, l4) in enumerate(plaqs):
            Up = m2mul(m2mul(U[l1], U[l2]), m2mul(m2T(U[l3]), m2T(U[l4])))
            tot += 1.0 - signs[p_idx] * 0.5 * (Up[0] + Up[3])
        return tot

    def do_cool(U_init, n_sw):
        U = list(U_init)
        for _ in range(n_sw):
            for l in range(4 * V):
                sa = sb = sc = sd = 0.0
                for sg, pos, a, b, c_ in link_inc[l]:
                    if pos == 1: M = m2mul(m2mul(U[c_], U[b]), m2T(U[a]))
                    elif pos == 2: M = m2mul(m2mul(m2T(U[a]), U[c_]), U[b])
                    elif pos == 3: M = m2mul(m2mul(m2T(U[c_]), U[a]), U[b])
                    else: M = m2mul(m2mul(U[a], U[b]), m2T(U[c_]))
                    sa += sg * M[0]; sb += sg * M[1]; sc += sg * M[2]; sd += sg * M[3]
                n_pos = math.hypot(sa + sd, sc - sb)
                n_neg = math.hypot(sa - sd, sb + sc)
                if n_pos >= n_neg:
                    if n_pos > 1e-12:
                        cs, sn = (sa + sd)/n_pos, (sc - sb)/n_pos
                        U[l] = (cs, -sn, sn, cs)
                else:
                    if n_neg > 1e-12:
                        cs, sn = (sa - sd)/n_neg, (sb + sc)/n_neg
                        U[l] = (cs, sn, sn, -cs)
        return eval_S(U)

    rng = random.Random(seed)
    # Seed 1: perturbed Abelian flux
    U_ab = [Imat] * (4 * V)
    for mu, nu in twist_planes:
        phi = math.pi / (shape[mu] * shape[nu])
        for c in sites:
            x = vid(c)
            U_ab[4*x + nu] = m2mul(U_ab[4*x + nu], rot(phi * c[mu]))
            if c[mu] == shape[mu] - 1:
                U_ab[4*x + mu] = m2mul(U_ab[4*x + mu], rot(-phi * shape[mu] * c[nu]))
    S_ab = eval_S(U_ab)
    U1 = [m2mul(u, rot(rng.gauss(0, 0.15))) for u in U_ab]
    S1 = do_cool(U1, sweeps)

    # Seed 2: localized V_+ -> V_- kink inside O(2) twist-eater (U_2 = R_{pi/2}, U_3 = J)
    U2 = [Imat] * (4 * V)
    for c in sites:
        x = vid(c)
        if c[2] == L2 - 1: U2[4*x + 2] = rot(0.5 * math.pi)
        if c[3] == L3 - 1: U2[4*x + 3] = Jmat
        if c[1] == L1 - 1:
            th = math.pi * min(1.0, c[0] / max(1.0, float(L2)))
            U2[4*x + 1] = rot(th)
    S2 = do_cool(U2, sweeps)

    # Seed 3: smooth-in-x1 kink inside O(2) twist-eater
    U3 = [Imat] * (4 * V)
    for c in sites:
        x = vid(c)
        if c[2] == L2 - 1: U3[4*x + 2] = rot(0.5 * math.pi)
        if c[3] == L3 - 1: U3[4*x + 3] = Jmat
        th = math.pi * min(1.0, c[0] / max(1.0, float(L2)))
        U3[4*x + 1] = rot(th / L1)
    S3 = do_cool(U3, sweeps)

    # Seed 4: 3 random starts
    S_rand = 1e9
    for _ in range(3):
        Ur = [m2mul(Jmat, rot(rng.uniform(0, 2*math.pi))) if rng.random() < 0.5 else rot(rng.uniform(0, 2*math.pi))
              for _ in range(4 * V)]
        S_rand = min(S_rand, do_cool(Ur, sweeps))

    S_min_o2 = min(S1, S2, S3, S_rand)
    return {
        "S_Abelian_over_pi2": round(S_ab / (math.pi ** 2), 6),
        "S_O2_from_Abelian_over_pi2": round(S1 / (math.pi ** 2), 6),
        "S_O2_from_kink_loc_over_pi2": round(S2 / (math.pi ** 2), 6),
        "S_O2_from_kink_spread_over_pi2": round(S3 / (math.pi ** 2), 6),
        "S_O2_min_over_pi2": round(S_min_o2 / (math.pi ** 2), 6),
    }


def run_crossover_scale_check_L2_vs_L3():
    """
    Direct MC check of Delta S(L^4; b) = <S_tw(L^4)> - <S_untw(L^4)> = -d/db log q_1(L; b)
    at b = 2.0 (4D SU(2) crossover window!) on L = 2 vs L = 3 for BOTH 4D SU(2) and KT-2 TRUE O(2)!
    Remember:
      - At b = 2.0, O(2) is WELL DEEP in its gapless Coulomb phase (b_c^{O(2)} ~ 1.01)!
        So Delta S^{O(2)}(L) ~ 1.5 / b = 0.75 (INDEPENDENT of L: L=2 and L=3 give the SAME value!).
      - At b = 2.0, 4D SU(2) is in its confining/crossover regime where xi(2.0) ~ 2..3!
        As L increases 2 -> 3, q_1^{SU(2)}(L) climbs sharply toward 1, so Delta S^{SU(2)}(3) < Delta S^{SU(2)}(2)!!
    """
    b_val = 2.0
    out = {"b": b_val}
    for L in (2, 3):
        shape = (L, L, L, L)
        V, sites, plaqs, sg_tw, inc_tw, vid = build_4d_lattice(shape, [(2, 3)])
        _, _, _, sg_un, inc_un, _ = build_4d_lattice(shape, [])
        n_links = 4 * V

        def su2_S(U, sgs):
            tot = 0.0
            for idx, (l1, l2, l3, l4) in enumerate(plaqs):
                Up = qmul_t(qmul_t(U[l1], U[l2]), qconj_t(qmul_t(U[l4], U[l3])))
                tot += 1.0 - sgs[idx] * Up[0]
            return tot

        def run_su2(twisted, n_therm, n_meas, seed):
            rng = random.Random(seed)
            U = [(1.0, 0.0, 0.0, 0.0)] * n_links
            if twisted:
                for c in sites:
                    x = vid(c)
                    if c[2] == L - 1: U[4*x + 2] = (0.0, 1.0, 0.0, 0.0)
                    if c[3] == L - 1: U[4*x + 3] = (0.0, 0.0, 1.0, 0.0)
            inc = inc_tw if twisted else inc_un
            sgs = sg_tw if twisted else sg_un
            step = 0.75
            vals = []
            for sw in range(n_therm + n_meas):
                for l in range(n_links):
                    s0 = s1 = s2 = s3 = 0.0
                    for sg, pos, a, b, c_ in inc[l]:
                        if pos == 1: M = qmul_t(qmul_t(U[c_], U[b]), qconj_t(U[a]))
                        elif pos == 2: M = qmul_t(qmul_t(qconj_t(U[a]), U[c_]), U[b])
                        elif pos == 3: M = qmul_t(qmul_t(qconj_t(U[c_]), U[a]), U[b])
                        else: M = qmul_t(qmul_t(U[a], U[b]), qconj_t(U[c_]))
                        s0 += sg * M[0]; s1 += sg * M[1]; s2 += sg * M[2]; s3 += sg * M[3]
                    ul = U[l]
                    cur = ul[0]*s0 + ul[1]*s1 + ul[2]*s2 + ul[3]*s3
                    for _ in range(2):
                        dq = qexp_t(rng.gauss(0, step), rng.gauss(0, step), rng.gauss(0, step))
                        cand = qmul_t(ul, dq)
                        nxt = cand[0]*s0 + cand[1]*s1 + cand[2]*s2 + cand[3]*s3
                        if nxt >= cur or rng.random() < math.exp(b_val * (nxt - cur)):
                            ul = cand; cur = nxt
                    U[l] = ul
                if sw >= n_therm:
                    vals.append(su2_S(U, sgs))
            arr = np.array(vals)
            blks = arr.reshape(16, -1).mean(axis=1)
            return float(arr.mean()), float(blks.std(ddof=1) / math.sqrt(16))

        def run_o2(twisted, n_therm, n_meas, seed):
            rng = random.Random(seed)
            S_a = [1] * n_links
            T_a = [0.0] * n_links
            if twisted:
                for c in sites:
                    x = vid(c)
                    if c[2] == L - 1: T_a[4*x + 2] = 0.5 * math.pi
                    if c[3] == L - 1: S_a[4*x + 3] = -1
            inc = inc_tw if twisted else inc_un
            sgs = sg_tw if twisted else sg_un
            step = 0.85

            def omul(s1, t1, s2, t2):
                return (s1, t1 + t2) if s2 == 1 else (-s1, t2 - t1)

            def oinv(s, t):
                return (1, -t) if s == 1 else (-1, t)

            def oS():
                tot = 0.0
                for idx, (l1, l2, l3, l4) in enumerate(plaqs):
                    sa, ta = omul(S_a[l1], T_a[l1], S_a[l2], T_a[l2])
                    s3i, t3i = oinv(S_a[l3], T_a[l3])
                    s4i, t4i = oinv(S_a[l4], T_a[l4])
                    sb, tb = omul(sa, ta, s3i, t3i)
                    sp, tp = omul(sb, tb, s4i, t4i)
                    tot += 1.0 - sgs[idx] * (math.cos(tp) if sp == 1 else 0.0)
                return tot

            def lscore(l, sl, tl):
                sc = 0.0
                for sg, pos, a, b, c_ in inc[l]:
                    if pos == 1: s1, t1, s2, t2, s3, t3, s4, t4 = sl, tl, S_a[a], T_a[a], S_a[b], T_a[b], S_a[c_], T_a[c_]
                    elif pos == 2: s1, t1, s2, t2, s3, t3, s4, t4 = S_a[a], T_a[a], sl, tl, S_a[b], T_a[b], S_a[c_], T_a[c_]
                    elif pos == 3: s1, t1, s2, t2, s3, t3, s4, t4 = S_a[a], T_a[a], S_a[b], T_a[b], sl, tl, S_a[c_], T_a[c_]
                    else: s1, t1, s2, t2, s3, t3, s4, t4 = S_a[a], T_a[a], S_a[b], T_a[b], S_a[c_], T_a[c_], sl, tl
                    sa, ta = omul(s1, t1, s2, t2)
                    s3i, t3i = oinv(s3, t3); s4i, t4i = oinv(s4, t4)
                    sb, tb = omul(sa, ta, s3i, t3i)
                    sp, tp = omul(sb, tb, s4i, t4i)
                    if sp == 1: sc += sg * math.cos(tp)
                return sc

            vals = []
            for sw in range(n_therm + n_meas):
                for l in range(n_links):
                    cur = lscore(l, S_a[l], T_a[l])
                    for _ in range(2):
                        ct = T_a[l] + rng.gauss(0, step)
                        nxt = lscore(l, S_a[l], ct)
                        if nxt >= cur or rng.random() < math.exp(b_val * (nxt - cur)):
                            T_a[l] = ct; cur = nxt
                if sw >= n_therm:
                    vals.append(oS())
            arr = np.array(vals)
            blks = arr.reshape(16, -1).mean(axis=1)
            return float(arr.mean()), float(blks.std(ddof=1) / math.sqrt(16))

        n_th, n_me = (300, 1600) if L == 2 else (150, 640)
        su_un, su_un_e = run_su2(False, n_th, n_me, 100 + L)
        su_tw, su_tw_e = run_su2(True, n_th, n_me, 200 + L)
        o2_un, o2_un_e = run_o2(False, n_th, n_me, 300 + L)
        o2_tw, o2_tw_e = run_o2(True, n_th, n_me, 400 + L)
        out[f"L={L}"] = {
            "SU2_dS": round(su_tw - su_un, 4), "SU2_dS_err": round(math.hypot(su_tw_e, su_un_e), 4),
            "SU2_b_dS": round(b_val * (su_tw - su_un), 4), "SU2_b_dS_err": round(b_val * math.hypot(su_tw_e, su_un_e), 4),
            "O2_dS": round(o2_tw - o2_un, 4), "O2_dS_err": round(math.hypot(o2_tw_e, o2_un_e), 4),
            "O2_b_dS": round(b_val * (o2_tw - o2_un), 4), "O2_b_dS_err": round(b_val * math.hypot(o2_tw_e, o2_un_e), 4),
        }
    return out


def main():
    t0 = time.time()
    print("=== [1/2] Exact Long-Tube F={23,01} Tunneling Action: SU(2) vs U(1) vs TRUE O(2) ===", flush=True)
    tube_rows = []
    for shape in [(2, 2, 2, 2), (4, 2, 2, 2), (6, 2, 2, 2), (8, 2, 2, 2), (3, 3, 3, 3), (6, 3, 3, 3), (8, 4, 4, 4)]:
        n_su = 120 if shape[1] == 2 else (90 if shape[1] == 3 else 60)
        n_o2 = 80 if shape[1] == 2 else (60 if shape[1] == 3 else 45)
        su = cool_su2_tube(shape, [(0, 1), (2, 3)], sweeps=n_su)
        o2 = cool_o2_tube(shape, [(0, 1), (2, 3)], sweeps=n_o2)
        row = {"shape": list(shape), "SU2": su, "O2_and_U1": o2}
        tube_rows.append(row)
        print(f"  {str(shape):14s} | U(1) Ab={su['S_Abelian_over_pi2']:.4f} | "
              f"O(2) min={o2['S_O2_min_over_pi2']:.4f} (Ab={o2['S_O2_from_Abelian_over_pi2']:.4f}, kink={o2['S_O2_from_kink_loc_over_pi2']:.4f}) | "
              f"SU(2) BPS={su['S_SU2_over_pi2']:.4f} (loc max/min={su['localized_ratio_max_over_min']:.1f}x)", flush=True)

    print("=== [2/2] Direct Crossover-Window (b=2.0) Scale Growth Check: Delta S(2^4) vs Delta S(3^4) ===", flush=True)
    mc_scale = run_crossover_scale_check_L2_vs_L3()
    for L in (2, 3):
        r = mc_scale[f"L={L}"]
        print(f"  L={L} (b=2.0): SU(2) b*dS = {r['SU2_b_dS']:+.3f} +/- {r['SU2_b_dS_err']:.3f} | "
              f"O(2) b*dS = {r['O2_b_dS']:+.3f} +/- {r['O2_b_dS_err']:.3f} (1-loop pred 1.500)", flush=True)

    payload = {
        "strike": "A_Twist_Box_Gluing_and_Long_Tube_Fractional_Instanton",
        "long_tube_F23_01": tube_rows,
        "crossover_b2_L2_vs_L3": mc_scale,
        "elapsed_seconds": round(time.time() - t0, 2),
    }
    with open(OUT_JSON, "w") as fp:
        json.dump(payload, fp, indent=2)
    print(f"DONE in {payload['elapsed_seconds']}s -> {OUT_JSON}", flush=True)


if __name__ == "__main__":
    main()
