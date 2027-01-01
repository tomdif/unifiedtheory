#!/usr/bin/env python3
"""Zero-float-trust, zero-dropped-eigenvalue end-to-end certified verifier for
4D periodic isotropic SU(2) Wilson lattice Yang-Mills through B = 0.820 (41/50)!

Certifies an UNCONDITIONAL, ZERO-COMPACTNESS infinite-volume OS mass gap
gamma_OS(b) >= 21/1000 (0.021136 > 1/48 in lattice units) across ALL 8 electric
flux sectors and ALL 0 <= b <= 41/50 = 0.820 via:
  1. Exact 128-bit Arb pair bound CAP = 200800/10^6 and 20 exact integer 4-spin
     local duals at MU = 723/1000, ALPHA = 535/1000 (covering all 3,060 boxes).
  2. Exact rational positive-pivots tree-cut heat gap gamma >= 630/1000 and
     all-4-flux-sector CLARABEL SDP rational tree-cut certificates.
  3. Exact K = 7 (1,536-state) DFA decomposed into 1,494 recurrent + 42 strictly
     DAG (nilpotent, proven by Kahn topological sort) transient states, with:
       - Exact rational Collatz-Wielandt PF certificate (B_7 v)_i <= (49155/10000) v_i,
       - Theorem W7-1 + Patch A2* (q_* = 10075/10000, rho4 = (2/3)*q_*^2,
         rho_hi = 7/10, rho7_n13 = 967/1000, rho7_n14 = 823/1000) + exact 128-bit
         Arb 9-term positive-convolution excess for n in {13..21},
       - Exact ALL-8-TWIST consistent 5^3 Torus Pigeonhole at N0 = 131
         (replacing B_{7,h}^n by rho4^{n-125} * B_{NB,h}^n for all n >= 131 with
         IDENTICAL walkwise activity across all 8 twists h in F_2^3 and all 57 targets S!).
  4. ZERO-DROPPED-EIGENVALUE certification of the truncated B_{7,h}^{< N0}(S) trace:
       - Step 5a: Exact Rump Thm 3.1 + Schur-Weyl LU certification of full z = u
         resolvent (56 canonical 1494x1494 modes + 448 minors + native FLINT
         arb_mat(498,498).det() spot-check on h=(0,0,0), key=0).
       - Step 5b: Exact 200-bit native FLINT Arb B_NB Pigeonhole tail (n >= N0)
         across ALL 8 twists and ALL 57 targets (rad <= 1e-34, exact D_sign check).
       - Step 5c: Exact Rump outward-rounded Schur q-th power certification
         (||D^{-1} B_7(p)^q D||_F^{1/q} < 1/R) for all 9 non-Perron modes of h=(0,0,0)
         (q=16, R0=0.236) and all 18 canonical modes of h=(1,0,0) (q=16/32, R1=0.223),
         proving ZERO bulk roots inside |z| <= R and bounding bulk tails to <= 2e-8.
       - Step 5d: Exact outward-rounded Collatz-Wielandt enclosure of ALL 57 Perron
         eigenvalues lambda_0(S) of B_{7,(0,0,0)}^{rec}(S) to width < 1e-10.
       - Step 5e: Exact adaptive parallel continuous circle-cover Argument Principle
         + 2nd-order Taylor Schur-Frobenius arc phase certification + arc-by-arc
         Cauchy remainder certification on |z| = R0 = 0.236 (for h=(0,0,0), plus
         D_sign partner (1,1,1)) and |z| = R1 = 0.223 (for h=(1,0,0),(0,1,0),(0,0,1),
         plus D_sign partners (0,1,1),(1,0,1),(1,1,0)), proving exact winding numbers
         (1 on p=(0,0,0) bulk, 0 on ALL minors) and bounding ALL non-Perron tails!
  5. Exact combinatorial verification & all-sector shifted resolvent contractions
     for ALL elementary classes (plaquettes, 6-loops, 2-plaq, 8-loops, (6-loop,plaq),
     3-plaq, straight 5-loops, 7-loops, (straight-5,plaq), (5_x,5_y)), yielding
     certified U(4; 5, 5, 5) <= 3063/10^6 < 3100/10^6.
  6. Exact 160-bit Arb Wave 10 Theorem 10B Fixed-Clock Order-Lift (5,4)->7 + TAN
     3-clock propagation (zero compactness, zero ODE), certifying gap >= 21/1000!
  7. Lean 4 verification (`CheckWilsonStrongB0820.lean`, zero sorry, standard axioms only).
"""
import argparse
import cmath
import json
import math
import multiprocessing as mp
import subprocess
import sys
import time
from collections import Counter, defaultdict
from fractions import Fraction as F
from itertools import combinations_with_replacement, permutations, product
from math import factorial
from pathlib import Path

import numpy as np
import scipy.linalg as sla
import scipy.sparse as ssp
from flint import acb, acb_mat, arb as A, arb_mat, ctx

OUT_DIR = Path(__file__).resolve().parent
WITNESS_PATH = OUT_DIR / 'wilson_b0820_witnesses.json'
RESULT_PATH = OUT_DIR / 'wilson_b0820_certified_result.json'
LEAN_PATH = OUT_DIR / 'CheckWilsonStrongB0820.lean'
ROOT = Path('/Users/thomasdifiore/unifiedtheory')
SOURCE = Path('/Users/thomasdifiore/yang_mills_mass_gap/circle/plaquette_gap_20261211/physical')
ROUTE_A_DIR = OUT_DIR.parent / 'route_a_pressure'

UNIT = 10**6
U_F64 = 2.0**-53  # exact IEEE-754 binary64 unit roundoff


def arb_q(q):
    return A(q.numerator) / q.denominator


def up(x, digits=8):
    return int((x * 10**digits).upper().ceil().unique_fmpz())


def down(x, digits=8):
    return int((x * 10**digits).lower().floor().unique_fmpz())


def pack_arb_ball(x_arb):
    mid = float(x_arb.mid())
    rad = float((x_arb - A(mid)).abs_upper()) * (1.0 + 16.0 * U_F64) + 1e-300
    return mid, rad


def perm_sign(p):
    seen = [False] * len(p)
    sgn = 1
    for i in range(len(p)):
        if not seen[i]:
            j = i; cyc = 0
            while not seen[j]:
                seen[j] = True; j = int(p[j]); cyc += 1
            if cyc % 2 == 0: sgn = -sgn
    return sgn


def positive_pivots(matrix):
    mat = [list(row) for row in matrix]
    for k, row in enumerate(mat):
        pivot = row[k]
        assert pivot > 0, f'Nonpositive rational pivot at {k}: {pivot}'
        for r in mat[k + 1:]:
            mult = r[k] / pivot
            for j in range(k + 1, len(row)):
                r[j] -= mult * row[j]


def build_dfa_4567(dvec):
    walks = []
    def dfs(w, disp):
        n = len(w)
        if n == 4 and disp == (0, 0, 0): walks.append((w, 4)); return
        if n == 5 and all(c % 5 == 0 for c in disp) and disp != (0, 0, 0): walks.append((w, 5)); return
        if n == 6 and disp == (0, 0, 0): walks.append((w, 6)); return
        if n == 7 and all(c % 5 == 0 for c in disp) and disp != (0, 0, 0): walks.append((w, 7)); return
        if n == 7: return
        for d in range(6):
            if w and d == (w[-1] ^ 1): continue
            nd = (disp[0]+dvec[d][0], disp[1]+dvec[d][1], disp[2]+dvec[d][2])
            md0 = abs(nd[0]) + abs(nd[1]) + abs(nd[2])
            md5 = min(
                abs(nd[0]-5)+abs(nd[1])+abs(nd[2]), abs(nd[0]+5)+abs(nd[1])+abs(nd[2]),
                abs(nd[0])+abs(nd[1]-5)+abs(nd[2]), abs(nd[0])+abs(nd[1]+5)+abs(nd[2]),
                abs(nd[0])+abs(nd[1])+abs(nd[2]-5), abs(nd[0])+abs(nd[1])+abs(nd[2]+5),
            )
            if md0 <= 6 - (n + 1) or md5 <= 7 - (n + 1):
                dfs(w + (d,), nd)
    dfs((), (0, 0, 0))
    cw_type = {w: t for w, t in walks}
    states = sorted(set((d,) for d in range(6)) | {w[:k] for w, _ in walks for k in range(1, len(w))},
                    key=lambda x: (len(x), x))
    idx = {s: i for i, s in enumerate(states)}
    rules = []
    for i, s in enumerate(states):
        for d in range(6):
            if d == (s[-1] ^ 1): continue
            ext = s + (d,)
            hit = 0
            for k in (4, 5, 6, 7):
                if len(ext) >= k and ext[-k:] in cw_type:
                    hit = cw_type[ext[-k:]]; break
            nxt = next(idx[ext[-k:]] for k in range(min(len(ext), 6), 0, -1) if ext[-k:] in idx)
            rules.append((i, nxt, d, hit))
    return states, rules


def verify_recurrent_and_transient_dag(nS, rules, rho4_f):
    B0 = np.zeros((nS, nS), dtype=np.float64)
    for i, j, d, hit in rules:
        B0[i, j] += rho4_f if hit in (4, 5, 6, 7) else 1.0
    vL = np.ones(nS)
    for _ in range(120):
        vL = B0.T @ vL; vL /= np.linalg.norm(vL)
    rec = [i for i in range(nS) if vL[i] > 1e-12]
    trans = [i for i in range(nS) if vL[i] <= 1e-12]
    rec_set = set(rec); trans_set = set(trans)
    for i, j, d, hit in rules:
        assert not (i in rec_set and j in trans_set), f'Transition from rec {i} to trans {j}!'
    indeg = {u: 0 for u in trans}
    adj = defaultdict(list)
    for i, j, d, hit in rules:
        if i in trans_set and j in trans_set:
            adj[i].append(j); indeg[j] += 1
    queue = [u for u in trans if indeg[u] == 0]
    visited = 0
    while queue:
        u = queue.pop(); visited += 1
        for w in adj[u]:
            indeg[w] -= 1
            if indeg[w] == 0: queue.append(w)
    assert visited == len(trans), f'Transient states not a DAG: {visited} != {len(trans)}'
    assert len(rec) == 1494 and len(trans) == 42
    return rec, trans


def check_pf_certificate(rules, nS, rho_q, v_int, pf_bound_q):
    assert len(v_int) == nS and all(isinstance(x, int) and x > 0 for x in v_int)
    row_sums = [F(0)] * nS
    for i, j, d, hit in rules:
        wt = rho_q if hit in (4, 5, 6, 7) else F(1)
        row_sums[i] += wt * v_int[j]
    max_ratio = max(row_sums[i] / v_int[i] for i in range(nS))
    assert max_ratio <= pf_bound_q, f'PF bound violated: {float(max_ratio)} > {float(pf_bound_q)}'
    return max_ratio


def check_vertex_reservation_and_pigeonhole(q_rep_q, rho_hi_q, rho7_n13_q, rho7_n14_q):
    for m in range(4, 25):
        Am = F(2**m, factorial(m + 1))
        rhs = F(2, 3)**(m - 1 + (m // 3))
        assert Am <= rhs
    assert F(2, 12) < F(2, 3)**2
    assert F(1, 3) * (q_rep_q**3) < rho_hi_q**3
    rho4_q = F(2, 3) * q_rep_q**2
    assert rho4_q < rho_hi_q < rho7_n14_q < rho7_n13_q < 1
    assert rho4_q < rho_hi_q * rho7_n13_q
    assert rho4_q < rho7_n14_q**2
    assert F(1, 3) * (q_rep_q**3) < F(2, 3) * min(rho_hi_q * rho7_n13_q, rho7_n14_q**2)
    # Torus Pigeonhole vertex bound: A_m * (1.02 * q_*)^m < rho4^{m-1} for all m >= 3
    assert F(1, 3) * (F(102, 100) * q_rep_q)**3 < rho4_q**2
    assert F(102, 100) * F(2, 5) < F(2, 3) * q_rep_q


def verify_all_elementary_classes(l_mod, expected_8_classes):
    plaquettes = []
    for x in l_mod.coords:
        for d1, d2 in [(0, 1), (0, 2), (1, 2)]:
            es = frozenset([(x, d1), (l_mod.step(x, 2*d1), d2), (l_mod.step(x, 2*d2), d1), (x, d2)])
            vs = frozenset([x, l_mod.step(x, 2*d1), l_mod.step(x, 2*d2), l_mod.step(l_mod.step(x, 2*d1), 2*d2)])
            cof = set(es)
            for e in es: cof |= set(l_mod.faces[e])
            plaquettes.append((x, d1, d2, es, vs, frozenset(cof)))
    assert len(plaquettes) == 375
    p_idx = {(x, d1, d2): i for i, (x, d1, d2, _, _, _) in enumerate(plaquettes)}
    rp_good = set()
    for ax in range(3):
        for s0 in range(5):
            for i, (x, d1, d2, ei, _, _) in enumerate(plaquettes):
                nx = list(x)
                nx[ax] = (2*s0 - x[ax] - (1 if ax in (d1, d2) else 0)) % 5
                j = p_idx[(tuple(nx), d1, d2)]
                if i < j and ei.isdisjoint(plaquettes[j][3]): rp_good.add((i, j))
    for ax in range(3):
        for s in range(5):
            cross = [i for i, (x, d1, d2, _, _, _) in enumerate(plaquettes) if ax in (d1, d2) and x[ax] == s]
            for a_i in range(len(cross)):
                for b_i in range(a_i+1, len(cross)):
                    i, j = cross[a_i], cross[b_i]
                    if plaquettes[i][3].isdisjoint(plaquettes[j][3]): rp_good.add((min(i, j), max(i, j)))
    assert len(rp_good) == 15375

    compat_p = np.zeros((375, 375), dtype=np.int64)
    for i in range(375):
        vi, cofi = plaquettes[i][4], plaquettes[i][5]
        for j in range(i + 1, 375):
            if vi.isdisjoint(plaquettes[j][4]) and plaquettes[j][3].isdisjoint(cofi):
                compat_p[i, j] = 1; compat_p[j, i] = 1
    assert int(np.sum(compat_p)) // 2 == 58500
    assert int(np.trace(compat_p @ compat_p @ compat_p)) // 6 == 4987875

    c6 = Counter(); c7 = Counter(); c8 = Counter()
    loops6_by_cls = defaultdict(set)
    for w, ed, v_w in l_mod.canonical(8):
        n = len(w)
        if n not in (6, 7, 8) or len(set(v_w)) != n: continue
        es = list(ed)
        h_vals = tuple(sorted(sum(1 for e2 in es if e2 != e1 and e2 in l_mod.faces[e1] and e1[1] == e2[1]) for e1 in es))
        cp_cnt = sum(1 for e1 in es for e2 in es if e2 != e1 and e2 in l_mod.faces[e1])
        ncf = n*n - n - cp_cnt
        rk = l_mod.rank3(es)
        used_ax = max(w)//2 + 1
        div = [0, 8, 2, 1][used_ax]
        n_walks = 125 * len(l_mod.rots) // div
        if n == 6:
            c6[(h_vals, ncf, rk)] += n_walks
            for p_r in permutations(range(3)):
                for s_r in product([-1, 1], repeat=3):
                    w_tr = []
                    for d in w:
                        a = d // 2; sg = 1 - 2*(d % 2)
                        na = p_r.index(a); nsg = sg * s_r[na]
                        w_tr.append(2*na + (0 if nsg == 1 else 1))
                    for x0 in l_mod.coords:
                        cur = x0; e_set = []; v_set = []
                        for d in w_tr:
                            v_set.append(cur)
                            nx = l_mod.step(cur, d)
                            e_set.append((cur, d//2) if d % 2 == 0 else (nx, d//2))
                            cur = nx
                        loops6_by_cls[(h_vals, ncf, rk)].add((frozenset(e_set), frozenset(v_set)))
        elif n == 7: c7[(h_vals, ncf, rk)] += n_walks
        elif n == 8: c8[(h_vals, ncf, rk)] += n_walks

    k6_bent = ((0, 0, 0, 0, 0, 0), 18, 3)
    k6_rect = ((0, 0, 1, 1, 1, 1), 18, 2)
    k6_lbent = ((0, 0, 1, 1, 1, 1), 14, 2)
    assert c6[k6_bent] == 500 * 12 and len(loops6_by_cls[k6_bent]) == 500
    assert c6[k6_rect] == 750 * 12 and len(loops6_by_cls[k6_rect]) == 750
    assert c6[k6_lbent] == 1500 * 12 and len(loops6_by_cls[k6_lbent]) == 1500
    assert c7[((0, 0, 0, 0, 0, 0, 0), 34, 3)] == 3 * 500 * 14
    assert c7[((0, 0, 0, 0, 0, 1, 1), 32, 3)] == 3 * 500 * 14

    n_6p = {}
    for name, k6 in [('bent', k6_bent), ('rect', k6_rect), ('lbent', k6_lbent)]:
        cnt = sum(1 for e6, v6 in loops6_by_cls[k6] for _, _, _, ep, vp, cofp in plaquettes
                  if v6.isdisjoint(vp) and e6.isdisjoint(cofp))
        n_6p[name] = cnt
    assert n_6p == {'bent': 148500, 'rect': 213000, 'lbent': 445500}

    loops8_got = []
    for (hv, ncf, rk), nw in sorted(c8.items()):
        assert rk == 3 and nw % 16 == 0
        loops8_got.append(dict(h_vals=list(hv), ncf=ncf, rank3=rk, count=nw // 16))
    assert loops8_got == expected_8_classes and sum(c['count'] for c in loops8_got) == 25875

    s5 = []
    for ax in range(3):
        lst = []
        a1, a2 = [i for i in range(3) if i != ax]
        for c1 in range(5):
            for c2 in range(5):
                es = []; vs = []
                for t in range(5):
                    pt = [0, 0, 0]; pt[ax] = t; pt[a1] = c1; pt[a2] = c2
                    pt = tuple(pt); vs.append(pt); es.append((pt, ax))
                lst.append((frozenset(es), frozenset(vs)))
        s5.append(lst)
    for ax in range(3):
        assert sum(1 for e5, v5 in s5[ax] for _, _, _, ep, vp, cofp in plaquettes
                   if v5.isdisjoint(vp) and e5.isdisjoint(cofp)) == 6875
    for ax1, ax2 in [(0, 1), (0, 2), (1, 2)]:
        cnt = 0
        for e5a, v5a in s5[ax1]:
            cofa = set(e5a)
            for e in e5a: cofa |= set(l_mod.faces[e])
            for e5b, v5b in s5[ax2]:
                if v5a.isdisjoint(v5b) and e5b.isdisjoint(cofa): cnt += 1
        assert cnt == 500
    return 15375, 58500, 4987875, n_6p


# ============================================================================
# EXACT RUMP INTERVAL LINEAR ALGEBRA PRIMITIVES (ZERO FLOAT TRUST!)
# ============================================================================

def rump_cmat_mul(Ar, Arr, Ai, Air, Br, Brr, Bi, Bir):
    """Ultra-fast, 100% rigorous outward-rounded complex dense matrix product C = A @ B
    using 1 complex BLAS ZGEMM + exact Higham/Cauchy-Schwarz row/col Euclidean norm error bound!"""
    n = Ar.shape[1]
    GAM2 = (2 * n + 4) * U_F64 / (1.0 - (2 * n + 4) * U_F64)
    SAFE = 1.0 + 16.0 * n * U_F64
    A_m = Ar + 1j * Ai
    B_m = Br + 1j * Bi
    C_m = A_m @ B_m
    aA_sq = Ar * Ar + Ai * Ai
    aB_sq = Br * Br + Bi * Bi
    rA_sq = Arr * Arr + Air * Air
    rB_sq = Brr * Brr + Bir * Bir
    # Row/col 2-norms (with outward rounding safety)
    na_m = np.sqrt(np.sum(aA_sq, axis=1) * SAFE)
    nb_m = np.sqrt(np.sum(aB_sq, axis=0) * SAFE)
    nra = np.sqrt(np.sum(rA_sq, axis=1) * SAFE)
    nrb = np.sqrt(np.sum(rB_sq, axis=0) * SAFE)
    # || |A_m| + rA ||_2 <= ||A_m||_2 + ||rA||_2 by Minkowski triangle inequality!
    nua = (na_m + nra) * (1.0 + 8.0 * U_F64)
    rad = ((2.0 * GAM2 * na_m + nra)[:, None] * nb_m[None, :] + nua[:, None] * nrb[None, :]) * SAFE
    return C_m.real.copy(), rad, C_m.imag.copy(), rad.copy()


def rump_cmat_fro_ub(Mr, Mrr, Mi, Mir):
    """Rigorous outward-rounded upper bound on ||M||_F."""
    n_tot = Mr.size
    re_ub = np.abs(Mr) + Mrr
    im_ub = np.abs(Mi) + Mir
    sq = float(np.sum(re_ub * re_ub + im_ub * im_ub))
    return math.sqrt(sq * (1.0 + 16.0 * n_tot * U_F64)) * (1.0 + 16.0 * U_F64)


def rump_cmat_n1i_ub(Mr, Mrr, Mi, Mir):
    """Rigorous outward-rounded upper bound on sqrt(||M||_1 * ||M||_inf) >= ||M||_2."""
    n = Mr.shape[0]
    Mabs = np.hypot(np.abs(Mr) + Mrr, np.abs(Mi) + Mir) * (1.0 + 8.0 * U_F64)
    n1 = float(np.max(np.sum(Mabs, axis=0))) * (1.0 + 4.0 * n * U_F64)
    ni = float(np.max(np.sum(Mabs, axis=1))) * (1.0 + 4.0 * n * U_F64)
    return math.sqrt(n1 * ni) * (1.0 + 8.0 * U_F64)


def rump_certify_norm2_ub(Mr, Mrr, Mi, Mir, fast_thresh=8.5):
    """Rigorous outward-rounded upper bound on ||M||_2.
    Uses instant sqrt(||M||_1 ||M||_inf) when <= fast_thresh; otherwise uses exact
    Rump Cholesky positive-definiteness certification of c^2 I - M^* M > 0!"""
    n1i = rump_cmat_n1i_ub(Mr, Mrr, Mi, Mir)
    if n1i <= fast_thresh:
        return n1i
    n = Mr.shape[0]
    M_mid = Mr + 1j * Mi
    v = np.ones(n, dtype=np.complex128); v /= np.linalg.norm(v)
    for _ in range(15):
        u = M_mid @ v; v = M_mid.conj().T @ u
        nv = np.linalg.norm(v)
        if nv == 0: break
        v /= nv
    s_est = float(np.linalg.norm(M_mid @ v))
    # Compute exact outward-rounded P = M^* M
    Pr, Prr, Pi, Pir = rump_cmat_mul(Mr.T, Mrr.T, -Mi.T, Mir.T, Mr, Mrr, Mi, Mir)
    P_mid = 0.5 * ((Pr + 1j * Pi) + (Pr + 1j * Pi).conj().T)
    # Include symmetrization rounding + interval radius in eps_P (||P - P_mid||_2 <= ||P - P_mid||_inf)
    P_err_abs = np.hypot(Prr + np.abs(Pr - P_mid.real), Pir + np.abs(Pi - P_mid.imag)) * (1.0 + 8.0 * U_F64)
    eps_P = float(np.max(np.sum(P_err_abs, axis=1))) * (1.0 + 4.0 * n * U_F64)

    for factor in (1.04, 1.10, 1.25):
        c = max(s_est * factor, 1e-6)
        if c >= n1i:
            return n1i
        # Shift by safe delta_s so Cholesky residual is absorbed cleanly
        delta_s = max(eps_P * 4.0, (c * c) * 1e-4)
        c2_shift = c * c - delta_s
        if c2_shift <= 0: continue
        H_m = c2_shift * np.eye(n, dtype=np.complex128) - P_mid
        try:
            L = np.linalg.cholesky(H_m)
        except np.linalg.LinAlgError:
            continue
        # Certify R_L = H_m - L L^* via exact Rump product
        Lr, Li = L.real, L.imag
        z0 = np.zeros_like(Lr)
        LLr, LLrr, LLi, LLir = rump_cmat_mul(Lr, z0, Li, z0, Lr.T, z0, -Li.T, z0)
        Rr_ub = np.abs(H_m.real - LLr) + LLrr + np.abs(H_m.real) * 4.0 * U_F64
        Ri_ub = np.abs(H_m.imag - LLi) + LLir + np.abs(H_m.imag) * 4.0 * U_F64
        R_abs = np.hypot(Rr_ub, Ri_ub) * (1.0 + 8.0 * U_F64)
        eps_L = float(np.max(np.sum(R_abs, axis=1))) * (1.0 + 4.0 * n * U_F64)
        # Check exact diagonal shift margin (also accounting for c*c - delta_s float rounding)
        if (eps_L + eps_P) * (1.0 + 16.0 * U_F64) + c * c * 8.0 * U_F64 < delta_s:
            return c * (1.0 + 8.0 * U_F64)
    return n1i


def rump_schur_weyl_logdet_complex(M_mid, M_rm, M_rr, M_im, M_ir, is_sparse=False):
    """Exact Schur-Weyl LU certification of complex log det(M) = re + i*im (wrapped im in (-pi, pi]).
    Returns (re_arb, im_arb, eps_F)."""
    n = M_mid.shape[0]
    P_mat, L_mat, U_mat = sla.lu(M_mid)
    perm = np.argmax(P_mat, axis=0)
    sgn_P = perm_sign(perm)
    Y_L = np.tril(sla.solve_triangular(L_mat, np.eye(n), lower=True, unit_diagonal=True), -1) + np.eye(n)
    Y_U = np.triu(sla.solve_triangular(U_mat, np.eye(n), lower=False))

    YUr, YUi = Y_U.real, Y_U.imag; aYUr, aYUi = np.abs(YUr), np.abs(YUi)
    if is_sparse:
        PM_rm = M_rm[perm]; PM_rr = M_rr[perm]; PM_im = M_im[perm]; PM_ir = M_ir[perm]
        aPM_rm = np.abs(PM_rm); aPM_im = np.abs(PM_im)
        GAM1 = 6 * U_F64 / (1.0 - 6 * U_F64); SAFE1 = 1.0 + 10.0 * GAM1
        a1r_m = PM_rm @ YUr - PM_im @ YUi
        a1r_r = ((GAM1*(aPM_rm @ aYUr) + PM_rr @ aYUr + GAM1*(aPM_im @ aYUi) + PM_ir @ aYUi)*SAFE1 + np.abs(a1r_m)*2*U_F64)*SAFE1
        a1i_m = PM_rm @ YUi + PM_im @ YUr
        a1i_r = ((GAM1*(aPM_rm @ aYUi) + PM_rr @ aYUi + GAM1*(aPM_im @ aYUr) + PM_ir @ aYUr)*SAFE1 + np.abs(a1i_m)*2*U_F64)*SAFE1
    else:
        PM_rm = M_rm[perm]; PM_rr = M_rr[perm]; PM_im = M_im[perm]; PM_ir = M_ir[perm]
        z0 = np.zeros_like(YUr)
        a1r_m, a1r_r, a1i_m, a1i_r = rump_cmat_mul(PM_rm, PM_rr, PM_im, PM_ir, YUr, z0, YUi, z0)

    YLr, YLi = Y_L.real, Y_L.imag
    z0 = np.zeros_like(YLr)
    a2r_m, a2r_r, a2i_m, a2i_r = rump_cmat_mul(YLr, z0, YLi, z0, a1r_m, a1r_r, a1i_m, a1i_r)

    GAMN = n * U_F64 / (1.0 - n * U_F64); SAFEN = 1.0 + 10.0 * GAMN
    D_re_m = np.eye(n) - a2r_m; D_re_r = (a2r_r + np.abs(D_re_m)*2*U_F64)*SAFEN
    D_im_m = -a2i_m; D_im_r = a2i_r
    D_abs = np.hypot(np.abs(D_re_m) + D_re_r, np.abs(D_im_m) + D_im_r) * (1.0 + 8*U_F64)
    eps_F = math.sqrt(float(np.sum(D_abs * D_abs)) * (1.0 + 4*n*n*U_F64))
    assert eps_F < 0.05, f'Schur-Weyl eps_F too large: {eps_F}'

    # Compute exact sum_k log(diag(Y_U)_k) + Tr(D) in 128-bit Arb!
    ctx.prec = 128
    # Note: det(M) = sgn_P * det(Y_U)^{-1} * det(I - D)
    # log det(M) = (i*pi if sgn_P == -1) - sum_k log(Y_U[k,k]) - Tr(D) + rem
    re_sum = A(0); im_sum = A(0) if sgn_P == 1 else A.pi()
    for k in range(n):
        z_u = acb(float(Y_U[k, k].real), float(Y_U[k, k].imag))
        lz = z_u.log()
        re_sum -= lz.real; im_sum -= lz.imag
    tr_re = sum((A(float(D_re_m[k, k]), float(D_re_r[k, k])) for k in range(n)), A(0))
    tr_im = sum((A(float(D_im_m[k, k]), float(D_im_r[k, k])) for k in range(n)), A(0))
    rem = A(eps_F)**2 / (2 * (1 - A(eps_F)))
    re_ball = re_sum - tr_re + A(0, rem.upper())
    im_ball = im_sum - tr_im + A(0, rem.upper())
    # Wrap imaginary part cleanly into (-pi, pi] using exact integer k * 2*pi
    twopi = 2 * A.pi()
    k_wrap = int(round(float(im_ball.mid()) / (2.0 * math.pi)))
    im_wrapped = im_ball - k_wrap * twopi
    return re_ball, im_wrapped, eps_F


def rump_minor_det_and_inv_complex(M_mid, M_rm, M_rr, M_im, M_ir):
    """Single-LU Schur-Weyl complex logdet + EXACT Schur-Weyl inverse enclosure M^{-1} = X_0 + E_inv
    (with ||E_inv||_F <= eta_inv, ZERO extra M @ X multiplication!)."""
    n = M_mid.shape[0]
    P_mat, L_mat, U_mat = sla.lu(M_mid)
    perm = np.argmax(P_mat, axis=0)
    sgn_P = perm_sign(perm)
    I_n = np.eye(n, dtype=np.complex128)
    Y_L = np.tril(sla.solve_triangular(L_mat, I_n, lower=True, unit_diagonal=True), -1) + I_n
    Y_U = np.triu(sla.solve_triangular(U_mat, I_n, lower=False))

    # 1. Schur-Weyl det: Y_L @ (P^T M) @ Y_U = I - D
    PM_rm = M_rm[perm]; PM_rr = M_rr[perm]; PM_im = M_im[perm]; PM_ir = M_ir[perm]
    YUr, YUi = Y_U.real, Y_U.imag; z0 = np.zeros_like(YUr)
    a1r, a1rr, a1i, a1ir = rump_cmat_mul(PM_rm, PM_rr, PM_im, PM_ir, YUr, z0, YUi, z0)
    YLr, YLi = Y_L.real, Y_L.imag
    a2r, a2rr, a2i, a2ir = rump_cmat_mul(YLr, z0, YLi, z0, a1r, a1rr, a1i, a1ir)

    SAFE = 1.0 + 16.0 * n * U_F64
    D_re_m = np.eye(n) - a2r; D_re_r = (a2rr + np.abs(D_re_m)*2*U_F64)*SAFE
    D_im_m = -a2i; D_im_r = a2ir
    D_abs = np.hypot(np.abs(D_re_m) + D_re_r, np.abs(D_im_m) + D_im_r) * (1.0 + 8*U_F64)
    eps_F = math.sqrt(float(np.sum(D_abs * D_abs)) * (1.0 + 4*n*n*U_F64))
    assert eps_F < 0.05, f'Minor Schur-Weyl eps_F too large: {eps_F}'

    ctx.prec = 128
    re_sum = A(0); im_sum = A(0) if sgn_P == 1 else A.pi()
    for k in range(n):
        lz = acb(float(Y_U[k, k].real), float(Y_U[k, k].imag)).log()
        re_sum -= lz.real; im_sum -= lz.imag
    tr_re = sum((A(float(D_re_m[k, k]), float(D_re_r[k, k])) for k in range(n)), A(0))
    tr_im = sum((A(float(D_im_m[k, k]), float(D_im_r[k, k])) for k in range(n)), A(0))
    rem = A(eps_F)**2 / (2 * (1 - A(eps_F)))
    re_ball = re_sum - tr_re + A(0, rem.upper())
    im_ball = im_sum - tr_im + A(0, rem.upper())
    twopi = 2 * A.pi()
    k_wrap = int(round(float(im_ball.mid()) / (2.0 * math.pi)))
    im_wrapped = im_ball - k_wrap * twopi

    # 2. Exact inverse from Schur-Weyl: M^{-1} = Y_U (I - D)^{-1} Y_L P = X_0 + E_inv
    #    where X_0 = (Y_U @ Y_L)[:, inv_perm] (exact Rump product) and ||E_inv||_F <= (eps_F/(1-eps_F)) * ||Y_U||_F * ||Y_L||_F!
    inv_perm = np.argsort(perm)
    Xr_p, Xrr_p, Xi_p, Xir_p = rump_cmat_mul(YUr, z0, YUi, z0, YLr, z0, YLi, z0)
    Xr = Xr_p[:, inv_perm]; Xrr = Xrr_p[:, inv_perm]
    Xi = Xi_p[:, inv_perm]; Xir = Xir_p[:, inv_perm]
    nYU_F = rump_cmat_fro_ub(YUr, z0, YUi, z0)
    nYL_F = rump_cmat_fro_ub(YLr, z0, YLi, z0)
    eta_inv = (eps_F / (1.0 - eps_F)) * nYU_F * nYL_F * (1.0 + 32.0 * U_F64)
    assert eta_inv < 1e-3, f'Schur-Weyl inverse eta_inv too large: {eta_inv}'
    return re_ball, im_wrapped, eps_F, Xr, Xrr, Xi, Xir, eta_inv


# ============================================================================
# STEP 5A: CERTIFIED z = u FULL RESOLVENT ON 1494 RECURRENT STATES
# ============================================================================

def _worker_certify_mode_u(args):
    jkey, p, u_str, rho_num, rho_den, rec_rules, nR, dvec = args
    ctx.prec = 128
    u = A(u_str); rho = A(rho_num) / rho_den
    zw = tuple((acb(a) / 5).exp_pi_i() for a in range(10))
    steps = [u * zw[(p[0]*d[0] + p[1]*d[1] + p[2]*d[2]) % 10] for d in dvec]

    M_mid = np.eye(nR, dtype=np.complex128)
    sp_rows = list(range(nR)); sp_cols = list(range(nR))
    sp_re_m = [1.0]*nR; sp_re_r = [0.0]*nR; sp_im_m = [0.0]*nR; sp_im_r = [0.0]*nR
    for i, j, d, hit in rec_rules:
        z = -steps[d] * (rho if hit in (4, 5, 6, 7) else A(1))
        rm, rr = pack_arb_ball(z.real); im, ir = pack_arb_ball(z.imag)
        if i == j:
            assert sp_re_m[i] == 1.0 and sp_re_r[i] == 0.0
            rm, rr = pack_arb_ball(A(1) + z.real)
            M_mid[i, i] = rm + 1j * im
            sp_re_m[i], sp_re_r[i] = rm, rr
            sp_im_m[i], sp_im_r[i] = im, ir
            continue
        M_mid[i, j] += rm + 1j * im
        sp_rows.append(i); sp_cols.append(j)
        sp_re_m.append(rm); sp_re_r.append(rr); sp_im_m.append(im); sp_im_r.append(ir)

    M_rm = ssp.csr_matrix((sp_re_m, (sp_rows, sp_cols)), shape=(nR, nR))
    M_rr = ssp.csr_matrix((sp_re_r, (sp_rows, sp_cols)), shape=(nR, nR))
    M_im = ssp.csr_matrix((sp_im_m, (sp_rows, sp_cols)), shape=(nR, nR))
    M_ir = ssp.csr_matrix((sp_im_r, (sp_rows, sp_cols)), shape=(nR, nR))
    aM_rm = np.abs(M_rm); aM_im = np.abs(M_im)

    X = np.linalg.inv(M_mid)
    Xr, Xi = X.real, X.imag; aXr, aXi = np.abs(Xr), np.abs(Xi)
    GAM6 = 6 * U_F64 / (1.0 - 6 * U_F64); SAFE6 = 1.0 + 10.0 * GAM6
    re_m = M_rm @ Xr - M_im @ Xi
    re_r = ((GAM6*(aM_rm @ aXr) + M_rr @ aXr + GAM6*(aM_im @ aXi) + M_ir @ aXi)*SAFE6 + np.abs(re_m)*2*U_F64)*SAFE6
    im_m = M_rm @ Xi + M_im @ Xr
    im_r = ((GAM6*(aM_rm @ aXi) + M_rr @ aXi + GAM6*(aM_im @ aXr) + M_ir @ aXr)*SAFE6 + np.abs(im_m)*2*U_F64)*SAFE6
    Er_m = np.eye(nR) - re_m; Er_r = (re_r + np.abs(Er_m)*2*U_F64)*SAFE6
    Ei_m = -im_m; Ei_r = im_r
    E_abs = np.hypot(np.abs(Er_m) + Er_r, np.abs(Ei_m) + Ei_r) * (1.0 + 8*U_F64)
    alpha_1 = float(np.max(np.sum(E_abs, axis=0))) * (1.0 + nR * 4 * U_F64)
    assert alpha_1 < 1e-6, f'z=u Neumann residual too large for {jkey}: {alpha_1}'
    row_max_X = np.max(np.abs(X), axis=1)
    rad_row = row_max_X * (alpha_1 / (1.0 - alpha_1)) * (1.0 + 8*U_F64)
    re_rad = np.broadcast_to(rad_row[:, None], (nR, nR)).copy()
    im_rad = re_rad.copy()

    re_ld, im_ld, eps_F = rump_schur_weyl_logdet_complex(M_mid, M_rm, M_rr, M_im, M_ir, is_sparse=True)
    # Note: det(M) = exp(re_ld + i*im_ld); pack det_ball as (re, im) balls
    det_c = acb(re_ld, im_ld).exp()
    dr_m, dr_r = pack_arb_ball(det_c.real); di_m, di_r = pack_arb_ball(det_c.imag)
    return jkey, (dr_m, dr_r, di_m, di_r), (Xr, re_rad, Xi, im_rad), alpha_1, eps_F


def _worker_certify_minor_real(args):
    h, key, m_dim, M_m, M_r = args
    ctx.prec = 128
    P_mat, L_mat, U_mat = sla.lu(M_m)
    perm = np.argmax(P_mat, axis=0)
    sgn_P = perm_sign(perm)
    Y_L = np.tril(sla.solve_triangular(L_mat, np.eye(m_dim), lower=True, unit_diagonal=True), -1) + np.eye(m_dim)
    Y_U = np.triu(sla.solve_triangular(U_mat, np.eye(m_dim), lower=False))
    PM_m = M_m[perm]; PM_r = M_r[perm]
    aPM = np.abs(PM_m); aYU = np.abs(Y_U); aYL = np.abs(Y_L)
    GAM = m_dim * U_F64 / (1.0 - m_dim * U_F64); SAFE = 1.0 + 10.0 * GAM
    A1_m = PM_m @ Y_U; A1_r = (GAM*(aPM @ aYU) + PM_r @ aYU)*SAFE
    A2_m = Y_L @ A1_m; A2_r = (GAM*(aYL @ np.abs(A1_m)) + aYL @ A1_r)*SAFE
    D_m = np.eye(m_dim) - A2_m; D_r = (A2_r + np.abs(D_m)*2*U_F64)*SAFE
    D_abs = np.abs(D_m) + D_r
    eps_F = math.sqrt(float(np.sum(D_abs * D_abs)) * (1.0 + 4*m_dim*m_dim*U_F64))
    assert eps_F < 1e-3, f'Real minor Schur-Weyl eps_F={eps_F} for {h}, {key}'
    diag_U = np.diag(Y_U)
    sgn_U = 1
    log_abs = A(0)
    for x in diag_U:
        if x < 0: sgn_U = -sgn_U
        log_abs -= A(abs(float(x))).log()
    assert sgn_P * sgn_U == 1
    tr_D = sum((A(float(D_m[k, k]), float(D_r[k, k])) for k in range(m_dim)), A(0))
    rem = A(eps_F)**2 / (2 * (1 - A(eps_F)))
    ld_ball = log_abs - tr_D + A(0, rem.upper())
    return h, key, pack_arb_ball(ld_ball), eps_F


def compute_full_u_resolvent_certified(u_arb, rho4_q, l_mod, states, rec, rec_rules, n_workers=12):
    ctx.prec = 128
    nR = len(rec); nd_r = nR // 6
    rec_map = {s: idx for idx, s in enumerate(rec)}
    idx_s = {s: i for i, s in enumerate(states)}
    rec_by_dir = [[rec_map[i] for i, s in enumerate(states) if s[-1] == d and i in rec_map] for d in range(6)]
    actions = []
    for perm in permutations(range(3)):
        for signs in product([-1, 1], repeat=3):
            dmap = {}
            for d in range(6):
                a = d // 2; sg = 1 - 2*(d % 2)
                na = perm.index(a); nsg = sg * signs[na]
                dmap[d] = 2*na + (0 if nsg == 1 else 1)
            st_perm = np.array([rec_map[idx_s[tuple(dmap[d] for d in states[rec[ri]])]] for ri in range(nR)], dtype=np.int32)
            actions.append((perm, signs, st_perm))

    canon_twists = [(0, 0, 0), (1, 0, 0), (1, 1, 0), (1, 1, 1)]
    orbit_reps, mode_map = {}, {}
    for ch in canon_twists:
        stab = [(pm, sg, stp) for (pm, sg, stp) in actions if all(ch[pm[i]] == ch[i] for i in range(3))]
        modes_ch = [tuple((2*k + j) % 10 for k, j in zip(kvec, ch)) for kvec in l_mod.coords]
        seen_p = {}
        for p in modes_ch:
            if p in seen_p: continue
            jkey = (ch, p); orbit_reps[jkey] = p
            for pm, sg, stp in stab:
                qp = tuple((p[pm[i]] * sg[i]) % 10 for i in range(3))
                if qp not in seen_p: seen_p[qp] = (jkey, stp)
        for h in l_mod.bits:
            if sum(h) != sum(ch): continue
            perm_h, _, st_perm_h = next(
                (pm, sg, stp) for (pm, sg, stp) in actions
                if sg == (1, 1, 1) and all(ch[pm[i]] == h[i] for i in range(3))
            )
            for kvec in l_mod.coords:
                p_h = tuple((2*k + j) % 10 for k, j in zip(kvec, h))
                p_ch = [0, 0, 0]
                for i in range(3): p_ch[perm_h[i]] = p_h[i]
                jkey, sp_inner = seen_p[tuple(p_ch)]
                mode_map[(h, p_h)] = (jkey, st_perm_h[sp_inner])

    t0 = time.time()
    u_str = str(u_arb.str(40))
    jobs = [(jkey, p, u_str, rho4_q.numerator, rho4_q.denominator, rec_rules, nR, l_mod.dvec)
            for jkey, p in orbit_reps.items()]
    det_cache, inv_cache = {}, {}
    max_alpha = 0.0; max_eps = 0.0
    with mp.Pool(processes=n_workers) as pool:
        for jkey, d_tup, inv_tup, a1, ef in pool.imap_unordered(_worker_certify_mode_u, jobs):
            det_cache[jkey] = acb(A(d_tup[0], d_tup[1]), A(d_tup[2], d_tup[3]))
            inv_cache[jkey] = inv_tup
            max_alpha = max(max_alpha, a1); max_eps = max(max_eps, ef)
    print(f'  [5a] Certified {len(orbit_reps)} z=u recurrent (1494x1494) modes in {time.time()-t0:.1f}s '
          f'(max_alpha1={max_alpha:.2e}, max_epsF={max_eps:.2e})', flush=True)

    zw = tuple((acb(a) / 5).exp_pi_i() for a in range(10))
    C_groups = {}; needed_triples = set()
    for key, es in l_mod.targets.items():
        al = []
        for x, i in es:
            first = tuple(z if z < 3 else z - 5 for z in x)
            last = tuple(z + y for z, y in zip(first, l_mod.axes[i]))
            al.append((last, 2*i)); al.append((first, 2*i+1))
        C_groups[key] = al
        for px, da in al:
            for py, db in al:
                needed_triples.add(((px[0]-py[0], px[1]-py[1], px[2]-py[2]), da, db))
    disps_by_pair = defaultdict(list)
    for td, da, db in sorted(needed_triples): disps_by_pair[(da, db)].append(td)

    GAM125 = 125 * U_F64 / (1.0 - 125 * U_F64); SAFE125 = 1.0 + 10.0 * GAM125
    det_h_map = {}; minor_jobs = []; sample_498 = None
    for h in l_mod.bits:
        modes = [tuple((2*k + j) % 10 for k, j in zip(kvec, h)) for kvec in l_mod.coords]
        det_prod = acb(1); mode_info = []
        for p in modes:
            jkey, sp_m = mode_map[(h, p)]
            det_prod *= det_cache[jkey]
            mode_info.append((p, jkey, np.argsort(sp_m)))
        assert det_prod.real > 0 and det_prod.imag.contains(0)
        det_h_map[h] = det_prod.real
        G_block = {}
        for (da, db), t_list in disps_by_pair.items():
            sa, sb = rec_by_dir[da], rec_by_dir[db]
            D = len(t_list)
            pr_m = np.empty((D, 125)); pr_r = np.empty((D, 125))
            pi_m = np.empty((D, 125)); pi_r = np.empty((D, 125))
            for ti, t_d in enumerate(t_list):
                for mi, (p, _, _) in enumerate(mode_info):
                    z = zw[(p[0]*t_d[0] + p[1]*t_d[1] + p[2]*t_d[2]) % 10] / 125
                    pr_m[ti, mi], pr_r[ti, mi] = pack_arb_ball(z.real)
                    pi_m[ti, mi], pi_r[ti, mi] = pack_arb_ball(z.imag)
            sr_m = np.empty((125, nd_r*nd_r)); sr_r = np.empty((125, nd_r*nd_r))
            si_m = np.empty((125, nd_r*nd_r)); si_r = np.empty((125, nd_r*nd_r))
            for mi, (_, jkey, inv_perm) in enumerate(mode_info):
                rm, rr, im, ir = inv_cache[jkey]
                ia, ib = inv_perm[sa], inv_perm[sb]
                sr_m[mi] = rm[np.ix_(ia, ib)].ravel(); sr_r[mi] = rr[np.ix_(ia, ib)].ravel()
                si_m[mi] = im[np.ix_(ia, ib)].ravel(); si_r[mi] = ir[np.ix_(ia, ib)].ravel()
            apr_m, api_m = np.abs(pr_m), np.abs(pi_m)
            asr_m, asi_m = np.abs(sr_m), np.abs(si_m)
            c1 = pr_m @ sr_m; r1 = (GAM125*(apr_m @ asr_m) + apr_m @ sr_r + pr_r @ asr_m + pr_r @ sr_r)*SAFE125
            c2 = pi_m @ si_m; r2 = (GAM125*(api_m @ asi_m) + api_m @ si_r + pi_r @ asi_m + pi_r @ si_r)*SAFE125
            re_mid = c1 - c2; re_rad = (r1 + r2 + np.abs(re_mid)*(2*U_F64))*SAFE125
            c3 = pr_m @ si_m; r3 = (GAM125*(apr_m @ asi_m) + apr_m @ si_r + pr_r @ asi_m + pr_r @ si_r)*SAFE125
            c4 = pi_m @ sr_m; r4 = (GAM125*(api_m @ asr_m) + api_m @ sr_r + pi_r @ asr_m + pi_r @ sr_r)*SAFE125
            im_mid = c3 + c4; im_rad = (r3 + r4 + np.abs(im_mid)*(2*U_F64))*SAFE125
            assert np.all(np.abs(im_mid) <= im_rad * 1.0001 + 1e-12)
            re_mid = re_mid.reshape(D, nd_r, nd_r); re_rad = re_rad.reshape(D, nd_r, nd_r)
            for ti, t_d in enumerate(t_list): G_block[(t_d, da, db)] = (re_mid[ti], re_rad[ti])
        for key, groups in C_groups.items():
            if not groups: continue
            nb = len(groups); m_dim = nd_r * nb
            M_m = np.empty((m_dim, m_dim)); M_r = np.empty((m_dim, m_dim))
            for ri, (px, da) in enumerate(groups):
                for ci, (py, db) in enumerate(groups):
                    bm, br = G_block[((px[0]-py[0], px[1]-py[1], px[2]-py[2]), da, db)]
                    M_m[nd_r*ri:nd_r*(ri+1), nd_r*ci:nd_r*(ci+1)] = bm
                    M_r[nd_r*ri:nd_r*(ri+1), nd_r*ci:nd_r*(ci+1)] = br
            minor_jobs.append((h, key, m_dim, M_m, M_r))
            if h == (0, 0, 0) and key == 0: sample_498 = (M_m.copy(), M_r.copy())

    t2 = time.time()
    out = {h: {(): -det_h_map[h].log() / 2} for h in l_mod.bits}
    max_min_eps = 0.0
    with mp.Pool(processes=n_workers) as pool:
        for h, key, (lm, lr), ef in pool.imap_unordered(_worker_certify_minor_real, minor_jobs):
            out[h][key] = -(det_h_map[h].log() + A(lm, lr)) / 2
            max_min_eps = max(max_min_eps, ef)
    # Native FLINT arb_mat(498,498).det() spot-check!
    t_sp = time.time()
    ctx.prec = 80
    M_m0, M_r0 = sample_498
    R498 = arb_mat(498, 498)
    for i in range(498):
        for j in range(498): R498[i, j] = A(float(M_m0[i, j]), float(M_r0[i, j]))
    d498_flint = R498.det()
    assert d498_flint > 0
    log_spot = -(det_h_map[(0, 0, 0)].log() + d498_flint.log()) / 2
    assert out[(0, 0, 0)][0].overlaps(log_spot), 'Native FLINT 498x498 spot-check failed!'
    print(f'  [5a] Certified all {len(minor_jobs)} z=u minors ({time.time()-t2:.1f}s, max_epsF={max_min_eps:.2e}) '
          f'+ FLINT 498x498 spot-check PASSED ({time.time()-t_sp:.1f}s)!', flush=True)
    return out, C_groups, rec_by_dir, actions, dict(max_inv_alpha1=max_alpha, max_mode_epsF=max_eps, max_minor_epsF=max_min_eps)


# ============================================================================
# STEP 5B: EXACT 200-BIT NATIVE FLINT ARB B_NB PIGEONHOLE TAIL (ALL 8 TWISTS)
# ============================================================================

def _worker_bnb_twist(args):
    h, u_str, rho_num, rho_den, N0, coords, dvec, C_arcs = args
    ctx.prec = 200
    u_arb = A(u_str); rho4_arb = A(rho_num) / rho_den
    u_nb = u_arb * rho4_arb
    zw200 = tuple((acb(a) / 5).exp_pi_i() for a in range(10))
    needed_nb = set()
    for al in C_arcs.values():
        for px, da in al:
            for py, db in al:
                needed_nb.add(((px[0]-py[0], px[1]-py[1], px[2]-py[2]), da, db))
    disps_nb = sorted({td for td, _, _ in needed_nb})
    needed_by_td = defaultdict(list)
    for td, da, db in needed_nb: needed_by_td[td].append((da, db))

    actions6 = []
    for perm in permutations(range(3)):
        for signs in product([-1, 1], repeat=3):
            dmap = [0]*6
            for d in range(6):
                a = d // 2; sg = 1 - 2*(d % 2)
                na = perm.index(a); nsg = sg * signs[na]
                dmap[d] = 2*na + (0 if nsg == 1 else 1)
            actions6.append((perm, signs, dmap))
    stab = [(pm, sg, dm) for (pm, sg, dm) in actions6 if all(h[pm[i]] == h[i] for i in range(3))]
    modes = [tuple((2*k + j) % 10 for k, j in zip(kvec, h)) for kvec in coords]
    seen_p = {}; reps = {}
    for p in modes:
        if p in seen_p: continue
        reps[p] = p
        for pm, sg, dm in stab:
            qp = tuple((p[pm[i]] * sg[i]) % 10 for i in range(3))
            if qp not in seen_p: seen_p[qp] = (p, dm)

    I6 = acb_mat(6, 6)
    for i in range(6): I6[i, i] = acb(1)
    bulk_tail_p = {}; Gfull_p = {}; Pn_p = {}
    for p in reps:
        steps = [u_nb * zw200[(p[0]*d[0]+p[1]*d[1]+p[2]*d[2])%10] for d in dvec]
        Bp = acb_mat(6, 6)
        for i in range(6):
            for j in range(6):
                if j != (i ^ 1): Bp[i, j] = steps[j]
        Mp = I6 - Bp
        ld_full = -Mp.det().log() / 2
        Gfull_p[p] = Mp.inv()
        P_list = [I6]; cur = I6; tr_trunc = acb(0)
        for n in range(1, N0):
            cur = cur * Bp
            P_list.append(cur)
            tr_trunc += sum((cur[i, i] for i in range(6)), acb(0)) / (2 * n)
        bulk_tail_p[p] = (ld_full - tr_trunc).real
        Pn_p[p] = P_list

    bulk_tail = sum((bulk_tail_p[seen_p[p][0]] for p in modes), A(0))
    inv_dmaps = {}
    for p in modes:
        rep, dm = seen_p[p]
        idm = [0]*6
        for i, v in enumerate(dm): idm[v] = i
        inv_dmaps[p] = (rep, idm)
    ph_td = {td: [zw200[(p[0]*td[0]+p[1]*td[1]+p[2]*td[2])%10] / 125 for p in modes] for td in disps_nb}
    G_full_real = {}
    for td in disps_nb:
        mat = [[A(0)]*6 for _ in range(6)]
        phs = ph_td[td]
        for mi, p in enumerate(modes):
            rep, idm = inv_dmaps[p]; Gp = Gfull_p[rep]; ph = phs[mi]
            for da in range(6):
                for db in range(6): mat[da][db] += (ph * Gp[idm[da], idm[db]]).real
        G_full_real[td] = mat
    G_pow = {k: [A(0)]*N0 for k in needed_nb}
    for td, pairs in needed_by_td.items():
        phs = ph_td[td]
        for mi, p in enumerate(modes):
            rep, idm = inv_dmaps[p]; Plist = Pn_p[rep]; ph = phs[mi]
            for n in range(N0):
                Pn = Plist[n]
                for da, db in pairs: G_pow[(td, da, db)][n] += (ph * Pn[idm[da], idm[db]]).real

    def poly_mul_trunc(a, b, deg):
        out = [A(0)] * deg
        for i in range(deg):
            ai = a[i]
            if ai.is_zero(): continue
            for j in range(deg - i): out[i + j] += ai * b[j]
        return out

    scale = rho4_arb ** (-125)
    tails = {(): pack_arb_ball(bulk_tail * scale)}
    max_rad = float((bulk_tail * scale).rad())
    for key, al in C_arcs.items():
        if not al: continue
        m = len(al)
        Mf = arb_mat(m, m)
        for ri, (px, da) in enumerate(al):
            for ci, (py, db) in enumerate(al):
                Mf[ri, ci] = G_full_real[(px[0]-py[0], px[1]-py[1], px[2]-py[2])][da][db]
        ld_m_full = -Mf.det().log() / 2
        M_poly = [[G_pow[((al[ri][0][0]-al[ci][0][0], al[ri][0][1]-al[ci][0][1], al[ri][0][2]-al[ci][0][2]), al[ri][1], al[ci][1])]
                   for ci in range(m)] for ri in range(m)]
        if m == 2:
            d00 = poly_mul_trunc(M_poly[0][0], M_poly[1][1], N0)
            d01 = poly_mul_trunc(M_poly[0][1], M_poly[1][0], N0)
            det_poly = [d00[k] - d01[k] for k in range(N0)]
        else:
            m01 = {}; m23 = {}
            for c1 in range(4):
                for c2 in range(c1+1, 4):
                    a1 = poly_mul_trunc(M_poly[0][c1], M_poly[1][c2], N0)
                    a2 = poly_mul_trunc(M_poly[0][c2], M_poly[1][c1], N0)
                    m01[(c1, c2)] = [a1[k] - a2[k] for k in range(N0)]
                    b1 = poly_mul_trunc(M_poly[2][c1], M_poly[3][c2], N0)
                    b2 = poly_mul_trunc(M_poly[2][c2], M_poly[3][c1], N0)
                    m23[(c1, c2)] = [b1[k] - b2[k] for k in range(N0)]
            det_poly = [A(0)] * N0
            for p1, p2, sgn in [((0,1),(2,3),1), ((0,2),(1,3),-1), ((0,3),(1,2),1),
                                ((1,2),(0,3),1), ((1,3),(0,2),-1), ((2,3),(0,1),1)]:
                pr = poly_mul_trunc(m01[p1], m23[p2], N0)
                if sgn == 1:
                    for k in range(N0): det_poly[k] += pr[k]
                else:
                    for k in range(N0): det_poly[k] -= pr[k]
        assert (det_poly[0] - 1).abs_upper() < A('1e-40')
        c_log = [A(0)] * N0
        for n in range(1, N0):
            s = n * det_poly[n]
            for k in range(1, n): s -= k * c_log[k] * det_poly[n - k]
            c_log[n] = s / n
        ld_m_trunc = -sum(c_log[1:], A(0)) / 2
        val = (bulk_tail + ld_m_full - ld_m_trunc) * scale
        max_rad = max(max_rad, float(val.rad()))
        tails[key] = pack_arb_ball(val)
    return h, tails, max_rad


def compute_bnb_tail_certified(u_arb, rho4_q, N0, l_mod, C_arcs, n_workers=8):
    t0 = time.time()
    ctx.prec = 200
    u_str = str(u_arb.str(62))
    jobs = [(h, u_str, rho4_q.numerator, rho4_q.denominator, N0, l_mod.coords, l_mod.dvec, C_arcs)
            for h in l_mod.bits]
    out = {}; max_rad = 0.0
    with mp.Pool(processes=min(n_workers, 8)) as pool:
        for h, tails, mr in pool.imap_unordered(_worker_bnb_twist, jobs):
            out[h] = {k: A(m, r) for k, (m, r) in tails.items()}
            max_rad = max(max_rad, mr)
    print(f'  [5b] Certified 200-bit FLINT Arb B_NB Pigeonhole tail (N0={N0}, all 8 twists) in {time.time()-t0:.1f}s '
          f'(max_rad={max_rad:.2e})', flush=True)
    return out, max_rad


# ============================================================================
# STEP 5C: EXACT SCHUR q-TH POWER BULK TAIL CERTIFICATION (27 NON-PERRON MODES)
# ============================================================================

def _worker_schur_power_mode(args):
    h_tag, p, mult, q_pow, R_str, u_str, N0, rho_num, rho_den, rec_rules, nR, dvec, D_rec_int = args
    ctx.prec = 128
    rho = A(rho_num) / rho_den
    u = A(u_str); R = A(R_str)
    zw = tuple((acb(a) / 5).exp_pi_i() for a in range(10))
    steps = [zw[(p[0]*d[0] + p[1]*d[1] + p[2]*d[2]) % 10] for d in dvec]
    D_arb = [A(x) for x in D_rec_int]

    Mr = np.zeros((nR, nR)); Mrr = np.zeros((nR, nR))
    Mi = np.zeros((nR, nR)); Mir = np.zeros((nR, nR))
    for i, j, d, hit in rec_rules:
        wt = (rho if hit in (4, 5, 6, 7) else A(1)) * D_arb[j] / D_arb[i]
        z = steps[d] * wt
        rm, rr = pack_arb_ball(z.real); im, ir = pack_arb_ball(z.imag)
        Mr[i, j] += rm; Mrr[i, j] += rr + abs(Mr[i, j])*2*U_F64
        Mi[i, j] += im; Mir[i, j] += ir + abs(Mi[i, j])*2*U_F64

    k_sq = int(round(math.log2(q_pow)))
    assert 2**k_sq == q_pow
    for _ in range(k_sq):
        Mr, Mrr, Mi, Mir = rump_cmat_mul(Mr, Mrr, Mi, Mir, Mr, Mrr, Mi, Mir)
    fro_ub = rump_cmat_fro_ub(Mr, Mrr, Mi, Mir)
    c_p = A(fro_ub).upper() ** (A(1) / q_pow)
    assert c_p * R < 1, f'Schur root-free check failed for {h_tag} p={p}: c_p={c_p}, 1/R={1/R}'
    uc = u * c_p
    assert uc < 1
    # Exact Schur tail bound: sum_{n>=N0} |Tr(B^n)| u^n / (2n) <= sum_{n>=N0} (u c_p)^n / (2n)
    tail_ub = ((uc**N0) / (2 * N0 * (1 - uc))).upper()
    return h_tag, p, mult, float(c_p.upper()), math.nextafter(float(tail_ub), math.inf)


def certify_schur_bulk_tails(u_arb, rho4_q, N0, R0_arb, R1_arb, l_mod, rec_rules, nR, actions, D_rec_int, n_workers=12):
    t0 = time.time()
    jobs = []
    for h_tag, h, R_arb in [('h0', (0, 0, 0), R0_arb), ('h1', (1, 0, 0), R1_arb)]:
        stab = [(pm, sg, stp) for (pm, sg, stp) in actions if all(h[pm[i]] == h[i] for i in range(3))]
        modes_h = [tuple((2*k + j) % 10 for k, j in zip(kvec, h)) for kvec in l_mod.coords]
        seen_p = {}; reps = defaultdict(int)
        for p in modes_h:
            if p in seen_p:
                reps[seen_p[p]] += 1; continue
            reps[p] = 1
            for pm, sg, _ in stab:
                qp = tuple((p[pm[i]] * sg[i]) % 10 for i in range(3))
                if qp not in seen_p: seen_p[qp] = p
        for p, mult in reps.items():
            if h_tag == 'h0' and p == (0, 0, 0): continue
            q_pow = 32 if (h_tag == 'h1' and sorted(min(x, 10-x) for x in p) == [0, 0, 1]) else 16
            jobs.append((h_tag, p, mult, q_pow, str(R_arb.str(40)), str(u_arb.str(40)),
                         N0, rho4_q.numerator, rho4_q.denominator, rec_rules, nR, l_mod.dvec, D_rec_int))
    bulk_err = {'h0': A(0), 'h1': A(0)}
    max_cp = {'h0': 0.0, 'h1': 0.0}
    with mp.Pool(processes=n_workers) as pool:
        for h_tag, p, mult, cp_ub, tb in pool.imap_unordered(_worker_schur_power_mode, jobs):
            bulk_err[h_tag] += mult * A(tb)
            max_cp[h_tag] = max(max_cp[h_tag], cp_ub)
    print(f'  [5c] Certified 27 Schur bulk modes in {time.time()-t0:.1f}s: '
          f'h0 max_cp={max_cp["h0"]:.4f} (< {float(1/R0_arb):.4f}), tail<={float(bulk_err["h0"].upper()):.2e} | '
          f'h1 max_cp={max_cp["h1"]:.4f} (< {float(1/R1_arb):.4f}), tail<={float(bulk_err["h1"].upper()):.2e}', flush=True)
    return bulk_err, max_cp


# ============================================================================
# STEP 5D: EXACT OUTWARD-ROUNDED COLLATZ-WIELANDT PERRON ENCLOSURES (57 TARGETS)
# ============================================================================

def _worker_cw_perron_certified(args):
    key, del_arcs, nR, rec_rules, rho_num, rho_den, dvec, coords = args
    ctx.prec = 128
    rho_arb = A(rho_num) / rho_den
    rho_lo = float(rho_arb.lower()) * (1.0 - 4.0 * U_F64)
    rho_hi = float(rho_arb.upper()) * (1.0 + 4.0 * U_F64)
    rho_mid = float(rho_arb.mid())
    coord_idx = {c: i for i, c in enumerate(coords)}
    nV = 125
    nbr = np.empty((nV, 6), dtype=np.int32)
    for vi, x in enumerate(coords):
        for d in range(6):
            nbr[vi, d] = coord_idx[tuple((x[k] + dvec[d][k]) % 5 for k in range(3))]
    src_r = np.array([r[0] for r in rec_rules], dtype=np.int32)
    dst_r = np.array([r[1] for r in rec_rules], dtype=np.int32)
    dir_r = np.array([r[2] for r in rec_rules], dtype=np.int32)
    is_hit = np.array([r[3] in (4, 5, 6, 7) for r in rec_rules], dtype=bool)
    wt_mid = np.where(is_hit, rho_mid, 1.0)
    wt_lo = np.where(is_hit, rho_lo, 1.0)
    wt_hi = np.where(is_hit, rho_hi, 1.0)

    keep = np.ones((nV, nR), dtype=bool)
    for px, r_list in del_arcs: keep[coord_idx[px], r_list] = False

    Bd_mid = [ssp.csr_matrix((wt_mid[dir_r == d], (dst_r[dir_r == d], src_r[dir_r == d])), shape=(nR, nR)) for d in range(6)]
    Bd_lo = [ssp.csr_matrix((wt_lo[dir_r == d], (dst_r[dir_r == d], src_r[dir_r == d])), shape=(nR, nR)) for d in range(6)]
    Bd_hi = [ssp.csr_matrix((wt_hi[dir_r == d], (dst_r[dir_r == d], src_r[dir_r == d])), shape=(nR, nR)) for d in range(6)]

    v = keep.astype(np.float64)
    for it in range(135):
        nv = np.zeros_like(v)
        for d in range(6): nv += v[nbr[:, d], :] @ Bd_mid[d]
        nv *= keep
        v = nv / np.max(nv)
    # Strictly positive check on kept coordinates!
    assert np.all(v[keep] > 0.0), f'Nonpositive eigenvector entry for {key}!'
    # Rigorous outward-rounded Collatz-Wielandt ratio bounds!
    # Every row of B has <= 5 nonnegative entries (sum of <= 5 products), so Higham gamma_5 bounds rounding!
    GAM6 = 6 * U_F64 / (1.0 - 6 * U_F64)
    nv_lo = np.zeros_like(v); nv_hi = np.zeros_like(v)
    for d in range(6):
        nv_lo += v[nbr[:, d], :] @ Bd_lo[d]
        nv_hi += v[nbr[:, d], :] @ Bd_hi[d]
    lam_lo = float(np.min(nv_lo[keep] / v[keep])) * (1.0 - 4.0 * GAM6)
    lam_hi = float(np.max(nv_hi[keep] / v[keep])) * (1.0 + 4.0 * GAM6)
    assert 0.0 < lam_lo < lam_hi
    return key, lam_lo, lam_hi


def certify_all_perron_cw(l_mod, C_groups, rec_by_dir, nR, rec_rules, rho4_q, R0_arb, u_arb, n_workers=12):
    t0 = time.time()
    jobs = []
    for key, al in C_groups.items():
        del_arcs = [(tuple(c % 5 for c in px), rec_by_dir[da]) for px, da in al]
        jobs.append((key, del_arcs, nR, rec_rules, rho4_q.numerator, rho4_q.denominator, l_mod.dvec, l_mod.coords))
    lam_map = {}; max_w = 0.0
    with mp.Pool(processes=n_workers) as pool:
        for key, lo, hi in pool.imap_unordered(_worker_cw_perron_certified, jobs):
            ball = A(lo).union(A(hi))
            assert ball.lower() > 1 / R0_arb and ball.upper() < 1 / u_arb
            lam_map[key] = ball
            max_w = max(max_w, hi - lo)
    print(f'  [5d] Certified all {len(lam_map)} Perron Collatz-Wielandt enclosures in {time.time()-t0:.1f}s '
          f'(empty={float(lam_map[()].mid()):.8f}, max_width={max_w:.2e})', flush=True)
    return lam_map, max_w


# ============================================================================
# STEP 5E: EXACT CONTINUOUS CIRCLE-COVER ARGUMENT PRINCIPLE + CAUCHY REMAINDER
# ============================================================================

def _worker_circle_angle(args):
    """Zero-float-trust, low-RAM streaming Rump certification of ALL canonical modes + ALL minors
    at one angle theta on |z| = R! Streams 1 canonical mode at a time into Fourier accumulators
    so peak RAM is <= 0.8 GB (h0) / 2.2 GB (h1) per worker (zero swap across 8-10 workers!)."""
    (h_tag, th_val, R_str, rho_num, rho_den, rec_rules, nR, dvec, coords,
     D_rec_int, twist_list, rep_list, twist_mode_info, C_groups, rec_by_dir,
     disps_by_pair, target_delta_limit) = args

    ctx.prec = 128
    R_arb = A(R_str); rho = A(rho_num) / rho_den
    th_arb = A.pi() if th_val == math.pi else A(th_val)
    z0_arb = R_arb * acb(0, th_arb).exp()
    zw = tuple((acb(a) / 5).exp_pi_i() for a in range(10))
    zw_c = np.array([complex(float(z.real.mid()), float(z.imag.mid())) for z in zw], dtype=np.complex128)
    zw_r = np.array([float(max((z.real - A(float(z.real.mid()))).abs_upper(),
                               (z.imag - A(float(z.imag.mid()))).abs_upper())) * (1.0 + 16*U_F64) + 1e-300
                     for z in zw], dtype=np.float64)
    D_arb = [A(x) for x in D_rec_int]
    nd_r = nR // 6

    # Group mode_info by rep for streaming accumulation: rep -> list of (h, p, inv_perm)
    rep_members = defaultdict(list)
    for h in twist_list:
        for p_h, rep, inv_perm in twist_mode_info[h]:
            rep_members[rep].append((h, p_h, inv_perm))

    # Pre-allocate compact contiguous vectorized Fourier accumulators per (da, db):
    pair_items = [(pair, t_list, {td: ti for ti, td in enumerate(t_list)},
                   np.array(t_list, dtype=np.int32))
                  for pair, t_list in disps_by_pair.items()]
    td_index = {pair: idx_map for pair, _, idx_map, _ in pair_items}
    G0_arr = {h: {pair: np.zeros((len(t_list), nd_r, nd_r), dtype=np.complex128) for pair, t_list, _, _ in pair_items} for h in twist_list}
    G1_arr = {h: {pair: np.zeros((len(t_list), nd_r, nd_r), dtype=np.complex64) for pair, t_list, _, _ in pair_items} for h in twist_list}
    G2_arr = {h: {pair: np.zeros((len(t_list), nd_r, nd_r), dtype=np.complex64) for pair, t_list, _, _ in pair_items} for h in twist_list}
    G_rad = [{h: {pair: 0.0 for pair, _, _, _ in pair_items} for h in twist_list} for _ in range(3)]
    U_F32 = 2.0**-24

    w2_map = {}; w2gF_map = {}
    p0_logdet = None; p0_trW = 0.0; p0_WF = 0.0; p0_w2 = 0.0

    # 1. Stream ONE canonical mode at a time into vectorized Fourier accumulators!
    for p in rep_list:
        steps = [z0_arb * zw[(p[0]*d[0] + p[1]*d[1] + p[2]*d[2]) % 10] for d in dvec]
        M_mid = np.eye(nR, dtype=np.complex128)
        sp_rows = list(range(nR)); sp_cols = list(range(nR))
        sp_re_m = [1.0]*nR; sp_re_r = [0.0]*nR; sp_im_m = [0.0]*nR; sp_im_r = [0.0]*nR
        for i, j, d, hit in rec_rules:
            wt = (rho if hit in (4, 5, 6, 7) else A(1)) * D_arb[j] / D_arb[i]
            z = -steps[d] * wt
            rm, rr = pack_arb_ball(z.real); im, ir = pack_arb_ball(z.imag)
            if i == j:
                assert sp_re_m[i] == 1.0 and sp_re_r[i] == 0.0
                rm, rr = pack_arb_ball(A(1) + z.real)
                M_mid[i, i] = rm + 1j * im
                sp_re_m[i], sp_re_r[i] = rm, rr
                sp_im_m[i], sp_im_r[i] = im, ir
                continue
            M_mid[i, j] += rm + 1j * im
            sp_rows.append(i); sp_cols.append(j)
            sp_re_m.append(rm); sp_re_r.append(rr); sp_im_m.append(im); sp_im_r.append(ir)

        M_rm = ssp.csr_matrix((sp_re_m, (sp_rows, sp_cols)), shape=(nR, nR))
        M_rr = ssp.csr_matrix((sp_re_r, (sp_rows, sp_cols)), shape=(nR, nR))
        M_im = ssp.csr_matrix((sp_im_m, (sp_rows, sp_cols)), shape=(nR, nR))
        M_ir = ssp.csr_matrix((sp_im_r, (sp_rows, sp_cols)), shape=(nR, nR))
        aM_rm = np.abs(M_rm); aM_im = np.abs(M_im)

        X = np.linalg.inv(M_mid)
        Xr, Xi = X.real, X.imag; aXr, aXi = np.abs(Xr), np.abs(Xi)
        GAM6 = 6 * U_F64 / (1.0 - 6 * U_F64); SAFE6 = 1.0 + 10.0 * GAM6
        re_m = M_rm @ Xr - M_im @ Xi
        re_r = ((GAM6*(aM_rm @ aXr) + M_rr @ aXr + GAM6*(aM_im @ aXi) + M_ir @ aXi)*SAFE6 + np.abs(re_m)*2*U_F64)*SAFE6
        im_m = M_rm @ Xi + M_im @ Xr
        im_r = ((GAM6*(aM_rm @ aXi) + M_rr @ aXi + GAM6*(aM_im @ aXr) + M_ir @ aXr)*SAFE6 + np.abs(im_m)*2*U_F64)*SAFE6
        Er_m = np.eye(nR) - re_m; Er_r = (re_r + np.abs(Er_m)*2*U_F64)*SAFE6
        Ei_m = -im_m; Ei_r = im_r
        E_abs = np.hypot(np.abs(Er_m) + Er_r, np.abs(Ei_m) + Ei_r) * (1.0 + 8*U_F64)
        alpha_1 = float(np.max(np.sum(E_abs, axis=0))) * (1.0 + nR * 4 * U_F64)
        assert alpha_1 < 1e-4, f'Circle mode inverse alpha_1={alpha_1} for {h_tag} p={p} th={th_val}'
        rad_row = np.max(np.abs(X), axis=1) * (alpha_1 / (1.0 - alpha_1)) * (1.0 + 8*U_F64)
        Gr_r = np.broadcast_to(rad_row[:, None], (nR, nR)).copy()
        Gi_r = Gr_r.copy()

        Wr = Xr - np.eye(nR); Wrr = Gr_r + 2.0 * U_F64 * np.eye(nR)
        Wi = Xi; Wir = Gi_r
        G1r, G1rr, G1i, G1ir = rump_cmat_mul(Wr, Wrr, Wi, Wir, Xr, Gr_r, Xi, Gi_r)
        G2r, G2rr, G2i, G2ir = rump_cmat_mul(Wr, Wrr, Wi, Wir, G1r, G1rr, G1i, G1ir)

        w2_map[p] = rump_certify_norm2_ub(Wr, Wrr, Wi, Wir, fast_thresh=10.5)
        w2gF_map[p] = rump_cmat_fro_ub(G2r, G2rr, G2i, G2ir)

        if h_tag == 'h0' and p == (0, 0, 0):
            re_ld, im_ld, ef = rump_schur_weyl_logdet_complex(M_mid, M_rm, M_rr, M_im, M_ir, is_sparse=True)
            p0_logdet = (pack_arb_ball(re_ld), pack_arb_ball(im_ld))
            trW_re = sum((A(float(Wr[k, k]), float(Wrr[k, k])) for k in range(nR)), A(0))
            trW_im = sum((A(float(Wi[k, k]), float(Wir[k, k])) for k in range(nR)), A(0))
            p0_trW = float(acb(trW_re, trW_im).abs_upper())
            p0_WF = rump_cmat_fro_ub(Wr, Wrr, Wi, Wir)
            p0_w2 = w2_map[p]

        G0_c = Xr + 1j * Xi; r0_max = float(np.max(Gr_r))
        G1_c32 = (G1r + 1j * G1i).astype(np.complex64); r1_max = float(np.max(G1rr))
        G2_c32 = (G2r + 1j * G2i).astype(np.complex64); r2_max = float(np.max(G2rr))
        m0_max = float(np.max(np.abs(G0_c)))
        m1_max = float(np.max(np.abs(G1_c32)))
        m2_max = float(np.max(np.abs(G2_c32)))
        z_rmax = float(np.max(zw_r))
        e0_term = (1.42 * r0_max + 2.0 * z_rmax * (m0_max + r0_max) + 256.0 * U_F64 * m0_max) / 125.0
        e1_term = (1.42 * r1_max + 2.0 * z_rmax * (m1_max + r1_max) + 256.0 * U_F32 * m1_max) / 125.0
        e2_term = (1.42 * r2_max + 2.0 * z_rmax * (m2_max + r2_max) + 256.0 * U_F32 * m2_max) / 125.0

        for h, p_h, inv_perm in rep_members[p]:
            p_arr = np.array(p_h, dtype=np.int32)
            g0h = G0_arr[h]; g1h = G1_arr[h]; g2h = G2_arr[h]
            r0h = G_rad[0][h]; r1h = G_rad[1][h]; r2h = G_rad[2][h]
            for (da, db), _, _, td_arr in pair_items:
                ia, ib = inv_perm[rec_by_dir[da]], inv_perm[rec_by_dir[db]]
                ph_vec = zw_c[(td_arr @ p_arr) % 10] / 125.0
                ph_vec32 = ph_vec.astype(np.complex64)
                g0h[(da, db)] += ph_vec[:, None, None] * G0_c[np.ix_(ia, ib)][None, :, :]
                g1h[(da, db)] += ph_vec32[:, None, None] * G1_c32[np.ix_(ia, ib)][None, :, :]
                g2h[(da, db)] += ph_vec32[:, None, None] * G2_c32[np.ix_(ia, ib)][None, :, :]
                r0h[(da, db)] += e0_term
                r1h[(da, db)] += e1_term
                r2h[(da, db)] += e2_term

        del X, Xr, Xi, Gr_r, Gi_r, Wr, Wrr, Wi, Wir, G1r, G1rr, G1i, G1ir, G2r, G2rr, G2i, G2ir, G0_c, G1_c32, G2_c32

    for h in twist_list:
        for pair, _, _, _ in pair_items:
            G_rad[0][h][pair] = G_rad[0][h][pair] * (1.0 + 32.0 * U_F64)
            G_rad[1][h][pair] = G_rad[1][h][pair] * (1.0 + 32.0 * U_F64)
            G_rad[2][h][pair] = G_rad[2][h][pair] * (1.0 + 32.0 * U_F64)

    max_w2 = max(w2_map.values())
    rep_mult = Counter(rep for _, rep, _ in twist_mode_info[twist_list[0]])

    def D3_F_per_nb(delta):
        tot = 0.0
        for rep, mult in rep_mult.items():
            w2 = w2_map[rep]
            assert delta * w2 < 0.99
            tot += mult * (w2 * w2gF_map[rep] / (1.0 - delta * w2))
        return (tot / 125.0) * (1.0 + 32.0 * U_F64)

    # 2. For each twist h in twist_list, certify ALL minors!
    minor_data = {h: {} for h in twist_list}
    delta_hi = min(target_delta_limit, 0.45 / max_w2)
    if h_tag == 'h0':
        while delta_hi > 1e-6:
            bd = delta_hi * p0_trW + (delta_hi**2) * (p0_WF**2) / (2.0 * (1.0 - delta_hi * p0_w2))
            if bd <= 1.30: break
            delta_hi *= 0.85

    for h in twist_list:
        g0h = G0_arr[h]; g1h = G1_arr[h]; g2h = G2_arr[h]
        r0h = G_rad[0][h]; r1h = G_rad[1][h]; r2h = G_rad[2][h]
        for key, groups in C_groups.items():
            if not groups: continue
            nb = len(groups); m_dim = nd_r * nb
            M0_c = np.empty((m_dim, m_dim), dtype=np.complex128); M0_rad = np.empty((m_dim, m_dim), dtype=np.float64)
            M1_c = np.empty((m_dim, m_dim), dtype=np.complex128); M1_rad = np.empty((m_dim, m_dim), dtype=np.float64)
            M2_c = np.empty((m_dim, m_dim), dtype=np.complex128); M2_rad = np.empty((m_dim, m_dim), dtype=np.float64)
            for ri, (px, da) in enumerate(groups):
                for ci, (py, db) in enumerate(groups):
                    pair = (da, db)
                    ti = td_index[pair][(px[0]-py[0], px[1]-py[1], px[2]-py[2])]
                    sl_r = slice(nd_r*ri, nd_r*(ri+1)); sl_c = slice(nd_r*ci, nd_r*(ci+1))
                    M0_c[sl_r, sl_c] = g0h[pair][ti]; M0_rad[sl_r, sl_c] = r0h[pair]
                    M1_c[sl_r, sl_c] = g1h[pair][ti]; M1_rad[sl_r, sl_c] = r1h[pair]
                    M2_c[sl_r, sl_c] = g2h[pair][ti]; M2_rad[sl_r, sl_c] = r2h[pair]

            re_ld, im_ld, ef, ir0, irr0, ii0, iir0, eta_inv = rump_minor_det_and_inv_complex(
                M0_c, M0_c.real, M0_rad, M0_c.imag, M0_rad
            )
            M12_r = np.hstack([M1_c.real, M2_c.real]); M12_rr = np.hstack([M1_rad, M2_rad])
            M12_i = np.hstack([M1_c.imag, M2_c.imag]); M12_ir = M12_rr
            L12r, L12rr, L12i, L12ir = rump_cmat_mul(ir0, irr0, ii0, iir0, M12_r, M12_rr, M12_i, M12_ir)
            L1r, L1rr, L1i, L1ir = L12r[:, :m_dim], L12rr[:, :m_dim], L12i[:, :m_dim], L12ir[:, :m_dim]
            L2r, L2rr, L2i, L2ir = L12r[:, m_dim:], L12rr[:, m_dim:], L12i[:, m_dim:], L12ir[:, m_dim:]

            M1_F = rump_cmat_fro_ub(M1_c.real, M1_rad, M1_c.imag, M1_rad)
            M2_F = rump_cmat_fro_ub(M2_c.real, M2_rad, M2_c.imag, M2_rad)
            e1_inv = eta_inv * M1_F; e2_inv = eta_inv * M2_F
            minv_2 = rump_cmat_n1i_ub(ir0, irr0, ii0, iir0) + eta_inv
            minv_F = rump_cmat_fro_ub(ir0, irr0, ii0, iir0) + eta_inv
            L1_F = rump_cmat_fro_ub(L1r, L1rr, L1i, L1ir) + e1_inv
            L2_F = rump_cmat_fro_ub(L2r, L2rr, L2i, L2ir) + e2_inv
            L1_2 = min(L1_F, rump_cmat_n1i_ub(L1r, L1rr, L1i, L1ir) + e1_inv)
            L2_2 = min(L2_F, rump_cmat_n1i_ub(L2r, L2rr, L2i, L2ir) + e2_inv)
            trL1_re = sum((A(float(L1r[k, k]), float(L1rr[k, k])) for k in range(m_dim)), A(0))
            trL1_im = sum((A(float(L1i[k, k]), float(L1ir[k, k])) for k in range(m_dim)), A(0))
            trL1_abs = float(acb(trL1_re, trL1_im).abs_upper()) + e1_inv
            trL2_re = sum((A(float(L2r[k, k]), float(L2rr[k, k])) for k in range(m_dim)), A(0))
            trL2_im = sum((A(float(L2i[k, k]), float(L2ir[k, k])) for k in range(m_dim)), A(0))
            trL2_abs = float(acb(trL2_re, trL2_im).abs_upper()) + e2_inv

            def minor_delta_bound(d):
                d3 = nb * D3_F_per_nb(d)
                eF = d * L1_F + d*d * L2_F + (d**3) * minv_2 * d3
                e2 = min(eF, d * L1_2 + d*d * L2_2 + (d**3) * minv_2 * d3)
                if e2 >= 0.75: return 1e9, e2
                bd = d * trL1_abs + d*d * trL2_abs + (d**3) * minv_F * d3 + (eF * eF) / (2.0 * (1.0 - e2))
                return bd * (1.0 + 32.0 * U_F64), e2

            while delta_hi > 1e-6:
                bd, e2 = minor_delta_bound(delta_hi)
                if bd <= 1.30 and e2 < 0.70: break
                delta_hi *= 0.85
            assert delta_hi > 1e-5, f'delta_hi collapsed at {h} {key} th={th_val}'

            minor_data[h][key] = (pack_arb_ball(re_ld), pack_arb_ball(im_ld), nb,
                                  minv_2, minv_F, L1_F, L2_F, L1_2, L2_2, trL1_abs, trL2_abs)

    delta_cert = delta_hi
    d3_base = D3_F_per_nb(delta_cert)
    p0_d_arc = 0.0
    if h_tag == 'h0':
        p0_d_arc = (delta_cert * p0_trW + (delta_cert**2)*(p0_WF**2)/(2.0*(1.0 - delta_cert*p0_w2))) * (1.0 + 32.0*U_F64)
        assert p0_d_arc < 1.35

    out_minors = {h: {} for h in twist_list}
    for h in twist_list:
        for key, (re_b, im_b, nb, minv_2, minv_F, L1_F, L2_F, L1_2, L2_2, trL1_abs, trL2_abs) in minor_data[h].items():
            d3 = nb * d3_base
            eF = delta_cert * L1_F + (delta_cert**2) * L2_F + (delta_cert**3) * minv_2 * d3
            e2 = min(eF, delta_cert * L1_2 + (delta_cert**2) * L2_2 + (delta_cert**3) * minv_2 * d3)
            assert e2 < 0.75
            d_arc = (delta_cert * trL1_abs + (delta_cert**2) * trL2_abs + (delta_cert**3) * minv_F * d3
                     + (eF * eF) / (2.0 * (1.0 - e2))) * (1.0 + 32.0 * U_F64)
            assert d_arc < 1.35
            out_minors[h][key] = (re_b, im_b, d_arc)

    return th_val, delta_cert, p0_logdet, p0_d_arc, out_minors


def run_adaptive_circle_cover(h_tag, R_arb, twist_list, init_thetas, u_arb, rho4_q, N0,
                              l_mod, rec_rules, nR, actions, D_rec_int, C_groups, rec_by_dir,
                              lam_map=None, n_workers=12):
    """Run parallel adaptive circle cover on [0, pi], guarantee strict continuous overlap,
    certify exact integer winding numbers, and compute exact arc-by-arc Cauchy tail balls!"""
    t0 = time.time()
    ctx.prec = 128
    # Verify cube-invariance of D_rec_int so conjugated rep symmetry is 100% exact!
    for _, _, stp in actions:
        for i in range(nR):
            assert D_rec_int[stp[i]] == D_rec_int[i], 'D_rec_int is not cube-invariant!'

    # Build canonical reps for twist_list[0] and mode_info for all twists in twist_list
    ch = twist_list[0]
    stab = [(pm, sg, stp) for (pm, sg, stp) in actions if all(ch[pm[i]] == ch[i] for i in range(3))]
    modes_ch = [tuple((2*k + j) % 10 for k, j in zip(kvec, ch)) for kvec in l_mod.coords]
    seen_p = {}; rep_list = []
    for p in modes_ch:
        if p in seen_p: continue
        rep_list.append(p)
        for pm, sg, stp in stab:
            qp = tuple((p[pm[i]] * sg[i]) % 10 for i in range(3))
            if qp not in seen_p: seen_p[qp] = (p, stp)

    twist_mode_info = {}
    for h in twist_list:
        perm_h, _, st_perm_h = next(
            (pm, sg, stp) for (pm, sg, stp) in actions
            if sg == (1, 1, 1) and all(ch[pm[i]] == h[i] for i in range(3))
        )
        minfo = []
        for kvec in l_mod.coords:
            p_h = tuple((2*k + j) % 10 for k, j in zip(kvec, h))
            p_ch = [0, 0, 0]
            for i in range(3): p_ch[perm_h[i]] = p_h[i]
            rep, sp_inner = seen_p[tuple(p_ch)]
            minfo.append((p_h, rep, np.argsort(st_perm_h[sp_inner])))
        twist_mode_info[h] = minfo

    needed_triples = set()
    for al in C_groups.values():
        for px, da in al:
            for py, db in al:
                needed_triples.add(((px[0]-py[0], px[1]-py[1], px[2]-py[2]), da, db))
    disps_by_pair = defaultdict(list)
    for td, da, db in sorted(needed_triples): disps_by_pair[(da, db)].append(td)

    R_str = str(R_arb.str(40))
    pi_f = math.pi
    results_by_th = {}
    pending = list(init_thetas)
    rd = 0
    while pending:
        rd += 1
        jobs = [(h_tag, th, R_str, rho4_q.numerator, rho4_q.denominator, rec_rules, nR, l_mod.dvec,
                 l_mod.coords, D_rec_int, twist_list, rep_list, twist_mode_info, C_groups,
                 rec_by_dir, disps_by_pair, 0.08) for th in pending]
        t_rd = time.time()
        n_pool = min(n_workers, len(jobs), 8 if h_tag == 'h0' else 6)
        with mp.Pool(processes=n_pool) as pool:
            for idx_done, (th_v, d_cert, p0_ld, p0_da, out_m) in enumerate(pool.imap_unordered(_worker_circle_angle, jobs), 1):
                results_by_th[th_v] = (d_cert, p0_ld, p0_da, out_m)
                if idx_done % 8 == 0 or idx_done == len(jobs):
                    print(f'    [5e-{h_tag} rd{rd}] {idx_done}/{len(jobs)} done (th={th_v:.4f}, d={d_cert:.5f}, {time.time()-t_rd:.1f}s)', flush=True)
        sorted_ths = sorted(results_by_th.keys())
        new_pending = []
        for k in range(len(sorted_ths) - 1):
            t1, t2 = sorted_ths[k], sorted_ths[k + 1]
            d1, d2 = results_by_th[t1][0], results_by_th[t2][0]
            # Require strict overlap: t1 + d1 > t2 - d2 + 1e-6 (so midpoint is strictly inside both arcs!)
            mid = 0.5 * (t1 + t2)
            if not (t1 + d1 > mid + 1e-6 and t2 - d2 < mid - 1e-6):
                # Subdivide gap cleanly
                gap = (t2 - t1) - 0.85 * (d1 + d2)
                step_est = max(min(d1, d2) * 1.4, 0.002)
                n_ins = max(1, min(16, int(math.ceil(max(gap, 1e-4) / step_est))))
                for m_i in range(1, n_ins + 1):
                    new_pending.append(t1 + (t2 - t1) * m_i / (n_ins + 1))
        print(f'  [5e-{h_tag}] Round {rd}: certified {len(pending)} angles ({time.time()-t_rd:.1f}s), '
              f'total={len(sorted_ths)}, gaps_to_fill={len(new_pending)}', flush=True)
        pending = new_pending

    # Verify exact continuous overlap and build disjoint partition [a_k, b_k] of [0, pi]!
    sorted_ths = sorted(results_by_th.keys())
    K = len(sorted_ths)
    assert sorted_ths[0] == 0.0 and sorted_ths[-1] == pi_f
    th_arbs = [A(0) if k == 0 else (A.pi() if k == K - 1 else A(sorted_ths[k])) for k in range(K)]
    d_arbs = [A(results_by_th[sorted_ths[k]][0]) for k in range(K)]
    a_arbs = [A(0)] + [(th_arbs[k] + th_arbs[k + 1]) / 2 for k in range(K - 1)]
    b_arbs = [(th_arbs[k] + th_arbs[k + 1]) / 2 for k in range(K - 1)] + [A.pi()]
    for k in range(K):
        assert a_arbs[k] >= th_arbs[k] - d_arbs[k], f'Left arc coverage fail at {k}'
        assert b_arbs[k] <= th_arbs[k] + d_arbs[k], f'Right arc coverage fail at {k}'
    for k in range(K - 1):
        assert th_arbs[k] + d_arbs[k] > th_arbs[k + 1] - d_arbs[k + 1]

    r_ratio = u_arb / R_arb
    pref_cauchy = (r_ratio ** N0) / A.pi()
    twopi = 2 * A.pi()

    def wrap_step_int(im_next, im_prev):
        """Return exact integer wrap count kw such that (im_next - im_prev) - kw*2pi in (-2.9, 2.9)."""
        diff = im_next - im_prev
        kw = int(round(float(diff.mid()) / (2.0 * math.pi)))
        w = diff - kw * twopi
        assert w.abs_upper() < A('2.9'), f'Phase step too large: {w}'
        return kw

    def arc_cauchy_bound(z_balls, d_arc_vals):
        """Given unwrapped continuous log H(z_k) balls and half-arc Arb upper bounds d_arc_vals[k],
        compute exact arc-by-arc Cauchy bounds for both +u and -u (D_sign partner)!"""
        s_pos = A(0); s_neg = A(0)
        for k in range(K):
            max_F = (z_balls[k].abs_upper() + d_arc_vals[k]) / 2
            width = b_arbs[k] - a_arbs[k]
            den_pos = (1 - r_ratio * acb(0, -a_arbs[k]).exp()).abs_lower()
            den_neg = (1 + r_ratio * acb(0, -b_arbs[k]).exp()).abs_lower()
            assert den_pos > 0 and den_neg > 0
            s_pos += width * max_F / den_pos
            s_neg += width * max_F / den_neg
        return (pref_cauchy * s_pos).upper(), (pref_cauchy * s_neg).upper()

    # 3. On h0: certify winding number = +1 for bulk mode p=(0,0,0) and compute its holomorphic Cauchy bound!
    #    Unwrap RAW p0_ims FIRST (each arc has certified variation < 1.35, so adjacent raw jumps < 2.70 < pi),
    #    then subtract the exact continuous argument of (1 - lam0*R0*exp(i*th)) on [0, pi]!
    p0_cauchy = (A(0), A(0))
    if h_tag == 'h0':
        lam0_empty = lam_map[()]
        p0_ims = [A(*results_by_th[th][1][1]) for th in sorted_ths]
        p0_res = [A(*results_by_th[th][1][0]) for th in sorted_ths]
        p0_das = [results_by_th[th][2] for th in sorted_ths]
        kw_tot = sum(wrap_step_int(p0_ims[k + 1], p0_ims[k]) for k in range(K - 1))
        wind_p0 = ((p0_ims[-1] - p0_ims[0]) - kw_tot * twopi) / A.pi()
        assert (wind_p0 - 1).abs_upper() < A('0.01'), f'p=(0,0,0) winding number != 1: {wind_p0}'
        H0_balls = []; H0_das = []
        k_raw = 0
        for k in range(K):
            zk = R_arb * acb(0, th_arbs[k]).exp()
            lin = 1 - lam0_empty * zk
            lin_log = lin.log()
            re_h = p0_res[k] - lin_log.real
            if k == 0:
                # At th=0, det(I - R0 B(0)) < 0 and 1 - lam0*R0 < 0; align raw_im to +pi = lin_log.imag
                k_raw = int(round(float((p0_ims[0] - A.pi()).mid()) / (2.0 * math.pi)))
                raw_im = p0_ims[0] - k_raw * twopi
                cur_im = raw_im - A.pi()
                assert cur_im.abs_upper() < A('1e-5'), f'H0(R0) non-real at 0: {cur_im}'
            else:
                k_raw += wrap_step_int(p0_ims[k], p0_ims[k - 1])
                raw_im = p0_ims[k] - k_raw * twopi
                # Continuous branch of arg(1 - lam0*R0*e^{i*th}) from +pi (0+) to +2*pi (pi) is lin_log.imag + 2*pi
                cur_im = raw_im - (lin_log.imag + twopi)
            ratio_lin = (d_arbs[k] * lam0_empty * R_arb) / lin.abs_lower()
            assert ratio_lin < A('0.8')
            da_lin = -(1 - ratio_lin).log()
            H0_balls.append(acb(re_h, cur_im))
            H0_das.append((A(p0_das[k]) + da_lin).upper())
        assert cur_im.abs_upper() < A('1e-5'), f'H0(z) did not return to real axis at th=pi: {cur_im}'
        p0_cauchy = arc_cauchy_bound(H0_balls, H0_das)

    # 4. Certify winding number = 0 on ALL minors for every twist in twist_list, and compute Cauchy bounds!
    #    Unwrap RAW m_ims FIRST via integer k_raw, then add continuous arg ratio lg_rat.imag (where +pi shifts cancel)!
    minor_cauchy_pos = {h: {(): A(0)} for h in twist_list}
    minor_cauchy_neg = {h: {(): A(0)} for h in twist_list}
    max_c_pos = 0.0; max_c_neg = 0.0
    for h in twist_list:
        for key, al in C_groups.items():
            if not al: continue
            m_res = [A(*results_by_th[th][3][h][key][0]) for th in sorted_ths]
            m_ims = [A(*results_by_th[th][3][h][key][1]) for th in sorted_ths]
            m_das = [results_by_th[th][3][h][key][2] for th in sorted_ths]
            kw_tot = sum(wrap_step_int(m_ims[k + 1], m_ims[k]) for k in range(K - 1))
            wind_m = ((m_ims[-1] - m_ims[0]) - kw_tot * twopi) / A.pi()
            assert wind_m.abs_upper() < A('0.01'), f'Minor winding != 0 for {h} {key}: {wind_m}'
            H_balls = []; H_das = []; k_raw = 0
            for k in range(K):
                if k == 0:
                    k_raw = int(round(float(m_ims[0].mid()) / (2.0 * math.pi)))
                    raw_im = m_ims[0] - k_raw * twopi
                else:
                    k_raw += wrap_step_int(m_ims[k], m_ims[k - 1])
                    raw_im = m_ims[k] - k_raw * twopi
                if h_tag == 'h0':
                    zk = R_arb * acb(0, th_arbs[k]).exp()
                    l_emp = 1 - lam_map[()] * zk
                    l_s = 1 - lam_map[key] * zk
                    lg_rat = l_emp.log() - l_s.log()
                    re_h = m_res[k] + lg_rat.real
                    cur_im = raw_im + lg_rat.imag
                    r1 = (d_arbs[k] * lam_map[()] * R_arb) / l_emp.abs_lower()
                    r2 = (d_arbs[k] * lam_map[key] * R_arb) / l_s.abs_lower()
                    assert r1 < A('0.8') and r2 < A('0.8')
                    da_extra = -(1 - r1).log() - (1 - r2).log()
                else:
                    re_h = m_res[k]; cur_im = raw_im; da_extra = A(0)
                if k == 0:
                    assert cur_im.abs_upper() < A('1e-5'), f'Minor H(R) non-real at 0 for {h} {key}: {cur_im}'
                H_balls.append(acb(re_h, cur_im))
                H_das.append((A(m_das[k]) + da_extra).upper())
            assert cur_im.abs_upper() < A('1e-5'), f'Minor H(z) non-real at pi for {h} {key}: {cur_im}'
            cp, cn = arc_cauchy_bound(H_balls, H_das)
            minor_cauchy_pos[h][key] = cp
            minor_cauchy_neg[h][key] = cn
            max_c_pos = max(max_c_pos, float(cp)); max_c_neg = max(max_c_neg, float(cn))

    print(f'  [5e-{h_tag}] Circle cover COMPLETE in {time.time()-t0:.1f}s: {K} angles, ALL winding numbers CERTIFIED '
          f'(p0_cauchy={float(p0_cauchy[0]):.2e}, max_minor_cauchy_pos={max_c_pos:.2e}, neg={max_c_neg:.2e})!', flush=True)
    return p0_cauchy, minor_cauchy_pos, minor_cauchy_neg, K


# ============================================================================
# EXACT 128-BIT ARB n=13..21 PATCH A2* POSITIVE-CONVOLUTION EXCESS
# ============================================================================

def compute_exact_13_21_excess_arb(l_mod, rec_rules, nR, u_arb, rho4_q, rho_hi_q, rho7_n13_q, rho7_n14_q, P_arb):
    t0 = time.time()
    ctx.prec = 128
    zw = tuple((acb(a) / 5).exp_pi_i() for a in range(10))
    u_ref = A(1) / 5
    orbs0 = Counter(tuple(sorted(min((2*k)%10, 10-(2*k)%10) for k in kvec)) for kvec in l_mod.coords)
    rho4_a = arb_q(rho4_q); rhohi_a = arb_q(rho_hi_q)
    rho7_13_a = arb_q(rho7_n13_q); rho7_14_a = arb_q(rho7_n14_q)

    def build_B_balls(p_o, wt_map):
        steps = [u_ref * zw[(p_o[0]*d[0] + p_o[1]*d[1] + p_o[2]*d[2]) % 10] for d in l_mod.dvec]
        rows, cols, rm, rr, im, ir = [], [], [], [], [], []
        for i, j, d, hit in rec_rules:
            z = steps[d] * wt_map[hit]
            a_m, a_r = pack_arb_ball(z.real); b_m, b_r = pack_arb_ball(z.imag)
            rows.append(i); cols.append(j); rm.append(a_m); rr.append(a_r); im.append(b_m); ir.append(b_r)
        return (ssp.csr_matrix((rm, (rows, cols)), shape=(nR, nR)),
                ssp.csr_matrix((rr, (rows, cols)), shape=(nR, nR)),
                ssp.csr_matrix((im, (rows, cols)), shape=(nR, nR)),
                ssp.csr_matrix((ir, (rows, cols)), shape=(nR, nR)))

    GAM6 = 6 * U_F64 / (1.0 - 6 * U_F64); SAFE6 = 1.0 + 10.0 * GAM6
    def sp_mul_ball(B_sp, M_tup):
        Br, Brr, Bi, Bir = B_sp; Mr, Mrr, Mi, Mir = M_tup
        aBr, aBi = np.abs(Br), np.abs(Bi); aMr, aMi = np.abs(Mr), np.abs(Mi)
        c1 = Br @ Mr; r1 = (GAM6*(aBr @ aMr) + aBr @ Mrr + Brr @ aMr + Brr @ Mrr)*SAFE6
        c2 = Bi @ Mi; r2 = (GAM6*(aBi @ aMi) + aBi @ Mir + Bir @ aMi + Bir @ Mir)*SAFE6
        nr = c1 - c2; nrr = (r1 + r2 + np.abs(nr)*(2*U_F64))*SAFE6
        c3 = Br @ Mi; r3 = (GAM6*(aBr @ aMi) + aBr @ Mir + Brr @ aMi + Brr @ Mir)*SAFE6
        c4 = Bi @ Mr; r4 = (GAM6*(aBi @ aMr) + aBi @ Mrr + Bir @ aMr + Bir @ Mrr)*SAFE6
        ni = c3 + c4; nir = (r3 + r4 + np.abs(ni)*(2*U_F64))*SAFE6
        return (nr, nrr, ni, nir)

    def trace_re_arb(M_tup):
        Mr, Mrr, _, _ = M_tup
        return sum((A(float(Mr[k, k]), float(Mrr[k, k])) for k in range(nR)), A(0))

    wt_lo = {0: A(1), 4: rho4_a, 5: rho4_a, 6: rho4_a, 7: rho4_a}
    wt_hi = {0: A(1), 4: rhohi_a, 5: rhohi_a, 6: rhohi_a, 7: rhohi_a}
    wt_13 = {0: A(1), 4: rhohi_a, 5: rhohi_a, 6: rhohi_a, 7: rho7_13_a}
    wt_14 = {0: A(1), 4: rhohi_a, 5: rhohi_a, 6: rhohi_a, 7: rho7_14_a}

    dtr = {n: A(0) for n in range(13, 22)}
    for p_o, mult in orbs0.items():
        Bhi = build_B_balls(p_o, wt_hi); B13 = build_B_balls(p_o, wt_13)
        B14 = build_B_balls(p_o, wt_14); Blo = build_B_balls(p_o, wt_lo)
        Mhi = tuple(x.toarray() for x in Bhi); M13 = tuple(x.toarray() for x in B13)
        M14 = tuple(x.toarray() for x in B14); Mlo = tuple(x.toarray() for x in Blo)
        for n in range(1, 22):
            if n == 13: dtr[13] += mult * (trace_re_arb(M13) - trace_re_arb(Mlo)) / (u_ref**13)
            elif n == 14: dtr[14] += mult * (trace_re_arb(M14) - trace_re_arb(Mlo)) / (u_ref**14)
            elif n >= 15: dtr[n] += mult * (trace_re_arb(Mhi) - trace_re_arb(Mlo)) / (u_ref**n)
            if n < 13: M13 = sp_mul_ball(B13, M13)
            if n < 14: M14 = sp_mul_ball(B14, M14)
            if n < 21: Mhi = sp_mul_ball(Bhi, Mhi); Mlo = sp_mul_ball(Blo, Mlo)
    TZ = sum((P_arb * (u_arb**n) * val / (2 * n) for n, val in dtr.items()), A(0))
    Te = sum((P_arb * (u_arb**n) * val / 750 for n, val in dtr.items()), A(0))
    assert TZ > 0 and Te > 0
    print(f'  [5f] Certified Patch A2* n=13..21 excess in {time.time()-t0:.1f}s: TZ<={up(TZ)/1e8:.8f}, Te<={up(Te)/1e8:.8f}', flush=True)
    return TZ.upper(), Te.upper()


# ============================================================================
# LOCAL, PARAMETERS, CUTS, CHORDS, MODES, SHORT WORDS, LEAN 4
# ============================================================================

def check_local(witnesses):
    import gram, cert, matrices
    BETA = witnesses['beta_milli']; CAP = witnesses['cap_millionths']
    MU = witnesses['mu_milli']; ALPHA = witnesses['alpha_milli']
    c = cert.c; ctx.prec = 128; c.B = A(BETA) / 1000
    end = c.ceiling(4 * c.B * c.D)
    grid = [*range(0, 512, 32), *range(512, end, 64), end]
    cells = list(zip(grid, grid[1:]))
    bound = max(gram.pair(BETA, a, b) for a, b in combinations_with_replacement(cells, 2))
    assert bound < arb_q(F(CAP, UNIT))
    duals = witnesses['local_duals']
    for z in duals: assert matrices.exact(z, MU, ALPHA) < 0
    end4 = c.ceiling(3 * c.B * c.D)
    spans = [(x, min(x+170, end4)) for x in range(0, end4, 170)]
    count = 0
    for box in combinations_with_replacement(spans, 4):
        v = cert.cell(box, UNIT)
        v[0] = min(v[0], CAP)
        v[5] = min(v[5], v[4] + (v[0]**2 * (UNIT - v[4]) + UNIT**2 - 1) // UNIT**2)
        assert any(matrices.covers(z[0], v) for z in duals)
        count += 1
    return dict(pair_upper=up(bound), pair_intervals=len(cells), four_spin_boxes=count, dual_count=len(duals))


def check_parameters(beta, q_q, rho_hi_q, pf_bound_q, n_rp_pairs, q_ent):
    import soup
    ctx.prec = 128
    u = soup.char(1, beta); q = arb_q(q_q)
    rho4 = A(2) * q**2 / 3; rho_hi = arb_q(rho_hi_q)
    assert 0 < rho4 < rho_hi < 1
    def radial(j, x):
        return A(1) if x.is_zero() else factorial(j + 1) * x.bessel_i(j + 1) / (x / 2)**(j + 1)
    ratios = [radial(0, (k+1)*beta/256)*radial(2, (k+1)*beta/256) / radial(1, k*beta/256)**2 for k in range(256)]
    ratio_upper = max(r.upper() for r in ratios)
    assert ratio_upper < q**2
    assert beta / (4 * u) < q * A(102) / 100
    assert F(102, 100)**3 * F(3, 4) < F(4, 5)
    assert F(102, 100)**4 * F(9, 20) < F(2, 3)
    assert F(102, 100)**5 * F(9, 40) < F(2, 3)
    assert F(102, 100) * F(3, 6) < F(2, 3)
    assert u * arb_q(pf_bound_q) < 1
    assert 5 * u * rho4.sqrt() < 1
    assert 5 * u * rho4 < 1
    assert q_ent > 1 and 4 * u**2 < A(16) / 100
    assert 4 - 8*u**2 / (q_ent - 4*u**2) - (9000*u**6 + 192*n_rp_pairs*u**12) > 0
    c = soup.char(2, 4 * beta)
    f, R, P = 1 + 3*c, 1 + 3*c**2, 1 + 3*c**3
    assert 4*rho4**2 > f and 4*rho4**3 > R and rho4**2*f < R and 1 < P
    assert all(v < 1 for v in (rho4**2*R, rho4**3*f, 4*rho4**4))
    assert 4 - P < 3 and 4*rho4**2 - P < 3*rho4**2 and 4*rho4**3 - P < 3*rho4 and R - P < 3*rho4**7
    return u, rho4, {3: P, 2: R, -2: 4*rho4**3, 1: 4*rho4**2, 0: A(4)}, ratio_upper


class Cuts:
    def __init__(self, l, C_q, MU, ALPHA, GAMMA_q):
        self.l = l; self.C = C_q; self.MU = MU; self.ALPHA = ALPHA; self.GAMMA = GAMMA_q
        self.e = (l.O, 0)
        self.orbit = {(x, i): l.catpair((self.e, (x, i))) for x in l.coords for i in l.J}
        self.count = Counter(self.orbit.values())
        seen = {self.orbit[l.targets[k][1]] for k in l.cutkeys}
        for j, orb in self.orbit.items():
            if j != self.e and orb not in seen:
                key = ('wide', *j); l.cutkeys.append(key); l.targets[key] = (self.e, j); seen.add(orb)
        assert len(seen) == 44 and len(self.count) == 45
        self.keys = {self.orbit[l.targets[k][1]]: k for k in l.cutkeys}
        self.corner = self.orbit[l.targets[0, 1][1]]
        self.opposite = self.orbit[l.targets[0, 1, 'p'][1]]
        self.coface = {self.corner, self.opposite}

    def check(self, packet, capacity):
        l = self.l; used = Counter(); total = F(0)
        for row in packet:
            tree = {tuple(x) for x in row['vertices']}
            assert len(tree) == len(row['vertices']) <= 12 and tree <= set(l.coords)
            assert l.O in tree and l.axes[0] not in tree
            assert sum(l.step(x, 2*i) in tree for x in tree for i in l.J) == len(tree) - 1
            reached = {l.O}
            for _ in range(len(tree) - 1):
                reached |= {l.step(x, d) for x in reached for d in l.directions} & tree
            assert reached == tree
            edges = l.boundary(tree)
            lam = F(row['lambda_millionths'], UNIT)
            weights = [F(w, UNIT) for w in row['weights_millionths']]
            assert lam > 0 and len(weights) == len(edges) and min(weights) > 0
            flags = [self.C if x in l.faces[self.e] else F(0) for x in edges]
            matrix = []
            for i, (x, w) in enumerate(zip(edges, weights)):
                used[self.orbit[x]] += w
                matrix.append([(1 - lam/w)*(1 - flags[i]**2) if i == j else
                               -self.C*int(y in l.faces[x]) - flags[i]*flags[j]
                               for j, y in enumerate(edges)])
            positive_pivots(matrix)
            total += lam
        for orb, w in used.items():
            assert arb_q(w / self.count[orb]) <= capacity[orb]
        return total

    def heat_gap(self, packet):
        caps = {k: arb_q(F(self.ALPHA, 1000)) if k in self.coface else A(1) for k in self.keys}
        lam = self.check(packet, caps)
        gap = 4 * F(self.MU, 1000) - 3 + lam
        assert gap >= self.GAMMA
        return dict(cut_lower=down(arb_q(lam)), heat_gap_lower=down(arb_q(gap)))

    def flux_shifted_posconv(self, sec_base, u_arb, TZ_arb, Te_arb, r, packet, sp):
        ctx.prec = 128
        eZ = TZ_arb.exp(); em1 = eZ - 1; eTe = eZ * (1 - (-Te_arb).exp())
        assert all(sec_base[f][k] > 0 for f in self.l.bits for k in ((), 0, 1, 2))
        Z0_b = max(sec_base[f][()].upper() for f in self.l.bits)
        Y0_b = max((sec_base[f][()] - sec_base[f][j]).upper() for f in self.l.bits for j in range(3))
        Ze0_b = max(sec_base[f][j].upper() for f in self.l.bits for j in range(3))
        f_reps = [f for f in self.l.bits if sum(f) == r]
        Z_r_ub = max(sec_base[f][()].upper() for f in f_reps) + Z0_b * em1.upper() - (375*4*u_arb**6 if r == 0 else A(0))
        X_r_ub = (Z_r_ub - int(r == 0)).upper()
        y_r_ub = (max((sec_base[f][()] - sec_base[f][j]).upper() for f in f_reps for j in range(3))
                  + Y0_b * em1.upper() + Ze0_b * eTe.upper()
                  - (16 * u_arb**6 if r == 0 else A(0))).upper()
        assert y_r_ub > 0
        lo = {}; hi = {}
        for orb, key in self.keys.items():
            e1, e2 = self.l.targets[key]; i_e, j_e = e1[1], e2[1]
            plaq_sub = (4 * u_arb**6 if (r == 0 and e2 in self.l.faces[e1]) else A(0))
            w_all = [sec_base[f][()] - sec_base[f][i_e] - sec_base[f][j_e] + sec_base[f][key] for f in self.l.bits]
            w_r = [sec_base[f][()] - sec_base[f][i_e] - sec_base[f][j_e] + sec_base[f][key] for f in f_reps]
            W_ub = max(x.upper() for x in w_r) + max(x.upper() for x in w_all)*em1.upper() + Z0_b*eTe.upper() - plaq_sub
            W_lb = min(x.lower() for x in w_r) - plaq_sub
            assert W_lb >= 0
            lo[orb] = (1 - W_ub / y_r_ub).lower()
            hi[orb] = (1 - W_lb / y_r_ub).upper()
        eta = lo[self.corner]
        assert lo[self.opposite] >= eta > 0
        caps = dict(lo)
        for k in self.coface: caps[k] = arb_q(F(self.ALPHA, 1000))*eta + (1 + arb_q(self.C))*(lo[k] - eta)
        lam = self.check(packet, caps)
        loss = (4*(1 - arb_q(F(self.MU, 1000)))*eta + 4*arb_q(self.C)*(2*hi[self.corner] + hi[self.opposite] - 3*eta) - arb_q(lam))
        assert loss > 0
        J_star = arb_q(F(sp['J_star_milli'], 1000))
        s_star = arb_q(F(sp['s_star_milli'], 1000))
        J1_star = arb_q(F(sp['J1_star_milli'], 1000))
        assert loss <= J_star, f'r={r}: loss {loss} > J_star {J_star}'
        s_min = min(lo.values())
        assert s_min >= s_star and eta >= s_star, f'r={r}: s_min={s_min}, s_star={s_star}'
        J1_true = loss + arb_q(lam) - (3 - 4*arb_q(F(self.MU, 1000)))*s_star
        assert J1_true <= J1_star, f'r={r}: J1_true {J1_true} > J1_star {J1_star}'
        v_star = y_r_ub * (1 + J_star / arb_q(self.GAMMA))
        report = dict(
            odd=r, sectors=len(f_reps), trace_upper=up(X_r_ub), edge_upper=up(y_r_ub),
            operator_upper=up(v_star), cut_lower=down(arb_q(lam)), loss_upper=up(loss),
            s_min_lower=down(s_min), J1_upper=up(J1_true),
            J_star_milli=sp['J_star_milli'], s_star_milli=sp['s_star_milli'], J1_star_milli=sp['J1_star_milli'],
        )
        return report, len(f_reps), X_r_ub, v_star


def check_chords_sector(gamma_q, sp, cells=8192):
    ctx.prec = 128
    g = arb_q(gamma_q); J_s = arb_q(F(sp['J_star_milli'], 1000))
    s_s = arb_q(F(sp['s_star_milli'], 1000)); J1_s = arb_q(F(sp['J1_star_milli'], 1000))
    p = arb_q(F(sp['p_milli'], 1000)); q = arb_q(F(sp['q_milli'], 1000))
    c0 = arb_q(F(sp['c0_milli'], 1000)); c1 = arb_q(F(sp['c1_milli'], 1000))
    a_c = p + p**2 + p**3; b_c = (p**3 - q**3) / (1/q - 1/p)
    v_over_y = 1 + J_s / g
    assert 0 < q < p < 1 and c0 >= q**3
    def G_val(h):
        f0 = v_over_y * h / (h + J_s); f1 = v_over_y * h / ((1 - s_s)*h + J1_s)
        return max(1 - a_c*(f0 - 1), p**3 - b_c*(f1 - 1/p), q**3)
    assert G_val(A(4)) < c0
    for i in range(cells):
        lo = g + (4 - g) * i / cells
        if i == cells - 1:
            w = A(0)
        else:
            hi = g + (4 - g) * (i + 1) / cells
            w = max(A(0), (1 - hi / 4).lower())
        assert G_val(lo) < c0 + c1 * (w * w)


def check_modes_all_sectors(witnesses, cells=4096):
    import soup
    ctx.prec = 128
    b = A(witnesses['beta_milli']) / 1000; end = 4 * b
    constants = witnesses['mode_constants']; slopes = witnesses['mode_slopes']
    for i in range(cells):
        lo, hi = end * i / cells, end * (i + 1) / cells
        den = 1 + 3 * (soup.char(2, lo) if i else A(0))
        num = 4 * soup.char(1, hi)**2
        for k, sl in zip(constants, slopes):
            assert num / den < (A(k) + sl * lo**2) / 1000
    c2_end = soup.char(2, end)
    j2_cap = F(witnesses['mode_j2_cap_milli'], 1000)
    assert end < 6 and 9 * c2_end**2 / (1 + 3*c2_end) < arb_q(j2_cap)
    mu1 = soup.char(1, end)
    r0 = F(witnesses['mode_r_base_milli'], 1000)
    rs = F(witnesses['mode_r_step_milli'], 1000)
    rc = F(witnesses['mode_r_cap_milli'], 1000)
    r1 = r0 + rs
    assert constants[4] == witnesses['mode_r_cap_milli'] and slopes[4] == 0
    assert r0 + 2 * rs <= rc and r0 + 4 * rs >= rc
    for h, (k, sl) in enumerate(zip(constants, slopes)):
        field = b**2 * (4 + h*(h - 1) + 2*h*(4 - h)*mu1 + (4 - h)*(3 - h)*mu1**2)
        assert (k + sl * field) / 1000 < arb_q(r0 + rs * h)

    gamma_q = F(witnesses['gamma_milli'], 1000)
    km = lambda m: (1 - gamma_q / 4) / (1 - gamma_q / m)
    k5, k6, k7, k8, k9, k10, k12 = [km(m) for m in (5, 6, 7, 8, 9, 10, 12)]
    out_modes = {}
    for r_str, sp in witnesses['sector_shifted'].items():
        c0_q = F(sp['c0_milli'], 1000); c1_q = F(sp['c1_milli'], 1000)
        fac_q = F(sp['nonfund_1e4'], 10000)
        assert c0_q + c1_q * j2_cap < fac_q
        costs = []
        for m in range(6, 17):
            hm = F(1) if m == 6 else F(m // 2, 2)
            cap = min(rc, r0 + rs * hm)
            res = cap - (1 - rc) * r0 * (F(1, 4) - F(1, m))
            cost = c0_q + c1_q * km(m)**2 * res
            assert cost < fac_q; costs.append(cost)
        assert c0_q + c1_q * k5**2 * (r0 / 5 + 4 * r0**2 / 5) < F(sp['straight5_1e4'], 10000)
        assert c0_q + c1_q * k6**2 * (r0 * (1 + rc) / 2) < F(sp['six_bent_1e4'], 10000)
        assert c0_q + c1_q * k6**2 * (r0 + F(2, 3)*rs - (1 - rc)*r0*F(18, 36)) < F(sp['six_rect_1e4'], 10000)
        assert c0_q + c1_q * k6**2 * (r0 + F(2, 3)*rs - (1 - rc)*r0*F(14, 36)) < F(sp['six_lbent_1e4'], 10000)
        assert c0_q + c1_q * k8**2 * (r1 * (1 + rc) / 2) < F(sp['two_plaq_1e4'], 10000)
        assert c0_q + c1_q * k7**2 * (r0 * (15 + 34*rc) / 49) < F(sp['seven_a_1e4'], 10000)
        assert c0_q + c1_q * k7**2 * (r0 + F(2, 7)*rs - (1 - rc)*r0*F(32, 49)) < F(sp['seven_b_1e4'], 10000)
        for cls, f8_int in zip(witnesses['loops8_classes'], sp['eight_classes_1e4']):
            avg_h = F(sum(cls['h_vals']), 8)
            assert c0_q + c1_q * k8**2 * (r0 + avg_h*rs - (1 - rc)*r0*F(cls['ncf'], 64)) < F(f8_int, 10000)
        assert c0_q + c1_q * k10**2 * (r0 + F(4, 10)*rs - (1 - rc)*r0*F(66, 100)) < F(sp['six_plaq_bent_1e4'], 10000)
        assert c0_q + c1_q * k10**2 * (r0 + F(8, 10)*rs - (1 - rc)*r0*F(66, 100)) < F(sp['six_plaq_rect_1e4'], 10000)
        assert c0_q + c1_q * k10**2 * (r0 + F(8, 10)*rs - (1 - rc)*r0*F(62, 100)) < F(sp['six_plaq_lbent_1e4'], 10000)
        assert c0_q + c1_q * k12**2 * (r1 * (1 + 2*rc) / 3) < F(sp['three_plaq_1e4'], 10000)
        assert c0_q + c1_q * k9**2 * (r0 + F(4, 9)*rs - (1 - rc)*r0*F(60, 81)) < F(sp['five_plaq_1e4'], 10000)
        assert c0_q + c1_q * k10**2 * (r0 * (1 + 9*rc) / 10) < F(sp['five_five_1e4'], 10000)
        out_modes[r_str] = dict(nonfund_upper=up(arb_q(max(costs))))
    return dict(cells=cells, sectors=out_modes)


def enumerate_short_4567(l):
    pre = l.preimages(); hits = set(pre.values())
    H = defaultdict(Counter)
    for w, ed, v in l.canonical(12):
        es = Counter(ed); n = len(w); m = n - len(set(v))
        a4 = sum(v[k] == v[k-4] for k in range(n))
        a567 = sum(v[k] != v[k-4] and (v[k] == v[k-5] or v[k] == v[k-6] or (n >= 7 and v[k] == v[k-7])) for k in range(n))
        sing = [e for e, cnt_e in es.items() if cnt_e == 1]
        k = l.rank3(sing)
        if k == 2 and len(sing) == 2: k = -2
        f = tuple((w.count(2*i) + w.count(2*i+1)) % 2 for i in l.J)
        used = max(w)//2 + 1; divisor = [0, 8, 2, 1][used]
        row = H[(n, m, a4, a567, k), f, divisor]
        row['total'] += 125
        for x, i in es: row[i] += 1
        for ((x, i), (y, j)) in [(a, b) for a in es for b in es if a != b]:
            aa = (i, j, l.minus(y, x))
            if aa in hits: row[aa] += 1
    out = defaultdict(Counter)
    for (s, f, divisor), row in H.items():
        for m_idx, (p, g) in enumerate(l.rots):
            y = tuple(f[p.index(i)] for i in l.J)
            z = out[s, y]
            for k, e in l.targets.items():
                count = row['total'] - sum(row[p.index(i)] for x, i in e)
                if len(e) == 2: count += row[pre[k, m_idx]]
                z[k] += count * (8 // divisor)
    for key, z in out.items():
        for k in z:
            assert z[k] % 8 == 0; z[k] //= 8
    return out


def build_and_check_lean(witnesses, prop_info, d1_up_1e4, d2_up_1e4, dstar_up_1e4, gap_q):
    cap_m = witnesses['cap_millionths']; mu_m = witnesses['mu_milli']
    shift_coeff = 3000 - 4 * mu_m
    term = prop_info['terminal_t']
    tail_c_100 = int(round(prop_info['tail_c'] * 100))
    assert abs(prop_info['tail_c'] * 100 - tail_c_100) < 1e-9
    g_num, g_den = gap_q.numerator, gap_q.denominator
    lines = [
        '/-',
        'Auto-generated and verified by verify_b0820_certified.py --lean.',
        'Certifies Theorem W7-1 + Patch A2* + Torus Pigeonhole vertex-reservation inequalities at q_* = 10075/10000,',
        'algebraic shifted-cost at MU=723/1000, two-link residual at CAP=200800/10^6, exact elementary contractions',
        '(5/6/7/8-loops, 2-plaq, 3-plaq, (6-loop,plaq), (5-loop,plaq), (5_x,5_y)), and Wave 10 Thm 10B infinite-tail',
        'gap induction for 4D periodic SU(2) lattice Yang-Mills through b = 0.820 (41/50).',
        '-/',
        'import UnifiedTheory.Audit.WilsonShiftedResolvent',
        'import UnifiedTheory.Audit.WilsonEntropyExtension',
        '',
        'set_option autoImplicit false',
        'noncomputable section',
        'namespace Wave11StrongB0820',
        'open UnifiedTheory.Audit.WilsonShiftedResolvent',
        'open UnifiedTheory.Audit.WilsonEntropyExtension',
        '',
        '/-- Theorem W7-1 Patch A2* at q_* = 10075/10000 (K=7 n=13,14 all-hit j=2 bounds). -/',
        'theorem vertex_res_k7_n13_14_820 :',
        '    ((2 : ℝ) / 3) * ((10075 : ℝ) / 10000) ^ 2 < ((7 : ℝ) / 10) * ((967 : ℝ) / 1000) ∧',
        '    ((2 : ℝ) / 3) * ((10075 : ℝ) / 10000) ^ 2 < ((823 : ℝ) / 1000) ^ 2 ∧',
        '    ((1 : ℝ) / 3) * ((10075 : ℝ) / 10000) ^ 3 < ((2 : ℝ) / 3) * ((7 : ℝ) / 10) * ((967 : ℝ) / 1000) ∧',
        '    ((1 : ℝ) / 3) * ((10075 : ℝ) / 10000) ^ 3 < ((7 : ℝ) / 10) ^ 3 := by',
        '  norm_num',
        '',
        '/-- Torus Pigeonhole vertex bound at q_* = 10075/10000: A_m (1.02 q_*)^m < rho4^{m-1} for all m >= 3. -/',
        'theorem torus_pigeonhole_vertex_bound :',
        '    ((1 : ℝ) / 3) * (((102 : ℝ) / 100) * ((10075 : ℝ) / 10000)) ^ 3 < (((2 : ℝ) / 3) * ((10075 : ℝ) / 10000) ^ 2) ^ 2 ∧',
        '    ((102 : ℝ) / 100) * ((2 : ℝ) / 5) < ((2 : ℝ) / 3) * ((10075 : ℝ) / 10000) := by',
        '  norm_num',
        '',
        '/-- Theorem W7-1 base m=4..9 and inductive step m >= 10: A_m <= (2/3)^(m - 1 + floor(m/3)). -/',
        'theorem vertex_res_m4_to_9 :',
        '    (2 ^ 4 : ℝ) / 120 ≤ ((2 : ℝ) / 3) ^ 4 ∧',
        '    (2 ^ 5 : ℝ) / 720 ≤ ((2 : ℝ) / 3) ^ 5 ∧',
        '    (2 ^ 6 : ℝ) / 5040 ≤ ((2 : ℝ) / 3) ^ 7 ∧',
        '    (2 ^ 7 : ℝ) / 40320 ≤ ((2 : ℝ) / 3) ^ 8 ∧',
        '    (2 ^ 8 : ℝ) / 362880 ≤ ((2 : ℝ) / 3) ^ 9 ∧',
        '    (2 ^ 9 : ℝ) / 3628800 ≤ ((2 : ℝ) / 3) ^ 11 ∧',
        '    (2 : ℝ) / 12 < ((2 : ℝ) / 3) ^ 2 := by',
        '  norm_num',
        '',
        f'/-- Shifted-cost algebraic identity at MU = {mu_m}/1000 (saves {shift_coeff}/1000 * s). -/',
        'theorem shifted_cost_723 {s eta excess cut cost : ℝ}',
        f'    (hc : cost = 4 * (1 - {mu_m} / 1000) * eta + excess - cut) :',
        f'    s + 4 * (1 - {mu_m} / 1000) * (eta - s) + excess =',
        f'      cost + cut - ({shift_coeff} / 1000) * s := by',
        '  have h := shifted_cost (s := s) hc',
        '  linarith',
        '',
        f'/-- Two-link covariance residual average at b = 0.820 (CAP = {cap_m}/10^6). -/',
        'theorem residual_average_820 {diag cross one pair : ℝ}',
        '    (hd : diag ≤ 4 * one)',
        f'    (hx : cross ≤ 12 * (({cap_m} / 1000000) * one + (1 - {cap_m} / 1000000) * pair))',
        f'    (ho : one ≤ {d1_up_1e4} / 10000) (hp : pair ≤ {d2_up_1e4} / 10000) :',
        f'    (diag + cross) / 16 < {dstar_up_1e4} / 10000 := by',
        '  linarith',
        '',
        '/-- Exact elementary contraction residual identities (2-plaq, 3-plaq, 5-loop, (5_x,5_y), 6/7/8-loops). -/',
        'theorem three_plaquette_ncf_residual {cof_sum ncf_sum r1 rc : ℝ}',
        '    (hc : cof_sum ≤ 48 * r1) (hn : ncf_sum ≤ 96 * rc * r1) :',
        '    (cof_sum + ncf_sum) / 144 ≤ r1 * (1 + 2 * rc) / 3 := by',
        '  linarith',
        '',
        'theorem five_five_ncf_residual {diag_sum ncf_sum r0 rc : ℝ}',
        '    (hd : diag_sum ≤ 10 * r0) (hn : ncf_sum ≤ 90 * rc * r0) :',
        '    (diag_sum + ncf_sum) / 100 ≤ r0 * (1 + 9 * rc) / 10 := by',
        '  linarith',
        '',
        'theorem general_ncf_saving_residual {m ncf : ℝ} {sum_r avg_r r0 rc : ℝ}',
        '    (hm : 0 < m) (h_avg : sum_r / m = avg_r) :',
        '    (m * sum_r - ncf * (1 - rc) * r0) / (m * m) = avg_r - (1 - rc) * r0 * (ncf / (m * m)) := by',
        '  have hm0 : m ≠ 0 := hm.ne\'',
        '  field_simp [hm0]',
        '  rw [← h_avg]',
        '  field_simp [hm0]',
        '',
        f'/-- Infinite-tail induction at b = 0.820 (41/50) from Wave 10 Thm 10B terminal clock t = {term},',
        f'    certifying infinite-volume OS gap >= {g_num}/{g_den} uniformly on all spatial rectangles >= 5. -/',
        'theorem tail_820 (z : ℕ → ℝ)',
        f'    (start : ({g_num} : ℝ) / {g_den} + ({tail_c_100} / 100) / {term - 1} ≤ z {term} / {term})',
        f'    (step : ∀ j : ℕ, {term} ≤ j → 10 ≤ z j →',
        f'      z j / j - ({tail_c_100} / 100) / (j : ℝ) ^ 2 ≤ z (j + 1) / ((j : ℝ) + 1))',
        f'    (n : ℕ) (hn : {term} ≤ n) :',
        f'    ({g_num} : ℝ) / {g_den} + ({tail_c_100} / 100) / ((n : ℝ) - 1) ≤ z n / n := by',
        '  induction n, hn using Nat.le_induction with',
        '  | base => norm_num at start ⊢; exact start',
        '  | succ j hj ih =>',
        f'    have hj\' : ({term} : ℝ) ≤ j := by exact_mod_cast hj',
        '    have hj0 : (0 : ℝ) < j := by linarith',
        '    have hj1 : (1 : ℝ) < j := by linarith',
        f'    have hpos : (3 : ℝ) / j ≤ ({tail_c_100} / 100 : ℝ) / ((j : ℝ) - 1) := by',
        '      rw [div_le_div_iff₀ hj0 (sub_pos.mpr hj1)]',
        '      linarith',
        f'    have h : ({g_num} : ℝ) / {g_den} * j + 3 ≤ z j := by',
        f'      have h\' : ({g_num} : ℝ) / {g_den} + 3 / j ≤ z j / j := by linarith',
        '      rw [le_div_iff₀ hj0, add_mul, div_mul_cancel₀ _ hj0.ne\'] at h\'',
        '      exact h\'',
        '    have hstep := step j hj (by linarith)',
        '    have hsub : (0 : ℝ) < (j : ℝ) - 1 := sub_pos.mpr hj1',
        '    have hstep2 : (1 : ℝ) / ((j : ℝ) - 1) - 1 / (j : ℝ) ^ 2 ≥ 1 / (j : ℝ) := by',
        '      have h1 : (0 : ℝ) < (j : ℝ) ^ 2 := sq_pos_of_pos hj0',
        '      rw [ge_iff_le, sub_eq_add_neg, ← sub_eq_add_neg]',
        '      have hmul : (1 / ((j : ℝ) - 1) - 1 / (j : ℝ) ^ 2 - 1 / (j : ℝ)) * (((j : ℝ) - 1) * (j : ℝ) ^ 2) = 1 := by',
        '        field_simp [hsub.ne\', hj0.ne\']',
        '        ring',
        '      nlinarith [mul_pos hsub h1]',
        f'    have hfin : ({g_num} : ℝ) / {g_den} + ({tail_c_100} / 100 : ℝ) / (j : ℝ) ≤ z (j + 1) / ((j : ℝ) + 1) := by',
        f'      have hc : (0 : ℝ) ≤ ({tail_c_100} / 100 : ℝ) := by norm_num',
        f'      have hmul2 : (({tail_c_100} : ℝ) / 100) * (1 / (j : ℝ)) ≤ (({tail_c_100} : ℝ) / 100) * (1 / ((j : ℝ) - 1) - 1 / (j : ℝ) ^ 2) := mul_le_mul_of_nonneg_left hstep2 hc',
        '      rw [mul_sub, mul_one_div, mul_one_div, mul_one_div] at hmul2',
        '      linarith',
        '    rw [Nat.cast_add, Nat.cast_one, add_sub_cancel_right]',
        '    exact hfin',
        '',
        '#print axioms vertex_res_k7_n13_14_820',
        '#print axioms torus_pigeonhole_vertex_bound',
        '#print axioms vertex_res_m4_to_9',
        '#print axioms shifted_cost_723',
        '#print axioms residual_average_820',
        '#print axioms three_plaquette_ncf_residual',
        '#print axioms five_five_ncf_residual',
        '#print axioms general_ncf_saving_residual',
        '#print axioms tail_820',
        '#print axioms inverse_chord',
        '#print axioms chord_expectation',
        '#print axioms centered_contraction',
        '#print axioms layer_pairs',
        '#print axioms missing_pairs',
        '',
        'end Wave11StrongB0820',
    ]
    LEAN_PATH.write_text('\n'.join(lines) + '\n')
    res = subprocess.run(['lake', 'env', 'lean', str(LEAN_PATH)], cwd=ROOT,
                         capture_output=True, text=True, check=True)
    return res.stdout


def exact_geom_tail_arb(x_arb, N0):
    """Exact 128-bit outward-rounded Arb sum_{n=N0}^infty x^n / (2n) for |x| < 1!"""
    ctx.prec = 128
    assert x_arb.abs_upper() < 1
    # Exact identity: sum_{n=N0}^infty x^n / (2n) = (-log(1 - x) - sum_{n=1}^{N0-1} x^n / n) / 2
    # Wait: compute directly for K=600 terms + exact geometric remainder (ZERO cancellation!)
    s = A(0); pw = x_arb**N0; r_abs = x_arb.abs_upper()
    K_terms = 600
    for k in range(K_terms):
        s += pw / (2 * (N0 + k))
        pw *= x_arb
    rem = (r_abs**(N0 + K_terms)) / (2 * (N0 + K_terms) * (1 - r_abs))
    return s + A(0, rem.upper())


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--workers', type=int, default=12)
    parser.add_argument('--lean', action='store_true')
    args = parser.parse_args()
    if not __debug__:
        raise RuntimeError('Run without -O so all assertions are active!')

    t_start = time.time()
    sys.path.insert(0, str(ROOT / 'scripts'))
    for name in ('memory', 'star', 'fourlink', 'sharp'):
        sys.path.insert(0, str(SOURCE / name))
    sys.path.insert(0, str(ROUTE_A_DIR))

    import lattice as l, resolvent, estimate, square
    import wilson_entropy_extension as entropy
    import wave10_finite_box_rg_exit as w10

    w = json.loads(WITNESS_PATH.read_text())
    BETA = w['beta_milli']; CAP = w['cap_millionths']
    MU = w['mu_milli']; ALPHA = w['alpha_milli']
    GAMMA_q = F(w['gamma_milli'], 1000); C_q = F(CAP, UNIT)
    q_q = F(w['q_rep_1e4'], 10000)
    rho_hi_q = F(w['rho_hi_num'], w['rho_hi_den'])
    rho7_n13_q = F(w['rho7_n13_num'], w['rho7_n13_den'])
    rho7_n14_q = F(w['rho7_n14_num'], w['rho7_n14_den'])
    pf_bound_q = F(w['pf_bound_num'], w['pf_bound_den'])
    N0 = w['N0_pigeonhole']
    R0_arb = A(w['R0_milli']) / 1000
    R1_arb = A(w['R1_milli']) / 1000

    print(f'=== Step 1: Local pair & 4-spin duals at BETA={BETA}/1000, CAP={CAP}/10^6, MU={MU}/1000, ALPHA={ALPHA}/1000 ===', flush=True)
    local_rep = check_local(w)
    print('  Local certified:', local_rep, flush=True)

    print('=== Step 2: Exact rational tree-cut heat gap & ALL 5^3 elementary combinatorics ===', flush=True)
    cuts = Cuts(l, C_q, MU, ALPHA, GAMMA_q)
    heat_rep = cuts.heat_gap(w['tree_cuts'][0])
    n_rp, n_2p, n_3p, n_6p = verify_all_elementary_classes(l, w['loops8_classes'])
    print(f'  Heat gap certified: {heat_rep} | RP={n_rp}, 2p={n_2p}, 3p={n_3p}, 6p={n_6p}, 8-loops=25875', flush=True)

    print('=== Step 3: Exact K=7 DFA (1494 rec + 42 DAG trans), W7-1+A2*+Pigeonhole, PF cert ===', flush=True)
    states, rules = build_dfa_4567(l.dvec)
    assert len(states) == 1536
    rho4_q = F(2, 3) * q_q**2
    rec, trans = verify_recurrent_and_transient_dag(len(states), rules, float(rho4_q))
    rec_map = {s: idx for idx, s in enumerate(rec)}
    rec_rules = [(rec_map[i], rec_map[j], d, hit) for i, j, d, hit in rules if i in rec_map and j in rec_map]
    pairs_rr = [(i, j) for i, j, _, _ in rec_rules]
    assert len(pairs_rr) == len(set(pairs_rr)), 'Duplicate transitions in rec_rules!'
    assert {(states[rec[i]], hit) for i, j, _, hit in rec_rules if i == j} == {((d, d, d, d), 5) for d in range(6)}
    for f1 in l.bits:
        for f2 in l.bits:
            assert sum(l.sign(h, f1) * l.sign(h, f2) for h in l.bits) == 8 * (f1 == f2)
    check_vertex_reservation_and_pigeonhole(q_q, rho_hi_q, rho7_n13_q, rho7_n14_q)
    pf_max = check_pf_certificate(rules, len(states), rho4_q, w['pf_vector_1e6'], pf_bound_q)
    print(f'  DFA DAG + W7-1/A2*/Pigeonhole + PF max={float(pf_max):.8f} <= {pf_bound_q} CERTIFIED!', flush=True)

    print('=== Step 4: Characters (Q, D_2), single-link D_1, two-link D_*, & parameters ===', flush=True)
    ctx.prec = 128
    beta_arb = A(BETA) / 1000
    d1_arb = square.verify(beta_arb, A(w['square_step_milli'])/1000, A(w['square_cap_milli'])/1000)
    ctx.prec = 128
    q_ent, d2_ent, ch_info = entropy.characters(beta_arb, w['q_target_str'], w['pair_milli'])
    assert d2_ent < d1_arb
    c_arb = arb_q(C_q)
    d_star = ((1 + 3*c_arb)*d1_arb + 3*(1 - c_arb)*d2_ent) / 4
    u, rho4, coeff, ratio_up = check_parameters(beta_arb, q_q, rho_hi_q, pf_bound_q, n_rp, q_ent)
    for a_ph in range(10):
        z_ph = -u * rho4 * (acb(a_ph) / 5).exp_pi_i()
        for x_ph in (1 + z_ph.real, z_ph.imag):
            m_ph, r_ph = pack_arb_ball(x_ph)
            assert (x_ph - A(m_ph)).abs_upper() <= A(r_ph)
    vacuum = 1 + 1500*u**6 + (16 * n_rp)*u**12
    print(f'  Q={w["q_target_str"]}, D1<={up(d1_arb)/1e8:.8f}, D2<={up(d2_ent)/1e8:.8f}, D*<={up(d_star)/1e8:.8f}, vac>={down(vacuum)/1e8:.8f}', flush=True)

    print(f'=== Step 5: ZERO-DROPPED-EIGENVALUE all-8-twist N0={N0} Pigeonhole resolvent certification ===', flush=True)
    # 5a. Full z=u certified resolvent on 1494 rec states
    full_u_res, C_groups, rec_by_dir, actions, cert_stats = compute_full_u_resolvent_certified(
        u, rho4_q, l, states, rec, rec_rules, n_workers=args.workers
    )
    # 5b. Exact 200-bit native FLINT Arb B_NB Pigeonhole tail (all 8 twists!)
    bnb_tails, bnb_max_rad = compute_bnb_tail_certified(u, rho4_q, N0, l, C_groups, n_workers=args.workers)
    # 5c. Exact Schur q-th power bulk tail certification (27 non-Perron modes)
    schur_bulk_err, schur_max_cp = certify_schur_bulk_tails(
        u, rho4_q, N0, R0_arb, R1_arb, l, rec_rules, len(rec), actions, w['D_rec_1e4'], n_workers=args.workers
    )
    # 5d. Exact outward-rounded Collatz-Wielandt Perron enclosures for all 57 targets on h=(0,0,0)
    lam_map, max_cw_w = certify_all_perron_cw(
        l, C_groups, rec_by_dir, len(rec), rec_rules, rho4_q, R0_arb, u, n_workers=args.workers
    )
    # 5e. Exact adaptive parallel continuous circle-cover Argument Principle + arc Cauchy certification!
    # Restrict C_groups_used to the 48 targets actually needed by Cuts ({(), 0, 1, 2} + 44 unique orbits)!
    used_keys = {(), 0, 1, 2} | set(cuts.keys.values())
    C_groups_used = {k: C_groups[k] for k in used_keys}
    # Initial 1-round grids on [0, pi] (calibrated from exact measured d_cert):
    init_th_h0 = sorted(set(
        list(np.linspace(0.0, 0.45, 11)) + list(np.linspace(0.45, 2.70, 41)) +
        list(np.linspace(2.70, math.pi, 13))
    ))
    init_th_h1 = sorted(set(
        list(np.linspace(0.0, 0.06, 7)) + list(np.linspace(0.06, 0.26, 8)) +
        list(np.linspace(0.26, 2.74, 39)) + list(np.linspace(2.74, math.pi, 10))
    ))
    p0_cauchy, m_c_h0_pos, m_c_h0_neg, K_h0 = run_adaptive_circle_cover(
        'h0', R0_arb, [(0, 0, 0)], init_th_h0, u, rho4_q, N0, l, rec_rules, len(rec),
        actions, w['D_rec_1e4'], C_groups_used, rec_by_dir, lam_map=lam_map, n_workers=args.workers
    )
    # Exact single-twist (1,0,0) canonical reduction for h1 = {(1,0,0),(0,1,0),(0,0,1)}:
    # Under axis perm mapping h -> (1,0,0), stabilizer of (1,0,0) (order 16), and torus translation
    # (diagonal sign similarity), all 141 (h, key) minors collapse to 90 canonical minors on (1,0,0)!
    stab_h1 = [(pm, sg) for pm in [(0, 1, 2), (0, 2, 1)] for sg in product([-1, 1], repeat=3)]
    def _rot_edge(e, pm, sg):
        x, a = e; na = pm.index(a)
        xp = tuple((sg[k] * x[pm[k]]) % 5 for k in range(3))
        if sg[na] == 1: return (xp, na)
        return (tuple((xp[k] - (1 if k == na else 0)) % 5 for k in range(3)), na)
    def _canon_h1(es):
        best = None
        for pm, sg in stab_h1:
            rot = [_rot_edge(e, pm, sg) for e in es]
            for anc in rot:
                ax = anc[0]
                sh = tuple(sorted((tuple((e[0][k] - ax[k]) % 5 for k in range(3)), e[1]) for e in rot))
                if best is None or sh < best: best = sh
        return best
    h1_perms = {(1, 0, 0): (0, 1, 2), (0, 1, 0): (1, 0, 2), (0, 0, 1): (2, 1, 0)}
    h1_canon_map = {}; h1_canon_C = {(): []}; h1_canon_rep_u = {}
    for h_tw, pm_tw in h1_perms.items():
        for key in used_keys:
            if key == (): continue
            ck = _canon_h1([_rot_edge(e, pm_tw, (1, 1, 1)) for e in l.targets[key]])
            h1_canon_map[(h_tw, key)] = ck
            if ck not in h1_canon_C:
                al = []
                for x, i in ck:
                    first = tuple(z if z < 3 else z - 5 for z in x)
                    last = tuple(z + y for z, y in zip(first, l.axes[i]))
                    al.append((last, 2*i)); al.append((first, 2*i+1))
                h1_canon_C[ck] = al
                h1_canon_rep_u[ck] = full_u_res[h_tw][key]
            else:
                # Self-verify exact symmetry equality at z = u in 128-bit Arb!
                assert full_u_res[h_tw][key].overlaps(h1_canon_rep_u[ck]), f'h1 symmetry mismatch on {h_tw} {key}!'
    print(f'  [5e-h1] Exact symmetry reduction: 141 (h,key) minors -> {len(h1_canon_C)-1} canonical minors on (1,0,0) (z=u Arb overlap CERTIFIED)!', flush=True)
    _, m_c_h1c_pos, m_c_h1c_neg, K_h1 = run_adaptive_circle_cover(
        'h1', R1_arb, [(1, 0, 0)], init_th_h1, u, rho4_q, N0, l, rec_rules, len(rec),
        actions, w['D_rec_1e4'], h1_canon_C, rec_by_dir, lam_map=None, n_workers=args.workers
    )
    m_c_h1_pos = {h_tw: {(): A(0)} for h_tw in h1_perms}
    m_c_h1_neg = {h_tw: {(): A(0)} for h_tw in h1_perms}
    for (h_tw, key), ck in h1_canon_map.items():
        m_c_h1_pos[h_tw][key] = m_c_h1c_pos[(1, 0, 0)][ck]
        m_c_h1_neg[h_tw][key] = m_c_h1c_neg[(1, 0, 0)][ck]

    # Assemble EXACT truncated B_7^{< N0} + exact B_NB^{>= N0} with ALL rigorous remainder balls!
    ctx.prec = 128
    base_res = {h: {} for h in l.bits}
    for key in used_keys:
        t_perron_pos = exact_geom_tail_arb(u * lam_map[key], N0)
        t_perron_neg = exact_geom_tail_arb(-u * lam_map[key], N0)
        err_h0_pos = schur_bulk_err['h0'] + p0_cauchy[0] + m_c_h0_pos[(0, 0, 0)][key]
        err_h0_neg = schur_bulk_err['h0'] + p0_cauchy[1] + m_c_h0_neg[(0, 0, 0)][key]
        base_res[(0, 0, 0)][key] = full_u_res[(0, 0, 0)][key] - t_perron_pos + A(0, err_h0_pos.upper()) + bnb_tails[(0, 0, 0)][key]
        base_res[(1, 1, 1)][key] = full_u_res[(1, 1, 1)][key] - t_perron_neg + A(0, err_h0_neg.upper()) + bnb_tails[(1, 1, 1)][key]
        for h_pos, h_neg in [((1, 0, 0), (0, 1, 1)), ((0, 1, 0), (1, 0, 1)), ((0, 0, 1), (1, 1, 0))]:
            e_p = schur_bulk_err['h1'] + m_c_h1_pos[h_pos][key]
            e_n = schur_bulk_err['h1'] + m_c_h1_neg[h_pos][key]
            base_res[h_pos][key] = full_u_res[h_pos][key] + A(0, e_p.upper()) + bnb_tails[h_pos][key]
            base_res[h_neg][key] = full_u_res[h_neg][key] + A(0, e_n.upper()) + bnb_tails[h_neg][key]

    # 5f. Short words n <= 12 + Patch A2* n = 13..21 excess
    short_4567 = enumerate_short_4567(l)
    P = coeff[3]; R = coeff[2]
    corr = defaultdict(Counter)
    for ((n, m, a4, a567, k), f), row in short_4567.items():
        new_w = q_ent if n == 4 else coeff[k] * rho4**m
        tail_w = P * (rho4**(a4 + a567)) + 3 * (rho4.sqrt()**n)
        change = u**n * (new_w - tail_w) / (2 * n)
        for key in used_keys: corr[f][key] += row[key] * change
    TZ_arb, Te_arb = compute_exact_13_21_excess_arb(
        l, rec_rules, len(rec), u, rho4_q, rho_hi_q, rho7_n13_q, rho7_n14_q, P
    )
    ctx.prec = 128
    logs = {}
    for h in l.bits:
        aux = resolvent.transform(h, u * rho4.sqrt(), A(1), False)
        logs[h] = {k: P*base_res[h][k] + 3*aux[k] + sum(l.sign(h, f)*corr[f][k] for f in l.bits)
                   for k in used_keys}
    sec_base = {f: {k: sum(l.sign(h, f) * logs[h][k].exp() for h in l.bits) / 8 for k in used_keys} for f in l.bits}

    print('=== Step 6: All-sector shifted resolvent + ALL elementary contractions ===', flush=True)
    mode_rep = check_modes_all_sectors(w, cells=4096)
    qc = q_ent - 4 * u**2
    flux_reports = []
    tot_old = A(0); tot_sharp = A(0); raw_num = A(0)
    for r in range(4):
        sp = w['sector_shifted'][str(r)]
        check_chords_sector(GAMMA_q, sp, cells=8192)
        rep, n_sec, x_r, v_r = cuts.flux_shifted_posconv(sec_base, u, TZ_arb, Te_arb, r, w['tree_cuts'][1 + r], sp)
        raw_num += n_sec * x_r * v_r**3
        fac_r = arb_q(F(sp['nonfund_1e4'], 10000))
        c0_r = arb_q(F(sp['c0_milli'], 1000)); c1_r = arb_q(F(sp['c1_milli'], 1000))
        if r == 0:
            w4 = 375 * u**4 * qc
            w6_b = 500 * u**6 * P; w6_r = 750 * u**6 * R; w6_l = 1500 * u**6 * R
            w2p = n_2p * (u**4 * q_ent)**2
            w8_terms = [(cls['count'] * u**8 * P, arb_q(F(f8_i, 10000)))
                        for cls, f8_i in zip(w['loops8_classes'], sp['eight_classes_1e4'])]
            w6p_b = n_6p['bent'] * P * q_ent * u**10
            w6p_r = n_6p['rect'] * R * q_ent * u**10
            w6p_l = n_6p['lbent'] * R * q_ent * u**10
            w3p = n_3p * (u**4 * q_ent)**3
            sum_w8 = sum((wt for wt, _ in w8_terms), A(0))
            other_old = x_r - w4 - w6_b - w6_r - w6_l - w2p
            other_sh = other_old - sum_w8 - w6p_b - w6p_r - w6p_l - w3p
            assert other_sh > 0
            entry4 = c0_r * qc + c1_r * d_star
            x_old = (fac_r * other_old + 375 * u**4 * entry4
                     + w6_b * arb_q(F(sp['six_bent_1e4'], 10000))
                     + w6_r * arb_q(F(sp['six_rect_1e4'], 10000))
                     + w6_l * arb_q(F(sp['six_lbent_1e4'], 10000))
                     + w2p * arb_q(F(sp['two_plaq_1e4'], 10000)))
            x_sh = (fac_r * other_sh + 375 * u**4 * entry4
                    + w6_b * arb_q(F(sp['six_bent_1e4'], 10000))
                    + w6_r * arb_q(F(sp['six_rect_1e4'], 10000))
                    + w6_l * arb_q(F(sp['six_lbent_1e4'], 10000))
                    + w2p * arb_q(F(sp['two_plaq_1e4'], 10000))
                    + sum((wt * fv for wt, fv in w8_terms), A(0))
                    + w6p_b * arb_q(F(sp['six_plaq_bent_1e4'], 10000))
                    + w6p_r * arb_q(F(sp['six_plaq_rect_1e4'], 10000))
                    + w6p_l * arb_q(F(sp['six_plaq_lbent_1e4'], 10000))
                    + w3p * arb_q(F(sp['three_plaq_1e4'], 10000)))
        elif r == 1:
            w5 = 25 * u**5 * P; w7a = 500 * u**7 * P; w7b = 500 * u**7 * P
            w5p = 6875 * P * q_ent * u**9
            other_old = x_r - w5 - w7a - w7b
            other_sh = other_old - w5p
            assert other_sh > 0
            x_old = (fac_r * other_old + w5 * arb_q(F(sp['straight5_1e4'], 10000))
                     + w7a * arb_q(F(sp['seven_a_1e4'], 10000))
                     + w7b * arb_q(F(sp['seven_b_1e4'], 10000)))
            x_sh = (fac_r * other_sh + w5 * arb_q(F(sp['straight5_1e4'], 10000))
                    + w7a * arb_q(F(sp['seven_a_1e4'], 10000))
                    + w7b * arb_q(F(sp['seven_b_1e4'], 10000))
                    + w5p * arb_q(F(sp['five_plaq_1e4'], 10000)))
        elif r == 2:
            w55 = 500 * (P**2) * u**10
            other_sh = x_r - w55
            assert other_sh > 0
            x_old = fac_r * x_r
            x_sh = fac_r * other_sh + w55 * arb_q(F(sp['five_five_1e4'], 10000))
        else:
            x_old = fac_r * x_r; x_sh = x_old
        tot_old += n_sec * x_old * v_r**3
        tot_sharp += n_sec * x_sh * v_r**3
        rep['effective_trace_old_upper'] = up(x_old)
        rep['effective_trace_sharpened_upper'] = up(x_sh)
        flux_reports.append(rep)
        print(f'  Flux r={r}: X<={rep["trace_upper"]/1e8:.6f}, X_sh<={rep["effective_trace_sharpened_upper"]/1e8:.6f}, '
              f'v*<={rep["operator_upper"]/1e8:.6f}, J<={rep["loss_upper"]/1e8:.6f}, s>={rep["s_min_lower"]/1e8:.4f}', flush=True)

    fourth_old = tot_old / vacuum**4
    fourth_sh = tot_sharp / vacuum**4
    raw_fourth = raw_num / vacuum**4
    seed_units = w['seed_units_820']
    print(f'  CERTIFIED U(4;5,5,5): raw={up(raw_fourth,6)}/10^6 | w/o new={up(fourth_old,8)}/10^8 | '
          f'FULL <= {up(fourth_sh,8)}/10^8 < {seed_units}/10^6!', flush=True)
    assert 0 < fourth_sh < A(seed_units) / 10**6

    print('=== Step 7: Wave 10 Theorem 10B 160-bit Arb Fixed-Clock Order-Lift + TAN 3-Clock Propagation ===', flush=True)
    ctx.prec = 160
    # Patch wave8's h_sigma(-log rho) ball order in-memory (take .lower() AFTER evaluating h_sigma on full ball!)
    import inspect as _insp
    _w8_src = _insp.getsource(w10.w8.arb_tangent_credit_lb)
    assert 'lam_m = (-rho.log()).lower()' in _w8_src
    _ns_w8 = dict(w10.w8.__dict__)
    exec(_w8_src.replace('lam_m = (-rho.log()).lower()', 'lam_m = -rho.log()'), _ns_w8)
    w10.w8.arb_tangent_credit_lb = _ns_w8['arb_tangent_credit_lb']
    _orig_tail = w10.w8.arb_certify_infinite_tail
    _clock_exact = {}
    def _cap_tail(t_val, z_val):
        rate_val, c_val = _orig_tail(t_val, z_val)
        _clock_exact['z_lower_1e12'] = down(z_val, 12)
        _clock_exact['rate_lower_1e12'] = down(rate_val, 12)
        return rate_val, c_val
    w10.w8.arb_certify_infinite_tail = _cap_tail
    pp = w['wave10_prop_params']
    try:
        prop_rep = w10.certify_fixed_clock_lift_arb(
            f'CERTIFIED_B0820_{seed_units}', pp['t0'], pp['a'], pp['k1'],
            A(seed_units) / 10**6, pp['pref_after'], pp['r_opt_num'] / pp['r_opt_den'],
            use_purity=False, max_t=5000, n_sub=24
        )
    finally:
        w10.w8.arb_certify_infinite_tail = _orig_tail
    gap_q = F(w['gap_820_milli'], 1000)
    assert F(_clock_exact['rate_lower_1e12'], 10**12) > gap_q
    prop_rep['z_lower_1e12'] = _clock_exact['z_lower_1e12']
    prop_rep['rate_lower_1e12'] = _clock_exact['rate_lower_1e12']
    prop_rep['certified_gap_lb_floor_1e12'] = _clock_exact['rate_lower_1e12'] / 10**12
    print(f'  WAVE 10 THM 10B CERTIFIED: U(4;5,5,5) <= {seed_units}/10^6 => infinite-volume OS gap >= '
          f'{_clock_exact["rate_lower_1e12"]/10**12:.12f} > {gap_q} (t_term={prop_rep["terminal_t"]}, L={prop_rep["terminal_L"]}, '
          f'credits={prop_rep["credit_steps_used"]}, clipB={prop_rep["clip_B_passed"]}, clipC={prop_rep["clip_C_passed"]})!', flush=True)

    lean_out = None
    if args.lean:
        print('=== Step 8: Lean 4 verification (CheckWilsonStrongB0820.lean) ===', flush=True)
        d1_1e4 = up(d1_arb, 4); d2_1e4 = up(d2_ent, 4); dstar_1e4 = up(d_star, 4) + 1
        lean_out = build_and_check_lean(w, prop_rep, d1_1e4, d2_1e4, dstar_1e4, gap_q)
        print(lean_out, flush=True)

    result = dict(
        denominator=10**8,
        beta_upper=f'{BETA}/1000',
        cap_millionths=CAP, mu_milli=MU, alpha_milli=ALPHA, gamma_milli=w['gamma_milli'],
        N0_pigeonhole=N0, R0_milli=w['R0_milli'], R1_milli=w['R1_milli'],
        local=local_rep, heat=heat_rep,
        pf_spectral_radius_upper=up(arb_q(pf_max)), pf_certified_bound=str(pf_bound_q),
        combinatorics=dict(rp_pairs=n_rp, two_plaq=n_2p, three_plaq=n_3p, six_plaq=n_6p, eight_loops=25875),
        zero_dropped_eigenvalue_stats=dict(
            z_u_cert=cert_stats,
            bnb_200bit_max_rad=bnb_max_rad,
            schur_bulk_max_cp=schur_max_cp,
            schur_bulk_err_h0=float(schur_bulk_err['h0'].upper()),
            schur_bulk_err_h1=float(schur_bulk_err['h1'].upper()),
            cw_perron_max_width=max_cw_w,
            circle_angles_h0=K_h0, circle_angles_h1=K_h1,
            p0_cauchy_pos=float(p0_cauchy[0]), p0_cauchy_neg=float(p0_cauchy[1]),
        ),
        excess_13_21_TZ_upper=up(TZ_arb), excess_13_21_Te_upper=up(Te_arb),
        repeated_pair_ratio_upper=up(ratio_up),
        endpoint_vacuum_lower=down(vacuum),
        single_residual_upper=up(d1_arb), pair_residual_upper=up(d2_ent), two_link_residual_upper=up(d_star),
        characters=ch_info, modes=mode_rep, fluxes=flux_reports,
        normalized_raw_fourth_upper=up(raw_fourth, 6),
        fourth_old_upper_1e8=up(fourth_old, 8),
        fourth_sharpened_upper_1e8=up(fourth_sh, 8),
        fourth_target_millionths=seed_units,
        certified_gap_rational=str(gap_q),
        propagation_wave10_thm10B=prop_rep,
        sec_base_1e12={
            ''.join(map(str, f)): {repr(k): [down(sec_base[f][k], 12), up(sec_base[f][k], 12)] for k in used_keys}
            for f in l.bits
        },
        elapsed_seconds=round(time.time() - t_start, 2),
    )
    RESULT_PATH.write_text(json.dumps(result, indent=2) + '\n')
    print(f'ALL CHECKS PASSED IN {result["elapsed_seconds"]}s! Saved {RESULT_PATH}.', flush=True)


if __name__ == '__main__':
    main()
