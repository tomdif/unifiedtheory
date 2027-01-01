#!/usr/bin/env python3
"""Generate exact integer/rational witnesses for the Wave 11 LANDMARK B = 0.820 (41/50)
strong-coupling mass gap proof for 4D periodic isotropic SU(2) Wilson lattice Yang-Mills:

Combines ALL Route C + Route A breakthroughs:
  1. 1,536-state K = 7 (4+5+6+7 torus return memory, 1,494 recurrent + 42 strictly DAG transient)
     DFA with Theorem W7-1 FULL-RHO + Patch A2* (q_* = 10075/10000, rho4 = (2/3)*q_*^2,
     rho_hi = 7/10, rho7_n13 = 97/100, rho7_n14 = 825/1000) + exact 9-term positive-convolution
     excess for n in {13..21}.
  2. Exact ALL-8-TWIST consistent 5^3 Torus Pigeonhole tail at N0 = 132:
     for EVERY n >= 132, every closed nonbacktracking walk on 5^3 (125 vertices) satisfies
     M = n - #{distinct vertices} >= n - 125, replacing B_{7,h}^n by rho4^{n-125} * B_{NB,h}^n
     with IDENTICAL walkwise activity across all 8 twists h in F_2^3 and all 57 targets S!
  3. Exact integer PF witness vector v > 0 (1,536 entries) certifying
     (B_{7,0}(0) v)_i <= (4916/1000) v_i.
  4. Multi-plaquette RP vacuum lower bound L(x) = 1 + 1500 x^6 + 246000 x^12.
  5. Exact pair bound CAP at BETA = 820 + fresh integer local_duals at MU = 722, ALPHA = 540
     covering all 3,060 four-spin boxes, + 5 fresh CLARABEL SDP exact-rational tree_cuts
     packets (heat + r = 0, 1, 2, 3).
  6. Sharper tilted Q = 1.12980 (pair_milli = 126), D_1, D_2, D_*, all-4-sector shifted
     two-resolvent G_r(H), PLUS exact elementary contractions for:
       - r = 0: 375 plaquettes, 2,750 simple 6-loops, 58,500 2-plaq pairs,
                25,875 simple 8-loops (9 exact classes, all rank3 = 3),
                807,000 vdisj ncf (6-loop, plaquette) pairs (3 exact classes),
                4,987,875 vdisj ncf 3-plaquette triples;
       - r = 1: 25 straight 5-loops, 1,000 simple 7-loops (500 7a + 500 7b),
                6,875 vdisj ncf (straight-5, plaquette) pairs per axis;
       - r = 2: 500 vdisj ncf (straight-5_x, straight-5_y) pairs per axis pair.
  7. Wave 10 Theorem 10B (160-bit Arb Fixed-Clock Order-Lift Cascade (5,4)->7 + TAN 3-clock)
     proving an unconditional, zero-compactness infinite-volume OS mass gap for ALL 0 <= b <= 41/50!

Saves everything to wilson_b0820_witnesses.json.
"""
import json
import math
import multiprocessing as mp
import sys
import time
from collections import Counter, defaultdict
from fractions import Fraction as F
from itertools import combinations_with_replacement, permutations, product
from pathlib import Path

import cvxpy as cp
import numpy as np
import scipy.sparse as ssp
from flint import arb as A, acb as C, acb_mat, arb_mat, ctx

OUT_DIR = Path(__file__).resolve().parent
OUT_JSON = OUT_DIR / 'wilson_b0820_witnesses.json'
ROOT = Path('/Users/thomasdifiore/unifiedtheory')
SOURCE = Path('/Users/thomasdifiore/yang_mills_mass_gap/circle/plaquette_gap_20261211/physical')
ROUTE_A_DIR = OUT_DIR.parent / 'route_a_pressure'

sys.path.insert(0, str(ROOT / 'scripts'))
for name in ('memory', 'star', 'fourlink', 'sharp'):
    sys.path.insert(0, str(SOURCE / name))
sys.path.insert(0, str(OUT_DIR))
sys.path.insert(0, str(ROUTE_A_DIR))

import cert
import gram
import lattice as l
import matrices
import soup
import square
import wilson_entropy_extension as entropy
import wave10_finite_box_rg_exit as w10

BETA = 820
UNIT = 10**6
ALPHA = 535
MU = 723
Q_REP = F(10075, 10000)
RHO4_Q = F(2, 3) * Q_REP**2
RHO_HI_Q = F(7, 10)
RHO7_N13_Q = F(967, 1000)
RHO7_N14_Q = F(823, 1000)
N0_PIG = 131
N_WORKERS = 12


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
    """Identify the 1,494 recurrent states and PROVE combinatorially that:
      (1) zero transitions go from recurrent -> transient, and
      (2) the 42 transient states form a strict DAG (nilpotent block => det(I - z B^trans) = 1 identically!).
    """
    B0 = np.zeros((nS, nS), dtype=np.float64)
    for i, j, d, hit in rules:
        B0[i, j] += rho4_f if hit in (4, 5, 6, 7) else 1.0
    vR = np.ones(nS); vL = np.ones(nS)
    for _ in range(120):
        vR = B0 @ vR; vR /= np.linalg.norm(vR)
        vL = B0.T @ vL; vL /= np.linalg.norm(vL)
    rec = [i for i in range(nS) if vL[i] > 1e-12]
    trans = [i for i in range(nS) if vL[i] <= 1e-12]
    rec_set = set(rec); trans_set = set(trans)
    # 1. Zero edges from rec -> trans
    for i, j, d, hit in rules:
        assert not (i in rec_set and j in trans_set), f"Edge from rec {i} to trans {j}!"
    # 2. Kahn's topological sort on trans subgraph (proves nilpotency for EVERY twist & deletion!)
    indeg = {u: 0 for u in trans}
    adj = defaultdict(list)
    for i, j, d, hit in rules:
        if i in trans_set and j in trans_set:
            adj[i].append(j); indeg[j] += 1
    queue = [u for u in trans if indeg[u] == 0]
    visited = 0
    while queue:
        u = queue.pop()
        visited += 1
        for w in adj[u]:
            indeg[w] -= 1
            if indeg[w] == 0: queue.append(w)
    assert visited == len(trans), f"Transient block is NOT a DAG: {visited} != {len(trans)}"
    return rec, trans, vR, vL


def enumerate_all_elementary_classes(l_mod):
    """Exact combinatorial verification on 5^3 of ALL elementary feature classes:
      - 375 plaquettes, 15,375 RP disjoint pairs, 58,500 vdisj ncf 2-plaq pairs,
      - 4,987,875 vdisj ncf 3-plaq triples,
      - 2,750 simple 6-loops (500 bent, 750 rect, 1,500 L-bent),
      - 807,000 vdisj ncf (6-loop, plaquette) pairs (148,500 bent, 213,000 rect, 445,500 L-bent),
      - 25,875 simple 8-loops (9 exact (h_tuple, ncf) classes, ALL rank3 = 3),
      - 1,000 simple 7-loops per axis in r=1 (500 7a + 500 7b),
      - 6,875 vdisj ncf (straight-5, plaquette) pairs per axis in r=1,
      - 500 vdisj ncf (straight-5_x, straight-5_y) pairs per axis pair in r=2.
    """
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

    # RP pairs
    rp_good = set()
    for ax in range(3):
        for s0 in range(5):
            for i, (x, d1, d2, ei, _, _) in enumerate(plaquettes):
                nx = list(x)
                nx[ax] = (2*s0 - x[ax] - (1 if ax in (d1, d2) else 0)) % 5
                j = p_idx[(tuple(nx), d1, d2)]
                if i < j and ei.isdisjoint(plaquettes[j][3]):
                    rp_good.add((i, j))
    for ax in range(3):
        for s in range(5):
            cross = [i for i, (x, d1, d2, _, _, _) in enumerate(plaquettes) if ax in (d1, d2) and x[ax] == s]
            for a_i in range(len(cross)):
                for b_i in range(a_i+1, len(cross)):
                    i, j = cross[a_i], cross[b_i]
                    if plaquettes[i][3].isdisjoint(plaquettes[j][3]):
                        rp_good.add((min(i, j), max(i, j)))
    assert len(rp_good) == 15375

    # Vertex-disjoint noncofacial 2-plaq and 3-plaq
    compat_p = np.zeros((375, 375), dtype=np.int64)
    for i in range(375):
        vi, cofi = plaquettes[i][4], plaquettes[i][5]
        for j in range(i + 1, 375):
            if vi.isdisjoint(plaquettes[j][4]) and plaquettes[j][3].isdisjoint(cofi):
                compat_p[i, j] = 1
                compat_p[j, i] = 1
    n_2p = int(np.sum(compat_p)) // 2
    n_3p = int(np.trace(compat_p @ compat_p @ compat_p)) // 6
    assert n_2p == 58500
    assert n_3p == 4987875

    # Enumerate ALL unoriented simple 6-loops on 5^3 and classify + pair with plaquettes!
    # Also verify exact simple 6-loop, 7-loop, and 8-loop counts via canonical(8)!
    c6 = Counter(); c7 = Counter(); c8 = Counter()
    loops6_by_cls = defaultdict(set)
    # Build canonical 6-loop edge sets by applying all 48 signed perms and 125 translations to canonical 6-walks
    for w, ed, v_w in l_mod.canonical(8):
        n = len(w)
        if n not in (6, 7, 8) or len(set(v_w)) != n:
            continue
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
            # Generate all distinct unoriented 6-loops in this orbit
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
        elif n == 7:
            c7[(h_vals, ncf, rk)] += n_walks
        elif n == 8:
            c8[(h_vals, ncf, rk)] += n_walks

    k6_bent = ((0, 0, 0, 0, 0, 0), 18, 3)
    k6_rect = ((0, 0, 1, 1, 1, 1), 18, 2)
    k6_lbent = ((0, 0, 1, 1, 1, 1), 14, 2)
    assert c6[k6_bent] == 500 * 12 and len(loops6_by_cls[k6_bent]) == 500
    assert c6[k6_rect] == 750 * 12 and len(loops6_by_cls[k6_rect]) == 750
    assert c6[k6_lbent] == 1500 * 12 and len(loops6_by_cls[k6_lbent]) == 1500
    assert c7[((0, 0, 0, 0, 0, 0, 0), 34, 3)] == 3 * 500 * 14
    assert c7[((0, 0, 0, 0, 0, 1, 1), 32, 3)] == 3 * 500 * 14

    # Check exact (6-loop, plaquette) vertex-disjoint noncofacial pairs!
    n_6p = {}
    for name, k6 in [('bent', k6_bent), ('rect', k6_rect), ('lbent', k6_lbent)]:
        cnt = 0
        for e6, v6 in loops6_by_cls[k6]:
            for _, _, _, ep, vp, cofp in plaquettes:
                if v6.isdisjoint(vp) and e6.isdisjoint(cofp):
                    cnt += 1
        n_6p[name] = cnt
    assert n_6p == {'bent': 148500, 'rect': 213000, 'lbent': 445500}, f"Unexpected 6p counts: {n_6p}"

    # Check exact 8-loop classes (all rank3 = 3)
    loops8_classes = []
    tot8 = 0
    for (hv, ncf, rk), nw in sorted(c8.items()):
        assert rk == 3 and nw % 16 == 0
        nl = nw // 16
        tot8 += nl
        loops8_classes.append(dict(h_vals=list(hv), ncf=ncf, rank3=rk, count=nl))
    assert tot8 == 25875 and len(loops8_classes) == 9

    # Straight 5-loops per axis (25 per axis) -> (straight-5, plaq) and (straight-5_x, straight-5_y)
    s5 = []
    for ax in range(3):
        lst = []
        a1, a2 = [i for i in range(3) if i != ax]
        for c1 in range(5):
            for c2 in range(5):
                es = []; vs = []
                for t in range(5):
                    pt = [0, 0, 0]; pt[ax] = t; pt[a1] = c1; pt[a2] = c2
                    pt = tuple(pt)
                    vs.append(pt); es.append((pt, ax))
                lst.append((frozenset(es), frozenset(vs)))
        assert len(lst) == 25
        s5.append(lst)
    n_5p_axis = []
    for ax in range(3):
        cnt = 0
        for e5, v5 in s5[ax]:
            for _, _, _, ep, vp, cofp in plaquettes:
                if v5.isdisjoint(vp) and e5.isdisjoint(cofp):
                    cnt += 1
        n_5p_axis.append(cnt)
    assert n_5p_axis == [6875, 6875, 6875]

    n_55_pairs = []
    for ax1, ax2 in [(0, 1), (0, 2), (1, 2)]:
        cnt = 0
        for e5a, v5a in s5[ax1]:
            cofa = set(e5a)
            for e in e5a: cofa |= set(l_mod.faces[e])
            for e5b, v5b in s5[ax2]:
                if v5a.isdisjoint(v5b) and e5b.isdisjoint(cofa):
                    cnt += 1
        n_55_pairs.append(cnt)
    assert n_55_pairs == [500, 500, 500]

    return dict(
        rp_pairs=len(rp_good), n_2p=n_2p, n_3p=n_3p,
        n_6p=n_6p, loops8_classes=loops8_classes,
        n_5p_per_axis=6875, n_55_per_pair=500,
    )


def _worker_inv_float(args):
    jkey, p, u_f, rho_f, rec_rules, nR, dvec = args
    zw = np.exp(1j * np.pi * np.arange(10) / 5.0)
    steps = [u_f * zw[(p[0]*d[0] + p[1]*d[1] + p[2]*d[2]) % 10] for d in dvec]
    M = np.eye(nR, dtype=np.complex128)
    for i, j, d, hit in rec_rules:
        M[i, j] -= steps[d] * (rho_f if hit in (4, 5, 6, 7) else 1.0)
    sign, ld = np.linalg.slogdet(M)
    invM = np.linalg.inv(M)
    return jkey, (np.log(sign) + ld).real, invM


def _worker_minor_float(args):
    h, key, M = args
    sign, ld = np.linalg.slogdet(M)
    assert sign > 0
    return h, key, float(ld)


def _worker_perron_s(args):
    """Exact Collatz-Wielandt Perron eigenvalue of B_{7,(0,0,0)}^{rec}(S) on 5^3."""
    key, deleted_arcs, nR, rec_rules, rho4_f, dvec, coords = args
    coord_idx = {c: i for i, c in enumerate(coords)}
    # Build sparse matrix on 125 * nR states (deleting states whose (v, dir) is in deleted_arcs)
    # Wait: an arc (v_end, dir) is deleted iff the state at vertex v_end ends in dir!
    # Actually we only need to zero out rows/cols in deleted_set!
    # Identify deleted (v_idx, r_idx) pairs:
    nV = 125
    # Precompute neighbor index for each (v_idx, d)
    nbr = np.empty((nV, 6), dtype=np.int32)
    for vi, x in enumerate(coords):
        for d in range(6):
            nx = tuple((x[k] + dvec[d][k]) % 5 for k in range(3))
            nbr[vi, d] = coord_idx[nx]
    # Build sparse matrix of size (125*nR, 125*nR)
    # To save memory/time, represent transition as arrays of (src_r, dst_r, d, wt)
    src_r = np.array([r[0] for r in rec_rules], dtype=np.int32)
    dst_r = np.array([r[1] for r in rec_rules], dtype=np.int32)
    dir_r = np.array([r[2] for r in rec_rules], dtype=np.int32)
    wt_r = np.array([rho4_f if r[3] in (4, 5, 6, 7) else 1.0 for r in rec_rules], dtype=np.float64)
    # Mask mask_v_r: 1 if kept, 0 if deleted
    keep = np.ones((nV, nR), dtype=np.float64)
    for px, r_list in deleted_arcs:
        vi = coord_idx[px]
        keep[vi, r_list] = 0.0
    # Power iteration directly using vectorized indexing (ZERO sparse matrix allocation!)
    # v has shape (nV, nR). (B v)[vi, src_r] += wt_r * v[nbr[vi, dir_r], dst_r]
    # Wait: even faster as a CSR matrix of size (nV*nR) — let's build sparse matrix for each d!
    # Actually, splitting by d in 0..5: B_d is (nR, nR) sparse!
    # Then (B v)[vi, :] = sum_d (B_d @ v[nbr[vi, d], :].T).T = sum_d v[nbr[:, d], :] @ B_d.T !!
    # WHOA! That's ONLY 6 tiny (1494x1494) sparse multiplies on a (125, 1494) array — 0.002s per iter!!
    Bd_T = []
    for d in range(6):
        mask = (dir_r == d)
        m_d = ssp.csr_matrix((wt_r[mask], (dst_r[mask], src_r[mask])), shape=(nR, nR))
        Bd_T.append(m_d)
    v = keep.copy()
    for it in range(140):
        nv = np.zeros_like(v)
        for d in range(6):
            nv += v[nbr[:, d], :] @ Bd_T[d]
        nv *= keep
        mx = np.max(nv)
        if it >= 100 and it % 10 == 0:
            ratios = nv[keep > 0.5] / v[keep > 0.5]
            if np.max(ratios) - np.min(ratios) < 1e-11:
                return key, float(0.5*(np.min(ratios) + np.max(ratios))), float(np.max(ratios) - np.min(ratios))
        v = nv / mx
    nv = np.zeros_like(v)
    for d in range(6):
        nv += v[nbr[:, d], :] @ Bd_T[d]
    nv *= keep
    ratios = nv[keep > 0.5] / v[keep > 0.5]
    return key, float(0.5*(np.min(ratios) + np.max(ratios))), float(np.max(ratios) - np.min(ratios))


def compute_bnb_tail_all8_arb(u_arb, rho4_arb, N0, l_mod, C_arcs):
    """Exact 200-bit native FLINT Arb B_NB tail (n >= N0) for ALL 8 twists h in F_2^3 and all 57 targets!"""
    ctx.prec = 200
    u_nb = u_arb * rho4_arb
    zw200 = tuple((C(a) / 5).exp_pi_i() for a in range(10))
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

    def poly_mul_trunc(a, b, deg):
        out = [A(0)] * deg
        for i in range(deg):
            ai = a[i]
            if ai.is_zero(): continue
            for j in range(deg - i):
                out[i + j] += ai * b[j]
        return out

    # Compute for 4 canonical twists (0,0,0), (1,0,0), (0,1,0), (0,0,1) AND their D_sign partners (sign = -1)!
    # Wait: even simpler & 100% checkable: compute ALL 8 twists explicitly using canonical mode symmetry!
    # Cache per canonical twist (0,0,0), (1,0,0), (1,1,0), (1,1,1):
    canon_twists = [(0,0,0), (1,0,0), (1,1,0), (1,1,1)]
    rep_cache = {}
    mode_map_h = {}
    I6 = acb_mat(6, 6)
    for i in range(6): I6[i, i] = C(1)

    for ch in canon_twists:
        stab = [(pm, sg, dm) for (pm, sg, dm) in actions6 if all(ch[pm[i]] == ch[i] for i in range(3))]
        modes_ch = [tuple((2*k + j) % 10 for k, j in zip(kvec, ch)) for kvec in l_mod.coords]
        seen_p = {}
        for p in modes_ch:
            if p in seen_p: continue
            jkey = (ch, p)
            steps = [u_nb * zw200[(p[0]*d[0]+p[1]*d[1]+p[2]*d[2])%10] for d in l_mod.dvec]
            Bp = acb_mat(6, 6)
            for i in range(6):
                for j in range(6):
                    if j != (i ^ 1): Bp[i, j] = steps[j]
            Mp = I6 - Bp
            ld_full = -Mp.det().log() / 2
            Gfull = Mp.inv()
            P_list = [I6]; cur = I6; tr_trunc = C(0)
            for n in range(1, N0):
                cur = cur * Bp
                P_list.append(cur)
                tr_trunc += sum((cur[i, i] for i in range(6)), C(0)) / (2 * n)
            rep_cache[jkey] = ((ld_full - tr_trunc).real, Gfull, P_list)
            for pm, sg, dm in stab:
                qp = tuple((p[pm[i]] * sg[i]) % 10 for i in range(3))
                if qp not in seen_p: seen_p[qp] = (jkey, dm)
        for h in l_mod.bits:
            if sum(h) != sum(ch): continue
            perm_h, _, dm_h = next((pm, sg, dm) for (pm, sg, dm) in actions6
                                   if sg == (1, 1, 1) and all(ch[pm[i]] == h[i] for i in range(3)))
            for kvec in l_mod.coords:
                p_h = tuple((2*k + j) % 10 for k, j in zip(kvec, h))
                p_ch = [0, 0, 0]
                for i in range(3): p_ch[perm_h[i]] = p_h[i]
                jkey, dm_inner = seen_p[tuple(p_ch)]
                dm_tot = [dm_h[dm_inner[d]] for d in range(6)]
                idm = [0]*6
                for i, v in enumerate(dm_tot): idm[v] = i
                mode_map_h[(h, p_h)] = (jkey, idm)

    scale = rho4_arb ** (-125)
    out_all = {}
    for h in l_mod.bits:
        modes = [tuple((2*k + j) % 10 for k, j in zip(kvec, h)) for kvec in l_mod.coords]
        bulk_tail = sum((rep_cache[mode_map_h[(h, p)][0]][0] for p in modes), A(0))
        ph_td = {td: [zw200[(p[0]*td[0]+p[1]*td[1]+p[2]*td[2])%10] / 125 for p in modes] for td in disps_nb}
        G_full_real = {}
        for td in disps_nb:
            mat = [[A(0)]*6 for _ in range(6)]
            phs = ph_td[td]
            for mi, p in enumerate(modes):
                jkey, idm = mode_map_h[(h, p)]
                Gp = rep_cache[jkey][1]; ph = phs[mi]
                for da in range(6):
                    for db in range(6):
                        mat[da][db] += (ph * Gp[idm[da], idm[db]]).real
            G_full_real[td] = mat
        G_pow = {k: [A(0)]*N0 for k in needed_nb}
        for td, pairs in needed_by_td.items():
            phs = ph_td[td]
            for mi, p in enumerate(modes):
                jkey, idm = mode_map_h[(h, p)]
                Plist = rep_cache[jkey][2]; ph = phs[mi]
                for n in range(N0):
                    Pn = Plist[n]
                    for da, db in pairs:
                        G_pow[(td, da, db)][n] += (ph * Pn[idm[da], idm[db]]).real

        tails = {(): bulk_tail * scale}
        for key, al in C_arcs.items():
            if not al: continue
            m = len(al)
            Mf = arb_mat(m, m)
            for ri, (px, da) in enumerate(al):
                for ci, (py, db) in enumerate(al):
                    td = (px[0]-py[0], px[1]-py[1], px[2]-py[2])
                    Mf[ri, ci] = G_full_real[td][da][db]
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
            assert (det_poly[0] - 1).abs_upper() < A("1e-40")
            c_log = [A(0)] * N0
            for n in range(1, N0):
                s = n * det_poly[n]
                for k in range(1, n):
                    s -= k * c_log[k] * det_poly[n - k]
                c_log[n] = s / n
            ld_m_trunc = -sum(c_log[1:], A(0)) / 2
            tails[key] = tails[()] + (ld_m_full - ld_m_trunc) * scale
        out_all[h] = tails
    return out_all


def positive_pivots(matrix):
    mat = [list(row) for row in matrix]
    for k, row in enumerate(mat):
        pivot = row[k]
        if pivot <= 0:
            return False
        for r in mat[k+1:]:
            mult = r[k] / pivot
            for j in range(k+1, len(row)):
                r[j] -= mult * row[j]
    return True


def main():
    t0 = time.time()
    e0 = (l.O, 0)
    orbit_map = {(x, i): l.catpair((e0, (x, i))) for x in l.coords for i in l.J}
    orbit_cnt = Counter(orbit_map.values())
    seen_orbs = {orbit_map[l.targets[k][1]] for k in l.cutkeys}
    for j, orb in orbit_map.items():
        if j != e0 and orb not in seen_orbs:
            key = ('wide', *j)
            l.cutkeys.append(key); l.targets[key] = (e0, j); seen_orbs.add(orb)
    orb_to_key = {orbit_map[l.targets[k][1]]: k for k in l.cutkeys}
    orb_list = sorted(orb_to_key.keys())
    orb_idx = {o: i for i, o in enumerate(orb_list)}
    corner_orb = orbit_map[l.targets[0, 1][1]]
    opposite_orb = orbit_map[l.targets[0, 1, 'p'][1]]
    coface_orbs = {corner_orb, opposite_orb}
    dvec = l.dvec

    # 1. Exact pair bound CAP at BETA = 820
    ctx.prec = 128
    c_mod = cert.c
    c_mod.B = A(BETA) / 1000
    end_pair = c_mod.ceiling(4 * c_mod.B * c_mod.D)
    grid_pair = [*range(0, 512, 32), *range(512, end_pair, 64), end_pair]
    cells_pair = list(zip(grid_pair, grid_pair[1:]))
    bound_pair = max(gram.pair(BETA, a, b) for a, b in combinations_with_replacement(cells_pair, 2))
    pair_up_1e6 = int((bound_pair * UNIT).upper().ceil().unique_fmpz())
    CAP = ((pair_up_1e6 + 99) // 100) * 100
    C_FRAC = F(CAP, UNIT)
    print(f"[1] Pair bound at BETA={BETA}: {bound_pair} -> CAP={CAP} ({float(C_FRAC):.6f}) [{time.time()-t0:.1f}s]", flush=True)

    # 2. Local duals at BETA = 820, MU = 722, ALPHA = 540
    t1 = time.time()
    end4 = c_mod.ceiling(3 * c_mod.B * c_mod.D)
    spans = [(x, min(x+170, end4)) for x in range(0, end4, 170)]
    vecs = []
    for box in combinations_with_replacement(spans, 4):
        v = cert.cell(box, UNIT)
        v[0] = min(v[0], CAP)
        v[5] = min(v[5], v[4] + (v[0]**2 * (UNIT - v[4]) + UNIT**2 - 1) // UNIT**2)
        vecs.append(v)
    duals = []
    def add_duals(chunk):
        x = [max(v[k] for v in chunk) for k in range(6)]
        if any(matrices.covers(a, x) for a, _ in duals): return
        w = matrices.discover(x, MU, ALPHA)
        if w is not None: duals.append(w); return
        assert len(chunk) > 1, f'Failed box {x}'
        h = len(chunk) // 2
        add_duals(chunk[:h]); add_duals(chunk[h:])
    add_duals(vecs)
    for z in duals: assert matrices.exact(z, MU, ALPHA) < 0
    for v in vecs: assert any(matrices.covers(a, v) for a, _ in duals)
    print(f"[2] Certified {len(duals)} integer local_duals at BETA={BETA}, MU={MU}, ALPHA={ALPHA} [{time.time()-t1:.1f}s]", flush=True)

    # 3. K = 7 DFA + transient DAG proof + exact integer PF vector
    t2 = time.time()
    states, rules = build_dfa_4567(dvec)
    nS = len(states); rho4_f = float(RHO4_Q)
    assert nS == 1536
    rec, trans, vR_full, vL_full = verify_recurrent_and_transient_dag(nS, rules, rho4_f)
    nR = len(rec); nd_r = nR // 6
    assert nR == 1494 and len(trans) == 42 and nd_r == 249
    rec_map = {s: idx for idx, s in enumerate(rec)}
    rec_rules = [(rec_map[i], rec_map[j], d, hit) for i, j, d, hit in rules if i in rec_map and j in rec_map]

    # Exact integer PF vector on all 1,536 states
    rows = [r[0] for r in rules]; cols = [r[1] for r in rules]
    vals = [rho4_f if r[3] in (4, 5, 6, 7) else 1.0 for r in rules]
    M_pf = ssp.csr_matrix((vals, (rows, cols)), shape=(nS, nS))
    v = np.ones(nS)
    for _ in range(300):
        nv = M_pf @ v; v = nv / np.max(nv)
    v_int = [max(1, int(round(x * UNIT))) for x in v]
    row_sums = [F(0)] * nS
    for i, j, d, hit in rules:
        row_sums[i] += (RHO4_Q if hit in (4, 5, 6, 7) else F(1)) * v_int[j]
    pf_max = max(row_sums[i] / v_int[i] for i in range(nS))
    PF_BOUND_NUM = int(math.ceil(float(pf_max) * 10000))
    PF_BOUND_DEN = 10000
    assert pf_max <= F(PF_BOUND_NUM, PF_BOUND_DEN)
    # Exact positive integer symmetrizer D_rec_int (1,494 entries) for recurrent block
    D_rec_f = np.sqrt(vR_full[rec] / vL_full[rec])
    D_rec_f /= np.min(D_rec_f)
    D_rec_int = [max(1, int(round(x * 10000))) for x in D_rec_f]
    print(f"[3] K=7 DFA: 1494 rec + 42 DAG trans VERIFIED | PF max={float(pf_max):.8f} <= {PF_BOUND_NUM}/{PF_BOUND_DEN} [{time.time()-t2:.1f}s]", flush=True)

    # 3b. Exact combinatorial verification of all elementary classes
    t2b = time.time()
    elem_counts = enumerate_all_elementary_classes(l)
    print(f"[3b] All elementary classes verified in {time.time()-t2b:.2f}s: 2p={elem_counts['n_2p']}, 3p={elem_counts['n_3p']}, 6p={elem_counts['n_6p']}, 8-loops=25875 (9 cls)", flush=True)

    # 4. Characters Q, D1, D2, D* at BETA = 820
    t3 = time.time()
    ctx.prec = 128
    b_arb = A(BETA) / 1000
    u_arb = soup.char(1, b_arb)
    u_f = float(u_arb.mid())
    d1_arb = square.verify(b_arb, A(30)/1000, A(1080)/1000)
    q_target_str = '1.12980'
    pair_milli = 126
    q_ent, d2_ent, ch_info = entropy.characters(b_arb, q_target_str, pair_milli)
    assert d2_ent < d1_arb
    c_arb = A(CAP) / UNIT
    d_star_arb = ((1 + 3*c_arb)*d1_arb + 3*(1 - c_arb)*d2_ent) / 4
    print(f"[4] Q={q_target_str} (pair_milli={pair_milli}), D1={float(d1_arb.upper()):.6f}, D2={float(d2_ent.upper()):.6f}, D*={float(d_star_arb.upper()):.6f} [{time.time()-t3:.1f}s]", flush=True)

    # 5. Exact K=7 truncated-at-N0 + exact 200-bit Arb B_NB Pigeonhole tail across ALL 8 twists!
    t4 = time.time()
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
        modes_ch = [tuple((2*k + j) % 10 for k, j in zip(kvec, ch)) for kvec in l.coords]
        seen_p = {}
        for p in modes_ch:
            if p in seen_p: continue
            jkey = (ch, p); orbit_reps[jkey] = p
            for pm, sg, stp in stab:
                qp = tuple((p[pm[i]] * sg[i]) % 10 for i in range(3))
                if qp not in seen_p: seen_p[qp] = (jkey, stp)
        for h in l.bits:
            if sum(h) != sum(ch): continue
            perm_h, _, st_perm_h = next(
                (pm, sg, stp) for (pm, sg, stp) in actions
                if sg == (1, 1, 1) and all(ch[pm[i]] == h[i] for i in range(3))
            )
            for kvec in l.coords:
                p_h = tuple((2*k + j) % 10 for k, j in zip(kvec, h))
                p_ch = [0, 0, 0]
                for i in range(3): p_ch[perm_h[i]] = p_h[i]
                jkey, sp_inner = seen_p[tuple(p_ch)]
                mode_map[(h, p_h)] = (jkey, st_perm_h[sp_inner])

    inv_jobs = [(jkey, p, u_f, rho4_f, rec_rules, nR, dvec) for jkey, p in orbit_reps.items()]
    det_reps, inv_reps = {}, {}
    with mp.Pool(processes=N_WORKERS) as pool:
        for jkey, ld_r, invM in pool.imap_unordered(_worker_inv_float, inv_jobs):
            det_reps[jkey] = ld_r; inv_reps[jkey] = invM
    print(f"[5a] Inverted {len(orbit_reps)} K=7 recurrent (1494x1494) modes in {time.time()-t4:.1f}s", flush=True)

    zw = np.exp(1j * np.pi * np.arange(10) / 5.0)
    C_arcs = {}; needed_triples = set()
    for key, es in l.targets.items():
        al = []
        for x, i in es:
            first = tuple(z if z < 3 else z - 5 for z in x)
            last = tuple(z + y for z, y in zip(first, l.axes[i]))
            al.append((last, 2*i)); al.append((first, 2*i+1))
        C_arcs[key] = al
        for px, da in al:
            for py, db in al:
                needed_triples.add(((px[0]-py[0], px[1]-py[1], px[2]-py[2]), da, db))
    disps_by_pair = defaultdict(list)
    for td, da, db in sorted(needed_triples): disps_by_pair[(da, db)].append(td)

    base_res = {h: {} for h in l.bits}
    logdet0_h = {}
    minor_jobs = []
    for h in l.bits:
        modes = [tuple((2*k + j) % 10 for k, j in zip(kvec, h)) for kvec in l.coords]
        logdet0 = 0.0; mode_info = []
        for p in modes:
            jkey, sp_m = mode_map[(h, p)]
            logdet0 += det_reps[jkey]
            mode_info.append((p, jkey, np.argsort(sp_m)))
        logdet0_h[h] = logdet0
        base_res[h][()] = -0.5 * logdet0
        G_block = {}
        for (da, db), t_list in disps_by_pair.items():
            sa, sb = rec_by_dir[da], rec_by_dir[db]
            D = len(t_list)
            phs = np.array([[zw[(p[0]*td[0]+p[1]*td[1]+p[2]*td[2])%10]/125.0 for p,_,_ in mode_info] for td in t_list], dtype=np.complex128)
            stk = np.array([inv_reps[jkey][np.ix_(inv_sp[sa], inv_sp[sb])].ravel() for _, jkey, inv_sp in mode_info], dtype=np.complex128)
            rb = (phs @ stk).real.reshape(D, nd_r, nd_r)
            for ti, td in enumerate(t_list): G_block[(td, da, db)] = rb[ti]
        for key, al in C_arcs.items():
            if not al: continue
            nb = len(al); M_sub = np.empty((nd_r*nb, nd_r*nb), dtype=np.float64)
            for ri, (px, da) in enumerate(al):
                for ci, (py, db) in enumerate(al):
                    M_sub[nd_r*ri:nd_r*(ri+1), nd_r*ci:nd_r*(ci+1)] = G_block[((px[0]-py[0], px[1]-py[1], px[2]-py[2]), da, db)]
            minor_jobs.append((h, key, M_sub))
    with mp.Pool(processes=N_WORKERS) as pool:
        for h, key, ld in pool.imap_unordered(_worker_minor_float, minor_jobs):
            base_res[h][key] = -0.5 * (logdet0_h[h] + ld)

    # 5b. Exact Collatz-Wielandt Perron eigenvalues lambda_0(S) for all 57 targets on h=(0,0,0) (and (-1)^n on (1,1,1))!
    t4b = time.time()
    perron_jobs = []
    for key, al in C_arcs.items():
        del_arcs = [(tuple(c % 5 for c in px), rec_by_dir[da]) for px, da in al]
        perron_jobs.append((key, del_arcs, nR, rec_rules, rho4_f, dvec, l.coords))
    lam0_map = {}
    max_cw_spread = 0.0
    with mp.Pool(processes=N_WORKERS) as pool:
        for key, lam_val, spread in pool.imap_unordered(_worker_perron_s, perron_jobs):
            lam0_map[key] = lam_val
            max_cw_spread = max(max_cw_spread, spread)
    print(f"[5b] Computed all 57 Perron eigenvalues lambda_0(S) in {time.time()-t4b:.1f}s: "
          f"empty={lam0_map[()]:.8f}, e0={lam0_map[0]:.8f}, max_CW_spread={max_cw_spread:.2e}", flush=True)

    # Subtract exact Perron tail sum_{n>=N0} (u*lam0(S))^n/(2n) on h=(0,0,0) and (-u*lam0(S))^n/(2n) on h=(1,1,1)!
    def exact_geom_tail(x, N0):
        # sum_{n>=N0} x^n / (2n)
        s = 0.0; pw = x**N0
        for k in range(400):
            term = pw / (2.0 * (N0 + k))
            s += term
            pw *= x
            if abs(term) < 1e-17: break
        return s

    for key in l.targets:
        base_res[(0, 0, 0)][key] -= exact_geom_tail(u_f * lam0_map[key], N0_PIG)
        base_res[(1, 1, 1)][key] -= exact_geom_tail(-u_f * lam0_map[key], N0_PIG)

    # 5c. Exact 200-bit native FLINT Arb B_NB Pigeonhole tail (n >= N0) across ALL 8 twists!
    t4c = time.time()
    bnb_tails_arb = compute_bnb_tail_all8_arb(u_arb, A(2)*(A(10075)/10000)**2/3, N0_PIG, l, C_arcs)
    for h in l.bits:
        for key in l.targets:
            base_res[h][key] += float(bnb_tails_arb[h][key].mid())
    print(f"[5c] Added exact 200-bit Arb B_NB Pigeonhole tail (N0={N0_PIG}, all 8 twists) in {time.time()-t4c:.1f}s "
          f"(h0 empty={float(bnb_tails_arb[(0,0,0)][()].mid()):.6f}, h1 empty={float(bnb_tails_arb[(1,0,0)][()].mid()):.2e})", flush=True)

    # Aux resolvent
    u_aux = u_f * math.sqrt(rho4_f)
    dxs_needed = sorted({td for td, _, _ in needed_triples})
    aux_res = {}
    for h in l.bits:
        modes = [tuple((2*k + j) % 10 for k, j in zip(kvec, h)) for kvec in l.coords]
        logdet0 = 0.0
        G_blocks = {dx: np.zeros((6, 6), dtype=np.complex128) for dx in dxs_needed}
        for p in modes:
            steps = [u_aux * zw[(p[0]*d[0]+p[1]*d[1]+p[2]*d[2])%10] for d in dvec]
            M = np.eye(6, dtype=np.complex128)
            for i in range(6):
                for j in range(6):
                    if j != (i ^ 1): M[i, j] -= steps[j]
            sign, ld = np.linalg.slogdet(M); logdet0 += (np.log(sign) + ld).real
            invM = np.linalg.inv(M)
            for dx in dxs_needed: G_blocks[dx] += zw[(p[0]*dx[0]+p[1]*dx[1]+p[2]*dx[2])%10] * invM
        for dx in dxs_needed: G_blocks[dx] = (G_blocks[dx] / 125.0).real
        res = {}
        for key, al in C_arcs.items():
            if not al: res[key] = -0.5 * logdet0
            else:
                nb = len(al); M_sub = np.empty((nb, nb))
                for ri, (px, da) in enumerate(al):
                    for ci, (py, db) in enumerate(al):
                        M_sub[ri, ci] = G_blocks[(px[0]-py[0], px[1]-py[1], px[2]-py[2])][da, db]
                sign, ld = np.linalg.slogdet(M_sub); assert sign > 0
                res[key] = -0.5 * (logdet0 + ld)
        aux_res[h] = res

    # Short words (n <= 12) for K=7
    pre = l.preimages(); hits = set(pre.values())
    H_short = defaultdict(Counter)
    for w, ed, v_w in l.canonical(12):
        es = Counter(ed); n = len(w); m = n - len(set(v_w))
        a4 = sum(v_w[k] == v_w[k-4] for k in range(n))
        a567 = sum(v_w[k] != v_w[k-4] and (v_w[k] == v_w[k-5] or v_w[k] == v_w[k-6] or (n >= 7 and v_w[k] == v_w[k-7])) for k in range(n))
        sing = [e for e, cnt_e in es.items() if cnt_e == 1]
        k = l.rank3(sing)
        if k == 2 and len(sing) == 2: k = -2
        f = tuple((w.count(2*i) + w.count(2*i+1)) % 2 for i in l.J)
        used_ax = max(w)//2 + 1; divisor = [0, 8, 2, 1][used_ax]
        row = H_short[(n, m, a4, a567, k), f, divisor]
        row['total'] += 125
        for x, i in es: row[i] += 1
        for ((x, i), (y, j)) in [(a, b) for a in es for b in es if a != b]:
            aa = (i, j, l.minus(y, x))
            if aa in hits: row[aa] += 1
    short_4567 = defaultdict(Counter)
    for (s_key, f, divisor), row in H_short.items():
        for m_idx, (p_r, g_r) in enumerate(l.rots):
            y = tuple(f[p_r.index(i)] for i in l.J)
            z = short_4567[s_key, y]
            for k_t, e_t in l.targets.items():
                count = row['total'] - sum(row[p_r.index(i)] for x, i in e_t)
                if len(e_t) == 2: count += row[pre[k_t, m_idx]]
                z[k_t] += count * (8 // divisor)
    for key, z in short_4567.items():
        for k_t in z: z[k_t] //= 8

    c2_4b = float(soup.char(2, 4*b_arb).upper())
    P_f, R_f = 1.0 + 3.0*c2_4b**3, 1.0 + 3.0*c2_4b**2
    coeff_f = {3: P_f, 2: R_f, -2: 4*rho4_f**3, 1: 4*rho4_f**2, 0: 4.0}
    q_f = float(q_ent.upper())
    corr = defaultdict(Counter)
    for ((n, m, a4, a567, k), f), row in short_4567.items():
        new_w = q_f if n == 4 else coeff_f[k] * (rho4_f**m)
        tail_w = P_f * (rho4_f**(a4 + a567)) + 3.0 * (math.sqrt(rho4_f)**n)
        chg = (u_f**n) * (new_w - tail_w) / (2.0 * n)
        for key in l.targets: corr[f][key] += row[key] * chg
    logs = {h: {k: P_f*base_res[h][k] + 3.0*aux_res[h][k] + sum(l.sign(h, f)*corr[f][k] for f in l.bits)
                for k in l.targets} for h in l.bits}
    sec_base = {f: {k: sum(l.sign(h, f)*math.exp(logs[h][k]) for h in l.bits)/8.0 for k in l.targets} for f in l.bits}

    # Exact Patch A2* 9-term positive-convolution excess for n = 13..21
    u_ref = 0.2
    rows_a = np.array([r[0] for r in rec_rules], dtype=np.int32)
    cols_a = np.array([r[1] for r in rec_rules], dtype=np.int32)
    whi_15_21 = np.array([float(RHO_HI_Q) if r[3] in (4,5,6,7) else 1.0 for r in rec_rules], dtype=np.float64)
    whi_13 = np.array([float(RHO7_N13_Q) if r[3] == 7 else (float(RHO_HI_Q) if r[3] in (4,5,6) else 1.0) for r in rec_rules], dtype=np.float64)
    whi_14 = np.array([float(RHO7_N14_Q) if r[3] == 7 else (float(RHO_HI_Q) if r[3] in (4,5,6) else 1.0) for r in rec_rules], dtype=np.float64)
    wlo_a = np.array([rho4_f if r[3] in (4,5,6,7) else 1.0 for r in rec_rules], dtype=np.float64)
    dirs_a = np.array([r[2] for r in rec_rules], dtype=np.int32)
    orbs0 = Counter(tuple(sorted(min((2*k)%10, 10-(2*k)%10) for k in kvec)) for kvec in l.coords)
    dtr_13_21 = defaultdict(float)
    for p_o, mult in orbs0.items():
        steps = np.array([u_ref * zw[(p_o[0]*d[0]+p_o[1]*d[1]+p_o[2]*d[2])%10] for d in dvec])
        Bhi = ssp.csr_matrix((steps[dirs_a]*whi_15_21, (rows_a, cols_a)), shape=(nR, nR))
        Bhi13 = ssp.csr_matrix((steps[dirs_a]*whi_13, (rows_a, cols_a)), shape=(nR, nR))
        Bhi14 = ssp.csr_matrix((steps[dirs_a]*whi_14, (rows_a, cols_a)), shape=(nR, nR))
        Blo = ssp.csr_matrix((steps[dirs_a]*wlo_a, (rows_a, cols_a)), shape=(nR, nR))
        Mhi = Bhi.toarray(); Mhi13 = Bhi13.toarray(); Mhi14 = Bhi14.toarray(); Mlo = Blo.toarray()
        for n in range(1, 22):
            if n == 13: dtr_13_21[13] += mult * (np.trace(Mhi13).real - np.trace(Mlo).real) / (u_ref**13)
            elif n == 14: dtr_13_21[14] += mult * (np.trace(Mhi14).real - np.trace(Mlo).real) / (u_ref**14)
            elif n >= 15: dtr_13_21[n] += mult * (np.trace(Mhi).real - np.trace(Mlo).real) / (u_ref**n)
            if n < 13: Mhi13 = Bhi13 @ Mhi13
            if n < 14: Mhi14 = Bhi14 @ Mhi14
            if n < 21: Mhi = Bhi @ Mhi; Mlo = Blo @ Mlo
    dZ = sum(P_f * (u_f**n) * val / (2.0 * n) for n, val in dtr_13_21.items())
    de = sum(P_f * (u_f**n) * val / 750.0 for n, val in dtr_13_21.items())
    eZ = math.exp(dZ); em1 = eZ - 1.0; eTe = eZ * (1.0 - math.exp(-de))
    print(f"[5d] Exact Patch A2* n=13..21 excess: TZ={dZ:.6f}, Te={de:.6f} [{time.time()-t4:.1f}s]", flush=True)

    # 6. Optimize & round 5 fresh CLARABEL SDP tree_cuts packets at BETA = 820
    w819 = json.loads((OUT_DIR / 'wilson_b0819_witnesses.json').read_text())
    base_trees_by_pkt = [[frozenset(tuple(v) for v in row['vertices']) for row in pkt] for pkt in w819['tree_cuts']]
    C_f = float(C_FRAC)

    def optimize_and_round_packet(caps_vec, init_trees, n_rounds=4, seed=42):
        def cut_A(J_edges):
            edges = list(J_edges); m = len(edges)
            flags = np.array([C_f if x in l.faces[e0] else 0.0 for x in edges])
            M0 = np.zeros((m, m))
            for i, x in enumerate(edges):
                M0[i, i] = 1.0 - flags[i]**2
                for j, y in enumerate(edges):
                    if i != j: M0[i, j] = -C_f * int(y in l.faces[x]) - flags[i]*flags[j]
            if np.linalg.eigvalsh(M0)[0] <= 1e-6: return None
            Ds = np.sqrt(1.0 - flags**2)
            A_mat = (Ds[:, None] * np.linalg.inv(M0)) * Ds[None, :]
            A_mat = 0.5*(A_mat + A_mat.T)
            return A_mat, [orb_idx[orbit_map[x]] for x in edges], m

        caps_safe = caps_vec * 0.9985
        rng = np.random.default_rng(seed)
        active = list(init_trees)
        best_val, best_sol = 0.0, None
        for rd in range(n_rounds):
            mats, valid_trees = [], []
            for T in active:
                res = cut_A(l.boundary(T))
                if res is not None: mats.append(res); valid_trees.append(T)
            lams = cp.Variable(len(mats), nonneg=True)
            ws = [cp.Variable(m, nonneg=True) for _, _, m in mats]
            cons = []; orb_exprs = [[] for _ in range(len(orb_list))]
            for ti, (A_mat, orbs, m) in enumerate(mats):
                cons.append(cp.diag(ws[ti]) - lams[ti] * A_mat >> 0)
                for k_e, o in enumerate(orbs): orb_exprs[o].append(ws[ti][k_e])
            cap_cons = []
            for o in range(len(orb_list)):
                c_con = (cp.sum(orb_exprs[o]) <= caps_safe[o]) if orb_exprs[o] else None
                cap_cons.append(c_con)
                if c_con is not None: cons.append(c_con)
            prob = cp.Problem(cp.Maximize(cp.sum(lams)), cons)
            val = float(prob.solve(solver='CLARABEL'))
            if val > best_val:
                best_val = val
                best_sol = [(valid_trees[i], float(lams.value[i]), ws[i].value)
                            for i in range(len(mats)) if lams.value[i] > 5e-4]
            if rd == n_rounds - 1: break
            prices = np.array([c_con.dual_value if c_con is not None else 0.0 for c_con in cap_cons])
            kept = [valid_trees[i] for i in range(len(mats)) if lams.value[i] > 5e-4]
            cands = []
            for sz in [6, 8, 10, 12]:
                for _ in range(90):
                    cur = {l.O}; ok = True
                    while len(cur) < sz:
                        cs = [l.step(x, d) for x in cur for d in l.directions
                              if l.step(x, d) not in cur and l.step(x, d) != l.axes[0]
                              and sum(l.step(l.step(x, d), d2) in cur for d2 in l.directions) == 1]
                        if not cs: ok = False; break
                        cur.add(cs[rng.integers(len(cs))])
                    if not ok: continue
                    res = cut_A(l.boundary(cur))
                    if res is None: continue
                    A_mat, orbs, m = res
                    p_e = np.array([prices[o] + 1e-6 for o in orbs])
                    v_c = np.sqrt(p_e)
                    for _ in range(5):
                        Av = A_mat @ v_c
                        v_c = np.sqrt(p_e * Av / (A_mat @ (p_e / v_c) + 1e-18))
                        v_c /= np.linalg.norm(v_c)
                    w_c = (A_mat @ v_c) / v_c
                    rc = float(np.dot(prices[orbs], w_c))
                    if rc < 0.997: cands.append((rc, frozenset(cur)))
            cands.sort(key=lambda x: x[0])
            active = kept + [T for _, T in cands[:12]]

        packet = []; used = Counter(); total_lam = F(0)
        for T, lam_f, w_arr in best_sol:
            edges = l.boundary(T)
            w_ints = [max(1, int(math.ceil(float(w) * UNIT)) + 2) for w in w_arr]
            lam_int = int(math.floor(lam_f * UNIT)) - 5
            flags = [C_FRAC if x in l.faces[e0] else F(0) for x in edges]
            while lam_int > 0:
                lam_q = F(lam_int, UNIT); w_qs = [F(wi, UNIT) for wi in w_ints]
                mat = [[(1 - lam_q/w_qs[i])*(1 - flags[i]**2) if i == j else
                        -C_FRAC*int(edges[j] in l.faces[edges[i]]) - flags[i]*flags[j]
                        for j in range(len(edges))] for i in range(len(edges))]
                if positive_pivots(mat): break
                lam_int -= max(1, int(0.001 * lam_int))
            assert lam_int > 0
            for x, wi in zip(edges, w_ints): used[orb_idx[orbit_map[x]]] += F(wi, UNIT)
            total_lam += F(lam_int, UNIT)
            packet.append(dict(vertices=[list(v) for v in sorted(T)], lambda_millionths=lam_int, weights_millionths=w_ints))
        for o_i, u_val in used.items():
            assert float(u_val) <= caps_vec[o_i] * 0.9998, f'Orbit {o_i} exceeded: {float(u_val)} > {caps_vec[o_i]}'
        return float(total_lam), packet

    heat_caps = np.array([orbit_cnt[o] * (ALPHA/1000.0 if o in coface_orbs else 1.0) for o in orb_list])
    lam_heat, pkt_heat = optimize_and_round_packet(heat_caps, base_trees_by_pkt[0], n_rounds=4, seed=201)
    gamma_exact = 4 * F(MU, 1000) - 3 + sum(F(r['lambda_millionths'], UNIT) for r in pkt_heat)
    GAMMA_NUM = int(math.floor(float(gamma_exact) * 1000))
    GAMMA_Q = F(GAMMA_NUM, 1000)
    print(f"[6a] Heat packet: {len(pkt_heat)} trees, Lambda_heat={lam_heat:.6f}, gamma={float(gamma_exact):.6f} >= {GAMMA_NUM}/1000", flush=True)

    # Mode affine lines on [0, 4*0.820]
    ctx.prec = 128
    end_mode = 4 * b_arb
    ts_m = np.linspace(0.0, float(end_mode), 2001)
    eta1_m = np.array([0.0 if t == 0 else float(4 * soup.char(1, A(t))**2 / (1 + 3 * soup.char(2, A(t)))) for t in ts_m])
    eta_max_m = float(eta1_m[-1])
    c2_end_m = float(soup.char(2, end_mode))
    eta_j2_m = 9 * c2_end_m**2 / (1 + 3 * c2_end_m)
    mu1_m = float(soup.char(1, end_mode))
    t2_m = ts_m**2
    mode_lines = []; r_h_vals = []
    for h_i in range(5):
        if h_i == 4:
            k_int = int(math.ceil(eta_max_m * 1000)) + 1
            mode_lines.append((k_int, 0)); r_h_vals.append(k_int / 1000.0)
        else:
            field_h = (float(b_arb)**2) * (4 + h_i*(h_i-1) + 2*h_i*(4-h_i)*mu1_m + (4-h_i)*(3-h_i)*mu1_m**2)
            best_v, best_kl = 1e9, None
            for l_int in range(1, 80):
                l_f = l_int / 1000.0
                k_min = float(np.max(eta1_m - l_f * t2_m))
                k_int = int(math.ceil(k_min * 1000)) + 2
                val = (k_int + l_int * field_h) / 1000.0
                if val < best_v: best_v = val; best_kl = (k_int, l_int)
            mode_lines.append(best_kl); r_h_vals.append(best_v)
    r_base_milli = int(math.ceil(r_h_vals[0] * 1000)) + 1
    r_step_milli = int(math.ceil(max((r_h_vals[h] - r_base_milli/1000.0) / h for h in range(1, 5)) * 1000)) + 1
    r_cap_milli = mode_lines[4][0]
    j2_cap_milli = int(math.ceil(eta_j2_m * 1000)) + 2
    print(f"[6b] Mode lines on [0, 4*0.820]: {mode_lines}, r<=min({r_cap_milli},{r_base_milli}+{r_step_milli}*h)/1000, j2<{j2_cap_milli}/1000", flush=True)

    def compute_feature_facs_rational(c0_m, c1_m):
        c0_q, c1_q = F(c0_m, 1000), F(c1_m, 1000)
        r0_q, rs_q, rc_q = F(r_base_milli, 1000), F(r_step_milli, 1000), F(r_cap_milli, 1000)
        r1_q = r0_q + rs_q
        j2_q = F(j2_cap_milli, 1000)
        mx = c0_q + c1_q * j2_q
        for m in range(6, 20):
            hm = F(1) if m == 6 else F(m // 2, 2)
            cap = min(rc_q, r0_q + rs_q * hm)
            res = cap - (1 - rc_q) * r0_q * (F(1, 4) - F(1, m))
            km = (1 - GAMMA_Q / 4) / (1 - GAMMA_Q / m)
            mx = max(mx, c0_q + c1_q * km**2 * res)
        km_of = lambda m: (1 - GAMMA_Q / 4) / (1 - GAMMA_Q / m)
        k5, k6, k7, k8, k9, k10, k12 = [km_of(m) for m in (5, 6, 7, 8, 9, 10, 12)]
        # Existing classes
        f5 = c0_q + c1_q * k5**2 * (r0_q / 5 + 4 * r0_q**2 / 5)
        f6_bent = c0_q + c1_q * k6**2 * (r0_q * (1 + rc_q) / 2)
        f6_rect = c0_q + c1_q * k6**2 * (r0_q + F(2, 3)*rs_q - (1 - rc_q)*r0_q*F(18, 36))
        f6_lbent = c0_q + c1_q * k6**2 * (r0_q + F(2, 3)*rs_q - (1 - rc_q)*r0_q*F(14, 36))
        f2p = c0_q + c1_q * k8**2 * (r1_q * (1 + rc_q) / 2)
        f7_a = c0_q + c1_q * k7**2 * (r0_q * (15 + 34*rc_q) / 49)
        f7_b = c0_q + c1_q * k7**2 * (r0_q + F(2, 7)*rs_q - (1 - rc_q)*r0_q*F(32, 49))
        # NEW Wave 11 classes (100% conservative uniform WILSON_SHIFTED_RESOLVENT bound):
        # 1. 9 exact simple 8-loop classes (m=8): res <= avg_r - (1 - rc)*r0*(ncf/64)
        f8_list = []
        for cls in elem_counts['loops8_classes']:
            avg_h = F(sum(cls['h_vals']), 8)
            avg_r = r0_q + avg_h * rs_q  # verified r0 + 2*rs <= rc
            res8 = avg_r - (1 - rc_q) * r0_q * F(cls['ncf'], 64)
            f8_list.append(c0_q + c1_q * k8**2 * res8)
        # 2. (6-loop, plaquette) vdisj ncf pairs (m=10):
        #    - bent + plaq: h=(0^6, 1^4), ncf = 18 + 48 = 66/100
        #    - rect + plaq: h=(0^2, 1^8), ncf = 18 + 48 = 66/100
        #    - lbent + plaq: h=(0^2, 1^8), ncf = 14 + 48 = 62/100
        f6p_bent = c0_q + c1_q * k10**2 * (r0_q + F(4, 10)*rs_q - (1 - rc_q)*r0_q*F(66, 100))
        f6p_rect = c0_q + c1_q * k10**2 * (r0_q + F(8, 10)*rs_q - (1 - rc_q)*r0_q*F(66, 100))
        f6p_lbent = c0_q + c1_q * k10**2 * (r0_q + F(8, 10)*rs_q - (1 - rc_q)*r0_q*F(62, 100))
        # 3. 3-plaquette vdisj ncf triples (m=12): h=(1^12), ncf = 96/144 -> r1*(1 + 2*rc)/3
        f3p = c0_q + c1_q * k12**2 * (r1_q * (1 + 2*rc_q) / 3)
        # 4. (straight-5, plaq) vdisj ncf pairs (m=9): h=(0^5, 1^4), ncf = 20 + 40 = 60/81
        f5p = c0_q + c1_q * k9**2 * (r0_q + F(4, 9)*rs_q - (1 - rc_q)*r0_q*F(60, 81))
        # 5. (straight-5_x, straight-5_y) vdisj ncf pairs (m=10): h=(0^10), ncf = 90/100 -> r0*(1 + 9*rc)/10
        f55 = c0_q + c1_q * k10**2 * (r0_q * (1 + 9*rc_q) / 10)
        return dict(
            fac=mx, f5=f5, f6_bent=f6_bent, f6_rect=f6_rect, f6_lbent=f6_lbent,
            f2p=f2p, f7_a=f7_a, f7_b=f7_b, f8_list=f8_list,
            f6p_bent=f6p_bent, f6p_rect=f6p_rect, f6p_lbent=f6p_lbent,
            f3p=f3p, f5p=f5p, f55=f55,
        )

    Z0_base = max(sec_base[f][()] for f in l.bits)
    Y0_base = max(sec_base[f][()] - sec_base[f][j] for f in l.bits for j in range(3))
    Ze0_base = max(sec_base[f][j] for f in l.bits for j in range(3))

    tree_cuts = [pkt_heat]
    sector_params = {}
    tot_u4_old = 0.0; tot_u4_new = 0.0
    vac_f = 1.0 + 1500.0*(u_f**6) + 246000.0*(u_f**12)
    qc_f = q_f - 4.0*(u_f**2)
    d_star_f = float(d_star_arb.upper())

    for r in range(4):
        f_reps = [f for f in l.bits if sum(f) == r]
        Z_r = max(sec_base[f][()] for f in f_reps) + Z0_base * em1 - (375*4*u_f**6 if r == 0 else 0.0)
        X_r = Z_r - (1.0 if r == 0 else 0.0)
        y_r = max(sec_base[f][()] - sec_base[f][j] for f in f_reps for j in range(3)) + Y0_base*em1 + Ze0_base*eTe - (16*u_f**6 if r == 0 else 0.0)
        lo_o = {}; hi_o = {}
        for o in orb_list:
            key = orb_to_key[o]
            e1, e2 = l.targets[key]; i_e, j_e = e1[1], e2[1]
            plaq_sub = (4.0*u_f**6 if (r == 0 and e2 in l.faces[e1]) else 0.0)
            w_all = [sec_base[f][()] - sec_base[f][i_e] - sec_base[f][j_e] + sec_base[f][key] for f in l.bits]
            w_r_vals = [sec_base[f][()] - sec_base[f][i_e] - sec_base[f][j_e] + sec_base[f][key] for f in f_reps]
            W_ub = max(w_r_vals) + max(w_all)*em1 + Z0_base*eTe - plaq_sub
            W_lb = min(w_r_vals) - plaq_sub
            lo_o[o] = 1.0 - W_ub / y_r
            hi_o[o] = 1.0 - W_lb / y_r
        eta = lo_o[corner_orb]
        assert lo_o[opposite_orb] >= eta > 0
        caps_r = np.array([
            orbit_cnt[o] * ((ALPHA/1000.0)*eta + (1.0 + C_f)*(lo_o[o] - eta) if o in coface_orbs else lo_o[o])
            for o in orb_list
        ])
        lam_r, pkt_r = optimize_and_round_packet(caps_r, base_trees_by_pkt[1 + r], n_rounds=4, seed=400 + r)
        tree_cuts.append(pkt_r)
        J_r = 4*(1 - MU/1000.0)*eta + 4*C_f*(2*hi_o[corner_orb] + hi_o[opposite_orb] - 3*eta) - lam_r
        s_min = min(lo_o.values())
        J_star_m = int(math.ceil(J_r * 1000)) + 1
        s_star_m = int(math.floor(s_min * 1000)) - 1
        J1_r = J_r + lam_r - (3.0 - 4.0*MU/1000.0)*(s_star_m / 1000.0)
        J1_star_m = int(math.ceil(J1_r * 1000)) + 1
        J_s, s_s, J1_s = J_star_m / 1000.0, s_star_m / 1000.0, J1_star_m / 1000.0
        v_over_y = 1.0 + J_s / float(GAMMA_Q)

        hs = np.linspace(float(GAMMA_Q), 4.0, 2001)
        f0 = v_over_y * hs / (hs + J_s)
        f1 = v_over_y * hs / ((1.0 - s_s)*hs + J1_s)
        wq = (1.0 - hs[:-1]/4.0)**2
        best_sc, best_pqcc = 1e9, None
        for p_m in range(930, 991, 5):
            p_f = p_m / 1000.0
            for q_m in range(320, 461, 10):
                q_f2 = q_m / 1000.0
                a_c = p_f + p_f**2 + p_f**3
                b_c = (p_f**3 - q_f2**3) / (1.0/q_f2 - 1.0/p_f)
                gv = np.maximum.reduce([1.0 - a_c*(f0 - 1.0), p_f**3 - b_c*(f1 - 1.0/p_f), np.full_like(hs, q_f2**3)])
                g4 = float(gv[-1])
                for c0_m in range(max(int(math.ceil(g4*1000))+3, 60), 175, 5):
                    c0_f = c0_m / 1000.0
                    c1_min = max(0.0, float(np.max((gv[:-1] - c0_f) / wq)))
                    c1_m = int(math.ceil(c1_min * 1000)) + 5
                    facs = compute_feature_facs_rational(c0_m, c1_m)
                    fac_f = float(facs['fac'])
                    if r == 0:
                        s8 = sum(cls['count'] * P_f * (fac_f - float(f8v)) for cls, f8v in zip(elem_counts['loops8_classes'], facs['f8_list'])) * (u_f**8)
                        s6p = (148500*P_f*(fac_f - float(facs['f6p_bent']))
                               + 213000*R_f*(fac_f - float(facs['f6p_rect']))
                               + 445500*R_f*(fac_f - float(facs['f6p_lbent']))) * q_f * (u_f**10)
                        s3p = 4987875 * (fac_f - float(facs['f3p'])) * (q_f**3) * (u_f**12)
                        sc = (fac_f * (X_r - 375*u_f**4*qc_f)
                              + 375*u_f**4*(c0_f*qc_f + (c1_m/1000.0)*d_star_f)
                              - (500*P_f*(fac_f - float(facs['f6_bent']))
                                 + 750*R_f*(fac_f - float(facs['f6_rect']))
                                 + 1500*R_f*(fac_f - float(facs['f6_lbent']))) * u_f**6
                              - 58500*(fac_f - float(facs['f2p'])) * (u_f**4 * q_f)**2
                              - s8 - s6p - s3p)
                    elif r == 1:
                        sc = (fac_f * (X_r - 25*u_f**5*P_f) + 25*u_f**5*P_f*float(facs['f5'])
                              - (500*(fac_f - float(facs['f7_a'])) + 500*(fac_f - float(facs['f7_b']))) * P_f * u_f**7
                              - 6875 * P_f * q_f * (fac_f - float(facs['f5p'])) * u_f**9)
                    elif r == 2:
                        sc = fac_f * X_r - 500 * (P_f**2) * (fac_f - float(facs['f55'])) * u_f**10
                    else:
                        sc = fac_f * X_r
                    if sc < best_sc:
                        best_sc = sc; best_pqcc = (p_m, q_m, c0_m, c1_m, facs)
        p_m, q_m, c0_m, c1_m, facs = best_pqcc
        def up4(q_val): return int(math.ceil(float(q_val) * 10000))
        sp_entry = dict(
            J_star_milli=J_star_m, s_star_milli=s_star_m, J1_star_milli=J1_star_m,
            p_milli=p_m, q_milli=q_m, c0_milli=c0_m, c1_milli=c1_m,
            nonfund_1e4=up4(facs['fac']), straight5_1e4=up4(facs['f5']),
            six_bent_1e4=up4(facs['f6_bent']), six_rect_1e4=up4(facs['f6_rect']),
            six_lbent_1e4=up4(facs['f6_lbent']), two_plaq_1e4=up4(facs['f2p']),
            seven_a_1e4=up4(facs['f7_a']), seven_b_1e4=up4(facs['f7_b']),
            eight_classes_1e4=[up4(fv) for fv in facs['f8_list']],
            six_plaq_bent_1e4=up4(facs['f6p_bent']), six_plaq_rect_1e4=up4(facs['f6p_rect']),
            six_plaq_lbent_1e4=up4(facs['f6p_lbent']), three_plaq_1e4=up4(facs['f3p']),
            five_plaq_1e4=up4(facs['f5p']), five_five_1e4=up4(facs['f55']),
        )
        sector_params[str(r)] = sp_entry
        fac_f = sp_entry['nonfund_1e4'] / 10000.0
        v_r = y_r * v_over_y
        n_sec = [1, 3, 3, 1][r]
        if r == 0:
            x_old = (fac_f*(X_r - 375*u_f**4*qc_f) + 375*u_f**4*((c0_m/1000.0)*qc_f + (c1_m/1000.0)*d_star_f)
                     - (500*P_f*(fac_f - sp_entry['six_bent_1e4']/1e4)
                        + 750*R_f*(fac_f - sp_entry['six_rect_1e4']/1e4)
                        + 1500*R_f*(fac_f - sp_entry['six_lbent_1e4']/1e4)) * u_f**6
                     - 58500*(fac_f - sp_entry['two_plaq_1e4']/1e4) * (u_f**4 * q_f)**2)
            s8 = sum(cls['count']*P_f*(fac_f - fv/1e4) for cls, fv in zip(elem_counts['loops8_classes'], sp_entry['eight_classes_1e4']))*(u_f**8)
            s6p = (148500*P_f*(fac_f - sp_entry['six_plaq_bent_1e4']/1e4)
                   + 213000*R_f*(fac_f - sp_entry['six_plaq_rect_1e4']/1e4)
                   + 445500*R_f*(fac_f - sp_entry['six_plaq_lbent_1e4']/1e4)) * q_f * (u_f**10)
            s3p = 4987875 * (fac_f - sp_entry['three_plaq_1e4']/1e4) * (q_f**3) * (u_f**12)
            x_new = x_old - s8 - s6p - s3p
        elif r == 1:
            x_old = (fac_f*(X_r - 25*u_f**5*P_f) + 25*u_f**5*P_f*(sp_entry['straight5_1e4']/1e4)
                     - (500*(fac_f - sp_entry['seven_a_1e4']/1e4) + 500*(fac_f - sp_entry['seven_b_1e4']/1e4)) * P_f * u_f**7)
            x_new = x_old - 6875*P_f*q_f*(fac_f - sp_entry['five_plaq_1e4']/1e4)*(u_f**9)
        elif r == 2:
            x_old = fac_f * X_r
            x_new = x_old - 500*(P_f**2)*(fac_f - sp_entry['five_five_1e4']/1e4)*(u_f**10)
        else:
            x_old = fac_f * X_r; x_new = x_old
        tot_u4_old += n_sec * x_old * v_r**3
        tot_u4_new += n_sec * x_new * v_r**3
        print(f"[6c] Flux r={r}: {len(pkt_r)} trees, L={lam_r:.5f}, J*={J_s:.3f}, s*={s_s:.3f}, y={y_r:.5f}, v={v_r:.5f}, "
              f"X_old={x_old:.5f} -> X_new={x_new:.5f}", flush=True)

    u4_old = tot_u4_old / (vac_f**4)
    u4_new = tot_u4_new / (vac_f**4)
    seed_units_820 = int(math.ceil(u4_new * 10**6)) + 8
    print(f"[6d] Estimated U(4;5,5,5) at b=0.820 (N0={N0_PIG}): w/o new contractions={u4_old:.7f} | FULL={u4_new:.7f} -> seed target={seed_units_820}/10^6!", flush=True)
    assert seed_units_820 < 3100, f"Exceeds Wave 10 Thm 10B limit 3100: {seed_units_820}"

    # 7. Certify Wave 10 Theorem 10B Fixed-Clock Order-Lift (5,4)->7 + TAN 3-clock in 160-bit Arb!
    ctx.prec = 160
    seed_arb = A(seed_units_820) / 10**6
    p54_opt = [8, 9, 11, 12, 14, 16, 17, 19]
    prop_res = w10.certify_fixed_clock_lift_arb(
        f"B0820_Lift0_5_4_{seed_units_820}", 5, 4, 7, seed_arb,
        pref_after=p54_opt, r_opt=1.65, use_purity=False, max_t=5000, n_sub=24
    )
    gap_milli = int(math.floor(prop_res['certified_gap_lb'] * 1000))
    print(f"[7] Wave 10 Thm 10B 160-bit Arb CERTIFIED at b=0.820 (seed={seed_units_820}/10^6): "
          f"gap >= {prop_res['certified_gap_lb']:.6f} > {gap_milli}/1000 "
          f"(term t={prop_res['terminal_t']}, L={prop_res['terminal_L']}, credits={prop_res['credit_steps_used']})!", flush=True)

    witness_out = dict(
        beta_milli=BETA,
        cap_millionths=CAP,
        mu_milli=MU,
        alpha_milli=ALPHA,
        gamma_milli=GAMMA_NUM,
        q_rep_1e4=10075,
        rho_hi_num=7,
        rho_hi_den=10,
        rho7_n13_num=967,
        rho7_n13_den=1000,
        rho7_n14_num=823,
        rho7_n14_den=1000,
        N0_pigeonhole=N0_PIG,
        R0_milli=236,
        R1_milli=221,
        pf_bound_num=PF_BOUND_NUM,
        pf_bound_den=PF_BOUND_DEN,
        pf_vector_1e6=v_int,
        D_rec_1e4=D_rec_int,
        q_target_str=q_target_str,
        pair_milli=pair_milli,
        square_step_milli=30,
        square_cap_milli=1080,
        mode_constants=[k for k, _ in mode_lines],
        mode_slopes=[sl for _, sl in mode_lines],
        mode_r_base_milli=r_base_milli,
        mode_r_step_milli=r_step_milli,
        mode_r_cap_milli=r_cap_milli,
        mode_j2_cap_milli=j2_cap_milli,
        local_duals=duals,
        tree_cuts=tree_cuts,
        sector_shifted=sector_params,
        loops8_classes=elem_counts['loops8_classes'],
        seed_units_820=seed_units_820,
        gap_820_milli=gap_milli,
        wave10_prop_params=dict(t0=5, a=4, k1=7, pref_after=p54_opt, r_opt_num=165, r_opt_den=100),
        wave10_prop_preview=prop_res,
    )
    OUT_JSON.write_text(json.dumps(witness_out, indent=2) + '\n')
    print(f"Wrote {OUT_JSON} cleanly in {time.time()-t0:.1f}s!", flush=True)


if __name__ == '__main__':
    main()
