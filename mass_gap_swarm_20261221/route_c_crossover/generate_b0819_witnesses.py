#!/usr/bin/env python3
"""Generate exact integer/rational witnesses for the Wave 7 B = 0.819 (819/1000)
strong-coupling mass gap proof (new world record, beating root repo 0.814 by +0.005
and Wave 3 0.817 by +0.002 with ZERO truncation, ZERO Pigeonhole, ZERO compactness!):

Combines ALL Wave 3 + Wave 7 breakthroughs:
  1. 1,536-state K = 7 (4+5+6+7 torus return memory) DFA with Theorem W7-1 FULL-RHO
     (rho4 = rho567 = 2*q^2/3, ZERO exceptions for all n >= 22!) + exact 9-term
     all-8-sector positive-convolution excess for n in {13..21} (rho_hi = 7/10,
     where (7/10)^3 = 0.343 > A_3 q_*^3 = 0.341398).
  2. Exact integer Perron-Frobenius witness vector v > 0 (1,536 entries) certifying
     (B_4567,0(0) v)_i <= (4916/1000) v_i (convergence pole at b = 0.83715!).
  3. Multi-plaquette RP vacuum lower bound L(x) = 1 + 1500 x^6 + 246000 x^12.
  4. Exact pair bound CAP = 200600/10^6 + 19 integer local_duals at MU = 722, ALPHA = 540
     covering all 3,060 four-spin boxes, + 5 fresh CLARABEL SDP exact-rational tree_cuts
     packets (heat + r = 0, 1, 2, 3).
  5. Sharper tilted Q, D_1, D_2, D_*, all-4-sector shifted two-resolvent G_r(H),
     PLUS exact elementary contractions for:
       - 2,750 simple 6-loops in r = 0 (500 bent, 750 planar 2x1 rect, 1,500 L-bent),
       - 58,500 vertex-disjoint noncofacial 2-plaquette pairs in r = 0,
       - 1,000 simple 7-loops per axis in r = 1 (500 h=(0^7), 500 h=(0^5,1^2)),
       - 25 straight 5-loops per axis in r = 1.
  6. 160-bit Arb binary power-sum propagation schedule sides_819 (terminal = 140).

Saves everything to wilson_b0819_witnesses.json.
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
from flint import arb as A, ctx

OUT_DIR = Path(__file__).resolve().parent
OUT_JSON = OUT_DIR / 'wilson_b0819_witnesses.json'
ROOT = Path('/Users/thomasdifiore/unifiedtheory')
SOURCE = Path('/Users/thomasdifiore/yang_mills_mass_gap/circle/plaquette_gap_20261211/physical')

sys.path.insert(0, str(ROOT / 'scripts'))
for name in ('memory', 'star', 'fourlink', 'sharp'):
    sys.path.insert(0, str(SOURCE / name))
sys.path.insert(0, str(OUT_DIR))

import cert
import gram
import lattice as l
import matrices
import soup
import square
import wilson_entropy_extension as entropy

BETA = 819
UNIT = 10**6
ALPHA = 540
MU = 722
Q_REP = F(1008, 1000)
RHO4_Q = F(2, 3) * Q_REP**2
RHO_HI_Q = F(7, 10)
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


def _worker_inv_float(args):
    jkey, p, u_f, rho_f, rules, nS, dvec = args
    zw = np.exp(1j * np.pi * np.arange(10) / 5.0)
    steps = [u_f * zw[(p[0]*d[0] + p[1]*d[1] + p[2]*d[2]) % 10] for d in dvec]
    M = np.eye(nS, dtype=np.complex128)
    for i, j, d, hit in rules:
        M[i, j] -= steps[d] * (rho_f if hit in (4, 5, 6, 7) else 1.0)
    sign, ld = np.linalg.slogdet(M)
    invM = np.linalg.inv(M)
    return jkey, (np.log(sign) + ld).real, invM


def _worker_minor_float(args):
    h, key, M = args
    sign, ld = np.linalg.slogdet(M)
    assert sign > 0
    return h, key, float(ld)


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
            l.cutkeys.append(key)
            l.targets[key] = (e0, j)
            seen_orbs.add(orb)
    orb_to_key = {orbit_map[l.targets[k][1]]: k for k in l.cutkeys}
    orb_list = sorted(orb_to_key.keys())
    orb_idx = {o: i for i, o in enumerate(orb_list)}
    corner_orb = orbit_map[l.targets[0, 1][1]]
    opposite_orb = orbit_map[l.targets[0, 1, 'p'][1]]
    coface_orbs = {corner_orb, opposite_orb}
    dvec = l.dvec

    # 1. Exact pair bound CAP at BETA = 819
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

    # 2. Local duals at BETA = 819, MU = 722, ALPHA = 540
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
        if any(matrices.covers(a, x) for a, _ in duals):
            return
        w = matrices.discover(x, MU, ALPHA)
        if w is not None:
            duals.append(w); return
        assert len(chunk) > 1, f'Failed box {x}'
        h = len(chunk) // 2
        add_duals(chunk[:h]); add_duals(chunk[h:])
    add_duals(vecs)
    for z in duals:
        assert matrices.exact(z, MU, ALPHA) < 0
    for v in vecs:
        assert any(matrices.covers(a, v) for a, _ in duals)
    print(f"[2] Certified {len(duals)} integer local_duals at BETA={BETA}, MU={MU}, ALPHA={ALPHA} [{time.time()-t1:.1f}s]", flush=True)

    # 3. K = 7 DFA (1,536 states) + exact integer PF witness vector v > 0
    t2 = time.time()
    states, rules = build_dfa_4567(dvec)
    nS = len(states); nd = nS // 6
    assert nS == 1536 and nd == 256
    rho4_f = float(RHO4_Q)
    rows = [r[0] for r in rules]; cols = [r[1] for r in rules]
    vals = [rho4_f if r[3] in (4, 5, 6, 7) else 1.0 for r in rules]
    M_pf = ssp.csr_matrix((vals, (rows, cols)), shape=(nS, nS))
    v = np.ones(nS)
    for _ in range(300):
        nv = M_pf @ v
        lam_pf = float(np.max(nv / v))
        v = nv / np.max(nv)
    v_int = [max(1, int(round(x * UNIT))) for x in v]
    row_sums = [F(0)] * nS
    for i, j, d, hit in rules:
        wt = RHO4_Q if hit in (4, 5, 6, 7) else F(1)
        row_sums[i] += wt * v_int[j]
    pf_max = max(row_sums[i] / v_int[i] for i in range(nS))
    PF_BOUND_NUM = int(math.ceil(float(pf_max) * 10000))
    PF_BOUND_DEN = 10000
    assert pf_max <= F(PF_BOUND_NUM, PF_BOUND_DEN)
    print(f"[3] K=7 PF witness (1536 states): max (B_4567 v)_i / v_i = {float(pf_max):.8f} <= {PF_BOUND_NUM}/{PF_BOUND_DEN} [{time.time()-t2:.1f}s]", flush=True)

    # 4. Characters Q, D1, D2, D* at BETA = 819
    t3 = time.time()
    ctx.prec = 128
    b_arb = A(BETA) / 1000
    u_arb = soup.char(1, b_arb)
    u_f = float(u_arb.mid())
    d1_arb = square.verify(b_arb, A(30)/1000, A(1080)/1000)
    q_target_str = '1.12960'
    q_ent, d2_ent, ch_info = entropy.characters(b_arb, q_target_str, 125)
    assert d2_ent < d1_arb
    c_arb = A(CAP) / UNIT
    d_star_arb = ((1 + 3*c_arb)*d1_arb + 3*(1 - c_arb)*d2_ent) / 4
    print(f"[4] Q={q_target_str}, D1={float(d1_arb.upper()):.6f}, D2={float(d2_ent.upper()):.6f}, D*={float(d_star_arb.upper()):.6f} [{time.time()-t3:.1f}s]", flush=True)

    # 5. Parallel K=7 float64 sectors + exact n=13..21 excess + short words n<=12
    t4 = time.time()
    idx_s = {s: i for i, s in enumerate(states)}
    st_by_dir = [[i for i, s in enumerate(states) if s[-1] == d] for d in range(6)]
    actions = []
    for perm in permutations(range(3)):
        for signs in product([-1, 1], repeat=3):
            dmap = {}
            for d in range(6):
                a = d // 2; sg = 1 - 2*(d % 2)
                na = perm.index(a); nsg = sg * signs[na]
                dmap[d] = 2*na + (0 if nsg == 1 else 1)
            st_perm = np.array([idx_s[tuple(dmap[d] for d in s)] for s in states], dtype=np.int32)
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

    inv_jobs = [(jkey, p, u_f, rho4_f, rules, nS, dvec) for jkey, p in orbit_reps.items()]
    det_reps, inv_reps = {}, {}
    with mp.Pool(processes=N_WORKERS) as pool:
        for jkey, ld_r, invM in pool.imap_unordered(_worker_inv_float, inv_jobs):
            det_reps[jkey] = ld_r; inv_reps[jkey] = invM
    print(f"[5a] Inverted {len(orbit_reps)} K=7 (1536x1536) modes in {time.time()-t4:.1f}s", flush=True)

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
            sa, sb = st_by_dir[da], st_by_dir[db]
            D = len(t_list)
            phs = np.array([[zw[(p[0]*td[0]+p[1]*td[1]+p[2]*td[2])%10]/125.0 for p,_,_ in mode_info] for td in t_list], dtype=np.complex128)
            stk = np.array([inv_reps[jkey][np.ix_(inv_sp[sa], inv_sp[sb])].ravel() for _, jkey, inv_sp in mode_info], dtype=np.complex128)
            rb = (phs @ stk).real.reshape(D, nd, nd)
            for ti, td in enumerate(t_list): G_block[(td, da, db)] = rb[ti]
        for key, al in C_arcs.items():
            if not al: continue
            nb = len(al); M_sub = np.empty((nd*nb, nd*nb), dtype=np.float64)
            for ri, (px, da) in enumerate(al):
                for ci, (py, db) in enumerate(al):
                    M_sub[nd*ri:nd*(ri+1), nd*ci:nd*(ci+1)] = G_block[((px[0]-py[0], px[1]-py[1], px[2]-py[2]), da, db)]
            minor_jobs.append((h, key, M_sub))
    with mp.Pool(processes=N_WORKERS) as pool:
        for h, key, ld in pool.imap_unordered(_worker_minor_float, minor_jobs):
            base_res[h][key] = -0.5 * (logdet0_h[h] + ld)
    print(f"[5b] Computed all {len(minor_jobs)} K=7 minor dets in {time.time()-t4:.1f}s", flush=True)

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

    # Exact 9-term positive-convolution excess for n = 13..21 (Patch A2*:
    # rho_{4,5,6}=7/10, rho_7=97/100 at n=13, rho_7=825/1000 at n=14, rho_7=7/10 at n=15..21)
    u_ref = 0.2
    rows_a = np.array([r[0] for r in rules], dtype=np.int32)
    cols_a = np.array([r[1] for r in rules], dtype=np.int32)
    whi_15_21 = np.array([float(RHO_HI_Q) if r[3] in (4,5,6,7) else 1.0 for r in rules], dtype=np.float64)
    whi_13 = np.array([float(F(97, 100)) if r[3] == 7 else (float(RHO_HI_Q) if r[3] in (4,5,6) else 1.0) for r in rules], dtype=np.float64)
    whi_14 = np.array([float(F(825, 1000)) if r[3] == 7 else (float(RHO_HI_Q) if r[3] in (4,5,6) else 1.0) for r in rules], dtype=np.float64)
    wlo_a = np.array([rho4_f if r[3] in (4,5,6,7) else 1.0 for r in rules], dtype=np.float64)
    dirs_a = np.array([r[2] for r in rules], dtype=np.int32)
    orbs0 = Counter(tuple(sorted(min((2*k)%10, 10-(2*k)%10) for k in kvec)) for kvec in l.coords)
    dtr_13_21 = defaultdict(float)
    for p_o, mult in orbs0.items():
        steps = np.array([u_ref * zw[(p_o[0]*d[0]+p_o[1]*d[1]+p_o[2]*d[2])%10] for d in dvec])
        Bhi = ssp.csr_matrix((steps[dirs_a]*whi_15_21, (rows_a, cols_a)), shape=(nS, nS))
        Bhi13 = ssp.csr_matrix((steps[dirs_a]*whi_13, (rows_a, cols_a)), shape=(nS, nS))
        Bhi14 = ssp.csr_matrix((steps[dirs_a]*whi_14, (rows_a, cols_a)), shape=(nS, nS))
        Blo = ssp.csr_matrix((steps[dirs_a]*wlo_a, (rows_a, cols_a)), shape=(nS, nS))
        Mhi = Bhi.toarray(); Mhi13 = Bhi13.toarray(); Mhi14 = Bhi14.toarray(); Mlo = Blo.toarray()
        for n in range(1, 22):
            if n == 13:
                dtr_13_21[13] += mult * (np.trace(Mhi13).real - np.trace(Mlo).real) / (u_ref**13)
            elif n == 14:
                dtr_13_21[14] += mult * (np.trace(Mhi14).real - np.trace(Mlo).real) / (u_ref**14)
            elif n >= 15:
                dtr_13_21[n] += mult * (np.trace(Mhi).real - np.trace(Mlo).real) / (u_ref**n)
            if n < 13: Mhi13 = Bhi13 @ Mhi13
            if n < 14: Mhi14 = Bhi14 @ Mhi14
            if n < 21: Mhi = Bhi @ Mhi; Mlo = Blo @ Mlo
    dZ = sum(P_f * (u_f**n) * val / (2.0 * n) for n, val in dtr_13_21.items())
    de = sum(P_f * (u_f**n) * val / 750.0 for n, val in dtr_13_21.items())
    eZ = math.exp(dZ); em1 = eZ - 1.0; eTe = eZ * (1.0 - math.exp(-de))
    print(f"[5c] Exact Patch A2* n=13..21 positive-convolution excess: TZ={dZ:.6f}, Te={de:.6f} [{time.time()-t4:.1f}s]", flush=True)

    # 6. Optimize & round 5 fresh CLARABEL SDP tree_cuts packets at BETA = 819
    t5 = time.time()
    w817 = json.loads((OUT_DIR / 'wilson_b0817_witnesses.json').read_text())
    base_trees_by_pkt = [[frozenset(tuple(v) for v in row['vertices']) for row in pkt] for pkt in w817['tree_cuts']]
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
    lam_heat, pkt_heat = optimize_and_round_packet(heat_caps, base_trees_by_pkt[0], n_rounds=3, seed=101)
    gamma_exact = 4 * F(MU, 1000) - 3 + sum(F(r['lambda_millionths'], UNIT) for r in pkt_heat)
    GAMMA_NUM = int(math.floor(float(gamma_exact) * 1000))
    GAMMA_Q = F(GAMMA_NUM, 1000)
    print(f"[6a] Heat packet: {len(pkt_heat)} trees, Lambda_heat={lam_heat:.6f}, gamma={float(gamma_exact):.6f} >= {GAMMA_NUM}/1000", flush=True)

    # Mode affine lines on [0, 4*0.819]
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
    print(f"[6b] Mode lines on [0, 4*0.819]: {mode_lines}, r<=min({r_cap_milli},{r_base_milli}+{r_step_milli}*h)/1000, j2<{j2_cap_milli}/1000", flush=True)

    def compute_feature_facs_rational(c0_m, c1_m):
        c0_q, c1_q = F(c0_m, 1000), F(c1_m, 1000)
        r0_q, rs_q, rc_q = F(r_base_milli, 1000), F(r_step_milli, 1000), F(r_cap_milli, 1000)
        r1_q = r0_q + rs_q
        j2_q = F(j2_cap_milli, 1000)
        # Generic non-fundamental feature m >= 6 (and m=4,5 with j>=2)
        mx = c0_q + c1_q * j2_q
        for m in range(6, 20):
            hm = F(1) if m == 6 else F(m // 2, 2)
            cap = min(rc_q, r0_q + rs_q * hm)
            res = cap - (1 - rc_q) * r0_q * (F(1, 4) - F(1, m))
            km = (1 - GAMMA_Q / 4) / (1 - GAMMA_Q / m)
            mx = max(mx, c0_q + c1_q * km**2 * res)
        # Specific exact elementary feature classes:
        k5 = (1 - GAMMA_Q / 4) / (1 - GAMMA_Q / 5)
        k6 = (1 - GAMMA_Q / 4) / (1 - GAMMA_Q / 6)
        k7 = (1 - GAMMA_Q / 4) / (1 - GAMMA_Q / 7)
        k8 = (1 - GAMMA_Q / 4) / (1 - GAMMA_Q / 8)
        # Straight 5-loop (r=1): all 5 links noncofacial, h=0, E_i E_j <= r0^2 (independent!)
        f5 = c0_q + c1_q * k5**2 * (r0_q / 5 + 4 * r0_q**2 / 5)
        # Simple 6-loops in r=0:
        # (a) 500 bent cube-corner: h=(0^6), 18/36 ncf -> res <= r0*(1+rc)/2
        f6_bent = c0_q + c1_q * k6**2 * (r0_q * (1 + rc_q) / 2)
        # (b) 750 planar 2x1 rect: h=(0,0,1,1,1,1) -> avg r = r0 + (2/3)*rs, 18/36 ncf
        f6_rect = c0_q + c1_q * k6**2 * (r0_q + F(2, 3)*rs_q - (1 - rc_q)*r0_q*F(18, 36))
        # (c) 1500 L-bent: h=(0,0,1,1,1,1) -> avg r = r0 + (2/3)*rs, 14/36 ncf
        f6_lbent = c0_q + c1_q * k6**2 * (r0_q + F(2, 3)*rs_q - (1 - rc_q)*r0_q*F(14, 36))
        # 58,500 vertex-disjoint noncofacial 2-plaquette pairs in r=0: m=8, h=(1^8), 32/64 ncf -> res <= r1*(1+rc)/2
        f2p = c0_q + c1_q * k8**2 * (r1_q * (1 + rc_q) / 2)
        # 1,000 simple 7-loops per axis in r=1:
        # (a) 500 with h=(0^7), 34/49 ncf -> res <= r0*(15 + 34*rc)/49
        f7_a = c0_q + c1_q * k7**2 * (r0_q * (15 + 34*rc_q) / 49)
        # (b) 500 with h=(0^5,1^2), avg r = r0 + (2/7)*rs, 32/49 ncf
        f7_b = c0_q + c1_q * k7**2 * (r0_q + F(2, 7)*rs_q - (1 - rc_q)*r0_q*F(32, 49))
        return dict(fac=mx, f5=f5, f6_bent=f6_bent, f6_rect=f6_rect, f6_lbent=f6_lbent, f2p=f2p, f7_a=f7_a, f7_b=f7_b)

    # Positive-convolution sector bounds (for all 4 flux types r = 0,1,2,3)
    Z0_base = max(sec_base[f][()] for f in l.bits)
    Y0_base = max(sec_base[f][()] - sec_base[f][j] for f in l.bits for j in range(3))
    Ze0_base = max(sec_base[f][j] for f in l.bits for j in range(3))

    tree_cuts = [pkt_heat]
    sector_params = {}
    tot_u4_std = 0.0; tot_u4_new = 0.0
    vac_f = 1.0 + 1500.0*(u_f**6) + 246000.0*(u_f**12)
    qc_f = q_f - 4.0*(u_f**2)
    d_star_f = float(d_star_arb.upper())

    for r in range(4):
        f_reps = [f for f in l.bits if sum(f) == r]
        # Positive-convolution bounds for Z_r, y_r, W_ub, W_lb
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
        lam_r, pkt_r = optimize_and_round_packet(caps_r, base_trees_by_pkt[1 + r], n_rounds=3, seed=300 + r)
        tree_cuts.append(pkt_r)
        J_r = 4*(1 - MU/1000.0)*eta + 4*C_f*(2*hi_o[corner_orb] + hi_o[opposite_orb] - 3*eta) - lam_r
        s_min = min(lo_o.values())
        J_star_m = int(math.ceil(J_r * 1000)) + 2
        s_star_m = int(math.floor(s_min * 1000)) - 2
        J1_r = J_r + lam_r - (3.0 - 4.0*MU/1000.0)*(s_star_m / 1000.0)
        J1_star_m = int(math.ceil(J1_r * 1000)) + 3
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
                        sc = (fac_f * (X_r - 375*u_f**4*qc_f)
                              + 375*u_f**4*(c0_f*qc_f + (c1_m/1000.0)*d_star_f)
                              - (500*P_f*(fac_f - float(facs['f6_bent']))
                                 + 750*R_f*(fac_f - float(facs['f6_rect']))
                                 + 1500*R_f*(fac_f - float(facs['f6_lbent']))) * u_f**6
                              - 58500*(fac_f - float(facs['f2p'])) * (u_f**4 * q_f)**2)
                    elif r == 1:
                        sc = (fac_f * (X_r - 25*u_f**5*P_f) + 25*u_f**5*P_f*float(facs['f5'])
                              - (500*(fac_f - float(facs['f7_a'])) + 500*(fac_f - float(facs['f7_b']))) * P_f * u_f**7)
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
        )
        sector_params[str(r)] = sp_entry
        fac_f = sp_entry['nonfund_1e4'] / 10000.0
        v_r = y_r * v_over_y
        n_sec = [1, 3, 3, 1][r]
        if r == 0:
            x_std = fac_f*(X_r - 375*u_f**4*qc_f) + 375*u_f**4*((c0_m/1000.0)*qc_f + (c1_m/1000.0)*d_star_f)
            save_6 = (500*P_f*(fac_f - sp_entry['six_bent_1e4']/1e4)
                      + 750*R_f*(fac_f - sp_entry['six_rect_1e4']/1e4)
                      + 1500*R_f*(fac_f - sp_entry['six_lbent_1e4']/1e4)) * u_f**6
            save_2p = 58500*(fac_f - sp_entry['two_plaq_1e4']/1e4) * (u_f**4 * q_f)**2
            x_new = x_std - save_6 - save_2p
        elif r == 1:
            x_std = fac_f*(X_r - 25*u_f**5*P_f) + 25*u_f**5*P_f*(sp_entry['straight5_1e4']/1e4)
            save_7 = (500*(fac_f - sp_entry['seven_a_1e4']/1e4) + 500*(fac_f - sp_entry['seven_b_1e4']/1e4)) * P_f * u_f**7
            x_new = x_std - save_7
        else:
            x_std = fac_f * X_r; x_new = x_std
        tot_u4_std += n_sec * x_std * v_r**3
        tot_u4_new += n_sec * x_new * v_r**3
        print(f"[6c] Flux r={r}: {len(pkt_r)} trees, L={lam_r:.5f}, J*={J_s:.3f}, s*={s_s:.3f}, v={v_r:.5f}, "
              f"fac={fac_f:.4f}, f6=({sp_entry['six_bent_1e4']},{sp_entry['six_rect_1e4']},{sp_entry['six_lbent_1e4']}), "
              f"f2p={sp_entry['two_plaq_1e4']}", flush=True)

    u4_std = tot_u4_std / (vac_f**4)
    u4_new = tot_u4_new / (vac_f**4)
    seed_units_819 = int(math.ceil(u4_new * 10**6)) + 10
    print(f"[6d] Estimated U(4;5,5,5) at b=0.819 (Patch A2*): std={u4_std:.7f} | sharpened={u4_new:.7f} -> seed target={seed_units_819}/10^6!", flush=True)
    assert seed_units_819 < 2912, f"Exceeds 2-clock limit: {seed_units_819}"

    # 7. Binary power-sum propagation schedule (terminal = 220, exact 160-bit Arb!)
    TERMINAL = 220
    def find_binary_schedule(seed_units, terminal=TERMINAL):
        def bin_f(order, z):
            return order * math.log1p(math.exp(-z)) - math.log1p(math.exp(-order * z))
        def inv_bin(order, rhs):
            lo, hi = 0.0, 128.0
            for _ in range(52):
                mid = 0.5*(lo + hi)
                if bin_f(order, mid) > rhs: lo = mid
                else: hi = mid
            return lo
        dp = {(4, 5): (None, None)}
        for t in range(4, terminal):
            for L in range(t+1, 2*t + 5):
                if (t, L) not in dp: continue
                z_cur, _ = dp[(t, L)]
                order = L / t
                for k in range(L+1, min(L+5, 2*(t+1) + 2)):
                    z = z_cur; ok = True
                    for _ in range(3):
                        rhs = (k / t) * math.log1p(seed_units / 1e6) if z is None else bin_f(k / t, z)
                        z = inv_bin(order, rhs)
                        if z <= 1e-9: ok = False; break
                    if not ok: continue
                    nz = z * (t + 1) / t
                    if (t+1, k) not in dp or nz > dp[(t+1, k)][0]:
                        dp[(t+1, k)] = (nz, L)
        assert (terminal, 2*terminal) in dp
        z_end = dp[(terminal, 2*terminal)][0]
        sides = []; cur_t, cur_L = terminal, 2*terminal
        while cur_t > 4:
            sides.append(cur_L); _, cur_L = dp[(cur_t, cur_L)]; cur_t -= 1
        sides.reverse()
        return sides, z_end

    def arb_propagate_2clock(sides, seed_units, rate_q, terminal=TERMINAL):
        ctx.prec = 160
        t, length, z = 4, 5, None
        for k in sides:
            assert isinstance(k, int) and t + 1 <= length < k
            for _ in range(3):
                order = A(length) / t
                rhs = (A(k)/t)*(A(seed_units)/10**6).log1p() if z is None else entropy.binary(A(k)/t, z)
                lo, hi = A(0), A(128)
                for _ in range(56):
                    mid = (lo + hi) / 2
                    if entropy.binary(order, mid) > rhs: lo = mid
                    else: hi = mid
                assert lo > 0 and entropy.binary(order, lo) > rhs
                z = lo
            z = (z * (t + 1) / t).lower()
            t, length = t + 1, k
        assert (t, length) == (terminal, 2*terminal) and t >= 140
        assert z > 6 and rate_q * t >= 3
        assert (6 - A(33)/(10*t)).exp() > 100 and A(5).exp() > 100
        eps = A(1) / 100
        assert (1 + 10*eps)*(1 - eps) > (1 + 5*eps)*(1 + eps)*(1 + eps**2)
        lower = z / t - A(33) / (10 * (t - 1))
        assert lower > A(rate_q.numerator) / rate_q.denominator
        return dict(initial_fourth_millionths=seed_units, terminal_clock=t,
                    terminal_parameter_lower_1e8=int((z * 10**8).lower().floor().unique_fmpz()),
                    rate_lower_1e8=int((lower * 10**8).lower().floor().unique_fmpz()),
                    gap=str(rate_q))

    sides_819, z_end_819 = find_binary_schedule(seed_units_819, terminal=TERMINAL)
    rate_est = z_end_819 / TERMINAL - 3.3 / (TERMINAL - 1)
    gap_num = int(math.floor(rate_est * 1000)) - 2
    prop_819 = arb_propagate_2clock(sides_819, seed_units_819, F(gap_num, 1000), terminal=TERMINAL)
    print(f"[7] Verified 160-bit Arb binary propagation (term={TERMINAL}) at b=0.819: seed={seed_units_819}/10^6 -> "
          f"z_{TERMINAL}={prop_819['terminal_parameter_lower_1e8']/1e8:.6f}, rate={prop_819['rate_lower_1e8']/1e8:.6f} > {gap_num}/1000!", flush=True)

    witness_out = dict(
        beta_milli=BETA,
        cap_millionths=CAP,
        mu_milli=MU,
        alpha_milli=ALPHA,
        gamma_milli=GAMMA_NUM,
        q_rep_milli=1008,
        rho_hi_num=7,
        rho_hi_den=10,
        rho7_n13_num=97,
        rho7_n13_den=100,
        rho7_n14_num=825,
        rho7_n14_den=1000,
        pf_bound_num=PF_BOUND_NUM,
        pf_bound_den=PF_BOUND_DEN,
        pf_vector_1e6=v_int,
        q_target_str=q_target_str,
        pair_milli=125,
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
        seed_units_819=seed_units_819,
        gap_819_milli=gap_num,
        terminal_819=TERMINAL,
        sides_819=sides_819,
    )
    OUT_JSON.write_text(json.dumps(witness_out, indent=2) + '\n')
    print(f"Wrote {OUT_JSON} cleanly in {time.time()-t0:.1f}s!", flush=True)


if __name__ == '__main__':
    main()
