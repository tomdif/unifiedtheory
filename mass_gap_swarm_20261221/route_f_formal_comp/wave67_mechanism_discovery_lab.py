#!/usr/bin/env python3
"""
wave67_mechanism_discovery_lab.py
=================================
Wave 67 Mechanism Discovery Lab (Route F — Agent 6):
  EXP 1 — Exact 6^3 b_W = 1.020 True Empirical Heatmap of ALL Remaining Classes Inside OpenAI #226's
          `B_simple(|k| < 200) <= 0.04414` raw (`0.026397` lambda-units):
            1. Multi-polygon pairs & triples: ALL 6x8 pairs (separated vs contacting, exact O_h + 3D-DFT!),
               ALL 8x8 pairs (separated vs contacting, exact O_h + 3D-DFT!), and 6x6x6 separated triples!
            2. Vertex-sharing square intertwiners Psi_1: 4x4 (6,480), 4x6 (sq x {rect,Lbent,chair,wrap6}),
               and 4x8 (ALL 1-shared-vertex sq x oct across all 44,712 octagons)!
            3. Remaining |k|=10, 12 higher-spin (k_e >= 2) states: ALL j=1 Theta (|k|=8, 10, 12),
               j=3/2 (k_e=3) graphs (648 sq, 2,592 3-petal books, 7,776 mixed), j=1 len-6 cycles (4,860),
               and ALL 411,480 edge-disjoint (j=1 sq) x (j=1/2 sq) pairs!
  EXP 2 — Millennium Continuum Bridge (b -> infinity):
            2A: Iterated b_0 = 4.0 & b_0 = 6.0 RG Flow of Unit-IR-Constrained `RP-Ext14`
                (`RAY_RP_EXT14` & 2-stage `RP-Ext14_unitIR`, SU(2) vs U(1) & TRUE O(2)) — verifying ZERO
                downward Abelian drift, ~2.2% OOB collapse, 100% time-site RP & global positivity, and
                SU(2) AF cascade straight into the strong-coupling mass-gap basin!
            2B: Deterministic Small-Field Convexity Radius eps_* on 4^4->2^4 Levi-Civita Riemannian fiber
                Hessian (Savvidy, Non-Abelian Staggered, Worst-of-8 Random saddles + Fine-Ball Perturbations)
                for BOTH `RP-S_ref+` and `RP-S_ref_inf`, PLUS Large-Field Peierls Tail P(1 - tau_p(V) > eps)
                and `b = 16` 1-Loop AF Check (`8^4` b=6,8,12,16 & `16^4` b=6,12 on `RP-S_ref+`)!

Epistemic Status: EMPIRICAL DIAGNOSTIC (ZERO Rayleigh gap lower-bound claims per #218!).
Strictly inside: /Users/thomasdifiore/unifiedtheory/mass_gap_swarm_20261221/route_f_formal_comp/
"""

import ctypes
import json
import math
import multiprocessing
import os
import sys
import time
from concurrent.futures import ProcessPoolExecutor
from itertools import permutations, product

for _env in ("OMP_NUM_THREADS", "OPENBLAS_NUM_THREADS", "VECLIB_MAXIMUM_THREADS", "MKL_NUM_THREADS", "NUMEXPR_NUM_THREADS"):
    os.environ[_env] = "1"

import numpy as np
from scipy.sparse.linalg import LinearOperator, eigsh

BASE_DIR  = "/Users/thomasdifiore/unifiedtheory/mass_gap_swarm_20261221/route_f_formal_comp"
SO_EXP1   = os.path.join(BASE_DIR, "_wave67_bsimple_heatmap_kernel.so")
SO_EXP2   = os.path.join(BASE_DIR, "_wave67_balaban_kernel.so")
GEOM_NPZ  = os.path.join(BASE_DIR, "_wave67_geom63_cache.npz")
OUT_JSON  = os.path.join(BASE_DIR, "wave67_mechanism_discovery_results.json")

sys.path.insert(0, BASE_DIR)
from wave64_mechanism_discovery_lab import build_geom_6cube_wave64, su2_u1, mean_se
from wave66_mechanism_discovery_lab import (
    su2_c2, RAY_RP_SREF, RAY_RP_SREF_PLUS, RAY_RP_EXT14,
    positivity_floors_14, ir_stiffness_14, clamp_rp14,
    build_odd_gauge_orbit_44, fit_sd_subset, rel_oob_20, sd_fit_summary,
    _step3, _uedge3, _touching_plaqs_3d, _steps_to_edges, _oh_apply_edges, _edges_to_cycle_steps, OH_OPS,
)

def su2_c3(b):
    def In(n, x):
        hx = 0.5 * x; term = 1.0
        for i in range(1, n + 1): term *= hx / i
        s = term; x2 = hx * hx
        for k in range(1, 80):
            term *= x2 / (k * (k + n)); s += term
            if term < 1e-16 * s: break
        return s
    return In(4, b) / In(1, b)

def _ip(a): return a.ctypes.data_as(ctypes.POINTER(ctypes.c_int))
def _dp(a): return a.ctypes.data_as(ctypes.POINTER(ctypes.c_double))
def _up(a): return a.ctypes.data_as(ctypes.POINTER(ctypes.c_uint8))

# ==================== EXP 1 EXACT 6^3 GEOMETRY BUILDER (WITH DISK CACHE!) ====================
_G67_CACHE = None

def _plaq_bitset(plaqs, L=6):
    # Pack 648 plaquettes into Python int bitmask for instant intersection!
    m = 0
    for (x, y, z, pl) in plaqs:
        bit = ((x*L + y)*L + z)*3 + pl
        m |= (1 << bit)
    return m

def _edge_bitset(edges, L=6):
    m = 0
    for ((x, y, z), d) in edges:
        bit = ((x*L + y)*L + z)*3 + d
        m |= (1 << bit)
    return m

def _shift_edges(edges, dx, dy, dz, L=6):
    return {(((p[0]+dx)%L, (p[1]+dy)%L, (p[2]+dz)%L), d) for (p, d) in edges}

def _shift_plaqs(plaqs, dx, dy, dz, L=6):
    return [((x+dx)%L, (y+dy)%L, (z+dz)%L, pl) for (x, y, z, pl) in plaqs]

def build_or_load_geom_wave67():
    global _G67_CACHE
    if _G67_CACHE is not None:
        return _G67_CACHE
    if os.path.exists(GEOM_NPZ):
        z = np.load(GEOM_NPZ, allow_pickle=False)
        _G67_CACHE = {k: np.ascontiguousarray(z[k]) for k in z.files}
        return _G67_CACHE

    L = 6; V = 216
    g64 = build_geom_6cube_wave64()

    # 1. ALL 25 len-6 classes (6 rect, 12 Lbent, 4 chair, 3 wrap6)
    l6_steps = []; l6_tcnt = []; l6_tpl = []; l6_edges = []; l6_plaqs = []
    for ch in range(18):
        st = list(g64["poly18_steps"][ch*6:(ch+1)*6])
        es = _steps_to_edges(st, L); tp = _touching_plaqs_3d(es, L)
        assert len(tp) <= 32
        l6_steps.append(st); l6_tcnt.append(len(tp)); l6_tpl.append(tp + [(0,0,0,0)]*(32-len(tp)))
        l6_edges.append(es); l6_plaqs.append(tp)
    for ch in range(4):
        st = list(g64["ch4_steps"][ch*6:(ch+1)*6])
        es = _steps_to_edges(st, L); tp = _touching_plaqs_3d(es, L)
        assert len(tp) <= 32
        l6_steps.append(st); l6_tcnt.append(len(tp)); l6_tpl.append(tp + [(0,0,0,0)]*(32-len(tp)))
        l6_edges.append(es); l6_plaqs.append(tp)
    for d in range(3):
        st = [2*d]*6
        es = _steps_to_edges(st, L); tp = _touching_plaqs_3d(es, L)
        assert len(tp) <= 32
        l6_steps.append(st); l6_tcnt.append(len(tp)); l6_tpl.append(tp + [(0,0,0,0)]*(32-len(tp)))
        l6_edges.append(es); l6_plaqs.append(tp)
    # 4 O_h reps: 0 (rect, mult 6), 6 (Lbent, mult 12), 18 (chair, mult 4), 22 (wrap6, mult 3/6 = 0.5 per site!)
    rep6_idx  = np.array([0, 6, 18, 22], dtype=np.int32)
    rep6_mult = np.array([6.0, 12.0, 4.0, 0.5], dtype=np.float64)

    # 2. ALL 207 len-8 simple contractible classes + exact 11 O_h orbits!
    seen8 = {}; all8_steps = []; all8_tcnt = []; all8_tpl = []; all8_edges = []; all8_plaqs = []
    def dfs8(pos, disp, used_v, edges, steps):
        rem = 8 - len(steps)
        if abs(disp[0])+abs(disp[1])+abs(disp[2]) > rem: return
        if rem == 0:
            if pos == (0,0,0) and disp == (0,0,0):
                best = None
                for v0 in used_v:
                    sh = frozenset((((p[0]-v0[0])%L, (p[1]-v0[1])%L, (p[2]-v0[2])%L), d) for (p, d) in edges)
                    sk = tuple(sorted(sh))
                    if best is None or sk < best[0]: best = (sk, sh)
                sh_e = best[1]
                if sh_e not in seen8:
                    idx = len(all8_steps); seen8[sh_e] = idx
                    st = _edges_to_cycle_steps(sh_e, (0,0,0), L)
                    tp = _touching_plaqs_3d(sh_e, L)
                    assert len(tp) <= 36
                    all8_steps.append(st); all8_tcnt.append(len(tp)); all8_tpl.append(tp + [(0,0,0,0)]*(36-len(tp)))
                    all8_edges.append(sh_e); all8_plaqs.append(tp)
            return
        for d in range(3):
            for s in (1, -1):
                if steps and (steps[-1]>>1)==d and ((steps[-1]&1)==(0 if s==-1 else 1)): continue
                np_ = _step3(pos, d, s, L)
                nd = (disp[0]+(s if d==0 else 0), disp[1]+(s if d==1 else 0), disp[2]+(s if d==2 else 0))
                if len(steps) < 7 and np_ in used_v: continue
                if len(steps) == 7 and np_ != (0,0,0): continue
                e = _uedge3(pos, d, s, L)
                if e in edges: continue
                dfs8(np_, nd, used_v | {np_}, edges | {e}, steps + [2*d + (0 if s>0 else 1)])
    dfs8((0,0,0), (0,0,0), {(0,0,0)}, set(), [])
    assert len(all8_steps) == 207

    # Partition 207 len-8 classes into exact 11 O_h orbits (modulo torus translations!)
    orbits8 = {}
    for idx, es in enumerate(all8_edges):
        best = None
        for perm, sgns in OH_OPS:
            e2 = _oh_apply_edges(es, perm, sgns, L)
            vs = set()
            for (p, d) in e2: vs.add(p); vs.add(_step3(p, d, 1, L))
            for v0 in vs:
                sh = tuple(sorted((((p[0]-v0[0])%L, (p[1]-v0[1])%L, (p[2]-v0[2])%L), d) for (p, d) in e2))
                if best is None or sh < best: best = sh
        orbits8.setdefault(best, []).append(idx)
    assert len(orbits8) == 11, f"Expected 11 O_h len-8 orbits, got {len(orbits8)}"
    rep8_idx  = np.array([members[0] for members in orbits8.values()], dtype=np.int32)
    rep8_mult = np.array([float(len(members)) for members in orbits8.values()], dtype=np.float64)
    assert sorted([int(m)*216 for m in rep8_mult]) == [648, 1296, 1296, 2592, 2592, 2592, 2592, 5184, 5184, 10368, 10368]

    # Precompute bitsets for shifted 207 len-8 classes and 25 len-6 classes (super fast mask build!)
    e8_bs = [[0]*V for _ in range(207)]
    p8_bs = [[0]*V for _ in range(207)]
    for b0 in range(207):
        eb = all8_edges[b0]; pb = all8_plaqs[b0]
        for dx in range(L):
            for dy in range(L):
                for dz in range(L):
                    di = (dx*L + dy)*L + dz
                    e8_bs[b0][di] = _edge_bitset(_shift_edges(eb, dx, dy, dz, L), L)
                    p8_bs[b0][di] = _plaq_bitset(_shift_plaqs(pb, dx, dy, dz, L), L)

    # 3. Exact mask68 (4 x 207 x 216) & mask88 (11 x 207 x 216): 0=edge-overlap, 1=separated, 2=contacting!
    mask68 = np.zeros((4, 207, V), dtype=np.uint8)
    cnt68_sep = 0; cnt68_cont = 0
    for ri in range(4):
        a0 = int(rep6_idx[ri]); ea = _edge_bitset(l6_edges[a0], L); pa = _plaq_bitset(l6_plaqs[a0], L)
        mult = rep6_mult[ri]
        for b0 in range(207):
            eb_arr = e8_bs[b0]; pb_arr = p8_bs[b0]
            s_c = 0; c_c = 0
            for di in range(V):
                if ea & eb_arr[di]: continue
                if (pa & pb_arr[di]) == 0: mask68[ri, b0, di] = 1; s_c += 1
                else:                      mask68[ri, b0, di] = 2; c_c += 1
            cnt68_sep  += int(round(mult * V * s_c))
            cnt68_cont += int(round(mult * V * c_c))

    mask88 = np.zeros((11, 207, V), dtype=np.uint8)
    cnt88_sep = 0; cnt88_cont = 0
    for ri in range(11):
        a0 = int(rep8_idx[ri]); ea = e8_bs[a0][0]; pa = p8_bs[a0][0]
        mult = 0.5 * rep8_mult[ri]
        for b0 in range(207):
            eb_arr = e8_bs[b0]; pb_arr = p8_bs[b0]
            s_c = 0; c_c = 0
            for di in range(V):
                if ea & eb_arr[di]: continue
                if (pa & pb_arr[di]) == 0: mask88[ri, b0, di] = 1; s_c += 1
                else:                      mask88[ri, b0, di] = 2; c_c += 1
            cnt88_sep  += int(round(mult * V * s_c))
            cnt88_cont += int(round(mult * V * c_c))

    # 4. Exact sep66_mask (25 x 25 x 216) & exact N_sep_666 (unordered face-disjoint 6x6x6 triples!)
    p6_bs = [[0]*V for _ in range(25)]
    for ch in range(25):
        pb = l6_plaqs[ch]
        for dx in range(L):
            for dy in range(L):
                for dz in range(L):
                    p6_bs[ch][(dx*L+dy)*L+dz] = _plaq_bitset(_shift_plaqs(pb, dx, dy, dz, L), L)
    sep66_mask = np.zeros((25, 25, V), dtype=np.uint8)
    for a0 in range(25):
        pa = p6_bs[a0][0]
        for b0 in range(25):
            pb_arr = p6_bs[b0]
            for di in range(V):
                if (pa & pb_arr[di]) == 0:
                    sep66_mask[a0, b0, di] = 1
    # Exact N_sep_666 via 4 O_h reps (vectorized!)
    uniq6_c = []; uniq6_s = []
    for ch in range(25):
        for s in range(V):
            if ch >= 22:
                d = ch - 22; sx = s//36; sy = (s//6)%6; sz = s%6
                if (sx if d==0 else (sy if d==1 else sz)) != 0: continue
            uniq6_c.append(ch); uniq6_s.append(s)
    assert len(uniq6_c) == 4860
    uniq6_c = np.array(uniq6_c, dtype=np.int32); uniq6_s = np.array(uniq6_s, dtype=np.int32)
    ux = uniq6_s // 36; uy = (uniq6_s // 6) % 6; uz = uniq6_s % 6
    tot_ord_sep3 = 0
    for ri, n_orbit in [(0, 1296), (6, 2592), (18, 864), (22, 108)]:
        ok = sep66_mask[ri, uniq6_c, uniq6_s] == 1
        sc = uniq6_c[ok]; sx = ux[ok]; sy = uy[ok]; sz = uz[ok]
        dx = (sx[None, :] - sx[:, None]) % L
        dy = (sy[None, :] - sy[:, None]) % L
        dz = (sz[None, :] - sz[:, None]) % L
        didx = (dx*L + dy)*L + dz
        n_pairs_23 = int(np.sum(sep66_mask[sc[:, None], sc[None, :], didx]))
        tot_ord_sep3 += n_orbit * n_pairs_23
    assert tot_ord_sep3 % 6 == 0
    N_sep_666 = tot_ord_sep3 // 6

    # 5. Square edge-disjoint mask (3 x 3 x 216) for (j=1 sq) x (j=1/2 sq)
    sq_edges = []
    for pl in range(3):
        d1 = 0 if pl<2 else 1; d2 = 1 if pl==0 else 2
        sq_edges.append(_steps_to_edges([2*d1, 2*d2, 2*d1+1, 2*d2+1], L))
    mask_sq2 = np.zeros((3, 3, V), dtype=np.uint8)
    cnt_sq2 = 0
    for a0 in range(3):
        ea = _edge_bitset(sq_edges[a0], L)
        for b0 in range(3):
            for dx in range(L):
                for dy in range(L):
                    for dz in range(L):
                        eb = _edge_bitset(_shift_edges(sq_edges[b0], dx, dy, dz, L), L)
                        if (ea & eb) == 0:
                            mask_sq2[a0, b0, (dx*L+dy)*L+dz] = 1
                            cnt_sq2 += V

    # 6. Vertex-sharing square intertwiners Psi_1 (tags 0..5: sq^sq, sq^rect, sq^Lbent, sq^chair, sq^wrap6, sq^oct!)
    def enum_rooted_c(n):
        res = set()
        def dfs(pos, disp, used_v, edges, path):
            rem = n - len(path)
            if abs(disp[0])+abs(disp[1])+abs(disp[2]) > rem: return
            if rem == 0:
                if pos == (0,0,0) and disp == (0,0,0): res.add(frozenset(edges))
                return
            for d in range(3):
                for s in (1, -1):
                    if path and path[-1] == (d, -s): continue
                    np_ = _step3(pos, d, s, L)
                    nd = (disp[0]+(s if d==0 else 0), disp[1]+(s if d==1 else 0), disp[2]+(s if d==2 else 0))
                    if len(path) < n - 1 and np_ in used_v: continue
                    if len(path) == n - 1 and np_ != (0,0,0): continue
                    e = _uedge3(pos, d, s, L)
                    if e in edges: continue
                    dfs(np_, nd, used_v | {np_}, edges | {e}, path + [(d, s)])
        dfs((0,0,0), (0,0,0), {(0,0,0)}, set(), [])
        return list(res)
    def verts_of(es):
        vs = set()
        for (p, d) in es: vs.add(p); vs.add(_step3(p, d, 1, L))
        return vs
    def cls6(es):
        vs = verts_of(es); dc = [0,0,0]
        for (_, d) in es: dc[d] += 1
        dc.sort()
        if dc == [0, 2, 4]: return 0
        ch = sum(1 for v in vs for d in range(3) if _step3(v, d, 1, L) in vs and (v, d) not in es)
        return 1 if ch == 1 else 2

    c4_r = [(es, verts_of(es)) for es in enum_rooted_c(4)]
    c6_r = [[], [], []]
    for es in enum_rooted_c(6): c6_r[cls6(es)].append((es, verts_of(es)))
    w6_r = [(frozenset(_steps_to_edges([2*d]*6, L)), verts_of(_steps_to_edges([2*d]*6, L))) for d in range(3)]
    c8_r = [(es, verts_of(es)) for es in enum_rooted_c(8)]

    f8_tag=[]; f8_mult=[]; f8_lenA=[]; f8_stA=[]; f8_lenB=[]; f8_stB=[]; f8_tcnt=[]; f8_tpl=[]
    f8_tot = [0]*6
    for tag, listA, listB, same in [
        (0, c4_r, c4_r,   True),
        (1, c4_r, c6_r[0],False),
        (2, c4_r, c6_r[1],False),
        (3, c4_r, c6_r[2],False),
        (4, c4_r, w6_r,   False),
        (5, c4_r, c8_r,   False),
    ]:
        orbits = {}
        for i, (eA, vA) in enumerate(listA):
            j0 = i + 1 if same else 0
            for j in range(j0, len(listB)):
                eB, vB = listB[j]
                if not eA.isdisjoint(eB): continue
                if len(vA & vB) != 1: continue
                best = None
                for perm, sgns in OH_OPS:
                    a2 = tuple(sorted(_oh_apply_edges(eA, perm, sgns, L)))
                    b2 = tuple(sorted(_oh_apply_edges(eB, perm, sgns, L)))
                    k = (a2, b2)
                    if same and k[1] < k[0]: k = (k[1], k[0])
                    if best is None or k < best: best = k
                if best not in orbits: orbits[best] = [0, eA, eB]
                orbits[best][0] += 1
                f8_tot[tag] += V
        for _, (cnt, eA, eB) in orbits.items():
            sA = _edges_to_cycle_steps(eA, (0,0,0), L); sB = _edges_to_cycle_steps(eB, (0,0,0), L)
            tp = _touching_plaqs_3d(eA | eB, L)
            assert len(tp) <= 56
            f8_tag.append(tag); f8_mult.append(float(cnt))
            f8_lenA.append(len(sA)); f8_stA.append(sA + [0]*(8 - len(sA)))
            f8_lenB.append(len(sB)); f8_stB.append(sB + [0]*(8 - len(sB)))
            f8_tcnt.append(len(tp)); f8_tpl.append(tp + [(0,0,0,0)]*(56 - len(tp)))

    # 7. j=1-rung Theta graphs (tags 0..8)
    by_lv = {}
    def dfs_p(pos, disp, used_v, edges, steps):
        l = len(steps)
        if l >= 1: by_lv.setdefault((l, disp), []).append((frozenset(used_v - {(0,0,0), pos}), frozenset(edges), list(steps)))
        if l == 5: return
        for d in range(3):
            for s in (1, -1):
                if steps and (steps[-1]>>1)==d and ((steps[-1]&1)==(0 if s==-1 else 1)): continue
                np_ = _step3(pos, d, s, L)
                if np_ in used_v: continue
                nd = (disp[0]+(s if d==0 else 0), disp[1]+(s if d==1 else 0), disp[2]+(s if d==2 else 0))
                dfs_p(np_, nd, used_v | {np_}, edges | {_uedge3(pos, d, s, L)}, steps + [2*d + (0 if s>0 else 1)])
    dfs_p((0,0,0), (0,0,0), {(0,0,0)}, set(), [])
    th_specs = [(0,1,3,3),(1,1,3,5),(2,2,2,4),(3,3,1,3),(4,2,4,4),(5,3,3,3),(6,4,2,2),(7,1,5,5),(8,3,1,5)]
    th_tag=[]; th_mult=[]; th_lr=[]; th_str=[]; th_l1=[]; th_st1=[]; th_l2=[]; th_st2=[]; th_tcnt=[]; th_tpl=[]
    th_tot = [0]*9
    for tag, lr, l1, l2 in th_specs:
        orbits = {}
        for (ll, disp), plist in by_lv.items():
            if ll != lr: continue
            p1s = by_lv.get((l1, disp), []); p2s = by_lv.get((l2, disp), [])
            for ivR, eR, stR in plist:
                for i1, (iv1, e1, st1) in enumerate(p1s):
                    if not ivR.isdisjoint(iv1) or not eR.isdisjoint(e1): continue
                    j0 = i1 + 1 if l1 == l2 else 0
                    for j2 in range(j0, len(p2s)):
                        iv2, e2, st2 = p2s[j2]
                        if not ivR.isdisjoint(iv2) or not eR.isdisjoint(e2): continue
                        if not iv1.isdisjoint(iv2) or not e1.isdisjoint(e2): continue
                        best = None
                        for perm, sgns in OH_OPS:
                            r2 = tuple(sorted(_oh_apply_edges(eR, perm, sgns, L)))
                            a2 = tuple(sorted(_oh_apply_edges(e1, perm, sgns, L)))
                            b2 = tuple(sorted(_oh_apply_edges(e2, perm, sgns, L)))
                            if b2 < a2: a2, b2 = b2, a2
                            k = (r2, a2, b2)
                            if best is None or k < best: best = k
                        if best not in orbits: orbits[best] = [0, stR, st1, st2, eR | e1 | e2]
                        orbits[best][0] += 1; th_tot[tag] += V // 2
        for _, (cnt, stR, st1, st2, eall) in orbits.items():
            tp = _touching_plaqs_3d(eall, L); assert len(tp) <= 56
            th_tag.append(tag); th_mult.append(0.5*float(cnt))
            th_lr.append(lr); th_str.append(stR + [0]*(4 - lr))
            th_l1.append(l1); th_st1.append(st1 + [0]*(6 - l1))
            th_l2.append(l2); th_st2.append(st2 + [0]*(6 - l2))
            th_tcnt.append(len(tp)); th_tpl.append(tp + [(0,0,0,0)]*(56 - len(tp)))

    # 8. Exact j=3/2 Book (1 O_h orbit, mult=12.0 -> 2,592!) & j=3/2 Mixed (2 O_h orbits: planar mult=12.0, Lbent mult=24.0 -> 7,776!)
    # Rung R = +x (step 0); 3 petals: +y,+x,-y (2,0,3), -y,+x,+y (3,0,2), +z,+x,-z (4,0,5)
    bk_sr = np.array([0], dtype=np.int32)
    bk_s1 = np.array([[2, 0, 3]], dtype=np.int32)
    bk_s2 = np.array([[3, 0, 2]], dtype=np.int32)
    bk_s3 = np.array([[4, 0, 5]], dtype=np.int32)
    bk_es = _steps_to_edges([0], L) | _steps_to_edges([2,0,3], L) | _steps_to_edges([3,0,2], L) | _steps_to_edges([4,0,5], L)
    bk_tp = _touching_plaqs_3d(bk_es, L); assert len(bk_tp) <= 40
    bk_mult = np.array([12.0], dtype=np.float64)
    bk_tcnt = np.array([len(bk_tp)], dtype=np.int32)
    bk_tpl  = np.array([bk_tp + [(0,0,0,0)]*(40 - len(bk_tp))], dtype=np.int32)

    mx_sr = np.array([0, 0], dtype=np.int32)
    mx_s1 = np.array([[2, 0, 3], [2, 0, 3]], dtype=np.int32)
    mx_s2 = np.array([[3, 0, 2], [4, 0, 5]], dtype=np.int32)
    mx_tp0 = _touching_plaqs_3d(_steps_to_edges([0], L) | _steps_to_edges([2,0,3], L) | _steps_to_edges([3,0,2], L), L)
    mx_tp1 = _touching_plaqs_3d(_steps_to_edges([0], L) | _steps_to_edges([2,0,3], L) | _steps_to_edges([4,0,5], L), L)
    mx_mult = np.array([12.0, 24.0], dtype=np.float64)
    mx_tcnt = np.array([len(mx_tp0), len(mx_tp1)], dtype=np.int32)
    mx_tpl  = np.array([mx_tp0 + [(0,0,0,0)]*(32-len(mx_tp0)), mx_tp1 + [(0,0,0,0)]*(32-len(mx_tp1))], dtype=np.int32)

    data = {
        "l6_steps": np.ascontiguousarray(l6_steps, dtype=np.int32),
        "l6_tcnt":  np.ascontiguousarray(l6_tcnt,  dtype=np.int32),
        "l6_tpl":   np.ascontiguousarray(l6_tpl,   dtype=np.int32),
        "rep6_idx": rep6_idx, "rep6_mult": rep6_mult,
        "all8_steps": np.ascontiguousarray(all8_steps, dtype=np.int32),
        "all8_tcnt":  np.ascontiguousarray(all8_tcnt,  dtype=np.int32),
        "all8_tpl":   np.ascontiguousarray(all8_tpl,   dtype=np.int32),
        "rep8_idx": rep8_idx, "rep8_mult": rep8_mult,
        "mask68": mask68, "mask88": mask88, "sep66_mask": sep66_mask, "mask_sq2": mask_sq2,
        "counts_meta": np.array([cnt68_sep, cnt68_cont, cnt88_sep, cnt88_cont, N_sep_666, cnt_sq2], dtype=np.int64),
        "f8_tag": np.ascontiguousarray(f8_tag, dtype=np.int32),
        "f8_mult": np.ascontiguousarray(f8_mult, dtype=np.float64),
        "f8_lenA": np.ascontiguousarray(f8_lenA, dtype=np.int32),
        "f8_stA": np.ascontiguousarray(f8_stA, dtype=np.int32),
        "f8_lenB": np.ascontiguousarray(f8_lenB, dtype=np.int32),
        "f8_stB": np.ascontiguousarray(f8_stB, dtype=np.int32),
        "f8_tcnt": np.ascontiguousarray(f8_tcnt, dtype=np.int32),
        "f8_tpl": np.ascontiguousarray(f8_tpl, dtype=np.int32),
        "f8_tot": np.array(f8_tot, dtype=np.int64),
        "th_tag": np.ascontiguousarray(th_tag, dtype=np.int32),
        "th_mult": np.ascontiguousarray(th_mult, dtype=np.float64),
        "th_lr": np.ascontiguousarray(th_lr, dtype=np.int32),
        "th_str": np.ascontiguousarray(th_str, dtype=np.int32),
        "th_l1": np.ascontiguousarray(th_l1, dtype=np.int32),
        "th_st1": np.ascontiguousarray(th_st1, dtype=np.int32),
        "th_l2": np.ascontiguousarray(th_l2, dtype=np.int32),
        "th_st2": np.ascontiguousarray(th_st2, dtype=np.int32),
        "th_tcnt": np.ascontiguousarray(th_tcnt, dtype=np.int32),
        "th_tpl": np.ascontiguousarray(th_tpl, dtype=np.int32),
        "th_tot": np.array(th_tot, dtype=np.int64),
        "bk_mult": bk_mult, "bk_sr": bk_sr, "bk_s1": bk_s1, "bk_s2": bk_s2, "bk_s3": bk_s3, "bk_tcnt": bk_tcnt, "bk_tpl": bk_tpl,
        "mx_mult": mx_mult, "mx_sr": mx_sr, "mx_s1": mx_s1, "mx_s2": mx_s2, "mx_tcnt": mx_tcnt, "mx_tpl": mx_tpl,
    }
    np.savez(GEOM_NPZ, **data)
    _G67_CACHE = data
    return _G67_CACHE

# ==================== CTYPES LOADERS ====================
_L1 = None; _L2 = None
def _get_l1():
    global _L1
    if _L1 is None:
        lib = ctypes.CDLL(SO_EXP1)
        lib.test_wave67_exp1_j32_states.argtypes = [ctypes.c_uint64, ctypes.POINTER(ctypes.c_double)]
        lib.run_wave67_exp1_bsimple_chain.argtypes = [
            ctypes.c_int, ctypes.c_double, ctypes.c_double, ctypes.c_double, ctypes.c_double,
            ctypes.c_int, ctypes.c_int, ctypes.c_int, ctypes.c_uint64,
            ctypes.POINTER(ctypes.c_int), ctypes.POINTER(ctypes.c_int), ctypes.POINTER(ctypes.c_int),
            ctypes.POINTER(ctypes.c_int), ctypes.POINTER(ctypes.c_double),
            ctypes.POINTER(ctypes.c_int), ctypes.POINTER(ctypes.c_int), ctypes.POINTER(ctypes.c_int),
            ctypes.POINTER(ctypes.c_int), ctypes.POINTER(ctypes.c_double),
            ctypes.POINTER(ctypes.c_uint8), ctypes.POINTER(ctypes.c_uint8),
            ctypes.POINTER(ctypes.c_uint8), ctypes.c_double, ctypes.POINTER(ctypes.c_uint8),
            ctypes.c_int, ctypes.POINTER(ctypes.c_int), ctypes.POINTER(ctypes.c_double),
            ctypes.POINTER(ctypes.c_int), ctypes.POINTER(ctypes.c_int),
            ctypes.POINTER(ctypes.c_int), ctypes.POINTER(ctypes.c_int),
            ctypes.POINTER(ctypes.c_int), ctypes.POINTER(ctypes.c_int),
            ctypes.c_int, ctypes.POINTER(ctypes.c_int), ctypes.POINTER(ctypes.c_double),
            ctypes.POINTER(ctypes.c_int), ctypes.POINTER(ctypes.c_int),
            ctypes.POINTER(ctypes.c_int), ctypes.POINTER(ctypes.c_int),
            ctypes.POINTER(ctypes.c_int), ctypes.POINTER(ctypes.c_int),
            ctypes.POINTER(ctypes.c_int), ctypes.POINTER(ctypes.c_int),
            ctypes.c_int, ctypes.POINTER(ctypes.c_double), ctypes.POINTER(ctypes.c_int),
            ctypes.POINTER(ctypes.c_int), ctypes.POINTER(ctypes.c_int), ctypes.POINTER(ctypes.c_int),
            ctypes.POINTER(ctypes.c_int), ctypes.POINTER(ctypes.c_int),
            ctypes.c_int, ctypes.POINTER(ctypes.c_double), ctypes.POINTER(ctypes.c_int),
            ctypes.POINTER(ctypes.c_int), ctypes.POINTER(ctypes.c_int),
            ctypes.POINTER(ctypes.c_int), ctypes.POINTER(ctypes.c_int),
            ctypes.POINTER(ctypes.c_double), ctypes.POINTER(ctypes.c_double),
            ctypes.POINTER(ctypes.c_double), ctypes.POINTER(ctypes.c_double),
            ctypes.POINTER(ctypes.c_double), ctypes.POINTER(ctypes.c_double),
            ctypes.POINTER(ctypes.c_double), ctypes.POINTER(ctypes.c_double),
        ]
        _L1 = lib
    return _L1

def _get_l2():
    global _L2
    if _L2 is None:
        lib = ctypes.CDLL(SO_EXP2)
        lib.eval_wave66_fiber_grad_once.argtypes = [
            ctypes.c_int, ctypes.POINTER(ctypes.c_double), ctypes.c_double, ctypes.c_double,
            ctypes.POINTER(ctypes.c_double), ctypes.POINTER(ctypes.c_double), ctypes.POINTER(ctypes.c_double),
        ]
        lib.eval_wave66_fiber_hess_matvec_g0.argtypes = [
            ctypes.c_int, ctypes.POINTER(ctypes.c_double), ctypes.c_double, ctypes.c_double,
            ctypes.POINTER(ctypes.c_double), ctypes.POINTER(ctypes.c_double), ctypes.POINTER(ctypes.c_double),
            ctypes.POINTER(ctypes.c_double), ctypes.POINTER(ctypes.c_double),
        ]
        lib.minimize_wave67_fiber_saddle_44.argtypes = [
            ctypes.POINTER(ctypes.c_double), ctypes.c_double, ctypes.c_double,
            ctypes.POINTER(ctypes.c_double), ctypes.POINTER(ctypes.c_double),
            ctypes.c_int, ctypes.c_double, ctypes.POINTER(ctypes.c_double),
        ]
        lib.run_wave66_rp14_rg_step.argtypes = [
            ctypes.c_int, ctypes.c_int, ctypes.c_int, ctypes.POINTER(ctypes.c_double),
            ctypes.c_double, ctypes.c_double,
            ctypes.c_int, ctypes.c_int, ctypes.c_int, ctypes.c_double, ctypes.c_int, ctypes.c_uint64,
            ctypes.POINTER(ctypes.c_double), ctypes.POINTER(ctypes.c_double), ctypes.POINTER(ctypes.c_double),
        ]
        lib.run_wave67_rp14_rg_and_tails.argtypes = [
            ctypes.c_int, ctypes.c_int, ctypes.c_int, ctypes.POINTER(ctypes.c_double),
            ctypes.c_double, ctypes.c_double,
            ctypes.c_int, ctypes.c_int, ctypes.c_int, ctypes.c_double, ctypes.c_int, ctypes.c_uint64,
            ctypes.c_int, ctypes.POINTER(ctypes.c_double),
            ctypes.POINTER(ctypes.c_double), ctypes.POINTER(ctypes.c_double), ctypes.POINTER(ctypes.c_double),
            ctypes.POINTER(ctypes.c_double), ctypes.POINTER(ctypes.c_double),
            ctypes.POINTER(ctypes.c_double), ctypes.POINTER(ctypes.c_double),
            ctypes.POINTER(ctypes.c_double),
        ]
        _L2 = lib
    return _L2

# ==================== EXP 1 WORKER ====================
def worker_exp1_bsimple(args):
    b, u1, c2, c3, n_therm, n_meas, n_skip, seed = args
    g = build_or_load_geom_wave67(); lib = _get_l1()
    og = np.zeros(4); p68 = np.zeros(4); p88 = np.zeros(4); t666 = np.zeros(4)
    f8 = np.zeros(12); th = np.zeros(18); j32 = np.zeros(6); j1 = np.zeros(12)
    lib.run_wave67_exp1_bsimple_chain(
        6, b, u1, c2, c3, n_therm, n_meas, n_skip, seed,
        _ip(g["l6_steps"]), _ip(g["l6_tcnt"]), _ip(g["l6_tpl"]), _ip(g["rep6_idx"]), _dp(g["rep6_mult"]),
        _ip(g["all8_steps"]), _ip(g["all8_tcnt"]), _ip(g["all8_tpl"]), _ip(g["rep8_idx"]), _dp(g["rep8_mult"]),
        _up(g["mask68"]), _up(g["mask88"]), _up(g["sep66_mask"]), float(g["counts_meta"][4]), _up(g["mask_sq2"]),
        int(len(g["f8_tag"])), _ip(g["f8_tag"]), _dp(g["f8_mult"]),
        _ip(g["f8_lenA"]), _ip(g["f8_stA"]), _ip(g["f8_lenB"]), _ip(g["f8_stB"]), _ip(g["f8_tcnt"]), _ip(g["f8_tpl"]),
        int(len(g["th_tag"])), _ip(g["th_tag"]), _dp(g["th_mult"]), _ip(g["th_lr"]), _ip(g["th_str"]),
        _ip(g["th_l1"]), _ip(g["th_st1"]), _ip(g["th_l2"]), _ip(g["th_st2"]), _ip(g["th_tcnt"]), _ip(g["th_tpl"]),
        int(len(g["bk_mult"])), _dp(g["bk_mult"]), _ip(g["bk_sr"]), _ip(g["bk_s1"]), _ip(g["bk_s2"]), _ip(g["bk_s3"]),
        _ip(g["bk_tcnt"]), _ip(g["bk_tpl"]),
        int(len(g["mx_mult"])), _dp(g["mx_mult"]), _ip(g["mx_sr"]), _ip(g["mx_s1"]), _ip(g["mx_s2"]),
        _ip(g["mx_tcnt"]), _ip(g["mx_tpl"]),
        _dp(og), _dp(p68), _dp(p88), _dp(t666), _dp(f8), _dp(th), _dp(j32), _dp(j1)
    )
    return og, p68, p88, t666, f8, th, j32, j1

# ==================== EXP 2A WORKERS & EXACT UNIT-IR PROJECTION ====================
def project_unit_ir_rp14(Gm, vm, mode):
    """Exact 2-stage unit-IR projection eliminating unconstrained UV/IR tilt:
       - 'ray14': 1-param fixed-ray onto RAY_RP_EXT14: b_IR = (r14 . v) / (r14 . G . r14), c = b_IR * r14.
       - 'unitir14': Stage 1 locks b_IR = b_ray(RAY_RP_EXT14); Stage 2 solves all 12 UV couplings c[2..13]
                     under exact linear IR constraint c[0] === b_IR, c[1] === b_IR - 4*c[7], then clamps
                     c[7] >= 0 and positivity floors >= 0.08 * b_IR (STRICTLY preserving b_IR)!"""
    r14 = RAY_RP_EXT14
    G14 = Gm[:14, :14]; v14 = vm[:14]
    b_ir = float(r14 @ v14) / max(1e-18, float(r14 @ G14 @ r14))
    b_ir = max(0.02, b_ir)
    if mode == "ray14":
        return b_ir * r14
    # Stage 2: solve 12 UV couplings d = c[2..13] minimizing ||G_eff - b_ir*(W0+W1) - sum d_k Wtilde_k||^2
    # where Wtilde_7 = W_7 - 4*W_1 so c[1] = b_ir - 4*d[5]!
    # Linear map M (14 x 12) + offset b_ir * e_IR (e_IR = e_0 + e_1):
    e_ir = np.zeros(14); e_ir[0] = 1.0; e_ir[1] = 1.0
    M = np.zeros((14, 12))
    for k in range(12):
        col = k + 2
        M[col, k] = 1.0
        if col == 7: M[1, k] = -4.0
    # Regularize gently (1e-4 * b_ir^2? No, 1e-8 ridge only for numerical conditioning)
    G_d = M.T @ G14 @ M + 1e-8 * np.eye(12)
    rhs_d = M.T @ (v14 - b_ir * (G14 @ e_ir))
    d_opt = np.linalg.solve(G_d, rhs_d)
    c14 = b_ir * e_ir + M @ d_opt
    return clamp_rp14(c14, "rp14")

def worker_exp2_rg_step(args):
    L, grp, is_wilson, c14_list, kp_sp, kp_tm, n_therm, n_meas, n_skip, eps_rw, n_hit, seed = args
    lib = _get_l2()
    c14 = np.ascontiguousarray(c14_list, dtype=np.float64)
    G = np.zeros((20, 20), dtype=np.float64); v = np.zeros(20, dtype=np.float64); dg = np.zeros(8, dtype=np.float64)
    lib.run_wave66_rp14_rg_step(L, grp, is_wilson, _dp(c14), kp_sp, kp_tm, n_therm, n_meas, n_skip, eps_rw, n_hit, seed, _dp(G), _dp(v), _dp(dg))
    return G, v, dg

def worker_exp2_rg_tails(args):
    L, grp, is_wilson, c14_list, kp_sp, kp_tm, n_therm, n_meas, n_skip, eps_rw, n_hit, seed, eps_grid = args
    lib = _get_l2()
    c14 = np.ascontiguousarray(c14_list, dtype=np.float64)
    eg  = np.ascontiguousarray(eps_grid, dtype=np.float64)
    ne  = len(eg)
    G = np.zeros((20, 20), dtype=np.float64); v = np.zeros(20, dtype=np.float64); dg = np.zeros(8, dtype=np.float64)
    tfs = np.zeros(ne); tft = np.zeros(ne); tcs = np.zeros(ne); tct = np.zeros(ne); md = np.zeros(4)
    lib.run_wave67_rp14_rg_and_tails(
        L, grp, is_wilson, _dp(c14), kp_sp, kp_tm, n_therm, n_meas, n_skip, eps_rw, n_hit, seed,
        ne, _dp(eg), _dp(G), _dp(v), _dp(dg), _dp(tfs), _dp(tft), _dp(tcs), _dp(tct), _dp(md)
    )
    return G, v, dg, tfs, tft, tcs, tct, md

# ==================== EXP 2B-1: DETERMINISTIC SMALL-FIELD CONVEXITY RADIUS eps_* ====================
def _qmul_np(a, b):
    return np.array([
        a[0]*b[0]-a[1]*b[1]-a[2]*b[2]-a[3]*b[3],
        a[0]*b[1]+a[1]*b[0]+a[2]*b[3]-a[3]*b[2],
        a[0]*b[2]-a[1]*b[3]+a[2]*b[0]+a[3]*b[1],
        a[0]*b[3]+a[1]*b[2]-a[2]*b[1]+a[3]*b[0],
    ], dtype=np.float64)
def _qinv_np(a): return np.array([a[0], -a[1], -a[2], -a[3]], dtype=np.float64)
def _qexp_np(v):
    nr = float(np.linalg.norm(v))
    if nr < 1e-15: return np.array([1.0, v[0], v[1], v[2]], dtype=np.float64)
    s = math.sin(nr) / nr
    return np.array([math.cos(nr), v[0]*s, v[1]*s, v[2]*s], dtype=np.float64)

def max_plaq_dev_box(L, U_arr):
    planes = [(0,1),(0,2),(0,3),(1,2),(1,3),(2,3)]
    def sid(t,x,y,z): return ((t*L+x)*L+y)*L+z
    mx = 0.0
    for t in range(L):
        for x in range(L):
            for y in range(L):
                for z in range(L):
                    s = sid(t,x,y,z); c = [t,x,y,z]
                    for m, n in planes:
                        cm = list(c); cm[m] = (cm[m]+1)%L; cn = list(c); cn[n] = (cn[n]+1)%L
                        sm = sid(*cm); sn = sid(*cn)
                        P = _qmul_np(_qmul_np(U_arr[4*s+m], U_arr[4*sm+n]), _qmul_np(_qinv_np(U_arr[4*sn+m]), _qinv_np(U_arr[4*s+n])))
                        dv = 1.0 - float(P[0])
                        if dv > mx: mx = dv
    return mx

def build_bg_exact_eps(L, kind, eps_target, seed):
    """Construct exact SU(2) gauge field on L^4 with max_p(1 - tau_p) == eps_target to 1e-11!"""
    N = L**4; E = 4*N
    if eps_target <= 1e-15:
        U = np.zeros((E, 4)); U[:, 0] = 1.0; return U
    def sid(t,x,y,z): return ((t*L+x)*L+y)*L+z
    def gen_A():
        A = np.zeros((E, 3), dtype=np.float64)
        if kind == "SAVVIDY":
            # Staggered abelian magnetic flux in (1,2) plane: exact tau = cos(theta) everywhere in (1,2)!
            for t in range(L):
                for x in range(L):
                    for y in range(L):
                        for z in range(L):
                            if x % 2 == 1:
                                A[4*sid(t,x,y,z) + 2, 2] = 1.0
        elif kind == "NONAB_STAG":
            # Maximal non-Abelian staggered curvature across ALL 4 axes!
            for t in range(L):
                for x in range(L):
                    for y in range(L):
                        for z in range(L):
                            s = sid(t,x,y,z)
                            if y % 2 == 1: A[4*s + 1, 0] = 1.0
                            if z % 2 == 1: A[4*s + 2, 1] = 1.0
                            if x % 2 == 1: A[4*s + 3, 2] = 1.0
                            if (x+y+z) % 2 == 1: A[4*s + 0] = np.array([1.0, 1.0, 1.0]) / math.sqrt(3.0)
        else:
            rng = np.random.default_rng(seed)
            A = rng.normal(size=(E, 3))
        return A
    A = gen_A()
    def make_U(sc):
        U = np.zeros((E, 4), dtype=np.float64)
        for e in range(E): U[e] = _qexp_np(sc * A[e])
        return U
    # Bisection for exact max_p (1 - tau_p) == eps_target!
    lo, hi = 0.0, 0.05
    while max_plaq_dev_box(L, make_U(hi)) < eps_target and hi < 4.0:
        hi *= 1.8
    for _ in range(44):
        mid = 0.5 * (lo + hi)
        if max_plaq_dev_box(L, make_U(mid)) < eps_target: lo = mid
        else: hi = mid
    return make_U(0.5 * (lo + hi))

def worker_exp2b_smallfield_hess(args):
    action_tag, bg_kind, eps_val, b_val, is_fine_pert, seed = args
    lib = _get_l2()
    ray = RAY_RP_SREF_PLUS if action_tag == "RP8+" else RAY_RP_SREF
    c14 = np.ascontiguousarray(b_val * ray, dtype=np.float64)
    kp_sp, kp_tm = 12.0 * b_val, (16.0 / 3.0) * b_val

    if is_fine_pert:
        # Fine small-field ball perturbation around flat V = I!
        V_arr = np.zeros((64, 4), dtype=np.float64); V_arr[:, 0] = 1.0
        U_arr = build_bg_exact_eps(4, bg_kind, eps_val, seed)
        grad_inf = 0.0; max_dev_f = max_plaq_dev_box(4, U_arr)
    else:
        # Coarse small-field background V with max_p(1 - tau_p(V)) == eps_val, evaluated at EXACT classical saddle U_*(V)!
        V_arr = build_bg_exact_eps(2, bg_kind, eps_val, seed)
        U_arr = np.zeros((1024, 4), dtype=np.float64); U_arr[:, 0] = 1.0
        info = np.zeros(4, dtype=np.float64)
        lib.minimize_wave67_fiber_saddle_44(_dp(c14), kp_sp, kp_tm, _dp(V_arr), _dp(U_arr), 500, 1e-10, _dp(info))
        grad_inf = float(info[1]); max_dev_f = float(info[2])

    Q_odd = build_odd_gauge_orbit_44(U_arr)
    dim = 3072
    g0_buf = np.zeros(dim, dtype=np.float64)
    lib.eval_wave66_fiber_grad_once(4, _dp(c14), kp_sp, kp_tm, _dp(U_arr), _dp(V_arr), _dp(g0_buf))
    w_buf = np.zeros(dim, dtype=np.float64)
    shift = 30.0 * b_val
    def mv(v):
        vp = np.ascontiguousarray(v - Q_odd @ (Q_odd.T @ v), dtype=np.float64)
        lib.eval_wave66_fiber_hess_matvec_g0(4, _dp(c14), kp_sp, kp_tm, _dp(U_arr), _dp(V_arr), _dp(g0_buf), _dp(vp), _dp(w_buf))
        return (w_buf - Q_odd @ (Q_odd.T @ w_buf)) + shift * (Q_odd @ (Q_odd.T @ v))
    op = LinearOperator((dim, dim), matvec=mv, dtype=np.float64)
    evals, _ = eigsh(op, k=3, which="SA", tol=1e-3, maxiter=250)
    evals = np.sort(evals) / b_val
    return action_tag, bg_kind, float(eps_val), float(b_val), int(is_fine_pert), evals.tolist(), grad_inf, max_dev_f

# ==================== MAIN ====================
def main():
    t_start = time.time()
    print("=" * 116, flush=True)
    print("WAVE 67 MECHANISM DISCOVERY LAB (ROUTE F — AGENT 6, EMPIRICAL DIAGNOSTIC)", flush=True)
    print("  EXP 1 : Exact 6^3 b_W = 1.020 Remaining `B_simple` Heatmap (6x8, 8x8, 6x6x6, 4x{4,6,8} Psi_1, j=1/j=3/2!)", flush=True)
    print("  EXP 2A: Unit-IR-Constrained `RAY_RP_EXT14` & `RP-Ext14_unitIR` Iterated Flow (b_0 = 4.0 & 6.0, SU2 vs U1/O2)", flush=True)
    print("  EXP 2B: Deterministic Small-Field Convexity Radius eps_* & Large-Field Peierls Rate + b=16 AF (`RP-S_ref+`)", flush=True)
    print("=" * 116, flush=True)

    # ==================== PHASE 0: IRONCLAD SELF-TESTS ====================
    t0 = time.time()
    g67 = build_or_load_geom_wave67()
    l1 = _get_l1()
    e_j32 = np.zeros(7, dtype=np.float64)
    l1.test_wave67_exp1_j32_states(67001, _dp(e_j32))

    # Test saddle minimizer convergence + exact b-invariance of lmin(U_*(V))/b on b=6 vs b=12!
    r_b6  = worker_exp2b_smallfield_hess(("RP8+", "SAVVIDY", 0.04, 6.0,  0, 67002))
    r_b12 = worker_exp2b_smallfield_hess(("RP8+", "SAVVIDY", 0.04, 12.0, 0, 67002))
    b_inv_err = abs(r_b6[5][0] - r_b12[5][0])
    cm = g67["counts_meta"]

    p0 = {
        "ST1_J32_BOOK_NORM_LEAK": {"pass": bool(e_j32[0] < 0.015 and e_j32[1] < 0.015), "norm_err": float(e_j32[0]), "s12_leak": float(e_j32[1])},
        "ST1_J32_MIX_NORM_LEAK":  {"pass": bool(e_j32[2] < 0.015 and e_j32[3] < 0.015), "norm_err": float(e_j32[2]), "s12_leak": float(e_j32[3])},
        "ST1_J32_CHI_NORM_ORTH":  {"pass": bool(e_j32[4] < 0.015 and e_j32[6] < 0.015), "norm_err": float(e_j32[4]), "orth_err": float(e_j32[6])},
        "ST1_J32_GAUGE_INV":      {"pass": bool(e_j32[5] < 1e-13), "err": float(e_j32[5])},
        "ST1_GEOM_63_EXACT":      {"pass": bool(int(g67["f8_tot"][0])==6480 and int(g67["th_tot"][0])==3888 and int(cm[5])==648*635),
                                   "cnt68_sep": int(cm[0]), "cnt68_cont": int(cm[1]),
                                   "cnt88_sep": int(cm[2]), "cnt88_cont": int(cm[3]),
                                   "N_sep_666": int(cm[4]), "cnt_j1sq_j12sq": int(cm[5]),
                                   "n_f8_orbits": int(len(g67["f8_tag"])), "f8_tot": g67["f8_tot"].tolist()},
        "ST2_SADDLE_CONVERGENCE": {"pass": bool(r_b6[6] < 1e-6 and b_inv_err < 1e-4),
                                   "grad_inf_b6": float(r_b6[6]), "lmin_b6": float(r_b6[5][0]), "lmin_b12": float(r_b12[5][0]),
                                   "b_invariance_err": float(b_inv_err)},
    }
    all_p0 = all(v["pass"] for v in p0.values())
    print(f"[PHASE 0 SELF-TESTS ({len(p0)} checks, {time.time()-t0:.1f}s)] ALL_PASS = {all_p0}", flush=True)
    for k, v in p0.items():
        print(f"  {k:24s}: {'PASS' if v['pass'] else 'FAIL'} | { {kk: (round(vv, 10) if isinstance(vv, float) else vv) for kk, vv in v.items() if kk != 'pass'} }", flush=True)
    assert all_p0, "Phase 0 FAILED!"

    results = {
        "meta": {"wave": 67, "epistemic_status": "EMPIRICAL DIAGNOSTIC", "timestamp": time.strftime("%Y-%m-%d %H:%M:%S")},
        "phase0_self_tests": p0,
    }

    mp_ctx = multiprocessing.get_context("spawn")
    with ProcessPoolExecutor(max_workers=12, mp_context=mp_ctx) as pool:
        # ==============================================================================
        # EXP 1 — EXACT 6^3 b_W = 1.020 REMAINING `B_simple` HEATMAP
        # ==============================================================================
        print("\n" + "=" * 116, flush=True)
        print("EXP 1: EXACT 6^3 b_W = 1.020 TRUE EMPIRICAL HEATMAP OF ALL REMAINING `B_simple` CLASSES (12 x 850 MEAS)", flush=True)
        print("=" * 116, flush=True)
        t1 = time.time()
        b_w = 1.020; u1 = su2_u1(b_w); c2 = su2_c2(b_w); c3 = su2_c3(b_w); lam_lb = 1.67219
        jobs1 = [(b_w, u1, c2, c3, 180, 850, 2, 671000 + c) for c in range(12)]
        r1 = list(pool.map(worker_exp1_bsimple, jobs1))

        ogs  = np.array([x[0] for x in r1]); p68s = np.array([x[1] for x in r1])
        p88s = np.array([x[2] for x in r1]); t66s = np.array([x[3] for x in r1])
        f8s  = np.array([x[4] for x in r1]); ths  = np.array([x[5] for x in r1])
        j32s = np.array([x[6] for x in r1]); j1s  = np.array([x[7] for x in r1])

        D_ms = mean_se(ogs[:, 0]); T_ms = mean_se(ogs[:, 1])
        assert 1.74 < D_ms[0] < 1.78 and 1.75 < T_ms[0] < 1.79, f"OPEN CALIB FAILED: D={D_ms}, T={T_ms}"
        p0["ST1_OPEN_D_T_CALIB"] = {"pass": True, "D": D_ms, "T": T_ms}
        print(f"  Open-law calib: D={D_ms[0]:.5f}({D_ms[1]:.5f}) | T={T_ms[0]:.5f}({T_ms[1]:.5f}) | u1={u1:.6f}, c2={c2:.6f}, c3={c3:.6f}", flush=True)

        exp1_rows = {}
        def _log_row(key, cnt, bare_arr, dr_arr):
            rb = mean_se(bare_arr); rd = mean_se(dr_arr); rdl = mean_se(dr_arr / lam_lb)
            exp1_rows[key] = {"count": int(cnt), "bare": rb, "dressed_raw": rd, "dressed_over_lam": rdl}
            print(f"    {key:30s} ({int(cnt):12d}): bare={rb[0]:+.6f}({rb[1]:.6f}) | dr_raw={rd[0]:+.6f}({rd[1]:.6f}) | /lam={rdl[0]:+.6f}({rdl[1]:.6f})", flush=True)

        print("  --- 1A. Multi-Polygon Pairs & Triples (EXACT 6^3 3D-DFT & Unbiased Separated Triples!) ---", flush=True)
        _log_row("6x8 pairs SEPARATED (|k|=14)",  cm[0], p68s[:, 0], p68s[:, 1])
        _log_row("6x8 pairs CONTACTING (|k|=14)", cm[1], p68s[:, 2], p68s[:, 3])
        _log_row("8x8 pairs SEPARATED (|k|=16)",  cm[2], p88s[:, 0], p88s[:, 1])
        _log_row("8x8 pairs CONTACTING (|k|=16)", cm[3], p88s[:, 2], p88s[:, 3])
        _log_row("6x6x6 triples SEP (|k|=18)",    cm[4], t66s[:, 0], t66s[:, 1])
        _log_row("6x6x6 triples ALL-3 env",       4860*4859*4858//6, t66s[:, 2], t66s[:, 3])

        print("  --- 1B. Vertex-Sharing Square Intertwiners Psi_1 (4x4, 4x6, 4x8!) ---", flush=True)
        f8_labels = [
            "4x4 sq^sq (|k|=8)", "4x6 sq^rect (|k|=10)", "4x6 sq^Lbent (|k|=10)",
            "4x6 sq^chair (|k|=10)", "4x6 sq^wrap6 (|k|=10)", "4x8 sq^oct ALL (|k|=12)"
        ]
        for i, nm in enumerate(f8_labels):
            _log_row(nm, g67["f8_tot"][i], f8s[:, 2*i], f8s[:, 2*i+1])

        print("  --- 1C. Higher-Spin (k_e >= 2) States: j=1 Theta, j=3/2 (k_e=3), & j=1 Cycles/Pairs ---", flush=True)
        th_labels = [
            "j1-Theta |k|=8 (1,3,3) bridge", "j1-Theta |k|=10 (1,3,5)", "j1-Theta |k|=10 (2,2,4)", "j1-Theta |k|=10 (3,1,3)",
            "j1-Theta |k|=12 (2,4,4)", "j1-Theta |k|=12 (3,3,3)", "j1-Theta |k|=12 (4,2,2)", "j1-Theta |k|=12 (1,5,5)", "j1-Theta |k|=12 (3,1,5)"
        ]
        for i, nm in enumerate(th_labels):
            _log_row(nm, g67["th_tot"][i], ths[:, 2*i], ths[:, 2*i+1])
        j32_labels = [("j3/2 |k|=12 squares", 648), ("j3/2 |k|=12 3-petal Book", 2592), ("j3/2 |k|=12 Mixed (j1+j1/2)", 7776)]
        for i, (nm, cnt) in enumerate(j32_labels):
            _log_row(nm, cnt, j32s[:, 2*i], j32s[:, 2*i+1])
        j1_labels = [
            ("j1 |k|=8 squares", 648), ("j1 |k|=12 rect", 1296), ("j1 |k|=12 Lbent", 2592),
            ("j1 |k|=12 chair", 864), ("j1 |k|=12 wrap6", 108), ("j1_sq x j1/2_sq (|k|=12)", int(cm[5]))
        ]
        for i, (nm, cnt) in enumerate(j1_labels):
            _log_row(nm, cnt, j1s[:, 2*i], j1s[:, 2*i+1])

        # Category subtotals & grand sum vs #226 B_simple <= 0.04414 raw (0.026397 / lam)!
        sub_multi = p68s[:, 1] + p68s[:, 3] + p88s[:, 1] + p88s[:, 3] + t66s[:, 1]
        sub_f8    = np.sum(f8s[:, 1::2], axis=1)
        sub_th_8  = ths[:, 1]
        sub_th_1012 = np.sum(ths[:, 3::2], axis=1)
        sub_j32   = np.sum(j32s[:, 1::2], axis=1)
        sub_j1    = np.sum(j1s[:, 1::2], axis=1)
        grand_bs  = sub_multi + sub_f8 + sub_th_8 + sub_th_1012 + sub_j32 + sub_j1
        grand_nobridge = grand_bs - sub_th_8
        print(f"  >>> SUBTOTAL Multi-polygon (6x8 + 8x8 + 6x6x6 sep)   : dr_raw={mean_se(sub_multi)[0]:+.6f}({mean_se(sub_multi)[1]:.6f}) | /lam={mean_se(sub_multi/lam_lb)[0]:+.6f}", flush=True)
        print(f"  >>> SUBTOTAL Vertex-sharing Sq Psi_1 (4x4+4x6+4x8)   : dr_raw={mean_se(sub_f8)[0]:+.6f}({mean_se(sub_f8)[1]:.6f}) | /lam={mean_se(sub_f8/lam_lb)[0]:+.6f}", flush=True)
        print(f"  >>> SUBTOTAL Higher-spin j=1(|k|=8 bridge ALONE)     : dr_raw={mean_se(sub_th_8)[0]:+.6f}({mean_se(sub_th_8)[1]:.6f}) | /lam={mean_se(sub_th_8/lam_lb)[0]:+.6f}", flush=True)
        print(f"  >>> SUBTOTAL Higher-spin (j=1 |k|=10,12 + j=3/2 + j1): dr_raw={mean_se(sub_th_1012+sub_j32+sub_j1)[0]:+.6f}({mean_se(sub_th_1012+sub_j32+sub_j1)[1]:.6f}) | /lam={mean_se((sub_th_1012+sub_j32+sub_j1)/lam_lb)[0]:+.6f}", flush=True)
        print(f"  >>> GRAND TOTAL ALL REMAINING `B_simple` CLASSES     : dr_raw={mean_se(grand_bs)[0]:.6f}({mean_se(grand_bs)[1]:.6f}) | /lam={mean_se(grand_bs/lam_lb)[0]:.6f} [vs #226 <= 0.04414 raw / 0.026397 lam -> {0.04414/mean_se(grand_bs)[0]:.1f}x headroom!!]", flush=True)
        print(f"  >>> GRAND TOTAL EXCL. |k|=8 (1,3,3) j=1 BRIDGE       : dr_raw={mean_se(grand_nobridge)[0]:.6f}({mean_se(grand_nobridge)[1]:.6f}) | /lam={mean_se(grand_nobridge/lam_lb)[0]:.6f} [{0.04414/max(1e-9,mean_se(grand_nobridge)[0]):.1f}x headroom!!]", flush=True)
        print(f"  [EXP 1 done in {time.time()-t1:.1f}s]", flush=True)

        results["exp1_bsimple_heatmap"] = {
            "b": b_w, "u1": u1, "c2": c2, "c3": c3, "lam_lb": lam_lb, "D": D_ms, "T": T_ms,
            "rows": exp1_rows,
            "subtotals": {
                "multi_polygon_68_88_666": {"raw": mean_se(sub_multi), "over_lam": mean_se(sub_multi/lam_lb)},
                "vertex_sharing_sq_psi1":  {"raw": mean_se(sub_f8),    "over_lam": mean_se(sub_f8/lam_lb)},
                "j1_k8_bridge_alone":      {"raw": mean_se(sub_th_8),  "over_lam": mean_se(sub_th_8/lam_lb)},
                "higher_spin_k10_k12_all": {"raw": mean_se(sub_th_1012+sub_j32+sub_j1), "over_lam": mean_se((sub_th_1012+sub_j32+sub_j1)/lam_lb)},
                "grand_total_B_simple":    {"raw": mean_se(grand_bs),  "over_lam": mean_se(grand_bs/lam_lb), "headroom_vs_226": 0.04414/mean_se(grand_bs)[0]},
                "grand_excl_k8_bridge":    {"raw": mean_se(grand_nobridge), "over_lam": mean_se(grand_nobridge/lam_lb)},
            },
        }
        with open(OUT_JSON, "w") as f: json.dump(results, f, indent=2)

        # ==============================================================================
        # EXP 2A — UNIT-IR-CONSTRAINED `RAY_RP_EXT14` & `RP-Ext14_unitIR` ITERATED FLOW (b_0 = 4.0 & 6.0)
        # ==============================================================================
        print("\n" + "=" * 116, flush=True)
        print("EXP 2A: UNIT-IR-CONSTRAINED `RAY_RP_EXT14` & `RP-Ext14_unitIR` ITERATED RG FLOW (b_0 = 4.0 & 6.0, 8^4->4^4, SU2 vs U1 & O2)", flush=True)
        print("=" * 116, flush=True)
        t2a = time.time()
        exp2a = {}
        flow_specs = [
            ("b4_ray14",    "RAY_RP_EXT14 (b0=4)",    4.0, "ray14",    6),
            ("b4_unitir14", "RP-Ext14_unitIR (b0=4)", 4.0, "unitir14", 6),
            ("b6_ray14",    "RAY_RP_EXT14 (b0=6)",    6.0, "ray14",    8),
            ("b6_unitir14", "RP-Ext14_unitIR (b0=6)", 6.0, "unitir14", 6),
        ]
        for fkey, flabel, b0, pmode, n_steps in flow_specs:
            exp2a[fkey] = {}
            for grp, gname in [(0, "SU2"), (1, "U1"), (2, "O2")]:
                traj = []
                c_cur = np.zeros(14, dtype=np.float64); c_cur[0] = b0; c_cur[1] = b0
                for step in range(1, n_steps + 1):
                    is_w = 1 if step == 1 else 0
                    bs_ir, bt_ir = ir_stiffness_14(c_cur)
                    b_eff = 0.5 * (bs_ir + bt_ir)
                    kp_sp, kp_tm = 12.0 * b_eff, (16.0 / 3.0) * b_eff
                    eps_rw = min(1.2, 1.35 / math.sqrt(max(b_eff, 0.25)))
                    jobs = [(8, grp, is_w, c_cur.tolist(), kp_sp, kp_tm, 14, 14, 2, eps_rw, 1,
                             672000 + (0 if fkey.startswith("b4") else 5000) + (0 if pmode=="ray14" else 2500) + grp*200 + step*15 + c)
                            for c in range(12)]
                    outs = list(pool.map(worker_exp2_rg_step, jobs))
                    Gs = [x[0] for x in outs]; vs = [x[1] for x in outs]; dgs = np.array([x[2] for x in outs])
                    Gm = np.mean(Gs, axis=0); vm = np.mean(vs, axis=0)
                    c_next = project_unit_ir_rp14(Gm, vm, pmode)
                    fl_s, fl_t = positivity_floors_14(c_next)
                    bs_n, bt_n = ir_stiffness_14(c_next)
                    b_n = 0.5 * (bs_n + bt_n)
                    # Jackknife SE on b_n
                    Gsum = np.sum(Gs, axis=0); vsum = np.sum(vs, axis=0)
                    b_jk = []
                    for i in range(12):
                        cj = project_unit_ir_rp14((Gsum - Gs[i])/11.0, (vsum - vs[i])/11.0, pmode)
                        s1, t1 = ir_stiffness_14(cj); b_jk.append(0.5*(s1+t1))
                    b_se = math.sqrt(11.0/12.0 * float(np.sum((np.array(b_jk) - np.mean(b_jk))**2)))
                    oob_s = rel_oob_20(Gm, vm, np.r_[c_next, np.zeros(6)], list(range(20)))
                    rec = {
                        "step": step, "b_in": float(b_eff), "b_out": [float(b_n), float(b_se)],
                        "bs_ir": float(bs_n), "bt_ir": float(bt_n), "R_tm_long": float(c_next[7]),
                        "fl_s": float(fl_s), "fl_t": float(fl_t),
                        "time_site_rp_exact": bool(c_next[7] >= -1e-15),
                        "positivity_ok": bool(fl_s > 0.0 and fl_t > 0.0),
                        "oob20": float(oob_s), "mh_acc": float(np.mean(dgs[:, 4])),
                        "pc_sp": float(np.mean(dgs[:, 2])), "c14_out": c_next.tolist(),
                    }
                    traj.append(rec)
                    c_cur = c_next
                b_vals = [r["b_out"][0] for r in traj]
                drift_pct = 100.0 * (b_vals[-1] - b_vals[0]) / ((n_steps - 1) * max(1e-9, b_vals[0]))
                exp2a[fkey][gname] = {"steps": traj, "drift_k1_to_end_pct_per_step": float(drift_pct)}
                b_str = " -> ".join(f"{x:.3f}" for x in b_vals)
                rp_ok = all(r["time_site_rp_exact"] and r["positivity_ok"] for r in traj)
                print(f"  {flabel:23s} {gname:3s} | b_IR: [{b_str}] | drift={drift_pct:+.3f}%/step | "
                      f"OOB20(k2/end)={100*traj[1]['oob20']:.2f}%/{100*traj[-1]['oob20']:.2f}% | R_lg(k2)={traj[1]['R_tm_long']:+.4f} | RP&Pos={rp_ok}", flush=True)
        print(f"  [EXP 2A done in {time.time()-t2a:.1f}s]", flush=True)
        results["exp2a_unitir_rpext14_flows"] = exp2a
        with open(OUT_JSON, "w") as f: json.dump(results, f, indent=2)

        # ==============================================================================
        # EXP 2B-1 — DETERMINISTIC SMALL-FIELD CONVEXITY RADIUS eps_* ON 4^4 -> 2^4
        # ==============================================================================
        print("\n" + "=" * 116, flush=True)
        print("EXP 2B-1: DETERMINISTIC SMALL-FIELD CONVEXITY RADIUS eps_* ON 4^4->2^4 LEVI-CIVITA FIBER HESSIAN (RP-S_ref+ & RP-S_ref_inf)", flush=True)
        print("=" * 116, flush=True)
        t2b1 = time.time()
        eps_scan = [0.0, 0.01, 0.02, 0.04, 0.06, 0.08, 0.10, 0.14, 0.18, 0.24, 0.30]
        sf_jobs = []
        for atag in ("RP8+", "RP7"):
            for ev in eps_scan:
                sf_jobs.append((atag, "SAVVIDY",    ev, 8.0, 0, 673000))
                sf_jobs.append((atag, "NONAB_STAG", ev, 8.0, 0, 673001))
                n_rnd = 1 if ev == 0.0 else 6
                for r in range(n_rnd):
                    sf_jobs.append((atag, "RAND", ev, 8.0, 0, 673100 + int(ev*1000) + r))
                # Fine-ball perturbation around V=I (RP8+ only to keep table ultra-clean!)
                if atag == "RP8+":
                    for r in range(1 if ev == 0.0 else 4):
                        sf_jobs.append((atag, "FINE_RAND", ev, 8.0, 1, 673500 + int(ev*1000) + r))
        sf_raw = list(pool.map(worker_exp2b_smallfield_hess, sf_jobs))

        exp2b_sf = {}
        for atag in ("RP8+", "RP7"):
            exp2b_sf[atag] = {}
            print(f"  === Action: {atag} ({'RP-S_ref+' if atag=='RP8+' else 'RP-S_ref_inf'}) ===", flush=True)
            for ev in eps_scan:
                sav = [x for x in sf_raw if x[0]==atag and x[1]=="SAVVIDY" and abs(x[2]-ev)<1e-9][0]
                stg = [x for x in sf_raw if x[0]==atag and x[1]=="NONAB_STAG" and abs(x[2]-ev)<1e-9][0]
                rnd = [x for x in sf_raw if x[0]==atag and x[1]=="RAND" and abs(x[2]-ev)<1e-9]
                r_min = min(x[5][0] for x in rnd); r_med = float(np.median([x[5][0] for x in rnd]))
                worst_saddle = min(sav[5][0], stg[5][0], r_min)
                row = {
                    "eps": ev, "savvidy_lmin_b": sav[5][0], "nonab_stag_lmin_b": stg[5][0],
                    "rand_worst6_lmin_b": r_min, "rand_med6_lmin_b": r_med,
                    "worst_all_saddle_lmin_b": worst_saddle,
                    "max_grad_inf": max(sav[6], stg[6], max(x[6] for x in rnd)),
                }
                if atag == "RP8+":
                    fp = [x for x in sf_raw if x[0]==atag and x[1]=="FINE_RAND" and abs(x[2]-ev)<1e-9]
                    row["fine_ball_worst4_lmin_b"] = min(x[5][0] for x in fp)
                    row["fine_ball_med4_lmin_b"]   = float(np.median([x[5][0] for x in fp]))
                    fp_str = f" | FINE_BALL worst={row['fine_ball_worst4_lmin_b']:+.4f} (med={row['fine_ball_med4_lmin_b']:+.4f})"
                else:
                    fp_str = ""
                exp2b_sf[atag][f"eps_{ev:.2f}"] = row
                print(f"    eps={ev:4.2f} | Savvidy={sav[5][0]:+.4f} | NonAbStag={stg[5][0]:+.4f} | RandW6={r_min:+.4f} (med={r_med:+.4f}) | "
                      f"WORST_SADDLE={worst_saddle:+.4f}{fp_str}", flush=True)
        print(f"  [EXP 2B-1 done in {time.time()-t2b1:.1f}s]", flush=True)

        # ==============================================================================
        # EXP 2B-2 — LARGE-FIELD PEIERLS TAILS P(1 - tau_p(V) > eps) & b=16 AF ON `RP-S_ref+`
        # ==============================================================================
        print("\n" + "=" * 116, flush=True)
        print("EXP 2B-2: LARGE-FIELD PEIERLS TAILS P(1 - tau_p > eps) & b = 6, 8, 12, 16 AF ON `RP-S_ref+` (8^4 & 16^4)", flush=True)
        print("=" * 116, flush=True)
        t2b2 = time.time()
        eps_tail = [0.02, 0.04, 0.06, 0.08, 0.10, 0.12, 0.15, 0.18, 0.22, 0.26, 0.30, 0.36, 0.42, 0.50, 0.60]
        tail_specs = [
            (8,  6.0, 22, 26, 2),
            (8,  8.0, 22, 26, 2),
            (8, 12.0, 22, 26, 2),
            (8, 16.0, 24, 28, 2),
            (16, 6.0, 12,  8, 2),
            (16,12.0, 12,  8, 2),
        ]
        exp2b_tails = {}
        for (L, b, nth, nms, nsk) in tail_specs:
            c14_in = (b * RAY_RP_SREF_PLUS).tolist()
            kp_sp, kp_tm = 12.0 * b, (16.0 / 3.0) * b
            eps_rw = min(0.95, 1.35 / math.sqrt(b))
            n_ch = 12 if L == 8 else 6
            rec_b = {}
            for grp, gname in [(0, "SU2"), (1, "U1"), (2, "O2")]:
                # Run U(1) & O(2) at b=16 (L=8) and b=12 (L=16) for AF check; SU(2) everywhere!
                if grp != 0 and not ((L == 8 and b in (8.0, 12.0, 16.0)) or (L == 16 and b == 12.0)):
                    continue
                jobs = [(L, grp, 0, c14_in, kp_sp, kp_tm, nth, nms, nsk, eps_rw, 2,
                         675000 + L*1000 + int(b)*50 + grp*20 + c, eps_tail) for c in range(n_ch)]
                outs = list(pool.map(worker_exp2_rg_tails, jobs))
                Gs = [x[0] for x in outs]; vs = [x[1] for x in outs]; dgs = np.array([x[2] for x in outs])
                tfs = np.array([x[3] for x in outs]); tft = np.array([x[4] for x in outs])
                tcs = np.array([x[5] for x in outs]); tct = np.array([x[6] for x in outs])
                mds = np.array([x[7] for x in outs])
                summ = sd_fit_summary(Gs, vs)
                # Fit Peierls exponential slope c_P in -ln(P) / b = c_P * eps + const over P in [1e-4, 0.25]!
                def fit_peierls(p_arr):
                    pm = np.mean(p_arr, axis=0)
                    xs, ys = [], []
                    for ie, ev in enumerate(eps_tail):
                        if 5e-5 < pm[ie] < 0.25:
                            xs.append(ev); ys.append(-math.log(pm[ie]) / b)
                    if len(xs) >= 3:
                        sl, ic = np.polyfit(xs, ys, 1)
                        return float(sl), float(ic)
                    return 0.0, 0.0
                cp_fs, _ = fit_peierls(tfs); cp_ft, _ = fit_peierls(tft)
                cp_cs, _ = fit_peierls(tcs); cp_ct, _ = fit_peierls(tct)
                rec_b[gname] = {
                    "mh_acc": float(np.mean(dgs[:, 4])),
                    "b_ray_rp8": summ["b_ray_rp8"], "b_ray_rp14": summ["b_ray_rp14"],
                    "oob20_rp8": summ["oob20_rp8"], "oob20_rp14": summ["oob20_rp14"],
                    "mean_max_dev_fine": mean_se(mds[:, 0]), "mean_max_dev_crs": mean_se(mds[:, 1]),
                    "global_max_dev_fine": float(np.max(mds[:, 2])), "global_max_dev_crs": float(np.max(mds[:, 3])),
                    "peierls_slope_fine_sp": cp_fs, "peierls_slope_fine_tm": cp_ft,
                    "peierls_slope_crs_sp":  cp_cs, "peierls_slope_crs_tm":  cp_ct,
                    "tail_fine_sp": [mean_se(tfs[:, i]) for i in range(len(eps_tail))],
                    "tail_fine_tm": [mean_se(tft[:, i]) for i in range(len(eps_tail))],
                    "tail_crs_sp":  [mean_se(tcs[:, i]) for i in range(len(eps_tail))],
                    "tail_crs_tm":  [mean_se(tct[:, i]) for i in range(len(eps_tail))],
                }
                if grp == 0:
                    # Print key tail thresholds eps = 0.06, 0.12, 0.22, 0.30!
                    p_cs = [np.mean(tcs[:, i]) for i in (2, 5, 8, 10)]
                    p_ct = [np.mean(tct[:, i]) for i in (2, 5, 8, 10)]
                    print(f"  L={L:2d} b={b:4.1f} SU2 | max_dev(f/c)=({mean_se(mds[:,0])[0]:.3f}/{mean_se(mds[:,1])[0]:.3f}) | "
                          f"Peierls c_P fine(s/t)=({cp_fs:.2f},{cp_ft:.2f}) crs(s/t)=({cp_cs:.2f},{cp_ct:.2f}) | "
                          f"P_crs_sp(>.06,.12,.22,.30)=({p_cs[0]:.2e},{p_cs[1]:.2e},{p_cs[2]:.2e},{p_cs[3]:.2e})", flush=True)
            if "U1" in rec_b:
                na8  = rec_b["U1"]["b_ray_rp8"][0]  - rec_b["SU2"]["b_ray_rp8"][0]
                na8s = math.hypot(rec_b["U1"]["b_ray_rp8"][1], rec_b["SU2"]["b_ray_rp8"][1])
                na14 = rec_b["U1"]["b_ray_rp14"][0] - rec_b["SU2"]["b_ray_rp14"][0]
                na14s= math.hypot(rec_b["U1"]["b_ray_rp14"][1], rec_b["SU2"]["b_ray_rp14"][1])
                rec_b["NA_U1_minus_SU2_rp8"]  = [float(na8),  float(na8s)]
                rec_b["NA_U1_minus_SU2_rp14"] = [float(na14), float(na14s)]
                print(f"    >>> L={L:2d} b={b:4.1f} NA(U1 - SU2) on `RP-S_ref+`: rp8={na8:+.4f}({na8s:.4f}) | rp14={na14:+.4f}({na14s:.4f}) [1-loop AF: +0.2575]", flush=True)
            exp2b_tails[f"L{L}_b{int(b)}"] = rec_b
        print(f"  [EXP 2B-2 done in {time.time()-t2b2:.1f}s]", flush=True)
        results["exp2b_balaban_constants"] = {"small_field_radius": exp2b_sf, "eps_tail_grid": eps_tail, "peierls_tails_and_af": exp2b_tails}

    results["meta"]["total_elapsed_s"] = round(time.time() - t_start, 2)
    with open(OUT_JSON, "w") as f:
        json.dump(results, f, indent=2)
    print("\n" + "=" * 116, flush=True)
    print(f"WAVE 67 MECHANISM DISCOVERY LAB COMPLETE in {time.time()-t_start:.1f}s! Saved -> {OUT_JSON}", flush=True)
    print("=" * 116, flush=True)

if __name__ == "__main__":
    main()
