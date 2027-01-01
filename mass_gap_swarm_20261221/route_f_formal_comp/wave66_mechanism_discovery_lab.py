#!/usr/bin/env python3
"""
wave66_mechanism_discovery_lab.py
=================================
Wave 66 Mechanism Discovery Lab (Route F — Agent 6):
  EXP 1 — Exact 6^3 b_W = 1.020 (and b_HK = 0.928) Channel & Residual Anatomy for Omega* Closeout:
            1.1: Single-slice #208 tilted magnetic law nu: Joint 152-ch Gram
                 (B_4 + B_8 + Chair [chi & N] + #215 N_gamma) + Full #222 K_0 211-ch Gram
                 (4 Chairs + ALL 207 Octagons) + Z_p calibration check (split-half zero-bias CV!).
            1.2: Exact 2-slice open-law magnitudes (in #220 lambda units!) of remaining #221/#222
                 classes: 864 Chairs, ALL 6x6 edge-disjoint pairs (25 classes via exact complex 3D-DFT!),
                 ALL deg-4 Figure-8 orthogonal contractions (|k|=8, 10, 12), ALL j=1-rung Theta graphs
                 (|k|=8, 10, 12), ALL j=1 spin-1 simple cycles (|k|=8, 12), AND exact Qexc/D & residual!
  EXP 2 — Quantitative Proof-Input Blueprint for a RIGOROUS 1-Step Weak-Coupling `RP-S_ref_inf` RG Contraction:
            2.1: Conditional fiber Hessian (exact 4^4->2^4 gauge-orthogonal eigsh spectrum, 720 odd-site
                 gauge modes projected out!), conditional fiber tau_int(b), connected spatial correlation
                 length xi_fiber(b), & k-space/pin quadratic stiffness lambda_eff/b on 8^4->4^4 (b=2..12)
                 and 16^4->8^4 (b=6, 12) at BOTH V_eq and V_flat = I!
            2.2: Exact 20-col Haar-IBP SD OOB residual decomposition (Gaussian-matched U(1) vs pure
                 non-Abelian SU(2)-U(1)) across b = 4, 6, 8, 12 (8^4->4^4 & 16^4->8^4) comparing
                 `RP-S_ref` (7) vs `RP-S_ref+` (8, R_tm_long >= 0) vs `RP-Ext14` (14, ALL 100% exact
                 time-site RP & globally positive!), PLUS 6-step autonomous iterated b_0 = 4.0 drift test
                 (SU(2) vs U(1) & TRUE O(2))!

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

# Prevent macOS Accelerate / OpenBLAS thread oversubscription across 12 spawned workers!
for _env in ("OMP_NUM_THREADS", "OPENBLAS_NUM_THREADS", "VECLIB_MAXIMUM_THREADS", "MKL_NUM_THREADS", "NUMEXPR_NUM_THREADS"):
    os.environ[_env] = "1"

import numpy as np
from scipy.sparse.linalg import LinearOperator, eigsh

BASE_DIR = "/Users/thomasdifiore/unifiedtheory/mass_gap_swarm_20261221/route_f_formal_comp"
SO_EXP1  = os.path.join(BASE_DIR, "_wave66_omega_channels_kernel.so")
SO_EXP2  = os.path.join(BASE_DIR, "_wave66_fiber_and_rpext_kernel.so")
OUT_JSON = os.path.join(BASE_DIR, "wave66_mechanism_discovery_results.json")

# Import verified Wave 64 6^3 base geometry & Hermitian split-half CV analyzer!
sys.path.insert(0, BASE_DIR)
from wave64_mechanism_discovery_lab import (
    build_geom_6cube_wave64,
    analyze_gram_split_cv,
    su2_u1,
    mean_se,
)

# Exact Bessel I_3(b)/I_1(b) = c_2(b) for SU(2) Wilson
def su2_c2(b):
    def In(n, x):
        hx = 0.5 * x
        term = 1.0
        for i in range(1, n + 1):
            term *= hx / i
        s = term; x2 = hx * hx
        for k in range(1, 80):
            term *= x2 / (k * (k + n))
            s += term
            if term < 1e-16 * s:
                break
        return s
    return In(3, b) / In(1, b)

def hk_u1(b_hk): return math.exp(-3.0 / (2.0 * b_hk))
def hk_c2(b_hk): return math.exp(-8.0 / (2.0 * b_hk))

def _ip(a): return a.ctypes.data_as(ctypes.POINTER(ctypes.c_int))
def _dp(a): return a.ctypes.data_as(ctypes.POINTER(ctypes.c_double))
def _up(a): return a.ctypes.data_as(ctypes.POINTER(ctypes.c_uint8))

# ==================== Exact Theoretical Reference Rays (Agent 5 Wave 122 + Wave 66) ====================
# 14-term physical basis:
#   0:bs, 1:bt, 2:G1, 3:G2a, 4:G3, 5:G4, 6:G5, 7:R_tm_long (>=0!),
#   8:D_sp_in2, 9:D_sp_io, 10:D_tm_io, 11:D_tm_oo, 12:D_st_in, 13:D_st_out
RAY_RP_SREF = np.array([
    1.0, 1.0, 0.0395, -0.0614, -0.0285, -0.0582, -0.0535,
    0.0, 0.0, 0.0, 0.0, 0.0, 0.0, 0.0
], dtype=np.float64)

RAY_RP_SREF_PLUS = np.array([
    1.0, 0.859689, 0.036314, -0.041229, -0.029403, -0.042058, -0.049868,
    0.035078, 0.0, 0.0, 0.0, 0.0, 0.0, 0.0
], dtype=np.float64)

RAY_RP_EXT14 = np.array([
    1.0, 0.868323, 0.029305, -0.024327, -0.037750, -0.063335, -0.054472,
    0.032919, 0.032608, 0.010614, -0.001254, -0.007060, -0.006456, -0.009901
], dtype=np.float64)

def positivity_floors_14(c14):
    """Exact global SU(2) positivity floors (fl_s, fl_t) via triangle inequality (Theorem E120-1/E122-3)."""
    fl_s = (c14[0]
            - 8.0 * max(0.0, -c14[2]) - 4.0 * max(0.0, -c14[4]) - 4.0 * max(0.0, -c14[5])
            - 8.0 * max(0.0, -c14[8]) - 16.0 * max(0.0, -c14[9])
            - 16.0 * max(0.0, -c14[12]) - 8.0 * max(0.0, -c14[13]))
    fl_t = (c14[1]
            - 4.0 * max(0.0, -c14[3]) - 8.0 * max(0.0, -c14[6])
            - 16.0 * max(0.0, -c14[10]) - 8.0 * max(0.0, -c14[11]))
    return float(fl_s), float(fl_t)

def ir_stiffness_14(c14):
    """Exact long-wavelength IR stiffness (bs_eff, bt_eff) of c14: bt_eff = bt + 4 * R_tm_long."""
    return float(c14[0]), float(c14[1] + 4.0 * c14[7])

def clamp_rp14(c14, mode):
    """Enforce exact time-site RP (c14[7] >= 0) & strict global positivity floors >= 0.08*b."""
    c = np.array(c14, dtype=np.float64).copy()
    if mode == "rp7":
        c[7:] = 0.0
    elif mode == "rp8":
        c[8:] = 0.0
        if c[7] < 0.0:
            # Absorb negative R_tm_long into bt preserving IR stiffness bt + 4*c7!
            c[1] += 4.0 * c[7]
            c[7] = 0.0
    else:
        if c[7] < 0.0:
            c[1] += 4.0 * c[7]
            c[7] = 0.0
    # Ensure strict global positivity floors (if needed, gently scale negative D-terms toward 0)
    b_scale = max(0.05, 0.5 * (c[0] + c[1] + 4.0 * c[7]))
    fl_s, fl_t = positivity_floors_14(c)
    if fl_s < 0.08 * b_scale and c[0] > 0.1 * b_scale:
        neg_s = c[0] - fl_s
        if neg_s > 1e-12:
            fac = (c[0] - 0.08 * b_scale) / neg_s
            for idx in (2, 4, 5, 8, 9, 12, 13):
                if c[idx] < 0.0:
                    c[idx] *= fac
    fl_s, fl_t = positivity_floors_14(c)
    if fl_t < 0.08 * b_scale and c[1] > 0.1 * b_scale:
        neg_t = c[1] - fl_t
        if neg_t > 1e-12:
            fac = (c[1] - 0.08 * b_scale) / neg_t
            for idx in (3, 6, 10, 11):
                if c[idx] < 0.0:
                    c[idx] *= fac
    return c

# ==================== EXP 1 EXACT 6^3 GEOMETRY BUILDER ====================
_GEOM66_CACHE = None

def _step3(p, d, s, L=6):
    q = list(p); q[d] = (q[d] + s) % L; return tuple(q)

def _uedge3(p, d, s, L=6):
    return (p, d) if s > 0 else (_step3(p, d, -1, L), d)

def _touching_plaqs_3d(edge_set, L=6):
    """Exact list of plaquette offsets (dx, dy, dz, pl) sharing at least 1 undirected link with edge_set."""
    plaqs = set()
    for (p, d) in edge_set:
        x, y, z = p
        for o in range(3):
            if o == d: continue
            lo, hi = (d, o) if d < o else (o, d)
            pl = 0 if (lo, hi) == (0, 1) else (1 if (lo, hi) == (0, 2) else 2)
            plaqs.add((x, y, z, pl))
            pm = _step3(p, o, -1, L)
            plaqs.add((pm[0], pm[1], pm[2], pl))
    res = []
    for (x, y, z, pl) in sorted(plaqs):
        # Wrap to [-3, 2] for clarity (kernel uses mod L anyway)
        res.append((x, y, z, pl))
    return res

def _steps_to_edges(steps, L=6):
    pos = (0, 0, 0); es = set()
    for st in steps:
        d, rev = st >> 1, st & 1
        s = -1 if rev else +1
        es.add(_uedge3(pos, d, s, L))
        pos = _step3(pos, d, s, L)
    return es

def _oh_apply_pt(p, perm, sgns, L=6):
    return tuple((sgns[i] * p[perm[i]]) % L for i in range(3))

def _oh_apply_edges(es, perm, sgns, L=6):
    out = set()
    for (p, d) in es:
        p1 = _oh_apply_pt(p, perm, sgns, L)
        p2 = _oh_apply_pt(_step3(p, d, 1, L), perm, sgns, L)
        # Find axis where p1 and p2 differ
        for nd in range(3):
            if p1[nd] != p2[nd]:
                if (p1[nd] + 1) % L == p2[nd]: out.add((p1, nd))
                else: out.add((p2, nd))
                break
    return frozenset(out)

OH_OPS = [(perm, sgns) for perm in permutations((0, 1, 2)) for sgns in product((1, -1), repeat=3)]

def _edges_to_cycle_steps(es, start=(0, 0, 0), L=6):
    adj = {}
    for (p, d) in es:
        q = _step3(p, d, 1, L)
        adj.setdefault(p, []).append((q, 2 * d))
        adj.setdefault(q, []).append((p, 2 * d + 1))
    cur = start; prev = None; steps = []
    for _ in range(len(es)):
        for nxt, st in sorted(adj[cur]):
            if nxt != prev:
                steps.append(st); prev = cur; cur = nxt; break
    assert cur == start and len(steps) == len(es)
    return steps

def build_geom_wave66():
    global _GEOM66_CACHE
    if _GEOM66_CACHE is not None:
        return _GEOM66_CACHE
    L = 6; V = 216
    g64 = build_geom_6cube_wave64()

    # 1. ALL 207 simple contractible length-8 polygon classes on 6^3 (44,712 total!)
    seen8 = set()
    all8_steps_l = []; all8_tcnt_l = []; all8_tpl_l = []
    def dfs8(pos, disp, used_v, edges, steps):
        rem = 8 - len(steps)
        if abs(disp[0]) + abs(disp[1]) + abs(disp[2]) > rem: return
        if rem == 0:
            if pos == (0, 0, 0) and disp == (0, 0, 0):
                # Exact torus-translation-canonical representative: min over shifting EVERY vertex v in used_v to (0,0,0)!
                best_sh = None
                for v0 in used_v:
                    sh = frozenset((((p[0]-v0[0])%L, (p[1]-v0[1])%L, (p[2]-v0[2])%L), d) for (p, d) in edges)
                    sk = tuple(sorted(sh))
                    if best_sh is None or sk < best_sh[0]:
                        best_sh = (sk, sh)
                sh_edges = best_sh[1]
                if sh_edges not in seen8:
                    seen8.add(sh_edges)
                    st = _edges_to_cycle_steps(sh_edges, (0, 0, 0), L)
                    tp = _touching_plaqs_3d(sh_edges, L)
                    assert len(tp) <= 32
                    all8_steps_l.append(st)
                    all8_tcnt_l.append(len(tp))
                    pad = tp + [(0, 0, 0, 0)] * (32 - len(tp))
                    all8_tpl_l.append(pad)
            return
        for d in range(3):
            for s in (1, -1):
                if steps and (steps[-1] >> 1) == d and ((steps[-1] & 1) == (0 if s == -1 else 1)):
                    continue
                np_ = _step3(pos, d, s, L)
                nd = (disp[0]+(s if d==0 else 0), disp[1]+(s if d==1 else 0), disp[2]+(s if d==2 else 0))
                if len(steps) < 7 and np_ in used_v: continue
                if len(steps) == 7 and np_ != (0, 0, 0): continue
                e = _uedge3(pos, d, s, L)
                if e in edges: continue
                dfs8(np_, nd, used_v | {np_}, edges | {e}, steps + [2*d + (0 if s > 0 else 1)])
    dfs8((0, 0, 0), (0, 0, 0), {(0, 0, 0)}, set(), [])
    assert len(all8_steps_l) == 207, f"Expected 207 octagon classes, got {len(all8_steps_l)}"

    # 2. Exact 25x25x216 edge-disjointness mask for ALL 25 length-6 classes:
    #    0..17: poly18 (6 rect + 12 Lbent), 18..21: ch4 (4 chairs), 22..24: 3 wrap6
    edges25 = []
    for ch in range(18):
        edges25.append(_steps_to_edges(g64["poly18_steps"][ch*6:(ch+1)*6], L))
    for ch in range(4):
        edges25.append(_steps_to_edges(g64["ch4_steps"][ch*6:(ch+1)*6], L))
    for d in range(3):
        edges25.append(_steps_to_edges([2*d]*6, L))
    mask25 = np.zeros((25, 25, V), dtype=np.uint8)
    pair6_counts = [0]*6
    for a0 in range(25):
        ea = edges25[a0]
        for b0 in range(a0, 25):
            eb = edges25[b0]
            cnt_sh = 0
            for dx in range(L):
                for dy in range(L):
                    for dz in range(L):
                        eb_sh = {(((p[0]+dx)%L, (p[1]+dy)%L, (p[2]+dz)%L), d) for (p, d) in eb}
                        if ea.isdisjoint(eb_sh):
                            mask25[a0, b0, (dx*L + dy)*L + dz] = 1
                            cnt_sh += 1
            fac = 0.5 if a0 == b0 else 1.0
            if a0 >= 22: fac /= 6.0
            if b0 >= 22: fac /= 6.0
            ga = 0 if a0 < 18 else (1 if a0 < 22 else 2)
            gb = 0 if b0 < 18 else (1 if b0 < 22 else 2)
            cat = 0 if (ga==0 and gb==0) else (1 if (ga==0 and gb==1) else (2 if (ga==0 and gb==2) else (3 if (ga==1 and gb==1) else (4 if (ga==1 and gb==2) else 5))))
            pair6_counts[cat] += int(round(cnt_sh * V * fac))

    # 3. Exact deg-4 Figure-8 O_h-orbit representatives across |k| = 8, 10, 12!
    #    Tags: 0=sq^sq (|k|=8), 1=sq^rect (10), 2=sq^Lbent (10), 3=sq^chair (10),
    #          4=(rect/Lbent)^(rect/Lbent) (12), 5=(rect/Lbent)^chair (12), 6=chair^chair (12)
    def enum_rooted(n):
        res = set()
        def dfs(pos, disp, used_v, edges, path):
            rem = n - len(path)
            if abs(disp[0]) + abs(disp[1]) + abs(disp[2]) > rem: return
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
        vs = verts_of(es)
        dcounts = [0, 0, 0]
        for (_, d) in es: dcounts[d] += 1
        dcounts.sort()
        if dcounts == [0, 2, 4]: return 0 # rect
        chords = sum(1 for v in vs for d in range(3) if _step3(v, d, 1, L) in vs and (v, d) not in es)
        return 1 if chords == 1 else 2 # 1=Lbent, 2=chair

    c4_r = [(es, verts_of(es)) for es in enum_rooted(4)]
    c6_r = [[], [], []]
    for es in enum_rooted(6): c6_r[cls6(es)].append((es, verts_of(es)))
    c6_rl = c6_r[0] + c6_r[1]

    f8_tag_l=[]; f8_mult_l=[]; f8_lenA_l=[]; f8_stA_l=[]; f8_lenB_l=[]; f8_stB_l=[]; f8_tcnt_l=[]; f8_tpl_l=[]
    f8_tot_counts = [0]*7
    f8_specs = [
        (0, c4_r,   c4_r,   True),
        (1, c4_r,   c6_r[0],False),
        (2, c4_r,   c6_r[1],False),
        (3, c4_r,   c6_r[2],False),
        (4, c6_rl,  c6_rl,  True),
        (5, c6_rl,  c6_r[2],False),
        (6, c6_r[2],c6_r[2],True),
    ]
    for tag, listA, listB, same in f8_specs:
        # Collect ALL unordered 1-shared-vertex edge-disjoint pairs rooted at (0,0,0) and compress via exact O_h orbits!
        orbits = {}
        for i, (eA, vA) in enumerate(listA):
            j0 = i + 1 if same else 0
            for j in range(j0, len(listB)):
                eB, vB = listB[j]
                if not eA.isdisjoint(eB): continue
                if len(vA & vB) != 1: continue
                # Canonical O_h key of unordered pair {eA, eB}
                best = None
                for perm, sgns in OH_OPS:
                    a2 = _oh_apply_edges(eA, perm, sgns, L)
                    b2 = _oh_apply_edges(eB, perm, sgns, L)
                    k = (tuple(sorted(a2)), tuple(sorted(b2)))
                    if same and k[1] < k[0]: k = (k[1], k[0])
                    if best is None or k < best: best = k
                if best not in orbits:
                    orbits[best] = [0, eA, eB]
                orbits[best][0] += 1
                f8_tot_counts[tag] += V
        for _, (cnt, eA, eB) in orbits.items():
            sA = _edges_to_cycle_steps(eA, (0, 0, 0), L)
            sB = _edges_to_cycle_steps(eB, (0, 0, 0), L)
            tp = _touching_plaqs_3d(eA | eB, L)
            assert len(tp) <= 56, f"f8 touching plaqs {len(tp)} > 56!"
            f8_tag_l.append(tag); f8_mult_l.append(float(cnt))
            f8_lenA_l.append(len(sA)); f8_stA_l.append(sA + [0]*(6 - len(sA)))
            f8_lenB_l.append(len(sB)); f8_stB_l.append(sB + [0]*(6 - len(sB)))
            f8_tcnt_l.append(len(tp)); f8_tpl_l.append(tp + [(0,0,0,0)]*(56 - len(tp)))

    assert f8_tot_counts[0] == 6480, f"Expected 6480 sq^sq Fig-8, got {f8_tot_counts[0]}"

    # 4. Exact j=1-rung Theta graphs O_h-orbit representatives across |k| = 8, 10, 12!
    by_lv = {}
    def dfs_p(pos, disp, used_v, edges, steps):
        l = len(steps)
        if l >= 1:
            by_lv.setdefault((l, disp), []).append((frozenset(used_v - {(0,0,0), pos}), frozenset(edges), list(steps)))
        if l == 5: return
        for d in range(3):
            for s in (1, -1):
                if steps and (steps[-1] >> 1) == d and ((steps[-1] & 1) == (0 if s == -1 else 1)): continue
                np_ = _step3(pos, d, s, L)
                if np_ in used_v: continue
                nd = (disp[0]+(s if d==0 else 0), disp[1]+(s if d==1 else 0), disp[2]+(s if d==2 else 0))
                dfs_p(np_, nd, used_v | {np_}, edges | {_uedge3(pos, d, s, L)}, steps + [2*d + (0 if s>0 else 1)])
    dfs_p((0,0,0), (0,0,0), {(0,0,0)}, set(), [])

    th_specs = [
        (0, 1, 3, 3), # |k|=8
        (1, 1, 3, 5), # |k|=10
        (2, 2, 2, 4), # |k|=10
        (3, 3, 1, 3), # |k|=10
        (4, 2, 4, 4), # |k|=12
        (5, 3, 3, 3), # |k|=12
        (6, 4, 2, 2), # |k|=12
        (7, 1, 5, 5), # |k|=12
        (8, 3, 1, 5), # |k|=12
    ]
    th_tag_l=[]; th_mult_l=[]; th_lr_l=[]; th_str_l=[]; th_l1_l=[]; th_st1_l=[]; th_l2_l=[]; th_st2_l=[]; th_tcnt_l=[]; th_tpl_l=[]
    th_tot_counts = [0]*9
    for tag, lr, l1, l2 in th_specs:
        orbits = {}
        for (ll, disp), plist in by_lv.items():
            if ll != lr: continue
            p1s = by_lv.get((l1, disp), [])
            p2s = by_lv.get((l2, disp), [])
            for ivR, eR, stR in plist:
                for i1, (iv1, e1, st1) in enumerate(p1s):
                    if not ivR.isdisjoint(iv1) or not eR.isdisjoint(e1): continue
                    j0 = i1 + 1 if l1 == l2 else 0
                    for j2 in range(j0, len(p2s)):
                        iv2, e2, st2 = p2s[j2]
                        if not ivR.isdisjoint(iv2) or not eR.isdisjoint(e2): continue
                        if not iv1.isdisjoint(iv2) or not e1.isdisjoint(e2): continue
                        # Canonical O_h key: (eR, unordered {e1, e2})
                        best = None
                        for perm, sgns in OH_OPS:
                            r2 = tuple(sorted(_oh_apply_edges(eR, perm, sgns, L)))
                            a2 = tuple(sorted(_oh_apply_edges(e1, perm, sgns, L)))
                            b2 = tuple(sorted(_oh_apply_edges(e2, perm, sgns, L)))
                            if b2 < a2: a2, b2 = b2, a2
                            k = (r2, a2, b2)
                            if best is None or k < best: best = k
                        if best not in orbits:
                            orbits[best] = [0, stR, st1, st2, eR | e1 | e2]
                        orbits[best][0] += 1
                        th_tot_counts[tag] += V // 2 # 2 endpoints u, v!
        for _, (cnt, stR, st1, st2, eall) in orbits.items():
            tp = _touching_plaqs_3d(eall, L)
            assert len(tp) <= 56, f"th touching plaqs {len(tp)} > 56!"
            th_tag_l.append(tag); th_mult_l.append(0.5 * float(cnt)) # 0.5 for 2 endpoints (u,v)!
            th_lr_l.append(lr); th_str_l.append(stR + [0]*(4 - lr))
            th_l1_l.append(l1); th_st1_l.append(st1 + [0]*(6 - l1))
            th_l2_l.append(l2); th_st2_l.append(st2 + [0]*(6 - l2))
            th_tcnt_l.append(len(tp)); th_tpl_l.append(tp + [(0,0,0,0)]*(56 - len(tp)))

    assert th_tot_counts[0] == 3888, f"Expected 3888 |k|=8 Theta, got {th_tot_counts[0]}"

    _GEOM66_CACHE = {
        "g64": g64,
        "all8_steps": np.ascontiguousarray(all8_steps_l, dtype=np.int32),
        "all8_tcnt":  np.ascontiguousarray(all8_tcnt_l,  dtype=np.int32),
        "all8_tpl":   np.ascontiguousarray(all8_tpl_l,   dtype=np.int32),
        "mask25":     np.ascontiguousarray(mask25,       dtype=np.uint8),
        "pair6_counts": pair6_counts,
        "n_f8": len(f8_tag_l),
        "f8_tag":  np.ascontiguousarray(f8_tag_l,  dtype=np.int32),
        "f8_mult": np.ascontiguousarray(f8_mult_l, dtype=np.float64),
        "f8_lenA": np.ascontiguousarray(f8_lenA_l, dtype=np.int32),
        "f8_stA":  np.ascontiguousarray(f8_stA_l,  dtype=np.int32),
        "f8_lenB": np.ascontiguousarray(f8_lenB_l, dtype=np.int32),
        "f8_stB":  np.ascontiguousarray(f8_stB_l,  dtype=np.int32),
        "f8_tcnt": np.ascontiguousarray(f8_tcnt_l, dtype=np.int32),
        "f8_tpl":  np.ascontiguousarray(f8_tpl_l,  dtype=np.int32),
        "f8_tot_counts": f8_tot_counts,
        "n_th": len(th_tag_l),
        "th_tag":  np.ascontiguousarray(th_tag_l,  dtype=np.int32),
        "th_mult": np.ascontiguousarray(th_mult_l, dtype=np.float64),
        "th_lr":   np.ascontiguousarray(th_lr_l,   dtype=np.int32),
        "th_str":  np.ascontiguousarray(th_str_l,  dtype=np.int32),
        "th_l1":   np.ascontiguousarray(th_l1_l,   dtype=np.int32),
        "th_st1":  np.ascontiguousarray(th_st1_l,  dtype=np.int32),
        "th_l2":   np.ascontiguousarray(th_l2_l,   dtype=np.int32),
        "th_st2":  np.ascontiguousarray(th_st2_l,  dtype=np.int32),
        "th_tcnt": np.ascontiguousarray(th_tcnt_l, dtype=np.int32),
        "th_tpl":  np.ascontiguousarray(th_tpl_l,  dtype=np.int32),
        "th_tot_counts": th_tot_counts,
    }
    return _GEOM66_CACHE

# ==================== CTYPES LOADERS ====================
_LIB1 = None
_LIB2 = None

def _get_lib1():
    global _LIB1
    if _LIB1 is None:
        lib = ctypes.CDLL(SO_EXP1)
        lib.test_wave66_exp1_states.argtypes = [ctypes.c_uint64, ctypes.POINTER(ctypes.c_double)]
        lib.run_wave66_exp1_mag_nu_joint_chain.argtypes = [
            ctypes.c_int, ctypes.c_double, ctypes.c_int, ctypes.c_double,
            ctypes.c_int, ctypes.c_int, ctypes.c_int, ctypes.c_uint64,
            ctypes.POINTER(ctypes.c_int), ctypes.POINTER(ctypes.c_int), ctypes.POINTER(ctypes.c_int),
            ctypes.POINTER(ctypes.c_int), ctypes.POINTER(ctypes.c_int),
            ctypes.POINTER(ctypes.c_int), ctypes.POINTER(ctypes.c_int), ctypes.POINTER(ctypes.c_int), ctypes.POINTER(ctypes.c_int),
            ctypes.POINTER(ctypes.c_int), ctypes.POINTER(ctypes.c_int), ctypes.POINTER(ctypes.c_int),
            ctypes.POINTER(ctypes.c_int), ctypes.POINTER(ctypes.c_int), ctypes.POINTER(ctypes.c_int),
            ctypes.POINTER(ctypes.c_int), ctypes.POINTER(ctypes.c_int), ctypes.POINTER(ctypes.c_int),
            ctypes.POINTER(ctypes.c_double), ctypes.POINTER(ctypes.c_double),
            ctypes.POINTER(ctypes.c_double), ctypes.POINTER(ctypes.c_double),
            ctypes.POINTER(ctypes.c_double), ctypes.POINTER(ctypes.c_double),
            ctypes.POINTER(ctypes.c_double),
        ]
        lib.run_wave66_exp1_remaining_classes_chain.argtypes = [
            ctypes.c_int, ctypes.c_double, ctypes.c_int, ctypes.c_double, ctypes.c_double,
            ctypes.c_int, ctypes.c_int, ctypes.c_int, ctypes.c_uint64,
            ctypes.POINTER(ctypes.c_int), ctypes.POINTER(ctypes.c_int), ctypes.POINTER(ctypes.c_int),
            ctypes.POINTER(ctypes.c_int), ctypes.POINTER(ctypes.c_int),
            ctypes.POINTER(ctypes.c_int), ctypes.POINTER(ctypes.c_int), ctypes.POINTER(ctypes.c_int), ctypes.POINTER(ctypes.c_int),
            ctypes.POINTER(ctypes.c_int), ctypes.POINTER(ctypes.c_int), ctypes.POINTER(ctypes.c_int),
            ctypes.POINTER(ctypes.c_int), ctypes.POINTER(ctypes.c_int), ctypes.POINTER(ctypes.c_int),
            ctypes.POINTER(ctypes.c_uint8),
            ctypes.c_int, ctypes.POINTER(ctypes.c_int), ctypes.POINTER(ctypes.c_double),
            ctypes.POINTER(ctypes.c_int), ctypes.POINTER(ctypes.c_int),
            ctypes.POINTER(ctypes.c_int), ctypes.POINTER(ctypes.c_int),
            ctypes.POINTER(ctypes.c_int), ctypes.POINTER(ctypes.c_int),
            ctypes.c_int, ctypes.POINTER(ctypes.c_int), ctypes.POINTER(ctypes.c_double),
            ctypes.POINTER(ctypes.c_int), ctypes.POINTER(ctypes.c_int),
            ctypes.POINTER(ctypes.c_int), ctypes.POINTER(ctypes.c_int),
            ctypes.POINTER(ctypes.c_int), ctypes.POINTER(ctypes.c_int),
            ctypes.POINTER(ctypes.c_int), ctypes.POINTER(ctypes.c_int),
            ctypes.POINTER(ctypes.c_double), ctypes.POINTER(ctypes.c_double),
            ctypes.POINTER(ctypes.c_double), ctypes.POINTER(ctypes.c_double), ctypes.POINTER(ctypes.c_double),
        ]
        _LIB1 = lib
    return _LIB1

def _get_lib2():
    global _LIB2
    if _LIB2 is None:
        lib = ctypes.CDLL(SO_EXP2)
        lib.test_wave66_exp2_all.argtypes = [ctypes.POINTER(ctypes.c_double), ctypes.c_uint64, ctypes.POINTER(ctypes.c_double)]
        lib.eval_wave66_fiber_grad_once.argtypes = [
            ctypes.c_int, ctypes.POINTER(ctypes.c_double), ctypes.c_double, ctypes.c_double,
            ctypes.POINTER(ctypes.c_double), ctypes.POINTER(ctypes.c_double), ctypes.POINTER(ctypes.c_double),
        ]
        lib.eval_wave66_fiber_hess_matvec_g0.argtypes = [
            ctypes.c_int, ctypes.POINTER(ctypes.c_double), ctypes.c_double, ctypes.c_double,
            ctypes.POINTER(ctypes.c_double), ctypes.POINTER(ctypes.c_double), ctypes.POINTER(ctypes.c_double),
            ctypes.POINTER(ctypes.c_double), ctypes.POINTER(ctypes.c_double),
        ]
        lib.eval_wave66_fiber_hess_matvec.argtypes = [
            ctypes.c_int, ctypes.POINTER(ctypes.c_double), ctypes.c_double, ctypes.c_double,
            ctypes.POINTER(ctypes.c_double), ctypes.POINTER(ctypes.c_double),
            ctypes.POINTER(ctypes.c_double), ctypes.POINTER(ctypes.c_double),
        ]
        lib.gen_wave66_fiber_sample.argtypes = [
            ctypes.c_int, ctypes.POINTER(ctypes.c_double), ctypes.c_double, ctypes.c_double,
            ctypes.c_int, ctypes.c_double, ctypes.c_uint64,
            ctypes.POINTER(ctypes.c_double), ctypes.POINTER(ctypes.c_double),
        ]
        lib.run_wave66_rp_fiber_chain.argtypes = [
            ctypes.c_int, ctypes.c_int, ctypes.POINTER(ctypes.c_double), ctypes.c_double, ctypes.c_double,
            ctypes.c_int, ctypes.c_int, ctypes.c_int, ctypes.c_int,
            ctypes.c_double, ctypes.c_double, ctypes.c_uint64,
            ctypes.POINTER(ctypes.c_double), ctypes.POINTER(ctypes.c_double), ctypes.POINTER(ctypes.c_double),
        ]
        lib.run_wave66_rp14_rg_step.argtypes = [
            ctypes.c_int, ctypes.c_int, ctypes.c_int, ctypes.POINTER(ctypes.c_double),
            ctypes.c_double, ctypes.c_double,
            ctypes.c_int, ctypes.c_int, ctypes.c_int, ctypes.c_double, ctypes.c_int, ctypes.c_uint64,
            ctypes.POINTER(ctypes.c_double), ctypes.POINTER(ctypes.c_double), ctypes.POINTER(ctypes.c_double),
        ]
        _LIB2 = lib
    return _LIB2

# ==================== MULTIPROCESSING WORKERS ====================
def worker_exp1_mag_nu(args):
    b, is_hk, u1, n_therm, n_meas, n_skip, seed = args
    g = build_geom_wave66(); g64 = g["g64"]; lib = _get_lib1()
    V = 216
    G152_re = np.zeros((V, 152, 152), dtype=np.float64); G152_im = np.zeros_like(G152_re)
    GK_re   = np.zeros((V, 211, 211), dtype=np.float64); GK_im   = np.zeros_like(GK_re)
    GZ_re   = np.zeros((V, 3, 3),     dtype=np.float64); GZ_im   = np.zeros_like(GZ_re)
    diag    = np.zeros(4, dtype=np.float64)
    lib.run_wave66_exp1_mag_nu_joint_chain(
        6, b, is_hk, u1, n_therm, n_meas, n_skip, seed,
        _ip(g64["poly18_steps"]), _ip(g64["poly18_p1"]), _ip(g64["poly18_p2"]),
        _ip(g64["poly18_tcnt"]), _ip(g64["poly18_tpl"]),
        _ip(g64["ch4_steps"]), _ip(g64["ch4_f"]), _ip(g64["ch4_tcnt"]), _ip(g64["ch4_tpl"]),
        _ip(g64["e2_steps"]), _ip(g64["e2_p"]), _ip(g64["e2_q"]), _ip(g64["e2_d"]),
        _ip(g64["e2_tcnt"]), _ip(g64["e2_tpl"]),
        _ip(g["all8_steps"]), _ip(g["all8_tcnt"]), _ip(g["all8_tpl"]),
        _dp(G152_re), _dp(G152_im), _dp(GK_re), _dp(GK_im), _dp(GZ_re), _dp(GZ_im), _dp(diag)
    )
    return G152_re + 1j*G152_im, GK_re + 1j*GK_im, GZ_re + 1j*GZ_im, float(diag[0])

def worker_exp1_remaining(args):
    b, is_hk, u1, c2, n_therm, n_meas, n_skip, seed = args
    g = build_geom_wave66(); g64 = g["g64"]; lib = _get_lib1()
    out_glob   = np.zeros(16, dtype=np.float64)
    out_pairs6 = np.zeros(12, dtype=np.float64)
    out_f8     = np.zeros(14, dtype=np.float64)
    out_th     = np.zeros(18, dtype=np.float64)
    out_j1     = np.zeros(10, dtype=np.float64)
    lib.run_wave66_exp1_remaining_classes_chain(
        6, b, is_hk, u1, c2, n_therm, n_meas, n_skip, seed,
        _ip(g64["poly18_steps"]), _ip(g64["poly18_p1"]), _ip(g64["poly18_p2"]),
        _ip(g64["poly18_tcnt"]), _ip(g64["poly18_tpl"]),
        _ip(g64["ch4_steps"]), _ip(g64["ch4_f"]), _ip(g64["ch4_tcnt"]), _ip(g64["ch4_tpl"]),
        _ip(g64["e2_steps"]), _ip(g64["e2_p"]), _ip(g64["e2_q"]), _ip(g64["e2_d"]),
        _ip(g64["e2_tcnt"]), _ip(g64["e2_tpl"]),
        _up(g["mask25"]),
        g["n_f8"], _ip(g["f8_tag"]), _dp(g["f8_mult"]), _ip(g["f8_lenA"]), _ip(g["f8_stA"]),
        _ip(g["f8_lenB"]), _ip(g["f8_stB"]), _ip(g["f8_tcnt"]), _ip(g["f8_tpl"]),
        g["n_th"], _ip(g["th_tag"]), _dp(g["th_mult"]), _ip(g["th_lr"]), _ip(g["th_str"]),
        _ip(g["th_l1"]), _ip(g["th_st1"]), _ip(g["th_l2"]), _ip(g["th_st2"]),
        _ip(g["th_tcnt"]), _ip(g["th_tpl"]),
        _dp(out_glob), _dp(out_pairs6), _dp(out_f8), _dp(out_th), _dp(out_j1)
    )
    return out_glob, out_pairs6, out_f8, out_th, out_j1

# Exact 4^4 -> 2^4 odd-site fine gauge orbit orthonormal basis Q_odd (3072 x 720) at ANY U!
def build_odd_gauge_orbit_44(U_arr):
    """For fine 4^4 SU(2) config U_arr (1024, 4), builds exact 3072 x 720 orthonormal matrix Q_odd
    spanning infinitesimal gauge variations U_{x,mu} -> exp(eps_x) U_{x,mu} exp(-eps_{x+mu})
    for all 240 non-even sites x (fixing g(x_even) = I so S_pin(U, V) is strictly invariant!).
    Left Lie tangent at edge e=(x,mu): dU_e * U_e^{-1} = eps_x - Ad(U_e)(eps_{x+mu})!"""
    L = 4; N = 256; E = 1024; dim = 3072
    def site(t, x, y, z): return ((t*4 + x)*4 + y)*4 + z
    def ad_mat(q):
        w, x, y, z = q
        # Rotation matrix R(q) for q v q^{-1} on pure imaginary quaternion v=(0,v1,v2,v3)
        return np.array([
            [1 - 2*(y*y + z*z), 2*(x*y - w*z),     2*(x*z + w*y)],
            [2*(x*y + w*z),     1 - 2*(x*x + z*z), 2*(y*z - w*x)],
            [2*(x*z - w*y),     2*(y*z + w*x),     1 - 2*(x*x + y*y)],
        ], dtype=np.float64)

    odd_sites = []
    for t in range(4):
        for x in range(4):
            for y in range(4):
                for z in range(4):
                    if not (t % 2 == 0 and x % 2 == 0 and y % 2 == 0 and z % 2 == 0):
                        odd_sites.append((t, x, y, z, site(t, x, y, z)))
    assert len(odd_sites) == 240
    G = np.zeros((dim, 720), dtype=np.float64)
    for idx, (t, x, y, z, s) in enumerate(odd_sites):
        c0 = 3 * idx
        # Outgoing links (s, mu): +I_3
        for mu in range(4):
            e = 4*s + mu
            G[3*e:3*e+3, c0:c0+3] += np.eye(3)
        # Incoming links (s - e_mu, mu): -Ad(U_{s - e_mu, mu})
        coords = [t, x, y, z]
        for mu in range(4):
            cm = list(coords); cm[mu] = (cm[mu] - 1) % 4
            sm = site(*cm); em = 4*sm + mu
            G[3*em:3*em+3, c0:c0+3] -= ad_mat(U_arr[em])
    Q, _ = np.linalg.qr(G, mode="reduced")
    return Q # (3072, 720)

def worker_exp2_hess44(args):
    b, v_mode, seed = args
    lib = _get_lib2()
    c14 = np.ascontiguousarray(b * RAY_RP_SREF, dtype=np.float64)
    kp_sp, kp_tm = 12.0 * b, (16.0 / 3.0) * b
    U_arr = np.zeros((1024, 4), dtype=np.float64); U_arr[:, 0] = 1.0
    V_arr = np.zeros((64, 4),   dtype=np.float64); V_arr[:, 0] = 1.0
    if v_mode == 0:
        eps_eq = min(0.9, 1.35 / math.sqrt(max(b, 0.5)))
        lib.gen_wave66_fiber_sample(4, _dp(c14), kp_sp, kp_tm, 45, eps_eq, seed, _dp(U_arr), _dp(V_arr))
    Q_odd = build_odd_gauge_orbit_44(U_arr)
    dim = 3072
    g0_buf = np.zeros(dim, dtype=np.float64)
    lib.eval_wave66_fiber_grad_once(4, _dp(c14), kp_sp, kp_tm, _dp(U_arr), _dp(V_arr), _dp(g0_buf))
    w_buf = np.zeros(dim, dtype=np.float64)
    # Symmetrized horizontal Levi-Civita Hessian P_perp * H_LC * P_perp + shift * Q_odd Q_odd^T
    shift = 30.0 * b
    def mv(v):
        vp = np.ascontiguousarray(v - Q_odd @ (Q_odd.T @ v), dtype=np.float64)
        lib.eval_wave66_fiber_hess_matvec_g0(4, _dp(c14), kp_sp, kp_tm, _dp(U_arr), _dp(V_arr), _dp(g0_buf), _dp(vp), _dp(w_buf))
        wp = w_buf - Q_odd @ (Q_odd.T @ w_buf)
        return wp + shift * (Q_odd @ (Q_odd.T @ v))
    op = LinearOperator((dim, dim), matvec=mv, dtype=np.float64)
    # Bottom 3 horizontal eigenvalues (converges in ~55-180 matvecs = 0.5-1.6s!)
    evals, _ = eigsh(op, k=3, which="SA", tol=1e-3, maxiter=300)
    evals = np.sort(evals)
    gauge_err = 0.0
    if v_mode == 1:
        rng = np.random.default_rng(seed)
        gvec = Q_odd @ rng.normal(size=720)
        gvec /= np.linalg.norm(gvec)
        gvec = np.ascontiguousarray(gvec, dtype=np.float64)
        lib.eval_wave66_fiber_hess_matvec_g0(4, _dp(c14), kp_sp, kp_tm, _dp(U_arr), _dp(V_arr), _dp(g0_buf), _dp(gvec), _dp(w_buf))
        gauge_err = float(np.linalg.norm(w_buf) / b)
    return float(b), int(v_mode), (evals / b).tolist(), gauge_err

def worker_exp2_fiber(args):
    L, b, v_mode, n_eq, n_ftherm, n_fmeas, seed = args
    lib = _get_lib2()
    c14 = np.ascontiguousarray(b * RAY_RP_SREF, dtype=np.float64)
    kp_sp, kp_tm = 12.0 * b, (16.0 / 3.0) * b
    eps_eq  = min(0.95, 1.35 / math.sqrt(max(b, 0.5)))
    eps_fib = min(0.65, 0.62 / math.sqrt(max(b, 0.5)))
    ts   = np.zeros((n_fmeas, 4), dtype=np.float64)
    corr = np.zeros(16, dtype=np.float64)
    kvar = np.zeros(12, dtype=np.float64)
    lib.run_wave66_rp_fiber_chain(
        L, 0, _dp(c14), kp_sp, kp_tm, v_mode, n_eq, n_ftherm, n_fmeas,
        eps_eq, eps_fib, seed, _dp(ts), _dp(corr), _dp(kvar)
    )
    # Madras-Sokal integrated autocorrelation time on each of the 4 time series
    taus = []
    for col in range(4):
        x = ts[:, col] - np.mean(ts[:, col])
        v0 = float(np.mean(x * x))
        if v0 < 1e-24:
            taus.append(0.5); continue
        tau = 0.5
        max_lag = min(40, n_fmeas // 4)
        for lag in range(1, max_lag + 1):
            rho = float(np.mean(x[:-lag] * x[lag:])) / v0
            if rho <= 0.0: break
            tau += rho
            if lag >= 6.0 * tau: break
        taus.append(tau)
    return ts.mean(axis=0).tolist(), ts.var(axis=0).tolist(), taus, corr.tolist(), kvar.tolist()

def worker_exp2_rg_step(args):
    L, grp, is_wilson, c14_list, kp_sp, kp_tm, n_therm, n_meas, n_skip, eps_rw, n_hit, seed = args
    lib = _get_lib2()
    c14 = np.ascontiguousarray(c14_list, dtype=np.float64)
    G = np.zeros((20, 20), dtype=np.float64)
    v = np.zeros(20, dtype=np.float64)
    dg = np.zeros(8, dtype=np.float64)
    lib.run_wave66_rp14_rg_step(
        L, grp, is_wilson, _dp(c14), kp_sp, kp_tm,
        n_therm, n_meas, n_skip, eps_rw, n_hit, seed, _dp(G), _dp(v), _dp(dg)
    )
    return G, v, dg

# ==================== SD20 FIT & OOB ANALYSIS HELPERS ====================
def fit_sd_subset(G, v, cols, ridge=1e-11):
    idx = list(cols)
    Gs = G[np.ix_(idx, idx)] + ridge * np.eye(len(idx))
    vs = v[idx]
    beta = np.linalg.solve(Gs, vs)
    full = np.zeros(G.shape[0], dtype=np.float64)
    full[idx] = beta
    return full

def rel_oob_20(G, v, beta_sub, ref_cols=None):
    """Exact score-metric residual ||F_ref - F_sub||_G / ||F_ref||_G."""
    if ref_cols is None:
        ref_cols = list(range(20))
    beta_ref = fit_sd_subset(G, v, ref_cols)
    diff = beta_ref - beta_sub
    num = max(0.0, float(diff @ G @ diff))
    den = max(1e-18, float(beta_ref @ G @ beta_ref))
    return math.sqrt(num / den)

def sd_fit_summary(G_list, v_list):
    """Jackknife / chain-averaged exact SD20 fits for RP-S_ref (7), RP-S_ref+ (8), RP-Ext14 (14), and full 20-col."""
    G_arr = np.array(G_list); v_arr = np.array(v_list)
    nc = len(G_list)
    Gm = G_arr.mean(axis=0); vm = v_arr.mean(axis=0)
    cols_rp7   = list(range(7))
    cols_rp8   = list(range(8))
    cols_rp14  = list(range(14))
    cols_g2b   = list(range(7)) + [14]
    cols_all20 = list(range(20))
    # Leave-one-out jackknife for SEs
    def jk_stats(fn):
        vals = []
        for i in range(nc):
            Gi = (G_arr.sum(axis=0) - G_arr[i]) / (nc - 1)
            vi = (v_arr.sum(axis=0) - v_arr[i]) / (nc - 1)
            vals.append(fn(Gi, vi))
        vals = np.array(vals)
        est = fn(Gm, vm)
        se = math.sqrt((nc - 1.0) / nc * float(np.sum((vals - np.mean(vals))**2)))
        return [float(est), float(se)]

    b7   = fit_sd_subset(Gm, vm, cols_rp7)
    b8   = fit_sd_subset(Gm, vm, cols_rp8)
    b14  = fit_sd_subset(Gm, vm, cols_rp14)
    b20  = fit_sd_subset(Gm, vm, cols_all20)

    # Fixed-ray 1-param IR stiffness projection onto RAY_RP_SREF, RAY_RP_SREF_PLUS, RAY_RP_EXT14!
    def ray_proj(Gi, vi, ray14):
        r20 = np.zeros(20); r20[:14] = ray14
        return float(r20 @ vi) / max(1e-18, float(r20 @ Gi @ r20))

    # Effective IR coupling b_ir = 0.5*(bs + bt + 4*R_tm_long)
    def bir_fn(cols):
        def _f(Gi, vi):
            b = fit_sd_subset(Gi, vi, cols)
            return 0.5 * (b[0] + b[1] + 4.0 * b[7])
        return _f

    # Compare RP7, RP8, RP14 against BOTH full 20-col AND pure RP-Ext14+G2b (Gaussian-15) vs non-Gaussian (15..19)
    return {
        "b_ray_rp7":   jk_stats(lambda Gi, vi: ray_proj(Gi, vi, RAY_RP_SREF)),
        "b_ray_rp8":   jk_stats(lambda Gi, vi: ray_proj(Gi, vi, RAY_RP_SREF_PLUS)),
        "b_ray_rp14":  jk_stats(lambda Gi, vi: ray_proj(Gi, vi, RAY_RP_EXT14)),
        "bir_rp7":     jk_stats(bir_fn(cols_rp7)),
        "bir_rp8":     jk_stats(bir_fn(cols_rp8)),
        "bir_rp14":    jk_stats(bir_fn(cols_rp14)),
        "oob20_rp7":   jk_stats(lambda Gi, vi: rel_oob_20(Gi, vi, fit_sd_subset(Gi, vi, cols_rp7), cols_all20)),
        "oob20_rp8":   jk_stats(lambda Gi, vi: rel_oob_20(Gi, vi, fit_sd_subset(Gi, vi, cols_rp8), cols_all20)),
        "oob20_g2b":   jk_stats(lambda Gi, vi: rel_oob_20(Gi, vi, fit_sd_subset(Gi, vi, cols_g2b), cols_all20)),
        "oob20_rp14":  jk_stats(lambda Gi, vi: rel_oob_20(Gi, vi, fit_sd_subset(Gi, vi, cols_rp14), cols_all20)),
        "oob14_rp7":   jk_stats(lambda Gi, vi: rel_oob_20(Gi, vi, fit_sd_subset(Gi, vi, cols_rp7), cols_rp14)),
        "oob14_rp8":   jk_stats(lambda Gi, vi: rel_oob_20(Gi, vi, fit_sd_subset(Gi, vi, cols_rp8), cols_rp14)),
        "oob_ray_rp7": jk_stats(lambda Gi, vi: rel_oob_20(Gi, vi, ray_proj(Gi, vi, RAY_RP_SREF)*np.r_[RAY_RP_SREF, np.zeros(6)], cols_all20)),
        "oob_ray_rp8": jk_stats(lambda Gi, vi: rel_oob_20(Gi, vi, ray_proj(Gi, vi, RAY_RP_SREF_PLUS)*np.r_[RAY_RP_SREF_PLUS, np.zeros(6)], cols_all20)),
        "oob_ray_rp14":jk_stats(lambda Gi, vi: rel_oob_20(Gi, vi, ray_proj(Gi, vi, RAY_RP_EXT14)*np.r_[RAY_RP_EXT14, np.zeros(6)], cols_all20)),
        "beta_rp7":    b7[:14].tolist(),
        "beta_rp8":    b8[:14].tolist(),
        "beta_rp14":   b14[:14].tolist(),
        "beta_all20":  b20.tolist(),
    }

# ==================== MAIN ====================
def main():
    t_start = time.time()
    print("=" * 116, flush=True)
    print("WAVE 66 MECHANISM DISCOVERY LAB (ROUTE F — AGENT 6, EMPIRICAL DIAGNOSTIC)", flush=True)
    print("  EXP 1: Exact 6^3 b_W=1.020 (& b_HK=0.928) Joint Magnetic nu-Gram + #222 K_0 + Remaining #221/#222 Classes", flush=True)
    print("  EXP 2: Quantitative Proof-Input Blueprint for Rigorous 1-Step `RP-S_ref_inf` / `RP-S_ref+` / `RP-Ext14` RG", flush=True)
    print("=" * 116, flush=True)

    # ==================== PHASE 0: IRONCLAD SELF-TESTS ====================
    t0 = time.time()
    g66 = build_geom_wave66()
    lib1 = _get_lib1(); lib2 = _get_lib2()

    e1 = np.zeros(7, dtype=np.float64)
    lib1.test_wave66_exp1_states(66001, _dp(e1))
    e2 = np.zeros(12, dtype=np.float64)
    c14_test = np.ascontiguousarray(4.0 * RAY_RP_EXT14, dtype=np.float64)
    lib2.test_wave66_exp2_all(_dp(c14_test), 66002, _dp(e2))

    # Flat 4^4->2^4 gauge-orbit zero-mode test + exact UV floor c_0^flat!
    _, _, flat_ev, gauge_err = worker_exp2_hess44((4.0, 1, 66003))

    p0_checks = {
        "ST1_FIG8_NORM_ORTH":   {"pass": bool(e1[0] < 0.015 and e1[1] < 0.015), "norm_err": float(e1[0]), "orth_err": float(e1[1])},
        "ST1_THETA_NORM_ORTH":  {"pass": bool(e1[2] < 0.015 and e1[3] < 0.015), "norm_err": float(e1[2]), "orth_err": float(e1[3])},
        "ST1_STATES_GAUGE_INV": {"pass": bool(e1[4] < 1e-13), "err": float(e1[4])},
        "ST1_ADJ_NORM":         {"pass": bool(e1[5] < 0.015), "err": float(e1[5])},
        "ST1_DFT3D_XCORR_63":   {"pass": bool(e1[6] < 1e-11), "err": float(e1[6])},
        "ST1_GEOM_EXACT_COUNTS":{"pass": bool(g66["f8_tot_counts"][0]==6480 and g66["th_tot_counts"][0]==3888 and len(g66["all8_steps"])==207),
                                 "n_all8": int(len(g66["all8_steps"])), "n_f8_orbits": int(g66["n_f8"]), "n_th_orbits": int(g66["n_th"]),
                                 "pair6_counts": g66["pair6_counts"], "f8_tot": g66["f8_tot_counts"], "th_tot": g66["th_tot_counts"]},
        "ST2_RP14_GAUGE_INV":   {"pass": bool(e2[0] < 1e-11), "err": float(e2[0])},
        "ST2_RP14_HALF_SPLIT":  {"pass": bool(e2[1] < 1e-11), "err": float(e2[1])},
        "ST2_RP14_TIME_REFL":   {"pass": bool(e2[2] < 1e-11), "err": float(e2[2])},
        "ST2_RP14_DELTA_3GRP":  {"pass": bool(max(e2[3], e2[4], e2[5]) < 1e-11), "su2": float(e2[3]), "u1": float(e2[4]), "o2": float(e2[5])},
        "ST2_FIBER_DELTA_SU2":  {"pass": bool(e2[6] < 1e-10), "err": float(e2[6])},
        "ST2_FIBER_GRAD_FD":    {"pass": bool(e2[7] < 1e-6),  "err": float(e2[7])},
        "ST2_FIBER_HESS_SYM":   {"pass": bool(e2[8] < 1e-6),  "err": float(e2[8])},
        "ST2_SD20_GRAD_LAP":    {"pass": bool(e2[9] < 1e-11 and e2[10] < 1e-3 and e2[11] < 1e-6),
                                 "grad_su2": float(e2[9]), "lap_su2": float(e2[10]), "grad_o2": float(e2[11])},
        "ST2_HESS_720_GAUGE0":  {"pass": bool(gauge_err < 1e-9 and flat_ev[0] > 0.1),
                                 "gauge_zero_err": float(gauge_err), "flat_c0_min": float(flat_ev[0])},
    }
    all_p0 = all(v["pass"] for v in p0_checks.values())
    print(f"[PHASE 0 SELF-TESTS ({len(p0_checks)} checks, {time.time()-t0:.1f}s)] ALL_PASS = {all_p0}", flush=True)
    for k, v in p0_checks.items():
        print(f"  {k:22s}: {'PASS' if v['pass'] else 'FAIL'} | { {kk: (round(vv, 12) if isinstance(vv, float) else vv) for kk, vv in v.items() if kk != 'pass'} }", flush=True)
    assert all_p0, "Phase 0 self-test FAILED!"

    results = {
        "meta": {"wave": 66, "epistemic_status": "EMPIRICAL DIAGNOSTIC", "timestamp": time.strftime("%Y-%m-%d %H:%M:%S")},
        "phase0_self_tests": p0_checks,
    }

    mp_ctx = multiprocessing.get_context("spawn")
    with ProcessPoolExecutor(max_workers=12, mp_context=mp_ctx) as pool:
        # ==============================================================================
        # EXP 1 — EXACT 6^3 b_W = 1.020 (AND b_HK = 0.928) CHANNEL & RESIDUAL ANATOMY
        # ==============================================================================
        print("\n" + "=" * 116, flush=True)
        print("EXP 1.1: SINGLE-SLICE #208 MAGNETIC nu JOINT 152-CH + FULL #222 K_0 211-CH GRAM (6^3, b_W=1.020 & b_HK=0.928)", flush=True)
        print("=" * 116, flush=True)
        t11 = time.time()
        F_nu_222 = 1.0 / (0.97796 ** 2) # 1.045581348 (EXACT #222 §3 line 96 = #208 F_nu_208!)
        exp11_all = {}
        for label, b_val, is_hk, u1_val, nm in [
            ("W_1.020", 1.020, 0, su2_u1(1.020), 1000),
            ("HK_0.928", 0.928, 1, hk_u1(0.928),  500),
        ]:
            u6 = u1_val**6; u8 = u1_val**8
            jobs = [(b_val, is_hk, u1_val, 180, nm, 2, 661000 + is_hk*100 + c) for c in range(12)]
            G152_A = np.zeros((216, 152, 152), dtype=np.complex128); G152_B = np.zeros_like(G152_A)
            GK_A   = np.zeros((216, 211, 211), dtype=np.complex128); GK_B   = np.zeros_like(GK_A)
            GZ_A   = np.zeros((216, 3, 3),     dtype=np.complex128); GZ_B   = np.zeros_like(GZ_A)
            accs = []
            for ci, (g152, gk, gz, acc) in enumerate(pool.map(worker_exp1_mag_nu, jobs)):
                accs.append(acc)
                if ci < 6:
                    G152_A += g152 / 6.0; GK_A += gk / 6.0; GZ_A += gz / 6.0
                else:
                    G152_B += g152 / 6.0; GK_B += gk / 6.0; GZ_B += gz / 6.0

            res_Z = analyze_gram_split_cv(GZ_A, GZ_B, [0, 1, 2])
            if label == "W_1.020":
                assert 0.0028 < res_Z["op_full"] < 0.0038, f"Z_p CALIB FAILED: {res_Z['op_full']}"
                p0_checks["ST1_MAG_Z_CALIB"] = {"pass": True, "Z_beta_op": float(res_Z["op_full"])}

            # Weights in BOTH plain u^|gamma| (#208/#222) AND #215 s-weighted!
            c_B4_215 = (1.0 + 1.0/1.18) * u6
            c_B8_215 = (1.0 + 1.0/2.56) * u6
            c_N_215  = (8.0 / 7.0) * u8
            # Channel indices in G152: 0..5=B4, 6..17=B8, 18..21=Chair_chi, 22..25=Chair_N, 26..151=N215
            idx_B   = list(range(18))
            idx_Cch = list(range(18, 22))
            idx_CN  = list(range(22, 26))
            idx_N   = list(range(26, 152))
            idx_BCchN = idx_B + idx_Cch + idx_N
            idx_BCNN  = idx_B + idx_CN  + idx_N

            # Plain u^|gamma| weights (#222 units)
            w_B_pl   = [u6]*18
            w_Ch_pl  = [u6]*4
            w_N_pl   = [u8]*126
            w_K211   = [u6]*4 + [u8]*207
            # #215 weights (with (8/7)u^6 for Chair_N, plain u^6 for Chair_chi)
            w_B_215  = [c_B4_215]*6 + [c_B8_215]*12
            w_CN_215 = [(8.0/7.0)*u6]*4
            w_N_215  = [c_N_215]*126

            blocks = {
                "Z_baseline":        (res_Z, 1.0),
                "B4_B8_plain":       (analyze_gram_split_cv(G152_A, G152_B, idx_B,    weights=w_B_pl),   F_nu_222),
                "B4_B8_215":         (analyze_gram_split_cv(G152_A, G152_B, idx_B,    weights=w_B_215),  F_nu_222),
                "Chair_chi_plain":   (analyze_gram_split_cv(G152_A, G152_B, idx_Cch,  weights=w_Ch_pl),  F_nu_222),
                "Chair_N_215":       (analyze_gram_split_cv(G152_A, G152_B, idx_CN,   weights=w_CN_215), F_nu_222),
                "N_gamma_215":       (analyze_gram_split_cv(G152_A, G152_B, idx_N,    weights=w_N_215),  F_nu_222),
                "Joint_B_ChChi_N_pl":(analyze_gram_split_cv(G152_A, G152_B, idx_BCchN,weights=w_B_pl+w_Ch_pl+w_N_pl), F_nu_222),
                "Joint_B_ChChi_N_215":(analyze_gram_split_cv(G152_A, G152_B, idx_BCchN,weights=w_B_215+w_Ch_pl+w_N_215), F_nu_222),
                "Joint_B_ChN_N_215": (analyze_gram_split_cv(G152_A, G152_B, idx_BCNN, weights=w_B_215+w_CN_215+w_N_215), F_nu_222),
                "Full_222_K0_211ch": (analyze_gram_split_cv(GK_A,   GK_B,   list(range(211)), weights=w_K211), F_nu_222),
            }
            out_b = {"b": b_val, "is_hk": is_hk, "u1": u1_val, "mh_acc": float(np.mean(accs)), "blocks": {}}
            print(f"  [{label}] b={b_val}, u1={u1_val:.6f}, mh_acc={np.mean(accs):.6f} | Z_p beta_op={res_Z['op_full']:.6f} (CV={res_Z['op_cv'][0]:.6f})", flush=True)
            for bname, (r, fac) in blocks.items():
                if bname == "Z_baseline":
                    out_b["blocks"][bname] = {"op_cv": r["op_cv"], "op_raw": r["op_full"], "rs_raw": r["rowsum_raw"]}
                    continue
                d_op_cv = [fac * r["op_cv"][0], fac * r["op_cv"][1]]
                d_op_raw = fac * r["op_full"]
                d_rs_cv = [fac * r["rowsum_cv"][0], fac * r["rowsum_cv"][1]]
                d_rs_d1 = fac * r["rowsum_by_dinf"]["dinf_le_1_raw"]
                d_rs_raw = fac * r["rowsum_raw"]
                out_b["blocks"][bname] = {
                    "d_star_op_cv": d_op_cv, "d_star_op_raw": d_op_raw,
                    "d_star_rs_cv": d_rs_cv, "d_star_rs_d1": d_rs_d1, "d_star_rs_raw": d_rs_raw,
                }
                print(f"    {bname:22s}: d*_op(CV)={d_op_cv[0]:.6f}({d_op_cv[1]:.6f}) [raw={d_op_raw:.6f}] | "
                      f"d*_rs(CV)={d_rs_cv[0]:.6f} (d<=1:{d_rs_d1:.6f}, all:{d_rs_raw:.6f})", flush=True)
            exp11_all[label] = out_b
        print(f"  [EXP 1.1 done in {time.time()-t11:.1f}s]", flush=True)
        results["exp1_1_mag_nu_joint"] = exp11_all

        # EXP 1.2 — Exact 2-slice open-law remaining #221/#222 classes & Qexc/D!
        print("\n" + "=" * 116, flush=True)
        print("EXP 1.2: EXACT 2-SLICE OPEN-LAW REMAINING #221/#222 CLASSES & Qexc/D (6^3, b_W=1.020 & b_HK=0.928, #220 lambda units!)", flush=True)
        print("=" * 116, flush=True)
        t12 = time.time()
        lam_lb = 1.67219
        exp12_all = {}
        pair6_names = ["(rect/Lb)x(rect/Lb)", "(rect/Lb)xChair", "(rect/Lb)xWrap6", "ChairxChair", "ChairxWrap6", "Wrap6xWrap6"]
        f8_names    = ["|k|=8 sq^sq", "|k|=10 sq^rect", "|k|=10 sq^Lbent", "|k|=10 sq^chair",
                       "|k|=12 (r/L)^(r/L)", "|k|=12 (r/L)^chair", "|k|=12 chair^chair"]
        th_names    = ["|k|=8 (1,3,3)", "|k|=10 (1,3,5)", "|k|=10 (2,2,4)", "|k|=10 (3,1,3)",
                       "|k|=12 (2,4,4)", "|k|=12 (3,3,3)", "|k|=12 (4,2,2)", "|k|=12 (1,5,5)", "|k|=12 (3,1,5)"]
        j1_names    = ["|k|=8 j1_sq (648)", "|k|=12 j1_rect (1296)", "|k|=12 j1_Lbent (2592)", "|k|=12 j1_chair (864)", "|k|=12 j1_wrap6 (108)"]

        for label, b_val, is_hk, u1_val, c2_val, nm in [
            ("W_1.020", 1.020, 0, su2_u1(1.020), su2_c2(1.020), 1200),
            ("HK_0.928", 0.928, 1, hk_u1(0.928),  hk_c2(0.928),  600),
        ]:
            jobs = [(b_val, is_hk, u1_val, c2_val, 180, nm, 2, 662000 + is_hk*100 + c) for c in range(12)]
            res_list = list(pool.map(worker_exp1_remaining, jobs))
            globs = np.array([r[0] for r in res_list])
            p6s   = np.array([r[1] for r in res_list])
            f8s   = np.array([r[2] for r in res_list])
            ths   = np.array([r[3] for r in res_list])
            j1s   = np.array([r[4] for r in res_list])

            D_ch = globs[:, 0]; T_ch = globs[:, 1]
            D_ms = mean_se(D_ch); T_ms = mean_se(T_ch)
            Qsq_D = mean_se((T_ch - D_ch) / D_ch)
            if label == "W_1.020":
                assert 1.74 < D_ms[0] < 1.78 and 1.75 < T_ms[0] < 1.79, f"OPEN CALIB FAILED: D={D_ms}, T={T_ms}"
                p0_checks["ST1_OPEN_D_T_CALIB"] = {"pass": True, "D": D_ms, "T": T_ms}

            # Exact unbiased P_perp-projected traces for B4, B8, Chair_chi, Chair_N, N215
            # Note: out_glob[8..12] is sum over all loops in family of E[L(X) Phi f(X)];
            #       sum_gamma (v_gamma)^2 = cnt * (sum_v / cnt)^2! Use leave-one-out cross-chain product for zero bias!
            u6 = u1_val**6; u8 = u1_val**8
            fam_info = [
                ("B4_dr",      2, 8,  1296, u6),
                ("B8_dr",      3, 9,  2592, u6),
                ("Chair_chi_dr",5,10,  864, u6),
                ("Chair_N_dr", 6, 11,  864, u6),
                ("N215_dr",    7, 12,27216, u8),
            ]
            fam_out = {}
            lam_use = lam_lb if label == "W_1.020" else D_ms[0]
            print(f"  [{label}] D={D_ms[0]:.5f}({D_ms[1]:.5f}) | T={T_ms[0]:.5f}({T_ms[1]:.5f}) | Qexc_sq/D={(T_ms[0]-D_ms[0])/D_ms[0]:.6f}({Qsq_D[1]:.6f}) | mh_acc={np.mean(globs[:,13]):.5f}", flush=True)
            for fname, gi, vi, cnt, up in fam_info:
                vbar = globs[:, vi] / float(cnt)
                v_sum = np.sum(vbar)
                v2_unb = vbar * (v_sum - vbar) / 11.0
                vac_part = up * float(cnt) * v2_unb / D_ch
                raw_tr = globs[:, gi]
                pperp_tr = raw_tr - vac_part
                fam_out[fname] = {
                    "raw": mean_se(raw_tr), "raw_over_lam": mean_se(raw_tr / lam_use),
                    "pperp": mean_se(pperp_tr), "pperp_over_D": mean_se(pperp_tr / D_ch),
                }
                print(f"    {fname:14s}: raw={fam_out[fname]['raw'][0]:.6f}({fam_out[fname]['raw'][1]:.6f}) | "
                      f"/lam={fam_out[fname]['raw_over_lam'][0]:.6f} | P_perp={fam_out[fname]['pperp'][0]:+.6f}({fam_out[fname]['pperp'][1]:.6f})", flush=True)

            # 6x6 pairs
            p6_out = {}
            print(f"  --- 6x6 Edge-Disjoint Pairs (|k|=12, 25 classes, EXACT complex 3D-DFT) ---", flush=True)
            for i, nm_p in enumerate(pair6_names):
                rb = mean_se(p6s[:, i]); rd = mean_se(p6s[:, i+6]); rdl = mean_se(p6s[:, i+6] / lam_use)
                p6_out[nm_p] = {"count": g66["pair6_counts"][i], "bare": rb, "dressed": rd, "dressed_over_lam": rdl}
                print(f"    {nm_p:20s} ({g66['pair6_counts'][i]:9d}): bare={rb[0]:+.6f}({rb[1]:.6f}) | dr={rd[0]:+.6f}({rd[1]:.6f}) | /lam={rdl[0]:+.6f}({rdl[1]:.6f})", flush=True)
            tot_p6_dr = np.sum(p6s[:, 6:12], axis=1)
            tot_p6_ch = np.sum(p6s[:, 9:12], axis=1) # chairxchair + chairxwrap6 + wrap6xwrap6
            p6_out["TOTAL_ALL_6x6"] = {"dressed": mean_se(tot_p6_dr), "dressed_over_lam": mean_se(tot_p6_dr / lam_use)}
            p6_out["TOTAL_CH_W6_6x6"] = {"dressed": mean_se(tot_p6_ch), "dressed_over_lam": mean_se(tot_p6_ch / lam_use)}
            print(f"    {'TOTAL ALL 6x6':20s}            : dr={mean_se(tot_p6_dr)[0]:+.6f}({mean_se(tot_p6_dr)[1]:.6f}) | /lam={mean_se(tot_p6_dr/lam_use)[0]:+.6f}", flush=True)

            # deg-4 Figure-8
            f8_out = {}
            print(f"  --- deg-4 Figure-8 Orthogonal Contractions Psi_1 (|k|=8, 10, 12) ---", flush=True)
            for i, nm_f in enumerate(f8_names):
                rb = mean_se(f8s[:, 2*i]); rd = mean_se(f8s[:, 2*i+1]); rdl = mean_se(f8s[:, 2*i+1] / lam_use)
                f8_out[nm_f] = {"count": g66["f8_tot_counts"][i], "bare": rb, "dressed": rd, "dressed_over_lam": rdl}
                print(f"    {nm_f:20s} ({g66['f8_tot_counts'][i]:7d}): bare={rb[0]:+.6f}({rb[1]:.6f}) | dr={rd[0]:+.6f}({rd[1]:.6f}) | /lam={rdl[0]:+.6f}({rdl[1]:.6f})", flush=True)
            tot_f8_1012 = np.sum(f8s[:, [3,5,7,9,11,13]], axis=1)
            f8_out["TOTAL_F8_10_12"] = {"dressed": mean_se(tot_f8_1012), "dressed_over_lam": mean_se(tot_f8_1012 / lam_use)}

            # j=1-rung Theta
            th_out = {}
            print(f"  --- j=1-Rung Theta Graphs Psi_theta (|k|=8, 10, 12) ---", flush=True)
            for i, nm_t in enumerate(th_names):
                rb = mean_se(ths[:, 2*i]); rd = mean_se(ths[:, 2*i+1]); rdl = mean_se(ths[:, 2*i+1] / lam_use)
                th_out[nm_t] = {"count": g66["th_tot_counts"][i], "bare": rb, "dressed": rd, "dressed_over_lam": rdl}
                print(f"    {nm_t:20s} ({g66['th_tot_counts'][i]:7d}): bare={rb[0]:+.6f}({rb[1]:.6f}) | dr={rd[0]:+.6f}({rd[1]:.6f}) | /lam={rdl[0]:+.6f}({rdl[1]:.6f})", flush=True)
            tot_th_1012 = np.sum(ths[:, [3,5,7,9,11,13,15,17]], axis=1)
            th_out["TOTAL_TH_10_12"] = {"dressed": mean_se(tot_th_1012), "dressed_over_lam": mean_se(tot_th_1012 / lam_use)}

            # j=1 spin-1 simple cycles
            j1_out = {}
            print(f"  --- j=1 Spin-1 Simple Cycles chi_adj (|k|=8, 12) ---", flush=True)
            for i, nm_j in enumerate(j1_names):
                rb = mean_se(j1s[:, 2*i]); rd = mean_se(j1s[:, 2*i+1]); rdl = mean_se(j1s[:, 2*i+1] / lam_use)
                j1_out[nm_j] = {"bare": rb, "dressed": rd, "dressed_over_lam": rdl}
                print(f"    {nm_j:22s}: bare={rb[0]:+.6f}({rb[1]:.6f}) | dr={rd[0]:+.6f}({rd[1]:.6f}) | /lam={rdl[0]:+.6f}({rdl[1]:.6f})", flush=True)
            tot_j1_12 = np.sum(j1s[:, [3,5,7,9]], axis=1)
            j1_out["TOTAL_J1_12"] = {"dressed": mean_se(tot_j1_12), "dressed_over_lam": mean_se(tot_j1_12 / lam_use)}

            # Grand sum of ALL remaining non-octagon #222 complement classes (|k|=8 Fig-8 + Theta + j1_sq + ALL |k|=10,12!)
            rem_tot = tot_p6_dr + np.sum(f8s[:, 1::2], axis=1) + np.sum(ths[:, 1::2], axis=1) + np.sum(j1s[:, 1::2], axis=1)
            print(f"  >>> GRAND SUM OF ALL REMAINING #222 COMPLEMENT CLASSES (6x6 + Fig8 + Theta + j1): "
                  f"raw={mean_se(rem_tot)[0]:.6f}({mean_se(rem_tot)[1]:.6f}) | /lam={mean_se(rem_tot/lam_use)[0]:.6f}({mean_se(rem_tot/lam_use)[1]:.6f}) | /D={mean_se(rem_tot/D_ch)[0]:.6f}", flush=True)

            exp12_all[label] = {
                "b": b_val, "is_hk": is_hk, "u1": u1_val, "c2": c2_val, "lam_norm": lam_use,
                "D": D_ms, "T": T_ms, "Qexc_sq_over_D": Qsq_D,
                "chair_bare": mean_se(globs[:, 4]), "chair_bare_over_lam": mean_se(globs[:, 4] / lam_use),
                "families": fam_out, "pairs6": p6_out, "fig8": f8_out, "theta": th_out, "j1_cycles": j1_out,
                "grand_remaining_raw": mean_se(rem_tot),
                "grand_remaining_over_lam": mean_se(rem_tot / lam_use),
                "grand_remaining_over_D": mean_se(rem_tot / D_ch),
            }
        print(f"  [EXP 1.2 done in {time.time()-t12:.1f}s]", flush=True)
        results["exp1_2_remaining_classes"] = exp12_all
        with open(OUT_JSON, "w") as f:
            json.dump(results, f, indent=2)

        # ==============================================================================
        # EXP 2.1 — CONDITIONAL FIBER HESSIAN, AUTOCORRELATION, CORRELATION LENGTH & STIFFNESS
        # ==============================================================================
        print("\n" + "=" * 116, flush=True)
        print("EXP 2.1A: EXACT 4^4 -> 2^4 GAUGE-ORTHOGONAL CONDITIONAL FIBER HESSIAN SPECTRUM (RP-S_ref_inf, 720 GAUGE MODES PROJECTED!)", flush=True)
        print("=" * 116, flush=True)
        t21a = time.time()
        hess_jobs = []
        for b in [2.0, 4.0, 6.0, 8.0, 12.0]:
            hess_jobs.append((b, 1, 663000 + int(b)*10)) # V_flat = I
            for r in range(6):
                hess_jobs.append((b, 0, 663100 + int(b)*10 + r)) # V_eq equilibrium
        hess_raw = list(pool.map(worker_exp2_hess44, hess_jobs))
        exp21_hess = {}
        for b in [2.0, 4.0, 6.0, 8.0, 12.0]:
            fl = [x for x in hess_raw if abs(x[0]-b)<1e-9 and x[1]==1][0]
            eqs = [x for x in hess_raw if abs(x[0]-b)<1e-9 and x[1]==0]
            lmins = [x[2][0] for x in eqs]
            l2s   = [x[2][1] for x in eqs]
            frac_pos = sum(1 for v in lmins if v > 0.0) / float(len(lmins))
            exp21_hess[f"b_{int(b)}"] = {
                "b": b, "flat_bottom8_over_b": fl[2], "flat_gauge_err": fl[3],
                "eq_lmin_over_b": mean_se(lmins), "eq_lmin_min": float(min(lmins)), "eq_lmin_max": float(max(lmins)),
                "eq_l2_over_b": mean_se(l2s), "eq_frac_strictly_convex": frac_pos,
                "eq_all_lmins": [float(v) for v in lmins],
            }
            print(f"  b={b:4.1f} | FLAT c_0=lam_min/b = {fl[2][0]:+.6f} (lam2={fl[2][1]:+.6f}, g_err={fl[3]:.2e}) | "
                  f"V_eq lam_min/b = {mean_se(lmins)[0]:+.5f}({mean_se(lmins)[1]:.5f}) [range {min(lmins):+.4f}..{max(lmins):+.4f}] | "
                  f"convex={int(frac_pos*len(lmins))}/{len(lmins)}", flush=True)
        print(f"  [EXP 2.1A done in {time.time()-t21a:.1f}s]", flush=True)

        print("\n" + "=" * 116, flush=True)
        print("EXP 2.1B: CONDITIONAL FIBER tau_int(b), xi_fiber(b), & QUADRATIC STIFFNESS ON 8^4->4^4 (b=2..12) & 16^4->8^4 (b=6, 12)", flush=True)
        print("=" * 116, flush=True)
        t21b = time.time()
        exp21_fiber = {}
        fiber_specs = []
        for b in [2.0, 4.0, 6.0, 8.0, 12.0]:
            fiber_specs.append((8, b, 0, 22, 10, 100, 12))
            fiber_specs.append((8, b, 1,  0, 18, 100, 12))
        for b in [6.0, 12.0]:
            fiber_specs.append((16, b, 0, 10, 4, 20, 6))
            fiber_specs.append((16, b, 1,  0, 8, 20, 6))

        # Submit all jobs in batches that saturate all 12 cores (L=8 per-point 12 chains; L=16 all 24 chains together!)
        l8_specs  = [sp for sp in fiber_specs if sp[0] == 8]
        l16_specs = [sp for sp in fiber_specs if sp[0] == 16]
        fiber_groups = [(sp, [(sp[0], sp[1], sp[2], sp[3], sp[4], sp[5], 664000 + sp[0]*1000 + int(sp[1])*50 + sp[2]*20 + c) for c in range(sp[6])]) for sp in l8_specs]
        all_l16_jobs = []
        l16_slices = []
        for sp in l16_specs:
            s0 = len(all_l16_jobs)
            for c in range(sp[6]):
                all_l16_jobs.append((sp[0], sp[1], sp[2], sp[3], sp[4], sp[5], 664000 + sp[0]*1000 + int(sp[1])*50 + sp[2]*20 + c))
            l16_slices.append((sp, s0, len(all_l16_jobs)))

        def _process_fiber_out(sp, out_l):
            L, b, v_mode = sp[0], sp[1], sp[2]
            means = np.array([x[0] for x in out_l])
            taus  = np.array([x[2] for x in out_l])
            corrs = np.array([x[3] for x in out_l])
            kvars = np.array([x[4] for x in out_l])
            csp0 = corrs[:, 0]
            rat_sp = [mean_se(corrs[:, r] / np.maximum(1e-18, csp0)) for r in range(5)]
            rat_tm = [mean_se(corrs[:, 5+r] / np.maximum(1e-18, corrs[:, 5])) for r in range(5)]
            rat_pn = [mean_se(corrs[:, 10+r] / np.maximum(1e-18, corrs[:, 10])) for r in range(3)]
            c1 = abs(rat_sp[1][0]); c2 = abs(rat_sp[2][0])
            xi_01 = -1.0 / math.log(max(1e-9, min(0.999, c1)))
            xi_02 = -2.0 / math.log(max(1e-9, min(0.999, c2))) if c2 > 1e-6 else 0.0
            lam_pin_sp_over_b = mean_se(0.75 / (b * np.maximum(1e-12, means[:, 2])))
            lam_pin_tm_over_b = mean_se(0.75 / (b * np.maximum(1e-12, means[:, 3])))
            b2_chi_k0  = mean_se((b*b) * kvars[:, 0])
            b2_chi_k1  = mean_se((b*b) * kvars[:, 1])
            b2_chi_kuv = mean_se((b*b) * kvars[:, 3])
            vtag = "V_eq" if v_mode == 0 else "V_flat"
            key = f"L{L}_b{int(b)}_{vtag}"
            exp21_fiber[key] = {
                "L": L, "b": b, "v_mode": vtag, "mh_acc": mean_se(corrs[:, 13]),
                "tau_int_pf_sp": mean_se(taus[:, 0]), "tau_int_pf_tm": mean_se(taus[:, 1]),
                "tau_int_dpin_sp": mean_se(taus[:, 2]), "tau_int_dpin_tm": mean_se(taus[:, 3]),
                "C_sp_norm_r0_4": rat_sp, "C_tm_norm_r0_4": rat_tm, "C_pin_norm_r0_2": rat_pn,
                "xi_fiber_01": xi_01, "xi_fiber_02": xi_02,
                "mean_dpin_sp": mean_se(means[:, 2]), "mean_dpin_tm": mean_se(means[:, 3]),
                "lam_pin_sp_over_b": lam_pin_sp_over_b, "lam_pin_tm_over_b": lam_pin_tm_over_b,
                "b2_chi_sp_k0": b2_chi_k0, "b2_chi_sp_k1": b2_chi_k1, "b2_chi_sp_kuv": b2_chi_kuv,
            }
            print(f"  {key:15s} | acc={mean_se(corrs[:,13])[0]:.3f} | tau(pl/pin)={mean_se(taus[:,0])[0]:.2f}/{mean_se(taus[:,2])[0]:.2f} | "
                  f"C_sp(1,2,3)=({rat_sp[1][0]:+.4f},{rat_sp[2][0]:+.4f},{rat_sp[3][0]:+.4f}) xi01={xi_01:.3f} | "
                  f"lam_pin/b=({lam_pin_sp_over_b[0]:.2f},{lam_pin_tm_over_b[0]:.2f}) | b2*chi(k0/uv)=({b2_chi_k0[0]:.3f},{b2_chi_kuv[0]:.3f})", flush=True)

        for sp, jobs in fiber_groups:
            _process_fiber_out(sp, list(pool.map(worker_exp2_fiber, jobs)))
        l16_all_out = list(pool.map(worker_exp2_fiber, all_l16_jobs))
        for sp, s0, s1 in l16_slices:
            _process_fiber_out(sp, l16_all_out[s0:s1])
        print(f"  [EXP 2.1B done in {time.time()-t21b:.1f}s]", flush=True)
        results["exp2_1_conditional_fiber"] = {"hessian_44": exp21_hess, "dynamics_corr_stiff": exp21_fiber}
        with open(OUT_JSON, "w") as f:
            json.dump(results, f, indent=2)

        # ==============================================================================
        # EXP 2.2A — OOB RESIDUAL DECOMPOSITION ACROSS b = 4, 6, 8, 12 (8^4 & 16^4, SU(2) vs U(1) & O(2))
        # ==============================================================================
        print("\n" + "=" * 116, flush=True)
        print("EXP 2.2A: EXACT 20-COL SD OOB RESIDUAL DECOMPOSITION (RP-S_ref vs RP-S_ref+ vs RP-Ext14; SU(2) vs U(1) & TRUE O(2))", flush=True)
        print("=" * 116, flush=True)
        t22a = time.time()
        exp22_oob = {}
        oob_specs = [
            (8,  4.0, 22, 22, 2),
            (8,  6.0, 22, 22, 2),
            (8,  8.0, 22, 22, 2),
            (8, 12.0, 22, 22, 2),
            (16, 6.0, 12,  6, 2),
            (16,12.0, 12,  6, 2),
        ]
        for (L, b, nth, nms, nsk) in oob_specs:
            # Start from RP-S_ref_inf at scale b!
            c14_in = (b * RAY_RP_SREF).tolist()
            kp_sp, kp_tm = 12.0 * b, (16.0 / 3.0) * b
            eps_rw = min(0.95, 1.35 / math.sqrt(b))
            n_ch = 12 if L == 8 else 6
            row_res = {}
            for grp, gname in [(0, "SU2"), (1, "U1"), (2, "O2")]:
                jobs = [(L, grp, 0, c14_in, kp_sp, kp_tm, nth, nms, nsk, eps_rw, 2,
                         665000 + L*1000 + int(b)*50 + grp*20 + c) for c in range(n_ch)]
                outs = list(pool.map(worker_exp2_rg_step, jobs))
                Gs = [x[0] for x in outs]; vs = [x[1] for x in outs]; dgs = np.array([x[2] for x in outs])
                summ = sd_fit_summary(Gs, vs)
                summ["mh_acc"] = float(np.mean(dgs[:, 4]))
                summ["pf_sp"]  = mean_se(dgs[:, 0]); summ["pc_sp"] = mean_se(dgs[:, 2])
                row_res[gname] = summ
                print(f"  L={L:2d} b={b:4.1f} {gname:3s} | OOB20: RP7={100*summ['oob20_rp7'][0]:5.2f}% -> RP8+={100*summ['oob20_rp8'][0]:5.2f}% -> "
                      f"RP14={100*summ['oob20_rp14'][0]:5.2f}% | rayOOB: ({100*summ['oob_ray_rp7'][0]:5.2f}% -> {100*summ['oob_ray_rp8'][0]:5.2f}% -> {100*summ['oob_ray_rp14'][0]:5.2f}%) | "
                      f"b_ray14={summ['b_ray_rp14'][0]:.4f}({summ['b_ray_rp14'][1]:.4f})", flush=True)
            # Compute NA(U1 - SU2) 1-loop AF shift on RP-Ext14 ray!
            db_na_14 = row_res["U1"]["b_ray_rp14"][0] - row_res["SU2"]["b_ray_rp14"][0]
            db_na_se = math.hypot(row_res["U1"]["b_ray_rp14"][1], row_res["SU2"]["b_ray_rp14"][1])
            row_res["NA_U1_minus_SU2_ray14"] = [float(db_na_14), float(db_na_se)]
            print(f"    >>> L={L:2d} b={b:4.1f} NA(U1 - SU2) on RP-Ext14 = {db_na_14:+.4f}({db_na_se:.4f}) [1-loop AF: +0.2575] | "
                  f"Non-Abelian OOB20(RP14): SU2={100*row_res['SU2']['oob20_rp14'][0]:.3f}% vs U1={100*row_res['U1']['oob20_rp14'][0]:.3f}%", flush=True)
            exp22_oob[f"L{L}_b{int(b)}"] = row_res
        print(f"  [EXP 2.2A done in {time.time()-t22a:.1f}s]", flush=True)
        results["exp2_2_oob_and_iter"] = {"oob_decomp": exp22_oob}
        with open(OUT_JSON, "w") as f:
            json.dump(results, f, indent=2)

        # ==============================================================================
        # EXP 2.2B — 6-STEP AUTONOMOUS ITERATED b_0 = 4.0 DRIFT TEST (RP-S_ref vs RP-S_ref+ vs RP-Ext14!)
        # ==============================================================================
        print("\n" + "=" * 116, flush=True)
        print("EXP 2.2B: 6-STEP AUTONOMOUS ITERATED b_0 = 4.0 FLOW (8^4->4^4): RP-S_ref (7) vs RP-S_ref+ (8) vs RP-Ext14 (14) [SU(2) vs U(1) & O(2)]", flush=True)
        print("=" * 116, flush=True)
        t22b = time.time()
        exp22_iter = {}
        # Start all 3 models from pure Wilson b_0 = 4.0 (step 0 -> step 1..6), fitting FREE manifold (rp7, rp8, rp14)
        # with exact time-site RP (c14[7] >= 0) & strict global positivity enforcement!
        for mode, mlabel, fit_cols in [
            ("rp7",  "RP-S_ref (7)",   list(range(7))),
            ("rp8",  "RP-S_ref+ (8)",  list(range(8))),
            ("rp14", "RP-Ext14 (14)",  list(range(14))),
        ]:
            exp22_iter[mode] = {}
            for grp, gname in [(0, "SU2"), (1, "U1"), (2, "O2")]:
                traj = []
                c_cur = np.zeros(14, dtype=np.float64); c_cur[0] = 4.0; c_cur[1] = 4.0
                for step in range(1, 7):
                    is_w = 1 if step == 1 else 0
                    bs_ir, bt_ir = ir_stiffness_14(c_cur)
                    b_eff = 0.5 * (bs_ir + bt_ir)
                    kp_sp, kp_tm = 12.0 * b_eff, (16.0 / 3.0) * b_eff
                    eps_rw = min(1.2, 1.35 / math.sqrt(max(b_eff, 0.25)))
                    nth = 18 if mode == "rp14" else 22
                    nms = 18 if mode == "rp14" else 22
                    nhit = 1 if mode == "rp14" else 2
                    jobs = [(8, grp, is_w, c_cur.tolist(), kp_sp, kp_tm, nth, nms, 2, eps_rw, nhit,
                             666000 + (0 if mode=="rp7" else (1 if mode=="rp8" else 2))*1000 + grp*100 + step*10 + c) for c in range(12)]
                    outs = list(pool.map(worker_exp2_rg_step, jobs))
                    Gs = [x[0] for x in outs]; vs = [x[1] for x in outs]; dgs = np.array([x[2] for x in outs])
                    Gm = np.mean(Gs, axis=0); vm = np.mean(vs, axis=0)
                    b_next_20 = fit_sd_subset(Gm, vm, fit_cols)
                    c_next = clamp_rp14(b_next_20[:14], mode)
                    fl_s, fl_t = positivity_floors_14(c_next)
                    bs_n, bt_n = ir_stiffness_14(c_next)
                    b_n = 0.5 * (bs_n + bt_n)
                    # Jackknife SE on b_n
                    b_jk = []
                    Gsum = np.sum(Gs, axis=0); vsum = np.sum(vs, axis=0)
                    for i in range(12):
                        bj = fit_sd_subset((Gsum - Gs[i])/11.0, (vsum - vs[i])/11.0, fit_cols)[:14]
                        cj = clamp_rp14(bj, mode)
                        s1, t1 = ir_stiffness_14(cj)
                        b_jk.append(0.5 * (s1 + t1))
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
                # Compute mean per-step drift from step 1 -> step 6 (excluding initial Wilson->FP transient k=1->2: check k=2..6!)
                b_vals = [r["b_out"][0] for r in traj]
                drift_26_pct = 100.0 * (b_vals[-1] - b_vals[1]) / (4.0 * max(1e-9, b_vals[1]))
                exp22_iter[mode][gname] = {"steps": traj, "drift_k2_to_k6_pct_per_step": float(drift_26_pct)}
                b_str = " -> ".join(f"{x:.3f}" for x in b_vals)
                rp_ok = all(r["time_site_rp_exact"] and r["positivity_ok"] for r in traj)
                print(f"  {mlabel:15s} {gname:3s} | k=1..6 b_IR: [{b_str}] | drift(k2->6)={drift_26_pct:+.3f}%/step | "
                      f"R_tm_lg(k6)={traj[-1]['R_tm_long']:+.4f} | OOB20(k6)={100*traj[-1]['oob20']:.2f}% | RP&Pos={rp_ok}", flush=True)
        print(f"  [EXP 2.2B done in {time.time()-t22b:.1f}s]", flush=True)
        results["exp2_2_oob_and_iter"] = {"oob_decomp": exp22_oob, "iterated_b4_6step": exp22_iter}

    results["meta"]["total_elapsed_s"] = round(time.time() - t_start, 2)
    with open(OUT_JSON, "w") as f:
        json.dump(results, f, indent=2)
    print("\n" + "=" * 116, flush=True)
    print(f"WAVE 66 MECHANISM DISCOVERY LAB COMPLETE in {time.time()-t_start:.1f}s! Saved -> {OUT_JSON}", flush=True)
    print("=" * 116, flush=True)

if __name__ == "__main__":
    main()
