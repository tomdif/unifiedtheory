#!/usr/bin/env python3
"""
wave60_mechanism_discovery_lab.py

WAVE 60 MECHANISM DISCOVERY LAB (100% EMPIRICAL DIAGNOSTIC, 12-Core spawn C-MC):
  - EXP 1: Complete sector-by-sector anatomy of OpenAI #204's remaining complement
    trace B (<= 0.01455 in raw A = H^2/Z_2 units on 6^3 at b_W = 1.020!) — BOTH
    exact UNCENTERED AND exact zero-bias V*xi-projected (P_perp = I - |V*xi><V*xi|/D),
    plus EXACT all-orders Tr(A) = Tr(H^2)/Z_2 via 8-point Gauss-Legendre Thermodynamic
    Integration!
    Points on 6^3:
      1. SU(2) Pure Wilson b_W = 1.020  (#204 exact target B <= 0.01455!)
      2. SU(2) Pure Wilson b_W = 1.015  (just above b_c^{U(1)} = 1.0111!)
      3. SU(2) Heat-Kernel b_HK = 0.928 (b_W^match = 1.0113 > b_c^{U(1)}!)
      4. SU(2) Heat-Kernel b_HK = 1.000 (b_W^match = 1.0833!)
      5. KT-1 U(1) Pure Wilson b_W = 1.020 (ordered start control!)
  - EXP 2: Diagnostic resolution of Wave 59 Exp 2's non-local SD coupling sign
    (nl_d123 = +0.25..+2.1): side-by-side comparison of isotropic fit4 + nl_raw vs
    anisotropic fit7 + nl_raw vs plane-centered orthogonalized fit7 + nl_cent(d=1..4)
    + per-plane connected Cov_sp(d), Cov_tm(d) (d = 1, 2, 3, 4) on 16^4 -> 8^4 -> 4^4
    under #187-#189 sym27_plane_pin(12, 16/3) across SU(2), U(1), TRUE O(2) at b = 3, 4, 6!

Strictly confined to /Users/thomasdifiore/unifiedtheory/mass_gap_swarm_20261221/route_f_formal_comp/.
"""

import ctypes
import itertools
import json
import math
import multiprocessing as mp
import os
import sys
import time
from concurrent.futures import ProcessPoolExecutor
import numpy as np
from scipy import special as sp

DIR = "/Users/thomasdifiore/unifiedtheory/mass_gap_swarm_20261221/route_f_formal_comp"
SO_EXP1 = os.path.join(DIR, "_wave60_complement_b_kernel.so")
SO_EXP2 = os.path.join(DIR, "_wave60_orth_nl_sd_kernel.so")
OUT_JSON = os.path.join(DIR, "wave60_mechanism_discovery_results.json")

# Step encoding matching C kernel: 0:+x, 1:-x, 2:+y, 3:-y, 4:+z, 5:-z
DIRS_3D = [(1,0,0), (-1,0,0), (0,1,0), (0,-1,0), (0,0,1), (0,0,-1)]
DIR_TO_CODE = {d: i for i, d in enumerate(DIRS_3D)}
PL_AX3 = [(0,1), (0,2), (1,2)]


def char_coeffs(grp, b):
    """Exact c_1 = u, c_2 for SU(2) Wilson (0), U(1) Wilson (1), SU(2) HK (2)."""
    if grp == 0:
        if b < 1e-12:
            return 0.0, 0.0
        i1 = float(sp.iv(1, b))
        return float(sp.iv(2, b) / i1), float(sp.iv(3, b) / i1)
    elif grp == 1:
        if b < 1e-12:
            return 0.0, 0.0
        i0 = float(sp.iv(0, b))
        return float(sp.iv(1, b) / i0), float(sp.iv(2, b) / i0)
    else:
        if b < 1e-12:
            return 0.0, 0.0
        return math.exp(-3.0 / (2.0 * b)), math.exp(-8.0 / (2.0 * b))


def build_3d_geometry(L):
    """
    Exact verified combinatorial enumeration on L^3 torus (L >= 4):
      - All 3*L^3 plaquettes & edge-to-plaquette incidence
      - All edge-sharing 2-square pairs (planar 1x2 rect + L-bent): 6*3*L^3 = 18*L^3/2?
        Wait: 3*L^3 edges, each in 4 plaquettes -> C(4,2)=6 pairs per edge -> 18*L^3?
        NO! 3*L^3 edges, 6 pairs per edge = 18*L^3 (on L=6: 18*216 = 3888 = 1296 planar + 2592 L-bent!)
      - All chair / Petrie hexagons (4*L^3 = 864 on 6^3)
      - All straight winding-L loops (3*L^2 = 108 on 6^3)
      - All simple winding-(L+2) shapes (30 shapes x 216 = 6480 on 6^3)
      - All simple contractible length-8 shapes grouped into exact Oh orbits (207 shapes, 11 orbits, 44712 loops on 6^3)
      - All single-vertex-touching 2-square pairs (30*L^3 = 6480 on 6^3)
      - 25 feature templates (6 rect + 12 L-bent + 4 chair + 3 wind-L) + EXACT edge-disjointness mask[3, 25, V]!
    """
    V = L * L * L

    def sid(x, y, z):
        return ((x % L) * L + (y % L)) * L + (z % L)

    def coords(s):
        return (s // (L * L), (s // L) % L, s % L)

    def uedge(u, v):
        return (u, v) if u < v else (v, u)

    def step_v(u, code):
        dx, dy, dz = DIRS_3D[code]
        return ((u[0] + dx) % L, (u[1] + dy) % L, (u[2] + dz) % L)

    # 1. Plaquettes and edge->plaquette map
    pl_edges = []
    edge_to_pls = {}
    for x in range(L):
        for y in range(L):
            for z in range(L):
                s = sid(x, y, z)
                for pl, (mu, nu) in enumerate(PL_AX3):
                    pid = s * 3 + pl
                    v0 = (x, y, z)
                    v1 = step_v(v0, 2*mu)
                    v2 = step_v(v1, 2*nu)
                    v3 = step_v(v0, 2*nu)
                    es = frozenset([uedge(v0, v1), uedge(v1, v2), uedge(v2, v3), uedge(v3, v0)])
                    pl_edges.append(es)
                    for e in es:
                        edge_to_pls.setdefault(e, []).append(pid)

    def trace_loop_edges(v0, steps):
        cur = v0
        es = set()
        for c in steps:
            nxt = step_v(cur, c)
            es.add(uedge(cur, nxt))
            cur = nxt
        assert cur == v0, f"Loop not closed! {v0} -> {cur}"
        return frozenset(es)

    def edges_to_steps(e_set, start_v=None):
        adj = {}
        for u, v in e_set:
            adj.setdefault(u, []).append(v)
            adj.setdefault(v, []).append(u)
        v0 = min(adj.keys()) if start_v is None else start_v
        cur = v0
        prev = None
        steps = []
        for _ in range(len(e_set)):
            nxt = adj[cur][0] if adj[cur][0] != prev else adj[cur][1]
            dx = (nxt[0] - cur[0] + L // 2) % L - L // 2
            dy = (nxt[1] - cur[1] + L // 2) % L - L // 2
            dz = (nxt[2] - cur[2] + L // 2) % L - L // 2
            steps.append(DIR_TO_CODE[(dx, dy, dz)])
            prev, cur = cur, nxt
        assert cur == v0
        return v0, steps

    def touched_plaquettes(e_set):
        tps = set()
        for e in e_set:
            for pid in edge_to_pls[e]:
                tps.add(pid)
        return sorted(tps)

    # 2. Edge-sharing 2-square pairs (planar 1x2 + L-bent)
    es_p1, es_p2, es_is_pl, es_s0, es_steps, es_tcnt, es_tpl = [], [], [], [], [], [], []
    seen_es = set()
    for e, pls in edge_to_pls.items():
        assert len(pls) == 4
        for i in range(4):
            for j in range(i + 1, 4):
                p1, p2 = (pls[i], pls[j]) if pls[i] < pls[j] else (pls[j], pls[i])
                if (p1, p2) in seen_es:
                    continue
                seen_es.add((p1, p2))
                perim = pl_edges[p1] ^ pl_edges[p2]
                assert len(perim) == 6
                v0, st = edges_to_steps(perim)
                is_planar = 1 if (p1 % 3 == p2 % 3) else 0
                tps = touched_plaquettes(perim)
                assert len(tps) <= 24
                es_p1.append(p1); es_p2.append(p2); es_is_pl.append(is_planar)
                es_s0.append(sid(*v0))
                es_steps.extend(st)
                es_tcnt.append(len(tps))
                es_tpl.extend(tps + [0] * (24 - len(tps)))

    # 3. Chair / Petrie hexagons (exact 4 per unit 3-cube = 4*V)
    # 4 body diagonals of unit cube [0,1]^3 -> exact 4 Petrie hexagons
    chair_templates = [
        [0, 2, 4, 1, 3, 5],  # +x,+y,+z,-x,-y,-z
        [0, 4, 2, 1, 5, 3],  # +x,+z,+y,-x,-z,-y
        [2, 0, 4, 3, 1, 5],  # +y,+x,+z,-y,-x,-z (wait: check uniqueness!)
        [2, 4, 0, 3, 5, 1],
    ]
    # Better: enumerate ALL length-6 contractible loops at origin via DFS so 100% canonical!
    def shift_edges(e_set, v0):
        return tuple(sorted(uedge(((u[0]-v0[0])%L, (u[1]-v0[1])%L, (u[2]-v0[2])%L),
                                  ((v[0]-v0[0])%L, (v[1]-v0[1])%L, (v[2]-v0[2])%L)) for u, v in e_set))

    oh_ops = [(perm, signs) for perm in itertools.permutations((0,1,2)) for signs in itertools.product((1,-1), repeat=3)]

    def oh_canon(rep):
        best = None
        for perm, signs in oh_ops:
            te = [uedge(tuple((signs[k]*u[perm[k]])%L for k in range(3)),
                        tuple((signs[k]*v[perm[k]])%L for k in range(3))) for u, v in rep]
            verts = {u for e in te for u in e}
            sh = min(shift_edges(te, v0) for v0 in verts)
            if best is None or sh < best:
                best = sh
        return best

    def enum_simple_polygons(length, contractible=True):
        loops = set()
        def dfs(pc, pt, vis, edges, step):
            rem = length - step
            if contractible:
                dist = abs(pc[0]) + abs(pc[1]) + abs(pc[2])
                if dist > rem or (rem - dist) % 2 != 0:
                    return
            else:
                best = 999
                for wx in (-L, 0, L):
                    for wy in (-L, 0, L):
                        for wz in (-L, 0, L):
                            if wx == 0 and wy == 0 and wz == 0:
                                continue
                            d = abs(pc[0]-wx) + abs(pc[1]-wy) + abs(pc[2]-wz)
                            if d < best:
                                best = d
                if best > rem:
                    return
            if step == length:
                if pt == (0,0,0) and ((pc == (0,0,0)) == contractible):
                    loops.add(frozenset(edges))
                return
            for dx, dy, dz in DIRS_3D:
                nc = (pc[0]+dx, pc[1]+dy, pc[2]+dz)
                nt = (nc[0]%L, nc[1]%L, nc[2]%L)
                if step + 1 < length:
                    if nt in vis:
                        continue
                    vis.add(nt)
                    edges.append(uedge(pt, nt))
                    dfs(nc, nt, vis, edges, step + 1)
                    edges.pop()
                    vis.remove(nt)
                else:
                    if nt == (0,0,0):
                        edges.append(uedge(pt, nt))
                        dfs(nc, nt, vis, edges, step + 1)
                        edges.pop()
        dfs((0,0,0), (0,0,0), {(0,0,0)}, [], 0)
        trans_reps = {}
        for e_set in loops:
            verts = {u for e in e_set for u in e}
            best_sh = min(shift_edges(e_set, v0) for v0 in verts)
            if best_sh not in trans_reps:
                stab = sum(1 for v0 in verts if shift_edges(e_set, v0) == shift_edges(e_set, (0,0,0)))
                trans_reps[best_sh] = V // stab
        orbits = {}
        for rep, mult in trans_reps.items():
            c = oh_canon(rep)
            orbits.setdefault(c, []).append((rep, mult))
        sorted_orbs = sorted(orbits.items(), key=lambda kv: (-sum(m for _, m in kv[1]), kv[0]))
        return sorted_orbs

    # Enumerate length-6 contractible -> exact 3 Oh orbits: L-bent (12), rect (6), chair (4)
    orbs6 = enum_simple_polygons(6, True)
    assert len(orbs6) == 3
    rect_reps, lbent_reps, chair_reps = [], [], []
    for c, items in orbs6:
        n_o = len(items)
        if n_o == 12:
            lbent_reps = [rep for rep, _ in items]
        elif n_o == 6:
            rect_reps = [rep for rep, _ in items]
        elif n_o == 4:
            chair_reps = [rep for rep, _ in items]
        else:
            raise ValueError(f"Unexpected length-6 orbit size {n_o}")
    assert len(rect_reps) == 6 and len(lbent_reps) == 12 and len(chair_reps) == 4

    # Chair full list on L^3
    ch_s0, ch_steps, ch_tcnt, ch_tpl = [], [], [], []
    for rep in chair_reps:
        v0, st = edges_to_steps(rep, (0,0,0))
        assert v0 == (0,0,0)
        for x in range(L):
            for y in range(L):
                for z in range(L):
                    es = trace_loop_edges((x, y, z), st)
                    tps = touched_plaquettes(es)
                    ch_s0.append(sid(x, y, z))
                    ch_steps.extend(st)
                    ch_tcnt.append(len(tps))
                    ch_tpl.extend(tps + [0] * (24 - len(tps)))

    # Winding-L straight loops (3*L^2 = 108 on 6^3; L=4 -> 48 on 4^3)
    w6_s0, w6_steps, w6_tcnt, w6_tpl = [], [], [], []
    wind_templates = []
    if L == 6:
        for ax in range(3):
            st = [2 * ax] * 6
            wind_templates.append(st)
            for a in range(L):
                for b_c in range(L):
                    pt = [0, 0, 0]
                    axes = [k for k in range(3) if k != ax]
                    pt[axes[0]] = a; pt[axes[1]] = b_c
                    es = trace_loop_edges(tuple(pt), st)
                    tps = touched_plaquettes(es)
                    w6_s0.append(sid(*pt))
                    w6_steps.extend(st)
                    w6_tcnt.append(len(tps))
                    w6_tpl.extend(tps + [0] * (24 - len(tps)))
    else:
        for ax in range(3):
            wind_templates.append([2 * ax] * 6)  # placeholder for L=4 TI self-test

    # Winding-8 shapes & Contractible n=8 shapes (only needed on L=6; empty on L=4 TI test!)
    w8_steps, c8_steps, c8_orb, c8_orb_info = [], [], [], []
    if L == 6:
        orbs_w8 = enum_simple_polygons(8, False)
        for _, items in orbs_w8:
            for rep, mult in items:
                assert mult == V
                v0, st = edges_to_steps(rep, (0,0,0))
                assert v0 == (0,0,0)
                w8_steps.extend(st)
        orbs_c8 = enum_simple_polygons(8, True)
        assert len(orbs_c8) == 11
        for ob_id, (c, items) in enumerate(orbs_c8):
            # compute bbox for reporting
            v0, st0 = edges_to_steps(c, (0,0,0))
            pts = [(0,0,0)]; cc = (0,0,0)
            for sc in st0:
                dx, dy, dz = DIRS_3D[sc]
                cc = (cc[0]+dx, cc[1]+dy, cc[2]+dz); pts.append(cc)
            bbox = tuple(sorted([max(p[k] for p in pts)-min(p[k] for p in pts) for k in range(3)]))
            c8_orb_info.append({"orbit": ob_id, "n_orient": len(items), "total_loops": len(items)*V, "bbox": list(bbox)})
            for rep, mult in items:
                assert mult == V
                v0, st = edges_to_steps(rep, (0,0,0))
                assert v0 == (0,0,0)
                c8_steps.extend(st)
                c8_orb.append(ob_id)

    # 4. Single-vertex-touching 2-square pairs (exact 30*V = 6480 on 6^3!)
    # Group plaquettes incident on each vertex
    v_to_pls = {}
    for pid, es in enumerate(pl_edges):
        verts = {u for e in es for u in e}
        for v in verts:
            v_to_pls.setdefault(v, []).append(pid)

    vt_v, vt_p1_st, vt_p2_st = [], [], []
    seen_vt = set()
    for v, pls in v_to_pls.items():
        assert len(pls) == 12
        for i in range(12):
            for j in range(i + 1, 12):
                p1, p2 = (pls[i], pls[j]) if pls[i] < pls[j] else (pls[j], pls[i])
                if (p1, p2) in seen_vt:
                    continue
                if not pl_edges[p1].isdisjoint(pl_edges[p2]):
                    continue
                # Check they share ONLY vertex v
                v1 = {u for e in pl_edges[p1] for u in e}
                v2 = {u for e in pl_edges[p2] for u in e}
                if len(v1 & v2) != 1:
                    continue
                seen_vt.add((p1, p2))
                _, st1 = edges_to_steps(pl_edges[p1], v)
                _, st2 = edges_to_steps(pl_edges[p2], v)
                vt_v.append(sid(*v))
                vt_p1_st.extend(st1)
                vt_p2_st.extend(st2)

    # 5. 25 feature templates for exact 3D-DFT 1sq x feat + exact edge-disjoint mask[3, 25, V]
    feat25_steps = []
    feat25_edges0 = []
    for rep in rect_reps + lbent_reps + chair_reps:
        v0, st = edges_to_steps(rep, (0,0,0))
        assert v0 == (0,0,0)
        feat25_steps.extend(st)
        feat25_edges0.append(trace_loop_edges((0,0,0), st))
    for st in wind_templates:
        feat25_steps.extend(st)
        feat25_edges0.append(trace_loop_edges((0,0,0), st) if L == 6 else frozenset())

    mask_disj = np.zeros((3, 25, V), dtype=np.int32)
    for pl in range(3):
        for dx in range(V):
            e_pl = pl_edges[dx * 3 + pl]
            for f in range(25):
                if e_pl.isdisjoint(feat25_edges0[f]):
                    mask_disj[pl, f, dx] = 1

    geom = {
        "L": L, "V": V, "m": 3*V,
        "n_es": len(es_p1),
        "n_rect": sum(es_is_pl),
        "n_lbent": len(es_is_pl) - sum(es_is_pl),
        "n_chair": len(ch_s0),
        "n_w6": len(w6_s0),
        "n_w8_sh": len(w8_steps) // 8,
        "n_c8_sh": len(c8_steps) // 8,
        "c8_orb_info": c8_orb_info,
        "n_vt": len(vt_v),
        "es_p1": np.array(es_p1, dtype=np.int32),
        "es_p2": np.array(es_p2, dtype=np.int32),
        "es_is_pl": np.array(es_is_pl, dtype=np.int32),
        "es_s0": np.array(es_s0, dtype=np.int32),
        "es_steps": np.array(es_steps, dtype=np.int32),
        "es_tcnt": np.array(es_tcnt, dtype=np.int32),
        "es_tpl": np.array(es_tpl, dtype=np.int32),
        "ch_s0": np.array(ch_s0, dtype=np.int32),
        "ch_steps": np.array(ch_steps, dtype=np.int32),
        "ch_tcnt": np.array(ch_tcnt, dtype=np.int32),
        "ch_tpl": np.array(ch_tpl, dtype=np.int32),
        "w6_s0": np.array(w6_s0, dtype=np.int32),
        "w6_steps": np.array(w6_steps, dtype=np.int32),
        "w6_tcnt": np.array(w6_tcnt, dtype=np.int32),
        "w6_tpl": np.array(w6_tpl, dtype=np.int32),
        "w8_steps": np.array(w8_steps, dtype=np.int32) if w8_steps else np.zeros(1, dtype=np.int32),
        "c8_steps": np.array(c8_steps, dtype=np.int32) if c8_steps else np.zeros(1, dtype=np.int32),
        "c8_orb": np.array(c8_orb, dtype=np.int32) if c8_orb else np.zeros(1, dtype=np.int32),
        "vt_v": np.array(vt_v, dtype=np.int32),
        "vt_p1_st": np.array(vt_p1_st, dtype=np.int32),
        "vt_p2_st": np.array(vt_p2_st, dtype=np.int32),
        "feat25_steps": np.array(feat25_steps, dtype=np.int32),
        "mask_disj": mask_disj,
    }
    return geom


# ==================== Worker functions (spawn-safe) ====================
_LIB1 = None
_LIB2 = None
_GEOM_CACHE = {}

def _get_lib1():
    global _LIB1
    if _LIB1 is None:
        lib = ctypes.CDLL(SO_EXP1)
        i_p = ctypes.POINTER(ctypes.c_int)
        d_p = ctypes.POINTER(ctypes.c_double)
        lib.run_wave60_open_chain.argtypes = [
            ctypes.c_int, ctypes.c_int, ctypes.c_double, ctypes.c_double, ctypes.c_double,
            ctypes.c_int, ctypes.c_int, ctypes.c_int, ctypes.c_uint64, ctypes.c_int,
            ctypes.c_int, i_p, i_p, i_p, i_p, i_p, i_p, i_p,
            ctypes.c_int, i_p, i_p, i_p, i_p,
            ctypes.c_int, i_p, i_p, i_p, i_p,
            ctypes.c_int, i_p,
            ctypes.c_int, i_p, i_p,
            ctypes.c_int, i_p, i_p, i_p,
            i_p,
            d_p, d_p, d_p, d_p, d_p
        ]
        lib.run_wave60_ti_chain.argtypes = [
            ctypes.c_int, ctypes.c_int, ctypes.c_double, ctypes.c_double,
            ctypes.c_int, ctypes.c_int, ctypes.c_int, ctypes.c_uint64, ctypes.c_int, d_p
        ]
        lib.test_wave60_dft_vs_bruteforce.argtypes = [ctypes.c_int, ctypes.c_uint64, d_p]
        lib.test_wave60_gauge_inv.argtypes = [
            ctypes.c_int, ctypes.c_int, ctypes.c_uint64,
            ctypes.c_int, i_p, i_p, i_p, i_p,
            ctypes.c_int, i_p, i_p, i_p, d_p
        ]
        _LIB1 = lib
    return _LIB1


def _get_lib2():
    global _LIB2
    if _LIB2 is None:
        lib = ctypes.CDLL(SO_EXP2)
        i_p = ctypes.POINTER(ctypes.c_int)
        d_p = ctypes.POINTER(ctypes.c_double)
        lib.st60_nl_verify_symmetry.argtypes = [ctypes.c_int, i_p, i_p]
        lib.run_sd19_bare_test.argtypes = [
            ctypes.c_int, ctypes.c_int, ctypes.c_double, ctypes.c_uint64,
            ctypes.c_int, ctypes.c_int, ctypes.c_int, d_p, d_p, d_p
        ]
        lib.run_wave60_exp2_chain.argtypes = [
            ctypes.c_int, ctypes.c_double, ctypes.c_uint64,
            ctypes.c_int, ctypes.c_int, ctypes.c_int,
            ctypes.c_double, ctypes.c_double, ctypes.c_double, ctypes.c_double,
            d_p, d_p, d_p
        ]
        _LIB2 = lib
    return _LIB2


def _get_geom(L):
    if L not in _GEOM_CACHE:
        _GEOM_CACHE[L] = build_3d_geometry(L)
    return _GEOM_CACHE[L]


def _ptr_i(arr): return arr.ctypes.data_as(ctypes.POINTER(ctypes.c_int))
def _ptr_d(arr): return arr.ctypes.data_as(ctypes.POINTER(ctypes.c_double))


def worker_open_chain(args):
    L, grp, b, n_therm, n_meas, n_skip, seed, ordered = args
    lib = _get_lib1()
    g = _get_geom(L)
    u1, c2 = char_coeffs(grp, b)
    V = g["V"]
    out_sc = np.zeros(96, dtype=np.float64)
    out_c8u = np.zeros(11, dtype=np.float64)
    out_c8v = np.zeros(11, dtype=np.float64)
    out_du = np.zeros(3 * 25 * V, dtype=np.float64)
    out_dv = np.zeros(3 * 25 * V, dtype=np.float64)
    lib.run_wave60_open_chain(
        L, grp, b, u1, c2, n_therm, n_meas, n_skip, seed, ordered,
        g["n_es"], _ptr_i(g["es_p1"]), _ptr_i(g["es_p2"]), _ptr_i(g["es_is_pl"]),
        _ptr_i(g["es_s0"]), _ptr_i(g["es_steps"]), _ptr_i(g["es_tcnt"]), _ptr_i(g["es_tpl"]),
        g["n_chair"], _ptr_i(g["ch_s0"]), _ptr_i(g["ch_steps"]), _ptr_i(g["ch_tcnt"]), _ptr_i(g["ch_tpl"]),
        g["n_w6"], _ptr_i(g["w6_s0"]), _ptr_i(g["w6_steps"]), _ptr_i(g["w6_tcnt"]), _ptr_i(g["w6_tpl"]),
        g["n_w8_sh"], _ptr_i(g["w8_steps"]),
        g["n_c8_sh"], _ptr_i(g["c8_steps"]), _ptr_i(g["c8_orb"]),
        g["n_vt"], _ptr_i(g["vt_v"]), _ptr_i(g["vt_p1_st"]), _ptr_i(g["vt_p2_st"]),
        _ptr_i(g["feat25_steps"]),
        _ptr_d(out_sc), _ptr_d(out_c8u), _ptr_d(out_c8v), _ptr_d(out_du), _ptr_d(out_dv)
    )
    return out_sc, out_c8u, out_c8v, out_du, out_dv


def worker_ti_chain(args):
    L, grp, b, s_close, n_therm, n_meas, n_skip, seed, ordered = args
    lib = _get_lib1()
    out = np.zeros(3, dtype=np.float64)
    lib.run_wave60_ti_chain(L, grp, b, s_close, n_therm, n_meas, n_skip, seed, ordered, _ptr_d(out))
    return out


def worker_bare_sd19(args):
    grp, L, b, seed, n_therm, n_meas, n_sep = args
    lib = _get_lib2()
    G_b = np.zeros(361, dtype=np.float64)
    v_b = np.zeros(19, dtype=np.float64)
    c_b = np.zeros(16, dtype=np.float64)
    lib.run_sd19_bare_test(grp, L, b, seed, n_therm, n_meas, n_sep, _ptr_d(G_b), _ptr_d(v_b), _ptr_d(c_b))
    return G_b.reshape(19, 19), v_b, c_b


def worker_exp2_chain(args):
    grp, b, seed, n_therm, n_meas, n_sep, tb1s, tb1t, tb2s, tb2t = args
    lib = _get_lib2()
    G_out = np.zeros(2 * 361, dtype=np.float64)
    v_out = np.zeros(2 * 19, dtype=np.float64)
    c_out = np.zeros(3 * 16, dtype=np.float64)
    lib.run_wave60_exp2_chain(
        grp, b, seed, n_therm, n_meas, n_sep, tb1s, tb1t, tb2s, tb2t,
        _ptr_d(G_out), _ptr_d(v_out), _ptr_d(c_out)
    )
    return G_out.reshape(2, 19, 19), v_out.reshape(2, 19), c_out.reshape(3, 16)


# ==================== Statistical Helpers (Exact Zero-Bias U-Stat + Jackknife) ====================
def mean_se(arr):
    a = np.asarray(arr, dtype=np.float64)
    if len(a) <= 1:
        return [float(np.mean(a)), 0.0]
    return [float(np.mean(a)), float(np.std(a, ddof=1) / math.sqrt(len(a)))]


def ustat_sq_over_D_jk(v_chains, D_chains):
    """
    Exact zero-bias U-statistic for E[v]^2 / E[D] across C independent chains,
    with exact leave-one-out jackknife SE!
    v_chains: shape (C,) or (C, ...)
    D_chains: shape (C,)
    """
    v = np.asarray(v_chains, dtype=np.float64)
    D = np.asarray(D_chains, dtype=np.float64)
    C = len(D)

    def est(vv, DD):
        n = len(DD)
        sv = np.sum(vv, axis=0)
        sv2 = np.sum(vv * vv, axis=0)
        v2_u = (sv * sv - sv2) / (n * (n - 1))
        return v2_u / np.mean(DD)

    full = est(v, D)
    jks = []
    for i in range(C):
        mask = np.ones(C, dtype=bool)
        mask[i] = False
        jks.append(est(v[mask], D[mask]))
    jks = np.array(jks)
    se = np.sqrt((C - 1.0) / C * np.sum((jks - np.mean(jks, axis=0)) ** 2, axis=0))
    return full, se


def sector_uncent_and_Pproj(u_chains, v_chains, D_chains, mult_v, weight):
    """
    Returns dict with exact uncentered [mean, se] and exact zero-bias P_perp-projected [mean, se]
    in raw A = H^2/Z_2 units!
    u_chains: per-chain raw sum over all mult_v features (before weight)
    v_chains: per-chain mean <Psi, Vxi> per feature (all mult_v features in same Oh orbit!)
    """
    u = np.asarray(u_chains, dtype=np.float64) * weight
    v = np.asarray(v_chains, dtype=np.float64)
    D = np.asarray(D_chains, dtype=np.float64)
    C = len(D)

    def est_P(uu, vv, DD):
        n = len(DD)
        sv = np.sum(vv)
        sv2 = np.sum(vv * vv)
        v2_u = (sv * sv - sv2) / (n * (n - 1))
        return np.mean(uu) - weight * mult_v * v2_u / np.mean(DD)

    p_full = est_P(u, v, D)
    jks = np.array([est_P(np.delete(u, i), np.delete(v, i), np.delete(D, i)) for i in range(C)])
    p_se = float(math.sqrt((C - 1.0) / C * float(np.sum((jks - np.mean(jks)) ** 2))))
    return {
        "uncent": mean_se(u),
        "P_proj": [float(p_full), p_se],
    }


def analyze_dft_1sq_x_feat(du_chains, dv_chains, D_chains, mask_slice, f_start, f_end, mult_site, weight):
    """
    Exact 3D-DFT 1sq x feat analysis across C independent chains:
      du_chains: (C, 3, 25, V)
      dv_chains: (C, 3, 25, V)
      mask_slice: (3, n_f, V) binary edge-disjointness mask
    Returns exact uncentered [m, se], exact zero-bias P_perp-projected [m, se], and exact pair count!
    """
    C = len(D_chains)
    du = du_chains[:, :, f_start:f_end, :]  # (C, 3, nf, V)
    dv = dv_chains[:, :, f_start:f_end, :]
    m = mask_slice.astype(np.float64)
    n_pairs = int(round(float(np.sum(m)) * mult_site))

    # Per-chain uncentered total: weight * mult_site * sum_{mask==1} du
    u_ch = weight * mult_site * np.sum(du * m[None, :, :, :], axis=(1, 2, 3))

    # Zero-bias U-stat for sum_{mask==1} E[dv]^2 / D with exact jackknife SE
    def est_P(uu, dvv, DD):
        n = len(DD)
        s1 = np.sum(dvv, axis=0)
        s2 = np.sum(dvv * dvv, axis=0)
        v2_u = (s1 * s1 - s2) / (n * (n - 1))
        vac_sub = weight * mult_site * float(np.sum(v2_u * m)) / float(np.mean(DD))
        return float(np.mean(uu)) - vac_sub

    p_full = est_P(u_ch, dv, D_chains)
    jks = np.array([est_P(np.delete(u_ch, i), np.delete(dv, i, axis=0), np.delete(D_chains, i)) for i in range(C)])
    p_se = float(math.sqrt((C - 1.0) / C * float(np.sum((jks - np.mean(jks)) ** 2))))
    return {
        "n_pairs": n_pairs,
        "uncent": mean_se(u_ch),
        "P_proj": [float(p_full), p_se],
    }


def analyze_exp1_point(pool, tag, L, grp, b, n_ch_open, n_meas_open, n_ch_ti, n_meas_ti, seed_base, ordered):
    t0 = time.time()
    g = _get_geom(L)
    u1, c2 = char_coeffs(grp, b)
    V = g["V"]

    # 1. Run open-law chains in parallel
    open_jobs = [
        (L, grp, b, 250, n_meas_open, 2, seed_base + 1000 + c, ordered)
        for c in range(n_ch_open)
    ]
    open_res = list(pool.map(worker_open_chain, open_jobs))
    sc = np.array([r[0] for r in open_res])       # (C, 96)
    c8u = np.array([r[1] for r in open_res])      # (C, 11)
    c8v = np.array([r[2] for r in open_res])      # (C, 11)
    du = np.array([r[3] for r in open_res]).reshape(n_ch_open, 3, 25, V)
    dv = np.array([r[4] for r in open_res]).reshape(n_ch_open, 3, 25, V)

    # 2. Run 8-point Gauss-Legendre Thermodynamic Integration for EXACT Tr(A) = Tr(H^2)/Z_2
    gl_x, gl_w = np.polynomial.legendre.leggauss(8)
    s_nodes = 0.5 * (gl_x + 1.0)
    w_nodes = 0.5 * gl_w
    ti_jobs = []
    for q in range(8):
        for c in range(n_ch_ti):
            ti_jobs.append((L, grp, b, float(s_nodes[q]), 200, n_meas_ti, 2, seed_base + 50000 + q*100 + c, ordered))
    ti_res = np.array(list(pool.map(worker_ti_chain, ti_jobs))).reshape(8, n_ch_ti, 3)

    # Integrate d/ds log Z(s) from s=0 to s=1
    log_TrA = 0.0
    var_log_TrA = 0.0
    ti_diag = []
    m = 3 * V
    for q in range(8):
        sq = float(s_nodes[q])
        wq = float(w_nodes[q])
        vals = ti_res[q, :, 0]
        if grp == 2:
            # Heat-kernel linear mixture: d/ds log Z(s) = m * E_s[(K-1)/(1 + s(K-1))]
            integrand = m * vals
        else:
            u_sb, _ = char_coeffs(grp, sq * b)
            integrand = b * m * (vals - u_sb)
        mn, se = mean_se(integrand)
        log_TrA += wq * mn
        var_log_TrA += (wq * se) ** 2
        ti_diag.append({"s": sq, "w": wq, "dlogZ": [mn, se], "mh_acc": float(np.mean(ti_res[q, :, 2]))})
    se_log_TrA = math.sqrt(var_log_TrA)
    TrA = math.exp(log_TrA)
    TrA_se = TrA * se_log_TrA

    # 3. Assemble ALL sectors in RAW A = H^2/Z_2 units!
    D_ch = sc[:, 0]
    T_ch = sc[:, 1]
    T_exc2_ch = sc[:, 7]
    Tr_EQE_ch = T_ch - T_exc2_ch
    u4 = u1 ** 4
    u6 = u1 ** 6
    u8 = u1 ** 8
    u10 = u1 ** 10
    d_br = u6 * c2
    d_j2sq = c2 ** 4

    # Covered sectors
    C0 = sector_uncent_and_Pproj(np.ones(n_ch_open), sc[:, 2], D_ch, 1, 1.0)
    C1 = sector_uncent_and_Pproj(sc[:, 3], sc[:, 4], D_ch, m, u4)
    C_rect = sector_uncent_and_Pproj(sc[:, 8], sc[:, 9], D_ch, g["n_rect"], u6)
    C_rect["Br_204_sq"] = mean_se(sc[:, 10])
    C_wind6 = sector_uncent_and_Pproj(sc[:, 30], sc[:, 31], D_ch, g["n_w6"], u6)
    C_wind8 = {"uncent": mean_se(sc[:, 34] * u8), "P_proj": mean_se(sc[:, 34] * u8)}  # exact Z2 center orthogonal!

    # B1: L-bent (2592)
    B1_Lbent = sector_uncent_and_Pproj(sc[:, 13], sc[:, 14], D_ch, g["n_lbent"], u6)
    B1_Lbent["Blb_204_sq"] = mean_se(sc[:, 15])

    # B2: Chair (864)
    B2_chair = sector_uncent_and_Pproj(sc[:, 26], sc[:, 27], D_ch, g["n_chair"], u6)

    # B3: j=2 single squares (648)
    B3_j2sq = sector_uncent_and_Pproj(sc[:, 5], sc[:, 6], D_ch, m, d_j2sq)

    # B4: Touching 2-square features
    B4a_br_pl = sector_uncent_and_Pproj(sc[:, 18], sc[:, 19], D_ch, g["n_rect"], d_br)
    B4b_br_lb = sector_uncent_and_Pproj(sc[:, 22], sc[:, 23], D_ch, g["n_lbent"], d_br)
    B4c_vtx = sector_uncent_and_Pproj(sc[:, 36], sc[:, 37], D_ch, g["n_vt"], u8)

    # B5a..d: EXACT 3D-DFT 1sq x feat (r=1)
    mask = g["mask_disj"]
    B5_1sq_rect  = analyze_dft_1sq_x_feat(du, dv, D_ch, mask[:, 0:6, :],   0,  6, V, u10)
    B5_1sq_Lbent = analyze_dft_1sq_x_feat(du, dv, D_ch, mask[:, 6:18, :],  6, 18, V, u10)
    B5_1sq_chair = analyze_dft_1sq_x_feat(du, dv, D_ch, mask[:, 18:22, :], 18, 22, V, u10)
    B5_1sq_wind6 = analyze_dft_1sq_x_feat(du, dv, D_ch, mask[:, 22:25, :], 22, 25, V / L, u10)

    # B5_allr: EXACT ALL-r>=1 square-cloud dressing (BOTH uncentered AND 2-replica exact P_perp-projected!)
    def allr_cloud_stats(u0_ch, v0_ch, cl_u_ch, cl_rep_ch, mult_v, w_feat):
        # Total all-r>=0 uncent = w * (u0 + cl_u); all-r>=1 uncent = w * cl_u
        # Total all-r>=0 P_proj = w*(u0 + cl_u) - w*cl_rep/D
        # Subtract r=0 P_proj to get exact r>=1 P_proj!
        C = len(D_ch)
        u_ge1 = w_feat * cl_u_ch
        def est_P_ge1(u0c, v0c, cluc, clrc, Dc):
            n = len(Dc)
            sv = np.sum(v0c); sv2 = np.sum(v0c * v0c)
            r0_vac = w_feat * mult_v * ((sv*sv - sv2) / (n*(n-1))) / np.mean(Dc)
            allr_vac = w_feat * np.mean(clrc) / np.mean(Dc)
            return w_feat * np.mean(cluc) - (allr_vac - r0_vac)
        p_full = est_P_ge1(u0_ch, v0_ch, cl_u_ch, cl_rep_ch, D_ch)
        jks = np.array([
            est_P_ge1(np.delete(u0_ch, i), np.delete(v0_ch, i), np.delete(cl_u_ch, i),
                      np.delete(cl_rep_ch, i), np.delete(D_ch, i))
            for i in range(C)
        ])
        p_se = float(math.sqrt((C - 1.0) / C * float(np.sum((jks - np.mean(jks)) ** 2))))
        return {"uncent": mean_se(u_ge1), "P_proj": [float(p_full), p_se]}

    B5_allr_rect  = allr_cloud_stats(sc[:, 8],  sc[:, 9],  sc[:, 11], sc[:, 12], g["n_rect"],  u6)
    B5_allr_Lbent = allr_cloud_stats(sc[:, 13], sc[:, 14], sc[:, 16], sc[:, 17], g["n_lbent"], u6)
    B5_allr_chair = allr_cloud_stats(sc[:, 26], sc[:, 27], sc[:, 28], sc[:, 29], g["n_chair"], u6)
    B5_allr_wind6 = allr_cloud_stats(sc[:, 30], sc[:, 31], sc[:, 32], sc[:, 33], g["n_w6"],    u6)
    B5_allr_br_pl = allr_cloud_stats(sc[:, 18], sc[:, 19], sc[:, 20], sc[:, 21], g["n_rect"],  d_br)
    B5_allr_br_lb = allr_cloud_stats(sc[:, 22], sc[:, 23], sc[:, 24], sc[:, 25], g["n_lbent"], d_br)

    # B6: ALL 44,712 simple contractible n=8 loops across all 11 Oh orbits!
    B6_orbits = []
    B6_tot_u = 0.0; B6_tot_u_var = 0.0
    B6_tot_p = 0.0; B6_tot_p_var = 0.0
    if L == 6:
        for ob in range(11):
            mult_ob = g["c8_orb_info"][ob]["total_loops"]
            st_ob = sector_uncent_and_Pproj(c8u[:, ob], c8v[:, ob], D_ch, mult_ob, u8)
            B6_orbits.append({**g["c8_orb_info"][ob], **st_ob})
            B6_tot_u += st_ob["uncent"][0]; B6_tot_u_var += st_ob["uncent"][1] ** 2
            B6_tot_p += st_ob["P_proj"][0]; B6_tot_p_var += st_ob["P_proj"][1] ** 2
    B6_tot = {
        "uncent": [B6_tot_u, math.sqrt(B6_tot_u_var)],
        "P_proj": [B6_tot_p, math.sqrt(B6_tot_p_var)],
        "cloud_ge1_uncent_approx": mean_se(sc[:, 39] * u8),
        "orbits": B6_orbits,
    }

    # Exact Totals & Reconciliation against Thermodynamic Integration Tr(A)!
    D_ms = mean_se(D_ch)
    T_ms = mean_se(T_ch)
    Texc_ms = mean_se(T_exc2_ch)
    TrEQE_ms = mean_se(Tr_EQE_ch)
    Q_exc_over_D = mean_se((Tr_EQE_ch - D_ch) / D_ch)

    Tr_cov_ch = Tr_EQE_ch + sc[:, 8]*u6 + sc[:, 30]*u6 + sc[:, 34]*u8
    Tr_cov_ms = mean_se(Tr_cov_ch)

    B_exact_u = TrA - Tr_cov_ms[0]
    B_exact_u_se = math.hypot(TrA_se, Tr_cov_ms[1])

    # Enumerated B sum (uncentered & P_proj)
    enum_u_items = [
        B1_Lbent["uncent"], B2_chair["uncent"], B3_j2sq["uncent"],
        B4a_br_pl["uncent"], B4b_br_lb["uncent"], B4c_vtx["uncent"],
        B5_allr_rect["uncent"], B5_allr_Lbent["uncent"], B5_allr_chair["uncent"],
        B5_allr_wind6["uncent"], B5_allr_br_pl["uncent"], B5_allr_br_lb["uncent"],
        B6_tot["uncent"], B6_tot["cloud_ge1_uncent_approx"],
    ]
    B_enum_u = sum(x[0] for x in enum_u_items)
    B_enum_u_se = math.sqrt(sum(x[1]**2 for x in enum_u_items))

    enum_p_items = [
        B1_Lbent["P_proj"], B2_chair["P_proj"], B3_j2sq["P_proj"],
        B4a_br_pl["P_proj"], B4b_br_lb["P_proj"], B4c_vtx["P_proj"],
        B5_allr_rect["P_proj"], B5_allr_Lbent["P_proj"], B5_allr_chair["P_proj"],
        B5_allr_wind6["P_proj"], B5_allr_br_pl["P_proj"], B5_allr_br_lb["P_proj"],
        B6_tot["P_proj"],
    ]
    B_enum_p = sum(x[0] for x in enum_p_items)
    B_enum_p_se = math.sqrt(sum(x[1]**2 for x in enum_p_items))

    B7_tail_u = B_exact_u - B_enum_u
    B7_tail_u_se = math.hypot(B_exact_u_se, B_enum_u_se)

    # Full excited spectrum check: (Tr(A) - D) / D
    exc_tot_over_D = (TrA - D_ms[0]) / D_ms[0]
    exc_tot_over_D_se = math.hypot(TrA_se, (TrA / D_ms[0]) * D_ms[1]) / D_ms[0]

    elapsed = time.time() - t0
    print(f"  [{tag:16s}] TrA={TrA:.5f}({TrA_se:.5f}) D={D_ms[0]:.5f} TrEQE={TrEQE_ms[0]:.5f} | "
          f"B_exact={B_exact_u:.5f}({B_exact_u_se:.5f}) B_enum(u/P)=({B_enum_u:.5f}/{B_enum_p:.5f}) "
          f"B7_tail={B7_tail_u:+.5f}({B7_tail_u_se:.5f}) | (TrA-D)/D={exc_tot_over_D:.5f} [{elapsed:.1f}s]", flush=True)

    return {
        "tag": tag, "L": L, "grp": grp, "b": b, "u1": u1, "c2": c2,
        "mh_acc": float(np.mean(sc[:, 40])),
        "TrA_TI": [TrA, TrA_se], "log_TrA_TI": [log_TrA, se_log_TrA], "ti_diag": ti_diag,
        "D": D_ms, "T": T_ms, "T_exc2": Texc_ms, "Tr_EQE": TrEQE_ms,
        "Q_exc_over_D": Q_exc_over_D, "Tr_covered": Tr_cov_ms,
        "exc_total_TrA_minus_D_over_D": [exc_tot_over_D, exc_tot_over_D_se],
        "covered": {"C0": C0, "C1_sq": C1, "C_rect": C_rect, "C_wind6": C_wind6, "C_wind8": C_wind8},
        "B_sectors": {
            "B1_Lbent": B1_Lbent, "B2_chair": B2_chair, "B3_j2_sq": B3_j2sq,
            "B4a_bridge_planar": B4a_br_pl, "B4b_bridge_Lbent": B4b_br_lb, "B4c_vtx_orth": B4c_vtx,
            "B5_1sq_x_rect_dft": B5_1sq_rect, "B5_1sq_x_Lbent_dft": B5_1sq_Lbent,
            "B5_1sq_x_chair_dft": B5_1sq_chair, "B5_1sq_x_wind6_dft": B5_1sq_wind6,
            "B5_allr_rect": B5_allr_rect, "B5_allr_Lbent": B5_allr_Lbent,
            "B5_allr_chair": B5_allr_chair, "B5_allr_wind6": B5_allr_wind6,
            "B5_allr_bridge_pl": B5_allr_br_pl, "B5_allr_bridge_lb": B5_allr_br_lb,
            "B6_n8_contractible": B6_tot,
        },
        "B_summary": {
            "B_exact_uncent": [B_exact_u, B_exact_u_se],
            "B_enum_uncent": [B_enum_u, B_enum_u_se],
            "B_enum_P_proj": [B_enum_p, B_enum_p_se],
            "B7_tail_uncent": [B7_tail_u, B7_tail_u_se],
        },
    }


# ==================== Exp 2 SD19 Linear Solver ====================
def solve_sd19_models(G_chains, v_chains):
    """
    Side-by-side comparison on the EXACT SAME 19-op (G, v) chains:
      0..1: 1x1_sp, 1x1_tm; 2..3: adj_sp, adj_tm; 4..5: rect_sp, rect_tm;
      6: Lbent; 7: chair; 8: 2x2; 9: j3; 10: 1x3;
      11..14: nl_raw(d=1..4)  [uncentered defect per neighbor]
      15..18: nl_cent(d=1..4) [plane-centered orthogonalized per neighbor]
    Returns exact chain-averaged fits + SEs for:
      1. fit4_iso + nl_raw(d=1..4) [reproduces Wave 59 anisotropy proxy!]
      2. fit7_aniso + nl_raw(d=1..4) [removes anisotropy, tests mean-field collinearity]
      3. fit7_aniso + nl_cent(d=1..4) [100% orthogonalized: ind AND jnt!]
    """
    C = len(G_chains)
    # Build projection matrices for isotropic fit4 (4 ops) and anisotropic fit7 (7 ops)
    # P_iso4: combines (0+1), (2+3), (4+5), (6)
    P_iso4 = np.zeros((4, 19))
    P_iso4[0, 0] = P_iso4[0, 1] = 1.0
    P_iso4[1, 2] = P_iso4[1, 3] = 1.0
    P_iso4[2, 4] = P_iso4[2, 5] = 1.0
    P_iso4[3, 6] = 1.0

    # P_aniso7: keeps 0, 1, 2, 3, 4, 5, 6 separately
    P_aniso7 = np.zeros((7, 19))
    for i in range(7):
        P_aniso7[i, i] = 1.0

    def fit_subspace(P_mat, extra_cols):
        # Augment P_mat with unit rows for each col in extra_cols
        rows = [P_mat]
        for col in extra_cols:
            r = np.zeros((1, 19)); r[0, col] = 1.0
            rows.append(r)
        P = np.vstack(rows)
        betas = []
        res_all = []
        for c in range(C):
            Gp = P @ G_chains[c] @ P.T
            vp = P @ v_chains[c]
            bc = np.linalg.solve(Gp, vp)
            betas.append(bc)
            # Full 19-op residual: (G @ P^T @ bc - v) / diag(G)^0.5? Use standard |G b - v| / |v| or |G b - v| / (1x1 scale)
            b19 = P.T @ bc
            r19 = G_chains[c] @ b19 - v_chains[c]
            # Normalize each equation a by sqrt(G[a,a] * v_scale) -> dimensionless residual r_a / sqrt(G_aa * (b^T G b))
            norm_b = math.sqrt(max(float(bc @ Gp @ bc), 1e-15))
            dG = np.sqrt(np.maximum(np.diag(G_chains[c]), 1e-15))
            res_all.append(r19 / (dG * norm_b))
        return np.array(betas), np.array(res_all)

    # 1. Baseline fit7_aniso (no nl) -> inspect dimensionless residuals on nl_raw(11..14) vs nl_cent(15..18)!
    b7, res7 = fit_subspace(P_aniso7, [])
    b4, res4 = fit_subspace(P_iso4, [])

    # 2. fit4_iso + nl_raw(d=1..4) jointly & individually
    b_iso_raw_jnt, _ = fit_subspace(P_iso4, [11, 12, 13, 14])
    b_iso_raw_ind = [fit_subspace(P_iso4, [11 + d])[0][:, -1] for d in range(4)]

    # 3. fit7_aniso + nl_raw(d=1..4) jointly & individually
    b_aniso_raw_jnt, _ = fit_subspace(P_aniso7, [11, 12, 13, 14])
    b_aniso_raw_ind = [fit_subspace(P_aniso7, [11 + d])[0][:, -1] for d in range(4)]

    # 4. fit7_aniso + nl_cent(d=1..4) jointly & individually (100% ORTHOGONALIZED!)
    b_aniso_cent_jnt, _ = fit_subspace(P_aniso7, [15, 16, 17, 18])
    b_aniso_cent_ind = [fit_subspace(P_aniso7, [15 + d])[0][:, -1] for d in range(4)]

    return {
        "fit4_res_nl_raw":  [mean_se(res4[:, 11 + d]) for d in range(4)],
        "fit4_res_nl_cent": [mean_se(res4[:, 15 + d]) for d in range(4)],
        "fit7_res_nl_raw":  [mean_se(res7[:, 11 + d]) for d in range(4)],
        "fit7_res_nl_cent": [mean_se(res7[:, 15 + d]) for d in range(4)],
        "iso4_nl_raw_ind":  [mean_se(b_iso_raw_ind[d]) for d in range(4)],
        "iso4_nl_raw_jnt":  [mean_se(b_iso_raw_jnt[:, 4 + d]) for d in range(4)],
        "aniso7_nl_raw_ind":  [mean_se(b_aniso_raw_ind[d]) for d in range(4)],
        "aniso7_nl_raw_jnt":  [mean_se(b_aniso_raw_jnt[:, 7 + d]) for d in range(4)],
        "aniso7_nl_cent_ind": [mean_se(b_aniso_cent_ind[d]) for d in range(4)],
        "aniso7_nl_cent_jnt": [mean_se(b_aniso_cent_jnt[:, 7 + d]) for d in range(4)],
        "fit7_b1x1_sp_tm": [mean_se(b7[:, 0]), mean_se(b7[:, 1])],
    }


def main():
    t_start = time.time()
    print("=" * 105, flush=True)
    print("WAVE 60 MECHANISM DISCOVERY LAB (12-CORE spawn C-MC, STRICTLY EMPIRICAL DIAGNOSTIC)", flush=True)
    print("=" * 105, flush=True)

    ctx = mp.get_context("spawn")
    st_res = {}

    with ProcessPoolExecutor(max_workers=12, mp_context=ctx) as pool:
        # ==================== PHASE 0: IRONCLAD SELF-TESTS ====================
        print("\n[PHASE 0] Running ironclad self-tests...", flush=True)
        g6 = _get_geom(6)
        lib1 = _get_lib1()
        lib2 = _get_lib2()

        # ST1_ENUM: verify exact 6^3 counts!
        m6 = g6["mask_disj"]
        n_1sq_rect  = int(np.sum(m6[:, 0:6, :])) * 216
        n_1sq_Lbent = int(np.sum(m6[:, 6:18, :])) * 216
        n_1sq_chair = int(np.sum(m6[:, 18:22, :])) * 216
        n_1sq_wind6 = int(np.sum(m6[:, 22:25, :])) * 36
        ok_enum = (
            g6["n_rect"] == 1296 and g6["n_lbent"] == 2592 and g6["n_chair"] == 864 and
            g6["n_w6"] == 108 and g6["n_w8_sh"] * 216 == 6480 and
            g6["n_c8_sh"] * 216 == 44712 and g6["n_vt"] == 6480 and
            n_1sq_wind6 == 108 * 624
        )
        st_res["ST1_ENUM"] = {
            "pass": ok_enum,
            "counts": {
                "sq": 648, "rect": g6["n_rect"], "Lbent": g6["n_lbent"], "chair": g6["n_chair"],
                "wind6": g6["n_w6"], "wind8": g6["n_w8_sh"]*216, "c8_tot": g6["n_c8_sh"]*216,
                "vtx_touch": g6["n_vt"], "1sq_x_rect": n_1sq_rect, "1sq_x_Lbent": n_1sq_Lbent,
                "1sq_x_chair": n_1sq_chair, "1sq_x_wind6": n_1sq_wind6,
            }
        }
        print(f"  ST1_ENUM: pass={ok_enum} | 1sqx(rect,Lb,ch,w6)=({n_1sq_rect},{n_1sq_Lbent},{n_1sq_chair},{n_1sq_wind6})", flush=True)

        # ST1_DFT: 3D-DFT vs brute force on L=6
        dft_err = ctypes.c_double(0.0)
        lib1.test_wave60_dft_vs_bruteforce(6, 12345, ctypes.byref(dft_err))
        st_res["ST1_DFT_EXACT"] = {"pass": dft_err.value < 1e-13, "max_err": dft_err.value}
        print(f"  ST1_DFT_EXACT (L=6): max_err = {dft_err.value:.3e} -> pass={dft_err.value < 1e-13}", flush=True)

        # ST1_GAUGE: gauge invariance SU(2) & U(1)
        g_err_su2 = ctypes.c_double(0.0); g_err_u1 = ctypes.c_double(0.0)
        lib1.test_wave60_gauge_inv(6, 0, 777, g6["n_es"], _ptr_i(g6["es_p1"]), _ptr_i(g6["es_p2"]),
                                   _ptr_i(g6["es_s0"]), _ptr_i(g6["es_steps"]),
                                   g6["n_vt"], _ptr_i(g6["vt_v"]), _ptr_i(g6["vt_p1_st"]), _ptr_i(g6["vt_p2_st"]),
                                   ctypes.byref(g_err_su2))
        lib1.test_wave60_gauge_inv(6, 1, 778, g6["n_es"], _ptr_i(g6["es_p1"]), _ptr_i(g6["es_p2"]),
                                   _ptr_i(g6["es_s0"]), _ptr_i(g6["es_steps"]),
                                   g6["n_vt"], _ptr_i(g6["vt_v"]), _ptr_i(g6["vt_p1_st"]), _ptr_i(g6["vt_p2_st"]),
                                   ctypes.byref(g_err_u1))
        st_res["ST1_GAUGE"] = {"pass": max(g_err_su2.value, g_err_u1.value) < 1e-13,
                               "su2_err": g_err_su2.value, "u1_err": g_err_u1.value}
        print(f"  ST1_GAUGE: SU2={g_err_su2.value:.3e}, U1={g_err_u1.value:.3e} -> pass={st_res['ST1_GAUGE']['pass']}", flush=True)

        # ST1_HAAR_ORTHO: b=0 exact Haar check on 4^3 for bridge j=2 & vtx_orth orthonormality!
        # At b=0, E[chi_p^2]=1, E[Psi_br^2]=1, E[Psi_vtx^2]=1, E[Psi_vtx * chi_p1 chi_p2]=0!
        # Quick check via 4^3 open chain at b=0 (using T1=0 -> slices uncorrelated, wait: for variance use X0==Y0?
        # Even simpler: check on b=0.45 4^3 BOTH Haar ortho AND Thermodynamic Integration vs exact strong-coupling sum!)
        # Wait: run ST1_TI_EXACT on 4^3 Wilson b=0.45 AND 4^3 HK b_HK=0.50!
        st_ti_w = analyze_exp1_point(pool, "ST_L4_W_b0.45", 4, 0, 0.45, 12, 800, 6, 800, 900000, 0)
        st_ti_hk = analyze_exp1_point(pool, "ST_L4_HK_b0.50", 4, 2, 0.50, 12, 600, 6, 600, 910000, 0)
        # On 4^3 at b=0.45 (u=0.1116, u^4=1.55e-4), Tr(A) - 1 is ~0.00145 and must match Tr_cov + B_enum within 3*SE and < 0.003!
        diff_ti_w = abs(st_ti_w["B_summary"]["B7_tail_uncent"][0])
        se_ti_w = st_ti_w["B_summary"]["B7_tail_uncent"][1]
        diff_ti_hk = abs(st_ti_hk["B_summary"]["B7_tail_uncent"][0])
        se_ti_hk = st_ti_hk["B_summary"]["B7_tail_uncent"][1]
        ok_ti = (diff_ti_w < max(0.0025, 3.0 * se_ti_w) and se_ti_w < 0.004 and
                 diff_ti_hk < max(0.0025, 3.0 * se_ti_hk) and se_ti_hk < 0.004)
        st_res["ST1_TI_EXACT"] = {
            "pass": ok_ti,
            "L4_W045": {"TrA": st_ti_w["TrA_TI"], "Tr_cov_plus_B": st_ti_w["Tr_covered"][0] + st_ti_w["B_summary"]["B_enum_uncent"][0], "diff": diff_ti_w, "se": se_ti_w},
            "L4_HK050": {"TrA": st_ti_hk["TrA_TI"], "Tr_cov_plus_B": st_ti_hk["Tr_covered"][0] + st_ti_hk["B_summary"]["B_enum_uncent"][0], "diff": diff_ti_hk, "se": se_ti_hk},
        }
        print(f"  ST1_TI_EXACT: L4_W045 diff={diff_ti_w:.5f} (se={se_ti_w:.5f}), L4_HK050 diff={diff_ti_hk:.5f} (se={se_ti_hk:.5f}) -> pass={ok_ti}", flush=True)

        # ST2_NL_SYM + ST2_SD19_BARE on 8^4 at b=4.00 (6 parallel chains!)
        ok_s8 = ctypes.c_int(0); cnt8 = (ctypes.c_int * 4)()
        ok_s4 = ctypes.c_int(0); cnt4 = (ctypes.c_int * 4)()
        lib2.st60_nl_verify_symmetry(8, ctypes.byref(ok_s8), cnt8)
        lib2.st60_nl_verify_symmetry(4, ctypes.byref(ok_s4), cnt4)
        bare_out = list(pool.map(worker_bare_sd19, [(0, 8, 4.0, 4242 + c, 40, 25, 2) for c in range(6)]))
        Gs_b = np.array([r[0] for r in bare_out])
        vs_b = np.array([r[1] for r in bare_out])
        cs_b = np.mean([r[2] for r in bare_out], axis=0)
        sd_bare = solve_sd19_models(Gs_b, vs_b)
        b_rec = float(np.mean((vs_b[:, 0] + vs_b[:, 1]) / (Gs_b[:, 0, 0] + 2.0*Gs_b[:, 0, 1] + Gs_b[:, 1, 1])))
        b_rec_f7 = sd_bare["fit7_b1x1_sp_tm"][0][0]
        nl_max_bare = max(abs(x[0]) for x in sd_bare["aniso7_nl_cent_ind"])
        res_max_bare = max(abs(x[0]) for x in sd_bare["fit7_res_nl_cent"])
        ok_sd2 = (ok_s8.value == 1 and ok_s4.value == 1 and abs(b_rec - 4.0) < 0.03 and nl_max_bare < 0.05 and res_max_bare < 0.003)
        st_res["ST2_ORTH_BARE"] = {
            "pass": ok_sd2, "sym_L8": list(cnt8), "sym_L4": list(cnt4),
            "bare_SU2_b4_fit1": b_rec, "bare_SU2_b4_fit7_1x1": b_rec_f7,
            "bare_max_nl_cent_pair": nl_max_bare, "bare_max_res_nl_cent": res_max_bare,
            "bare_cov_sp_d14": list(cs_b[4:8]), "bare_cov_tm_d14": list(cs_b[8:12]),
        }
        print(f"  ST2_ORTH_BARE: sym8={list(cnt8)} sym4={list(cnt4)} b_rec_f1={b_rec:.4f} (f7_1x1={b_rec_f7:.4f}) max_nl_pair={nl_max_bare:.4f} max_res={res_max_bare:.5f} -> pass={ok_sd2}", flush=True)

        all_pass = all(v["pass"] for v in st_res.values())
        assert all_pass, f"PHASE 0 SELF-TEST FAILED: {st_res}"
        print(f"[PHASE 0] ALL_PASS = {all_pass} ({time.time() - t_start:.1f}s)\n", flush=True)

        # ==================== EXP 1: #204 COMPLEMENT B ANATOMY ON 6^3 ====================
        print("=" * 105, flush=True)
        print("EXP 1: COMPLETE SECTOR-BY-SECTOR ANATOMY OF #204's REMAINING COMPLEMENT B ON 6^3", flush=True)
        print("=" * 105, flush=True)
        exp1_specs = [
            ("L6_SU2_W_b1.020",  6, 0, 1.020, 24, 1500, 12, 1200, 100000, 0),
            ("L6_SU2_W_b1.015",  6, 0, 1.015, 12, 1500, 12, 1000, 200000, 0),
            ("L6_SU2_HK_b0.928", 6, 2, 0.928, 12, 1200, 12,  800, 300000, 0),
            ("L6_SU2_HK_b1.000", 6, 2, 1.000, 12, 1200, 12,  800, 400000, 0),
            ("L6_U1_W_b1.020",   6, 1, 1.020, 12, 1200, 12,  800, 500000, 1),
        ]
        exp1_res = {}
        for spec in exp1_specs:
            exp1_res[spec[0]] = analyze_exp1_point(pool, *spec)

        # ==================== EXP 2: ORTHOGONALIZED NON-LOCAL SD & PER-PLANE COV (16^4 -> 8^4 -> 4^4) ====================
        print("\n" + "=" * 105, flush=True)
        print("EXP 2: ORTHOGONALIZED NON-LOCAL SD (fit4+raw vs fit7+raw vs fit7+cent) & PER-PLANE COV (d=1..4)", flush=True)
        print("=" * 105, flush=True)
        # Exact pre-measured tau_bar_sp, tau_bar_tm from Wave 59 (zero in-sample centering bias!)
        tbar_table = {
            ("SU2", 3.0):     (0.6829, 0.6028, 0.6239, 0.5373),
            ("SU2", 4.0):     (0.7817, 0.7165, 0.7483, 0.6768),
            ("SU2", 6.0):     (0.8620, 0.8149, 0.8377, 0.7848),
            ("U1", 3.0):      (0.9125, 0.8799, 0.9103, 0.8765),
            ("U1", 4.0):      (0.9350, 0.9099, 0.9333, 0.9062),
            ("U1", 6.0):      (0.9570, 0.9399, 0.9559, 0.9379),
            ("TRUE_O2", 3.0): (0.9124, 0.8800, 0.9102, 0.8758),
            ("TRUE_O2", 4.0): (0.9350, 0.9099, 0.9332, 0.9067),
            ("TRUE_O2", 6.0): (0.9569, 0.9398, 0.9560, 0.9384),
        }
        exp2_specs = [
            ("SU2", 0, 3.0), ("SU2", 0, 4.0), ("SU2", 0, 6.0),
            ("U1",  1, 3.0), ("U1",  1, 4.0), ("U1",  1, 6.0),
            ("TRUE_O2", 2, 3.0), ("TRUE_O2", 2, 4.0), ("TRUE_O2", 2, 6.0),
        ]
        exp2_res = {}
        for idx, (gname, grp, b) in enumerate(exp2_specs):
            t0 = time.time()
            tb1s, tb1t, tb2s, tb2t = tbar_table[(gname, b)]
            jobs = [
                (grp, b, 700000 + idx*100 + c, 60, 20, 3, tb1s, tb1t, tb2s, tb2t)
                for c in range(12)
            ]
            out = list(pool.map(worker_exp2_chain, jobs))
            Gs = np.array([r[0] for r in out])  # (12, 2, 19, 19)
            vs = np.array([r[1] for r in out])  # (12, 2, 19)
            cs = np.array([r[2] for r in out])  # (12, 3, 16)

            sd_j1 = solve_sd19_models(Gs[:, 0], vs[:, 0])
            sd_j2 = solve_sd19_models(Gs[:, 1], vs[:, 1])

            cov_lv = {}
            for lv, nm in enumerate(["j0_16x4", "j1_8x4", "j2_4x4"]):
                c_lv = cs[:, lv, :]  # (12, 16)
                cov_lv[nm] = {
                    "pf_sp": mean_se(c_lv[:, 0]), "pf_tm": mean_se(c_lv[:, 1]),
                    "var_sp": mean_se(c_lv[:, 2]), "var_tm": mean_se(c_lv[:, 3]),
                    "cov_sp_d14": [mean_se(c_lv[:, 4 + d]) for d in range(4)],
                    "cov_tm_d14": [mean_se(c_lv[:, 8 + d]) for d in range(4)],
                    "cov_raw_d14": [mean_se(c_lv[:, 12 + d]) for d in range(4)],
                }

            key = f"{gname}_b{b:.2f}"
            exp2_res[key] = {"group": gname, "b": b, "sd_j1_8x4": sd_j1, "sd_j2_4x4": sd_j2, "per_plane_cov": cov_lv}
            c1s = cov_lv["j1_8x4"]["cov_sp_d14"]
            c1t = cov_lv["j1_8x4"]["cov_tm_d14"]
            r_iso = [x[0] for x in sd_j1["iso4_nl_raw_jnt"]]
            r_ani = [x[0] for x in sd_j1["aniso7_nl_raw_jnt"]]
            r_cnt = [x[0] for x in sd_j1["aniso7_nl_cent_jnt"]]
            print(f"  [{key:13s}] j1 nl_jnt: iso4+raw=({r_iso[0]:+.2f},{r_iso[1]:+.2f},{r_iso[2]:+.2f},{r_iso[3]:+.2f}) | "
                  f"aniso7+raw=({r_ani[0]:+.2f},{r_ani[1]:+.2f},{r_ani[2]:+.2f},{r_ani[3]:+.2f}) | "
                  f"aniso7+CENT=({r_cnt[0]:+.3f},{r_cnt[1]:+.3f},{r_cnt[2]:+.3f},{r_cnt[3]:+.3f}) | "
                  f"Cov_sp(d1..4)=({c1s[0][0]:+.2e},{c1s[1][0]:+.2e},{c1s[2][0]:+.2e},{c1s[3][0]:+.2e}) [{time.time()-t0:.1f}s]",
                  flush=True)

    total_s = time.time() - t_start
    out_data = {
        "wave": 60,
        "epistemic_tag": "EMPIRICAL DIAGNOSTIC",
        "total_elapsed_s": total_s,
        "self_tests": st_res,
        "exp1_complement_b_anatomy": exp1_res,
        "exp2_orth_nl_sd_and_per_plane_cov": exp2_res,
    }
    with open(OUT_JSON, "w") as f:
        json.dump(out_data, f, indent=2)
    print(f"\nDONE! Saved {OUT_JSON} in {total_s:.1f} s (ALL_PASS = {all_pass})", flush=True)


if __name__ == "__main__":
    main()
