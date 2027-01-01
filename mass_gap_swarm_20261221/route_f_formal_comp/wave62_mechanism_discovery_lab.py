#!/usr/bin/env python3
"""
wave62_mechanism_discovery_lab.py

WAVE 62 MECHANISM DISCOVERY LAB (12-Core spawn C-MC, Strictly EMPIRICAL DIAGNOSTIC)
Strictly inside /Users/thomasdifiore/unifiedtheory/mass_gap_swarm_20261221/route_f_formal_comp/

EXP 1 — Final-Millimeter THEOREM TARGET Omega* Measurements on 6^3, SU(2), b_W = 1.020:
  1A. Exact single-slice #208 magnetic nu Gram operator norms & absolute position-space row sums
      of B_r (6 planar 1x2 rect + 12 perp L-bent = 18 channels) AND rotated Btilde_r, PLUS exact
      two-slice open-law spectral norms ||B_4||_op, ||B_8||_op, ||B_4 + B_8||_op, and
      ||(1+1/s4)B_4 + (1+1/s8)B_8||_op in #212 units -> directly activating Split-Theorem E113-1!
  1B. Exact mid-degree |k| = 10, 12, 14 spectrum: 25-channel 3D-DFT 2-component non-square pairs
      (1sq x chair, rect x rect, rect x Lbent, Lbent x Lbent, chair x chair, rect x chair, Lbent x chair)
      with exact pair-factorization ratios & 2-replica P_perp projection; representative n = 8, 10, 12
      simple contractible loops with effective step rate w_eff; AND exact #211 4D Hubbard-Stratonovich
      noisy side-link Schatten moments S_3..S_8!

EXP 2 — Millennium Weak-Coupling Bridge: Autonomous Iterated Markovian RG Trajectory
  S^(0) -> S^(1) -> ... -> S^(k) on 8-coupling strictly local manifold aniso7+d1 under #187-#189
  sym27_plane_pin(12, 16/3) (scale-covariant kappa^(k) = (12, 16/3) * beta_eff_tot(k)):
    - Non-Abelian SU(2): b_0 = 3.00, 4.00, 6.00 (iterated up to k = 6..10 into b <= 1.02 gap basin!)
    - KT-1 U(1) (ordered): b_0 = 4.00, 6.00 (k = 0..6)
    - KT-2 TRUE O(2) (ordered, exact s in {0,1}, ZERO Pin(2)): b_0 = 4.00, 6.00 (k = 0..6)
"""
import ctypes
import itertools
import json
import math
import multiprocessing as mp
import os
import time
from concurrent.futures import ProcessPoolExecutor

import numpy as np

BASE_DIR = "/Users/thomasdifiore/unifiedtheory/mass_gap_swarm_20261221/route_f_formal_comp"
SO_EXP1 = os.path.join(BASE_DIR, "_wave62_e113_and_middeg_kernel.so")
SO_EXP2 = os.path.join(BASE_DIR, "_wave62_iterated_rg_kernel.so")
OUT_JSON = os.path.join(BASE_DIR, "wave62_mechanism_discovery_results.json")

DIRS_3D = [(1,0,0), (-1,0,0), (0,1,0), (0,-1,0), (0,0,1), (0,0,-1)]
PL_AXES = [(0,1), (0,2), (1,2)]


def su2_u1(b):
    """Exact I_2(b)/I_1(b) via power series."""
    hx = 0.5 * b; x2 = hx * hx
    t1 = 0.5 * b; s1 = t1
    t2 = 0.5 * x2; s2 = t2
    for k in range(1, 50):
        t1 *= x2 / (k * (k + 1)); s1 += t1
        t2 *= x2 / (k * (k + 2)); s2 += t2
    return s2 / s1


def mean_se(arr):
    a = np.asarray(arr, dtype=np.float64)
    if len(a) <= 1:
        return [float(np.mean(a)), 0.0]
    return [float(np.mean(a)), float(np.std(a, ddof=1) / math.sqrt(len(a)))]


def _pd(a): return a.ctypes.data_as(ctypes.POINTER(ctypes.c_double))
def _pi(a): return a.ctypes.data_as(ctypes.POINTER(ctypes.c_int))


# ==================== Exact 6^3 Combinatorial Geometry Builder ====================
def build_wave62_geometry(L=6):
    V = L**3

    def sid(x, y, z): return (x * L + y) * L + z
    def uedge(u, v): return (u, v) if u < v else (v, u)

    def step_v(v, code):
        dx, dy, dz = DIRS_3D[code]
        return ((v[0]+dx)%L, (v[1]+dy)%L, (v[2]+dz)%L)

    def trace_edges(v0, steps):
        cur = v0; es = set()
        for c in steps:
            nxt = step_v(cur, c); es.add(uedge(cur, nxt)); cur = nxt
        assert cur == v0
        return frozenset(es)

    def edges_to_steps(e_set, start=None):
        adj = {}
        for u, v in e_set:
            adj.setdefault(u, []).append(v)
            adj.setdefault(v, []).append(u)
        v0 = start if start is not None else min(adj.keys())
        cur = v0; prev = None; steps = []
        for _ in range(len(e_set)):
            nbs = sorted(adj[cur])
            nxt = nbs[0] if nbs[0] != prev else nbs[1]
            found = -1
            for code in range(6):
                if step_v(cur, code) == nxt:
                    found = code; break
            assert found >= 0
            steps.append(found); prev = cur; cur = nxt
        assert cur == v0
        return v0, steps

    def shift_edges(e_set, v0):
        return frozenset(uedge(((u[0]-v0[0])%L, (u[1]-v0[1])%L, (u[2]-v0[2])%L),
                               ((v[0]-v0[0])%L, (v[1]-v0[1])%L, (v[2]-v0[2])%L)) for u, v in e_set)

    # All 3*V plaquettes
    pl_edges = []
    pl_coords = []
    edge_to_pls = {}
    for x in range(L):
        for y in range(L):
            for z in range(L):
                for pl, (a, b) in enumerate(PL_AXES):
                    p0 = (x, y, z)
                    pa = step_v(p0, 2*a); pb = step_v(p0, 2*b); pab = step_v(pa, 2*b)
                    es = frozenset([uedge(p0, pa), uedge(pa, pab), uedge(pab, pb), uedge(pb, p0)])
                    pid = len(pl_edges)
                    pl_edges.append(es); pl_coords.append((x, y, z, pl))
                    for e in es: edge_to_pls.setdefault(e, []).append(pid)

    def touched_pls_coords(e_set):
        s = set()
        for e in e_set:
            for pid in edge_to_pls[e]: s.add(pid)
        return sorted([pl_coords[p] for p in s])

    # 1. Exact 6 planar 1x2 rectangles + 12 perpendicular L-bent hexagons (canonical origin reps!)
    seen_es = set()
    rect_map = {}; lb_map = {}
    for e, pls in edge_to_pls.items():
        for i in range(4):
            for j in range(i+1, 4):
                p1, p2 = (pls[i], pls[j]) if pls[i] < pls[j] else (pls[j], pls[i])
                if (p1, p2) in seen_es: continue
                seen_es.add((p1, p2))
                perim = pl_edges[p1] ^ pl_edges[p2]
                verts = {u for ed in perim for u in ed}
                # Canonical translation rep: pick the unique shift minimizing sorted edge tuple
                best_key = None; best_v0 = None
                for v0 in verts:
                    sh = tuple(sorted(shift_edges(perim, v0)))
                    if best_key is None or sh < best_key:
                        best_key = sh; best_v0 = v0
                target = rect_map if (p1 % 3 == p2 % 3) else lb_map
                if best_key not in target:
                    sh_set = shift_edges(perim, best_v0)
                    v_chk, st = edges_to_steps(sh_set, (0,0,0))
                    assert v_chk == (0,0,0)
                    c1 = pl_coords[p1]; c2 = pl_coords[p2]
                    off1 = ((c1[0]-best_v0[0])%L, (c1[1]-best_v0[1])%L, (c1[2]-best_v0[2])%L, c1[3])
                    off2 = ((c2[0]-best_v0[0])%L, (c2[1]-best_v0[1])%L, (c2[2]-best_v0[2])%L, c2[3])
                    tps = touched_pls_coords(sh_set)
                    target[best_key] = (sh_set, st, off1, off2, tps)

    assert len(rect_map) == 6 and len(lb_map) == 12
    rect_list = [rect_map[k] for k in sorted(rect_map.keys())]
    lb_list = [lb_map[k] for k in sorted(lb_map.keys())]
    poly18 = rect_list + lb_list

    poly_steps = []; poly_p1 = []; poly_p2 = []; poly_tcnt = []; poly_tpl = []
    for sh_set, st, off1, off2, tps in poly18:
        assert len(st) == 6 and len(tps) <= 24
        poly_steps.extend(st)
        poly_p1.extend(off1); poly_p2.extend(off2)
        poly_tcnt.append(len(tps))
        for c in tps: poly_tpl.extend(c)
        poly_tpl.extend([0] * (4 * (24 - len(tps))))

    # 2. Exact 4 Petrie chairs via DFS
    def enum_simple_origin(length):
        loops = set()
        def dfs(pc, pt, vis, edges, step):
            rem = length - step
            dist = abs(pc[0]) + abs(pc[1]) + abs(pc[2])
            if dist > rem or (rem - dist) % 2 != 0: return
            if step == length:
                if pt == (0,0,0) and pc == (0,0,0): loops.add(frozenset(edges))
                return
            for dx, dy, dz in DIRS_3D:
                nc = (pc[0]+dx, pc[1]+dy, pc[2]+dz)
                nt = (nc[0]%L, nc[1]%L, nc[2]%L)
                if step + 1 < length:
                    if nt in vis: continue
                    vis.add(nt); edges.append(uedge(pt, nt))
                    dfs(nc, nt, vis, edges, step+1)
                    edges.pop(); vis.remove(nt)
                elif nt == (0,0,0):
                    edges.append(uedge(pt, nt)); dfs(nc, nt, vis, edges, step+1); edges.pop()
        dfs((0,0,0), (0,0,0), {(0,0,0)}, [], 0)
        reps = {}
        for es in loops:
            verts = {u for ed in es for u in ed}
            best = min(tuple(sorted(shift_edges(es, v0))) for v0 in verts)
            if best not in reps:
                reps[best] = frozenset(best)
        return sorted(reps.values(), key=lambda s: tuple(sorted(s)))

    all6 = enum_simple_origin(6)
    rect_lb_sets = {x[0] for x in poly18}
    chair_sets = [s for s in all6 if s not in rect_lb_sets]
    assert len(chair_sets) == 4
    ch4_tcnt = []; ch4_tpl = []; ch4_steps = []
    for cs in chair_sets:
        v_chk, st = edges_to_steps(cs, (0,0,0))
        assert v_chk == (0,0,0)
        ch4_steps.append(st)
        tps = touched_pls_coords(cs)
        assert len(tps) <= 24
        ch4_tcnt.append(len(tps))
        for c in tps: ch4_tpl.extend(c)
        ch4_tpl.extend([0] * (4 * (24 - len(tps))))

    # 3. Exact 25 base channels (3 sq + 6 rect + 12 Lbent + 4 chair) + exact 25x25xV edge-disjointness mask!
    ch25_edges = []
    ch25_lens = []
    ch25_steps = []
    for pl, (a, b) in enumerate(PL_AXES):
        st = [2*a, 2*b, 2*a+1, 2*b+1]
        ch25_edges.append(trace_edges((0,0,0), st))
        ch25_lens.append(4); ch25_steps.extend(st + [0, 0])
    for sh_set, st, _, _, _ in poly18:
        ch25_edges.append(sh_set); ch25_lens.append(6); ch25_steps.extend(st)
    for cs, st in zip(chair_sets, ch4_steps):
        ch25_edges.append(cs); ch25_lens.append(6); ch25_steps.extend(st)
    assert len(ch25_edges) == 25

    mask25 = np.zeros((25, 25, L, L, L), dtype=np.uint8)
    for b_ch in range(25):
        eb0 = ch25_edges[b_ch]
        for dx in range(L):
            for dy in range(L):
                for dz in range(L):
                    eb_sh = frozenset(uedge(((u[0]+dx)%L, (u[1]+dy)%L, (u[2]+dz)%L),
                                            ((v[0]+dx)%L, (v[1]+dy)%L, (v[2]+dz)%L)) for u, v in eb0)
                    for a_ch in range(25):
                        if ch25_edges[a_ch].isdisjoint(eb_sh):
                            mask25[a_ch, b_ch, dx, dy, dz] = 1

    # Verify known Wave 60 exact pair counts!
    assert int(np.sum(mask25[0:3, 3:9])) * V == 813888
    assert int(np.sum(mask25[0:3, 9:21])) * V == 1632960
    assert int(np.sum(mask25[0:3, 21:25])) * V == 544320

    # 4. Exact representative n = 8, 10, 12 simple contractible loops (with exact Oh orbit sizes!)
    oh_ops = [(perm, signs) for perm in itertools.permutations((0,1,2)) for signs in itertools.product((1,-1), repeat=3)]
    def oh_orbit_count(e_set):
        seen = set()
        for perm, signs in oh_ops:
            te = frozenset(uedge(tuple((signs[k]*u[perm[k]])%L for k in range(3)),
                                 tuple((signs[k]*v[perm[k]])%L for k in range(3))) for u, v in e_set)
            verts = {u for ed in te for u in ed}
            best = min(tuple(sorted(shift_edges(te, v0))) for v0 in verts)
            seen.add(best)
        return len(seen) * V

    # Steps encoding: 0:+x, 1:-x, 2:+y, 3:-y, 4:+z, 5:-z
    rep_defs = [
        ("n8_1x3",       [0, 0, 0, 2, 1, 1, 1, 3]),
        ("n8_2x2",       [0, 0, 2, 2, 1, 1, 3, 3]),
        ("n10_1x4",      [0, 0, 0, 0, 2, 1, 1, 1, 1, 3]),
        ("n10_2x3",      [0, 0, 0, 2, 2, 1, 1, 1, 3, 3]),
        ("n10_np_stair", [0, 0, 2, 4, 1, 3, 1, 5]), # Wait: length 8; make exact simple 10-cycle below!
    ]
    # Exact simple 3D nonplanar 10-cycle (3-square L+step: (0,0,0)->(2,0,0)->(2,1,0)->(2,1,1)->(1,1,1)->(1,2,1)->(0,2,1)->(0,2,0)->(0,0,0) = 10? Check!)
    # Cleaner: 3 edge-sharing squares (xy at (0,0,0), xz at (1,0,0)? Let's take symmetric diff of 3 squares!)
    # pA = xy at (0,0,0), pB = xy at (1,0,0), pC = xz at (1,1,0) -> shares edge (1,1,0)-(2,1,0) with pB!
    # Check perimeter: pA ^ pB is 1x2 rect in xy (len 6); ^ pC replaces 1 edge with 3 -> len 8!
    # For len 10: take 4 edge-sharing squares in 3D: pA=xy(0,0,0), pB=xy(1,0,0), pC=xz(1,1,0), pD=yz(2,1,0)?
    # Even simpler: pA=xy(0,0,0), pB=xy(1,0,0), pC=xy(2,0,0) [len 8 planar 1x3] ^ pD=xz(2,1,0) [shares 1 edge -> len 10 nonplanar!]
    def sq_e(x, y, z, pl):
        return pl_edges[sid(x, y, z)*3 + pl]
    np10_edges = sq_e(0,0,0,0) ^ sq_e(1,0,0,0) ^ sq_e(2,0,0,0) ^ sq_e(2,1,0,1) # 3 xy + 1 perp xz -> exact simple 10-cycle!
    assert len(np10_edges) == 10
    _, np10_st = edges_to_steps(np10_edges)
    # Exact simple 3D nonplanar 12-cycle: 4-square bent band = xy(0,0,0)^xy(1,0,0)^xy(2,0,0)^xz(2,1,0)^xz(2,1,1) -> len 12!
    np12_edges = np10_edges ^ sq_e(2,1,1,1)
    assert len(np12_edges) == 12
    _, np12_st = edges_to_steps(np12_edges)

    rep_defs = [
        ("n8_1x3",       [0, 0, 0, 2, 1, 1, 1, 3]),
        ("n8_2x2",       [0, 0, 2, 2, 1, 1, 3, 3]),
        ("n10_1x4",      [0, 0, 0, 0, 2, 1, 1, 1, 1, 3]),
        ("n10_2x3",      [0, 0, 0, 2, 2, 1, 1, 1, 3, 3]),
        ("n10_np_3d",    np10_st),
        ("n12_3x3",      [0, 0, 0, 2, 2, 2, 1, 1, 1, 3, 3, 3]),
        ("n12_2x4",      [0, 0, 0, 0, 2, 2, 1, 1, 1, 1, 3, 3]),
        ("n12_np_3d",    np12_st),
    ]
    rep_meta = []; rep_lens = []; rep_steps = []
    for name, st in rep_defs:
        es = trace_edges((0,0,0), st)
        # Verify simple (every vertex has degree 2!)
        deg = {}
        for u, v in es:
            deg[u] = deg.get(u, 0) + 1; deg[v] = deg.get(v, 0) + 1
        assert len(es) == len(st) and all(d == 2 for d in deg.values()), f"Loop {name} not simple!"
        orb_n = oh_orbit_count(es)
        rep_meta.append({"name": name, "length": len(st), "oh_orbit_loops": orb_n})
        rep_lens.append(len(st))
        rep_steps.extend(st + [0]*(12 - len(st)))

    return {
        "L": L, "V": V,
        "poly_steps": np.array(poly_steps, dtype=np.int32),
        "poly_p1": np.array(poly_p1, dtype=np.int32),
        "poly_p2": np.array(poly_p2, dtype=np.int32),
        "poly_tcnt": np.array(poly_tcnt, dtype=np.int32),
        "poly_tpl": np.array(poly_tpl, dtype=np.int32),
        "ch25_lens": np.array(ch25_lens, dtype=np.int32),
        "ch25_steps": np.array(ch25_steps, dtype=np.int32),
        "ch4_tcnt": np.array(ch4_tcnt, dtype=np.int32),
        "ch4_tpl": np.array(ch4_tpl, dtype=np.int32),
        "mask25": mask25,
        "n_rep": len(rep_meta), "rep_meta": rep_meta,
        "rep_lens": np.array(rep_lens, dtype=np.int32),
        "rep_steps": np.array(rep_steps, dtype=np.int32),
    }


# ==================== Worker Lazy Loaders ====================
_LIB1 = None; _LIB2 = None; _GEOM6 = None

def _get_lib1():
    global _LIB1
    if _LIB1 is None:
        lib = ctypes.CDLL(SO_EXP1)
        dp = ctypes.POINTER(ctypes.c_double); ip = ctypes.POINTER(ctypes.c_int)
        lib.run_wave62_mag_nu_B4_B8_chain.argtypes = [
            ctypes.c_int, ctypes.c_double, ctypes.c_double,
            ctypes.c_int, ctypes.c_int, ctypes.c_int, ctypes.c_uint64,
            ip, ip, ip, ip, ip, dp, dp, dp, dp, dp, dp, dp
        ]
        lib.run_wave62_2slice_B4_B8_opnorm_chain.argtypes = [
            ctypes.c_int, ctypes.c_double, ctypes.c_double,
            ctypes.c_int, ctypes.c_int, ctypes.c_int, ctypes.c_uint64,
            ip, ip, ip, ip, ip, dp, dp, dp, dp, dp
        ]
        lib.run_wave62_middeg_and_hs_chain.argtypes = [
            ctypes.c_int, ctypes.c_double, ctypes.c_double,
            ctypes.c_int, ctypes.c_int, ctypes.c_int, ctypes.c_uint64,
            ip, ip, ip, ip, ctypes.c_int, ip, ip,
            dp, dp, dp, dp, dp, dp, dp
        ]
        lib.test_wave62_dft_25ch.argtypes = [ctypes.c_int, ctypes.c_uint64, dp]
        lib.test_wave62_schatten_and_gauge.argtypes = [
            ctypes.c_int, ctypes.c_double, ctypes.c_double, ctypes.c_uint64, ip, ip, ip, dp, dp
        ]
        _LIB1 = lib
    return _LIB1

def _get_lib2():
    global _LIB2
    if _LIB2 is None:
        lib = ctypes.CDLL(SO_EXP2)
        dp = ctypes.POINTER(ctypes.c_double)
        lib.run_wave62_st2_recovery.argtypes = [
            ctypes.c_int, ctypes.c_int, dp, ctypes.c_double, ctypes.c_double,
            ctypes.c_uint64, ctypes.c_int, ctypes.c_int, ctypes.c_int, dp, dp, dp
        ]
        lib.run_wave62_rg_step_chain.argtypes = [
            ctypes.c_int, dp, ctypes.c_double, ctypes.c_double,
            ctypes.c_double, ctypes.c_double, ctypes.c_int,
            ctypes.c_uint64, ctypes.c_int, ctypes.c_int, ctypes.c_int,
            dp, dp, dp, dp, dp
        ]
        _LIB2 = lib
    return _LIB2

def _get_geom6():
    global _GEOM6
    if _GEOM6 is None: _GEOM6 = build_wave62_geometry(6)
    return _GEOM6


# ==================== Parallel Workers ====================
def worker_exp1a_mag(args):
    b, nt, nm, ns, seed = args
    lib = _get_lib1(); g = _get_geom6(); V = g["V"]; u1 = su2_u1(b)
    MZr = np.zeros(V*9); MZi = np.zeros(V*9)
    MBr = np.zeros(V*324); MBi = np.zeros(V*324)
    MBtr = np.zeros(V*324); MBti = np.zeros(V*324)
    dg = np.zeros(48)
    lib.run_wave62_mag_nu_B4_B8_chain(
        6, b, u1, nt, nm, ns, seed,
        _pi(g["poly_steps"]), _pi(g["poly_p1"]), _pi(g["poly_p2"]),
        _pi(g["poly_tcnt"]), _pi(g["poly_tpl"]),
        _pd(MZr), _pd(MZi), _pd(MBr), _pd(MBi), _pd(MBtr), _pd(MBti), _pd(dg)
    )
    return MZr.reshape(V,3,3), MZi.reshape(V,3,3), MBr.reshape(V,18,18), MBi.reshape(V,18,18), MBtr.reshape(V,18,18), MBti.reshape(V,18,18), dg

def worker_exp1a_2sl(args):
    b, nt, nm, ns, seed = args
    lib = _get_lib1(); g = _get_geom6(); V = g["V"]; u1 = su2_u1(b)
    G0r = np.zeros(V*324); G0i = np.zeros(V*324)
    GSr = np.zeros(V*324); GSi = np.zeros(V*324)
    sc = np.zeros(64)
    lib.run_wave62_2slice_B4_B8_opnorm_chain(
        6, b, u1, nt, nm, ns, seed,
        _pi(g["poly_steps"]), _pi(g["poly_p1"]), _pi(g["poly_p2"]),
        _pi(g["poly_tcnt"]), _pi(g["poly_tpl"]),
        _pd(G0r), _pd(G0i), _pd(GSr), _pd(GSi), _pd(sc)
    )
    return G0r.reshape(V,18,18), G0i.reshape(V,18,18), GSr.reshape(V,18,18), GSi.reshape(V,18,18), sc

def worker_exp1b_mid(args):
    b, nt, nm, ns, seed = args
    lib = _get_lib1(); g = _get_geom6(); V = g["V"]; u1 = su2_u1(b)
    pur = np.zeros(V*625); pui = np.zeros(V*625)
    pvr = np.zeros(V*625); pvi = np.zeros(V*625)
    cs = np.zeros(25); ro = np.zeros(30); ho = np.zeros(32)
    lib.run_wave62_middeg_and_hs_chain(
        6, b, u1, nt, nm, ns, seed,
        _pi(g["ch25_lens"]), _pi(g["ch25_steps"]),
        _pi(g["ch4_tcnt"]), _pi(g["ch4_tpl"]),
        g["n_rep"], _pi(g["rep_lens"]), _pi(g["rep_steps"]),
        _pd(pur), _pd(pui), _pd(pvr), _pd(pvi), _pd(cs), _pd(ro), _pd(ho)
    )
    return pur.reshape(V,25,25), pui.reshape(V,25,25), pvr.reshape(V,25,25), pvi.reshape(V,25,25), cs, ro.reshape(10,3), ho

def worker_st2_rec(args):
    grp, L, beta8, tbs, tbt, seed, nt, nm, ns = args
    lib = _get_lib2(); b8 = np.array(beta8, dtype=np.float64)
    G = np.zeros(361); v = np.zeros(19); acc = ctypes.c_double(0.0)
    lib.run_wave62_st2_recovery(grp, L, _pd(b8), tbs, tbt, seed, nt, nm, ns, _pd(G), _pd(v), ctypes.byref(acc))
    return G.reshape(19,19), v, acc.value

def worker_rg_step(args):
    grp, beta8, tbs, tbt, kp_sp, kp_tm, ordered, seed, nt, nm, ns = args
    lib = _get_lib2(); b8 = np.array(beta8, dtype=np.float64)
    G = np.zeros(2*361); v = np.zeros(2*19); lf = np.zeros(12); dg = np.zeros(8); meta = np.zeros(6)
    lib.run_wave62_rg_step_chain(
        grp, _pd(b8), tbs, tbt, kp_sp, kp_tm, ordered, seed, nt, nm, ns,
        _pd(G), _pd(v), _pd(lf), _pd(dg), _pd(meta)
    )
    return G.reshape(2,19,19), v.reshape(2,19), lf.reshape(2,6), dg, meta


# ==================== Spectral Norm, Row-Sum & Split-E113-1 Helpers ====================
def analyze_gram_opnorm_and_rowsum(Mr_ch, Mi_ch, idx_sub, weights=None, L=6, v_proj_ch=None, D_ch=None):
    """
    Exact 3D-DFT momentum-space Gram operator norm AND position-space absolute row sum
    with exact leave-one-out jackknife SE across C chains!
    If v_proj_ch and D_ch are provided, subtracts exact P_perp rank-1 projection at k = (0,0,0):
      G_proj(k=0)_{ab} = G(k=0)_{ab} - V * v_a * v_b / D
    (using exact U-statistic across chains for v_a * v_b!).
    """
    C = len(Mr_ch); V = L**3; n = len(idx_sub)
    w = np.ones(n, dtype=np.float64) if weights is None else np.sqrt(np.asarray(weights, dtype=np.float64))

    def eval_subset(mask_c):
        Mr = np.mean(Mr_ch[mask_c], axis=0)[:, idx_sub, :][:, :, idx_sub]
        Mi = np.mean(Mi_ch[mask_c], axis=0)[:, idx_sub, :][:, :, idx_sub]
        Mhat = Mr + 1j * Mi
        if v_proj_ch is not None and D_ch is not None:
            vs = v_proj_ch[mask_c][:, idx_sub]
            nc = len(vs)
            s1 = np.sum(vs, axis=0)
            v_outer = (np.outer(s1, s1) - vs.T @ vs) / (nc * (nc - 1))
            Dm = float(np.mean(D_ch[mask_c]))
            Mhat[0] -= (V / Dm) * v_outer
        # Apply diagonal channel weights (e.g. sqrt(1+1/s4), sqrt(1+1/s8))
        W = np.outer(w, w)
        Mhat = Mhat * W[None, :, :]
        lam_max = -1e9
        tr_val = 0.0
        for k in range(V):
            H = 0.5 * (Mhat[k] + Mhat[k].conj().T)
            ev = np.linalg.eigvalsh(H)
            tr_val += float(np.sum(ev))
            if float(ev[-1]) > lam_max: lam_max = float(ev[-1])
        # Exact position-space M_{ab}(dx) via 3D IFFT
        Mpos = np.fft.ifftn(Mhat.reshape(L, L, L, n, n), axes=(0, 1, 2)).real
        row_sums = [float(np.sum(np.abs(Mpos[:, :, :, a, :]))) for a in range(n)]
        diag_mean = float(np.mean([Mpos[0, 0, 0, a, a] for a in range(n)]))
        return lam_max, float(max(row_sums)), float(np.mean(row_sums)), diag_mean, tr_val

    all_m = np.ones(C, dtype=bool)
    lm0, rmax0, ravg0, dg0, tr0 = eval_subset(all_m)
    jk_lm, jk_rm, jk_tr = [], [], []
    for i in range(C):
        m = np.ones(C, dtype=bool); m[i] = False
        lmi, rmi, _, _, tri = eval_subset(m)
        jk_lm.append(lmi); jk_rm.append(rmi); jk_tr.append(tri)
    se_lm = float(math.sqrt((C-1.0)/C * float(np.sum((np.array(jk_lm) - np.mean(jk_lm))**2))))
    se_rm = float(math.sqrt((C-1.0)/C * float(np.sum((np.array(jk_rm) - np.mean(jk_rm))**2))))
    se_tr = float(math.sqrt((C-1.0)/C * float(np.sum((np.array(jk_tr) - np.mean(jk_tr))**2))))
    return {
        "op_norm": [lm0, se_lm],
        "row_sum_max": [rmax0, se_rm],
        "row_sum_mean": ravg0,
        "diag_mean": dg0,
        "trace": [tr0, se_tr],
    }


def solve_split_e113_1_Bleft(mu_B, r_B=0.03953478, r_wind=0.004532, lam_lb=1.67219, eta=0.003476, target_y2=0.1014889):
    """
    Exact Split-Theorem E113-1 (#212 6 rounded vertices):
      R = R_B + R_rest, ||R_B||_op <= mu_B, Tr(R_B) <= r_B, Tr(R_rest) <= r_rest = r_wind + B_left/lam_lb,
      ZERO operator-norm assumption on R_rest (only ||R_rest||_op <= r_rest)!
      Tr(R^2) <= mu_B * r_B + 2 * mu_B * r_rest + r_rest^2.
      Find max B_left such that at ALL 6 rounded vertices (p_j, x_j) of #212 Section 4:
        x_j^2 + 2*(r_B + r_rest)*x_j + (mu_B*r_B + 2*mu_B*r_rest + r_rest^2) + eta*(1 - p_j) < target_y2^2!
    Also returns plain E113-1 (if ||R||_op <= mu_R directly).
    """
    verts = [
        (0.0,         0.0),
        (0.073315707, 0.015962601),
        (0.139707268, 0.021703197),
        (0.319213255, 0.028898859),
        (0.667416430, 0.035521501),
        (1.0,         0.038532592),
    ]
    rhs = target_y2 ** 2
    r_rest_max = 1e9; bind_v = -1
    for j, (pj, xj) in enumerate(verts):
        # Solve quadratic: r_rest^2 + 2*(xj + mu_B)*r_rest + (xj^2 + 2*r_B*xj + mu_B*r_B + eta*(1-pj) - rhs) = 0
        B_q = 2.0 * (xj + mu_B)
        C_q = xj*xj + 2.0*r_B*xj + mu_B*r_B + eta*(1.0 - pj) - rhs
        if C_q >= 0.0:
            rr = 0.0
        else:
            rr = 0.5 * (-B_q + math.sqrt(B_q*B_q - 4.0*C_q))
        if rr < r_rest_max:
            r_rest_max = rr; bind_v = j
    B_left_max = max(0.0, (r_rest_max - r_wind) * lam_lb)
    B_left_lt200 = max(0.0, B_left_max - 0.000876) # subtracting #213 |k|>=200 tail 0.000876!
    return {"B_left_max": B_left_max, "B_left_lt200": B_left_lt200, "r_rest_max": r_rest_max, "binding_vertex": bind_v}


def fit_sd19_aniso8(G_chains, v_chains, grp):
    """Exact aniso7+d1 (8 couplings: 0..6, 15) + aniso7 (7 couplings) + OOB diagnostics!"""
    C = len(G_chains)
    idx7 = [0, 1, 2, 3, 4, 5, 6]
    idx8 = [0, 1, 2, 3, 4, 5, 6, 15]
    w_adj = (8.0 / 3.0) if grp == 0 else 4.0
    b8s, btots, bsp_s, btm_s, oob_loc_s, oob_nl_s, conds = [], [], [], [], [], [], []
    for c in range(C):
        G = G_chains[c]; v = v_chains[c]
        G8 = G[np.ix_(idx8, idx8)]
        b8 = np.linalg.solve(G8, v[idx8])
        b8s.append(b8)
        conds.append(float(np.linalg.cond(G8)))
        b_sp = b8[0] + w_adj*b8[2] + 8.0*b8[4] + 16.0*b8[6]
        b_tm = b8[1] + w_adj*b8[3] + 8.0*b8[5] + 16.0*b8[6]
        bsp_s.append(b_sp); btm_s.append(b_tm); btots.append(0.5*(b_sp + b_tm))
        b19 = np.zeros(19); b19[idx8] = b8
        r19 = G @ b19 - v
        norm_b = math.sqrt(max(float(b8 @ G8 @ b8), 1e-15))
        dG = np.sqrt(np.maximum(np.diag(G), 1e-15))
        oob_loc_s.append(float(np.sqrt(np.mean((r19[[7, 8, 9, 10]] / (dG[[7, 8, 9, 10]] * norm_b))**2))))
        oob_nl_s.append(float(np.sqrt(np.mean((r19[[16, 17]] / (dG[[16, 17]] * norm_b))**2))))
    b8s = np.array(b8s)
    return {
        "beta8": [mean_se(b8s[:, i]) for i in range(8)],
        "beta8_mean": [float(x) for x in np.mean(b8s, axis=0)],
        "beta_eff_tot": mean_se(btots),
        "beta_eff_sp": mean_se(bsp_s),
        "beta_eff_tm": mean_se(btm_s),
        "oob_loc": mean_se(oob_loc_s),
        "oob_nl23": mean_se(oob_nl_s),
        "cond_G8": float(np.mean(conds)),
    }


def main():
    t_start = time.time()
    print("=" * 112, flush=True)
    print("WAVE 62 MECHANISM DISCOVERY LAB (12-CORE spawn C-MC, STRICTLY EMPIRICAL DIAGNOSTIC)", flush=True)
    print("=" * 112, flush=True)

    ctx = mp.get_context("spawn")
    st_res = {}

    with ProcessPoolExecutor(max_workers=12, mp_context=ctx) as pool:
        # ==================== PHASE 0: IRONCLAD SELF-TESTS ====================
        print("\n[PHASE 0] Running ironclad self-tests...", flush=True)
        lib1 = _get_lib1(); g6 = _get_geom6()
        u102 = su2_u1(1.020)

        # ST1_DFT_25CH
        dft_e = ctypes.c_double(0.0)
        lib1.test_wave62_dft_25ch(6, 202662, ctypes.byref(dft_e))
        st_res["ST1_DFT_25CH"] = {"pass": dft_e.value < 1e-13, "max_err": dft_e.value}
        print(f"  ST1_DFT_25CH: max_err={dft_e.value:.3e} -> pass={dft_e.value < 1e-13}", flush=True)

        # ST1_SCHATTEN_GAUGE
        sk0 = np.zeros(6); g_e = ctypes.c_double(0.0)
        lib1.test_wave62_schatten_and_gauge(
            6, 1.020, u102, 77762, _pi(g6["poly_steps"]), _pi(g6["poly_p1"]), _pi(g6["poly_p2"]),
            _pd(sk0), ctypes.byref(g_e)
        )
        sk_ex = np.array([u102**(k+3) for k in range(6)])
        sk_err = float(np.max(np.abs(sk0 - sk_ex)))
        st_res["ST1_SCHATTEN_GAUGE"] = {
            "pass": (sk_err < 1e-12 and g_e.value < 1e-13),
            "schatten_err": sk_err, "gauge_err": g_e.value
        }
        print(f"  ST1_SCHATTEN_GAUGE: schatten_err={sk_err:.3e}, B_r_gauge_err={g_e.value:.3e} -> pass={st_res['ST1_SCHATTEN_GAUGE']['pass']}", flush=True)

        # ST2_O2_SD_SELF_RECOVERY (exact TRUE O(2) 8-coupling independence-MH recovery on 6^4!)
        synth_o2 = [2.20, 0.80, -0.15, -0.05, -0.02, +0.05, +0.10, -0.25]
        o2_rec = list(pool.map(worker_st2_rec, [(2, 6, synth_o2, 0.82, 0.78, 62000+c, 40, 30, 2) for c in range(6)]))
        fit_o2 = fit_sd19_aniso8(np.array([r[0] for r in o2_rec]), np.array([r[1] for r in o2_rec]), 2)
        acc_o2 = float(np.mean([r[2] for r in o2_rec]))
        err_o2 = max(abs(fit_o2["beta8_mean"][i] - synth_o2[i]) for i in range(8))
        max_z_o2 = max(abs(fit_o2["beta8_mean"][i] - synth_o2[i]) / max(fit_o2["beta8"][i][1], 1e-4) for i in range(8))
        st_res["ST2_O2_SD_SELF_RECOVERY"] = {
            "pass": (err_o2 < 0.05 and acc_o2 > 0.90), "mh_acc": acc_o2,
            "true": synth_o2, "rec": fit_o2["beta8_mean"], "max_abs_err": err_o2, "max_z": max_z_o2
        }
        print(f"  ST2_O2_SD_SELF_RECOVERY (TRUE O(2), 6^4, mh_acc={acc_o2:.3f}): max_err={err_o2:.4f} (max_z={max_z_o2:.2f}) -> pass={st_res['ST2_O2_SD_SELF_RECOVERY']['pass']}", flush=True)
        print(f"    true: {[round(x,3) for x in synth_o2]} | rec: {[round(x,3) for x in fit_o2['beta8_mean']]}", flush=True)

        # ST2_SU2_SD_SELF_RECOVERY (SU(2) 8-coupling independence-MH recovery on 4^4!)
        synth_su2 = [2.60, 0.85, -0.22, -0.18, -0.11, +0.05, +0.12, -0.08]
        su2_rec = list(pool.map(worker_st2_rec, [(0, 4, synth_su2, 0.68, 0.60, 62100+c, 40, 30, 2) for c in range(6)]))
        fit_su2 = fit_sd19_aniso8(np.array([r[0] for r in su2_rec]), np.array([r[1] for r in su2_rec]), 0)
        acc_su2 = float(np.mean([r[2] for r in su2_rec]))
        err_su2 = max(abs(fit_su2["beta8_mean"][i] - synth_su2[i]) for i in range(8))
        st_res["ST2_SU2_SD_SELF_RECOVERY"] = {
            "pass": (err_su2 < 0.06 and acc_su2 > 0.90), "mh_acc": acc_su2,
            "true": synth_su2, "rec": fit_su2["beta8_mean"], "max_abs_err": err_su2
        }
        print(f"  ST2_SU2_SD_SELF_RECOVERY (SU(2), 4^4, mh_acc={acc_su2:.3f}): max_err={err_su2:.4f} -> pass={st_res['ST2_SU2_SD_SELF_RECOVERY']['pass']}", flush=True)

        all_pass = all(v["pass"] for v in st_res.values())
        assert all_pass, f"PHASE 0 FAILED: {st_res}"
        print(f"[PHASE 0] ALL_PASS = {all_pass} ({time.time() - t_start:.1f}s)\n", flush=True)

        # ==================== EXP 1A: EXACT ||B_4||_op, ||B_8||_op, ||B_4 + B_8||_op & SPLIT-E113-1 ====================
        print("=" * 112, flush=True)
        print("EXP 1A: #208 MAGNETIC nu GRAM & EXACT TWO-SLICE ||B_4||_op, ||B_8||_op, ||B_4+B_8||_op -> SPLIT-THM E113-1 (6^3, b=1.020)", flush=True)
        print("=" * 112, flush=True)
        t1a = time.time()
        b_t = 1.020; u6 = u102**6; y_t = math.sqrt(0.1014889); lam_lb = 1.67219
        w4_212 = 1.0 + 1.0/1.02; w8_212 = 1.0 + 1.0/2.15 # #212 s_4=1.02, s_8=2.15
        F_nu_208 = 0.033886 / 0.032409 # exact #208 Eq. (3) conversion factor C_L^2 / <L, T_mu L>_mu = 1.04557!

        # 1A-1: Single-slice #208 tilted magnetic law nu (16 chains x 2000 meas!)
        mag_out = list(pool.map(worker_exp1a_mag, [(b_t, 200, 2000, 2, 110000+c) for c in range(16)]))
        MZr = np.array([r[0] for r in mag_out]); MZi = np.array([r[1] for r in mag_out])
        MBr = np.array([r[2] for r in mag_out]); MBi = np.array([r[3] for r in mag_out])
        MBtr = np.array([r[4] for r in mag_out]); MBti = np.array([r[5] for r in mag_out])
        dg_m = np.array([r[6] for r in mag_out])

        z_nu = analyze_gram_opnorm_and_rowsum(MZr, MZi, list(range(3)))
        b4_nu_pl = analyze_gram_opnorm_and_rowsum(MBr, MBi, list(range(6)))
        b8_nu_pl = analyze_gram_opnorm_and_rowsum(MBr, MBi, list(range(6, 18)))
        b48_nu_pl = analyze_gram_opnorm_and_rowsum(MBr, MBi, list(range(18)))
        b48w_nu_pl = analyze_gram_opnorm_and_rowsum(MBr, MBi, list(range(18)), weights=[w4_212]*6 + [w8_212]*12)

        b4_nu_rot = analyze_gram_opnorm_and_rowsum(MBtr, MBti, list(range(6)))
        b8_nu_rot = analyze_gram_opnorm_and_rowsum(MBtr, MBti, list(range(6, 18)))
        b48_nu_rot = analyze_gram_opnorm_and_rowsum(MBtr, MBti, list(range(18)))
        b48w_nu_rot = analyze_gram_opnorm_and_rowsum(MBtr, MBti, list(range(18)), weights=[w4_212]*6 + [w8_212]*12)

        # #208 Eq. (2) single-slice upper bounds in #212 normalized units: y * u^6 * F_nu_208 * ||M_nu||
        conv_208 = y_t * u6 * F_nu_208
        mu_B4_208_op  = conv_208 * b4_nu_rot["op_norm"][0]
        mu_B8_208_op  = conv_208 * b8_nu_rot["op_norm"][0]
        mu_B48_208_op = conv_208 * b48_nu_rot["op_norm"][0]
        mu_RB_208_op  = conv_208 * b48w_nu_rot["op_norm"][0]
        mu_RB_208_rs  = conv_208 * b48w_nu_rot["row_sum_max"][0]

        # 1A-2: Exact two-slice open-law 3D-DFT Gram matrices (16 chains x 1200 meas!)
        ts_out = list(pool.map(worker_exp1a_2sl, [(b_t, 250, 1200, 2, 120000+c) for c in range(16)]))
        G0r = np.array([r[0] for r in ts_out]); G0i = np.array([r[1] for r in ts_out])
        GSr = np.array([r[2] for r in ts_out]); GSi = np.array([r[3] for r in ts_out])
        sc_ts = np.array([r[4] for r in ts_out])
        D_ts = sc_ts[:, 0]; v_bare = sc_ts[:, 6:24]; v_rot = sc_ts[:, 24:42]

        # Scale by u^6 / lam_lb into exact #212 units!
        sc212 = u6 / lam_lb
        b4_2sl_bare = analyze_gram_opnorm_and_rowsum(G0r*sc212, G0i*sc212, list(range(6)), v_proj_ch=v_bare*math.sqrt(sc212), D_ch=D_ts)
        b8_2sl_bare = analyze_gram_opnorm_and_rowsum(G0r*sc212, G0i*sc212, list(range(6, 18)), v_proj_ch=v_bare*math.sqrt(sc212), D_ch=D_ts)
        b48_2sl_bare = analyze_gram_opnorm_and_rowsum(G0r*sc212, G0i*sc212, list(range(18)), v_proj_ch=v_bare*math.sqrt(sc212), D_ch=D_ts)

        b4_2sl_S0 = analyze_gram_opnorm_and_rowsum(GSr*sc212, GSi*sc212, list(range(6)), v_proj_ch=v_rot*math.sqrt(sc212), D_ch=D_ts)
        b8_2sl_S0 = analyze_gram_opnorm_and_rowsum(GSr*sc212, GSi*sc212, list(range(6, 18)), v_proj_ch=v_rot*math.sqrt(sc212), D_ch=D_ts)
        b48_2sl_S0 = analyze_gram_opnorm_and_rowsum(GSr*sc212, GSi*sc212, list(range(18)), v_proj_ch=v_rot*math.sqrt(sc212), D_ch=D_ts)
        RB_2sl_S0 = analyze_gram_opnorm_and_rowsum(GSr*sc212, GSi*sc212, list(range(18)), weights=[w4_212]*6 + [w8_212]*12, v_proj_ch=v_rot*math.sqrt(sc212), D_ch=D_ts)

        # Higher-degree S'>=1 trace correction (positive excess Tr(B_k) - Tr(B_k^(S'=0))) in #212 units!
        trB4_all = mean_se(sc_ts[:, 2] * sc212); trB8_all = mean_se(sc_ts[:, 3] * sc212)
        trB4_s0  = mean_se(sc_ts[:, 4] * sc212); trB8_s0  = mean_se(sc_ts[:, 5] * sc212)
        trB4_hi  = mean_se((sc_ts[:, 2] - sc_ts[:, 4]) * sc212)
        trB8_hi  = mean_se((sc_ts[:, 3] - sc_ts[:, 5]) * sc212)
        trRB_hi  = w4_212 * max(0.0, trB4_hi[0]) + w8_212 * max(0.0, trB8_hi[0])

        # Split-Theorem E113-1 activation table!
        e113_plain  = solve_split_e113_1_Bleft(0.03953478) # no operator-norm gain on R_B (||R_B|| <= Tr R_B)
        e113_208_rs = solve_split_e113_1_Bleft(mu_RB_208_rs + trRB_hi)
        e113_208_op = solve_split_e113_1_Bleft(mu_RB_208_op + trRB_hi)
        e113_2sl_op = solve_split_e113_1_Bleft(RB_2sl_S0["op_norm"][0] + trRB_hi)
        e113_mu005  = solve_split_e113_1_Bleft(0.005)
        e113_mu010  = solve_split_e113_1_Bleft(0.010)

        exp1a_res = {
            "mag_nu_mh_acc": float(np.mean(dg_m[:, 0])),
            "mag_nu_E_r": mean_se(dg_m[:, 1]),
            "mag_nu_C_L": mean_se(1.0 / dg_m[:, 2]),
            "mag_nu_Z_p": z_nu,
            "mag_nu_plain_B": {"B4": b4_nu_pl, "B8": b8_nu_pl, "B4_plus_B8": b48_nu_pl, "RB_weighted": b48w_nu_pl},
            "mag_nu_rot_Btilde": {"B4": b4_nu_rot, "B8": b8_nu_rot, "B4_plus_B8": b48_nu_rot, "RB_weighted": b48w_nu_rot},
            "opnorm_208_route_212units": {
                "B4_op": mu_B4_208_op, "B8_op": mu_B8_208_op, "B48_op": mu_B48_208_op,
                "RB_op": mu_RB_208_op, "RB_rowsum": mu_RB_208_rs, "trRB_higher_S": trRB_hi,
            },
            "two_slice_212units": {
                "D": mean_se(D_ts), "T": mean_se(sc_ts[:, 1]),
                "trB4_all": trB4_all, "trB8_all": trB8_all, "trB4_S0": trB4_s0, "trB8_S0": trB8_s0,
                "trB4_hi": trB4_hi, "trB8_hi": trB8_hi,
                "bare": {"B4": b4_2sl_bare, "B8": b8_2sl_bare, "B4_plus_B8": b48_2sl_bare},
                "S0_rot": {"B4": b4_2sl_S0, "B8": b8_2sl_S0, "B4_plus_B8": b48_2sl_S0, "RB_weighted": RB_2sl_S0},
            },
            "split_E113_1_lifted_Bleft": {
                "plain_212_no_opgain": e113_plain,
                "using_208_rowsum": e113_208_rs,
                "using_208_opnorm": e113_208_op,
                "using_exact_2slice": e113_2sl_op,
                "benchmark_mu_0.005": e113_mu005,
                "benchmark_mu_0.010": e113_mu010,
            },
        }
        print(f"  [Exp 1A done in {time.time()-t1a:.1f}s] mag_nu mh_acc={exp1a_res['mag_nu_mh_acc']:.4f}, Z_p beta_op={z_nu['op_norm'][0]:.5f}({z_nu['op_norm'][1]:.5f})", flush=True)
        print(f"    Single-slice nu Gram (rotated Btilde): "
              f"B4 op={b4_nu_rot['op_norm'][0]:.4f} rs={b4_nu_rot['row_sum_max'][0]:.4f} | "
              f"B8 op={b8_nu_rot['op_norm'][0]:.4f} rs={b8_nu_rot['row_sum_max'][0]:.4f} | "
              f"RB_w op={b48w_nu_rot['op_norm'][0]:.4f} rs={b48w_nu_rot['row_sum_max'][0]:.4f}", flush=True)
        print(f"    #208 Eq.(2) upper bound (#212 units): ||B4||<={mu_B4_208_op:.6f}, ||B8||<={mu_B8_208_op:.6f}, ||B4+B8||<={mu_B48_208_op:.6f} | "
              f"||R_B||_op<={mu_RB_208_op:.6f} (rowsum<={mu_RB_208_rs:.6f}) + hi_S={trRB_hi:.6f}", flush=True)
        print(f"    Exact TWO-SLICE (#212 units, S'=0): ||B4||={b4_2sl_S0['op_norm'][0]:.6f}({b4_2sl_S0['op_norm'][1]:.6f}), "
              f"||B8||={b8_2sl_S0['op_norm'][0]:.6f}({b8_2sl_S0['op_norm'][1]:.6f}), "
              f"||B4+B8||={b48_2sl_S0['op_norm'][0]:.6f}({b48_2sl_S0['op_norm'][1]:.6f}), "
              f"||R_B||={RB_2sl_S0['op_norm'][0]:.6f}({RB_2sl_S0['op_norm'][1]:.6f})", flush=True)
        print(f"    SPLIT-THEOREM E113-1 B_left(<200) ALLOWANCE: plain #212={e113_plain['B_left_lt200']:.5f} -> "
              f"#208 rowsum={e113_208_rs['B_left_lt200']:.5f} -> #208 opnorm={e113_208_op['B_left_lt200']:.5f} -> "
              f"exact 2-slice={e113_2sl_op['B_left_lt200']:.5f} (vs #212+#213 plain 0.02592!)", flush=True)

        # ==================== EXP 1B: MID-DEGREE |k|=10,12,14 PAIRS, LOOPS & #211 HS SCHATTEN ====================
        print("\n" + "=" * 112, flush=True)
        print("EXP 1B: EXACT 2-COMP NON-SQUARE PAIRS (|k|=10,12,14), n=8,10,12 LOOPS, & #211 4D HS SCHATTEN (6^3, b=1.020)", flush=True)
        print("=" * 112, flush=True)
        t1b = time.time()
        mid_out = list(pool.map(worker_exp1b_mid, [(b_t, 250, 1000, 2, 130000+c) for c in range(16)]))
        pur = np.array([r[0] for r in mid_out]); pui = np.array([r[1] for r in mid_out])
        pvr = np.array([r[2] for r in mid_out]); pvi = np.array([r[3] for r in mid_out])
        cs25 = np.array([r[4] for r in mid_out]); ro10 = np.array([r[5] for r in mid_out]); ho = np.array([r[6] for r in mid_out])
        D_mid = ho[:, 24]; V = 216

        # Exact position-space 25x25x6x6x6 pair correlation via 3D IFFT per chain!
        # Wait: C_ab(dx) = (1/V) sum_x f_a(x) f_b(x+dx), so total pair sum over all x is V * C_ab(dx)!
        # Check sign convention: in C, ur = (fr[a]*fr[b] + fi[a]*fi[b])/V, ui = (fi[a]*fr[b] - fr[a]*fi[b])/V
        # Wait: F_a(k) F_b(k)^* = sum_{x,y} f_a(x) f_b(y) e^{-ik(x-y)} -> IFFT(F_a F_b^*) at dx gives sum_y f_a(y+dx) f_b(y)!
        # By inversion symmetry, mask25[a,b,dx] is symmetric under (a,b,dx) <-> (b,a,-dx). To be 100% exact:
        # C_ab(dx) = (1/V) sum_x f_a(x) f_b(x+dx) = IFFT(F_a^* F_b / V)(dx) = IFFT((ur - i*ui))(dx)!
        def analyze_pair_sector(idx_a, idx_b, weight, sym_half=False):
            m = g6["mask25"][np.ix_(idx_a, idx_b)].astype(np.float64) # (na, nb, 6, 6, 6)
            n_pairs = int(round(float(np.sum(m)) * V * (0.5 if sym_half else 1.0)))
            fac = weight * V * (0.5 if sym_half else 1.0)
            u_ch = []; v2_ch = []; fact_den_ch = []
            for c in range(16):
                Uhat = (pur[c, :, :, :][:, idx_a, :][:, :, idx_b] - 1j*pui[c, :, :, :][:, idx_a, :][:, :, idx_b]).reshape(6,6,6,len(idx_a),len(idx_b))
                Vhat = (pvr[c, :, :, :][:, idx_a, :][:, :, idx_b] - 1j*pvi[c, :, :, :][:, idx_a, :][:, :, idx_b]).reshape(6,6,6,len(idx_a),len(idx_b))
                Upos = np.fft.ifftn(Uhat, axes=(0,1,2)).real.transpose(3,4,0,1,2)
                Vpos = np.fft.ifftn(Vhat, axes=(0,1,2)).real.transpose(3,4,0,1,2)
                u_ch.append(fac * float(np.sum(Upos * m)))
                v2_ch.append(fac * float(np.sum(Vpos * m)))
                # Exact factorized denominator: sum_{mask} E[chi_a(X)chi_a(Y)] * E[chi_b(X)chi_b(Y)]
                sa = cs25[c, idx_a]; sb = cs25[c, idx_b]
                fact_den_ch.append(fac * float(np.sum(np.outer(sa, sb)[:, :, None, None, None] * m)))
            u_ch = np.array(u_ch); v2_ch = np.array(v2_ch); fd_ch = np.array(fact_den_ch)
            # Jackknife for P_proj = u - v2 / D and factorization ratio R_fact = u / fd
            def est_P(uu, vv, DD): return float(np.mean(uu) - np.mean(vv)/np.mean(DD))
            def est_R(uu, ff): return float(np.mean(uu) / np.mean(ff))
            p0 = est_P(u_ch, v2_ch, D_mid); r0 = est_R(u_ch, fd_ch)
            jkp = [est_P(np.delete(u_ch,i), np.delete(v2_ch,i), np.delete(D_mid,i)) for i in range(16)]
            jkr = [est_R(np.delete(u_ch,i), np.delete(fd_ch,i)) for i in range(16)]
            sep = float(math.sqrt(15.0/16.0 * float(np.sum((np.array(jkp)-np.mean(jkp))**2))))
            ser = float(math.sqrt(15.0/16.0 * float(np.sum((np.array(jkr)-np.mean(jkr))**2))))
            return {
                "n_pairs": n_pairs, "uncent": mean_se(u_ch),
                "P_proj": [p0, sep], "factorized_pred": mean_se(fd_ch),
                "R_fact": [r0, ser],
            }

        u10 = u102**10; u12 = u102**12
        pairs_res = {
            "1sq_x_chair_k10":   analyze_pair_sector(list(range(0,3)),  list(range(21,25)), u10, False),
            "rect_x_rect_k12":   analyze_pair_sector(list(range(3,9)),  list(range(3,9)),   u12, True),
            "rect_x_Lbent_k12":  analyze_pair_sector(list(range(3,9)),  list(range(9,21)),  u12, False),
            "Lbent_x_Lbent_k12": analyze_pair_sector(list(range(9,21)), list(range(9,21)),  u12, True),
            "rect_x_chair_k12":  analyze_pair_sector(list(range(3,9)),  list(range(21,25)), u12, False),
            "Lbent_x_chair_k12": analyze_pair_sector(list(range(9,21)), list(range(21,25)), u12, False),
            "chair_x_chair_k12": analyze_pair_sector(list(range(21,25)),list(range(21,25)), u12, True),
        }
        # Exact |k|>=14 (r>=2 sq x chair) = all-r>=1 chair - (1sq x chair)
        ch_allr1 = ho[:, 25] * u6
        sq_ch_u  = pairs_res["1sq_x_chair_k10"]["uncent"][0]
        pairs_res["ge2sq_x_chair_k14plus"] = mean_se(ch_allr1 - sq_ch_u)

        # Representative n = 8, 10, 12 simple contractible loops
        rep_res = []
        for idx, meta in enumerate(g6["rep_meta"]):
            ln = meta["length"]; orb_n = meta["oh_orbit_loops"]; ul = u102**ln
            per_loop_u = mean_se(ro10[:, idx, 0] * ul)
            tot_u = [per_loop_u[0] * orb_n, per_loop_u[1] * orb_n]
            # Exact zero-bias 2-replica P_perp
            p_ch = (ro10[:, idx, 0] - ro10[:, idx, 1] / np.mean(D_mid)) * ul * orb_n
            w_eff = (max(per_loop_u[0], 1e-30)) ** (1.0 / ln)
            rep_res.append({
                **meta, "per_loop_uncent": per_loop_u, "orbit_uncent": tot_u,
                "orbit_P_proj": mean_se(p_ch), "w_eff": w_eff, "5w_eff": 5.0 * w_eff,
            })

        # #211 4D Hubbard-Stratonovich Schatten moments S_3..S_8 + #211 Sec 3 moments
        hs_res = {
            "S_n4": [mean_se(ho[:, j]) for j in range(6)],
            "S_n3": [mean_se(ho[:, 6+j]) for j in range(6)],
            "S_211_HS": [mean_se(ho[:, 12+j]) for j in range(6)],
            "E_Ap2": mean_se(ho[:, 18]), "E_Ap2_Bp2": mean_se(ho[:, 19]), "E_Ap_dot_Bp": mean_se(ho[:, 20]),
            "E_A3_2": mean_se(ho[:, 21]), "E_A3_2_B3_2": mean_se(ho[:, 22]), "E_A3_dot_B3": mean_se(ho[:, 23]),
        }
        exp1b_res = {"pairs": pairs_res, "rep_loops": rep_res, "hs_211_schatten": hs_res}

        print(f"  [Exp 1B done in {time.time()-t1b:.1f}s]", flush=True)
        for pk, pv in pairs_res.items():
            if isinstance(pv, dict):
                print(f"    {pk:18s} (N={pv['n_pairs']:7d}): uncent={pv['uncent'][0]:.6f}({pv['uncent'][1]:.6f}) | "
                      f"P_proj={pv['P_proj'][0]:+.6f}({pv['P_proj'][1]:.6f}) | R_fact={pv['R_fact'][0]:.4f}({pv['R_fact'][1]:.4f})", flush=True)
        print(f"    ge2sq_x_chair_k14+: uncent={pairs_res['ge2sq_x_chair_k14plus'][0]:.6f}({pairs_res['ge2sq_x_chair_k14plus'][1]:.6f})", flush=True)
        for rr in rep_res:
            print(f"    loop {rr['name']:10s} (L={rr['length']:2d}, N={rr['oh_orbit_loops']:5d}): "
                  f"orb_unc={rr['orbit_uncent'][0]:.7f}({rr['orbit_uncent'][1]:.7f}) | P_proj={rr['orbit_P_proj'][0]:+.7f} | "
                  f"w_eff={rr['w_eff']:.4f} (5w_eff={rr['5w_eff']:.3f} vs #213 5w=0.977)", flush=True)
        print(f"    #211 HS Moments: E|A'|^2={hs_res['E_Ap2'][0]:.3f} (vs S=11.49) | E|A'|^2|B'|^2={hs_res['E_Ap2_Bp2'][0]:.2f} (vs T*=140.99) | "
              f"E(A'.B')={hs_res['E_Ap_dot_Bp'][0]:.3f} (vs V=3.71)", flush=True)
        print(f"    #211 HS S4..S6 : n4={[round(x[0],5) for x in hs_res['S_n4'][1:4]]} | "
              f"n3={[round(x[0],5) for x in hs_res['S_n3'][1:4]]} | "
              f"#211_HS={[round(x[0],5) for x in hs_res['S_211_HS'][1:4]]}", flush=True)

        # ==================== EXP 2: ITERATED AUTONOMOUS MARKOVIAN RG TRAJECTORY (k = 0..6..10) ====================
        print("\n" + "=" * 112, flush=True)
        print("EXP 2: ITERATED AUTONOMOUS MARKOVIAN aniso7+d1 RG FLOW INTO b <= 1.02 GAP BASIN (sym27_plane_pin(12, 16/3))", flush=True)
        print("=" * 112, flush=True)

        # 7 trajectories: SU(2) 3.0, 4.0, 6.0 (up to k=10 or btot < 0.85) + U(1) 4.0, 6.0 (k=6) + TRUE O(2) 4.0, 6.0 (k=6)
        traj_specs = [
            ("SU2_b3.00",     0, 3.00, 0, 7),
            ("SU2_b4.00",     0, 4.00, 0, 8),
            ("SU2_b6.00",     0, 6.00, 0, 10),
            ("U1_b4.00",      1, 4.00, 1, 6),
            ("U1_b6.00",      1, 6.00, 1, 6),
            ("TRUE_O2_b4.00", 2, 4.00, 1, 6),
            ("TRUE_O2_b6.00", 2, 6.00, 1, 6),
        ]
        exp2_res = {}

        for t_idx, (tname, grp, b0, ordered, max_k) in enumerate(traj_specs):
            t_tr = time.time()
            print(f"\n  >>> Trajectory {tname} (grp={grp}, b_0={b0:.2f}, max_k={max_k}) <<<", flush=True)
            beta_cur = [b0, b0, 0.0, 0.0, 0.0, 0.0, 0.0, 0.0]
            tb_in_sp = 0.80; tb_in_tm = 0.80
            btot_cur = b0
            steps_log = []
            crossed_102_k = None

            for k in range(max_k):
                ts = time.time()
                b_pin = max(btot_cur, 0.40)
                kp_sp = 12.0 * b_pin
                kp_tm = (16.0 / 3.0) * b_pin
                n_th = 45 if k > 0 else 50
                n_ms = 25
                jobs = [
                    (grp, beta_cur, tb_in_sp, tb_in_tm, kp_sp, kp_tm, ordered,
                     620000 + t_idx*10000 + k*100 + c, n_th, n_ms, 2)
                    for c in range(12)
                ]
                out = list(pool.map(worker_rg_step, jobs))
                G_in = np.array([r[0][0] for r in out]); v_in = np.array([r[1][0] for r in out])
                G_ou = np.array([r[0][1] for r in out]); v_ou = np.array([r[1][1] for r in out])
                lf_in = np.array([r[2][0] for r in out]); lf_ou = np.array([r[2][1] for r in out])
                dg = np.array([r[3] for r in out]); meta = np.array([r[4] for r in out])

                sd_in = fit_sd19_aniso8(G_in, v_in, grp)
                sd_ou = fit_sd19_aniso8(G_ou, v_ou, grp)
                # Paired step shift delta_beta_k = btot(in) - btot(out)
                db_k = mean_se([
                    fit_sd19_aniso8(G_in[c:c+1], v_in[c:c+1], grp)["beta_eff_tot"][0] -
                    fit_sd19_aniso8(G_ou[c:c+1], v_ou[c:c+1], grp)["beta_eff_tot"][0]
                    for c in range(12)
                ])
                vpin_vcrs = mean_se(dg[:, 0] / np.maximum(dg[:, 4], 1e-12))
                mh_acc = float(np.mean(meta[:, 0]))
                nd_in = float(np.mean(meta[:, 3])); nd_ou = float(np.mean(meta[:, 4]))
                b_next = sd_ou["beta8_mean"]
                btot_next = sd_ou["beta_eff_tot"][0]
                b1s = b_next[0] if abs(b_next[0]) > 1e-6 else 1e-6

                rec = {
                    "step_k_to_k1": f"{k}->{k+1}",
                    "k_out": k + 1,
                    "b_pin_used": b_pin,
                    "mh_acc_in": mh_acc,
                    "in_pf_sp": mean_se(lf_in[:, 0]), "in_pf_tm": mean_se(lf_in[:, 1]),
                    "in_btot": sd_in["beta_eff_tot"], "in_P_gt_050": mean_se(lf_in[:, 4]),
                    "out_pf_sp": mean_se(lf_ou[:, 0]), "out_pf_tm": mean_se(lf_ou[:, 1]),
                    "out_btot": sd_ou["beta_eff_tot"], "out_bsp": sd_ou["beta_eff_sp"], "out_btm": sd_ou["beta_eff_tm"],
                    "delta_beta_k": db_k,
                    "out_beta8": sd_ou["beta8"], "out_beta8_mean": b_next,
                    "ratios_to_b1x1_sp": {
                        "tm_over_sp": b_next[1] / b1s, "adj_sp": b_next[2] / b1s,
                        "rect_sp": b_next[4] / b1s, "rect_tm": b_next[5] / b1s,
                        "Lbent": b_next[6] / b1s, "d1": b_next[7] / b1s,
                    },
                    "out_oob_loc": sd_ou["oob_loc"], "out_oob_nl23": sd_ou["oob_nl23"],
                    "out_cond_G8": sd_ou["cond_G8"],
                    "out_P_gt_025": mean_se(lf_ou[:, 3]), "out_P_gt_050": mean_se(lf_ou[:, 4]), "out_P_gt_100": mean_se(lf_ou[:, 5]),
                    "vpin_vcrs_sp": vpin_vcrs,
                    "neg_det_in": nd_in, "neg_det_out": nd_ou,
                }
                steps_log.append(rec)
                if crossed_102_k is None and btot_next <= 1.02:
                    crossed_102_k = k + 1

                print(f"    k={k}->{k+1:2d} (acc={mh_acc:.3f}, {time.time()-ts:4.1f}s): "
                      f"btot={sd_in['beta_eff_tot'][0]:.3f} -> {btot_next:.3f}({sd_ou['beta_eff_tot'][1]:.3f}) "
                      f"[db={db_k[0]:+.3f}({db_k[1]:.3f})] | pf_sp={rec['out_pf_sp'][0]:.4f} | "
                      f"oob={rec['out_oob_loc'][0]:.4f} | P>.5={rec['out_P_gt_050'][0]:.4f} | "
                      f"vp/vc={vpin_vcrs[0]:.4f} | Lb/b1={b_next[6]/b1s:+.3f} d1/b1={b_next[7]/b1s:+.3f}"
                      + (f" | neg_det={nd_ou:.4f}" if grp == 2 else ""), flush=True)

                # Advance Markovian state S^(k) -> S^(k+1)!
                beta_cur = b_next
                tb_in_sp = float(np.mean(lf_ou[:, 0]))
                tb_in_tm = float(np.mean(lf_ou[:, 1]))
                btot_cur = btot_next

                # Stop early ONLY after clearly entering strong-coupling gap basin (< 0.85) or if MH collapses
                if grp == 0 and btot_cur < 0.85:
                    print(f"    [ENTERED b <= 1.02 GAP BASIN cleanly at k* = {crossed_102_k}, btot = {btot_cur:.3f} < 0.85!]", flush=True)
                    break
                if mh_acc < 0.35 or btot_cur < 0.15:
                    print(f"    [Stopped early: mh_acc={mh_acc:.3f}, btot={btot_cur:.3f}]", flush=True)
                    break

            exp2_res[tname] = {
                "group": "SU2" if grp == 0 else ("U1" if grp == 1 else "TRUE_O2"),
                "b_0": b0, "crossed_102_at_k": crossed_102_k,
                "elapsed_s": time.time() - t_tr, "steps": steps_log,
            }

    total_s = time.time() - t_start
    out_data = {
        "wave": 62, "epistemic_tag": "EMPIRICAL DIAGNOSTIC", "total_elapsed_s": total_s,
        "self_tests": st_res,
        "exp1a_e113_B4_B8_opnorms": exp1a_res,
        "exp1b_middeg_and_hs211": exp1b_res,
        "exp2_iterated_markovian_rg": exp2_res,
    }
    with open(OUT_JSON, "w") as f:
        json.dump(out_data, f, indent=2)
    print(f"\nDONE! Saved {OUT_JSON} in {total_s:.1f} s (ALL_PASS = {all_pass})", flush=True)


if __name__ == "__main__":
    main()
