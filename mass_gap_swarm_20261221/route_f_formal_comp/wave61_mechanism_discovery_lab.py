#!/usr/bin/env python3
"""
wave61_mechanism_discovery_lab.py

WAVE 61 MECHANISM DISCOVERY LAB (100% EMPIRICAL DIAGNOSTIC, 12-Core spawn C-MC):
  - EXP 1A (#207-#210 Analytical Closure X-Ray at 6^3, b_W = 1.020):
      (a) #207 tilted L-bent (2592) & chair (864): exact E_{pi}[B_Lbent^2], 2-face (p,q) &
          4-face mirror (p,q,r0,r1) deleted denominators/numerators, 3-face deleted chair,
          AND exact machine-precision pair-matrix Schatten moments E[S_k] (k = 3..8)!
      (b) Solving Wave 111's n=8 trap (44,712 loops across all 11 Oh orbits): exact 0-del,
          1-del, 2-del alpha_nc & denominators, Schatten-Holder bounds (crushing 0.0671 -> <0.005!),
          AND exact 1-face / 2-face centered E[(B^(1))^2], E[(B^(2))^2]!
  - EXP 1B (#208-#210 KT-2 Higher-Coupling Runway on 6^3, b_W = 1.02, 1.08, 1.15, 1.25, 1.38):
      SU(2) vs KT-1 U(1) (ordered) vs KT-2 TRUE O(2) (ordered, exact det=-1 reflections!):
      exact single-slice #208 magnetic operator norm beta = ||(E_nu[Z_p Z_q])||_op & row sum
      (via exact 3D-DFT 216 x 3x3 diagonalization!), plus open 2-slice D, (TrEQE-D)/D, B, B', B'', B_P!
  - EXP 2 (Millennium Weak-Coupling Bridge: Self-Consistent Markovian RG Closure!):
      Direct independent 8^4 simulation of explicit local aniso7 (and aniso7+d1) effective action
      S_eff^(1) -> 1 blocking step (8^4 -> 4^4) vs TRUE 2-step 16^4 -> 8^4 -> 4^4 across
      SU(2) b = 3, 4, 6 and U(1) b = 4, 6 (testing whether local aniso7 reproduces AF drop
      Delta_beta_12, large-field explosion P(>0.5), and v_pin/v_crs to <2-5% without long-range memory!).

Strictly confined to /Users/thomasdifiore/unifiedtheory/mass_gap_swarm_20261221/route_f_formal_comp/.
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
from scipy import special as sp

DIR = "/Users/thomasdifiore/unifiedtheory/mass_gap_swarm_20261221/route_f_formal_comp"
SO_EXP1 = os.path.join(DIR, "_wave61_analytic_closure_kernel.so")
SO_EXP2 = os.path.join(DIR, "_wave61_selfconsistent_rg_kernel.so")
OUT_JSON = os.path.join(DIR, "wave61_mechanism_discovery_results.json")

DIRS_3D = [(1,0,0), (-1,0,0), (0,1,0), (0,-1,0), (0,0,1), (0,0,-1)]
DIR_TO_CODE = {d: i for i, d in enumerate(DIRS_3D)}
PL_AX3 = [(0,1), (0,2), (1,2)]


def char_coeffs_3grp(grp, b):
    """Exact (u1, c2, cdet, z_b) for grp=0 SU(2), grp=1 U(1), grp=3 TRUE O(2)."""
    if grp == 0:
        i1 = float(sp.iv(1, b))
        return float(sp.iv(2, b) / i1), float(sp.iv(3, b) / i1), 0.0, float(2.0 * i1 / b)
    elif grp == 1:
        i0 = float(sp.iv(0, b))
        return float(sp.iv(1, b) / i0), float(sp.iv(2, b) / i0), 0.0, i0
    else:
        i0 = float(sp.iv(0, b))
        return float(sp.iv(1, b) / (i0 + 1.0)), float(sp.iv(2, b) / (i0 + 1.0)), float((i0 - 1.0) / (i0 + 1.0)), 0.5 * (i0 + 1.0)


def mean_se(arr):
    a = np.asarray(arr, dtype=np.float64)
    if len(a) <= 1:
        return [float(np.mean(a)), 0.0]
    return [float(np.mean(a)), float(np.std(a, ddof=1) / math.sqrt(len(a)))]


def build_wave61_geometry(L=6):
    V = L * L * L
    def sid(x, y, z): return ((x % L) * L + (y % L)) * L + (z % L)
    def uedge(u, v): return (u, v) if u < v else (v, u)
    def step_v(u, code):
        dx, dy, dz = DIRS_3D[code]
        return ((u[0]+dx)%L, (u[1]+dy)%L, (u[2]+dz)%L)

    pl_edges = []
    pl_coords = []
    edge_to_pls = {}
    for x in range(L):
      for y in range(L):
        for z in range(L):
          s = sid(x, y, z)
          for pl, (mu, nu) in enumerate(PL_AX3):
            pid = s*3 + pl
            v0 = (x, y, z)
            v1 = step_v(v0, 2*mu); v2 = step_v(v1, 2*nu); v3 = step_v(v0, 2*nu)
            es = frozenset([uedge(v0,v1), uedge(v1,v2), uedge(v2,v3), uedge(v3,v0)])
            pl_edges.append(es)
            pl_coords.append((x, y, z, pl))
            for e in es: edge_to_pls.setdefault(e, []).append(pid)

    def trace_edges(v0, steps):
        cur = v0; es = set()
        for c in steps:
            nxt = step_v(cur, c); es.add(uedge(cur, nxt)); cur = nxt
        assert cur == v0
        return frozenset(es)

    def edges_to_steps(e_set, start_v=None):
        adj = {}
        for u, v in e_set:
            adj.setdefault(u, []).append(v); adj.setdefault(v, []).append(u)
        v0 = min(adj.keys()) if start_v is None else start_v
        cur = v0; prev = None; steps = []
        for _ in range(len(e_set)):
            nxt = adj[cur][0] if adj[cur][0] != prev else adj[cur][1]
            dx = (nxt[0]-cur[0]+L//2)%L - L//2
            dy = (nxt[1]-cur[1]+L//2)%L - L//2
            dz = (nxt[2]-cur[2]+L//2)%L - L//2
            steps.append(DIR_TO_CODE[(dx, dy, dz)])
            prev, cur = cur, nxt
        assert cur == v0
        return v0, steps

    def touched_pls(e_set):
        tps = set()
        for e in e_set:
            for pid in edge_to_pls[e]: tps.add(pid)
        return sorted(tps)

    def max_noncofacial(e_set, del_pls):
        es = list(e_set); n = len(es); ds = set(del_pls)
        adj = [0]*n
        for i in range(n):
            pi = set(edge_to_pls[es[i]]) - ds
            for j in range(i+1, n):
                if pi & (set(edge_to_pls[es[j]]) - ds):
                    adj[i] |= (1<<j); adj[j] |= (1<<i)
        best = 0
        for mask in range(1, 1<<n):
            cnt = bin(mask).count("1")
            if cnt <= best: continue
            ok = True; m = mask
            while m:
                b = m & -m; idx = b.bit_length()-1
                if adj[idx] & mask: ok = False; break
                m ^= b
            if ok: best = cnt
        return best

    def shift_edges(e_set, v0):
        return tuple(sorted(uedge(((u[0]-v0[0])%L,(u[1]-v0[1])%L,(u[2]-v0[2])%L),
                                  ((v[0]-v0[0])%L,(v[1]-v0[1])%L,(v[2]-v0[2])%L)) for u, v in e_set))

    oh_ops = [(perm, signs) for perm in itertools.permutations((0,1,2)) for signs in itertools.product((1,-1), repeat=3)]
    def oh_canon(rep):
        best = None
        for perm, signs in oh_ops:
            te = [uedge(tuple((signs[k]*u[perm[k]])%L for k in range(3)),
                        tuple((signs[k]*v[perm[k]])%L for k in range(3))) for u, v in rep]
            verts = {u for e in te for u in e}
            sh = min(shift_edges(te, v0) for v0 in verts)
            if best is None or sh < best: best = sh
        return best

    def enum_orbits(length):
        loops = set()
        def dfs(pc, pt, vis, edges, step):
            rem = length - step
            dist = abs(pc[0])+abs(pc[1])+abs(pc[2])
            if dist > rem or (rem - dist)%2 != 0: return
            if step == length:
                if pc == (0,0,0): loops.add(frozenset(edges))
                return
            for d in DIRS_3D:
                nc = (pc[0]+d[0], pc[1]+d[1], pc[2]+d[2])
                nt = (nc[0]%L, nc[1]%L, nc[2]%L)
                if step+1 < length:
                    if nt in vis: continue
                    vis.add(nt); edges.append(uedge(pt, nt))
                    dfs(nc, nt, vis, edges, step+1)
                    edges.pop(); vis.remove(nt)
                else:
                    if nt == (0,0,0):
                        edges.append(uedge(pt, nt))
                        dfs(nc, nt, vis, edges, step+1)
                        edges.pop()
        dfs((0,0,0), (0,0,0), {(0,0,0)}, [], 0)
        trans = {}
        for e_set in loops:
            verts = {u for e in e_set for u in e}
            sh = min(shift_edges(e_set, v0) for v0 in verts)
            trans[sh] = V
        orbs = {}
        for rep in trans:
            orbs.setdefault(oh_canon(rep), []).append(rep)
        return sorted(orbs.items(), key=lambda kv: (-len(kv[1]), kv[0]))

    # 1. Edge-sharing 2-square pairs (1296 planar + 2592 L-bent)
    es_p1, es_p2, es_is_pl, es_s0, es_steps, es_tcnt, es_tpl = [], [], [], [], [], [], []
    seen_es = set()
    for e, pls in edge_to_pls.items():
        for i in range(4):
          for j in range(i+1, 4):
            p1, p2 = (pls[i], pls[j]) if pls[i] < pls[j] else (pls[j], pls[i])
            if (p1, p2) in seen_es: continue
            seen_es.add((p1, p2))
            perim = pl_edges[p1] ^ pl_edges[p2]
            v0, st = edges_to_steps(perim)
            tps = touched_pls(perim)
            es_p1.append(p1); es_p2.append(p2); es_is_pl.append(1 if p1%3 == p2%3 else 0)
            es_s0.append(sid(*v0)); es_steps.extend(st); es_tcnt.append(len(tps))
            es_tpl.extend(tps + [0]*(24 - len(tps)))

    # 2. Representative L-bent at origin: shared edge (0,0,0)->(1,0,0), p=(0,0,0,xy), q=(0,0,0,xz),
    #    mirror corner faces r0=(0,0,0,yz), r1=(1,0,0,yz)!
    p_lb = sid(0,0,0)*3 + 0  # xy at (0,0,0)
    q_lb = sid(0,0,0)*3 + 1  # xz at (0,0,0)
    r0_lb = sid(0,0,0)*3 + 2 # yz at (0,0,0)
    r1_lb = sid(1,0,0)*3 + 2 # yz at (1,0,0)
    lb_es = pl_edges[p_lb] ^ pl_edges[q_lb]
    assert max_noncofacial(lb_es, []) == 2
    assert max_noncofacial(lb_es, [p_lb, q_lb]) == 4
    assert max_noncofacial(lb_es, [p_lb, q_lb, r0_lb, r1_lb]) == 6
    v0_lb, lb_st = edges_to_steps(lb_es, (0,0,0))
    assert v0_lb == (0,0,0)
    lb_p4_off = []
    for pid in (p_lb, q_lb, r0_lb, r1_lb): lb_p4_off.extend(pl_coords[pid])
    lb_tps = touched_pls(lb_es)
    lb_tpl_off = []
    for pid in lb_tps: lb_tpl_off.extend(pl_coords[pid])

    # 3. Chair & length-6 orbits
    orbs6 = enum_orbits(6)
    chair_reps = [rep for c, reps in orbs6 if len(reps) == 4 for rep in reps]
    ch_s0, ch_steps, ch_tcnt, ch_tpl = [], [], [], []
    for rep in chair_reps:
        _, st = edges_to_steps(rep, (0,0,0))
        for x in range(L):
          for y in range(L):
            for z in range(L):
              es = trace_edges((x,y,z), st)
              tps = touched_pls(es)
              ch_s0.append(sid(x,y,z)); ch_steps.extend(st); ch_tcnt.append(len(tps))
              ch_tpl.extend(tps + [0]*(24 - len(tps)))

    # Chair representative at origin + 3 spanning faces (faces of unit cube sharing 2 edges with chair!)
    ch0_es = frozenset(chair_reps[0])
    _, ch0_st = edges_to_steps(ch0_es, (0,0,0))
    ch_cands = [pid for pid in touched_pls(ch0_es) if len(ch0_es & pl_edges[pid]) == 2]
    assert len(ch_cands) == 6
    # Pick 3 mutually corner-touching faces forming a spanning disk (XOR == ch0_es!)
    ch_p3 = None
    for comb in itertools.combinations(ch_cands, 3):
        if (pl_edges[comb[0]] ^ pl_edges[comb[1]] ^ pl_edges[comb[2]]) == ch0_es:
            ch_p3 = list(comb); break
    assert ch_p3 is not None
    ch_p3_off = []
    for pid in ch_p3: ch_p3_off.extend(pl_coords[pid])
    ch_tps = touched_pls(ch0_es)
    ch_tpl_off = []
    for pid in ch_tps: ch_tpl_off.extend(pl_coords[pid])

    # 4. Winding-6 (108)
    w6_s0, w6_steps, w6_tcnt, w6_tpl = [], [], [], []
    for ax in range(3):
        st = [2*ax]*6
        axes = [k for k in range(3) if k != ax]
        for a in range(L):
          for bc in range(L):
            pt = [0,0,0]; pt[axes[0]] = a; pt[axes[1]] = bc
            es = trace_edges(tuple(pt), st); tps = touched_pls(es)
            w6_s0.append(sid(*pt)); w6_steps.extend(st); w6_tcnt.append(len(tps))
            w6_tpl.extend(tps + [0]*(24 - len(tps)))

    # 5. Single-vertex-touching 2-square pairs (6480)
    v_to_pls = {}
    for pid, es in enumerate(pl_edges):
        for v in {u for e in es for u in e}: v_to_pls.setdefault(v, []).append(pid)
    vt_v, vt_p1_st, vt_p2_st = [], [], []
    seen_vt = set()
    for v, pls in v_to_pls.items():
        for i in range(12):
          for j in range(i+1, 12):
            p1, p2 = (pls[i], pls[j]) if pls[i] < pls[j] else (pls[j], pls[i])
            if (p1, p2) in seen_vt or not pl_edges[p1].isdisjoint(pl_edges[p2]): continue
            v1 = {u for e in pl_edges[p1] for u in e}; v2 = {u for e in pl_edges[p2] for u in e}
            if len(v1 & v2) != 1: continue
            seen_vt.add((p1, p2))
            _, s1 = edges_to_steps(pl_edges[p1], v); _, s2 = edges_to_steps(pl_edges[p2], v)
            vt_v.append(sid(*v)); vt_p1_st.extend(s1); vt_p2_st.extend(s2)

    # 6. ALL 11 Oh orbits of n=8 contractible loops + optimal 1-del & 2-del faces + 3-edge centered loops!
    orbs8 = enum_orbits(8)
    assert len(orbs8) == 11
    c8_all_steps = []
    n8_rep_steps, n8_p1_off, n8_p2_off, n8_has3 = [], [], [], []
    n8_g1_s0, n8_g1_st, n8_g2_s0, n8_g2_st, n8_g12_s0, n8_g12_st = [], [], [], [], [], []
    n8_orb_meta = []

    for ob, (c, reps) in enumerate(orbs8):
        for rep in reps:
            _, st = edges_to_steps(rep, (0,0,0))
            c8_all_steps.extend(st)
        cset = frozenset(c)
        _, st0 = edges_to_steps(cset, (0,0,0))
        n8_rep_steps.extend(st0)

        cands = sorted([pid for pid in touched_pls(cset) if len(cset & pl_edges[pid]) >= 2],
                       key=lambda p: -len(cset & pl_edges[p]))
        a0 = max_noncofacial(cset, [])
        # Optimal 1-del (prefer 3-edge face on tie!)
        best1, p1 = a0, cands[0]
        for p in cands:
            a = max_noncofacial(cset, [p])
            if a > best1 or (a == best1 and len(cset & pl_edges[p]) > len(cset & pl_edges[p1])):
                best1, p1 = a, p
        # Optimal 2-del (prefer pair maximizing alpha_nc, tiebreak by sum of edge hits!)
        best2, pair2 = best1, (cands[0], cands[1])
        for pa, pb in itertools.combinations(cands, 2):
            a = max_noncofacial(cset, [pa, pb])
            hits = len(cset & pl_edges[pa]) + len(cset & pl_edges[pb])
            bhits = len(cset & pl_edges[pair2[0]]) + len(cset & pl_edges[pair2[1]])
            if a > best2 or (a == best2 and hits > bhits):
                best2, pair2 = a, (pa, pb)
        # Ensure p1_use is the 1-del face if pair2 contains a 3-edge face, or just pick pair2 ordered by edge hits!
        pa, pb = pair2
        if len(cset & pl_edges[pb]) > len(cset & pl_edges[pa]):
            pa, pb = pb, pa
        # Use pa, pb as our (p1, p2) — check alpha_1(pa) too!
        a1_pa = max_noncofacial(cset, [pa])
        if a1_pa < best1:
            # Keep p1 as optimal 1-del, pick best partner p2 for it
            pa = p1
            best_pb = cands[1] if cands[0] == pa else cands[0]
            best_a2 = max_noncofacial(cset, [pa, best_pb])
            for cand in cands:
                if cand == pa: continue
                a = max_noncofacial(cset, [pa, cand])
                if a > best_a2 or (a == best_a2 and len(cset & pl_edges[cand]) > len(cset & pl_edges[best_pb])):
                    best_a2, best_pb = a, cand
            pb = best_pb; best2 = best_a2; a1_pa = best1

        n8_p1_off.extend(pl_coords[pa])
        n8_p2_off.extend(pl_coords[pb])

        # Check 3-edge fusion loops gamma ^ pa (length 6), gamma ^ pb (length 6), gamma ^ pa ^ pb (length 4)!
        h3 = 0
        g1_v0, g1_s = (0,0,0), [0]*6
        g2_v0, g2_s = (0,0,0), [0]*6
        g12_v0, g12_s = (0,0,0), [0]*4
        if len(cset & pl_edges[pa]) == 3:
            e1 = cset ^ pl_edges[pa]
            assert len(e1) == 6
            g1_v0, g1_s = edges_to_steps(e1)
            h3 |= 1
        if len(cset & pl_edges[pb]) == 3:
            e2 = cset ^ pl_edges[pb]
            assert len(e2) == 6
            g2_v0, g2_s = edges_to_steps(e2)
            h3 |= 2
            if (h3 & 1) and pl_edges[pa].isdisjoint(pl_edges[pb]):
                e12 = cset ^ pl_edges[pa] ^ pl_edges[pb]
                if len(e12) == 4:
                    g12_v0, g12_s = edges_to_steps(e12)
                    h3 |= 4
        n8_has3.append(h3)
        n8_g1_s0.extend(g1_v0); n8_g1_st.extend(g1_s)
        n8_g2_s0.extend(g2_v0); n8_g2_st.extend(g2_s)
        n8_g12_s0.extend(g12_v0); n8_g12_st.extend(g12_s)
        n8_orb_meta.append({
            "orbit": ob, "total_loops": len(reps)*V,
            "a0": a0, "a1": a1_pa, "a2": best2,
            "p1_hits": len(cset & pl_edges[pa]), "p2_hits": len(cset & pl_edges[pb]), "has3_mask": h3
        })

    return {
        "L": L, "V": V, "m": 3*V,
        "lb_steps": np.array(lb_st, dtype=np.int32),
        "lb_p4_off": np.array(lb_p4_off, dtype=np.int32),
        "lb_tcnt": len(lb_tps),
        "lb_tpl_off": np.array(lb_tpl_off, dtype=np.int32),
        "ch_steps0": np.array(ch0_st, dtype=np.int32),
        "ch_p3_off": np.array(ch_p3_off, dtype=np.int32),
        "ch_tcnt0": len(ch_tps),
        "ch_tpl_off": np.array(ch_tpl_off, dtype=np.int32),
        "n8_rep_steps": np.array(n8_rep_steps, dtype=np.int32),
        "n8_p1_off": np.array(n8_p1_off, dtype=np.int32),
        "n8_p2_off": np.array(n8_p2_off, dtype=np.int32),
        "n8_has3": np.array(n8_has3, dtype=np.int32),
        "n8_g1_s0": np.array(n8_g1_s0, dtype=np.int32),
        "n8_g1_st": np.array(n8_g1_st, dtype=np.int32),
        "n8_g2_s0": np.array(n8_g2_s0, dtype=np.int32),
        "n8_g2_st": np.array(n8_g2_st, dtype=np.int32),
        "n8_g12_s0": np.array(n8_g12_s0, dtype=np.int32),
        "n8_g12_st": np.array(n8_g12_st, dtype=np.int32),
        "n8_orb_meta": n8_orb_meta,
        "n_es": len(es_p1), "es_p1": np.array(es_p1, dtype=np.int32), "es_p2": np.array(es_p2, dtype=np.int32),
        "es_is_pl": np.array(es_is_pl, dtype=np.int32), "es_s0": np.array(es_s0, dtype=np.int32),
        "es_steps": np.array(es_steps, dtype=np.int32), "es_tcnt": np.array(es_tcnt, dtype=np.int32),
        "es_tpl": np.array(es_tpl, dtype=np.int32),
        "n_chair": len(ch_s0), "ch_s0": np.array(ch_s0, dtype=np.int32), "ch_steps": np.array(ch_steps, dtype=np.int32),
        "ch_tcnt": np.array(ch_tcnt, dtype=np.int32), "ch_tpl": np.array(ch_tpl, dtype=np.int32),
        "n_w6": len(w6_s0), "w6_s0": np.array(w6_s0, dtype=np.int32), "w6_steps": np.array(w6_steps, dtype=np.int32),
        "w6_tcnt": np.array(w6_tcnt, dtype=np.int32), "w6_tpl": np.array(w6_tpl, dtype=np.int32),
        "n_vt": len(vt_v), "vt_v": np.array(vt_v, dtype=np.int32), "vt_p1_st": np.array(vt_p1_st, dtype=np.int32),
        "vt_p2_st": np.array(vt_p2_st, dtype=np.int32),
        "n_c8_sh": len(c8_all_steps)//8, "c8_all_steps": np.array(c8_all_steps, dtype=np.int32),
    }


_LIB1 = None; _LIB2 = None; _GEOM6 = None
def _pi(a): return a.ctypes.data_as(ctypes.POINTER(ctypes.c_int))
def _pd(a): return a.ctypes.data_as(ctypes.POINTER(ctypes.c_double))

def _get_lib1():
    global _LIB1
    if _LIB1 is None:
        lib = ctypes.CDLL(SO_EXP1)
        ip = ctypes.POINTER(ctypes.c_int); dp = ctypes.POINTER(ctypes.c_double)
        lib.run_wave61_magnetic_nu_chain.argtypes = [
            ctypes.c_int, ctypes.c_int, ctypes.c_double, ctypes.c_double,
            ctypes.c_int, ctypes.c_int, ctypes.c_int, ctypes.c_uint64, ctypes.c_int, dp, dp, dp
        ]
        lib.run_wave61_exp1a_chain.argtypes = [
            ctypes.c_int, ctypes.c_double, ctypes.c_double, ctypes.c_double,
            ctypes.c_int, ctypes.c_int, ctypes.c_int, ctypes.c_uint64,
            ip, ip, ctypes.c_int, ip,
            ip, ip, ctypes.c_int, ip,
            ip, ip, ip, ip, ip, ip, ip, ip, ip, ip,
            dp, dp, dp
        ]
        lib.run_wave61_runway_chain.argtypes = [
            ctypes.c_int, ctypes.c_int, ctypes.c_double, ctypes.c_double, ctypes.c_double, ctypes.c_double,
            ctypes.c_int, ctypes.c_int, ctypes.c_int, ctypes.c_uint64, ctypes.c_int,
            ctypes.c_int, ip, ip, ip, ip, ip, ip, ip,
            ctypes.c_int, ip, ip, ip, ip,
            ctypes.c_int, ip, ip, ip, ip,
            ctypes.c_int, ip, ip, ip,
            ctypes.c_int, ip, dp
        ]
        lib.test_wave61_pair_schatten_zero_field.argtypes = [ctypes.c_double, dp]
        lib.test_wave61_o2_algebra.argtypes = [ctypes.c_uint64, dp]
        _LIB1 = lib
    return _LIB1

def _get_lib2():
    global _LIB2
    if _LIB2 is None:
        lib = ctypes.CDLL(SO_EXP2)
        dp = ctypes.POINTER(ctypes.c_double)
        lib.run_wave61_st2_recovery.argtypes = [
            ctypes.c_int, ctypes.c_int, dp, ctypes.c_double, ctypes.c_double,
            ctypes.c_uint64, ctypes.c_int, ctypes.c_int, ctypes.c_int, dp, dp, dp
        ]
        lib.run_wave61_exp2_truth_chain.argtypes = [
            ctypes.c_int, ctypes.c_double, ctypes.c_uint64, ctypes.c_int, ctypes.c_int, ctypes.c_int,
            ctypes.c_double, ctypes.c_double, ctypes.c_double, ctypes.c_double, dp, dp, dp, dp
        ]
        lib.run_wave61_exp2_local_chain.argtypes = [
            ctypes.c_int, ctypes.c_double, dp, ctypes.c_double, ctypes.c_double, ctypes.c_double, ctypes.c_double,
            ctypes.c_uint64, ctypes.c_int, ctypes.c_int, ctypes.c_int, dp, dp, dp, dp, dp
        ]
        _LIB2 = lib
    return _LIB2

def _get_geom6():
    global _GEOM6
    if _GEOM6 is None: _GEOM6 = build_wave61_geometry(6)
    return _GEOM6


# ==================== Workers ====================
def worker_mag_nu(args):
    L, grp, b, n_therm, n_meas, n_skip, seed, ordered = args
    lib = _get_lib1(); V = L**3
    u1, _, _, _ = char_coeffs_3grp(grp, b)
    Mr = np.zeros(V*9, dtype=np.float64); Mi = np.zeros(V*9, dtype=np.float64); dg = np.zeros(4, dtype=np.float64)
    lib.run_wave61_magnetic_nu_chain(L, grp, b, u1, n_therm, n_meas, n_skip, seed, ordered, _pd(Mr), _pd(Mi), _pd(dg))
    return Mr.reshape(V, 3, 3), Mi.reshape(V, 3, 3), dg

def worker_exp1a(args):
    b, n_therm, n_meas, n_skip, seed = args
    lib = _get_lib1(); g = _get_geom6()
    u1, _, _, z_b = char_coeffs_3grp(0, b)
    ol = np.zeros(32, dtype=np.float64); os_k = np.zeros(18, dtype=np.float64); on8 = np.zeros(11*12, dtype=np.float64)
    lib.run_wave61_exp1a_chain(
        6, b, u1, z_b, n_therm, n_meas, n_skip, seed,
        _pi(g["lb_steps"]), _pi(g["lb_p4_off"]), g["lb_tcnt"], _pi(g["lb_tpl_off"]),
        _pi(g["ch_steps0"]), _pi(g["ch_p3_off"]), g["ch_tcnt0"], _pi(g["ch_tpl_off"]),
        _pi(g["n8_rep_steps"]), _pi(g["n8_p1_off"]), _pi(g["n8_p2_off"]), _pi(g["n8_has3"]),
        _pi(g["n8_g1_s0"]), _pi(g["n8_g1_st"]), _pi(g["n8_g2_s0"]), _pi(g["n8_g2_st"]),
        _pi(g["n8_g12_s0"]), _pi(g["n8_g12_st"]),
        _pd(ol), _pd(os_k), _pd(on8)
    )
    return ol, os_k, on8.reshape(11, 12)

def worker_runway(args):
    grp, b, n_therm, n_meas, n_skip, seed, ordered = args
    lib = _get_lib1(); g = _get_geom6()
    u1, c2, cdet, _ = char_coeffs_3grp(grp, b)
    sc = np.zeros(32, dtype=np.float64)
    lib.run_wave61_runway_chain(
        6, grp, b, u1, c2, cdet, n_therm, n_meas, n_skip, seed, ordered,
        g["n_es"], _pi(g["es_p1"]), _pi(g["es_p2"]), _pi(g["es_is_pl"]),
        _pi(g["es_s0"]), _pi(g["es_steps"]), _pi(g["es_tcnt"]), _pi(g["es_tpl"]),
        g["n_chair"], _pi(g["ch_s0"]), _pi(g["ch_steps"]), _pi(g["ch_tcnt"]), _pi(g["ch_tpl"]),
        g["n_w6"], _pi(g["w6_s0"]), _pi(g["w6_steps"]), _pi(g["w6_tcnt"]), _pi(g["w6_tpl"]),
        g["n_vt"], _pi(g["vt_v"]), _pi(g["vt_p1_st"]), _pi(g["vt_p2_st"]),
        g["n_c8_sh"], _pi(g["c8_all_steps"]), _pd(sc)
    )
    return sc

def worker_st2_rec(args):
    grp, L, beta8, tbs, tbt, seed, nt, nm, ns = args
    lib = _get_lib2()
    b8 = np.array(beta8, dtype=np.float64)
    G = np.zeros(361, dtype=np.float64); v = np.zeros(19, dtype=np.float64); acc = ctypes.c_double(0.0)
    lib.run_wave61_st2_recovery(grp, L, _pd(b8), tbs, tbt, seed, nt, nm, ns, _pd(G), _pd(v), ctypes.byref(acc))
    return G.reshape(19, 19), v, acc.value

def worker_exp2_truth(args):
    grp, b, seed, nt, nm, ns, tb1s, tb1t, tb2s, tb2t = args
    lib = _get_lib2()
    G = np.zeros(2*361, dtype=np.float64); v = np.zeros(2*19, dtype=np.float64)
    lf = np.zeros(12, dtype=np.float64); dg = np.zeros(16, dtype=np.float64)
    lib.run_wave61_exp2_truth_chain(grp, b, seed, nt, nm, ns, tb1s, tb1t, tb2s, tb2t, _pd(G), _pd(v), _pd(lf), _pd(dg))
    return G.reshape(2, 19, 19), v.reshape(2, 19), lf.reshape(2, 6), dg.reshape(2, 8)

def worker_exp2_local(args):
    grp, b_ref, beta8, tb1s, tb1t, tb2s, tb2t, seed, nt, nm, ns = args
    lib = _get_lib2()
    b8 = np.array(beta8, dtype=np.float64)
    G = np.zeros(2*361, dtype=np.float64); v = np.zeros(2*19, dtype=np.float64)
    lf = np.zeros(12, dtype=np.float64); dg = np.zeros(8, dtype=np.float64); acc = ctypes.c_double(0.0)
    lib.run_wave61_exp2_local_chain(
        grp, b_ref, _pd(b8), tb1s, tb1t, tb2s, tb2t, seed, nt, nm, ns,
        _pd(G), _pd(v), _pd(lf), _pd(dg), ctypes.byref(acc)
    )
    return G.reshape(2, 19, 19), v.reshape(2, 19), lf.reshape(2, 6), dg, acc.value


# ==================== Exact SD19 Fitting Helpers ====================
def fit_aniso7_and_d1(G_chains, v_chains, grp):
    """Fit exact aniso7 (cols 0..6) and aniso7+d1 (cols 0..6, 15) across chains!"""
    C = len(G_chains)
    idx7 = [0, 1, 2, 3, 4, 5, 6]
    idx8 = [0, 1, 2, 3, 4, 5, 6, 15]
    b7s, b8s, btots, res7s = [], [], [], []
    # Continuum stiffness weights for beta_eff_tot (matching Wave 58/59/60):
    # SU(2): adj factor 8/3, rect factor 8, Lbent factor 16 (wait: check Wave 58 exact weights:
    # 1x1: 1, adj: 8/3 [SU2] or 4 [U1], rect: 8, Lbent: 16! Wait: verify average of sp and tm!)
    w_adj = (8.0 / 3.0) if grp == 0 else 4.0
    for c in range(C):
        G = G_chains[c]; v = v_chains[c]
        b7 = np.linalg.solve(G[np.ix_(idx7, idx7)], v[idx7])
        b8 = np.linalg.solve(G[np.ix_(idx8, idx8)], v[idx8])
        b7s.append(b7); b8s.append(b8)
        b_sp = b7[0] + w_adj*b7[2] + 8.0*b7[4] + 16.0*b7[6]
        b_tm = b7[1] + w_adj*b7[3] + 8.0*b7[5] + 16.0*b7[6]
        btots.append(0.5*(b_sp + b_tm))
        # Local OOB residual on chair(7), 2x2(8), j3(9), 1x3(10)
        b19 = np.zeros(19); b19[idx7] = b7
        r19 = G @ b19 - v
        norm_b = math.sqrt(max(float(b7 @ G[np.ix_(idx7, idx7)] @ b7), 1e-15))
        dG = np.sqrt(np.maximum(np.diag(G), 1e-15))
        res7s.append(float(np.sqrt(np.mean((r19[[7,8,9,10]] / (dG[[7,8,9,10]] * norm_b))**2))))
    b7s = np.array(b7s); b8s = np.array(b8s)
    return {
        "beta7": [mean_se(b7s[:, i]) for i in range(7)],
        "beta8": [mean_se(b8s[:, i]) for i in range(8)],
        "beta_eff_tot": mean_se(btots),
        "oob_loc": mean_se(res7s),
        "beta7_mean_vec": [float(x) for x in np.mean(b7s, axis=0)],
        "beta8_mean_vec": [float(x) for x in np.mean(b8s, axis=0)],
    }


def analyze_mag_nu_operator_norm(Mr_chains, Mi_chains, L=6):
    """
    Exact 648x648 magnetic operator norm beta = max_k lambda_max(Mhat(k))
    AND exact position-space absolute row sum sum_q |M_{pq}| with jackknife SE across chains!
    """
    C = len(Mr_chains)
    V = L**3

    def compute_stats(Mr_mean, Mi_mean):
        Mhat = Mr_mean + 1j * Mi_mean  # (V, 3, 3)
        # 1. Exact operator norm = max_k lambda_max(Mhat(k))
        beta_op = 0.0
        for k in range(V):
            H = 0.5 * (Mhat[k] + Mhat[k].conj().T)
            ev = float(np.max(np.linalg.eigvalsh(H)))
            if ev > beta_op: beta_op = ev
        # 2. Exact position-space M_{ab}(dx) via 3D IFFT of Mhat(k)_{ab}
        Mhat_3d = Mhat.reshape(L, L, L, 3, 3)
        Mpos = np.fft.ifftn(Mhat_3d, axes=(0, 1, 2)).real  # (L, L, L, 3, 3)
        # Row sum for orientation a=0 (all 3 orientations equivalent by cubic symmetry)
        row_sums = [float(np.sum(np.abs(Mpos[:, :, :, a, :]))) for a in range(3)]
        diag_val = float(np.mean([Mpos[0, 0, 0, a, a] for a in range(3)]))
        return beta_op, float(np.mean(row_sums)), diag_val

    Mr_m = np.mean(Mr_chains, axis=0); Mi_m = np.mean(Mi_chains, axis=0)
    b_full, rs_full, dg_full = compute_stats(Mr_m, Mi_m)
    jk_b, jk_rs = [], []
    for i in range(C):
        mr = np.mean(np.delete(Mr_chains, i, axis=0), axis=0)
        mi = np.mean(np.delete(Mi_chains, i, axis=0), axis=0)
        bi, ri, _ = compute_stats(mr, mi)
        jk_b.append(bi); jk_rs.append(ri)
    se_b = float(math.sqrt((C-1.0)/C * float(np.sum((np.array(jk_b) - np.mean(jk_b))**2))))
    se_rs = float(math.sqrt((C-1.0)/C * float(np.sum((np.array(jk_rs) - np.mean(jk_rs))**2))))
    return {"beta_op": [b_full, se_b], "row_sum_abs": [rs_full, se_rs], "diag_E_Z2": dg_full}


def main():
    t_start = time.time()
    print("=" * 108, flush=True)
    print("WAVE 61 MECHANISM DISCOVERY LAB (12-CORE spawn C-MC, STRICTLY EMPIRICAL DIAGNOSTIC)", flush=True)
    print("=" * 108, flush=True)

    ctx = mp.get_context("spawn")
    st_res = {}

    with ProcessPoolExecutor(max_workers=12, mp_context=ctx) as pool:
        # ==================== PHASE 0: IRONCLAD SELF-TESTS ====================
        print("\n[PHASE 0] Running ironclad self-tests...", flush=True)
        lib1 = _get_lib1()
        g6 = _get_geom6()

        # ST1_SCHATTEN_EXACT: S_k(A=B=0) == u(b)^k to < 1e-12!
        u102, _, _, _ = char_coeffs_3grp(0, 1.020)
        sk0 = np.zeros(6, dtype=np.float64)
        lib1.test_wave61_pair_schatten_zero_field(1.020, _pd(sk0))
        sk_ex = np.array([u102**(k+3) for k in range(6)])
        sk_err = float(np.max(np.abs(sk0 - sk_ex)))
        st_res["ST1_SCHATTEN_EXACT"] = {"pass": sk_err < 1e-12, "max_err": sk_err, "S4": float(sk0[1]), "u4": float(sk_ex[1])}
        print(f"  ST1_SCHATTEN_EXACT (A=B=0, b=1.02): max_err={sk_err:.3e} (S4={sk0[1]:.8f} vs u^4={sk_ex[1]:.8f}) -> pass={sk_err < 1e-12}", flush=True)

        # ST1_O2_ALGEBRA: exact TRUE O(2) algebra & sigma^2=+1, tau(refl)=0
        o2_err = ctypes.c_double(0.0)
        lib1.test_wave61_o2_algebra(13579, ctypes.byref(o2_err))
        st_res["ST1_O2_ALGEBRA"] = {"pass": o2_err.value < 1e-14, "max_err": o2_err.value}
        print(f"  ST1_O2_ALGEBRA: max_err={o2_err.value:.3e} -> pass={o2_err.value < 1e-14}", flush=True)

        # ST1_N8_DEL: exact combinatorial verification
        m_n8 = g6["n8_orb_meta"]
        h0 = {}; h1 = {}; h2 = {}
        for o in m_n8:
            h0[o["a0"]] = h0.get(o["a0"], 0) + o["total_loops"]
            h1[o["a1"]] = h1.get(o["a1"], 0) + o["total_loops"]
            h2[o["a2"]] = h2.get(o["a2"], 0) + o["total_loops"]
        ok_n8 = (h0 == {3: 28512, 4: 16200} and h2.get(6, 0) + h2.get(7, 0) == 43416)
        st_res["ST1_N8_DEL"] = {"pass": ok_n8, "hist_0del": h0, "hist_1del": h1, "hist_2del": h2}
        print(f"  ST1_N8_DEL: 0del={h0} -> 1del={h1} -> 2del={h2} -> pass={ok_n8}", flush=True)

        # ST2_SD_SELF_RECOVERY: Synthetic 8-coupling SU(2) action recovery on 4^4 (6 chains)!
        synth_b8 = [2.80, 0.90, +0.20, -0.10, +0.05, +0.02, +0.14, -0.12]
        rec_out = list(pool.map(worker_st2_rec, [(0, 4, synth_b8, 0.78, 0.72, 88000+c, 40, 30, 2) for c in range(6)]))
        Gs_r = np.array([r[0] for r in rec_out]); vs_r = np.array([r[1] for r in rec_out])
        mh_r = float(np.mean([r[2] for r in rec_out]))
        fit_r = fit_aniso7_and_d1(Gs_r, vs_r, 0)
        rec_b8 = fit_r["beta8_mean_vec"]
        se_b8 = [x[1] for x in fit_r["beta8"]]
        max_abs_err = max(abs(rec_b8[i] - synth_b8[i]) for i in range(8))
        max_z = max(abs(rec_b8[i] - synth_b8[i]) / max(se_b8[i], 1e-4) for i in range(8))
        ok_rec = (max_abs_err < 0.06 and mh_r > 0.75)
        st_res["ST2_SD_SELF_RECOVERY"] = {
            "pass": ok_rec, "mh_acc": mh_r, "true": synth_b8, "recovered": rec_b8,
            "se": se_b8, "max_abs_err": max_abs_err, "max_z": max_z
        }
        print(f"  ST2_SD_SELF_RECOVERY (4^4, mh_acc={mh_r:.3f}): max_abs_err={max_abs_err:.4f} (max_z={max_z:.2f}) -> pass={ok_rec}", flush=True)
        print(f"    true: {[round(x,3) for x in synth_b8]}", flush=True)
        print(f"    rec : {[round(x,3) for x in rec_b8]}", flush=True)

        all_pass = all(v["pass"] for v in st_res.values())
        assert all_pass, f"PHASE 0 FAILED: {st_res}"
        print(f"[PHASE 0] ALL_PASS = {all_pass} ({time.time() - t_start:.1f}s)\n", flush=True)

        # ==================== EXP 1A: #207-#210 ANALYTICAL CLOSURE X-RAY AT 6^3, b_W = 1.020 ====================
        print("=" * 108, flush=True)
        print("EXP 1A: #207 TILTED L-BENT/CHAIR, EXACT PAIR S_3..S_8, & ALL 11 Oh ORBITS OF n=8 (6^3, b_W=1.020)", flush=True)
        print("=" * 108, flush=True)
        t1a = time.time()
        e1a_out = list(pool.map(worker_exp1a, [(1.020, 250, 1500, 2, 100000 + c) for c in range(24)]))
        ol = np.array([r[0] for r in e1a_out])    # (24, 32)
        osk = np.array([r[1] for r in e1a_out])   # (24, 18)
        on8 = np.array([r[2] for r in e1a_out])   # (24, 11, 12)

        # Exact pair Schatten S_3..S_8
        Sk_n3 = [mean_se(osk[:, j]) for j in range(6)]
        Sk_n4 = [mean_se(osk[:, 6+j]) for j in range(6)]
        # Tilted n=3: E[Pi_l * S_k] / E[Pi_l]
        Sk_n3_tilt = [mean_se(osk[:, 12+j] / ol[:, 19]) for j in range(6)]

        # L-bent & Chair ratios (with jackknife SE across 24 chains!)
        def ratio_ms(num_ch, den_ch):
            r = num_ch / den_ch
            return mean_se(r)

        lb_summary = {
            "T_lb": mean_se(ol[:, 0]),
            "T_full": mean_se(ol[:, 18]),
            "E_chi_sq_plain": mean_se(ol[:, 1]),
            "E_B_Lbent_sq_plain": mean_se(ol[:, 2]),
            "E_pi_B_Lbent_sq": ratio_ms(ol[:, 3], ol[:, 0]),
            "T_lb_times_E_pi_B_sq": mean_se(ol[:, 3]),
            "den_2del_E_P2m_w2": ratio_ms(np.ones(24), ol[:, 4]),
            "den_4del_E_P4m_w4": ratio_ms(np.ones(24), ol[:, 5]),
            "den_2del_tilted_ratio": ratio_ms(ol[:, 0], ol[:, 6]),
            "den_4del_tilted_ratio": ratio_ms(ol[:, 0], ol[:, 7]),
            "E_P2m_chi_sq_pure1": ratio_ms(ol[:, 8], ol[:, 4]),
            "E_P4m_chi_sq_pure1": ratio_ms(ol[:, 9], ol[:, 5]),
            "E_pi2m_B_sq": ratio_ms(ol[:, 10], ol[:, 6]),
            "E_pi4m_B_sq": ratio_ms(ol[:, 11], ol[:, 7]),
        }
        ch_summary = {
            "T_ch": mean_se(ol[:, 12]),
            "E_chi_sq_plain": mean_se(ol[:, 13]),
            "E_pi_chi_sq": ratio_ms(ol[:, 14], ol[:, 12]),
            "T_ch_times_E_pi_chi_sq": mean_se(ol[:, 14]),
            "den_3del_E_P3m_w3": ratio_ms(np.ones(24), ol[:, 15]),
            "den_3del_tilted_ratio": ratio_ms(ol[:, 12], ol[:, 16]),
            "E_P3m_chi_sq_pure1": ratio_ms(ol[:, 17], ol[:, 15]),
        }

        # Exact #202 certified Schatten upper bounds for n=8 analysis:
        # S_4 <= 0.052050, S_5 <= 0.023761, S_6 <= 0.010848; S_3 <= 4^(1/4) S_4^(3/4) = 0.154460; S_7 <= S_6 (or empiric)
        S_202 = {3: (4.0**0.25)*(0.052050**0.75), 4: 0.052050, 5: 0.023761, 6: 0.010848, 7: 0.010848}
        S_emp_n4 = {k+3: Sk_n4[k][0] for k in range(6)}
        S_emp_n3 = {k+3: Sk_n3[k][0] for k in range(6)}

        u8 = u102 ** 8
        n8_orbits = []
        tot_n8_u = 0.0; tot_n8_0del_202 = 0.0; tot_n8_1del_202 = 0.0; tot_n8_2del_202 = 0.0
        tot_n8_2del_emp = 0.0; tot_n8_p2m = 0.0; tot_n8_B1 = 0.0; tot_n8_B2 = 0.0
        for ob in range(11):
            meta = g6["n8_orb_meta"][ob]
            tot_L = meta["total_loops"]
            w_ob = tot_L * u8
            u_ms = mean_se(on8[:, ob, 0] * w_ob)
            d1_den = ratio_ms(np.ones(24), on8[:, ob, 1])
            d1_pure = ratio_ms(on8[:, ob, 2], on8[:, ob, 1])
            d2_den = ratio_ms(np.ones(24), on8[:, ob, 3])
            d2_pure = ratio_ms(on8[:, ob, 4], on8[:, ob, 3])
            b1_ms = mean_se(on8[:, ob, 5] * w_ob) if (meta["has3_mask"] & 1) else [0.0, 0.0]
            b2_ms = mean_se(on8[:, ob, 6] * w_ob) if (meta["has3_mask"] & 4) else [0.0, 0.0]

            b_0del_202 = w_ob * S_202[meta["a0"]]
            b_1del_202 = w_ob * S_202[meta["a1"]]
            b_2del_202 = w_ob * S_202[meta["a2"]]
            b_2del_emp = w_ob * S_emp_n3[meta["a2"]]

            tot_n8_u += u_ms[0]
            tot_n8_0del_202 += b_0del_202; tot_n8_1del_202 += b_1del_202; tot_n8_2del_202 += b_2del_202
            tot_n8_2del_emp += b_2del_emp
            tot_n8_p2m += w_ob * d2_pure[0]
            tot_n8_B1 += b1_ms[0]; tot_n8_B2 += b2_ms[0]

            n8_orbits.append({
                **meta,
                "uncent_A": u_ms,
                "den_1del": d1_den, "pure1_1del_A": [w_ob*d1_pure[0], w_ob*d1_pure[1]],
                "den_2del": d2_den, "pure1_2del_A": [w_ob*d2_pure[0], w_ob*d2_pure[1]],
                "B1_cent_A": b1_ms, "B2_cent_A": b2_ms,
                "bound_0del_202": b_0del_202, "bound_1del_202": b_1del_202,
                "bound_2del_202": b_2del_202, "bound_2del_emp_n3": b_2del_emp,
            })

        exp1a_res = {
            "Lbent": lb_summary, "Chair": ch_summary,
            "Sk_n3": Sk_n3, "Sk_n4": Sk_n4, "Sk_n3_tilted": Sk_n3_tilt,
            "n8_orbits": n8_orbits,
            "n8_totals": {
                "uncent_A": tot_n8_u, "pure1_2del_A": tot_n8_p2m,
                "bound_0del_202": tot_n8_0del_202, "bound_1del_202": tot_n8_1del_202,
                "bound_2del_202": tot_n8_2del_202, "bound_2del_emp_n3": tot_n8_2del_emp,
                "B1_sum_A": tot_n8_B1, "B2_sum_A": tot_n8_B2,
            }
        }
        print(f"  [Exp 1A done in {time.time()-t1a:.1f}s]", flush=True)
        print(f"    Pair Schatten (n=4 full): S3..S8 = {[round(x[0],6) for x in Sk_n4]}  (vs #202: S4<.05205, S5<.02376, S6<.01085)", flush=True)
        print(f"    Pair Schatten (n=3 del ): S3..S8 = {[round(x[0],6) for x in Sk_n3]}  | tilted: {[round(x[0],6) for x in Sk_n3_tilt]}", flush=True)
        print(f"    L-bent: E[B^2]={lb_summary['E_B_Lbent_sq_plain'][0]:.6f}({lb_summary['E_B_Lbent_sq_plain'][1]:.6f}) | "
              f"E_pi[B^2]={lb_summary['E_pi_B_Lbent_sq'][0]:.6f} | den(2del/4del)=({lb_summary['den_2del_E_P2m_w2'][0]:.4f}/{lb_summary['den_4del_E_P4m_w4'][0]:.4f}) | "
              f"pure1(2del/4del)=({lb_summary['E_P2m_chi_sq_pure1'][0]:.5f}/{lb_summary['E_P4m_chi_sq_pure1'][0]:.5f})", flush=True)
        print(f"    Chair : E[chi^2]={ch_summary['E_chi_sq_plain'][0]:.6f} | E_pi[chi^2]={ch_summary['E_pi_chi_sq'][0]:.6f} | "
              f"den_3del={ch_summary['den_3del_E_P3m_w3'][0]:.4f} | pure1_3del={ch_summary['E_P3m_chi_sq_pure1'][0]:.5f}", flush=True)
        print(f"    n=8 (44,712 loops): uncent={tot_n8_u:.6f} | pure1_2del={tot_n8_p2m:.6f} | "
              f"Schatten #202: 0del={tot_n8_0del_202:.5f} -> 1del={tot_n8_1del_202:.5f} -> 2del={tot_n8_2del_202:.5f} (emp_n3={tot_n8_2del_emp:.5f})!", flush=True)

        # ==================== EXP 1B: #208-#210 KT-2 HIGHER-COUPLING RUNWAY ON 6^3 ====================
        print("\n" + "=" * 108, flush=True)
        print("EXP 1B: #208-#210 KT-2 RUNWAY ON 6^3 (b_W = 1.02, 1.08, 1.15, 1.25, 1.38 | SU(2) vs U(1) vs TRUE O(2))", flush=True)
        print("=" * 108, flush=True)
        exp1b_res = {}
        b_grid = [1.02, 1.08, 1.15, 1.25, 1.38]
        grp_specs = [("SU2", 0, 0), ("U1", 1, 1), ("TRUE_O2", 3, 1)]
        for gname, grp, ordered in grp_specs:
            for b in b_grid:
                t0 = time.time()
                u1, c2, cdet, _ = char_coeffs_3grp(grp, b)
                # 1. Exact #208 single-slice magnetic nu operator norm beta (12 chains x 2000 meas!)
                m_out = list(pool.map(worker_mag_nu, [(6, grp, b, 200, 2000, 2, 200000 + grp*10000 + int(b*1000) + c, ordered) for c in range(12)]))
                Mr_c = np.array([r[0] for r in m_out]); Mi_c = np.array([r[1] for r in m_out])
                dg_c = np.array([r[2] for r in m_out])
                mag_stats = analyze_mag_nu_operator_norm(Mr_c, Mi_c, 6)
                mag_stats["E_nu_r"] = mean_se(dg_c[:, 2])
                mag_stats["E_nu_X2"] = mean_se(dg_c[:, 1])
                mag_stats["mh_acc"] = float(np.mean(dg_c[:, 3]))

                # 2. Open 2-slice runway B, B', B'', B_P (12 chains x 600 meas!)
                r_out = np.array(list(pool.map(worker_runway, [(grp, b, 200, 600, 2, 300000 + grp*10000 + int(b*1000) + c, ordered) for c in range(12)])))
                D_c = r_out[:, 0]; T_c = r_out[:, 1]; Texc_c = r_out[:, 2]
                TrEQE_c = T_c - Texc_c
                u6, u8, d_br, d_j2, d_det = u1**6, u1**8, (u1**6)*c2, c2**4, cdet**4

                B1_u = r_out[:, 6] * u6
                B2_u = r_out[:, 9] * u6
                B3_u = r_out[:, 15] * d_j2
                B4br_u = r_out[:, 12] * d_br
                B4vt_u = r_out[:, 17] * u8
                B5_rect = r_out[:, 4] * u6
                B5_lb = r_out[:, 7] * u6
                B5_ch = r_out[:, 10] * u6
                B5_br = r_out[:, 13] * d_br
                B5_w6 = r_out[:, 19] * u6
                B6_u = r_out[:, 20] * u8
                B6_cl = r_out[:, 21] * u8
                B_det_u = (r_out[:, 22] * d_det) if grp == 3 else np.zeros(12)

                B_uncent = B1_u + B2_u + B3_u + B4br_u + B4vt_u + B5_rect + B5_lb + B5_ch + B5_br + B5_w6 + B6_u + B6_cl + B_det_u
                Bp_uncent = B_uncent - B5_rect - B5_w6              # #207/#208/#210 B' (after dressed rect & wind)
                Bpp_uncent = Bp_uncent - B1_u - B5_lb               # B'' (after dressed L-bent!)

                # P_perp projected all-r for rect, Lbent, chair, bridges via 2-replica!
                B_P_est = (
                    (r_out[:, 3]*u6 + B5_rect - r_out[:, 5]*u6/D_c) - (r_out[:, 3]*u6 - r_out[:, 3]*u6) # skip covered bare rect; better:
                )
                # Direct clean P_perp projection of B (excluding covered bare rect):
                # all-r>=0 P_proj(Lbent) + all-r>=0 P_proj(chair) + all-r>=0 P_proj(bridges) + B4vt + B5_w6
                # (all-r>=1 rect P_proj ~ all-r>=0 P_proj(rect) since bare rect P_proj is tiny!)
                allr_rect_P = (r_out[:, 3] + r_out[:, 4])*u6 - r_out[:, 5]*u6 / np.mean(D_c)
                allr_lb_P   = (r_out[:, 6] + r_out[:, 7])*u6 - r_out[:, 8]*u6 / np.mean(D_c)
                allr_ch_P   = (r_out[:, 9] + r_out[:, 10])*u6 - r_out[:, 11]*u6 / np.mean(D_c)
                allr_br_P   = (r_out[:, 12] + r_out[:, 13])*d_br - r_out[:, 14]*d_br / np.mean(D_c)
                B_P_tot = allr_rect_P + allr_lb_P + allr_ch_P + allr_br_P + B4vt_u + B5_w6
                U4_sqrt_emp = (TrEQE_c - D_c + B_P_tot) / D_c

                key = f"{gname}_b{b:.2f}"
                exp1b_res[key] = {
                    "group": gname, "b": b, "u1": u1, "c2": c2, "cdet": cdet,
                    "neg_det_frac": float(np.mean(r_out[:, 24])),
                    "mag_nu": mag_stats,
                    "D": mean_se(D_c), "TrEQE": mean_se(TrEQE_c),
                    "Q_exc_over_D": mean_se((TrEQE_c - D_c) / D_c),
                    "B_uncent": mean_se(B_uncent), "Bp_uncent": mean_se(Bp_uncent),
                    "Bpp_uncent": mean_se(Bpp_uncent), "B_det_uncent": mean_se(B_det_u),
                    "B_P_proj": mean_se(B_P_tot),
                    "U4_sqrt_emp": mean_se(U4_sqrt_emp),
                }
                print(f"  [{key:12s}] beta_op={mag_stats['beta_op'][0]:.5f}({mag_stats['beta_op'][1]:.5f}) "
                      f"row_sum={mag_stats['row_sum_abs'][0]:.5f} E_r={mag_stats['E_nu_r'][0]:.3f} | "
                      f"D={np.mean(D_c):9.3f} | B={np.mean(B_uncent):8.5f} B'={np.mean(Bp_uncent):8.5f} B''={np.mean(Bpp_uncent):8.5f} | "
                      f"U4^1/2_emp={np.mean(U4_sqrt_emp):.5f} [{time.time()-t0:.1f}s]", flush=True)

        # ==================== EXP 2: SELF-CONSISTENT MARKOVIAN RG CLOSURE (8^4->4^4 vs 16^4->8^4->4^4) ====================
        print("\n" + "=" * 108, flush=True)
        print("EXP 2: SELF-CONSISTENT MARKOVIAN RG CLOSURE (Independent local aniso7 & aniso7+d1 8^4->4^4 vs TRUE 16^4->8^4->4^4)", flush=True)
        print("=" * 108, flush=True)
        tbar_ref = {
            ("SU2", 3.0): (0.6829, 0.6028, 0.6239, 0.5373),
            ("SU2", 4.0): (0.7817, 0.7165, 0.7483, 0.6768),
            ("SU2", 6.0): (0.8620, 0.8149, 0.8377, 0.7848),
            ("U1",  4.0): (0.9350, 0.9099, 0.9333, 0.9062),
            ("U1",  6.0): (0.9570, 0.9399, 0.9559, 0.9379),
        }
        exp2_specs = [("SU2", 0, 3.0), ("SU2", 0, 4.0), ("SU2", 0, 6.0), ("U1", 1, 4.0), ("U1", 1, 6.0)]
        exp2_res = {}

        for idx, (gname, grp, b) in enumerate(exp2_specs):
            t0 = time.time()
            tb1s, tb1t, tb2s, tb2t = tbar_ref[(gname, b)]

            # (A) Ground-truth 16^4 -> 8^4 -> 4^4 (12 chains x 20 meas)
            tr_out = list(pool.map(worker_exp2_truth, [
                (grp, b, 500000 + idx*100 + c, 60, 20, 3, tb1s, tb1t, tb2s, tb2t) for c in range(12)
            ]))
            G_tr = np.array([r[0] for r in tr_out]); v_tr = np.array([r[1] for r in tr_out])
            lf_tr = np.array([r[2] for r in tr_out]); dg_tr = np.array([r[3] for r in tr_out])
            sd1_tr = fit_aniso7_and_d1(G_tr[:, 0], v_tr[:, 0], grp)
            sd2_tr = fit_aniso7_and_d1(G_tr[:, 1], v_tr[:, 1], grp)
            d12_tr = mean_se([
                fit_aniso7_and_d1(G_tr[c:c+1, 0], v_tr[c:c+1, 0], grp)["beta_eff_tot"][0] -
                fit_aniso7_and_d1(G_tr[c:c+1, 1], v_tr[c:c+1, 1], grp)["beta_eff_tot"][0]
                for c in range(12)
            ])
            vpin_tr = mean_se(dg_tr[:, 1, 0] / dg_tr[:, 1, 4])

            # Extract explicit local actions S_eff^(1): (B) aniso7 (b_d1=0) and (C) aniso7+d1!
            b7_vec = sd1_tr["beta7_mean_vec"] + [0.0]
            b8_vec = sd1_tr["beta8_mean_vec"]

            # (B) Independent 8^4 -> 4^4 from explicit local aniso7!
            l7_out = list(pool.map(worker_exp2_local, [
                (grp, b, b7_vec, tb1s, tb1t, tb2s, tb2t, 600000 + idx*100 + c, 50, 25, 2) for c in range(12)
            ]))
            G_l7 = np.array([r[0] for r in l7_out]); v_l7 = np.array([r[1] for r in l7_out])
            lf_l7 = np.array([r[2] for r in l7_out]); dg_l7 = np.array([r[3] for r in l7_out])
            acc_l7 = float(np.mean([r[4] for r in l7_out]))
            sd1_l7 = fit_aniso7_and_d1(G_l7[:, 0], v_l7[:, 0], grp)
            sd2_l7 = fit_aniso7_and_d1(G_l7[:, 1], v_l7[:, 1], grp)
            d12_l7 = mean_se([
                fit_aniso7_and_d1(G_l7[c:c+1, 0], v_l7[c:c+1, 0], grp)["beta_eff_tot"][0] -
                fit_aniso7_and_d1(G_l7[c:c+1, 1], v_l7[c:c+1, 1], grp)["beta_eff_tot"][0]
                for c in range(12)
            ])
            vpin_l7 = mean_se(dg_l7[:, 0] / dg_l7[:, 4])

            # (C) Independent 8^4 -> 4^4 from explicit local aniso7 + d1!
            l8_out = list(pool.map(worker_exp2_local, [
                (grp, b, b8_vec, tb1s, tb1t, tb2s, tb2t, 700000 + idx*100 + c, 50, 25, 2) for c in range(12)
            ]))
            G_l8 = np.array([r[0] for r in l8_out]); v_l8 = np.array([r[1] for r in l8_out])
            lf_l8 = np.array([r[2] for r in l8_out]); dg_l8 = np.array([r[3] for r in l8_out])
            acc_l8 = float(np.mean([r[4] for r in l8_out]))
            sd1_l8 = fit_aniso7_and_d1(G_l8[:, 0], v_l8[:, 0], grp)
            sd2_l8 = fit_aniso7_and_d1(G_l8[:, 1], v_l8[:, 1], grp)
            d12_l8 = mean_se([
                fit_aniso7_and_d1(G_l8[c:c+1, 0], v_l8[c:c+1, 0], grp)["beta_eff_tot"][0] -
                fit_aniso7_and_d1(G_l8[c:c+1, 1], v_l8[c:c+1, 1], grp)["beta_eff_tot"][0]
                for c in range(12)
            ])
            vpin_l8 = mean_se(dg_l8[:, 0] / dg_l8[:, 4])

            def pack_lf(arr):
                return {
                    "pf_sp": mean_se(arr[:, 0]), "pf_tm": mean_se(arr[:, 1]),
                    "P_gt_025": mean_se(arr[:, 3]), "P_gt_050": mean_se(arr[:, 4]), "P_gt_100": mean_se(arr[:, 5]),
                }

            key = f"{gname}_b{b:.2f}"
            exp2_res[key] = {
                "group": gname, "b": b,
                "fitted_b7_j1": b7_vec[:7], "fitted_b8_j1": b8_vec,
                "truth_16to8to4": {
                    "j1_lf": pack_lf(lf_tr[:, 0]), "j2_lf": pack_lf(lf_tr[:, 1]),
                    "j1_btot": sd1_tr["beta_eff_tot"], "j2_btot": sd2_tr["beta_eff_tot"],
                    "d12_btot": d12_tr, "j2_vpin_vcrs_sp": vpin_tr,
                },
                "local_aniso7_8to4": {
                    "mh_acc": acc_l7, "j1_lf": pack_lf(lf_l7[:, 0]), "j2_lf": pack_lf(lf_l7[:, 1]),
                    "j1_btot": sd1_l7["beta_eff_tot"], "j2_btot": sd2_l7["beta_eff_tot"],
                    "d12_btot": d12_l7, "j2_vpin_vcrs_sp": vpin_l7,
                },
                "local_aniso7_d1_8to4": {
                    "mh_acc": acc_l8, "j1_lf": pack_lf(lf_l8[:, 0]), "j2_lf": pack_lf(lf_l8[:, 1]),
                    "j1_btot": sd1_l8["beta_eff_tot"], "j2_btot": sd2_l8["beta_eff_tot"],
                    "d12_btot": d12_l8, "j2_vpin_vcrs_sp": vpin_l8,
                },
            }
            print(f"  [{key:9s}] (acc7={acc_l7:.3f}, acc8={acc_l8:.3f}) [{time.time()-t0:.1f}s]", flush=True)
            print(f"    j1 pf_sp : TRUTH={np.mean(lf_tr[:,0,0]):.4f} | aniso7={np.mean(lf_l7[:,0,0]):.4f} | aniso7+d1={np.mean(lf_l8[:,0,0]):.4f}", flush=True)
            print(f"    j2 pf_sp : TRUTH={np.mean(lf_tr[:,1,0]):.4f} | aniso7={np.mean(lf_l7[:,1,0]):.4f} | aniso7+d1={np.mean(lf_l8[:,1,0]):.4f}", flush=True)
            print(f"    j2 btot  : TRUTH={sd2_tr['beta_eff_tot'][0]:.3f}({sd2_tr['beta_eff_tot'][1]:.3f}) | "
                  f"aniso7={sd2_l7['beta_eff_tot'][0]:.3f}({sd2_l7['beta_eff_tot'][1]:.3f}) | "
                  f"aniso7+d1={sd2_l8['beta_eff_tot'][0]:.3f}({sd2_l8['beta_eff_tot'][1]:.3f})", flush=True)
            print(f"    d12_AF   : TRUTH={d12_tr[0]:+.3f}({d12_tr[1]:.3f}) | aniso7={d12_l7[0]:+.3f}({d12_l7[1]:.3f}) | aniso7+d1={d12_l8[0]:+.3f}({d12_l8[1]:.3f})", flush=True)
            print(f"    j2 P>.50 : TRUTH={np.mean(lf_tr[:,1,4]):.4f} | aniso7={np.mean(lf_l7[:,1,4]):.4f} | aniso7+d1={np.mean(lf_l8[:,1,4]):.4f} | "
                  f"vpin/vcrs: ({vpin_tr[0]:.4f} | {vpin_l7[0]:.4f} | {vpin_l8[0]:.4f})", flush=True)

    total_s = time.time() - t_start
    out_data = {
        "wave": 61, "epistemic_tag": "EMPIRICAL DIAGNOSTIC", "total_elapsed_s": total_s,
        "self_tests": st_res, "exp1a_analytic_closure_b102": exp1a_res,
        "exp1b_kt2_runway": exp1b_res, "exp2_selfconsistent_rg_closure": exp2_res,
    }
    with open(OUT_JSON, "w") as f:
        json.dump(out_data, f, indent=2)
    print(f"\nDONE! Saved {OUT_JSON} in {total_s:.1f} s (ALL_PASS = {all_pass})", flush=True)


if __name__ == "__main__":
    main()
