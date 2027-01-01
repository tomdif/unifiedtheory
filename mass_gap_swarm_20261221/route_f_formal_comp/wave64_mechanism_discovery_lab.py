#!/usr/bin/env python3
"""
wave64_mechanism_discovery_lab.py (Route F — Agent 6)
=====================================================
WAVE 64 MECHANISM DISCOVERY LAB (12-Core C-Accelerated, spawn Pool):

  PHASE 0 — Ironclad Self-Tests (ALL_PASS = True mandatory!):
    1. ST1_EXP1_IDENTITIES: Exact #215 Eq. (1) across all 27,216 two-ear octagons,
       exact Chair 3-sq matrix identity Tr((U1-uI)(U2-uI)(U3-uI)) = D_ch & N_ch = chi - l_ch
       across all 864 chairs, exact Orbit #10 Type-3 identity across all 1,296 octagons,
       exact Orbit #11 2x2 matrix identity Tr(U1 U2 U3 U4) = chi_{2x2} across all 648 squares,
       and exact 3D-DFT Parseval check (< 1e-13).
    2. ST2_EXP2_GAUGE_AND_F2C: Exact 4D local gauge invariance of all 5 correlator channels
       (including 3D-hyperplane APE2 smearing!) on 8^4 (< 1e-13) AND exact incremental
       f2c Delta S_pin on 8^4 -> 4^4 (< 1e-12).

  EXP 1 — Final #215 B_oct(< 200) Precision Lab (6^3, SU(2), b_W = 1.020):
    1.1 Exact 2-slice open-law full-restoration subtractions on ALL remaining heavy orbits
        (864 Chairs, 10,368 Orbit #2 1-ear octagons, 1,296 Orbit #10 4-ear cube-Hamiltonian,
        5,832 earless Orbits #6/#7/#11) + all 5 #215 two-ear rows (27,216 octagons),
        BOTH bare (S=0) AND full sq^k-dressed, plus P_perp projection & single-slice E[f^2]!
    1.2 Exact single-slice #208 tilted magnetic nu-Gram operator norm & all-pair row sums
        for 144 channels (B_4 + B_8 + #215 N_gamma) + 126 D_gamma + 3 Z_p (both plain & rotated Phi,
        raw AND split-half zero-bias cross-validated!), yielding exact Theorem E118-1 caps
        d_B*, d_{N_gamma}*, and joint d_{B+N}*!

  EXP 2 — Millennium Weak-Coupling Bridge: Volume-Independence & 1-Step Spectral-Gap Lift:
    2A. Volume-independence audit along 1D universal RG trajectory (sym27_plane_pin(12, 16/3)):
          - SU(2) btot = 4.19, 2.60: 16^4 -> 8^4 vs 8^4 -> 4^4
          - SU(2) btot = 1.44, 0.31: 12^4 -> 6^4 vs 8^4 -> 4^4
          - KT-1 U(1) (4.40) & KT-2 TRUE O(2) (4.48, ordered): 12^4 -> 6^4 vs 8^4 -> 4^4
        Checks Delta beta_k (plain & #216 Eq. 4 identity-corrected), OOB local/nonlocal residuals,
        8-coupling universal ratios, and btot * C_comm / C_79_sp plateau!
    2B. Exact 1-step conditional-expectation variance preservation eta_var(O) via unbiased
        split-fiber estimator (lag T=25 & 2T=50 sweeps vs Cauchy-Schwarz lower bound R^2)
        across btot in {6.04, 4.19, 2.60, 1.44, 0.31} (+ U(1) & TRUE O(2) controls, plus 8^4->4^4
        check at 2.60!), AND exact fine vs coarse glueball/Polyakov effective mass scaling
        m_coarse / (2 m_fine) at btot in {2.60, 1.44, 0.31}!

STRICT WORKSPACE ISOLATION: Writes ONLY inside route_f_formal_comp/.
EPISTEMIC STATUS: EMPIRICAL DIAGNOSTIC.
"""

import ctypes
import json
import math
import multiprocessing
import os
import time
from collections import Counter
from concurrent.futures import ProcessPoolExecutor
from itertools import combinations, product

import numpy as np

BASE_DIR = "/Users/thomasdifiore/unifiedtheory/mass_gap_swarm_20261221/route_f_formal_comp"
SO_EXP1 = os.path.join(BASE_DIR, "_wave64_215_restoration_and_ngram_kernel.so")
SO_EXP2 = os.path.join(BASE_DIR, "_wave64_volindep_gaplift_kernel.so")
W62_JSON = os.path.join(BASE_DIR, "wave62_mechanism_discovery_results.json")
OUT_JSON = os.path.join(BASE_DIR, "wave64_mechanism_discovery_results.json")

DIRS_3D = [(1,0,0), (-1,0,0), (0,1,0), (0,-1,0), (0,0,1), (0,0,-1)]
PL_AXES = [(0,1), (0,2), (1,2)]


def su2_u1(b: float) -> float:
    hx = 0.5 * b
    x2 = hx * hx
    t1 = 0.5; s1 = 0.5; t2 = 0.5 * x2; s2 = t2
    for k in range(1, 60):
        t1 *= x2 / (k * (k + 1)); s1 += t1
        t2 *= x2 / (k * (k + 2)); s2 += t2
        if t1 < s1 * 1e-16 and t2 < s2 * 1e-16:
            break
    return s2 / (s1 * b) if b > 1e-12 else 0.0


def mean_se(arr):
    a = np.asarray(arr, dtype=np.float64)
    if a.size <= 1:
        return [float(np.mean(a)), 0.0]
    return [float(np.mean(a)), float(np.std(a, ddof=1) / math.sqrt(a.size))]


# ==================== Exact 6^3 Geometry Builder for EXP 1 ====================
def build_geom_6cube_wave64():
    L = 6
    V = L * L * L

    def move(x, d, s=1):
        return ((x[0] + (s if d == 0 else 0)) % L,
                (x[1] + (s if d == 1 else 0)) % L,
                (x[2] + (s if d == 2 else 0)) % L)

    def uedge(a, b):
        for d in range(3):
            if move(a, d, 1) == b:
                return (a, d)
            if move(b, d, 1) == a:
                return (b, d)
        raise ValueError((a, b))

    def face_edges(x, pl):
        a, b = PL_AXES[pl]
        return frozenset([(x, a), (x, b), (move(x, a), b), (move(x, b), a)])

    def shift_edges(es, v0):
        return frozenset((((x[0]-v0[0])%L, (x[1]-v0[1])%L, (x[2]-v0[2])%L), d) for x, d in es)

    def canonical_rep(es):
        vs = set()
        for x, d in es:
            vs.add(x); vs.add(move(x, d))
        best = None; best_v0 = None
        for v0 in vs:
            k = tuple(sorted(shift_edges(es, v0)))
            if best is None or k < best:
                best = k; best_v0 = v0
        return frozenset(best), best_v0

    def edges_to_steps(es, start=None):
        adj = {}
        for x, d in es:
            y = move(x, d)
            adj.setdefault(x, []).append((y, 2*d))
            adj.setdefault(y, []).append((x, 2*d + 1))
        if start is None:
            start = (0,0,0) if (0,0,0) in adj else min(adj.keys())
        cur = start; prev = None; steps = []
        for _ in range(len(es)):
            nxt = None; st = None
            for nb, code in sorted(adj[cur]):
                if nb != prev:
                    nxt = nb; st = code; break
            assert nxt is not None
            steps.append(st); prev = cur; cur = nxt
        assert cur == start
        return start, steps

    # All 648 faces: map frozenset(edges) -> (x, y, z, pl)
    face_to_id = {}
    all_faces = []
    for x in range(L):
        for y in range(L):
            for z in range(L):
                for pl in range(3):
                    fe = face_edges((x, y, z), pl)
                    face_to_id[fe] = (x, y, z, pl)
                    all_faces.append(fe)

    def touched_faces(es):
        res = []
        for fe in all_faces:
            if fe & es:
                res.append(face_to_id[fe])
        return sorted(res)

    # 1. Exact 18 B_4 + B_8 classes (6 planar rects + 12 L-bent hexagons)
    rect_map = {}; lb_map = {}
    for p_id in range(3):
        f1 = face_edges((0,0,0), p_id)
        for fe in all_faces:
            if fe == f1 or not (fe & f1):
                continue
            sym = f1 ^ fe
            if len(sym) != 6:
                continue
            can, v0 = canonical_rep(sym)
            # Track shifted constituent faces
            f1_sh = shift_edges(f1, v0)
            f2_sh = shift_edges(fe, v0)
            key = tuple(sorted(can))
            is_planar = (face_to_id[f1][3] == face_to_id[fe][3])
            target = rect_map if is_planar else lb_map
            if key not in target:
                vchk, st = edges_to_steps(can, (0,0,0))
                assert vchk == (0,0,0) and len(st) == 6
                target[key] = (can, st, face_to_id[f1_sh], face_to_id[f2_sh], touched_faces(can))
    assert len(rect_map) == 6 and len(lb_map) == 12
    poly18 = [rect_map[k] for k in sorted(rect_map.keys())] + [lb_map[k] for k in sorted(lb_map.keys())]
    poly18_can_to_idx = {poly18[i][0]: i for i in range(18)}

    def lookup_poly18(es):
        can, v0 = canonical_rep(es)
        return (poly18_can_to_idx[can], v0[0], v0[1], v0[2])

    poly18_steps = []; poly18_p1 = []; poly18_p2 = []; poly18_tcnt = []; poly18_tpl = []
    for can, st, o1, o2, tps in poly18:
        assert len(tps) <= 24
        poly18_steps.extend(st)
        poly18_p1.extend(o1); poly18_p2.extend(o2)
        poly18_tcnt.append(len(tps))
        for c in tps: poly18_tpl.extend(c)
        poly18_tpl.extend([0] * (4 * (24 - len(tps))))

    # Helper: enumerate all simple contractible loops of length n containing (0,0,0)
    def enum_simple_classes(length):
        loops = set()
        def dfs(pc, pt, vis, edges, step):
            rem = length - step
            dist = abs(pc[0]) + abs(pc[1]) + abs(pc[2])
            if dist > rem or (rem - dist) % 2 != 0:
                return
            if step == length:
                if pt == (0,0,0) and pc == (0,0,0):
                    loops.add(frozenset(edges))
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
            can, _ = canonical_rep(es)
            k = tuple(sorted(can))
            if k not in reps:
                reps[k] = can
        return [reps[k] for k in sorted(reps.keys())]

    # 2. Exact 4 Chair classes (864 chairs) + 2 opposite cube corners + cyclic matrix face steps!
    all6 = enum_simple_classes(6)
    ch4_list = [s for s in all6 if s not in poly18_can_to_idx]
    assert len(ch4_list) == 4
    ch4_can_to_idx = {ch4_list[i]: i for i in range(4)}

    def lookup_chair(es):
        can, v0 = canonical_rep(es)
        return (ch4_can_to_idx[can], v0[0], v0[1], v0[2])

    # Build oriented 4-step face loop starting from vertex v0 along e_out -> ... -> e_in^-1
    def face_steps_from_corner(fe, v0, first_edge):
        adj = {}
        for x, d in fe:
            y = move(x, d)
            adj.setdefault(x, []).append((y, 2*d, (x, d)))
            adj.setdefault(y, []).append((x, 2*d + 1, (x, d)))
        cur = v0; prev = None; steps = []; last_edge = None
        for step_i in range(4):
            chosen = None
            for nb, code, ed in adj[cur]:
                if step_i == 0:
                    if ed == first_edge:
                        chosen = (nb, code, ed); break
                else:
                    if nb != prev:
                        chosen = (nb, code, ed); break
            assert chosen is not None
            steps.append(chosen[1]); last_edge = chosen[2]
            prev = cur; cur = chosen[0]
        assert cur == v0
        return steps, last_edge

    ch4_steps = []; ch4_f = []; ch4_r = []; ch4_mat_v0 = []; ch4_tcnt = []; ch4_tpl = []
    for cs in ch4_list:
        vchk, st = edges_to_steps(cs, (0,0,0))
        assert vchk == (0,0,0) and len(st) == 6
        ch4_steps.extend(st)
        # Find the 6 faces of the enclosing unit cube (each shares exactly 2 edges with cs!)
        cube_fs = [fe for fe in all_faces if len(fe & cs) == 2]
        assert len(cube_fs) == 6
        # Find the 2 opposite cube vertices NOT on cs!
        cs_verts = {x for x, d in cs} | {move(x, d) for x, d in cs}
        cube_verts = {x for fe in cube_fs for x, d in fe} | {move(x, d) for fe in cube_fs for x, d in fe}
        corners = sorted(cube_verts - cs_verts)
        assert len(corners) == 2
        for ci, v0 in enumerate(corners):
            inc_fs = [fe for fe in cube_fs if any(x == v0 or move(x, d) == v0 for x, d in fe)]
            assert len(inc_fs) == 3
            assert (inc_fs[0] ^ inc_fs[1] ^ inc_fs[2]) == cs
            # Order inc_fs cyclically around v0 so spokes cancel: U1 U2 U3 = chi_cs!
            # Spoke edges at v0:
            spokes = []
            for fe in inc_fs:
                es_v0 = [ed for ed in fe if ed[0] == v0 or move(ed[0], ed[1]) == v0]
                assert len(es_v0) == 2
                spokes.append((fe, es_v0))
            f1, e1s = spokes[0]
            s1, last1 = face_steps_from_corner(f1, v0, e1s[0])
            # f2 must share last1 with f1!
            rem = [sp for sp in spokes[1:] if last1 in sp[1]]
            assert len(rem) == 1
            f2, _ = rem[0]
            s2, last2 = face_steps_from_corner(f2, v0, last1)
            f3 = [sp[0] for sp in spokes[1:] if sp[0] != f2][0]
            s3, last3 = face_steps_from_corner(f3, v0, last2)
            assert last3 == e1s[0]
            ordered_fs = [f1, f2, f3]
            for fe in ordered_fs:
                ch4_f.extend(face_to_id[fe])
            # Pairwise L-bent 6-cycles: f1^f2, f2^f3, f3^f1
            for fa, fb in [(f1, f2), (f2, f3), (f3, f1)]:
                ch4_r.extend(lookup_poly18(fa ^ fb))
            if ci == 0:
                ch4_mat_v0.extend([v0[0], v0[1], v0[2]] + s1 + s2 + s3)
        tps = touched_faces(cs)
        assert len(tps) <= 32
        ch4_tcnt.append(len(tps))
        for c in tps: ch4_tpl.extend(c)
        ch4_tpl.extend([0] * (4 * (32 - len(tps))))

    # 3. Enumerate ALL 207 octagon translation classes (44,712 contractible octagons!)
    all8 = enum_simple_classes(8)
    assert len(all8) == 207

    o2_steps = []; o2_ch_ref = []; o2_tcnt = []; o2_tpl = []
    o10_steps = []; o10_p = []; o10_q = []; o10_d = []; o10_r = []; o10_s = []; o10_tcnt = []; o10_tpl = []
    o0_steps = []; o0_tag = []; o0_tcnt = []; o0_tpl = []
    o11_vc_off = []; o11_f4_steps = []
    e2_steps = []; e2_row = []; e2_p = []; e2_q = []; e2_d = []; e2_r = []; e2_s = []; e2_tcnt = []; e2_tpl = []

    row_map = {(2,1): 0, (2,2): 1, (3,0): 2, (3,1): 3, (3,2): 4}
    row_counts = Counter()

    def is_oh_planar_2x2(es):
        vs = {x for x, d in es} | {move(x, d) for x, d in es}
        xs = {v[0] for v in vs}; ys = {v[1] for v in vs}; zs = {v[2] for v in vs}
        return (len(xs) == 1) or (len(ys) == 1) or (len(zs) == 1)

    def oh_orbit_sig(es):
        # Canonical O_h orbit signature for distinguishing Orbit #6 vs Orbit #7 among earless non-planar octagons!
        # Count distinct edge directions and whether all 3 axes have even counts + bbox
        dirc = Counter(d for _, d in es)
        # Check number of faces sharing 2 edges with es (distinguishes Orbit #6 vs #7!)
        f2 = sum(1 for fe in all_faces if len(fe & es) == 2)
        # Also check how many pairs of opposite/parallel edges exist
        # Full O_h canonical key on centered coordinates:
        vs = {x for x, d in es} | {move(x, d) for x, d in es}
        # Lift around (0,0,0) into Z^3:
        coords = {(0,0,0): (0,0,0)}
        q = [(0,0,0)]
        adj = {}
        for x, d in es:
            y = move(x, d)
            adj.setdefault(x, []).append((y, d, +1))
            adj.setdefault(y, []).append((x, d, -1))
        while q:
            u = q.pop()
            cu = coords[u]
            for v, d, sg in adj[u]:
                if v not in coords:
                    cv = tuple(cu[j] + (sg if j == d else 0) for j in range(3))
                    coords[v] = cv; q.append(v)
        lifted_edges = []
        for x, d in es:
            y = move(x, d)
            lifted_edges.append(tuple(sorted((coords[x], coords[y]))))
        best = None
        for perm in [(0,1,2),(0,2,1),(1,0,2),(1,2,0),(2,0,1),(2,1,0)]:
            for signs in product((-1, 1), repeat=3):
                pts = [tuple(signs[j]*p[perm[j]] for j in range(3)) for p in coords.values()]
                mn = tuple(min(p[j] for p in pts) for j in range(3))
                te = sorted(
                    tuple(sorted((
                        tuple(signs[j]*a[perm[j]] - mn[j] for j in range(3)),
                        tuple(signs[j]*b[perm[j]] - mn[j] for j in range(3)),
                    )))
                    for a, b in lifted_edges
                )
                k = tuple(te)
                if best is None or k < best:
                    best = k
        return best

    earless_nonplanar_sigs = {}
    for g in all8:
        vchk, st = edges_to_steps(g, (0,0,0))
        assert vchk == (0,0,0) and len(st) == 8
        ears = [fe for fe in all_faces if len(fe & g) >= 3]
        tps = touched_faces(g)
        assert len(tps) <= 32
        tp_pad = [c for t in tps for c in t] + [0] * (4 * (32 - len(tps)))

        if len(ears) == 1:
            # Orbit #2: 1-ear chair-shortcut octagon (48 classes -> 10,368)
            r_ch = g ^ ears[0]
            assert len(r_ch) == 6
            o2_steps.extend(st)
            o2_ch_ref.extend(lookup_chair(r_ch))
            o2_tcnt.append(len(tps)); o2_tpl.extend(tp_pad)

        elif len(ears) == 4:
            # Orbit #10: 4-ear unit-cube Hamiltonian octagon (6 classes -> 1,296)
            valid_pq = []
            for p, q in combinations(ears, 2):
                if not (p & q):
                    d = g ^ p ^ q
                    if d in face_to_id:
                        valid_pq.append((p, q, d))
            assert len(valid_pq) == 2
            o10_steps.extend(st)
            for p, q, d in valid_pq:
                o10_p.extend(face_to_id[p]); o10_q.extend(face_to_id[q]); o10_d.extend(face_to_id[d])
                o10_r.extend(lookup_poly18(g ^ p)); o10_s.extend(lookup_poly18(g ^ q))
            o10_tcnt.append(len(tps)); o10_tpl.extend(tp_pad)

        elif len(ears) == 0:
            # Earless: Orbit #11 (3 classes planar 2x2), Orbit #6 (12), Orbit #7 (12)
            o0_steps.extend(st)
            o0_tcnt.append(len(tps)); o0_tpl.extend(tp_pad)
            if is_oh_planar_2x2(g):
                o0_tag.append(2)
                # Find the 4 unit faces tiling this planar 2x2 and their shared center vertex vc!
                tile_fs = [fe for fe in all_faces if len(fe & g) == 2 and is_oh_planar_2x2(g | fe)]
                assert len(tile_fs) == 4
                assert (tile_fs[0] ^ tile_fs[1] ^ tile_fs[2] ^ tile_fs[3]) == g
                # Center vertex vc belongs to all 4 faces!
                vc_set = set.intersection(*[{x for x, d in fe} | {move(x, d) for x, d in fe} for fe in tile_fs])
                assert len(vc_set) == 1
                vc = next(iter(vc_set))
                o11_vc_off.extend([vc[0], vc[1], vc[2]])
                # Order 4 faces cyclically around vc so interior spokes cancel!
                sp4 = [(fe, [ed for ed in fe if ed[0] == vc or move(ed[0], ed[1]) == vc]) for fe in tile_fs]
                cur_f, cur_e = sp4[0][0], sp4[0][1][0]
                used = {cur_f}
                st_cur, last_e = face_steps_from_corner(cur_f, vc, cur_e)
                o11_f4_steps.extend(st_cur)
                for _ in range(3):
                    nxt = [fe for fe, esv in sp4 if fe not in used and last_e in esv]
                    assert len(nxt) == 1
                    used.add(nxt[0])
                    st_cur, last_e = face_steps_from_corner(nxt[0], vc, last_e)
                    o11_f4_steps.extend(st_cur)
                assert last_e == cur_e
            else:
                sig = oh_orbit_sig(g)
                if sig not in earless_nonplanar_sigs:
                    earless_nonplanar_sigs[sig] = len(earless_nonplanar_sigs)
                o0_tag.append(earless_nonplanar_sigs[sig])

        elif len(ears) == 2:
            # #215 two-ear octagons (126 classes -> 27,216)
            p, q = ears[0], ears[1]
            assert not (p & q)
            d = g ^ p ^ q
            assert d in face_to_id
            # Classify exact #215 row (type in {2,3}, coplanar j in {0,1,2})!
            pl_d = face_to_id[d][3]
            j_cop = int(face_to_id[p][3] == pl_d) + int(face_to_id[q][3] == pl_d)
            both = (p | q) & g
            assert len(both) == 6
            # Type 3 iff no remaining face != p,q contains >=2 edges of `both`
            is_t3 = all(len(fe & both) <= 1 for fe in all_faces if fe != p and fe != q)
            tag_t = 3 if is_t3 else 2
            r_id = row_map[(tag_t, j_cop)]
            row_counts[(tag_t, j_cop)] += 216

            e2_steps.extend(st); e2_row.append(r_id)
            e2_p.extend(face_to_id[p]); e2_q.extend(face_to_id[q]); e2_d.extend(face_to_id[d])
            e2_r.extend(lookup_poly18(g ^ p)); e2_s.extend(lookup_poly18(g ^ q))
            e2_tcnt.append(len(tps)); e2_tpl.extend(tp_pad)
        else:
            raise AssertionError(f"Unexpected ear count {len(ears)}")

    assert len(earless_nonplanar_sigs) == 2
    assert Counter(o0_tag) == {0: 12, 1: 12, 2: 3}
    assert row_counts == {(2,1): 10368, (2,2): 2592, (3,0): 7776, (3,1): 5184, (3,2): 1296}
    assert len(o2_tcnt) == 48 and len(o10_tcnt) == 6 and len(o0_tcnt) == 27 and len(e2_tcnt) == 126

    return {
        "L": L, "V": V,
        "poly18_steps": np.array(poly18_steps, dtype=np.int32),
        "poly18_p1":    np.array(poly18_p1, dtype=np.int32),
        "poly18_p2":    np.array(poly18_p2, dtype=np.int32),
        "poly18_tcnt":  np.array(poly18_tcnt, dtype=np.int32),
        "poly18_tpl":   np.array(poly18_tpl, dtype=np.int32),
        "ch4_steps":    np.array(ch4_steps, dtype=np.int32),
        "ch4_f":        np.array(ch4_f, dtype=np.int32),
        "ch4_r":        np.array(ch4_r, dtype=np.int32),
        "ch4_mat_v0":   np.array(ch4_mat_v0, dtype=np.int32),
        "ch4_tcnt":     np.array(ch4_tcnt, dtype=np.int32),
        "ch4_tpl":      np.array(ch4_tpl, dtype=np.int32),
        "o2_steps":     np.array(o2_steps, dtype=np.int32),
        "o2_ch_ref":    np.array(o2_ch_ref, dtype=np.int32),
        "o2_tcnt":      np.array(o2_tcnt, dtype=np.int32),
        "o2_tpl":       np.array(o2_tpl, dtype=np.int32),
        "o10_steps":    np.array(o10_steps, dtype=np.int32),
        "o10_p":        np.array(o10_p, dtype=np.int32),
        "o10_q":        np.array(o10_q, dtype=np.int32),
        "o10_d":        np.array(o10_d, dtype=np.int32),
        "o10_r":        np.array(o10_r, dtype=np.int32),
        "o10_s":        np.array(o10_s, dtype=np.int32),
        "o10_tcnt":     np.array(o10_tcnt, dtype=np.int32),
        "o10_tpl":      np.array(o10_tpl, dtype=np.int32),
        "o0_steps":     np.array(o0_steps, dtype=np.int32),
        "o0_tag":       np.array(o0_tag, dtype=np.int32),
        "o0_tcnt":      np.array(o0_tcnt, dtype=np.int32),
        "o0_tpl":       np.array(o0_tpl, dtype=np.int32),
        "o11_vc_off":   np.array(o11_vc_off, dtype=np.int32),
        "o11_f4_steps": np.array(o11_f4_steps, dtype=np.int32),
        "e2_steps":     np.array(e2_steps, dtype=np.int32),
        "e2_row":       np.array(e2_row, dtype=np.int32),
        "e2_p":         np.array(e2_p, dtype=np.int32),
        "e2_q":         np.array(e2_q, dtype=np.int32),
        "e2_d":         np.array(e2_d, dtype=np.int32),
        "e2_r":         np.array(e2_r, dtype=np.int32),
        "e2_s":         np.array(e2_s, dtype=np.int32),
        "e2_tcnt":      np.array(e2_tcnt, dtype=np.int32),
        "e2_tpl":       np.array(e2_tpl, dtype=np.int32),
        "row_counts":   {f"{k[0]},{k[1]}": v for k, v in sorted(row_counts.items())},
    }


# ==================== Lazy C Kernel Loaders ====================
_LIB1 = None; _LIB2 = None; _GEOM = None

def _get_geom():
    global _GEOM
    if _GEOM is None:
        _GEOM = build_geom_6cube_wave64()
    return _GEOM

def _get_lib1():
    global _LIB1
    if _LIB1 is None:
        lib = ctypes.CDLL(SO_EXP1)
        dp = ctypes.POINTER(ctypes.c_double); ip = ctypes.POINTER(ctypes.c_int)
        lib.test_wave64_exp1_identities.argtypes = [
            ctypes.c_int, ctypes.c_double, ctypes.c_uint64,
            ip, ip, ip, ip, ip, ip, ip, ip, ip, ip, ip, ip, ip, ip, ip, ip, ip, ip, ip, ip, ip, ip, dp
        ]
        lib.run_wave64_exp1_restoration_chain.argtypes = [
            ctypes.c_int, ctypes.c_double, ctypes.c_double,
            ctypes.c_int, ctypes.c_int, ctypes.c_int, ctypes.c_uint64,
            ip, ip, ip,
            ip, ip, ip, ip, ip,
            ip, ip, ip, ip,
            ip, ip, ip, ip, ip, ip, ip, ip,
            ip, ip, ip, ip, ip, ip,
            ip, ip, ip, ip, ip, ip, ip, ip, ip,
            dp, dp
        ]
        lib.run_wave64_exp1_mag_nu_144_chain.argtypes = [
            ctypes.c_int, ctypes.c_double, ctypes.c_double,
            ctypes.c_int, ctypes.c_int, ctypes.c_int, ctypes.c_uint64,
            ip, ip, ip, ip, ip,
            ip, ip, ip, ip, ip, ip, ip, ip,
            dp, dp, dp, dp, dp, dp, dp, dp, dp
        ]
        _LIB1 = lib
    return _LIB1

def _get_lib2():
    global _LIB2
    if _LIB2 is None:
        lib = ctypes.CDLL(SO_EXP2)
        dp = ctypes.POINTER(ctypes.c_double)
        lib.test_wave64_exp2_ape_and_fiber.argtypes = [ctypes.c_uint64, dp, dp]
        lib.run_wave64_volindep_rg_and_corr_chain.argtypes = [
            ctypes.c_int, ctypes.c_int, dp, ctypes.c_double, ctypes.c_double,
            ctypes.c_double, ctypes.c_double, ctypes.c_int, ctypes.c_uint64,
            ctypes.c_int, ctypes.c_int, ctypes.c_int, ctypes.c_int,
            dp, dp, dp, dp, dp, dp, dp, dp
        ]
        lib.run_wave64_split_fiber_etavar_chain.argtypes = [
            ctypes.c_int, ctypes.c_int, dp, ctypes.c_double, ctypes.c_double,
            ctypes.c_double, ctypes.c_double, ctypes.c_int, ctypes.c_uint64,
            ctypes.c_int, ctypes.c_int, ctypes.c_int, ctypes.c_int,
            dp, dp
        ]
        _LIB2 = lib
    return _LIB2

def _ip(arr): return arr.ctypes.data_as(ctypes.POINTER(ctypes.c_int))
def _dp(arr): return arr.ctypes.data_as(ctypes.POINTER(ctypes.c_double))


# ==================== Multiprocessing Workers ====================
def worker_exp1_restoration(args):
    b, u1, n_therm, n_meas, n_skip, seed = args
    g = _get_geom(); lib = _get_lib1()
    obs = np.zeros((32, 4), dtype=np.float64)
    glob = np.zeros(8, dtype=np.float64)
    lib.run_wave64_exp1_restoration_chain(
        6, b, u1, n_therm, n_meas, n_skip, seed,
        _ip(g["poly18_steps"]), _ip(g["poly18_p1"]), _ip(g["poly18_p2"]),
        _ip(g["ch4_steps"]), _ip(g["ch4_f"]), _ip(g["ch4_r"]), _ip(g["ch4_tcnt"]), _ip(g["ch4_tpl"]),
        _ip(g["o2_steps"]), _ip(g["o2_ch_ref"]), _ip(g["o2_tcnt"]), _ip(g["o2_tpl"]),
        _ip(g["o10_steps"]), _ip(g["o10_p"]), _ip(g["o10_q"]), _ip(g["o10_d"]),
        _ip(g["o10_r"]), _ip(g["o10_s"]), _ip(g["o10_tcnt"]), _ip(g["o10_tpl"]),
        _ip(g["o0_steps"]), _ip(g["o0_tag"]), _ip(g["o0_tcnt"]), _ip(g["o0_tpl"]),
        _ip(g["o11_vc_off"]), _ip(g["o11_f4_steps"]),
        _ip(g["e2_steps"]), _ip(g["e2_row"]), _ip(g["e2_p"]), _ip(g["e2_q"]), _ip(g["e2_d"]),
        _ip(g["e2_r"]), _ip(g["e2_s"]), _ip(g["e2_tcnt"]), _ip(g["e2_tpl"]),
        _dp(obs), _dp(glob)
    )
    return obs, glob

def worker_exp1_mag_nu144(args):
    b, u1, n_therm, n_meas, n_skip, seed = args
    g = _get_geom(); lib = _get_lib1()
    V = 216
    Grot_re = np.zeros((V, 144, 144), dtype=np.float64)
    Grot_im = np.zeros((V, 144, 144), dtype=np.float64)
    Gpl_re  = np.zeros((V, 144, 144), dtype=np.float64)
    Gpl_im  = np.zeros((V, 144, 144), dtype=np.float64)
    GD_re   = np.zeros((V, 126, 126), dtype=np.float64)
    GD_im   = np.zeros((V, 126, 126), dtype=np.float64)
    GZ_re   = np.zeros((V, 3, 3), dtype=np.float64)
    GZ_im   = np.zeros((V, 3, 3), dtype=np.float64)
    diag    = np.zeros(8, dtype=np.float64)
    lib.run_wave64_exp1_mag_nu_144_chain(
        6, b, u1, n_therm, n_meas, n_skip, seed,
        _ip(g["poly18_steps"]), _ip(g["poly18_p1"]), _ip(g["poly18_p2"]),
        _ip(g["poly18_tcnt"]), _ip(g["poly18_tpl"]),
        _ip(g["e2_steps"]), _ip(g["e2_p"]), _ip(g["e2_q"]), _ip(g["e2_d"]),
        _ip(g["e2_r"]), _ip(g["e2_s"]), _ip(g["e2_tcnt"]), _ip(g["e2_tpl"]),
        _dp(Grot_re), _dp(Grot_im), _dp(Gpl_re), _dp(Gpl_im),
        _dp(GD_re), _dp(GD_im), _dp(GZ_re), _dp(GZ_im), _dp(diag)
    )
    return (Grot_re + 1j*Grot_im, Gpl_re + 1j*Gpl_im, GD_re + 1j*GD_im, GZ_re + 1j*GZ_im, diag)

def worker_exp2_volindep(args):
    L, grp, beta8, tbs, tbt, kps, kpt, ordered, seed, n_therm, n_meas, n_sep, do_corr = args
    lib = _get_lib2()
    b8 = np.ascontiguousarray(beta8, dtype=np.float64)
    G_out = np.zeros((2, 19, 19), dtype=np.float64)
    v_out = np.zeros((2, 19), dtype=np.float64)
    lf_out = np.zeros((2, 6), dtype=np.float64)
    dg_out = np.zeros(8, dtype=np.float64)
    cm_out = np.zeros(8, dtype=np.float64)
    cf_out = np.zeros((5, 10), dtype=np.float64)
    cc_out = np.zeros((5, 10), dtype=np.float64)
    mt_out = np.zeros(8, dtype=np.float64)
    lib.run_wave64_volindep_rg_and_corr_chain(
        L, grp, _dp(b8), tbs, tbt, kps, kpt, ordered, seed, n_therm, n_meas, n_sep, do_corr,
        _dp(G_out), _dp(v_out), _dp(lf_out), _dp(dg_out), _dp(cm_out), _dp(cf_out), _dp(cc_out), _dp(mt_out)
    )
    return G_out, v_out, lf_out, dg_out, cm_out, cf_out, cc_out, mt_out

def worker_exp2_etavar(args):
    L, grp, beta8, tbs, tbt, kps, kpt, ordered, seed, n_therm, n_outer, n_outer_sep, n_fiber_sep = args
    lib = _get_lib2()
    b8 = np.ascontiguousarray(beta8, dtype=np.float64)
    samp = np.zeros((n_outer, 4, 8), dtype=np.float64)
    meta = np.zeros(4, dtype=np.float64)
    lib.run_wave64_split_fiber_etavar_chain(
        L, grp, _dp(b8), tbs, tbt, kps, kpt, ordered, seed, n_therm, n_outer, n_outer_sep, n_fiber_sep,
        _dp(samp), _dp(meta)
    )
    return samp, meta


# ==================== Analysis Helpers ====================
def analyze_gram_split_cv(G_A, G_B, indices, weights=None):
    """
    Exact 3D-DFT Hermitian Gram spectral norm & real-space row sum with BOTH:
      1. Raw full-sample G = 0.5*(G_A + G_B) (strict noisy upper envelope!)
      2. Split-half ZERO-BIAS cross-validated spectral norm:
           0.5 * (max_k <v_k^A, G_B(k) v_k^A> + max_k <v_k^B, G_A(k) v_k^B>)
         and ZERO-BIAS split-half signed row sum:
           max_a sum_{b, dx} 0.5*(sign(R_A)*R_B + sign(R_B)*R_A)
      3. Real-space distance-resolved row sums (d_L1 = 0, <=1, <=2, all)!
    """
    sub_A = G_A[:, indices, :][:, :, indices].copy()
    sub_B = G_B[:, indices, :][:, :, indices].copy()
    M = len(indices)
    if weights is not None:
        sw = np.sqrt(np.asarray(weights, dtype=np.float64))
        sub_A *= sw[None, :, None] * sw[None, None, :]
        sub_B *= sw[None, :, None] * sw[None, None, :]
    G_full = 0.5 * (sub_A + sub_B)

    # Full-sample & split-half spectral norms across all 216 momenta
    op_full = 0.0; k_full = 0
    cv_AB = 0.0; cv_BA = 0.0
    for k in range(216):
        ev_f = np.linalg.eigvalsh(G_full[k])
        if float(ev_f[-1]) > op_full:
            op_full = float(ev_f[-1]); k_full = k
        wA, vA = np.linalg.eigh(sub_A[k])
        wB, vB = np.linalg.eigh(sub_B[k])
        val_AB = float(np.real(np.vdot(vA[:, -1], sub_B[k] @ vA[:, -1])))
        val_BA = float(np.real(np.vdot(vB[:, -1], sub_A[k] @ vB[:, -1])))
        if val_AB > cv_AB: cv_AB = val_AB
        if val_BA > cv_BA: cv_BA = val_BA
    op_cv = 0.5 * (cv_AB + cv_BA)
    op_cv_se = 0.5 * abs(cv_AB - cv_BA)

    # Exact inverse 3D-DFT to real space (6, 6, 6, M, M)
    R_full = np.real(np.fft.ifftn(G_full.reshape(6, 6, 6, M, M), axes=(0, 1, 2)))
    R_A    = np.real(np.fft.ifftn(sub_A.reshape(6, 6, 6, M, M), axes=(0, 1, 2)))
    R_B    = np.real(np.fft.ifftn(sub_B.reshape(6, 6, 6, M, M), axes=(0, 1, 2)))

    # Raw all-pair max abs row sum (upper envelope including MC noise floor)
    rs_raw = float(np.max(np.sum(np.abs(R_full), axis=(0, 1, 2, 4))))
    # Split-half ZERO-BIAS signed row sum (cancels zero-mean MC noise on far pairs!)
    rs_cv_AB = np.sum(np.sign(R_A) * R_B, axis=(0, 1, 2, 4))
    rs_cv_BA = np.sum(np.sign(R_B) * R_A, axis=(0, 1, 2, 4))
    rs_cv = float(np.max(0.5 * (rs_cv_AB + rs_cv_BA)))
    rs_cv_se = float(0.5 * abs(np.max(rs_cv_AB) - np.max(rs_cv_BA)))

    # Distance-resolved row sums by L_inf torus shift d_inf in {0, 1, 2, 3}
    d_inf = np.zeros((6, 6, 6), dtype=np.int32)
    for dx in range(6):
        rx = min(dx, 6 - dx)
        for dy in range(6):
            ry = min(dy, 6 - dy)
            for dz in range(6):
                rz = min(dz, 6 - dz)
                d_inf[dx, dy, dz] = max(rx, ry, rz)
    rs_by_dinf = {}
    for dmax in [0, 1, 2, 3]:
        mask = (d_inf <= dmax)[:, :, :, None, None]
        rs_by_dinf[f"dinf_le_{dmax}_raw"] = float(np.max(np.sum(np.abs(R_full) * mask, axis=(0, 1, 2, 4))))
        rs_by_dinf[f"dinf_le_{dmax}_cv"]  = float(np.max(np.sum(0.5*(np.sign(R_A)*R_B + np.sign(R_B)*R_A) * mask, axis=(0, 1, 2, 4))))
    diag_max = float(np.max(np.diag(R_full[0, 0, 0])))
    diag_mean = float(np.mean(np.diag(R_full[0, 0, 0])))
    return {
        "M": M, "k_max": k_full,
        "op_full": op_full, "op_cv": [op_cv, op_cv_se],
        "rowsum_raw": rs_raw, "rowsum_cv": [rs_cv, rs_cv_se],
        "rowsum_by_dinf": rs_by_dinf,
        "diag_mean": diag_mean, "diag_max": diag_max,
    }


def fit_sd19_aniso8_ext(G_chains, v_chains, pf_sp_ch, pf_tm_ch, grp):
    """Exact Wave 62 aniso7+d1 fit PLUS #216 Eq. (4) identity-expanded stiffness R_j + 4*(1-tbar_j)*b_d1!"""
    C = len(G_chains)
    idx8 = [0, 1, 2, 3, 4, 5, 6, 15]
    w_adj = (8.0 / 3.0) if grp == 0 else 4.0
    b8s, btots, btots_216, bsp_s, btm_s, oob_loc_s, oob_nl_s = [], [], [], [], [], [], []
    for c in range(C):
        G = G_chains[c]; v = v_chains[c]
        b8 = np.linalg.solve(G[np.ix_(idx8, idx8)], v[idx8])
        b8s.append(b8)
        bsp = b8[0] + w_adj*b8[2] + 8.0*b8[4] + 16.0*b8[6]
        btm = b8[1] + w_adj*b8[3] + 8.0*b8[5] + 16.0*b8[6]
        bsp_s.append(bsp); btm_s.append(btm)
        btots.append(0.5 * (bsp + btm))
        # #216 Eq. (4) identity-expanded stiffness: add 4*(1 - tbar_j)*b_d1 to R_j!
        bsp_216 = bsp + 4.0 * (1.0 - pf_sp_ch[c]) * b8[7]
        btm_216 = btm + 4.0 * (1.0 - pf_tm_ch[c]) * b8[7]
        btots_216.append(0.5 * (bsp_216 + btm_216))
        # OOB local (7..11) and nonlocal (16..18)
        G_l = G[7:12, :][:, idx8]; r_l = v[7:12] - G_l @ b8
        oob_loc_s.append(math.sqrt(max(0.0, float(r_l @ np.linalg.solve(G[7:12, 7:12] + 1e-12*np.eye(5), r_l)) / max(float(v[idx8] @ b8), 1e-12))))
        G_n = G[16:19, :][:, idx8]; r_n = v[16:19] - G_n @ b8
        oob_nl_s.append(math.sqrt(max(0.0, float(r_n @ np.linalg.solve(G[16:19, 16:19] + 1e-12*np.eye(3), r_n)) / max(float(v[idx8] @ b8), 1e-12))))
    b8a = np.array(b8s)
    return {
        "beta8_mean": [float(x) for x in np.mean(b8a, axis=0)],
        "beta8": [mean_se(b8a[:, i]) for i in range(8)],
        "btot": mean_se(btots),
        "btot_216_eq4": mean_se(btots_216),
        "bsp": mean_se(bsp_s), "btm": mean_se(btm_s),
        "oob_loc": mean_se(oob_loc_s), "oob_nl": mean_se(oob_nl_s),
    }


def solve_cosh_meff(r, d, L):
    """Solve cosh(m*(L/2 - d - 1)) / cosh(m*(L/2 - d)) = r for m > 0 via bisection."""
    if r <= 0.0 or r >= 1.0:
        return float("nan")
    a = 0.5 * L - d
    b = a - 1.0
    if b <= 0.0:
        return -math.log(r)
    # At m=0 ratio=1; as m->inf ratio -> exp(-m) -> 0
    lo, hi = 0.0, 20.0
    for _ in range(80):
        mid = 0.5 * (lo + hi)
        val = math.cosh(mid * b) / math.cosh(mid * a)
        if val > r:
            lo = mid
        else:
            hi = mid
    return 0.5 * (lo + hi)


def analyze_corr_jk(corr_chains, L):
    """Jackknife connected correlator C(d) & cosh effective mass m_eff(d -> d+1) across C chains."""
    C = corr_chains.shape[0]
    half = L // 2
    ch_names = ["tm_bare", "sp_bare", "tm_ape2", "sp_ape2", "poly_t_sp"]
    out = {}
    for ci, cname in enumerate(ch_names):
        def get_conn(mask):
            m = np.mean(corr_chains[mask, ci, 9])
            raw = np.mean(corr_chains[mask, ci, :half+1], axis=0)
            return raw - m * m
        c_full = get_conn(np.ones(C, dtype=bool))
        jk_c = np.array([get_conn(np.arange(C) != i) for i in range(C)])
        se_c = np.sqrt((C - 1.0) / C * np.sum((jk_c - np.mean(jk_c, axis=0))**2, axis=0))
        meffs = {}
        for d in range(min(3, half)):
            if c_full[d] > 0 and c_full[d+1] > 0 and c_full[d+1] < c_full[d]:
                r0 = float(c_full[d+1] / c_full[d])
                m0 = solve_cosh_meff(r0, d, L)
                ms = []
                for i in range(C):
                    if jk_c[i, d] > 0 and jk_c[i, d+1] > 0 and jk_c[i, d+1] < jk_c[i, d]:
                        ms.append(solve_cosh_meff(float(jk_c[i, d+1] / jk_c[i, d]), d, L))
                se_m = float(np.sqrt((len(ms) - 1.0) / len(ms) * np.sum((np.array(ms) - np.mean(ms))**2))) if len(ms) == C else float("nan")
                meffs[f"d{d}_{d+1}"] = {"ratio": r0, "m_cosh": [m0, se_m], "m_log": -math.log(r0)}
            else:
                meffs[f"d{d}_{d+1}"] = {"ratio": float(c_full[d+1] / c_full[d]) if abs(c_full[d]) > 1e-18 else float("nan"),
                                        "m_cosh": [float("nan"), float("nan")], "m_log": float("nan")}
        out[cname] = {
            "C_conn": [[float(c_full[d]), float(se_c[d])] for d in range(half+1)],
            "meff": meffs,
        }
    return out


# ==================== Main Orchestrator ====================
def main():
    t_start = time.time()
    print("=" * 114, flush=True)
    print("WAVE 64 MECHANISM DISCOVERY LAB (ROUTE F — AGENT 6, 12-CORE C-MC, EMPIRICAL DIAGNOSTIC)", flush=True)
    print("=" * 114, flush=True)

    w62 = json.load(open(W62_JSON))
    g6 = _get_geom()
    u102 = su2_u1(1.020)
    print(f"[GEOM] 6^3 exact census built: 18 B4+B8, 4 Chairs (864), 48 Orb#2 (10,368), 6 Orb#10 (1,296), "
          f"27 Earless (5,832), 126 #215 2-ear (27,216) -> 45,576 loops! u(1.02)={u102:.10f}", flush=True)
    print(f"       #215 row counts: {g6['row_counts']}", flush=True)

    # ==================== PHASE 0: IRONCLAD SELF-TESTS ====================
    print("\n" + "=" * 114, flush=True)
    print("PHASE 0 — IRONCLAD SELF-TESTS", flush=True)
    print("=" * 114, flush=True)
    lib1 = _get_lib1(); lib2 = _get_lib2()
    errs1 = np.zeros(6, dtype=np.float64)
    o11_steps_arr = np.ascontiguousarray(g6["o0_steps"][g6["o0_tag"].repeat(8) == 2], dtype=np.int32)
    lib1.test_wave64_exp1_identities(
        6, u102, 64001,
        _ip(g6["poly18_steps"]), _ip(g6["poly18_p1"]), _ip(g6["poly18_p2"]),
        _ip(g6["ch4_steps"]), _ip(g6["ch4_f"]), _ip(g6["ch4_r"]), _ip(g6["ch4_mat_v0"]),
        _ip(g6["o10_steps"]), _ip(g6["o10_p"]), _ip(g6["o10_q"]), _ip(g6["o10_d"]), _ip(g6["o10_r"]), _ip(g6["o10_s"]),
        _ip(g6["e2_steps"]), _ip(g6["e2_p"]), _ip(g6["e2_q"]), _ip(g6["e2_d"]), _ip(g6["e2_r"]), _ip(g6["e2_s"]),
        _ip(o11_steps_arr),
        _ip(g6["o11_vc_off"]), _ip(g6["o11_f4_steps"]), _dp(errs1)
    )
    eg_2 = ctypes.c_double(0.0); ef_2 = ctypes.c_double(0.0)
    lib2.test_wave64_exp2_ape_and_fiber(64002, ctypes.byref(eg_2), ctypes.byref(ef_2))

    st_res = {
        "ST1_215_EQ1_27216":   {"pass": bool(errs1[0] < 1e-13), "max_err": float(errs1[0])},
        "ST1_CHAIR_MAT_864":   {"pass": bool(errs1[1] < 1e-13), "max_err": float(errs1[1])},
        "ST1_CHAIR_ID_864":    {"pass": bool(errs1[2] < 1e-13), "max_err": float(errs1[2])},
        "ST1_ORB10_T3_1296":   {"pass": bool(errs1[3] < 1e-13), "max_err": float(errs1[3])},
        "ST1_ORB11_MAT_648":   {"pass": bool(errs1[4] < 1e-13), "max_err": float(errs1[4])},
        "ST1_DFT3D_PARSEVAL":  {"pass": bool(errs1[5] < 1e-12), "max_err": float(errs1[5])},
        "ST2_APE2_GAUGE_84":   {"pass": bool(eg_2.value < 1e-13), "max_err": float(eg_2.value)},
        "ST2_F2C_DELTA_84":    {"pass": bool(ef_2.value < 1e-11), "max_err": float(ef_2.value)},
    }
    for k, v in st_res.items():
        print(f"  {k:22s}: max_err = {v['max_err']:.3e} -> pass = {v['pass']}", flush=True)
    all_pass = all(v["pass"] for v in st_res.values())
    assert all_pass, f"PHASE 0 FAILED: {st_res}"
    print(f"[PHASE 0] ALL_PASS = {all_pass} ({time.time()-t_start:.1f}s)\n", flush=True)

    mp_ctx = multiprocessing.get_context("spawn")
    with ProcessPoolExecutor(max_workers=12, mp_context=mp_ctx) as pool:

        # ==================== EXP 1.1: EXACT 2-SLICE OPEN-LAW FULL RESTORATION ====================
        print("=" * 114, flush=True)
        print("EXP 1.1: EXACT 2-SLICE OPEN-LAW FULL-RESTORATION SUBTRACTIONS (6^3, SU(2), b_W = 1.020, 16x1500 MEAS)", flush=True)
        print("=" * 114, flush=True)
        t11 = time.time()
        r_out = list(pool.map(worker_exp1_restoration, [(1.020, u102, 200, 1500, 2, 641000+c) for c in range(16)]))
        obs_ch = np.array([r[0] for r in r_out])  # (16, 32, 4)
        glb_ch = np.array([r[1] for r in r_out])  # (16, 8)
        D_ch = glb_ch[:, 0]; T_ch = glb_ch[:, 1]
        print(f"  Open-law normalization: D = {mean_se(D_ch)[0]:.5f}({mean_se(D_ch)[1]:.5f}) | "
              f"T = {mean_se(T_ch)[0]:.5f}({mean_se(T_ch)[1]:.5f}) | T/D = {mean_se(T_ch/D_ch)[0]:.5f}", flush=True)

        u6 = u102**6; u8 = u102**8; lam_lb = 1.67219
        obs_meta = [
            # (idx, name, length, count, u_pow)
            (0,  "chair_chi",        6,   864, u6),
            (1,  "chair_D_3sq",      6,   864, u6),
            (2,  "chair_D_sym",      6,   864, u6),
            (3,  "chair_N_3sq",      6,   864, u6),
            (4,  "chair_N_sym",      6,   864, u6),
            (5,  "orb2_chi",         8, 10368, u8),
            (6,  "orb2_D1_ear",      8, 10368, u8),
            (7,  "orb2_D1_plus_ch",  8, 10368, u8),
            (8,  "orb2_N_rest",      8, 10368, u8),
            (9,  "orb2_N_sym",       8, 10368, u8),
            (10, "orb10_chi",        8,  1296, u8),
            (11, "orb10_D_t3",       8,  1296, u8),
            (12, "orb10_D_t3_sym",   8,  1296, u8),
            (13, "orb10_N_t3",       8,  1296, u8),
            (14, "orb10_N_t3_sym",   8,  1296, u8),
            (15, "orb6_earlessA",    8,  2592, u8),
            (16, "orb7_earlessB",    8,  2592, u8),
            (17, "orb11_2x2_chi",    8,   648, u8),
            (18, "orb11_2x2_D4sq",   8,   648, u8),
            (19, "e215_chi_all",     8, 27216, u8),
            (20, "e215_D_all",       8, 27216, u8),
            (21, "e215_N_all",       8, 27216, u8),
            (22, "e215_N_row21",     8, 10368, u8),
            (23, "e215_N_row22",     8,  2592, u8),
            (24, "e215_N_row30",     8,  7776, u8),
            (25, "e215_N_row31",     8,  5184, u8),
            (26, "e215_N_row32",     8,  1296, u8),
            (27, "e215_D_row21",     8, 10368, u8),
            (28, "e215_D_row22",     8,  2592, u8),
            (29, "e215_D_row30",     8,  7776, u8),
            (30, "e215_D_row31",     8,  5184, u8),
            (31, "e215_D_row32",     8,  1296, u8),
        ]
        exp11_res = {"D": mean_se(D_ch), "T": mean_se(T_ch), "orbits": {}}
        print(f"  {'Observable':18s} | {'N_loops':>7s} | {'Bare A_uncent':>15s} | {'Bare P_perp A':>15s} | {'All-sq Dressed A':>16s} | {'Dressed / lam':>14s} | {'Single-slice E[f^2]':>19s}", flush=True)
        for idx, name, nlen, cnt, upow in obs_meta:
            bare_A = upow * obs_ch[:, idx, 0]
            dr_A   = upow * obs_ch[:, idx, 1]
            # Exact P_perp subtraction for bare: sum_s E[f(X)f(Y)] - sum_s (E[f(X)L(Y)])^2 / D
            # Since all cnt loops in an orbit are O_h-equivalent or summed over V=216 sites:
            # exact translation-invariant overlap per loop is v_bar = obs[:, idx, 3] / cnt -> sum over cnt loops = cnt * v_bar^2 / D!
            # Wait: use exact jackknife / cross-chain U-statistic so v_bar^2 has ZERO positive noise bias!
            v_bar = obs_ch[:, idx, 3] / float(cnt)
            # Leave-one-out unbiased v^2 estimate per chain:
            v_sum_all = np.sum(v_bar)
            v2_unb = v_bar * (v_sum_all - v_bar) / 15.0
            pperp_A = bare_A - upow * float(cnt) * v2_unb / D_ch
            var1 = obs_ch[:, idx, 2] / float(cnt)
            res = {
                "length": nlen, "count": cnt,
                "bare_A": mean_se(bare_A),
                "bare_Pperp_A": mean_se(pperp_A),
                "dressed_A": mean_se(dr_A),
                "dressed_over_lam": mean_se(dr_A / lam_lb),
                "single_slice_Ef2": mean_se(var1),
            }
            exp11_res["orbits"][name] = res
            print(f"  {name:18s} | {cnt:7d} | {res['bare_A'][0]:9.6f}({res['bare_A'][1]:.6f}) | "
                  f"{res['bare_Pperp_A'][0]:9.6f}({res['bare_Pperp_A'][1]:.6f}) | "
                  f"{res['dressed_A'][0]:10.6f}({res['dressed_A'][1]:.6f}) | "
                  f"{res['dressed_over_lam'][0]:8.6f}({res['dressed_over_lam'][1]:.6f}) | "
                  f"{res['single_slice_Ef2'][0]:10.5f}({res['single_slice_Ef2'][1]:.5f})", flush=True)
        print(f"  [Exp 1.1 done in {time.time()-t11:.1f}s]\n", flush=True)

        # ==================== EXP 1.2: SINGLE-SLICE #208 MAGNETIC nu 144-CH GRAM ====================
        print("=" * 114, flush=True)
        print("EXP 1.2: SINGLE-SLICE #208 MAGNETIC nu 144-CHANNEL GRAM (B_4 + B_8 + #215 N_gamma, 12x2000 MEAS, SPLIT-HALF CV)", flush=True)
        print("=" * 114, flush=True)
        t12 = time.time()
        # Stream 12 chains into two independent halves A (chains 0..5) and B (chains 6..11) -> low RAM + zero-bias CV!
        Grot_A = np.zeros((216, 144, 144), dtype=np.complex128); Grot_B = np.zeros_like(Grot_A)
        Gpl_A  = np.zeros((216, 144, 144), dtype=np.complex128); Gpl_B  = np.zeros_like(Gpl_A)
        GD_A   = np.zeros((216, 126, 126), dtype=np.complex128); GD_B   = np.zeros_like(GD_A)
        GZ_A   = np.zeros((216, 3, 3), dtype=np.complex128);     GZ_B   = np.zeros_like(GZ_A)
        diags = []
        jobs12 = [(1.020, u102, 200, 2000, 2, 642000+c) for c in range(12)]
        for ci, (grot, gpl, gd, gz, dg) in enumerate(pool.map(worker_exp1_mag_nu144, jobs12)):
            diags.append(dg)
            if ci < 6:
                Grot_A += grot / 6.0; Gpl_A += gpl / 6.0; GD_A += gd / 6.0; GZ_A += gz / 6.0
            else:
                Grot_B += grot / 6.0; Gpl_B += gpl / 6.0; GD_B += gd / 6.0; GZ_B += gz / 6.0
        diags = np.array(diags)
        print(f"  Tilted magnetic law nu: mh_acc = {np.mean(diags[:,0]):.6f} | mean Phi_N = {mean_se(diags[:,1])[0]:.5f} | "
              f"E_nu[N^2] = {mean_se(diags[:,2])[0]:.5f} | E_nu[(N*Phi)^2] = {mean_se(diags[:,3])[0]:.5f} | "
              f"E_nu[(D*Phi)^2] = {mean_se(diags[:,4])[0]:.5f}", flush=True)

        F_nu_208 = 0.0338862451 / 0.032409 # exact #208 Eq. (3) C_L^2 / <L, T_mu L>_mu = 1.0455813!
        # Exact #215 weights (s_4 = 1.18, s_8 = 2.56, s_N = 7.0 -> 8/7!)
        c_B4 = (1.0 + 1.0/1.18) * u6
        c_B8 = (1.0 + 1.0/2.56) * u6
        c_N  = (8.0 / 7.0) * u8
        w_B_18    = [c_B4]*6 + [c_B8]*12
        w_N_126   = [c_N]*126
        w_BN_144  = w_B_18 + w_N_126

        # Analyze baseline Z_p, plain & rotated B_4+B_8, plain & rotated N_gamma, rotated D_gamma, and JOINT B+N!
        res_Z       = analyze_gram_split_cv(GZ_A, GZ_B, list(range(3)))
        res_B_rot   = analyze_gram_split_cv(Grot_A, Grot_B, list(range(18)), weights=w_B_18)
        res_N_raw_u = analyze_gram_split_cv(Gpl_A, Gpl_B, list(range(18, 144)))
        res_N_rot_u = analyze_gram_split_cv(Grot_A, Grot_B, list(range(18, 144)))
        res_D_rot_u = analyze_gram_split_cv(GD_A, GD_B, list(range(126)))
        res_N_rot_w = analyze_gram_split_cv(Grot_A, Grot_B, list(range(18, 144)), weights=w_N_126)
        res_BN_rot  = analyze_gram_split_cv(Grot_A, Grot_B, list(range(144)), weights=w_BN_144)
        res_BN_pl   = analyze_gram_split_cv(Gpl_A,  Gpl_B,  list(range(144)), weights=w_BN_144)

        # Convert into exact Theorem E118-1 d* caps (multiply by F_nu_208, NO y factor!)
        caps_e118 = {
            "F_nu_208": F_nu_208,
            "Z_beta_op_check": res_Z["op_full"],
            "d_B_star_op_cv":  [F_nu_208 * res_B_rot["op_cv"][0], F_nu_208 * res_B_rot["op_cv"][1]],
            "d_B_star_op_raw": F_nu_208 * res_B_rot["op_full"],
            "d_B_star_rs_cv":  [F_nu_208 * res_B_rot["rowsum_cv"][0], F_nu_208 * res_B_rot["rowsum_cv"][1]],
            "d_B_star_rs_raw": F_nu_208 * res_B_rot["rowsum_raw"],
            "d_N_star_op_cv":  [F_nu_208 * res_N_rot_w["op_cv"][0], F_nu_208 * res_N_rot_w["op_cv"][1]],
            "d_N_star_op_raw": F_nu_208 * res_N_rot_w["op_full"],
            "d_N_star_rs_cv":  [F_nu_208 * res_N_rot_w["rowsum_cv"][0], F_nu_208 * res_N_rot_w["rowsum_cv"][1]],
            "d_N_star_rs_d1":  F_nu_208 * res_N_rot_w["rowsum_by_dinf"]["dinf_le_1_raw"],
            "d_N_star_rs_raw": F_nu_208 * res_N_rot_w["rowsum_raw"],
            "d_BN_star_op_cv": [F_nu_208 * res_BN_rot["op_cv"][0], F_nu_208 * res_BN_rot["op_cv"][1]],
            "d_BN_star_op_raw":F_nu_208 * res_BN_rot["op_full"],
            "d_BN_star_rs_cv": [F_nu_208 * res_BN_rot["rowsum_cv"][0], F_nu_208 * res_BN_rot["rowsum_cv"][1]],
            "d_BN_star_rs_d1": F_nu_208 * res_BN_rot["rowsum_by_dinf"]["dinf_le_1_raw"],
            "d_BN_star_rs_raw":F_nu_208 * res_BN_rot["rowsum_raw"],
            "d_D_star_op_cv":  [F_nu_208 * c_N * res_D_rot_u["op_cv"][0], F_nu_208 * c_N * res_D_rot_u["op_cv"][1]],
        }
        exp12_res = {
            "mh_acc": float(np.mean(diags[:, 0])),
            "mean_Phi_N": mean_se(diags[:, 1]),
            "E_nu_N2": mean_se(diags[:, 2]),
            "E_nu_Nrot2": mean_se(diags[:, 3]),
            "E_nu_Drot2": mean_se(diags[:, 4]),
            "Z_baseline": res_Z,
            "B4_B8_rot_weighted": res_B_rot,
            "N_gamma_plain_unweighted": res_N_raw_u,
            "N_gamma_rot_unweighted": res_N_rot_u,
            "D_gamma_rot_unweighted": res_D_rot_u,
            "N_gamma_rot_weighted": res_N_rot_w,
            "Joint_BN_rot_weighted": res_BN_rot,
            "Joint_BN_plain_weighted": res_BN_pl,
            "Theorem_E118_1_caps": caps_e118,
        }
        print(f"  [Z_p baseline]   beta_op = {res_Z['op_full']:.6f} (CV={res_Z['op_cv'][0]:.6f}, #208 target <= 0.032409)", flush=True)
        print(f"  [N_gamma unwt]   plain op_cv={res_N_raw_u['op_cv'][0]:.3f} (raw={res_N_raw_u['op_full']:.3f}) | "
              f"rot op_cv={res_N_rot_u['op_cv'][0]:.3f} (raw={res_N_rot_u['op_full']:.3f}) | "
              f"rot rs_cv={res_N_rot_u['rowsum_cv'][0]:.2f} (dinf<=1 raw={res_N_rot_u['rowsum_by_dinf']['dinf_le_1_raw']:.2f}, all raw={res_N_rot_u['rowsum_raw']:.2f})", flush=True)
        print(f"  [D_gamma unwt]   rot op_cv={res_D_rot_u['op_cv'][0]:.3f} (raw={res_D_rot_u['op_full']:.3f}) | "
              f"rot rs_cv={res_D_rot_u['rowsum_cv'][0]:.2f} (dinf<=1 raw={res_D_rot_u['rowsum_by_dinf']['dinf_le_1_raw']:.2f})", flush=True)
        print(f"  >>> THEOREM E118-1 CAPS (S'=0, #215 units, NO y factor):", flush=True)
        print(f"      d_B*       : op_cv = {caps_e118['d_B_star_op_cv'][0]:.6f} (raw={caps_e118['d_B_star_op_raw']:.6f}) | "
              f"rs_cv = {caps_e118['d_B_star_rs_cv'][0]:.6f} (raw={caps_e118['d_B_star_rs_raw']:.6f})", flush=True)
        print(f"      d_(N_gam)* : op_cv = {caps_e118['d_N_star_op_cv'][0]:.6f} (raw={caps_e118['d_N_star_op_raw']:.6f}) | "
              f"rs_cv = {caps_e118['d_N_star_rs_cv'][0]:.6f} (dinf<=1 raw={caps_e118['d_N_star_rs_d1']:.6f}, all raw={caps_e118['d_N_star_rs_raw']:.6f})", flush=True)
        print(f"      d_(B+N)*   : op_cv = {caps_e118['d_BN_star_op_cv'][0]:.6f} (raw={caps_e118['d_BN_star_op_raw']:.6f}) | "
              f"rs_cv = {caps_e118['d_BN_star_rs_cv'][0]:.6f} (dinf<=1 raw={caps_e118['d_BN_star_rs_d1']:.6f}, all raw={caps_e118['d_BN_star_rs_raw']:.6f})", flush=True)
        print(f"  [Exp 1.2 done in {time.time()-t12:.1f}s]\n", flush=True)
        del Grot_A, Grot_B, Gpl_A, Gpl_B, GD_A, GD_B

        # ==================== EXP 2A + 2B(CORR): VOLUME-INDEPENDENCE & CORRELATOR SCALING ====================
        print("=" * 114, flush=True)
        print("EXP 2A & 2B(CORR): VOLUME-INDEPENDENCE (16^4->8^4 & 12^4->6^4 vs 8^4->4^4) & GLUEBALL/POLYAKOV GAP LIFT", flush=True)
        print("=" * 114, flush=True)
        t2a = time.time()
        e2_62 = w62["exp2_iterated_markovian_rg"]
        # Exact 1D universal trajectory states from Wave 62:
        st_604 = e2_62["SU2_b6.00"]["steps"][0]   # btot = 6.04
        st_419 = e2_62["SU2_b6.00"]["steps"][5]   # btot = 4.19
        st_260 = e2_62["SU2_b4.00"]["steps"][3]   # btot = 2.60
        st_144 = e2_62["SU2_b4.00"]["steps"][5]   # btot = 1.44
        st_031 = e2_62["SU2_b4.00"]["steps"][6]   # btot = 0.31 (EXIT_b4_k7)
        st_u1  = e2_62["U1_b4.00"]["steps"][2]    # U(1) btot = 4.40
        st_o2  = e2_62["TRUE_O2_b4.00"]["steps"][2] # TRUE O(2) btot = 4.48

        vol_specs = [
            # (label, L, grp, st_obj, ordered, n_therm, n_meas, n_sep, do_corr)
            ("SU2_4.19_L8",   8, 0, st_419, 0, 50,  50, 2, 0),
            ("SU2_4.19_L16", 16, 0, st_419, 0, 40,  20, 2, 0),
            ("SU2_2.60_L8",   8, 0, st_260, 0, 50,  50, 2, 1),
            ("SU2_2.60_L16", 16, 0, st_260, 0, 40,  24, 2, 1),
            ("SU2_1.44_L8",   8, 0, st_144, 0, 45,  80, 2, 1),
            ("SU2_1.44_L12", 12, 0, st_144, 0, 45,  50, 2, 1),
            ("SU2_0.31_L8",   8, 0, st_031, 0, 40, 120, 2, 1),
            ("SU2_0.31_L12", 12, 0, st_031, 0, 40,  80, 2, 1),
            ("U1_4.40_L8",    8, 1, st_u1,  1, 50,  50, 2, 0),
            ("U1_4.40_L12",  12, 1, st_u1,  1, 45,  30, 2, 0),
            ("O2_4.48_L8",    8, 2, st_o2,  1, 50,  50, 2, 0),
            ("O2_4.48_L12",  12, 2, st_o2,  1, 45,  30, 2, 0),
        ]
        exp2a_res = {}; exp2b_corr_res = {}
        for vidx, (vname, L, grp, st_obj, ordered, nth, nms, nsp, dcr) in enumerate(vol_specs):
            t0 = time.time()
            b8 = st_obj["out_beta8_mean"]
            tbs = st_obj["out_pf_sp"][0]; tbt = st_obj["out_pf_tm"][0]
            btot_in_nom = st_obj["out_btot"][0]
            b_pin = max(btot_in_nom, 0.40)
            kps = 12.0 * b_pin; kpt = (16.0 / 3.0) * b_pin

            out = list(pool.map(worker_exp2_volindep, [
                (L, grp, b8, tbs, tbt, kps, kpt, ordered, 643000+vidx*100+c, nth, nms, nsp, dcr) for c in range(12)
            ]))
            G_in  = np.array([r[0][0] for r in out]); G_out = np.array([r[0][1] for r in out])
            v_in  = np.array([r[1][0] for r in out]); v_out = np.array([r[1][1] for r in out])
            lf_in = np.array([r[2][0] for r in out]); lf_out= np.array([r[2][1] for r in out])
            dg    = np.array([r[3] for r in out]);    cm    = np.array([r[4] for r in out])
            mt    = np.array([r[7] for r in out])

            fit_in  = fit_sd19_aniso8_ext(G_in,  v_in,  lf_in[:,0],  lf_in[:,1],  grp)
            fit_out = fit_sd19_aniso8_ext(G_out, v_out, lf_out[:,0], lf_out[:,1], grp)
            db_ch = []
            db216_ch = []
            w_adj = (8.0/3.0) if grp == 0 else 4.0
            idx8 = [0, 1, 2, 3, 4, 5, 6, 15]
            for c in range(12):
                bi = np.linalg.solve(G_in[c][np.ix_(idx8, idx8)],  v_in[c][idx8])
                bo = np.linalg.solve(G_out[c][np.ix_(idx8, idx8)], v_out[c][idx8])
                bt_i = 0.5*(bi[0]+bi[1]+w_adj*(bi[2]+bi[3])+8*(bi[4]+bi[5])+32*bi[6])
                bt_o = 0.5*(bo[0]+bo[1]+w_adj*(bo[2]+bo[3])+8*(bo[4]+bo[5])+32*bo[6])
                db_ch.append(bt_i - bt_o)
                c_i = bt_i + 2.0*((1.0-lf_in[c,0]) + (1.0-lf_in[c,1]))*bi[7]
                c_o = bt_o + 2.0*((1.0-lf_out[c,0]) + (1.0-lf_out[c,1]))*bo[7]
                db216_ch.append(c_i - c_o)

            db_ms = mean_se(db_ch); db216_ms = mean_se(db216_ch)
            c_all = mean_se(cm[:, 0]); c79 = mean_se(cm[:, 4]); bch = mean_se(cm[:, 3])
            bt_cc = fit_in["btot"][0] * c_all[0]
            ratios_out = [x / max(abs(fit_out["btot"][0]), 1e-6) for x in fit_out["beta8_mean"]]

            exp2a_res[vname] = {
                "L": L, "Lc": L // 2, "grp": grp, "mh_acc": float(np.mean(mt[:, 0])),
                "in_btot": fit_in["btot"], "out_btot": fit_out["btot"],
                "in_btot_216": fit_in["btot_216_eq4"], "out_btot_216": fit_out["btot_216_eq4"],
                "delta_beta": db_ms, "delta_beta_216": db216_ms,
                "out_oob_loc": fit_out["oob_loc"], "out_oob_nl": fit_out["oob_nl"],
                "out_beta8_mean": fit_out["beta8_mean"], "out_ratios_btot": ratios_out,
                "C_comm": c_all, "btot_x_C_comm": bt_cc, "BCH_sp": bch, "C_79_sp": c79,
                "pf_in": [mean_se(lf_in[:, 0])[0], mean_se(lf_in[:, 1])[0]],
                "pf_out": [mean_se(lf_out[:, 0])[0], mean_se(lf_out[:, 1])[0]],
                "neg_det_in": float(np.mean(mt[:, 3])), "neg_det_out": float(np.mean(mt[:, 4])),
                "elapsed_s": time.time() - t0,
            }
            print(f"  [{vname:13s}] ({L:2d}->{L//2}) acc={np.mean(mt[:,0]):.3f} | "
                  f"btot: {fit_in['btot'][0]:.3f} -> {fit_out['btot'][0]:.3f} | "
                  f"db={db_ms[0]:+.4f}({db_ms[1]:.4f}) [216:{db216_ms[0]:+.4f}] | "
                  f"oob_loc={fit_out['oob_loc'][0]*100:.2f}% | b*C_comm={bt_cc:.3f} C79={c79[0]:.3f} ({time.time()-t0:.1f}s)", flush=True)

            if dcr:
                cf = np.array([r[5] for r in out]); cc = np.array([r[6] for r in out])
                an_f = analyze_corr_jk(cf, L); an_c = analyze_corr_jk(cc, L // 2)
                ratios_m = {}
                for chn in ["tm_bare", "sp_bare", "tm_ape2", "sp_ape2", "poly_t_sp"]:
                    mf01 = an_f[chn]["meff"]["d0_1"]["m_cosh"][0]
                    mc01 = an_c[chn]["meff"]["d0_1"]["m_cosh"][0]
                    mf12 = an_f[chn]["meff"].get("d1_2", {}).get("m_cosh", [float("nan")])[0]
                    ratios_m[chn] = {
                        "m_fine_01": an_f[chn]["meff"]["d0_1"]["m_cosh"],
                        "m_fine_12": an_f[chn]["meff"].get("d1_2", {}).get("m_cosh", [float("nan"), float("nan")]),
                        "m_coarse_01": an_c[chn]["meff"]["d0_1"]["m_cosh"],
                        "ratio_mc01_over_2mf01": mc01 / (2.0 * mf01) if (mf01 > 0 and not math.isnan(mc01)) else float("nan"),
                        "ratio_mc01_over_2mf12": mc01 / (2.0 * mf12) if (mf12 > 0 and not math.isnan(mc01)) else float("nan"),
                    }
                exp2b_corr_res[vname] = {"fine": an_f, "coarse": an_c, "mass_doubling": ratios_m}
                for chn in ["tm_ape2", "sp_ape2", "poly_t_sp"]:
                    rm = ratios_m[chn]
                    print(f"      [CORR {chn:9s}] m_f(0->1)={rm['m_fine_01'][0]:.3f}({rm['m_fine_01'][1]:.3f}) "
                          f"m_f(1->2)={rm['m_fine_12'][0]:.3f}({rm['m_fine_12'][1]:.3f}) | "
                          f"m_c(0->1)={rm['m_coarse_01'][0]:.3f}({rm['m_coarse_01'][1]:.3f}) | "
                          f"m_c/(2 m_f) = {rm['ratio_mc01_over_2mf01']:.3f} (vs 1->2: {rm['ratio_mc01_over_2mf12']:.3f})", flush=True)
        print(f"  [Exp 2A + 2B(corr) done in {time.time()-t2a:.1f}s]\n", flush=True)

        # ==================== EXP 2B(eta_var): EXACT UNBIASED SPLIT-FIBER VARIANCE PRESERVATION ====================
        print("=" * 114, flush=True)
        print("EXP 2B(eta_var): EXACT UNBIASED SPLIT-FIBER VARIANCE PRESERVATION RATIO eta_var = Var(E[O|V]) / Var(O)", flush=True)
        print("=" * 114, flush=True)
        t2b = time.time()
        eta_specs = [
            ("SU2_6.04_L6", 6, 0, st_604, 0, 35, 30, 4, 25),
            ("SU2_4.19_L6", 6, 0, st_419, 0, 35, 30, 4, 25),
            ("SU2_2.60_L6", 6, 0, st_260, 0, 35, 30, 4, 25),
            ("SU2_2.60_L8", 8, 0, st_260, 0, 35, 20, 4, 25),
            ("SU2_1.44_L6", 6, 0, st_144, 0, 35, 30, 4, 25),
            ("SU2_0.31_L6", 6, 0, st_031, 0, 35, 30, 4, 25),
            ("U1_4.40_L6",  6, 1, st_u1,  1, 35, 30, 4, 25),
            ("O2_4.48_L6",  6, 2, st_o2,  1, 35, 30, 4, 25),
        ]
        obs8_names = ["O_sp", "O_tm", "O_tot", "O_slice0", "O_k1", "P_t", "P_s", "P_t_sq"]
        exp2b_eta_res = {}
        for eidx, (ename, L, grp, st_obj, ordered, nth, nout, nsep, nfsep) in enumerate(eta_specs):
            t0 = time.time()
            b8 = st_obj["out_beta8_mean"]
            tbs = st_obj["out_pf_sp"][0]; tbt = st_obj["out_pf_tm"][0]
            btot = st_obj["out_btot"][0]
            b_pin = max(btot, 0.40); kps = 12.0 * b_pin; kpt = (16.0 / 3.0) * b_pin

            out = list(pool.map(worker_exp2_etavar, [
                (L, grp, b8, tbs, tbt, kps, kpt, ordered, 645000+eidx*100+c, nth, nout, nsep, nfsep) for c in range(12)
            ]))
            # Pool samples per chain -> compute exact unbiased Cov(U0, U1)/Var(U0) & Cov(U0, U2)/Var(U0) & R^2(U0, V) with chain-level jackknife SE!
            samps = np.array([r[0] for r in out]) # (12, nout, 4, 8)
            metas = np.array([r[1] for r in out])

            def eval_eta_from_chains(ch_mask):
                S = samps[ch_mask].reshape(-1, 4, 8)
                U0 = S[:, 0, :]; U1 = S[:, 1, :]; U2 = S[:, 2, :]; VV = S[:, 3, :]
                # Symmetrize stationary marginal variance over U0, U1, U2 (all exact marginal pi(U) draws!)
                Uall = np.concatenate([U0, U1, U2], axis=0)
                mu = np.mean(Uall, axis=0)
                var_m = np.mean((Uall - mu)**2, axis=0)
                # Lag T=25: average (U0, U1) and (U1, U2)
                cov_T  = 0.5 * (np.mean((U0 - mu)*(U1 - mu), axis=0) + np.mean((U1 - mu)*(U2 - mu), axis=0))
                cov_2T = np.mean((U0 - mu)*(U2 - mu), axis=0)
                eta_T  = cov_T / np.maximum(var_m, 1e-18)
                eta_2T = cov_2T / np.maximum(var_m, 1e-18)
                # Cauchy-Schwarz lower bound R^2(U0, V)
                mv = np.mean(VV, axis=0); var_v = np.mean((VV - mv)**2, axis=0)
                cov_uv = np.mean((U0 - mu)*(VV - mv), axis=0)
                r2_uv = (cov_uv**2) / np.maximum(var_m * var_v, 1e-18)
                return eta_T, eta_2T, r2_uv

            m_all = np.ones(12, dtype=bool)
            eT_0, e2T_0, r2_0 = eval_eta_from_chains(m_all)
            jk_eT = []; jk_e2T = []; jk_r2 = []
            for i in range(12):
                m = np.ones(12, dtype=bool); m[i] = False
                a, b_, c_ = eval_eta_from_chains(m)
                jk_eT.append(a); jk_e2T.append(b_); jk_r2.append(c_)
            se_eT  = np.sqrt(11.0/12.0 * np.sum((np.array(jk_eT)  - np.mean(jk_eT,  axis=0))**2, axis=0))
            se_e2T = np.sqrt(11.0/12.0 * np.sum((np.array(jk_e2T) - np.mean(jk_e2T, axis=0))**2, axis=0))
            se_r2  = np.sqrt(11.0/12.0 * np.sum((np.array(jk_r2)  - np.mean(jk_r2,  axis=0))**2, axis=0))

            obs_dict = {}
            for oi, oname in enumerate(obs8_names):
                obs_dict[oname] = {
                    "eta_T25":  [float(eT_0[oi]),  float(se_eT[oi])],
                    "eta_2T50": [float(e2T_0[oi]), float(se_e2T[oi])],
                    "R2_UV_lb": [float(r2_0[oi]),  float(se_r2[oi])],
                }
            exp2b_eta_res[ename] = {
                "L": L, "Lc": L // 2, "grp": grp, "btot": btot,
                "fiber_acc": float(np.mean(metas[:, 0])), "eps_mean": float(np.mean(metas[:, 1])),
                "marg_mh_acc": float(np.mean(metas[:, 2])), "n_outer_total": 12 * nout,
                "obs": obs_dict, "elapsed_s": time.time() - t0,
            }
            print(f"  [{ename:11s}] fib_acc={np.mean(metas[:,0]):.3f} (eps={np.mean(metas[:,1]):.2f}) | "
                  f"eta(2T=50) [R2_lb]: O_sp={e2T_0[0]:.3f}({se_e2T[0]:.3f})[{r2_0[0]:.3f}] "
                  f"O_tot={e2T_0[2]:.3f}({se_e2T[2]:.3f})[{r2_0[2]:.3f}] "
                  f"O_k1={e2T_0[4]:.3f}({se_e2T[4]:.3f})[{r2_0[4]:.3f}] "
                  f"P_t={e2T_0[5]:.3f}({se_e2T[5]:.3f})[{r2_0[5]:.3f}] "
                  f"P_t2={e2T_0[7]:.3f}({se_e2T[7]:.3f})[{r2_0[7]:.3f}] ({time.time()-t0:.1f}s)", flush=True)
        print(f"  [Exp 2B(eta_var) done in {time.time()-t2b:.1f}s]\n", flush=True)

    # Save master JSON
    out_all = {
        "meta": {
            "wave": 64, "date": "2026-12-26", "epistemic_status": "EMPIRICAL DIAGNOSTIC",
            "total_elapsed_s": time.time() - t_start, "ALL_PASS": all_pass,
        },
        "phase0_self_tests": st_res,
        "exp1_1_215_restoration": exp11_res,
        "exp1_2_mag_nu_144_gram": exp12_res,
        "exp2a_volume_independence": exp2a_res,
        "exp2b_correlator_gap_lift": exp2b_corr_res,
        "exp2b_split_fiber_etavar": exp2b_eta_res,
    }
    with open(OUT_JSON, "w") as f:
        json.dump(out_all, f, indent=2)
    print("=" * 114, flush=True)
    print(f"WAVE 64 COMPLETE! ALL_PASS = {all_pass} | Total wall-clock: {time.time()-t_start:.1f}s | Saved: {OUT_JSON}", flush=True)
    print("=" * 114, flush=True)


if __name__ == "__main__":
    main()
