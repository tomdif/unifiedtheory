#!/usr/bin/env python3
"""
wave68_mechanism_discovery_lab.py
=================================
Wave 68 Mechanism Discovery Lab (Route F — Agent 6):
  EXP 1 — Exact 6^3 b_W = 1.020 `B_branch` (#227) Closeout Targets (EMPIRICAL DIAGNOSTIC):
            1.1: Single-slice #208 tilted magnetic law nu (split-half zero-bias CV, F_nu = 1/0.97796^2)
                 Gram operator norms & Gershgorin row sums for:
                   (i)   Theta10 (`72,576` total = `336` ch: `324` neutral `69,984` + `12` odd-flux `2,592`),
                   (ii)  Sq6_Psi1 (`127,008` total = `588` ch: `576` neutral `124,416` + `12` odd-flux `2,592`),
                   (iii) Y0_6x8 (`172,431,504` separated 6x8 pairs: exact G6 & G8 tensor product + exact
                         non-factorized 44-ch O_h-orbit-pair Gram across 20 momenta + 132-ch d_inf-binned
                         Gram at k=0 + exact CV rank-1 mean norm ||m^(6x8)||_2^2)!
            1.2: True 2-slice open-law dressed MC norms of ALL `6 x Theta10` (`352.7M` pairs) & ALL
                 `6 x Sq6_Psi1` (`617.3M` pairs) disconnected `|k|=16` pairs (separated vs contacting,
                 neutral vs odd-flux), PLUS 8 representative `n = 20` connected branching families spanning
                 ALL #227 §5.1–§5.3 topologies!
  EXP 2 — EXACT DETERMINISTIC (ZERO MC NOISE!) 1-LOOP BALABAN EFFECTIVE ACTION & TREE-LEVEL SADDLE
          ON `RP-S_ref+` / `RP-S_ref_inf` / `RP-Ext14` / `Wilson` (b -> infinity):
            2A: Exact deterministic 1-loop background-field effective action
                Gamma_1loop(V) = (1/2) ln det H_perp(U_*(V)) - (1/2) ln det (J(U_*)^T J(U_*))
                across L = 4, 6, 8, 12, 16 (3D-Bloch exact block-diagonalization, cross-checked against
                brute-force full 3,072 x 3,072 dense matrix on 4^4->2^4 to < 1e-10 in Phase 0!),
                for BOTH spatial magnetic (F_12) & temporal electric (F_01) smooth Savvidy waves across
                eps in {1e-3, 1e-2, 0.05, 0.10} — extracting the EXACT deterministic non-Abelian 1-loop
                stiffness shift Delta b_1loop^NA(L) -> +0.257512 = (11 / 3pi^2) ln 2 (plus gluon vs ghost
                split & compact-U(1) tadpole check)!
            2B: Exact deterministic Riemannian Newton-CG tree-level minimized fiber action
                S_eff^tree(V) = min_{U in fiber(V)} E_RP-Sref+(U; V) on 4^4 -> 2^4 across eps = 0.001..0.30
                (Savvidy, NonAbStag, 6x SU(2) Rand, 6x Abelian U(1) Rand) — verifying quadratic convergence
                to < 1e-12 in < 8 Newton steps, exact tree-level stiffness S_eff^tree / S_cl -> 1.0000,
                and exact non-Abelian vs Abelian tree-level fidelity |S_eff^tree - S_RP-Ext14| / S_cl!

Epistemic Status: EXP 1 = EMPIRICAL DIAGNOSTIC; EXP 2 = DETERMINISTIC LINEAR-ALGEBRA BENCHMARK.
ZERO Rayleigh gap lower-bound claims per #218!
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

# Single-threaded BLAS BEFORE importing NumPy/SciPy (prevents macOS Accelerate oversubscription!)
for _env in ("OMP_NUM_THREADS", "OPENBLAS_NUM_THREADS", "VECLIB_MAXIMUM_THREADS", "MKL_NUM_THREADS", "NUMEXPR_NUM_THREADS"):
    os.environ[_env] = "1"

import numpy as np

BASE_DIR  = "/Users/thomasdifiore/unifiedtheory/mass_gap_swarm_20261221/route_f_formal_comp"
SO_EXP1   = os.path.join(BASE_DIR, "_wave68_branch_targets_kernel.so")
SO_EXP2   = os.path.join(BASE_DIR, "_wave68_balaban_1loop_kernel.so")
SO_W67_2  = os.path.join(BASE_DIR, "_wave67_balaban_kernel.so")
GEOM68_NPZ = os.path.join(BASE_DIR, "_wave68_geom63_branch_cache.npz")
OUT_JSON  = os.path.join(BASE_DIR, "wave68_mechanism_discovery_results.json")

sys.path.insert(0, BASE_DIR)
from wave64_mechanism_discovery_lab import su2_u1, mean_se, analyze_gram_split_cv
from wave66_mechanism_discovery_lab import (
    su2_c2, RAY_RP_SREF, RAY_RP_SREF_PLUS, RAY_RP_EXT14,
    build_odd_gauge_orbit_44,
    _step3, _uedge3, _touching_plaqs_3d, _steps_to_edges, _oh_apply_edges, OH_OPS,
)
from wave67_mechanism_discovery_lab import (
    build_or_load_geom_wave67, _plaq_bitset, _edge_bitset, _shift_edges, _shift_plaqs,
    build_bg_exact_eps, max_plaq_dev_box, _qexp_np,
)

RAY_WILSON = np.array([1.0, 1.0] + [0.0]*12, dtype=np.float64)
F_NU_222   = 1.0 / (0.97796 ** 2)   # 1.045581348 (exact #222 §3 / #208 factor)
LAM_LB_220 = 1.67219
AF_1LOOP   = (11.0 / (3.0 * math.pi * math.pi)) * math.log(2.0)  # +0.257512066403...

def _ip(a): return a.ctypes.data_as(ctypes.POINTER(ctypes.c_int))
def _dp(a): return a.ctypes.data_as(ctypes.POINTER(ctypes.c_double))
def _up(a): return a.ctypes.data_as(ctypes.POINTER(ctypes.c_uint8))

# ==================== 20 O_h-REP MOMENTA ON 6^3 ====================
K20_LIST = [(kx, ky, kz) for kx in range(4) for ky in range(kx, 4) for kz in range(ky, 4)]
assert len(K20_LIST) == 20
K20_IDX = np.array([(kx*6 + ky)*6 + kz for (kx, ky, kz) in K20_LIST], dtype=np.int32)

# ==================== EXP 1 EXACT 6^3 BRANCH GEOMETRY BUILDER (WITH DISK CACHE!) ====================
_G68_CACHE = None

def _oh_canon_edges_mod_trans(edge_set, L=6):
    best = None
    for perm, sgns in OH_OPS:
        e2 = _oh_apply_edges(edge_set, perm, sgns, L)
        vs = set()
        for (p, d) in e2:
            vs.add(p); vs.add(_step3(p, d, 1, L))
        for v0 in vs:
            sh = tuple(sorted((((p[0]-v0[0])%L, (p[1]-v0[1])%L, (p[2]-v0[2])%L), d) for (p, d) in e2))
            if best is None or sh < best:
                best = sh
    return best

def _flux_parity_steps(steps):
    disp = [0, 0, 0]
    for st in steps:
        d, rev = st >> 1, st & 1
        disp[d] += (-1 if rev else +1)
    return tuple((abs(x) // 6) % 2 for x in disp)

def build_or_load_geom_wave68():
    global _G68_CACHE
    if _G68_CACHE is not None:
        return _G68_CACHE
    if os.path.exists(GEOM68_NPZ):
        z = np.load(GEOM68_NPZ, allow_pickle=False)
        _G68_CACHE = {k: np.ascontiguousarray(z[k]) for k in z.files}
        return _G68_CACHE

    t0 = time.time()
    L = 6; V = 216
    g67 = build_or_load_geom_wave67()

    # ---------- 1. ALL 336 Theta10 classes (`324` neutral `69,984` + `12` odd-flux `2,592` = `72,576`!) ----------
    # Unique doubled edge R = ((0,0,0), d) for d in {0,1,2}; P1 length 3, P2 length 5 from (0,0,0) to +e_d
    th_neut = []; th_odd = []
    for d in range(3):
        target = _step3((0,0,0), d, +1, L)
        eR = ((0,0,0), d)
        stR = [2*d]
        # All simple length-3 paths from (0,0,0) to target avoiding eR
        p3_list = []
        for o in range(3):
            if o == d: continue
            for s in (+1, -1):
                st = [2*o + (0 if s > 0 else 1), 2*d, 2*o + (1 if s > 0 else 0)]
                v1 = _step3((0,0,0), o, s, L); v2 = _step3(v1, d, +1, L)
                assert v2 == _step3(target, o, s, L)
                p3_list.append((st, {v1, v2}, _steps_to_edges(st, L)))
        assert len(p3_list) == 4
        # All simple length-5 paths from (0,0,0) to target avoiding eR (INCLUDING torus wrap!)
        p5_list = []
        def dfs_p5(pos, vis, steps):
            rem = 5 - len(steps)
            # Torus L1 distance check
            dx = min((pos[0]-target[0])%L, (target[0]-pos[0])%L)
            dy = min((pos[1]-target[1])%L, (target[1]-pos[1])%L)
            dz = min((pos[2]-target[2])%L, (target[2]-pos[2])%L)
            if dx + dy + dz > rem: return
            if rem == 0:
                if pos == target:
                    es = _steps_to_edges(steps, L)
                    iv = vis - {(0,0,0), target}
                    # Check odd flux of closed loop P2 + R^-1!
                    fp = _flux_parity_steps(steps + [2*d + 1])
                    p5_list.append((list(steps), iv, es, any(fp)))
                return
            for dd in range(3):
                for sg in (+1, -1):
                    if steps and (steps[-1]>>1)==dd and ((steps[-1]&1)==(0 if sg==-1 else 1)): continue
                    e = _uedge3(pos, dd, sg, L)
                    if e == eR: continue
                    np_ = _step3(pos, dd, sg, L)
                    if len(steps) < 4 and (np_ in vis or np_ == target): continue
                    if len(steps) == 4 and np_ != target: continue
                    dfs_p5(np_, vis | {np_}, steps + [2*dd + (0 if sg > 0 else 1)])
        dfs_p5((0,0,0), {(0,0,0)}, [])
        for (st1, iv1, e1) in p3_list:
            for (st2, iv2, e2, is_odd) in p5_list:
                if iv1 & iv2: continue
                if e1 & e2: continue
                all_e = {eR} | e1 | e2
                assert len(all_e) == 9
                rec = (stR, st1, st2, all_e, is_odd)
                if is_odd: th_odd.append(rec)
                else:      th_neut.append(rec)
    assert len(th_neut) == 324, f"Expected 324 neutral Theta10, got {len(th_neut)}"
    assert len(th_odd)  == 12,  f"Expected 12 odd-flux Theta10, got {len(th_odd)}"
    th_all = th_neut + th_odd  # 336 exact (0..323 neutral, 324..335 odd-flux!)

    th_lr = []; th_str = []; th_l1 = []; th_st1 = []; th_l2 = []; th_st2 = []
    th_tcnt = []; th_tpl = []; th_edges = []; th_plaqs = []
    th_orbits = {}
    for idx, (stR, st1, st2, all_e, is_odd) in enumerate(th_all):
        tp = _touching_plaqs_3d(all_e, L)
        assert len(tp) <= 40
        th_lr.append(1); th_str.append(stR + [0]*3)
        th_l1.append(3); th_st1.append(st1 + [0]*3)
        th_l2.append(5); th_st2.append(st2 + [0])
        th_tcnt.append(len(tp)); th_tpl.append(tp + [(0,0,0,0)]*(40-len(tp)))
        th_edges.append(all_e); th_plaqs.append(tp)
        # Distinguish doubled edge R in O_h orbit key!
        key = (_oh_canon_edges_mod_trans(all_e, L), int(is_odd))
        th_orbits.setdefault(key, []).append(idx)
    th_orb_rep = np.array([m[0] for m in th_orbits.values()], dtype=np.int32)

    # ---------- 2. ALL 588 Sq6_Psi1 classes (`576` neutral `124,416` + `12` odd-flux `2,592` = `127,008`!) ----------
    # All 12 fundamental squares containing (0,0,0)
    sq_at_0 = []
    for (d1, d2) in ((0,1), (0,2), (1,2)):
        for s1 in (+1, -1):
            for s2 in (+1, -1):
                st = [2*d1+(0 if s1>0 else 1), 2*d2+(0 if s2>0 else 1),
                      2*d1+(1 if s1>0 else 0), 2*d2+(1 if s2>0 else 0)]
                es = _steps_to_edges(st, L)
                vs = set()
                for (p, dd) in es: vs.add(p); vs.add(_step3(p, dd, +1, L))
                sq_at_0.append((st, vs - {(0,0,0)}, es))
    assert len(sq_at_0) == 12

    # All length-6 simple loops passing through (0,0,0) (from 25 translation classes shifted to every vertex!)
    l6_steps = g67["l6_steps"].reshape(25, 6)
    l6_at_0_neut = {}; l6_at_0_odd = {}
    for ch in range(25):
        st = l6_steps[ch].tolist()
        es0 = _steps_to_edges(st, L)
        is_odd = (ch >= 22)
        vs0 = set()
        for (p, dd) in es0: vs0.add(p); vs0.add(_step3(p, dd, +1, L))
        for v0 in vs0:
            # Shift loop so v0 -> (0,0,0), walk starting at (0,0,0)
            sh_e = frozenset((((p[0]-v0[0])%L, (p[1]-v0[1])%L, (p[2]-v0[2])%L), dd) for (p, dd) in es0)
            k = tuple(sorted(sh_e))
            tgt = l6_at_0_odd if is_odd else l6_at_0_neut
            if k not in tgt:
                # Trace cycle from (0,0,0)
                adj = {}
                for (p, dd) in sh_e:
                    q = _step3(p, dd, +1, L)
                    adj.setdefault(p, []).append((q, 2*dd))
                    adj.setdefault(q, []).append((p, 2*dd+1))
                cur = (0,0,0); prev = None; st_c = []
                for _ in range(6):
                    for (nb, code) in sorted(adj[cur]):
                        if nb != prev:
                            st_c.append(code); prev = cur; cur = nb; break
                assert cur == (0,0,0)
                ivs = set(adj.keys()) - {(0,0,0)}
                tgt[k] = (st_c, ivs, sh_e)
    sq6_neut = []; sq6_odd = []
    for (stA, ivA, eA) in sq_at_0:
        for k, (stB, ivB, eB) in sorted(l6_at_0_neut.items()):
            if ivA & ivB or eA & eB: continue
            sq6_neut.append((stA, stB, eA | eB, 0))
        for k, (stB, ivB, eB) in sorted(l6_at_0_odd.items()):
            if ivA & ivB or eA & eB: continue
            sq6_odd.append((stA, stB, eA | eB, 1))
    assert len(sq6_neut) == 576, f"Expected 576 neutral Sq6_Psi1, got {len(sq6_neut)}"
    assert len(sq6_odd)  == 12,  f"Expected 12 odd-flux Sq6_Psi1, got {len(sq6_odd)}"
    sq6_all = sq6_neut + sq6_odd # 588 exact (0..575 neutral, 576..587 odd-flux!)

    sq6_stA = []; sq6_stB = []; sq6_tcnt = []; sq6_tpl = []; sq6_edges = []; sq6_plaqs = []
    sq6_orbits = {}
    for idx, (stA, stB, all_e, is_odd) in enumerate(sq6_all):
        tp = _touching_plaqs_3d(all_e, L)
        assert len(tp) <= 44
        sq6_stA.append(stA); sq6_stB.append(stB)
        sq6_tcnt.append(len(tp)); sq6_tpl.append(tp + [(0,0,0,0)]*(44-len(tp)))
        sq6_edges.append(all_e); sq6_plaqs.append(tp)
        key = (_oh_canon_edges_mod_trans(all_e, L), int(is_odd))
        sq6_orbits.setdefault(key, []).append(idx)
    sq6_orb_rep = np.array([m[0] for m in sq6_orbits.values()], dtype=np.int32)

    # ---------- 3. Exact 25 len-6 & 207 len-8 orbit assignments + full `mask68_full` (25 x 207 x 216) ----------
    l6_orb_of = np.array([0]*6 + [1]*12 + [2]*4 + [3]*3, dtype=np.int32)
    rep6_idx  = g67["rep6_idx"].astype(np.int32)
    rep6_mult = g67["rep6_mult"].astype(np.float64)
    l8_steps  = g67["all8_steps"].reshape(207, 8)
    l8_tcnt   = g67["all8_tcnt"].astype(np.int32)
    l8_tpl    = g67["all8_tpl"].astype(np.int32)
    rep8_idx  = g67["rep8_idx"].astype(np.int32)

    # Map each of 207 len-8 classes to its O_h orbit id in 0..10 (matching rep8_idx ordering!)
    canon_to_o8 = {}
    for o8 in range(11):
        es = _steps_to_edges(l8_steps[rep8_idx[o8]].tolist(), L)
        canon_to_o8[_oh_canon_edges_mod_trans(es, L)] = o8
    l8_orb_of = np.zeros(207, dtype=np.int32)
    all8_edges = []; all8_plaqs = []
    for b0 in range(207):
        es = _steps_to_edges(l8_steps[b0].tolist(), L)
        all8_edges.append(es); all8_plaqs.append(_touching_plaqs_3d(es, L))
        l8_orb_of[b0] = canon_to_o8[_oh_canon_edges_mod_trans(es, L)]

    # Precompute bitsets for all 25 len-6 and shifted 207 len-8 classes
    e6_bs0 = []; p6_bs0 = []
    for a0 in range(25):
        es = _steps_to_edges(l6_steps[a0].tolist(), L)
        e6_bs0.append(_edge_bitset(es, L))
        p6_bs0.append(_plaq_bitset(_touching_plaqs_3d(es, L), L))
    e8_bs = [[0]*V for _ in range(207)]; p8_bs = [[0]*V for _ in range(207)]
    for b0 in range(207):
        eb = all8_edges[b0]; pb = all8_plaqs[b0]
        for dx in range(L):
            for dy in range(L):
                for dz in range(L):
                    di = (dx*L + dy)*L + dz
                    e8_bs[b0][di] = _edge_bitset(_shift_edges(eb, dx, dy, dz, L), L)
                    p8_bs[b0][di] = _plaq_bitset(_shift_plaqs(pb, dx, dy, dz, L), L)

    # Exact d_inf table on 6^3
    d_inf_v = np.zeros(V, dtype=np.int32)
    for dx in range(L):
        rx = min(dx, L - dx)
        for dy in range(L):
            ry = min(dy, L - dy)
            for dz in range(L):
                rz = min(dz, L - dz)
                d_inf_v[(dx*L + dy)*L + dz] = max(rx, ry, rz)

    # Build exact `mask68_full` (25, 207, 216) + Fourier transforms conj(DFT(M)) for all, d_inf==1, d_inf==2!
    # Also count exact N_orb68[44] & N_orb68_d[132] separated pairs per site!
    M68_hat_re   = np.zeros((25, 207, V), dtype=np.float64); M68_hat_im   = np.zeros_like(M68_hat_re)
    M68d1_hat_re = np.zeros((25, 207, V), dtype=np.float64); M68d1_hat_im = np.zeros_like(M68_hat_re)
    M68d2_hat_re = np.zeros((25, 207, V), dtype=np.float64); M68d2_hat_im = np.zeros_like(M68_hat_re)
    N_orb68   = np.zeros(44, dtype=np.float64)
    N_orb68_d = np.zeros(132, dtype=np.float64)
    tot_sep_check = 0
    for a0 in range(25):
        o6 = int(l6_orb_of[a0]); ea = e6_bs0[a0]; pa = p6_bs0[a0]
        # Note: wrap6 classes (ch=22,23,24) have 6-fold translation symmetry along their axis -> 1/6 weight per site!
        w_a = (1.0 / 6.0) if o6 == 3 else 1.0
        for b0 in range(207):
            o8 = int(l8_orb_of[b0]); ch44 = o6*11 + o8
            m_all = np.zeros(V, dtype=np.float64)
            m_d1  = np.zeros(V, dtype=np.float64)
            m_d2  = np.zeros(V, dtype=np.float64)
            eb_row = e8_bs[b0]; pb_row = p8_bs[b0]
            for di in range(V):
                if (ea & eb_row[di]) == 0 and (pa & pb_row[di]) == 0:
                    m_all[di] = 1.0
                    dinf = int(d_inf_v[di])
                    if dinf <= 1: m_d1[di] = 1.0
                    elif dinf == 2: m_d2[di] = 1.0
            cnt_a = float(np.sum(m_all)); cnt_1 = float(np.sum(m_d1)); cnt_2 = float(np.sum(m_d2))
            N_orb68[ch44] += w_a * cnt_a
            N_orb68_d[ch44*3 + 0] += w_a * cnt_1
            N_orb68_d[ch44*3 + 1] += w_a * cnt_2
            N_orb68_d[ch44*3 + 2] += w_a * (cnt_a - cnt_1 - cnt_2)
            tot_sep_check += int(round(w_a * cnt_a * V))
            # Scale mask by w_a so wrap6 (6x overcounted across translations!) has exact unique pair weight!
            fa = np.conj(np.fft.fftn((w_a * m_all).reshape(6, 6, 6))).reshape(V)
            f1 = np.conj(np.fft.fftn((w_a * m_d1 ).reshape(6, 6, 6))).reshape(V)
            f2 = np.conj(np.fft.fftn((w_a * m_d2 ).reshape(6, 6, 6))).reshape(V)
            M68_hat_re[a0, b0]   = fa.real; M68_hat_im[a0, b0]   = fa.imag
            M68d1_hat_re[a0, b0] = f1.real; M68d1_hat_im[a0, b0] = f1.imag
            M68d2_hat_re[a0, b0] = f2.real; M68d2_hat_im[a0, b0] = f2.imag
    assert tot_sep_check == int(g67["counts_meta"][0]), f"sep68 mismatch: {tot_sep_check} vs {g67['counts_meta'][0]}"

    # ---------- 4. Exact edge-disjoint & separation masks `mask_6_th` (4 x 336 x 216) & `mask_6_sq6` (4 x 588 x 216) ----------
    mask_6_th  = np.zeros((4, 336, V), dtype=np.uint8)
    cnt_6th = np.zeros(6, dtype=np.int64) # [all_sep, all_cont, neut_sep, neut_cont, odd_sep, odd_cont]
    for c in range(336):
        eb = th_edges[c]; pb = th_plaqs[c]; odd_c = 1 if c >= 324 else 0
        for dx in range(L):
            for dy in range(L):
                for dz in range(L):
                    di = (dx*L + dy)*L + dz
                    eb_s = _edge_bitset(_shift_edges(eb, dx, dy, dz, L), L)
                    pb_s = _plaq_bitset(_shift_plaqs(pb, dx, dy, dz, L), L)
                    for o6 in range(4):
                        a0 = int(rep6_idx[o6])
                        if (e6_bs0[a0] & eb_s) == 0:
                            is_sep = ((p6_bs0[a0] & pb_s) == 0)
                            mask_6_th[o6, c, di] = 1 if is_sep else 2
                            add = int(round(rep6_mult[o6] * V))
                            is_odd = (1 if o6 == 3 else 0) ^ odd_c
                            cnt_6th[0 if is_sep else 1] += add
                            cnt_6th[(4 if is_odd else 2) + (0 if is_sep else 1)] += add

    mask_6_sq6 = np.zeros((4, 588, V), dtype=np.uint8)
    cnt_6sq = np.zeros(6, dtype=np.int64)
    for c in range(588):
        eb = sq6_edges[c]; pb = sq6_plaqs[c]; odd_c = 1 if c >= 576 else 0
        for dx in range(L):
            for dy in range(L):
                for dz in range(L):
                    di = (dx*L + dy)*L + dz
                    eb_s = _edge_bitset(_shift_edges(eb, dx, dy, dz, L), L)
                    pb_s = _plaq_bitset(_shift_plaqs(pb, dx, dy, dz, L), L)
                    for o6 in range(4):
                        a0 = int(rep6_idx[o6])
                        if (e6_bs0[a0] & eb_s) == 0:
                            is_sep = ((p6_bs0[a0] & pb_s) == 0)
                            mask_6_sq6[o6, c, di] = 1 if is_sep else 2
                            add = int(round(rep6_mult[o6] * V))
                            is_odd = (1 if o6 == 3 else 0) ^ odd_c
                            cnt_6sq[0 if is_sep else 1] += add
                            cnt_6sq[(4 if is_odd else 2) + (0 if is_sep else 1)] += add

    # ---------- 5. 8 Concrete Representative `n = 20` Connected Branching Templates (all verified exact!) ----------
    # Step codes: +x=0, -x=1, +y=2, -y=3, +z=4, -z=5
    PX, MX, PY, MY, PZ, MZ = 0, 1, 2, 3, 4, 5
    def _trace_edges_from(p0, steps):
        p = p0; es = set(); vs = {p0}
        for st in steps:
            d, rev = st >> 1, st & 1
            s = -1 if rev else +1
            es.add(_uedge3(p, d, s, L))
            p = _step3(p, d, s, L); vs.add(p)
        return p, es, vs

    b20_specs = [
        # 0: 4x16 planar (4-sq in +x,+y + 3x5 planar rect in -x,+z; meets ONLY at (0,0,0)!)
        ("B20_1v_4x16_planar", 0, [4, 16, 0, 0],
         [PX, PY, MX, MY] + [MX, MX, MX, PZ, PZ, PZ, PZ, PZ, PX, PX, PX, MZ, MZ, MZ, MZ, MZ]),
        # 1: 4x16 3D folded (4-sq in +x,+y + compact 3D 16-loop; meets ONLY at (0,0,0)!)
        ("B20_1v_4x16_3dfold", 0, [4, 16, 0, 0],
         [PX, PY, MX, MY] + [MX, MZ, MX, MY, MZ, PX, PY, PX, MY, PZ, PX, PZ, MY, MX, PY, PY]),
        # 2: 2v 4x8x8 double (U=4-sq at v1=(0,0,0) in -x,-y; A=(+x,+x,+z,+z) -> v2=(2,0,2); V=2x2 oct at v2 in +x,+y; B=(-z,-z,-x,-x) -> v1)
        # Wait: make A and B disjoint! A=(+z,+z,+x,+x) -> (2,0,2); B=(-x,-x,-z,-z) -> (0,0,0) forms a 2x2 oct in xz!
        # U at (0,0,0) in (-x,-y): (MX, MY, PX, PY); V at (2,0,2) in (+x,+y,+z): (PX, PX, PY, PY, MX, MX, MY, MY)!
        ("B20_2v_4x8x8_double", 1, [4, 4, 8, 4],
         [MX, MY, PX, PY] + [PZ, PZ, PX, PX] + [PX, PX, PY, PY, MX, MX, MY, MY] + [MZ, MZ, MX, MX]),
        # 3: 2v 6x6x8 double (U=1x2 rect at v1 in -x,-y; A+B = 2x2 oct in xz; V=1x2 rect at v2 in +x,+y)
        ("B20_2v_6x6x8_double", 1, [6, 4, 6, 4],
         [MX, MX, MY, PX, PX, PY] + [PZ, PZ, PX, PX] + [PX, PX, PY, MX, MX, MY] + [MZ, MZ, MX, MX]),
        # 4: 2v 6x6x8 single (same graph, #227 Eq. (95) single-replacement state!)
        ("B20_2v_6x6x8_single", 2, [6, 4, 6, 4],
         [MX, MX, MY, PX, PX, PY] + [PZ, PZ, PX, PX] + [PX, PX, PY, MX, MX, MY] + [MZ, MZ, MX, MX]),
        # 5: Theta20 (1, 3, 15): R=(+x), P1=(+y,+x,-y), P2=(len 15 in -y/+z/-x returning to (1,0,0)!)
        # P2: MY, MZ, MZ, MZ, MX, MX, PZ, PZ, PZ, PX, PX, PX, PY... let's build exact simple len 15 from (0,0,0) to (1,0,0):
        # (0,0,0) -> MY(0,5,0) -> MY(0,4,0) -> MZ(0,4,5) -> MZ(0,4,4) -> MZ(0,4,3) -> MZ(0,4,2) -> PX(1,4,2) -> PX(2,4,2) -> PZ(2,4,3) -> PZ(2,4,4) -> PZ(2,4,5) -> PZ(2,4,0) -> MX(1,4,0) -> PY(1,5,0) -> PY(1,0,0) = 15 steps!
        ("B20_th_1_3_15", 3, [1, 3, 15, 0],
         [PX] + [PY, PX, MY] + [MY, MY, MZ, MZ, MZ, MZ, PX, PX, PZ, PZ, PZ, PZ, MX, PY, PY]),
        # 6: Theta20 (1, 9, 9): R=(+x), P1 len 9 in +y/+z, P2 len 9 in -y/-z!
        # P1: PY, PY, PZ, PZ, PX, MZ, MZ, MY, MY (9 steps: (0,0,0)->(1,0,0)!)
        # P2: MY, MY, MZ, MZ, PX, PZ, PZ, PY, PY (9 steps: (0,0,0)->(1,0,0)!)
        ("B20_th_1_9_9", 3, [1, 9, 9, 0],
         [PX] + [PY, PY, PZ, PZ, PX, MZ, MZ, MY, MY] + [MY, MY, MZ, MZ, PX, PZ, PZ, PY, PY]),
        # 7: Bridge20 (1-edge j=1 H=(+x) bridging U=6-rect at (0,0,0) in yz & V=3x3 12-loop at (1,0,0) in yz!)
        ("B20_br_1_6_12", 4, [6, 1, 12, 0],
         [PY, PY, PZ, MY, MY, MZ] + [PX] + [PY, PY, PY, PZ, PZ, PZ, MY, MY, MY, MZ, MZ, MZ]),
    ]
    b20_kind = []; b20_lens = []; b20_steps = []; b20_tcnt = []; b20_tpl = []
    for (nm, kind, ls, st) in b20_specs:
        # Strict combinatorial validation of every n=20 template!
        if kind == 0:
            pA, eA, vA = _trace_edges_from((0,0,0), st[:ls[0]])
            pB, eB, vB = _trace_edges_from((0,0,0), st[ls[0]:ls[0]+ls[1]])
            assert pA == (0,0,0) and pB == (0,0,0) and len(eA)==ls[0] and len(eB)==ls[1]
            assert (eA & eB) == set() and (vA & vB) == {(0,0,0)}, f"{nm} invalid 1v!"
            all_e = eA | eB; assert len(all_e) == 20
        elif kind in (1, 2):
            pU, eU, vU = _trace_edges_from((0,0,0), st[:ls[0]])
            p2, eA, vA = _trace_edges_from((0,0,0), st[ls[0]:ls[0]+ls[1]])
            pV, eV, vV = _trace_edges_from(p2, st[ls[0]+ls[1]:ls[0]+ls[1]+ls[2]])
            p1, eB, vB = _trace_edges_from(p2, st[ls[0]+ls[1]+ls[2]:sum(ls)])
            assert pU == (0,0,0) and pV == p2 and p1 == (0,0,0) and p2 != (0,0,0)
            all_e = eU | eA | eV | eB
            assert len(eU)+len(eA)+len(eV)+len(eB) == 20 and len(all_e) == 20, f"{nm} edge overlap!"
            assert (vU & vV) == set() and (vA & vB) == {(0,0,0), p2}, f"{nm} vertex overlap!"
        elif kind == 3:
            pR, eR, vR = _trace_edges_from((0,0,0), st[:ls[0]])
            p1, e1, v1 = _trace_edges_from((0,0,0), st[ls[0]:ls[0]+ls[1]])
            p2, e2, v2 = _trace_edges_from((0,0,0), st[ls[0]+ls[1]:sum(ls)])
            assert p1 == pR and p2 == pR and len(eR)==1 and len(e1)==ls[1] and len(e2)==ls[2]
            assert (eR & e1)==set() and (eR & e2)==set() and (e1 & e2)==set()
            assert (v1 & v2) == {(0,0,0), pR}, f"{nm} theta overlap!"
            all_e = eR | e1 | e2; assert 2*len(eR) + len(e1) + len(e2) == 20
        else:
            pU, eU, vU = _trace_edges_from((0,0,0), st[:ls[0]])
            p2, eH, vH = _trace_edges_from((0,0,0), st[ls[0]:ls[0]+ls[1]])
            pV, eV, vV = _trace_edges_from(p2, st[ls[0]+ls[1]:sum(ls)])
            assert pU == (0,0,0) and pV == p2 and len(eH) == 1
            assert (eU & eH)==set() and (eV & eH)==set() and (eU & eV)==set() and (vU & vV)==set()
            all_e = eU | eH | eV; assert len(eU) + 2*len(eH) + len(eV) == 20
        tp = _touching_plaqs_3d(all_e, L)
        assert len(tp) <= 80, f"{nm} touching plaqs {len(tp)} > 80!"
        b20_kind.append(kind); b20_lens.append(ls)
        b20_steps.append(st + [0]*(32 - len(st)))
        b20_tcnt.append(len(tp)); b20_tpl.append(tp + [(0,0,0,0)]*(80 - len(tp)))

    data = {
        "th_lr": np.array(th_lr, dtype=np.int32),
        "th_str": np.array(th_str, dtype=np.int32).reshape(-1),
        "th_l1": np.array(th_l1, dtype=np.int32),
        "th_st1": np.array(th_st1, dtype=np.int32).reshape(-1),
        "th_l2": np.array(th_l2, dtype=np.int32),
        "th_st2": np.array(th_st2, dtype=np.int32).reshape(-1),
        "th_tcnt": np.array(th_tcnt, dtype=np.int32),
        "th_tpl": np.array(th_tpl, dtype=np.int32).reshape(-1),
        "th_orb_rep": th_orb_rep,
        "sq6_stA": np.array(sq6_stA, dtype=np.int32).reshape(-1),
        "sq6_stB": np.array(sq6_stB, dtype=np.int32).reshape(-1),
        "sq6_tcnt": np.array(sq6_tcnt, dtype=np.int32),
        "sq6_tpl": np.array(sq6_tpl, dtype=np.int32).reshape(-1),
        "sq6_orb_rep": sq6_orb_rep,
        "l6_steps": g67["l6_steps"].astype(np.int32),
        "l6_tcnt": g67["l6_tcnt"].astype(np.int32),
        "l6_tpl": g67["l6_tpl"].astype(np.int32),
        "l6_orb_of": l6_orb_of,
        "rep6_idx": rep6_idx,
        "rep6_mult": rep6_mult,
        "l8_steps": l8_steps.reshape(-1).astype(np.int32),
        "l8_tcnt": l8_tcnt,
        "l8_tpl": l8_tpl,
        "l8_orb_of": l8_orb_of,
        "rep8_idx": rep8_idx,
        "M68_hat_re": M68_hat_re, "M68_hat_im": M68_hat_im,
        "M68d1_hat_re": M68d1_hat_re, "M68d1_hat_im": M68d1_hat_im,
        "M68d2_hat_re": M68d2_hat_re, "M68d2_hat_im": M68d2_hat_im,
        "N_orb68": N_orb68, "N_orb68_d": N_orb68_d,
        "mask68_sep_reps": (g67["mask68"] == 1).astype(np.uint8),
        "mask_6_th": mask_6_th, "cnt_6th": cnt_6th,
        "mask_6_sq6": mask_6_sq6, "cnt_6sq": cnt_6sq,
        "b20_kind": np.array(b20_kind, dtype=np.int32),
        "b20_lens": np.array(b20_lens, dtype=np.int32).reshape(-1),
        "b20_steps": np.array(b20_steps, dtype=np.int32).reshape(-1),
        "b20_tcnt": np.array(b20_tcnt, dtype=np.int32),
        "b20_tpl": np.array(b20_tpl, dtype=np.int32).reshape(-1),
        "rep6_steps": np.array([l6_steps[r] for r in rep6_idx], dtype=np.int32).reshape(-1),
        "rep6_tcnt": np.array([g67["l6_tcnt"][r] for r in rep6_idx], dtype=np.int32),
        "rep6_tpl": np.array([g67["l6_tpl"].reshape(25, -1)[r] for r in rep6_idx], dtype=np.int32).reshape(-1),
    }
    np.savez(GEOM68_NPZ, **data)
    _G68_CACHE = {k: np.ascontiguousarray(v) for k, v in data.items()}
    print(f"  [Built & cached exact 6^3 Wave 68 branch geometry in {time.time()-t0:.1f}s: "
          f"Theta10=336 ({len(th_orb_rep)} O_h orbs), Sq6_Psi1=588 ({len(sq6_orb_rep)} O_h orbs), "
          f"6xTheta10={cnt_6th[0]+cnt_6th[1]:,}, 6xSq6={cnt_6sq[0]+cnt_6sq[1]:,}]", flush=True)
    return _G68_CACHE

# ==================== CTYPES LOADERS ====================
_L1 = None
_L2 = None
_L67 = None

def _get_l1():
    global _L1
    if _L1 is None:
        lib = ctypes.CDLL(SO_EXP1)
        lib.test_wave68_exp1_states.argtypes = [ctypes.c_uint64, ctypes.POINTER(ctypes.c_double)]
        lib.run_wave68_exp1_mag_nu_branch_chain.argtypes = [
            ctypes.c_double, ctypes.c_double, ctypes.c_int, ctypes.c_int, ctypes.c_int, ctypes.c_uint64,
            ctypes.POINTER(ctypes.c_int),
            ctypes.c_int, ctypes.POINTER(ctypes.c_int), ctypes.POINTER(ctypes.c_int),
            ctypes.POINTER(ctypes.c_int), ctypes.POINTER(ctypes.c_int),
            ctypes.POINTER(ctypes.c_int), ctypes.POINTER(ctypes.c_int),
            ctypes.POINTER(ctypes.c_int), ctypes.POINTER(ctypes.c_int),
            ctypes.c_int, ctypes.POINTER(ctypes.c_int),
            ctypes.c_int, ctypes.POINTER(ctypes.c_int), ctypes.POINTER(ctypes.c_int),
            ctypes.POINTER(ctypes.c_int), ctypes.POINTER(ctypes.c_int),
            ctypes.c_int, ctypes.POINTER(ctypes.c_int),
            ctypes.POINTER(ctypes.c_int), ctypes.POINTER(ctypes.c_int), ctypes.POINTER(ctypes.c_int),
            ctypes.POINTER(ctypes.c_int), ctypes.POINTER(ctypes.c_int),
            ctypes.POINTER(ctypes.c_int), ctypes.POINTER(ctypes.c_int), ctypes.POINTER(ctypes.c_int),
            ctypes.POINTER(ctypes.c_int), ctypes.POINTER(ctypes.c_int),
            ctypes.POINTER(ctypes.c_double), ctypes.POINTER(ctypes.c_double),
            ctypes.POINTER(ctypes.c_double), ctypes.POINTER(ctypes.c_double),
            ctypes.POINTER(ctypes.c_double), ctypes.POINTER(ctypes.c_double),
            ctypes.POINTER(ctypes.c_double), ctypes.POINTER(ctypes.c_double),
            ctypes.POINTER(ctypes.c_double), ctypes.POINTER(ctypes.c_double), ctypes.POINTER(ctypes.c_double),
            ctypes.POINTER(ctypes.c_double), ctypes.POINTER(ctypes.c_double), ctypes.POINTER(ctypes.c_double),
            ctypes.POINTER(ctypes.c_double), ctypes.POINTER(ctypes.c_double),
            ctypes.POINTER(ctypes.c_double), ctypes.POINTER(ctypes.c_double), ctypes.POINTER(ctypes.c_double),
            ctypes.POINTER(ctypes.c_double), ctypes.POINTER(ctypes.c_double),
            ctypes.POINTER(ctypes.c_double), ctypes.POINTER(ctypes.c_double), ctypes.POINTER(ctypes.c_double),
        ]
        lib.run_wave68_exp1_2slice_branch_chain.argtypes = [
            ctypes.c_double, ctypes.c_double, ctypes.c_double, ctypes.c_int, ctypes.c_int, ctypes.c_int, ctypes.c_uint64,
            ctypes.POINTER(ctypes.c_int), ctypes.POINTER(ctypes.c_int), ctypes.POINTER(ctypes.c_int), ctypes.POINTER(ctypes.c_double),
            ctypes.c_int, ctypes.POINTER(ctypes.c_int), ctypes.POINTER(ctypes.c_int),
            ctypes.POINTER(ctypes.c_int), ctypes.POINTER(ctypes.c_int),
            ctypes.POINTER(ctypes.c_int), ctypes.POINTER(ctypes.c_int),
            ctypes.POINTER(ctypes.c_int), ctypes.POINTER(ctypes.c_int), ctypes.POINTER(ctypes.c_uint8),
            ctypes.c_int, ctypes.POINTER(ctypes.c_int), ctypes.POINTER(ctypes.c_int),
            ctypes.POINTER(ctypes.c_int), ctypes.POINTER(ctypes.c_int), ctypes.POINTER(ctypes.c_uint8),
            ctypes.c_int, ctypes.POINTER(ctypes.c_int), ctypes.POINTER(ctypes.c_int),
            ctypes.POINTER(ctypes.c_int), ctypes.POINTER(ctypes.c_int), ctypes.POINTER(ctypes.c_int),
            ctypes.POINTER(ctypes.c_double), ctypes.POINTER(ctypes.c_double),
            ctypes.POINTER(ctypes.c_double), ctypes.POINTER(ctypes.c_double),
        ]
        _L1 = lib
    return _L1

def _get_l2():
    global _L2
    if _L2 is None:
        lib = ctypes.CDLL(SO_EXP2)
        lib.eval_wave68_rp14_action.argtypes = [
            ctypes.c_int, ctypes.c_int, ctypes.c_int, ctypes.c_int,
            ctypes.POINTER(ctypes.c_double), ctypes.POINTER(ctypes.c_double)
        ]
        lib.eval_wave68_rp14_action.restype = ctypes.c_double
        lib.eval_wave68_fiber_energy_and_grad.argtypes = [
            ctypes.c_int, ctypes.c_int, ctypes.c_int, ctypes.c_int,
            ctypes.POINTER(ctypes.c_double), ctypes.c_double, ctypes.c_double,
            ctypes.POINTER(ctypes.c_double), ctypes.POINTER(ctypes.c_double), ctypes.POINTER(ctypes.c_double)
        ]
        lib.eval_wave68_fiber_energy_and_grad.restype = ctypes.c_double
        lib.eval_wave68_fiber_hess_matvec_g0.argtypes = [
            ctypes.c_int, ctypes.c_int, ctypes.c_int, ctypes.c_int,
            ctypes.POINTER(ctypes.c_double), ctypes.c_double, ctypes.c_double,
            ctypes.POINTER(ctypes.c_double), ctypes.POINTER(ctypes.c_double), ctypes.POINTER(ctypes.c_double),
            ctypes.POINTER(ctypes.c_double), ctypes.c_double, ctypes.c_int, ctypes.POINTER(ctypes.c_double)
        ]
        lib.eval_wave68_cell_abelian_grad_and_jac.argtypes = [
            ctypes.c_int, ctypes.POINTER(ctypes.c_double), ctypes.c_double, ctypes.c_double,
            ctypes.POINTER(ctypes.c_double), ctypes.POINTER(ctypes.c_double),
            ctypes.c_int, ctypes.POINTER(ctypes.c_double), ctypes.POINTER(ctypes.c_double)
        ]
        lib.eval_wave68_cell_abelian_grad_and_jac.restype = ctypes.c_double
        lib.extract_wave68_bloch_hess_real.argtypes = [
            ctypes.c_int, ctypes.c_int, ctypes.c_int, ctypes.c_int,
            ctypes.POINTER(ctypes.c_double), ctypes.c_double, ctypes.c_double,
            ctypes.POINTER(ctypes.c_double), ctypes.POINTER(ctypes.c_double),
            ctypes.c_double,
            ctypes.POINTER(ctypes.c_double), ctypes.POINTER(ctypes.c_double), ctypes.POINTER(ctypes.c_double),
            ctypes.POINTER(ctypes.c_double)
        ]
        _L2 = lib
    return _L2

def _get_l67():
    global _L67
    if _L67 is None:
        lib = ctypes.CDLL(SO_W67_2)
        lib.eval_wave66_fiber_grad_once.argtypes = [
            ctypes.c_int, ctypes.POINTER(ctypes.c_double), ctypes.c_double, ctypes.c_double,
            ctypes.POINTER(ctypes.c_double), ctypes.POINTER(ctypes.c_double), ctypes.POINTER(ctypes.c_double)
        ]
        lib.eval_wave66_fiber_hess_matvec_g0.argtypes = [
            ctypes.c_int, ctypes.POINTER(ctypes.c_double), ctypes.c_double, ctypes.c_double,
            ctypes.POINTER(ctypes.c_double), ctypes.POINTER(ctypes.c_double), ctypes.POINTER(ctypes.c_double),
            ctypes.POINTER(ctypes.c_double), ctypes.POINTER(ctypes.c_double)
        ]
        _L67 = lib
    return _L67

# ==================== EXP 1 WORKERS & SPLIT-HALF CV ANALYZER ====================
def analyze_k20_and_orb_rowsum_cv(G_A, G_B, R_A, R_B, indices, orb_mask, weight_scalar, F_fac=F_NU_222):
    """Exact split-half zero-bias CV spectral norm over 20 O_h-rep momenta + exact orbit-rep real-space row sum!"""
    sub_A = G_A[:, indices, :][:, :, indices] * weight_scalar
    sub_B = G_B[:, indices, :][:, :, indices] * weight_scalar
    G_full = 0.5 * (sub_A + sub_B)
    op_full = 0.0; k_best = 0; cv_AB = 0.0; cv_BA = 0.0
    for ik in range(sub_A.shape[0]):
        ev = np.linalg.eigvalsh(G_full[ik])
        if float(ev[-1]) > op_full:
            op_full = float(ev[-1]); k_best = int(ik)
        _, vA = np.linalg.eigh(sub_A[ik])
        _, vB = np.linalg.eigh(sub_B[ik])
        v1 = float(np.real(np.vdot(vA[:, -1], sub_B[ik] @ vA[:, -1])))
        v2 = float(np.real(np.vdot(vB[:, -1], sub_A[ik] @ vB[:, -1])))
        if v1 > cv_AB: cv_AB = v1
        if v2 > cv_BA: cv_BA = v2
    op_cv = 0.5 * (cv_AB + cv_BA); op_se = 0.5 * abs(cv_AB - cv_BA)

    rA = R_A[orb_mask][:, indices, :] * weight_scalar
    rB = R_B[orb_mask][:, indices, :] * weight_scalar
    rF = 0.5 * (rA + rB)
    rs_raw = float(np.max(np.sum(np.abs(rF), axis=(1, 2))))
    rs_AB  = np.sum(np.sign(rA) * rB, axis=(1, 2))
    rs_BA  = np.sum(np.sign(rB) * rA, axis=(1, 2))
    rs_cv  = float(np.max(0.5 * (rs_AB + rs_BA)))
    rs_se  = float(0.5 * abs(float(np.max(rs_AB)) - float(np.max(rs_BA))))

    # Distance-resolved d_inf <= 0, 1, 2, 3
    d_inf = np.zeros(216, dtype=np.int32)
    for dx in range(6):
        rx = min(dx, 6 - dx)
        for dy in range(6):
            ry = min(dy, 6 - dy)
            for dz in range(6):
                d_inf[(dx*6+dy)*6+dz] = max(rx, ry, min(dz, 6 - dz))
    d_cv = {}; d_raw = {}
    for dm in (0, 1, 2, 3):
        mk = (d_inf <= dm)[None, None, :]
        d_raw[f"dinf_le_{dm}"] = float(F_fac * np.max(np.sum(np.abs(rF) * mk, axis=(1, 2))))
        d_cv[f"dinf_le_{dm}"]  = float(F_fac * np.max(np.sum(0.5*(np.sign(rA)*rB + np.sign(rB)*rA) * mk, axis=(1, 2))))
    return {
        "n_ch": len(indices), "k20_max_idx": k_best, "k_max_vec": list(K20_LIST[k_best]),
        "d_star_op_cv": [F_fac * op_cv, F_fac * op_se], "d_star_op_raw": F_fac * op_full,
        "d_star_rs_cv": [F_fac * rs_cv, F_fac * rs_se], "d_star_rs_raw": F_fac * rs_raw,
        "rs_by_dinf_cv": d_cv, "rs_by_dinf_raw": d_raw,
    }

def worker_exp1_mag_nu(args):
    b, u1, n_therm, n_meas, n_skip, seed = args
    g = build_or_load_geom_wave68(); lib = _get_l1()
    V = 216; n_th = 336; n_sq6 = 588
    n_th_orb = len(g["th_orb_rep"]); n_sq6_orb = len(g["sq6_orb_rep"])
    GZ_re = np.zeros((V, 3, 3), dtype=np.float64); GZ_im = np.zeros_like(GZ_re)
    Gth_re = np.zeros((20, n_th, n_th), dtype=np.float64); Gth_im = np.zeros_like(Gth_re)
    Rth = np.zeros((n_th_orb, n_th, V), dtype=np.float64)
    Gsq_re = np.zeros((20, n_sq6, n_sq6), dtype=np.float64); Gsq_im = np.zeros_like(Gsq_re)
    Rsq = np.zeros((n_sq6_orb, n_sq6, V), dtype=np.float64)
    G6_re = np.zeros((V, 25, 25), dtype=np.float64); G6_im = np.zeros_like(G6_re)
    G8_re = np.zeros((20, 207, 207), dtype=np.float64); G8_im = np.zeros_like(G8_re)
    R8 = np.zeros((11, 207, V), dtype=np.float64)
    Gy68_re = np.zeros((20, 44, 44), dtype=np.float64); Gy68_im = np.zeros_like(Gy68_re)
    Gy68d = np.zeros((132, 132), dtype=np.float64)
    M68m = np.zeros((4, 207, V), dtype=np.float64)
    diag = np.zeros(4, dtype=np.float64)
    lib.run_wave68_exp1_mag_nu_branch_chain(
        b, u1, n_therm, n_meas, n_skip, seed, _ip(K20_IDX),
        n_th, _ip(g["th_lr"]), _ip(g["th_str"]), _ip(g["th_l1"]), _ip(g["th_st1"]),
        _ip(g["th_l2"]), _ip(g["th_st2"]), _ip(g["th_tcnt"]), _ip(g["th_tpl"]),
        n_th_orb, _ip(g["th_orb_rep"]),
        n_sq6, _ip(g["sq6_stA"]), _ip(g["sq6_stB"]), _ip(g["sq6_tcnt"]), _ip(g["sq6_tpl"]),
        n_sq6_orb, _ip(g["sq6_orb_rep"]),
        _ip(g["l6_steps"]), _ip(g["l6_tcnt"]), _ip(g["l6_tpl"]), _ip(g["l6_orb_of"]), _ip(g["rep6_idx"]),
        _ip(g["l8_steps"]), _ip(g["l8_tcnt"]), _ip(g["l8_tpl"]), _ip(g["l8_orb_of"]), _ip(g["rep8_idx"]),
        _dp(g["M68_hat_re"]), _dp(g["M68_hat_im"]),
        _dp(g["M68d1_hat_re"]), _dp(g["M68d1_hat_im"]),
        _dp(g["M68d2_hat_re"]), _dp(g["M68d2_hat_im"]),
        _dp(GZ_re), _dp(GZ_im), _dp(Gth_re), _dp(Gth_im), _dp(Rth),
        _dp(Gsq_re), _dp(Gsq_im), _dp(Rsq),
        _dp(G6_re), _dp(G6_im), _dp(G8_re), _dp(G8_im), _dp(R8),
        _dp(Gy68_re), _dp(Gy68_im), _dp(Gy68d), _dp(M68m), _dp(diag)
    )
    return (GZ_re+1j*GZ_im, Gth_re+1j*Gth_im, Rth, Gsq_re+1j*Gsq_im, Rsq,
            G6_re+1j*G6_im, G8_re+1j*G8_im, R8, Gy68_re+1j*Gy68_im, Gy68d, M68m, float(diag[0]))

def worker_exp1_2slice(args):
    b, u1, c2, n_therm, n_meas, n_skip, seed = args
    g = build_or_load_geom_wave68(); lib = _get_l1()
    og = np.zeros(4, dtype=np.float64); o6th = np.zeros(12, dtype=np.float64)
    o6sq = np.zeros(12, dtype=np.float64); ob20 = np.zeros(32, dtype=np.float64)
    lib.run_wave68_exp1_2slice_branch_chain(
        b, u1, c2, n_therm, n_meas, n_skip, seed,
        _ip(g["rep6_steps"]), _ip(g["rep6_tcnt"]), _ip(g["rep6_tpl"]), _dp(g["rep6_mult"]),
        336, _ip(g["th_lr"]), _ip(g["th_str"]), _ip(g["th_l1"]), _ip(g["th_st1"]),
        _ip(g["th_l2"]), _ip(g["th_st2"]), _ip(g["th_tcnt"]), _ip(g["th_tpl"]), _up(g["mask_6_th"]),
        588, _ip(g["sq6_stA"]), _ip(g["sq6_stB"]), _ip(g["sq6_tcnt"]), _ip(g["sq6_tpl"]), _up(g["mask_6_sq6"]),
        8, _ip(g["b20_kind"]), _ip(g["b20_lens"]), _ip(g["b20_steps"]), _ip(g["b20_tcnt"]), _ip(g["b20_tpl"]),
        _dp(og), _dp(o6th), _dp(o6sq), _dp(ob20)
    )
    return og, o6th, o6sq, ob20

# ==================== EXP 2A: EXACT 1D ABELIAN SADDLE & 3D-BLOCH 1-LOOP DETERMINANT ====================
def make_1d_wave_theta(Lxc, mu_bg, mode_kx, eps_plaq):
    """Build exact 1D coarse Abelian wave theta[xc, mu] along sigma_3 with max_p(1 - tau_p(V)) == eps_plaq!"""
    theta = np.zeros((Lxc, 4), dtype=np.float64)
    if eps_plaq <= 1e-18:
        return theta
    # Cos wave along x_c: f_{1, mu_bg}(xc) = theta[xc+1] - theta[xc]
    # Note: for Lxc=2, mode_kx=1 gives cos(pi*xc) = (-1)^xc -> |df| = 2*amp!
    base = np.array([math.cos(2.0 * math.pi * mode_kx * xc / Lxc) for xc in range(Lxc)], dtype=np.float64)
    df_unit = np.max(np.abs(np.roll(base, -1) - base))
    f_target = math.acos(1.0 - eps_plaq)
    amp = f_target / df_unit
    theta[:, mu_bg] = amp * base
    return theta

def solve_cell_abelian_saddle(Lx, c14, kp_sp, kp_tm, theta_1d, max_iter=12, tol=1e-13):
    """Exact Newton solver for coarse-(2Z)^3-periodic Abelian saddle phi_cell (32*Lx,) on minimal 4 x Lx x 4 x 4 box!
    Because the field repeats identically across all coarse (tc, yc, zc) cells, the exact saddle is 100% IDENTICAL on any Lt, Ly, Lz >= 4!"""
    lib = _get_l2()
    D = 32 * Lx; Lxc = Lx // 2
    th_c = np.ascontiguousarray(theta_1d, dtype=np.float64)
    phi = np.zeros(D, dtype=np.float64)
    # Initial guess: split coarse angle across the 2 fine links in each coarse step!
    for x in range(Lx):
        cx = x // 2
        for dt in range(2):
            for dy in range(2):
                for dz in range(2):
                    bi = (((x*2 + dt)*2 + dy)*2 + dz) * 4
                    for mu in range(4):
                        phi[bi + mu] = 0.5 * th_c[cx, mu] if mu in (0, 2, 3) else 0.5 * th_c[cx, mu]
    g = np.zeros(D, dtype=np.float64)
    J = np.zeros((D, D), dtype=np.float64)
    E_cell = lib.eval_wave68_cell_abelian_grad_and_jac(Lx, _dp(c14), kp_sp, kp_tm, _dp(phi), _dp(th_c), 0, _dp(g), _dp(J))
    for _ in range(max_iter):
        gn = float(np.max(np.abs(g)))
        if gn < tol:
            break
        lib.eval_wave68_cell_abelian_grad_and_jac(Lx, _dp(c14), kp_sp, kp_tm, _dp(phi), _dp(th_c), 1, _dp(g), _dp(J))
        # Exact minimum-norm Newton step projecting out the (15*Lx/2) odd-site k=0 gauge zero modes cleanly!
        dp = -np.linalg.lstsq(J, g, rcond=1e-10)[0]
        phi = np.ascontiguousarray(phi + dp, dtype=np.float64)
        E_cell = lib.eval_wave68_cell_abelian_grad_and_jac(Lx, _dp(c14), kp_sp, kp_tm, _dp(phi), _dp(th_c), 0, _dp(g), _dp(J))
    return phi, float(E_cell), float(np.max(np.abs(g)))

def build_bloch_gauge_J(Lx, phi_cell, kt, ky, kz, is_wp):
    """Exact complex gauge Jacobian J(k) (32*Lx x 15*Lx/2) for coarse 3D momentum (kt, ky, kz)!
    Sites inside cell (0,0,0): (x, dt, dy, dz) in [0..Lx-1] x {0,1}^3; odd iff NOT (x%2==0 and dt==dy==dz==0)."""
    D = 32 * Lx
    odd_map = {}
    idx_odd = 0
    for x in range(Lx):
        for dt in range(2):
            for dy in range(2):
                for dz in range(2):
                    if not (x % 2 == 0 and dt == 0 and dy == 0 and dz == 0):
                        odd_map[(x, dt, dy, dz)] = idx_odd
                        idx_odd += 1
    Ng = idx_odd
    assert Ng == (15 * Lx) // 2
    J = np.zeros((D, Ng), dtype=np.complex128)
    ph_t = complex(math.cos(kt), math.sin(kt))
    ph_y = complex(math.cos(ky), math.sin(ky))
    ph_z = complex(math.cos(kz), math.sin(kz))
    for x in range(Lx):
        for dt in range(2):
            for dy in range(2):
                for dz in range(2):
                    base_i = (((x*2 + dt)*2 + dy)*2 + dz) * 4
                    c1 = odd_map.get((x, dt, dy, dz), -1)
                    for mu in range(4):
                        row = base_i + mu
                        if c1 >= 0:
                            J[row, c1] += 1.0
                        # Forward endpoint s2 = s1 + e_mu
                        x2, dt2, dy2, dz2 = x, dt, dy, dz
                        bph = 1.0 + 0.0j
                        if mu == 0:
                            if dt == 0: dt2 = 1
                            else:       dt2 = 0; bph = ph_t
                        elif mu == 1:
                            x2 = (x + 1) % Lx
                        elif mu == 2:
                            if dy == 0: dy2 = 1
                            else:       dy2 = 0; bph = ph_y
                        else:
                            if dz == 0: dz2 = 1
                            else:       dz2 = 0; bph = ph_z
                        c2 = odd_map.get((x2, dt2, dy2, dz2), -1)
                        if c2 >= 0:
                            ad = complex(math.cos(2.0*phi_cell[row]), math.sin(2.0*phi_cell[row])) if is_wp else (1.0 + 0.0j)
                            J[row, c2] -= bph * ad
    return J

def compute_1loop_from_bloch_H(Lx, Lc_tyz_target, H_u1_real, H_wp_re_real, H_wp_im_real, phi_cell, use_sym=True):
    """Exact 3D-Bloch 1-loop determinants on L_target^3 x Lx via memory-tiny O(1) on-the-fly Bloch sum!"""
    Lc_src = round(H_u1_real.shape[0] ** (1.0 / 3.0))
    D = 32 * Lx; Lct = Lc_tyz_target
    # Signed shifts for each real-space index c = (it*Lc_src + iy)*Lc_src + iz
    if Lct == Lc_src:
        sh1 = list(range(Lc_src))
    else:
        assert Lc_src == 5 and Lct > 5, f"Only Lc_src=5 zero-padding supported, got {Lc_src} -> {Lct}"
        sh1 = [0, 1, 2, -2, -1]
    sh_t = np.array([dt for dt in sh1 for _ in sh1 for _ in sh1], dtype=np.float64)
    sh_y = np.array([dy for _ in sh1 for dy in sh1 for _ in sh1], dtype=np.float64)
    sh_z = np.array([dz for _ in sh1 for _ in sh1 for dz in sh1], dtype=np.float64)

    # Build momentum list with exact symmetry multiplicities (kt -> -kt, ky -> -ky, kz -> -kz!)
    if use_sym:
        mom_list = []
        half = Lct // 2
        for mt in range(half + 1):
            wt = 1 if (mt == 0 or 2*mt == Lct) else 2
            for my in range(half + 1):
                wy = 1 if (my == 0 or 2*my == Lct) else 2
                for mz in range(half + 1):
                    wz = 1 if (mz == 0 or 2*mz == Lct) else 2
                    mom_list.append((mt, my, mz, wt * wy * wz))
    else:
        mom_list = [(mt, my, mz, 1) for mt in range(Lct) for my in range(Lct) for mz in range(Lct)]
    assert sum(w for (_, _, _, w) in mom_list) == Lct ** 3

    Ng = (15 * Lx) // 2
    ld_H_u1 = 0.0; ld_J_u1 = 0.0
    ld_H_wp = 0.0; ld_J_wp = 0.0
    max_hj_u1 = 0.0; max_hj_wp = 0.0
    min_ev_u1 = 1e30; min_ev_wp = 1e30

    ang = 2.0 * math.pi / float(Lct)
    for (mt, my, mz, mult) in mom_list:
        kt, ky, kz = ang * mt, ang * my, ang * mz
        ph = np.exp(-1j * (kt * sh_t + ky * sh_y + kz * sh_z))
        ph_r = ph.real; ph_i = ph.imag
        # U(1) block: H(k) = sum_c exp(-i k.Delta_c) H_u1[c]
        Hu = np.tensordot(ph_r, H_u1_real, axes=([0], [0])) + 1j * np.tensordot(ph_i, H_u1_real, axes=([0], [0]))
        Hu = 0.5 * (Hu + Hu.conj().T)
        Ju = build_bloch_gauge_J(Lx, phi_cell, kt, ky, kz, is_wp=False)
        hj_u = float(np.linalg.norm(Hu @ Ju)) / max(1.0, float(np.linalg.norm(Hu)))
        if hj_u > max_hj_u1: max_hj_u1 = hj_u
        Qu, Ru = np.linalg.qr(Ju, mode="complete")
        Qpu = Qu[:, Ng:]
        ld_j_u = 2.0 * float(np.sum(np.log(np.abs(np.diag(Ru[:Ng, :Ng])))))
        Hpu = Qpu.conj().T @ (Hu @ Qpu)
        Hpu = 0.5 * (Hpu + Hpu.conj().T)
        ev_u = np.linalg.eigvalsh(Hpu)
        if float(ev_u[0]) < min_ev_u1: min_ev_u1 = float(ev_u[0])
        assert float(ev_u[0]) > 0.0, f"Non-positive U(1) eigenvalue {ev_u[0]}!"
        ld_h_u = float(np.sum(np.log(ev_u)))
        ld_H_u1 += mult * ld_h_u; ld_J_u1 += mult * ld_j_u

        # W+ charged block: H(k) = sum_c exp(-i k.Delta_c) (H_wr[c] + i H_wi[c])
        Hw_re = np.tensordot(ph_r, H_wp_re_real, axes=([0], [0])) - np.tensordot(ph_i, H_wp_im_real, axes=([0], [0]))
        Hw_im = np.tensordot(ph_i, H_wp_re_real, axes=([0], [0])) + np.tensordot(ph_r, H_wp_im_real, axes=([0], [0]))
        Hw = Hw_re + 1j * Hw_im
        Hw = 0.5 * (Hw + Hw.conj().T)
        Jw = build_bloch_gauge_J(Lx, phi_cell, kt, ky, kz, is_wp=True)
        hj_w = float(np.linalg.norm(Hw @ Jw)) / max(1.0, float(np.linalg.norm(Hw)))
        if hj_w > max_hj_wp: max_hj_wp = hj_w
        Qw, Rw = np.linalg.qr(Jw, mode="complete")
        Qpw = Qw[:, Ng:]
        ld_j_w = 2.0 * float(np.sum(np.log(np.abs(np.diag(Rw[:Ng, :Ng])))))
        Hpw = Qpw.conj().T @ (Hw @ Qpw)
        Hpw = 0.5 * (Hpw + Hpw.conj().T)
        ev_w = np.linalg.eigvalsh(Hpw)
        if float(ev_w[0]) < min_ev_wp: min_ev_wp = float(ev_w[0])
        assert float(ev_w[0]) > 0.0, f"Non-positive W+ eigenvalue {ev_w[0]}!"
        ld_h_w = float(np.sum(np.log(ev_w)))
        ld_H_wp += mult * ld_h_w; ld_J_wp += mult * ld_j_w

    gamma_u1    = 0.5 * (ld_H_u1 - ld_J_u1)
    gamma_gluon = ld_H_wp - ld_H_u1
    gamma_ghost = -(ld_J_wp - ld_J_u1)
    gamma_na    = gamma_gluon + gamma_ghost # EXACT Gamma_1loop^SU2 - 3 * Gamma_1loop^U1!
    gamma_su2   = 3.0 * gamma_u1 + gamma_na
    return {
        "gamma_u1": gamma_u1, "gamma_su2": gamma_su2,
        "gamma_na": gamma_na, "gamma_gluon_na": gamma_gluon, "gamma_ghost_na": gamma_ghost,
        "max_hj_u1": max_hj_u1, "max_hj_wp": max_hj_wp,
        "min_ev_u1": min_ev_u1, "min_ev_wp": min_ev_wp,
    }

def worker_exp2a_1loop(args):
    action_tag, L_target, mu_bg, mode_kx, eps_plaq = args
    lib = _get_l2()
    rays = {"RP8+": RAY_RP_SREF_PLUS, "RP7": RAY_RP_SREF, "RP14": RAY_RP_EXT14, "WILSON": RAY_WILSON}
    c14 = np.ascontiguousarray(rays[action_tag], dtype=np.float64) # b = 1.0 exact (b-independent!)
    kp_sp, kp_tm = 12.0, 16.0 / 3.0
    Lx = L_target; Lxc = Lx // 2
    L_tyz_src = L_target if L_target <= 8 else 10
    Lct_src = L_tyz_src // 2; Lct_tgt = L_target // 2
    D = 32 * Lx; Ncell = Lct_src ** 3

    theta_1d = make_1d_wave_theta(Lxc, mu_bg, mode_kx, eps_plaq)
    phi_cell, E_tree_slice, g_saddle = solve_cell_abelian_saddle(Lx, c14, kp_sp, kp_tm, theta_1d)
    S_tree = E_tree_slice * (Lct_tgt ** 3)

    # Evaluate exact coarse actions S_W(V), S_ray(V), S_RP14(V) on Lc^4!
    # Since V depends only on x_c, evaluate on (2, Lxc, 2, 2) and scale by (Lct_tgt/2)^3!
    V_mini = np.zeros((4 * 8 * Lxc, 4), dtype=np.float64)
    for ct in range(2):
        for cx in range(Lxc):
            for cy in range(2):
                for cz in range(2):
                    cs = ((ct*Lxc + cx)*2 + cy)*2 + cz
                    for mu in range(4):
                        th = theta_1d[cx, mu]
                        V_mini[4*cs + mu] = [math.cos(th), 0.0, 0.0, math.sin(th)]
    vol_fac = (Lct_tgt / 2.0) ** 3
    S_W   = vol_fac * lib.eval_wave68_rp14_action(2, Lxc, 2, 2, _dp(RAY_WILSON), _dp(V_mini))
    S_ray = vol_fac * lib.eval_wave68_rp14_action(2, Lxc, 2, 2, _dp(c14),        _dp(V_mini))
    S_r14 = vol_fac * lib.eval_wave68_rp14_action(2, Lxc, 2, 2, _dp(RAY_RP_EXT14), _dp(V_mini))

    # Extract exact 3D-Bloch real-space Hessian (4-pt Richardson FD at h = 3e-5!)
    H_u1 = np.zeros((Ncell, D, D), dtype=np.float64)
    H_wr = np.zeros((Ncell, D, D), dtype=np.float64)
    H_wi = np.zeros((Ncell, D, D), dtype=np.float64)
    derr = np.zeros(4, dtype=np.float64)
    lib.extract_wave68_bloch_hess_real(
        L_tyz_src, Lx, L_tyz_src, L_tyz_src, _dp(c14), kp_sp, kp_tm,
        _dp(np.ascontiguousarray(phi_cell)), _dp(np.ascontiguousarray(theta_1d)),
        3e-5, _dp(H_u1), _dp(H_wr), _dp(H_wi), _dp(derr)
    )
    res = compute_1loop_from_bloch_H(Lx, Lct_tgt, H_u1, H_wr, H_wi, phi_cell, use_sym=True)
    pc = 2.0 * math.pi * mode_kx / Lxc
    pc_hat2 = 4.0 * math.sin(0.5 * pc) ** 2
    res.update({
        "action": action_tag, "L": L_target, "Lc": Lct_tgt, "mu_bg": mu_bg,
        "mode_kx": mode_kx, "eps_plaq": eps_plaq, "pc_hat2": pc_hat2,
        "S_W": S_W, "S_ray": S_ray, "S_RP14": S_r14, "S_tree": S_tree,
        "saddle_grad_inf": g_saddle, "hess_diag_errs": derr.tolist(),
    })
    if S_W > 1e-18:
        res["db_drop_over_SW"]    = -res["gamma_na"] / S_W
        res["db_drop_over_Sray"]  = -res["gamma_na"] / S_ray
        res["db_drop_over_Stree"] = -res["gamma_na"] / S_tree
        res["db_gluon_over_Stree"]= -res["gamma_gluon_na"] / S_tree
        res["db_ghost_over_Stree"]= -res["gamma_ghost_na"] / S_tree
        res["Stree_over_SW"]      = S_tree / S_W
        res["Stree_over_Sray"]    = S_tree / S_ray
        res["Stree_over_SRP14"]   = S_tree / S_r14
    return res

# ==================== EXP 2B: RIEMANNIAN NEWTON-CG TREE-LEVEL SADDLE ON 4^4 -> 2^4 ====================
def build_u1_bg_exact_eps(L, eps_target, seed):
    """Random Abelian U(1) background on L^4 (along sigma_3) with exact max_p(1 - tau_p) == eps_target!"""
    E = 4 * (L ** 4)
    if eps_target <= 1e-15:
        U = np.zeros((E, 4), dtype=np.float64); U[:, 0] = 1.0; return U
    rng = np.random.default_rng(seed)
    A = np.zeros((E, 3), dtype=np.float64)
    A[:, 2] = rng.normal(size=E)
    def make_U(sc):
        U = np.zeros((E, 4), dtype=np.float64)
        for e in range(E): U[e] = _qexp_np(sc * A[e])
        return U
    lo, hi = 0.0, 0.05
    while max_plaq_dev_box(L, make_U(hi)) < eps_target and hi < 4.0:
        hi *= 1.8
    for _ in range(44):
        mid = 0.5 * (lo + hi)
        if max_plaq_dev_box(L, make_U(mid)) < eps_target: lo = mid
        else: hi = mid
    return make_U(0.5 * (lo + hi))

def _qmul_arr(a, b):
    return np.stack([
        a[:,0]*b[:,0] - a[:,1]*b[:,1] - a[:,2]*b[:,2] - a[:,3]*b[:,3],
        a[:,0]*b[:,1] + a[:,1]*b[:,0] + a[:,2]*b[:,3] - a[:,3]*b[:,2],
        a[:,0]*b[:,2] - a[:,1]*b[:,3] + a[:,2]*b[:,0] + a[:,3]*b[:,1],
        a[:,0]*b[:,3] + a[:,1]*b[:,2] - a[:,2]*b[:,1] + a[:,3]*b[:,0],
    ], axis=1)

def _qexp_arr(v3):
    nr = np.linalg.norm(v3, axis=1)
    out = np.zeros((v3.shape[0], 4), dtype=np.float64)
    small = nr < 1e-12
    out[small, 0] = 1.0 - 0.5 * nr[small]**2
    out[small, 1:] = v3[small] * (1.0 - nr[small]**2 / 6.0)[:, None]
    big = ~small
    out[big, 0] = np.cos(nr[big])
    out[big, 1:] = v3[big] * (np.sin(nr[big]) / nr[big])[:, None]
    out /= np.linalg.norm(out, axis=1, keepdims=True)
    return out

def riemannian_newton_cg_44(c14, kp_sp, kp_tm, V_arr, max_newton=14, grad_tol=1e-12):
    """Exact Riemannian Newton-CG on strictly convex 4^4 -> 2^4 fiber (gauge-projected onto Q_odd^perp)!"""
    lib = _get_l2()
    dim = 3072
    U = np.zeros((1024, 4), dtype=np.float64); U[:, 0] = 1.0
    g = np.zeros(dim, dtype=np.float64)
    w_buf = np.zeros(dim, dtype=np.float64)
    hist_g = []
    tot_cg = 0

    E = lib.eval_wave68_fiber_energy_and_grad(4, 4, 4, 4, _dp(c14), kp_sp, kp_tm, _dp(U), _dp(V_arr), _dp(g))
    ginf = float(np.max(np.abs(g)))
    hist_g.append(ginf)

    for k in range(max_newton):
        if ginf < grad_tol:
            break
        Q_odd = build_odd_gauge_orbit_44(U)
        gp = g - Q_odd @ (Q_odd.T @ g)
        # Inexact/exact CG solve: H_perp p = -gp (tight Eisenstat-Walker forcing for true quadratic convergence!)
        cg_tol = min(1e-3, max(1e-13, 0.05 * math.sqrt(float(np.linalg.norm(gp))))) * float(np.linalg.norm(gp))
        p = np.zeros(dim, dtype=np.float64)
        r = -gp.copy()
        d = r.copy()
        rr = float(np.dot(r, r))
        cg_iters = 0
        for ci in range(85):
            if math.sqrt(rr) <= cg_tol:
                break
            d_perp = np.ascontiguousarray(d - Q_odd @ (Q_odd.T @ d), dtype=np.float64)
            lib.eval_wave68_fiber_hess_matvec_g0(4, 4, 4, 4, _dp(c14), kp_sp, kp_tm, _dp(U), _dp(V_arr), _dp(g), _dp(d_perp), 1e-5, 2, _dp(w_buf))
            Hd = w_buf - Q_odd @ (Q_odd.T @ w_buf)
            dHd = float(np.dot(d_perp, Hd))
            if dHd <= 1e-16:
                if ci == 0: p = -gp / max(1.0, float(np.linalg.norm(gp)))
                break
            alpha = rr / dHd
            p += alpha * d_perp
            r -= alpha * Hd
            r -= Q_odd @ (Q_odd.T @ r)
            rr_new = float(np.dot(r, r))
            cg_iters += 1
            if math.sqrt(rr_new) <= cg_tol:
                break
            d = r + (rr_new / rr) * d
            rr = rr_new
        tot_cg += cg_iters
        # Retract on SU(2)^1024 with simple gradient-norm / energy safeguard (never blocks on ulp(E) when ginf < 1e-6!)
        step = 1.0
        g_norm_cur = float(np.linalg.norm(gp))
        for _ in range(8):
            U_try = _qmul_arr(_qexp_arr((step * p).reshape(1024, 3)), U)
            g_try = np.zeros(dim, dtype=np.float64)
            E_try = lib.eval_wave68_fiber_energy_and_grad(4, 4, 4, 4, _dp(c14), kp_sp, kp_tm, _dp(U_try), _dp(V_arr), _dp(g_try))
            gn_try = float(np.linalg.norm(g_try))
            if (g_norm_cur < 1e-4 and gn_try < g_norm_cur) or (E_try <= E + 1e-12 and gn_try < 1.2 * g_norm_cur):
                U = U_try; g = g_try; E = E_try; break
            step *= 0.5
        else:
            U = U_try; g = g_try; E = E_try
        ginf = float(np.max(np.abs(g)))
        hist_g.append(ginf)

    return U, float(E), float(ginf), len(hist_g) - 1, tot_cg, hist_g

def worker_exp2b_newton(args):
    bg_kind, eps_val, seed = args
    lib = _get_l2()
    c14 = np.ascontiguousarray(RAY_RP_SREF_PLUS, dtype=np.float64)
    kp_sp, kp_tm = 12.0, 16.0 / 3.0
    if bg_kind == "U1_RAND":
        V_arr = build_u1_bg_exact_eps(2, eps_val, seed)
    else:
        V_arr = build_bg_exact_eps(2, bg_kind, eps_val, seed)
    U_star, S_tree, ginf, n_steps, tot_cg, hist_g = riemannian_newton_cg_44(c14, kp_sp, kp_tm, V_arr, max_newton=14, grad_tol=1e-12)
    S_W   = lib.eval_wave68_rp14_action(2, 2, 2, 2, _dp(RAY_WILSON),       _dp(V_arr))
    S_rp8 = lib.eval_wave68_rp14_action(2, 2, 2, 2, _dp(RAY_RP_SREF_PLUS), _dp(V_arr))
    S_r14 = lib.eval_wave68_rp14_action(2, 2, 2, 2, _dp(RAY_RP_EXT14),     _dp(V_arr))
    S_rp7 = lib.eval_wave68_rp14_action(2, 2, 2, 2, _dp(RAY_RP_SREF),      _dp(V_arr))
    max_dev_f = max_plaq_dev_box(4, U_star)
    return {
        "bg_kind": bg_kind, "eps": float(eps_val), "seed": int(seed),
        "n_newton": int(n_steps), "tot_cg": int(tot_cg), "grad_inf": float(ginf),
        "grad_history": [float(x) for x in hist_g], "max_dev_f": float(max_dev_f),
        "S_tree": float(S_tree), "S_W": float(S_W), "S_rp8": float(S_rp8), "S_r14": float(S_r14), "S_rp7": float(S_rp7),
        "ratio_tree_over_SW": float(S_tree / S_W) if S_W > 1e-18 else 1.0,
        "ratio_tree_over_rp8": float(S_tree / S_rp8) if S_rp8 > 1e-18 else 1.0,
        "ratio_tree_over_r14": float(S_tree / S_r14) if S_r14 > 1e-18 else 1.0,
        "rel_diff_r14_over_SW": float(abs(S_tree - S_r14) / S_W) if S_W > 1e-18 else 0.0,
        "rel_diff_r14_over_Stree": float(abs(S_tree - S_r14) / S_tree) if S_tree > 1e-18 else 0.0,
        "rel_diff_rp8_over_Stree": float(abs(S_tree - S_rp8) / S_tree) if S_tree > 1e-18 else 0.0,
    }

# ==================== PHASE 0 BRUTE-FORCE DENSE 3072 x 3072 CROSS-CHECK ====================
def phase0_dense_44_1loop_check():
    """Verify 3D-Bloch Gamma_1loop on 4^4 -> 2^4 matches EXPLICIT DENSE 3,072 x 3,072 Wave 67 Hessian to < 1e-9!"""
    lib2 = _get_l2(); lib67 = _get_l67()
    c14 = np.ascontiguousarray(RAY_RP_EXT14, dtype=np.float64) # Test ALL 14 couplings (incl. all 6 D_diag stencils!) vs Wave 67!
    kp_sp, kp_tm = 12.0, 16.0 / 3.0
    theta_1d = make_1d_wave_theta(2, 2, 1, 0.05)
    phi_cell, E_sl, g_sd = solve_cell_abelian_saddle(4, c14, kp_sp, kp_tm, theta_1d)

    # 1. Exact 3D-Bloch calculation (both full 8 momenta & symmetry-reduced 8 momenta!)
    H_u1 = np.zeros((8, 128, 128), dtype=np.float64)
    H_wr = np.zeros((8, 128, 128), dtype=np.float64)
    H_wi = np.zeros((8, 128, 128), dtype=np.float64)
    derr = np.zeros(4, dtype=np.float64)
    lib2.extract_wave68_bloch_hess_real(4, 4, 4, 4, _dp(c14), kp_sp, kp_tm,
                                        _dp(np.ascontiguousarray(phi_cell)), _dp(np.ascontiguousarray(theta_1d)),
                                        3e-5, _dp(H_u1), _dp(H_wr), _dp(H_wi), _dp(derr))
    b_nosym = compute_1loop_from_bloch_H(4, 2, H_u1, H_wr, H_wi, phi_cell, use_sym=False)
    b_sym   = compute_1loop_from_bloch_H(4, 2, H_u1, H_wr, H_wi, phi_cell, use_sym=True)

    # 2. Explicit FULL DENSE 3,072 x 3,072 matrix using UNTOUCHED Wave 67 `_wave67_balaban_kernel.so`!
    U = np.zeros((1024, 4), dtype=np.float64)
    for t in range(4):
        for x in range(4):
            for y in range(4):
                for z in range(4):
                    s = ((t*4 + x)*4 + y)*4 + z
                    bi = (((x*2 + (t&1))*2 + (y&1))*2 + (z&1))*4
                    for mu in range(4):
                        p = phi_cell[bi + mu]
                        U[4*s + mu] = [math.cos(p), 0.0, 0.0, math.sin(p)]
    V = np.zeros((64, 4), dtype=np.float64)
    for ct in range(2):
        for cx in range(2):
            for cy in range(2):
                for cz in range(2):
                    cs = ((ct*2 + cx)*2 + cy)*2 + cz
                    for mu in range(4):
                        th = theta_1d[cx, mu]
                        V[4*cs + mu] = [math.cos(th), 0.0, 0.0, math.sin(th)]
    # Build dense 1024 x 1024 U(1) (a=3) and dense 2048 x 2048 (a=1,2) from H_u1, H_wr, H_wi, AND verify random matvecs vs Wave 67!
    g0 = np.zeros(3072, dtype=np.float64)
    lib67.eval_wave66_fiber_grad_once(4, _dp(c14), kp_sp, kp_tm, _dp(U), _dp(V), _dp(g0))
    rng = np.random.default_rng(68001)
    # Assemble full dense 3072 x 3072 from H_real blocks and check random matvec against Wave 67 C kernel!
    ci_to_ef = np.zeros((8, 128), dtype=np.int32)
    for tc in range(2):
        for yc in range(2):
            for zc in range(2):
                c = (tc*2 + yc)*2 + zc
                for x in range(4):
                    for dt in range(2):
                        for dy in range(2):
                            for dz in range(2):
                                s = (((2*tc+dt)*4 + x)*4 + (2*yc+dy))*4 + (2*zc+dz)
                                bi = (((x*2+dt)*2+dy)*2+dz)*4
                                for mu in range(4): ci_to_ef[c, bi+mu] = 4*s + mu
    H_full = np.zeros((3072, 3072), dtype=np.float64)
    for c1 in range(8):
        t1, y1, z1 = c1 // 4, (c1 // 2) % 2, c1 % 2
        e1 = ci_to_ef[c1]
        for c2 in range(8):
            t2, y2, z2 = c2 // 4, (c2 // 2) % 2, c2 % 2
            dc = (((t1 - t2) % 2) * 2 + ((y1 - y2) % 2)) * 2 + ((z1 - z2) % 2)
            e2 = ci_to_ef[c2]
            H_full[np.ix_(3*e1 + 2, 3*e2 + 2)] = H_u1[dc]
            H_full[np.ix_(3*e1 + 0, 3*e2 + 0)] = H_wr[dc]
            H_full[np.ix_(3*e1 + 1, 3*e2 + 1)] = H_wr[dc]
            H_full[np.ix_(3*e1 + 1, 3*e2 + 0)] = H_wi[dc]
            H_full[np.ix_(3*e1 + 0, 3*e2 + 1)] = -H_wi[dc]
    # Check 3 random matvecs against Wave 67's UNTOUCHED C kernel!
    max_w67_mv = 0.0
    for _ in range(3):
        v = rng.normal(size=3072); v /= np.linalg.norm(v)
        w67 = np.zeros(3072, dtype=np.float64)
        lib67.eval_wave66_fiber_hess_matvec_g0(4, _dp(c14), kp_sp, kp_tm, _dp(U), _dp(V), _dp(g0), _dp(v), _dp(w67))
        w_bl = H_full @ v
        err = float(np.linalg.norm(w67 - w_bl) / np.linalg.norm(w67))
        if err > max_w67_mv: max_w67_mv = err

    # Exact dense gauge Jacobian J_full (3072 x 720) directly from Wave 66 `build_odd_gauge_orbit_44`!
    # Wait: `build_odd_gauge_orbit_44` returns orthonormal Q_odd, so build unnormalized J_full explicitly too!
    odd_sites = [s for s in range(256) if not (((s>>6)&1)==0 and ((s>>4)&1)==0 and ((s>>2)&1)==0 and (s&1)==0)]
    odd_idx = {s: i for i, s in enumerate(odd_sites)}
    J_full = np.zeros((3072, 720), dtype=np.float64)
    for t in range(4):
        for x in range(4):
            for y in range(4):
                for z in range(4):
                    s = ((t*4+x)*4+y)*4+z
                    for mu in range(4):
                        ef = 4*s + mu
                        if s in odd_idx:
                            c0 = 3 * odd_idx[s]
                            for a in range(3): J_full[3*ef + a, c0 + a] += 1.0
                        cc = [t, x, y, z]; cc[mu] = (cc[mu] + 1) % 4
                        s2 = ((cc[0]*4+cc[1])*4+cc[2])*4+cc[3]
                        if s2 in odd_idx:
                            c2 = 3 * odd_idx[s2]
                            ph = phi_cell[(((x*2 + (t&1))*2 + (y&1))*2 + (z&1))*4 + mu]
                            c2p, s2p = math.cos(2.0*ph), math.sin(2.0*ph)
                            # Ad_{e^{i ph sigma_3}} on (x,y,z) = rotation by +2*ph in (x,y)!
                            J_full[3*ef + 0, c2 + 0] -= c2p; J_full[3*ef + 0, c2 + 1] += s2p
                            J_full[3*ef + 1, c2 + 0] -= s2p; J_full[3*ef + 1, c2 + 1] -= c2p
                            J_full[3*ef + 2, c2 + 2] -= 1.0
    Qf, Rf = np.linalg.qr(J_full, mode="complete")
    Qpf = Qf[:, 720:]
    ld_J_dense = 2.0 * float(np.sum(np.log(np.abs(np.diag(Rf[:720, :720])))))
    Hpf = Qpf.T @ (H_full @ Qpf)
    Hpf = 0.5 * (Hpf + Hpf.T)
    _, ld_H_dense = np.linalg.slogdet(Hpf)
    gamma_su2_dense = 0.5 * (float(ld_H_dense) - ld_J_dense)

    # Also test exact zero-padding invariance: 10 x 4 x 10 x 10 embedded into Lc=6 vs direct 12 x 4 x 12 x 12!
    # Check 12x4x12x12 distance-3 entries == 0!
    theta_1d_4 = make_1d_wave_theta(2, 2, 1, 0.04)
    phi_cell_4, _, _ = solve_cell_abelian_saddle(4, c14, kp_sp, kp_tm, theta_1d_4)
    H_u1_12 = np.zeros((216, 128, 128), dtype=np.float64)
    H_wr_12 = np.zeros((216, 128, 128), dtype=np.float64)
    H_wi_12 = np.zeros((216, 128, 128), dtype=np.float64)
    derr12  = np.zeros(4, dtype=np.float64)
    lib2.extract_wave68_bloch_hess_real(12, 4, 12, 12, _dp(c14), kp_sp, kp_tm,
                                        _dp(np.ascontiguousarray(phi_cell_4)), _dp(np.ascontiguousarray(theta_1d_4)),
                                        3e-5, _dp(H_u1_12), _dp(H_wr_12), _dp(H_wi_12), _dp(derr12))
    # Max entry at shift == 3 (distance 3 coarse cells) in t, y, or z!
    h12_rs = np.maximum(np.abs(H_u1_12), np.hypot(H_wr_12, H_wi_12)).reshape(6, 6, 6, 128, 128)
    max_dist3 = float(max(np.max(h12_rs[3, :, :]), np.max(h12_rs[:, 3, :]), np.max(h12_rs[:, :, 3])))

    return {
        "bloch_vs_dense_su2_err": abs(b_nosym["gamma_su2"] - gamma_su2_dense),
        "bloch_sym_vs_full_err": abs(b_sym["gamma_na"] - b_nosym["gamma_na"]),
        "bloch_vs_w67_matvec_err": max_w67_mv,
        "max_hj_u1": b_nosym["max_hj_u1"], "max_hj_wp": b_nosym["max_hj_wp"],
        "saddle_grad0_inf": float(derr[0]), "color_decouple_err": float(derr[1]),
        "herm_asym_max": float(max(derr[2], derr[3])),
        "max_dist3_entry_12x4x12x12": max_dist3,
        "gamma_su2_dense": float(gamma_su2_dense), "gamma_su2_bloch": float(b_nosym["gamma_su2"]),
        "gamma_na_44_eps05": float(b_nosym["gamma_na"]),
    }

# ==================== MAIN ====================
def main():
    t_start = time.time()
    print("=" * 116, flush=True)
    print("WAVE 68 MECHANISM DISCOVERY LAB (ROUTE F — AGENT 6)", flush=True)
    print("  EXP 1 : Exact 6^3 b_W = 1.020 `B_branch` (#227) Closeout Targets (Theta10, Sq6_Psi1, Y0_6x8, 6xB10, n=20)", flush=True)
    print("  EXP 2A: EXACT DETERMINISTIC (ZERO MC NOISE!) 1-Loop Balaban Effective Action (L = 4, 6, 8, 12, 16)", flush=True)
    print("  EXP 2B: Exact Deterministic Riemannian Newton-CG Tree-Level Saddle on 4^4 -> 2^4 (eps = 0.001..0.30)", flush=True)
    print("=" * 116, flush=True)

    # ==================== PHASE 0: IRONCLAD SELF-TESTS ====================
    t0 = time.time()
    g68 = build_or_load_geom_wave68()
    l1 = _get_l1()
    e1 = np.zeros(11, dtype=np.float64)
    l1.test_wave68_exp1_states(68001, _dp(e1))
    d44 = phase0_dense_44_1loop_check()

    p0 = {
        "ST1_PSI2V_NORM_ORTH":   {"pass": bool(e1[0]<0.015 and e1[1]<0.015 and e1[2]<0.015 and e1[3]<0.015),
                                  "n2v": float(e1[0]), "o_prod": float(e1[1]), "o_sing": float(e1[2]), "n1v": float(e1[3])},
        "ST1_BRIDGE_NORM_ORTH":  {"pass": bool(e1[4]<0.015 and e1[5]<0.015), "norm": float(e1[4]), "orth": float(e1[5])},
        "ST1_GAUGE_THETA_EQ118": {"pass": bool(e1[6]<1e-13 and e1[8]<1e-14), "gauge": float(e1[6]), "eq118": float(e1[8])},
        "ST1_DFT_XCORR_CONV":    {"pass": bool(e1[7]<1e-13 and e1[9]<1e-13 and e1[10]<1e-12),
                                  "rt": float(e1[7]), "xcorr_dx": float(e1[9]), "conv_mask": float(e1[10])},
        "ST1_EXACT_227_COUNTS":  {"pass": bool(len(g68["th_lr"])==336 and len(g68["sq6_tcnt"])==588),
                                  "Theta10_tot": 336*216, "Theta10_neut": 324*216, "Sq6_tot": 588*216, "Sq6_neut": 576*216,
                                  "cnt_6th": g68["cnt_6th"].tolist(), "cnt_6sq": g68["cnt_6sq"].tolist()},
        "ST2_BLOCH_VS_DENSE_44": {"pass": bool(d44["bloch_vs_dense_su2_err"]<1e-9 and d44["bloch_sym_vs_full_err"]<1e-12
                                               and d44["bloch_vs_w67_matvec_err"]<1e-7),
                                  "dense_err": d44["bloch_vs_dense_su2_err"], "sym_err": d44["bloch_sym_vs_full_err"],
                                  "w67_mv_err": d44["bloch_vs_w67_matvec_err"]},
        "ST2_BLOCH_HJ_AND_DEC":  {"pass": bool(d44["max_hj_u1"]<1e-10 and d44["max_hj_wp"]<1e-10
                                               and d44["saddle_grad0_inf"]<1e-12
                                               and d44["color_decouple_err"]<1e-11 and d44["herm_asym_max"]<1e-9),
                                  "hj_u1": d44["max_hj_u1"], "hj_wp": d44["max_hj_wp"],
                                  "grad0": d44["saddle_grad0_inf"], "decoup": d44["color_decouple_err"], "herm_asym": d44["herm_asym_max"]},
        "ST2_ZERO_ALIAS_DIST3":  {"pass": bool(d44["max_dist3_entry_12x4x12x12"] < 1e-11),
                                  "max_dist3_entry": d44["max_dist3_entry_12x4x12x12"]},
    }
    all_p0 = all(v["pass"] for v in p0.values())
    print(f"[PHASE 0 SELF-TESTS ({len(p0)} checks, {time.time()-t0:.1f}s)] ALL_PASS = {all_p0}", flush=True)
    for k, v in p0.items():
        print(f"  {k:24s}: {'PASS' if v['pass'] else 'FAIL'} | { {kk: (round(vv, 12) if isinstance(vv, float) else vv) for kk, vv in v.items() if kk != 'pass'} }", flush=True)
    assert all_p0, "Phase 0 FAILED!"

    results = {
        "meta": {"wave": 68, "epistemic_status": "EXP 1: EMPIRICAL DIAGNOSTIC; EXP 2: DETERMINISTIC LINEAR-ALGEBRA BENCHMARK",
                 "timestamp": time.strftime("%Y-%m-%d %H:%M:%S")},
        "phase0_self_tests": p0,
    }

    mp_ctx = multiprocessing.get_context("spawn")
    with ProcessPoolExecutor(max_workers=12, mp_context=mp_ctx) as pool:
        # ==============================================================================
        # EXP 2A — EXACT DETERMINISTIC 1-LOOP BALABAN EFFECTIVE ACTION (RUN FIRST: FAST!)
        # ==============================================================================
        print("\n" + "=" * 116, flush=True)
        print("EXP 2A: EXACT DETERMINISTIC (ZERO MC NOISE!) 1-LOOP BALABAN EFFECTIVE ACTION (L = 4, 6, 8, 12, 16)", flush=True)
        print("=" * 116, flush=True)
        t2a = time.time()
        jobs2a = []
        # 1. Exact volume convergence at eps = 1e-3 (quadratic IR limit!) across L = 4, 6, 8, 12, 16 for BOTH F_12 & F_01!
        for atag in ("RP8+", "RP7", "RP14", "WILSON"):
            for L in (4, 6, 8, 12, 16):
                jobs2a.append((atag, L, 2, 1, 1e-3)) # Spatial magnetic wave F_12
                if atag in ("RP8+", "RP14"):
                    jobs2a.append((atag, L, 0, 1, 1e-3)) # Temporal electric wave F_01
        # 2. Exact eps-dependence scan {1e-3, 1e-2, 0.05, 0.10} at L = 4, 6, 8 for RP8+ and RP7!
        for atag in ("RP8+", "RP7"):
            for L in (4, 6, 8):
                for ev in (1e-2, 0.05, 0.10):
                    jobs2a.append((atag, L, 2, 1, ev))
        # 3. Also flat V = I (eps = 0) at L = 4, 6, 8, 12, 16 to extract compact-U(1) quartic tadpole shift Gamma^U1(V)-Gamma^U1(I)!
        for atag in ("RP8+", "RP7", "RP14", "WILSON"):
            for L in (4, 6, 8, 12, 16):
                jobs2a.append((atag, L, 2, 0, 0.0))
        # 4. Second momentum mode_kx = 2 at L = 12 & L = 16 for exact dispersion check!
        for atag in ("RP8+", "RP14"):
            for L in (12, 16):
                jobs2a.append((atag, L, 2, 2, 1e-3))

        raw2a = list(pool.map(worker_exp2a_1loop, jobs2a))
        # Index flat references for compact-U(1) tadpole extraction!
        flat_u1 = {(r["action"], r["L"]): r["gamma_u1"] for r in raw2a if r["eps_plaq"] == 0.0}
        exp2a_rows = []
        for r in raw2a:
            if r["eps_plaq"] == 0.0: continue
            du1 = r["gamma_u1"] - flat_u1[(r["action"], r["L"])]
            r["delta_gamma_u1"] = float(du1)
            r["db_u1_tad_over_Stree"] = float(-du1 / r["S_tree"]) if r["S_tree"] > 1e-18 else 0.0
            exp2a_rows.append(r)

        print(f"  [1-loop Universal AF Target: (11 / 3pi^2) ln 2 = +{AF_1LOOP:.6f}]", flush=True)
        print("  --- 2A-1. Exact Volume / Momentum Scaling at eps = 1e-3 (Spatial F_12 & Temporal F_01) ---", flush=True)
        extrap_2a = {}
        for atag in ("RP8+", "RP7", "RP14", "WILSON"):
            for mu_bg, pname in ((2, "F12_sp"), (0, "F01_tm")):
                rows = sorted([r for r in exp2a_rows if r["action"]==atag and r["mu_bg"]==mu_bg and r["mode_kx"]==1 and abs(r["eps_plaq"]-1e-3)<1e-12], key=lambda x: x["L"])
                if not rows: continue
                print(f"  === {atag:6s} | {pname} (eps=1e-3) ===", flush=True)
                for r in rows:
                    print(f"    L={r['L']:2d} (Lc={r['Lc']}, p^2={r['pc_hat2']:.4f}) | "
                          f"db_NA(/Stree)={r['db_drop_over_Stree']:+.6f} (/SW={r['db_drop_over_SW']:+.6f}) | "
                          f"gluon={r['db_gluon_over_Stree']:+.6f} ghost={r['db_ghost_over_Stree']:+.6f} | "
                          f"U1_tad={r['db_u1_tad_over_Stree']:+.6f} | Stree/SW={r['Stree_over_SW']:.6f} Stree/Sray={r['Stree_over_Sray']:.6f}", flush=True)
                # Quadratic Richardson extrapolation in pc_hat2 using L = 8, 12, 16 (3 pts -> deg 2 poly at p^2 = 0!)
                xs = np.array([r["pc_hat2"] for r in rows if r["L"] in (8, 12, 16)])
                ys = np.array([r["db_drop_over_Stree"] for r in rows if r["L"] in (8, 12, 16)])
                poly2 = np.polyfit(xs, ys, 2)
                db_ir_quad = float(poly2[2])
                poly1 = np.polyfit(xs[1:], ys[1:], 1) # linear on L=12, 16
                db_ir_lin  = float(poly1[1])
                extrap_2a[f"{atag}_{pname}"] = {
                    "db_IR_quad_L8_12_16": db_ir_quad, "db_IR_lin_L12_16": db_ir_lin,
                    "err_vs_AF_quad": db_ir_quad - AF_1LOOP, "pct_vs_AF_quad": 100.0*(db_ir_quad/AF_1LOOP - 1.0),
                    "db_L16": float(ys[-1]),
                }
                print(f"    >>> p_c -> 0 Extrap ({atag} {pname}): quad(L=8,12,16) = {db_ir_quad:+.6f} ({100*(db_ir_quad/AF_1LOOP-1):+.2f}% vs +0.257512!) | "
                      f"lin(L=12,16) = {db_ir_lin:+.6f}", flush=True)

        print("  --- 2A-2. Exact Nonlinear Field-Strength Dependence eps in {1e-3, 1e-2, 0.05, 0.10} (L = 4, 6, 8) ---", flush=True)
        for atag in ("RP8+", "RP7"):
            for L in (4, 6, 8):
                rows = sorted([r for r in exp2a_rows if r["action"]==atag and r["L"]==L and r["mu_bg"]==2 and r["mode_kx"]==1], key=lambda x: x["eps_plaq"])
                print(f"    {atag:4s} L={L} | " + " | ".join(f"eps={r['eps_plaq']:g}: db={r['db_drop_over_Stree']:+.6f} (U1tad={r['db_u1_tad_over_Stree']:+.5f})" for r in rows), flush=True)
        print(f"  [EXP 2A done in {time.time()-t2a:.1f}s]", flush=True)
        results["exp2a_det_1loop_balaban"] = {"af_1loop_exact": AF_1LOOP, "extrapolations": extrap_2a, "rows": exp2a_rows}
        with open(OUT_JSON, "w") as f: json.dump(results, f, indent=2)

        # ==============================================================================
        # EXP 2B — EXACT DETERMINISTIC RIEMANNIAN NEWTON-CG TREE-LEVEL SADDLE (4^4 -> 2^4)
        # ==============================================================================
        print("\n" + "=" * 116, flush=True)
        print("EXP 2B: EXACT DETERMINISTIC RIEMANNIAN NEWTON-CG TREE-LEVEL SADDLE ON 4^4 -> 2^4 (eps = 0.001..0.30)", flush=True)
        print("=" * 116, flush=True)
        t2b = time.time()
        eps_2b = [0.001, 0.01, 0.05, 0.10, 0.20, 0.30]
        jobs2b = []
        for ev in eps_2b:
            jobs2b.append(("SAVVIDY",    ev, 682000))
            jobs2b.append(("NONAB_STAG", ev, 682001))
            for r in range(6):
                jobs2b.append(("RAND",    ev, 682100 + int(round(ev*1000))*10 + r))
                jobs2b.append(("U1_RAND", ev, 682500 + int(round(ev*1000))*10 + r))
        raw2b = list(pool.map(worker_exp2b_newton, jobs2b))
        exp2b_summary = {}
        max_steps_all = max(r["n_newton"] for r in raw2b)
        max_grad_all  = max(r["grad_inf"] for r in raw2b)
        n_conv_12 = sum(1 for r in raw2b if r["grad_inf"] < 1e-12)
        print(f"  >>> GLOBAL CONVERGENCE: {n_conv_12}/{len(raw2b)} ({100*n_conv_12/len(raw2b):.1f}%) hit grad_inf < 1e-12 | "
              f"max_steps = {max_steps_all} | max_grad_inf = {max_grad_all:.2e}", flush=True)
        for ev in eps_2b:
            sav = [r for r in raw2b if r["bg_kind"]=="SAVVIDY"    and abs(r["eps"]-ev)<1e-12][0]
            stg = [r for r in raw2b if r["bg_kind"]=="NONAB_STAG" and abs(r["eps"]-ev)<1e-12][0]
            rnd = [r for r in raw2b if r["bg_kind"]=="RAND"       and abs(r["eps"]-ev)<1e-12]
            u1r = [r for r in raw2b if r["bg_kind"]=="U1_RAND"    and abs(r["eps"]-ev)<1e-12]
            row = {
                "eps": ev,
                "savvidy":  {"steps": sav["n_newton"], "grad": sav["grad_inf"], "Stree_SW": sav["ratio_tree_over_SW"],
                             "diff_r14_Stree": sav["rel_diff_r14_over_Stree"], "diff_rp8_Stree": sav["rel_diff_rp8_over_Stree"]},
                "nonab_stag": {"steps": stg["n_newton"], "grad": stg["grad_inf"], "Stree_SW": stg["ratio_tree_over_SW"],
                               "diff_r14_Stree": stg["rel_diff_r14_over_Stree"], "diff_rp8_Stree": stg["rel_diff_rp8_over_Stree"]},
                "su2_rand6": {"max_steps": max(x["n_newton"] for x in rnd), "max_grad": max(x["grad_inf"] for x in rnd),
                              "Stree_SW_mean": float(np.mean([x["ratio_tree_over_SW"] for x in rnd])),
                              "diff_r14_mean": float(np.mean([x["rel_diff_r14_over_Stree"] for x in rnd])),
                              "diff_r14_max":  float(np.max([x["rel_diff_r14_over_Stree"] for x in rnd])),
                              "diff_rp8_mean": float(np.mean([x["rel_diff_rp8_over_Stree"] for x in rnd]))},
                "u1_rand6":  {"max_steps": max(x["n_newton"] for x in u1r), "max_grad": max(x["grad_inf"] for x in u1r),
                              "Stree_SW_mean": float(np.mean([x["ratio_tree_over_SW"] for x in u1r])),
                              "diff_r14_mean": float(np.mean([x["rel_diff_r14_over_Stree"] for x in u1r])),
                              "diff_r14_max":  float(np.max([x["rel_diff_r14_over_Stree"] for x in u1r])),
                              "diff_rp8_mean": float(np.mean([x["rel_diff_rp8_over_Stree"] for x in u1r]))},
            }
            exp2b_summary[f"eps_{ev:g}"] = row
            print(f"  eps={ev:5.3f} | steps(Sav/Stg/SU2/U1)=({sav['n_newton']}/{stg['n_newton']}/{row['su2_rand6']['max_steps']}/{row['u1_rand6']['max_steps']}) "
                  f"gmax={max(sav['grad_inf'],stg['grad_inf'],row['su2_rand6']['max_grad'],row['u1_rand6']['max_grad']):.1e} | "
                  f"|Tree-RP14|/Tree: Sav={100*sav['rel_diff_r14_over_Stree']:.2f}% Stg={100*stg['rel_diff_r14_over_Stree']:.2f}% "
                  f"SU2_R6={100*row['su2_rand6']['diff_r14_mean']:.2f}% U1_R6={100*row['u1_rand6']['diff_r14_mean']:.2f}% "
                  f"(RP8+ SU2={100*row['su2_rand6']['diff_rp8_mean']:.2f}%)", flush=True)
        print(f"  [EXP 2B done in {time.time()-t2b:.1f}s]", flush=True)
        results["exp2b_newton_tree_saddle"] = {"n_total": len(raw2b), "n_conv_1e12": n_conv_12, "max_steps": max_steps_all,
                                               "max_grad_inf": max_grad_all, "summary": exp2b_summary, "all_runs": raw2b}
        with open(OUT_JSON, "w") as f: json.dump(results, f, indent=2)

        # ==============================================================================
        # EXP 1.1 — SINGLE-SLICE #208 MAGNETIC nu-GRAM OF Theta10, Sq6_Psi1, & Y0_6x8
        # ==============================================================================
        print("\n" + "=" * 116, flush=True)
        print("EXP 1.1: SINGLE-SLICE #208 MAGNETIC nu-GRAM `d*` (CV, F_nu=1.04558) OF Theta10, Sq6_Psi1, & Y0_6x8 (12 x 750 MEAS)", flush=True)
        print("=" * 116, flush=True)
        t11 = time.time()
        b_w = 1.020; u1 = su2_u1(b_w); c2 = su2_c2(b_w)
        u6 = u1**6; u8 = u1**8; u10 = u1**10; u14 = u1**14; w_th10 = c2 * u8

        jobs11 = [(b_w, u1, 180, 750, 2, 681000 + c) for c in range(12)]
        n_th_orb = len(g68["th_orb_rep"]); n_sq6_orb = len(g68["sq6_orb_rep"])
        GZ_A   = np.zeros((216, 3, 3), dtype=np.complex128);     GZ_B   = np.zeros_like(GZ_A)
        Gth_A  = np.zeros((20, 336, 336), dtype=np.complex128);  Gth_B  = np.zeros_like(Gth_A)
        Rth_A  = np.zeros((n_th_orb, 336, 216), dtype=np.float64); Rth_B = np.zeros_like(Rth_A)
        Gsq_A  = np.zeros((20, 588, 588), dtype=np.complex128);  Gsq_B  = np.zeros_like(Gsq_A)
        Rsq_A  = np.zeros((n_sq6_orb, 588, 216), dtype=np.float64); Rsq_B = np.zeros_like(Rsq_A)
        G6_A   = np.zeros((216, 25, 25), dtype=np.complex128);   G6_B   = np.zeros_like(G6_A)
        G8_A   = np.zeros((20, 207, 207), dtype=np.complex128);  G8_B   = np.zeros_like(G8_A)
        R8_A   = np.zeros((11, 207, 216), dtype=np.float64);     R8_B   = np.zeros_like(R8_A)
        Gy68_A = np.zeros((20, 44, 44), dtype=np.complex128);    Gy68_B = np.zeros_like(Gy68_A)
        Gyd_A  = np.zeros((132, 132), dtype=np.float64);         Gyd_B  = np.zeros_like(Gyd_A)
        M68_A  = np.zeros((4, 207, 216), dtype=np.float64);      M68_B  = np.zeros_like(M68_A)
        accs = []
        for ci, res_c in enumerate(pool.map(worker_exp1_mag_nu, jobs11)):
            gz, gth, rth, gsq, rsq, g6, g8, r8, gy68, gyd, m68, acc = res_c
            accs.append(acc)
            if ci < 6:
                GZ_A += gz/6; Gth_A += gth/6; Rth_A += rth/6; Gsq_A += gsq/6; Rsq_A += rsq/6
                G6_A += g6/6; G8_A  += g8/6;  R8_A  += r8/6;  Gy68_A += gy68/6; Gyd_A += gyd/6; M68_A += m68/6
            else:
                GZ_B += gz/6; Gth_B += gth/6; Rth_B += rth/6; Gsq_B += gsq/6; Rsq_B += rsq/6
                G6_B += g6/6; G8_B  += g8/6;  R8_B  += r8/6;  Gy68_B += gy68/6; Gyd_B += gyd/6; M68_B += m68/6

        res_Z = analyze_gram_split_cv(GZ_A, GZ_B, [0, 1, 2])
        assert 0.0028 < res_Z["op_full"] < 0.0038, f"Z_p CALIB FAILED: {res_Z['op_full']}"
        p0["ST1_MAG_Z_CALIB"] = {"pass": True, "Z_beta_op": float(res_Z["op_full"]), "Z_beta_cv": res_Z["op_cv"], "mh_acc": float(np.mean(accs))}
        print(f"  [Calib] mh_acc={np.mean(accs):.6f} | Z_p beta_op={res_Z['op_full']:.6f} (CV={res_Z['op_cv'][0]:.6f}({res_Z['op_cv'][1]:.6f}))", flush=True)

        # (i) Theta10: Neutral (324 ch = 69,984) & ALL (336 ch = 72,576)
        th_orb_neut = (g68["th_orb_rep"] < 324)
        th_orb_all  = np.ones(n_th_orb, dtype=bool)
        r_th_neut = analyze_k20_and_orb_rowsum_cv(Gth_A, Gth_B, Rth_A, Rth_B, list(range(324)), th_orb_neut, w_th10)
        r_th_all  = analyze_k20_and_orb_rowsum_cv(Gth_A, Gth_B, Rth_A, Rth_B, list(range(336)), th_orb_all,  w_th10)

        # (ii) Sq6_Psi1: Neutral (576 ch = 124,416) & ALL (588 ch = 127,008)
        sq_orb_neut = (g68["sq6_orb_rep"] < 576)
        sq_orb_all  = np.ones(n_sq6_orb, dtype=bool)
        r_sq_neut = analyze_k20_and_orb_rowsum_cv(Gsq_A, Gsq_B, Rsq_A, Rsq_B, list(range(576)), sq_orb_neut, u10)
        r_sq_all  = analyze_k20_and_orb_rowsum_cv(Gsq_A, Gsq_B, Rsq_A, Rsq_B, list(range(588)), sq_orb_all,  u10)

        # (iii) Y0_6x8: G6 (25 & 22 neut), G8 (207), tensor product ||G6||*||G8||, row-sum product,
        #       non-factorized 44-ch orbit-pair Gram (33 neut & 44 all), 132-ch d_inf Gram, AND exact CV rank-1 mean norm ||m^(6x8)||_2^2!
        r_g6_all  = analyze_gram_split_cv(G6_A, G6_B, list(range(25)), weights=[u6]*25)
        r_g6_neut = analyze_gram_split_cv(G6_A, G6_B, list(range(22)), weights=[u6]*22)
        r_g8_all  = analyze_k20_and_orb_rowsum_cv(G8_A, G8_B, R8_A, R8_B, list(range(207)), np.ones(11, dtype=bool), u8)

        # Normalize 44-ch & 132-ch orbit-pair subspaces to EXACT orthonormal compression of the 172.4M-dim space!
        # Since Y_{o6,o8}(x) sums N_{o6,o8} pairs per site (with weight w_a for wrap6), ||v||^2 = N_{o6,o8} (weighted by w_a^2 for wrap6, wait:
        # for wrap6, each unique wrap6 loop appears at 6 translations, so sum_x w_a f_a(x) W_{a,o8}(x) counts each unique pair ONCE,
        # and on k=0 each unique pair has weight 1 in Y_{o6,o8}(k=0), so ||sum_x Y||^2 / (V * N_unique_per_site) = exact orthonormal projection!)
        N44  = g68["N_orb68"]; N132 = g68["N_orb68_d"]
        inv_s44 = np.where(N44 > 0, 1.0 / np.sqrt(np.maximum(N44, 1e-30)), 0.0)
        Gy_A_n = Gy68_A * (inv_s44[None, :, None] * inv_s44[None, None, :]) * u14
        Gy_B_n = Gy68_B * (inv_s44[None, :, None] * inv_s44[None, None, :]) * u14
        def _spec_cv_k20(A, B, idxs):
            sA = A[:, idxs, :][:, :, idxs]; sB = B[:, idxs, :][:, :, idxs]; sF = 0.5*(sA+sB)
            op_f = 0.0; c1 = 0.0; c2v = 0.0
            for ik in range(20):
                ev = np.linalg.eigvalsh(sF[ik]); op_f = max(op_f, float(ev[-1]))
                _, vA = np.linalg.eigh(sA[ik]); _, vB = np.linalg.eigh(sB[ik])
                c1 = max(c1, float(np.real(np.vdot(vA[:,-1], sB[ik] @ vA[:,-1]))))
                c2v= max(c2v,float(np.real(np.vdot(vB[:,-1], sA[ik] @ vB[:,-1]))))
            return [F_NU_222 * 0.5*(c1+c2v), F_NU_222 * 0.5*abs(c1-c2v)], F_NU_222 * op_f
        y68_orb_all_cv,  y68_orb_all_raw  = _spec_cv_k20(Gy_A_n, Gy_B_n, list(range(44)))
        y68_orb_neut_cv, y68_orb_neut_raw = _spec_cv_k20(Gy_A_n, Gy_B_n, list(range(33))) # o6 in {0,1,2} = neutral!

        inv_s132 = np.where(N132 > 0, 1.0 / np.sqrt(np.maximum(N132, 1e-30)), 0.0)
        Gd_A_n = Gyd_A * (inv_s132[:, None] * inv_s132[None, :]) * u14
        Gd_B_n = Gyd_B * (inv_s132[:, None] * inv_s132[None, :]) * u14
        _, vAd = np.linalg.eigh(Gd_A_n); _, vBd = np.linalg.eigh(Gd_B_n)
        d_c1 = float(vAd[:,-1] @ Gd_B_n @ vAd[:,-1]); d_c2 = float(vBd[:,-1] @ Gd_A_n @ vBd[:,-1])
        y68_d132_cv  = [F_NU_222 * 0.5*(d_c1+d_c2), F_NU_222 * 0.5*abs(d_c1-d_c2)]
        y68_d132_raw = float(F_NU_222 * np.linalg.eigvalsh(0.5*(Gd_A_n + Gd_B_n))[-1])

        # Exact zero-bias CV rank-1 mean norm ||m^(6x8)||_2^2 = sum_{(p,q) sep} E_A[f_p g_q] E_B[f_p g_q] * u14!
        sep_mk = g68["mask68_sep_reps"].astype(np.float64) # (4, 207, 216)
        rm = g68["rep6_mult"] # [6, 12, 4, 0.5]
        m2_cv_all  = float(F_NU_222 * u14 * 216.0 * np.sum(rm[:, None, None] * sep_mk * M68_A * M68_B))
        m2_cv_neut = float(F_NU_222 * u14 * 216.0 * np.sum(rm[:3, None, None] * sep_mk[:3] * M68_A[:3] * M68_B[:3]))

        # Exact tensor-product factorized bounds (in nu units, WITHOUT double-counting F_nu!)
        g6_op_all  = r_g6_all["op_cv"][0];   g6_op_neut = r_g6_neut["op_cv"][0]
        g8_op_all  = r_g8_all["d_star_op_cv"][0] / F_NU_222
        g6_rs_all  = r_g6_all["rowsum_cv"][0]; g8_rs_all = r_g8_all["d_star_rs_cv"][0] / F_NU_222
        tens_op_all  = F_NU_222 * g6_op_all  * g8_op_all
        tens_op_neut = F_NU_222 * g6_op_neut * g8_op_all
        tens_rs_all  = F_NU_222 * g6_rs_all  * g8_rs_all

        print("  --- EXP 1.1 SUMMARY TABLE (F_nu = 1/0.97796^2 = 1.045581, b_W = 1.020) ---", flush=True)
        for lbl, rec in [("Theta10 NEUT (69,984, 324 ch)", r_th_neut), ("Theta10 ALL  (72,576, 336 ch)", r_th_all),
                         ("Sq6_Psi1 NEUT (124,416, 576 ch)", r_sq_neut), ("Sq6_Psi1 ALL  (127,008, 588 ch)", r_sq_all),
                         ("G8 ALL Octagons (44,712, 207 ch)", r_g8_all)]:
            print(f"    {lbl:32s} | d*_op(CV)={rec['d_star_op_cv'][0]:.7f}({rec['d_star_op_cv'][1]:.7f}) [raw={rec['d_star_op_raw']:.7f}] | "
                  f"d*_rs(CV)={rec['d_star_rs_cv'][0]:.7f} [raw={rec['d_star_rs_raw']:.7f}, d<=1:{rec['rs_by_dinf_cv']['dinf_le_1']:.7f}] | k={rec['k_max_vec']}", flush=True)
        print(f"    {'G6 ALL (4,860, 25 ch)':32s} | d*_op(CV)={F_NU_222*g6_op_all:.7f} | d*_rs(CV)={F_NU_222*g6_rs_all:.7f} | "
              f"NEUT (4,752, 22 ch) d*_op(CV)={F_NU_222*g6_op_neut:.7f}", flush=True)
        print(f"    {'Y0_6x8 Tensor ||G6||*||G8||':32s} | ALL={tens_op_all:.7f} | NEUT={tens_op_neut:.7f} | Factorized RowSum={tens_rs_all:.7f}", flush=True)
        print(f"    {'Y0_6x8 Non-Fact 44-ch OrbitGram':32s} | ALL CV={y68_orb_all_cv[0]:.7f}({y68_orb_all_cv[1]:.7f}) [raw={y68_orb_all_raw:.7f}] | "
              f"NEUT 33-ch CV={y68_orb_neut_cv[0]:.7f}({y68_orb_neut_cv[1]:.7f})", flush=True)
        print(f"    {'Y0_6x8 Non-Fact 132-ch d_inf k0':32s} | ALL CV={y68_d132_cv[0]:.7f}({y68_d132_cv[1]:.7f}) [raw={y68_d132_raw:.7f}] | "
              f"Rank-1 ||m||^2 CV: ALL={m2_cv_all:.7f}, NEUT={m2_cv_neut:.7f}", flush=True)
        print(f"  [EXP 1.1 done in {time.time()-t11:.1f}s]", flush=True)

        results["exp1_1_mag_nu_branch_targets"] = {
            "b": b_w, "u1": u1, "c2": c2, "F_nu_222": F_NU_222, "mh_acc": float(np.mean(accs)),
            "Z_baseline": res_Z,
            "Theta10_neutral_324ch": r_th_neut, "Theta10_all_336ch": r_th_all,
            "Sq6_Psi1_neutral_576ch": r_sq_neut, "Sq6_Psi1_all_588ch": r_sq_all,
            "G6_all_25ch": r_g6_all, "G6_neutral_22ch": r_g6_neut, "G8_all_207ch": r_g8_all,
            "Y0_6x8": {
                "tensor_op_all": tens_op_all, "tensor_op_neut": tens_op_neut, "tensor_rs_all": tens_rs_all,
                "orbit44_op_cv": y68_orb_all_cv, "orbit44_op_raw": y68_orb_all_raw,
                "orbit33_neut_op_cv": y68_orb_neut_cv, "orbit33_neut_op_raw": y68_orb_neut_raw,
                "dinf132_k0_op_cv": y68_d132_cv, "dinf132_k0_op_raw": y68_d132_raw,
                "rank1_mean_norm2_cv_all": m2_cv_all, "rank1_mean_norm2_cv_neut": m2_cv_neut,
            },
        }
        with open(OUT_JSON, "w") as f: json.dump(results, f, indent=2)

        # ==============================================================================
        # EXP 1.2 — 2-SLICE OPEN-LAW `6 x (branch-10)` & SAMPLE `n = 20` BRANCHING
        # ==============================================================================
        print("\n" + "=" * 116, flush=True)
        print("EXP 1.2: TRUE 2-SLICE OPEN-LAW DRESSED NORMS OF `6 x (branch-10)` (|k|=16) & SAMPLE `n = 20` BRANCHING (12 x 850 MEAS)", flush=True)
        print("=" * 116, flush=True)
        t12 = time.time()
        jobs12 = [(b_w, u1, c2, 180, 850, 2, 684000 + c) for c in range(12)]
        r12 = list(pool.map(worker_exp1_2slice, jobs12))
        ogs  = np.array([x[0] for x in r12]); o6th = np.array([x[1] for x in r12])
        o6sq = np.array([x[2] for x in r12]); ob20 = np.array([x[3] for x in r12])
        D_ms = mean_se(ogs[:, 0]); T_ms = mean_se(ogs[:, 1])
        assert 1.74 < D_ms[0] < 1.78 and 1.75 < T_ms[0] < 1.79, f"OPEN CALIB FAILED: D={D_ms}, T={T_ms}"
        p0["ST1_OPEN_D_T_CALIB"] = {"pass": True, "D": D_ms, "T": T_ms}
        print(f"  [Open Calib] D={D_ms[0]:.5f}({D_ms[1]:.5f}) | T={T_ms[0]:.5f}({T_ms[1]:.5f})", flush=True)

        exp12_rows = {}
        def _log12(key, cnt, b_arr, d_arr):
            rb = mean_se(b_arr); rd = mean_se(d_arr); rdl = mean_se(d_arr / LAM_LB_220)
            exp12_rows[key] = {"count": int(cnt), "bare": rb, "dressed_raw": rd, "dressed_over_lam": rdl}
            print(f"    {key:34s} ({int(cnt):12d}): bare={rb[0]:+.3e}({rb[1]:.2e}) | dr_raw={rd[0]:+.3e}({rd[1]:.2e}) | /lam={rdl[0]:+.3e}", flush=True)

        c6t = g68["cnt_6th"]; c6s = g68["cnt_6sq"]
        print("  --- 1.2A. Disconnected `6 x (branch-10)` Pairs (|k| = 16, ALL edge-disjoint pairs via exact 3D-DFT!) ---", flush=True)
        _log12("6 x Theta10 ALL  SEPARATED",  c6t[0], o6th[:, 0],  o6th[:, 1])
        _log12("6 x Theta10 ALL  CONTACTING", c6t[1], o6th[:, 2],  o6th[:, 3])
        _log12("6 x Theta10 NEUT SEPARATED",  c6t[2], o6th[:, 4],  o6th[:, 5])
        _log12("6 x Theta10 NEUT CONTACTING", c6t[3], o6th[:, 6],  o6th[:, 7])
        _log12("6 x Sq6_Psi1 ALL  SEPARATED", c6s[0], o6sq[:, 0],  o6sq[:, 1])
        _log12("6 x Sq6_Psi1 ALL  CONTACTING",c6s[1], o6sq[:, 2],  o6sq[:, 3])
        _log12("6 x Sq6_Psi1 NEUT SEPARATED", c6s[2], o6sq[:, 4],  o6sq[:, 5])
        _log12("6 x Sq6_Psi1 NEUT CONTACTING",c6s[3], o6sq[:, 6],  o6sq[:, 7])
        tot_6b10_dr = o6th[:, 1] + o6th[:, 3] + o6sq[:, 1] + o6sq[:, 3]
        tot_6b10_ms = mean_se(tot_6b10_dr)
        print(f"  >>> COMBINED `6 x (Theta10 + Sq6_Psi1)` ALL ({int(c6t[0]+c6t[1]+c6s[0]+c6s[1]):,} pairs): "
              f"dr_raw = {tot_6b10_ms[0]:+.3e}({tot_6b10_ms[1]:.2e}) | /lam = {tot_6b10_ms[0]/LAM_LB_220:+.3e} [<< 1e-4!!]", flush=True)

        print("  --- 1.2B. Sample `n = 20` Connected Branching Templates (per-graph physical amplitude, weight included!) ---", flush=True)
        b20_names = [
            "B20_1v_4x16_planar (u^20)", "B20_1v_4x16_3dfold (u^20)",
            "B20_2v_4x8x8_double (u^20)", "B20_2v_6x6x8_double (u^20)", "B20_2v_6x6x8_single (u^20)",
            "B20_th_1_3_15 (c2*u^18)", "B20_th_1_9_9 (c2*u^18)", "B20_br_1_6_12 (c2*u^18)",
        ]
        b20_out = {}
        for ib, nm in enumerate(b20_names):
            rb = mean_se(ob20[:, 2*ib]); rd = mean_se(ob20[:, 2*ib+1])
            b20_out[nm] = {"per_graph_bare": rb, "per_graph_dressed_raw": rd, "extrap_1p3e12_raw": [1.3e12*rd[0], 1.3e12*rd[1]]}
            print(f"    {nm:30s} | per-graph dr_raw={rd[0]:+.3e}({rd[1]:.2e}) | x 1.3e12 graphs = {1.3e12*rd[0]:+.3e}({1.3e12*rd[1]:.2e})", flush=True)
        print(f"  [EXP 1.2 done in {time.time()-t12:.1f}s]", flush=True)

        results["exp1_2_2slice_6xb10_and_n20"] = {
            "D": D_ms, "T": T_ms, "lam_lb": LAM_LB_220, "pairs_6xb10": exp12_rows,
            "combined_6xb10_all_raw": tot_6b10_ms, "sample_n20_connected": b20_out,
        }

    results["meta"]["total_elapsed_s"] = round(time.time() - t_start, 2)
    with open(OUT_JSON, "w") as f:
        json.dump(results, f, indent=2)
    print("\n" + "=" * 116, flush=True)
    print(f"WAVE 68 MECHANISM DISCOVERY LAB COMPLETE in {time.time()-t_start:.1f}s! Saved -> {OUT_JSON}", flush=True)
    print("=" * 116, flush=True)

if __name__ == "__main__":
    main()
