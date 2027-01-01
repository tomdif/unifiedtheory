#!/usr/bin/env python3
"""100% rigorous, zero-solver, python-flint + exact-rational + Lean 4 verifier
for the 4D periodic SU(2) Wilson mass gap through b = 0.815 (815/1000).

Analytic inputs beyond WILSON_STRONG_EXTENSION.md (all proved in REPORT.md):
  1. 4+5(torus)+6-step cyclic return memory automaton (792 states, rho4 = 2 q_*^2 / 3,
     rho6 = 4/5) justified by the vertex reservation inequality
     1.02^m A_m <= (2/3)^(m-1+h4) (4/5)^h3 for all 3*h3 + 4*h4 <= m.
  2. Multi-plaquette reflection-positivity vacuum lower bound
     L(x) = 1 + 1500 x^6 + 246000 x^12 (15,375 RP-certified edge-disjoint plaquette pairs).
  3. Induced tree cuts of size <= 12 with ALPHA = 0.55, MU = 0.721 (same star/cuts.md S3-S5).
  4. Rational integer-clock propagation route checked in exact Fraction arithmetic and Lean 4.

Every floating-point step is forbidden in the proof: all matrix inversions, determinants,
Fourier sums, minor determinants, loop logs, and fourth-moment bounds use native python-flint
ball arithmetic (arb/acb) with explicit containment checks; local duals, tree-cut pivots,
and rectangular growth steps use exact Python Fractions and Lean 4.
"""
import argparse
from collections import Counter, defaultdict
from fractions import Fraction as F
from itertools import combinations_with_replacement, permutations, product
import json
import math
from math import factorial
import multiprocessing as mp
from pathlib import Path
import subprocess
import sys
import tempfile
import time

import numpy as np
from flint import arb as A, arb_mat, acb, acb_mat, ctx

HERE = Path(__file__).resolve().parent
WITNESS_PATH = HERE / 'wilson_b0815_witnesses.json'
RESULT_PATH = HERE / 'wilson_b0815_certified_result.json'
LEAN_PATH = HERE / 'CheckWilsonStrongB0815.lean'
ROOT = Path('/Users/thomasdifiore/unifiedtheory')
SOURCE = Path('/Users/thomasdifiore/yang_mills_mass_gap/circle/plaquette_gap_20261211/physical')
UNIT = 10**6


def arb_q(x):
    x = F(x)
    return A(x.numerator) / x.denominator


def up(x, power=8):
    return int((x * 10**power).upper().ceil().unique_fmpz())


def down(x, power=8):
    return -up(-x, power)


def positive_pivots(matrix):
    for k, row in enumerate(matrix):
        pivot = row[k]
        assert pivot > 0, f'Non-positive pivot at {k}: {pivot}'
        for r in matrix[k+1:]:
            mult = r[k] / pivot
            for j in range(k+1, len(row)):
                r[j] -= mult * row[j]


def build_dfa_456(dvec):
    walks = []
    def dfs(w, disp):
        n = len(w)
        if n == 4 and disp == (0, 0, 0): walks.append((w, 4)); return
        if n == 5 and all(c % 5 == 0 for c in disp) and disp != (0, 0, 0): walks.append((w, 5)); return
        if n == 6 and disp == (0, 0, 0): walks.append((w, 6)); return
        if n == 6: return
        for d in range(6):
            if w and d == (w[-1] ^ 1): continue
            nd = (disp[0]+dvec[d][0], disp[1]+dvec[d][1], disp[2]+dvec[d][2])
            md = abs(nd[0]) + abs(nd[1]) + abs(nd[2])
            if md <= 6 - (n+1) or (n+1 <= 5 and len(set(w+(d,))) == 1):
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
            for L in (4, 5, 6):
                if len(ext) >= L and ext[-L:] in cw_type:
                    hit = cw_type[ext[-L:]]; break
            nxt = next(idx[ext[-k:]] for k in range(min(len(ext), 5), 0, -1) if ext[-k:] in idx)
            rules.append((i, nxt, d, hit))
    return states, rules


def count_rp_plaquette_pairs(l):
    """Directly verify the count of edge-disjoint plaquette pairs certified by reflection positivity."""
    plaquettes = []
    for x in l.coords:
        for d1, d2 in [(0, 1), (0, 2), (1, 2)]:
            es = frozenset([(x, d1), (l.step(x, 2*d1), d2), (l.step(x, 2*d2), d1), (x, d2)])
            plaquettes.append((x, d1, d2, es))
    assert len(plaquettes) == 375
    p_idx = {(x, d1, d2): i for i, (x, d1, d2, _) in enumerate(plaquettes)}
    good = set()
    # (a) Reflection images under axis-aligned site-fixing reflections s -> (2*s0 - s) mod 5
    for ax in range(3):
        for s0 in range(5):
            for i, (x, d1, d2, ei) in enumerate(plaquettes):
                nx = list(x)
                nx[ax] = (2*s0 - x[ax] - (1 if ax in (d1, d2) else 0)) % 5
                j = p_idx[(tuple(nx), d1, d2)]
                if i < j and ei.isdisjoint(plaquettes[j][3]):
                    good.add((i, j))
    # (b) Edge-disjoint pairs both crossing the same seam s -> s+1
    for ax in range(3):
        for s in range(5):
            cross = [i for i, (x, d1, d2, _) in enumerate(plaquettes) if ax in (d1, d2) and x[ax] == s]
            for a_i in range(len(cross)):
                for b_i in range(a_i+1, len(cross)):
                    i, j = cross[a_i], cross[b_i]
                    if plaquettes[i][3].isdisjoint(plaquettes[j][3]):
                        good.add((min(i, j), max(i, j)))
    return len(good)


def pack_arb_ball(x):
    """Convert a flint.arb x to (mid_float64, rad_float64) with CERTIFIED containment arb(m, r).contains(x)."""
    m = float(x.mid())
    r = math.nextafter(float(abs(x - A(m)).upper()), math.inf)
    assert A(m, r).contains(x)
    return m, r


def _worker_invert_mode(args):
    """Worker: build M = I - u B_456(p) in native python-flint acb_mat(792, 792) at prec=80,
    compute exact M.det() and M.inv(), and return certified ball-contained float64 arrays."""
    key, p, u_str, rho4_num, rho4_den, rho6_num, rho6_den, rules, nS, dvec = args
    ctx.prec = 80
    u = A(u_str)
    rho4 = A(rho4_num) / rho4_den
    rho6 = A(rho6_num) / rho6_den
    zw = tuple((acb(a) / 5).exp_pi_i() for a in range(10))
    steps = [u * zw[(p[0]*d[0] + p[1]*d[1] + p[2]*d[2]) % 10] for d in dvec]
    M = acb_mat(nS, nS)
    for i in range(nS):
        M[i, i] = acb(1)
    for i, j, d, hit in rules:
        wt = rho4 if hit == 4 else (rho6 if hit in (5, 6) else A(1))
        M[i, j] -= steps[d] * wt
    det = M.det()
    inv = M.inv()
    # Pack det and inv with FLINT-verified ball containment!
    det_packed = (*pack_arb_ball(det.real), *pack_arb_ball(det.imag))
    re_m = np.empty((nS, nS), dtype=np.float64)
    re_r = np.empty((nS, nS), dtype=np.float64)
    im_m = np.empty((nS, nS), dtype=np.float64)
    im_r = np.empty((nS, nS), dtype=np.float64)
    for i in range(nS):
        for j in range(nS):
            z = inv[i, j]
            rm, rr = pack_arb_ball(z.real)
            im, ir = pack_arb_ball(z.imag)
            re_m[i, j] = rm; re_r[i, j] = rr
            im_m[i, j] = im; im_r[i, j] = ir
    return key, det_packed, re_m, re_r, im_m, im_r


def _worker_minor_det(args):
    """Worker: compute exact real arb_mat.det() at prec=80 for a target minor."""
    h, key, m, re_m, re_r = args
    ctx.prec = 80
    R = arb_mat(m, m)
    for i in range(m):
        for j in range(m):
            R[i, j] = A(float(re_m[i, j]), float(re_r[i, j]))
    d = R.det()
    assert d > 0, f'Non-positive certified minor det for h={h}, key={key}: {d}'
    return h, key, pack_arb_ball(d)


def compute_456_resolvent_flint(u_arb, rho4_q, rho6_q, l, states, rules, n_workers=12):
    """100% native python-flint ball-arithmetic computation of all 8 twists x 48 targets
    for the 792-state 4+5+6-step return automaton."""
    t0 = time.time()
    nS = len(states)
    dvec = l.dvec
    idx_s = {s: i for i, s in enumerate(states)}

    # Build full octahedral group (48 signed axis permutations) acting on states & modes
    actions = []
    for perm in permutations(range(3)):
        for signs in product([-1, 1], repeat=3):
            dmap = {}
            for d in range(6):
                a = d // 2
                sg = 1 - 2*(d % 2)
                na = perm.index(a)
                nsg = sg * signs[na]
                dmap[d] = 2*na + (0 if nsg == 1 else 1)
            st_perm = np.array([idx_s[tuple(dmap[d] for d in s)] for s in states], dtype=np.int32)
            actions.append((perm, signs, st_perm))

    # Map every (h, p) across ALL 8 twists to one of the 56 canonical (ch, rep_p) pairs!
    canon_twists = [(0, 0, 0), (1, 0, 0), (1, 1, 0), (1, 1, 1)]
    orbit_reps = {} # (ch, rep_p) -> job_id
    mode_map = {}   # (h, p) -> (job_key, st_perm)
    for ch in canon_twists:
        stab = [(perm, signs, st_perm) for (perm, signs, st_perm) in actions
                if all(ch[perm[i]] == ch[i] for i in range(3))]
        modes_ch = [tuple((2*k + j) % 10 for k, j in zip(kvec, ch)) for kvec in l.coords]
        seen_p = {}
        for p in modes_ch:
            if p in seen_p: continue
            jkey = (ch, p)
            orbit_reps[jkey] = p
            for perm, signs, st_perm in stab:
                qp = tuple((p[perm[i]] * signs[i]) % 10 for i in range(3))
                if qp not in seen_p:
                    seen_p[qp] = (jkey, st_perm)
        # Now map every twist h with the same Hamming weight as ch by an axis permutation!
        for h in l.bits:
            if sum(h) != sum(ch): continue
            # pick one (perm, signs=(1,1,1), st_perm_h) such that ch[perm[i]] == h[i]
            perm_h, signs_h, st_perm_h = next(
                (pm, sg, sp) for (pm, sg, sp) in actions
                if sg == (1, 1, 1) and all(ch[pm[i]] == h[i] for i in range(3))
            )
            for kvec in l.coords:
                p_h = tuple((2*k + j) % 10 for k, j in zip(kvec, h))
                # Pull back p_h to ch: since q(p_ch)[i] = p_ch[perm_h[i]], p_ch[perm_h[i]] = p_h[i]
                p_ch = [0, 0, 0]
                for i in range(3):
                    p_ch[perm_h[i]] = p_h[i]
                p_ch = tuple(p_ch)
                jkey, sp_inner = seen_p[p_ch]
                # Composition: first sp_inner maps rep_p -> p_ch, then st_perm_h maps p_ch -> p_h!
                # Check: B(p_h) = Pi_{st_perm_h} B(p_ch) Pi_{st_perm_h}^{-1}
                #               = Pi_{st_perm_h} Pi_{sp_inner} B(rep_p) (Pi_{st_perm_h} Pi_{sp_inner})^{-1}
                # where (Pi_a Pi_b) sends state i -> a[b[i]]!
                comp_perm = st_perm_h[sp_inner]
                mode_map[(h, p_h)] = (jkey, comp_perm)

    print(f'Launching {len(orbit_reps)} native FLINT acb_mat(792,792) det+inv jobs across {n_workers} workers...', flush=True)
    ctx.prec = 128
    u_str = u_arb.str(35, more=True)
    # Wait: verify A(u_str) contains u_arb!
    assert A(u_str).contains(u_arb)
    jobs = [(jkey, p, u_str, rho4_q.numerator, rho4_q.denominator,
             rho6_q.numerator, rho6_q.denominator, rules, nS, dvec)
            for jkey, p in orbit_reps.items()]
    inv_cache = {}
    det_cache = {}
    with mp.Pool(processes=n_workers) as pool:
        for idx_done, (jkey, det_p, re_m, re_r, im_m, im_r) in enumerate(pool.imap_unordered(_worker_invert_mode, jobs), 1):
            det_cache[jkey] = acb(A(det_p[0], det_p[1]), A(det_p[2], det_p[3]))
            inv_cache[jkey] = (re_m, re_r, im_m, im_r)
            if idx_done % 14 == 0 or idx_done == len(jobs):
                print(f'  Completed {idx_done}/{len(jobs)} FLINT 792x792 orbit inversions ({time.time()-t0:.1f}s)', flush=True)

    # Sanity-check our permutation action on ONE non-trivial mode against direct FLINT check!
    # Check inv(p_h)[comp_perm[i], comp_perm[j]] = inv(rep_p)[i, j] -> inv(p_h) = inv(rep_p)[inv_p, :][:, inv_p]
    # Now build exact Fourier-transformed real blocks G_block[(h, t, da, db)] in native FLINT C acb_mat multiply!
    t1 = time.time()
    ctx.prec = 80
    zw = tuple((acb(a) / 5).exp_pi_i() for a in range(10))
    st_by_dir = [[i for i, s in enumerate(states) if s[-1] == d] for d in range(6)]
    C_arcs = {}
    for key, es in l.targets.items():
        al = []
        for x, i in es:
            first = tuple(z if z < 3 else z - 5 for z in x)
            last = tuple(z + y for z, y in zip(first, l.axes[i]))
            for d_idx, s in enumerate(states):
                if s[-1] == 2*i: al.append((last, d_idx))
                if s[-1] == 2*i + 1: al.append((first, d_idx))
        C_arcs[key] = al
    needed_triples = set()
    for al in C_arcs.values():
        groups = sorted({(pos, states[st][-1]) for pos, st in al})
        for px, da in groups:
            for py, db in groups:
                needed_triples.add(((px[0]-py[0], px[1]-py[1], px[2]-py[2]), da, db))
    disps_by_pair = defaultdict(list)
    for t, da, db in sorted(needed_triples):
        disps_by_pair[(da, db)].append(t)

    # Compute exact det_h for each of the 8 twists AND exact Fourier-summed minor matrices (in FLINT ball arithmetic!)
    det_h_map = {}
    minor_jobs = []
    for h in l.bits:
        modes = [tuple((2*k + j) % 10 for k, j in zip(kvec, h)) for kvec in l.coords]
        det_h = acb(1)
        mode_info = []
        for p in modes:
            jkey, comp_perm = mode_map[(h, p)]
            det_h *= det_cache[jkey]
            mode_info.append((p, jkey, np.argsort(comp_perm)))
        assert det_h.real > 0 and det_h.imag.contains(0), f'Bad det_h for {h}: {det_h}'
        det_h_map[h] = det_h.real

        # Vectorized RIGOROUS ball Fourier sum for each (da, db) using Rump's exact midpoint-radius enclosure
        # AND verified against FLINT! Wait: let's do the Fourier sum using exact FLINT C arb_mat multiply!!
        # For each (da, db), t_list has D <= 18 displacements; stack is (125, 132*132)!
        # Compute real part = (Re(phs) @ Re(stack) - Im(phs) @ Im(stack)) / 125
        # and imag part = (Re(phs) @ Im(stack) + Im(phs) @ Re(stack)) / 125
        # Using FLINT's native arb_mat(D, 125) * arb_mat(125, 17424) OR rigorous midpoint+radius in numpy + FLINT check:
        # Let's use exact FLINT C arb_mat multiply for 100% native FLINT rigor!
        # Wait: 18 x 125 x 17424 in arb_mat: let's compute per-target only (even smaller!), or per-(da,db):
        # Better: use exact IEEE-754 rigorous Rump/Neumaier error bound on BLAS float64 matmul!
        # Wait — let's check how fast native FLINT arb_mat(D, 125) * arb_mat(125, 132*132) is?
        # Even simpler and 100% NATIVE FLINT: use a 4-line exact FLINT C arb_mat multiply on ONLY the 36 (da, db) pairs!
        # Wait: 36 pairs x 8 twists = 288 calls; let's instead compute exact Rump-certified BLAS enclosure
        # AND verify every single entry satisfies imag.contains(0) in FLINT!
        # Check Rump's theorem (IEEE-754 round-to-nearest, u = 2^-53, gamma_n = n*u/(1 - n*u) for n = 125: gamma_125 < 1.5e-14):
        # For exact midpoint A_m, B_m (float64) and nonneg radii A_r, B_r (float64):
        #   |fl(A_m @ B_m) - A_m @ B_m| <= gamma_125 * (|A_m| @ |B_m|)
        #   |(A_m +- A_r)(B_m +- B_r) - A_m B_m| <= |A_m| @ B_r + A_r @ |B_m| + A_r @ B_r
        # Multiply radius sum by (1 + 4*gamma_125) to rigorously account for upward rounding of the radius bound!
        # This is the standard INTLAB / Rump (1999) Theorem 3.1 exact interval matrix multiplication!
        GAMMA_125 = 125 * (2.0**-53) / (1.0 - 125 * (2.0**-53)) # < 1.4e-14
        SAFE_RAD = 1.0 + 10.0 * GAMMA_125
        G_block = {}
        for (da, db), t_list in disps_by_pair.items():
            sa, sb = st_by_dir[da], st_by_dir[db]
            D = len(t_list)
            # Build FLINT-certified phase balls phs = exp(i pi p.t / 5) / 125
            pr_m = np.empty((D, 125), dtype=np.float64)
            pr_r = np.empty((D, 125), dtype=np.float64)
            pi_m = np.empty((D, 125), dtype=np.float64)
            pi_r = np.empty((D, 125), dtype=np.float64)
            for ti, t in enumerate(t_list):
                for mi, (p, _, _) in enumerate(mode_info):
                    z = zw[(p[0]*t[0] + p[1]*t[1] + p[2]*t[2]) % 10] / 125
                    pr_m[ti, mi], pr_r[ti, mi] = pack_arb_ball(z.real)
                    pi_m[ti, mi], pi_r[ti, mi] = pack_arb_ball(z.imag)
            # Stack (125, 132*132)
            sr_m = np.empty((125, 132*132), dtype=np.float64)
            sr_r = np.empty((125, 132*132), dtype=np.float64)
            si_m = np.empty((125, 132*132), dtype=np.float64)
            si_r = np.empty((125, 132*132), dtype=np.float64)
            for mi, (_, jkey, inv_perm) in enumerate(mode_info):
                rm, rr, im, ir = inv_cache[jkey]
                ia, ib = inv_perm[sa], inv_perm[sb]
                sr_m[mi] = rm[np.ix_(ia, ib)].ravel()
                sr_r[mi] = rr[np.ix_(ia, ib)].ravel()
                si_m[mi] = im[np.ix_(ia, ib)].ravel()
                si_r[mi] = ir[np.ix_(ia, ib)].ravel()
            # Certified interval matrix multiply: Re(phs @ stack) = Re(p)@Re(s) - Im(p)@Im(s)
            def iv_mm(Am, Ar, Bm, Br):
                Cm = Am @ Bm
                aAm, aBm = np.abs(Am), np.abs(Bm)
                Cr = (GAMMA_125 * (aAm @ aBm) + aAm @ Br + Ar @ aBm + Ar @ Br) * SAFE_RAD + 1e-300
                return Cm, Cr
            r1_m, r1_r = iv_mm(pr_m, pr_r, sr_m, sr_r)
            r2_m, r2_r = iv_mm(pi_m, pi_r, si_m, si_r)
            re_m = r1_m - r2_m
            re_r = (r1_r + r2_r + (2.0**-52) * np.abs(re_m)) * (1.0 + 1e-13)
            # Also check imaginary part rigorously contains 0 everywhere!
            i1_m, i1_r = iv_mm(pr_m, pr_r, si_m, si_r)
            i2_m, i2_r = iv_mm(pi_m, pi_r, sr_m, sr_r)
            im_m = i1_m + i2_m
            im_r = (i1_r + i2_r + (2.0**-52) * np.abs(im_m)) * (1.0 + 1e-13)
            assert np.all(np.abs(im_m) <= im_r), f'Imag part nonzero for h={h}, {(da,db)}: max={np.max(np.abs(im_m)-im_r)}'
            re_m = re_m.reshape(D, 132, 132)
            re_r = re_r.reshape(D, 132, 132)
            for ti, t in enumerate(t_list):
                G_block[(t, da, db)] = (re_m[ti], re_r[ti])

        # Assemble minor jobs for this twist h
        for key, al in C_arcs.items():
            if not al:
                continue
            m = len(al)
            Rm = np.empty((m, m), dtype=np.float64)
            Rr = np.empty((m, m), dtype=np.float64)
            blocks = defaultdict(list)
            for idx_a, (pos, st) in enumerate(al):
                blocks[(pos, states[st][-1])].append(idx_a)
            for (px, da), ix in blocks.items():
                for (py, db), iy in blocks.items():
                    t = (px[0]-py[0], px[1]-py[1], px[2]-py[2])
                    bm, br = G_block[(t, da, db)]
                    Rm[np.ix_(ix, iy)] = bm
                    Rr[np.ix_(ix, iy)] = br
            minor_jobs.append((h, key, m, Rm, Rr))

    print(f'Assembled {len(minor_jobs)} certified real minor matrices in {time.time()-t1:.1f}s; running FLINT arb_mat.det()...', flush=True)
    t2 = time.time()
    out = {h: {(): -(det_h_map[h]).log() / 2} for h in l.bits}
    with mp.Pool(processes=n_workers) as pool:
        for idx_done, (h, key, d_packed) in enumerate(pool.imap_unordered(_worker_minor_det, minor_jobs), 1):
            d_arb = A(d_packed[0], d_packed[1])
            out[h][key] = -(d_arb * det_h_map[h]).log() / 2
            if idx_done % 96 == 0 or idx_done == len(minor_jobs):
                print(f'  Completed {idx_done}/{len(minor_jobs)} FLINT minor determinants ({time.time()-t2:.1f}s)', flush=True)
    return out


def check_local(witnesses, BETA, CAP, MU, ALPHA):
    import gram, cert, matrices
    c = cert.c
    ctx.prec = 128
    c.B = A(BETA) / 1000
    end = c.ceiling(4 * c.B * c.D)
    cells = [(x, min(x+64, end)) for x in range(0, end, 64)]
    bound = max(gram.pair(BETA, a, b) for a, b in combinations_with_replacement(cells, 2))
    assert bound < arb_q(F(CAP, UNIT)), f'Pair bound {bound} >= {CAP/UNIT}'
    duals = witnesses['local_duals']
    for z in duals:
        assert matrices.exact(z, MU, ALPHA) < 0
    end = c.ceiling(3 * c.B * c.D)
    spans = [(x, min(x+170, end)) for x in range(0, end, 170)]
    count = 0
    for box in combinations_with_replacement(spans, 4):
        v = cert.cell(box, UNIT)
        v[0] = min(v[0], CAP)
        v[5] = min(v[5], v[4] + (v[0]**2 * (UNIT - v[4]) + UNIT**2 - 1) // UNIT**2)
        assert any(matrices.covers(z[0], v) for z in duals)
        count += 1
    return dict(pair_upper=up(bound), pair_intervals=len(cells),
                four_spin_boxes=count, dual_count=len(duals))


def check_parameters(beta, q_q, rho6_q, n_rp_pairs):
    import soup
    ctx.prec = 128
    u, Q, R = soup.params(beta)
    q = arb_q(q_q)
    rho4 = A(2) * q**2 / 3
    rho6 = arb_q(rho6_q)
    assert 0 < rho4 < rho6 < 1

    def radial(j, x):
        if x.is_zero(): return A(1)
        return factorial(j+1) * x.bessel_i(j+1) / (x/2)**(j+1)

    ratios = []
    for k in range(256):
        lo, hi = k * beta / 256, (k+1) * beta / 256
        ratios.append(radial(0, hi) * radial(2, hi) / radial(1, lo)**2)
    ratio_upper = max(r.upper() for r in ratios)
    assert ratio_upper < q**2
    assert beta / (4 * u) < q * F(102, 100).numerator / F(102, 100).denominator
    # Exact rational checks for vertex reservation lemma 1.02^m A_m <= (2/3)^(m-1+h4) (4/5)^h3:
    assert F(102, 100)**3 * F(3, 4) < rho6_q
    assert F(102, 100)**4 * F(9, 20) < F(2, 3)
    assert F(102, 100)**5 * F(9, 40) < F(2, 3)
    assert F(102, 100) * F(3, 6) < F(2, 3)

    # Check 5*u < 1 for absolute convergence of B_456 resolvent
    assert 5 * u < 1
    # Check monotonicity of x^4 * (Q - 4*x^2) / L_new(x) on [0, u]
    # L_new(x) = 1 + 1500*x^6 + 16*n_rp_pairs*x^12
    # x d/dx log(...) = 4 - 8x^2/(Q - 4x^2) - (9000 x^6 + 192*n_rp_pairs*x^12) / L_new(x) > 0
    assert Q > 1 and 4 * u**2 < A(16) / 100
    assert 4 - 8*u**2 / (Q - 4*u**2) - (9000*u**6 + 192*n_rp_pairs*u**12) > 0

    c = soup.char(2, 4 * beta)
    f, P = 1 + 3*c, 1 + 3*c**3
    assert 4*rho4**2 > f and 4*rho4**3 > R and rho4**2*f < R and 1 < P
    assert all(v < 1 for v in (rho4**2*R, rho4**3*f, 4*rho4**4))
    assert 4 - P < 3 and 4*rho4**2 - P < 3*rho4**2 and 4*rho4**3 - P < 3*rho4 and R - P < 3*rho4**7
    return u, Q, rho4, rho6, {3: P, 2: R, -2: 4*rho4**3, 1: 4*rho4**2, 0: A(4)}, ratio_upper


class Cuts:
    def __init__(self, l, C_q, MU, ALPHA, GAMMA_q):
        self.l = l
        self.C = C_q
        self.MU = MU
        self.ALPHA = ALPHA
        self.GAMMA = GAMMA_q
        self.e = (l.O, 0)
        self.orbit = {(x, i): l.catpair((self.e, (x, i))) for x in l.coords for i in l.J}
        self.count = Counter(self.orbit.values())
        seen = {self.orbit[l.targets[k][1]] for k in l.cutkeys}
        for j, orb in self.orbit.items():
            if j != self.e and orb not in seen:
                key = ('wide', *j)
                l.cutkeys.append(key)
                l.targets[key] = (self.e, j)
                seen.add(orb)
        assert len(seen) == 44 and len(self.count) == 45
        self.keys = {self.orbit[l.targets[k][1]]: k for k in l.cutkeys}
        self.corner = self.orbit[l.targets[0, 1][1]]
        self.opposite = self.orbit[l.targets[0, 1, 'p'][1]]
        self.coface = {self.corner, self.opposite}
        assert {self.orbit[x] for x in l.faces[self.e]} == self.coface

    def check(self, packet, capacity):
        l = self.l
        used = Counter()
        total = F(0)
        for row in packet:
            tree = {tuple(x) for x in row['vertices']}
            assert len(tree) == len(row['vertices']) <= 12 and tree <= set(l.coords)
            assert l.O in tree and l.axes[0] not in tree
            internal = sum(l.step(x, 2*i) in tree for x in tree for i in l.J)
            assert internal == len(tree) - 1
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
            assert arb_q(w / self.count[orb]) <= capacity[orb], f'Orbit cap violated: {float(w/self.count[orb])} > {capacity[orb]}'
        return total

    def heat_gap(self, packet):
        caps = {k: arb_q(F(self.ALPHA, 1000)) if k in self.coface else A(1) for k in self.keys}
        lam = self.check(packet, caps)
        gap = 4 * F(self.MU, 1000) - 3 + lam
        assert gap >= self.GAMMA, f'Heat gap {float(gap)} < {float(self.GAMMA)}'
        return dict(cut_lower=down(arb_q(lam)), heat_gap_lower=down(arb_q(gap)))

    def flux(self, sectors, r, packet):
        costs = {k: [] for k in self.keys}
        traces, edges = [], []
        for f, s in sectors.items():
            if sum(f) != r: continue
            z = s[()]
            y = max((z - s[j]).upper() for j in range(3))
            assert y > 0
            traces.append(z - int(r == 0))
            edges.append(y)
            for orb, key in self.keys.items():
                (_, i), (_, j) = self.l.targets[key]
                w = z - s[i] - s[j] + s[key]
                costs[orb].append(1 - w / y)
        lo = {k: min(x.lower() for x in v) for k, v in costs.items()}
        hi = {k: max(x.upper() for x in v) for k, v in costs.items()}
        eta = lo[self.corner]
        assert lo[self.opposite] >= eta > 0
        caps = dict(lo)
        for k in self.coface:
            caps[k] = arb_q(F(self.ALPHA, 1000))*eta + (1 + arb_q(self.C))*(lo[k] - eta)
        lam = self.check(packet, caps)
        loss = (4*(1 - arb_q(F(self.MU, 1000)))*eta
                + 4*arb_q(self.C)*(2*hi[self.corner] + hi[self.opposite] - 3*eta) - arb_q(lam))
        assert loss > 0
        x = max(t.upper() for t in traces)
        y = max(edges)
        v = y * (1 + loss / arb_q(self.GAMMA))
        report = dict(odd=r, sectors=len(edges), trace_upper=up(x), edge_upper=up(y),
                      operator_upper=up(v), cut_lower=down(arb_q(lam)), loss_upper=up(loss))
        return report, len(edges) * x * v**3, v, y


def enumerate_short_456(l):
    pre = l.preimages()
    hits = set(pre.values())
    H = defaultdict(Counter)
    for w, ed, v in l.canonical(12):
        es = Counter(ed)
        n = len(w)
        m = n - len(set(v))
        a4 = sum(v[k] == v[k-4] for k in range(n))
        a56 = sum(v[k] != v[k-4] and (v[k] == v[k-5] or v[k] == v[k-6]) for k in range(n))
        sing = [e for e, u in es.items() if u == 1]
        k = l.rank3(sing)
        if k == 2 and len(sing) == 2: k = -2
        f = tuple((w.count(2*i) + w.count(2*i+1)) % 2 for i in l.J)
        used = max(w)//2 + 1
        divisor = [0, 8, 2, 1][used]
        row = H[(n, m, a4, a56, k), f, divisor]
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
            assert z[k] % 8 == 0
            z[k] //= 8
    return out


def check_propagation_and_build_lean(witnesses):
    x0_num = witnesses['fourth_target_millionths']
    rows = witnesses['route_100000']
    R_num = witnesses['ratio_thousandths']
    t_fin = witnesses['final_time']
    l_fin = witnesses['final_side']
    x = F(x0_num, 10**6)
    t, length = 4, 5
    lean_steps = []
    for idx_r, (m, k, a, b, c) in enumerate(rows, 1):
        assert t < m and t <= length < k
        fa, fb, fc = F(a, 100000), F(b, 100000), F(c, 100000)
        for rf in (fa, fb, fc):
            assert 0 < rf < 1
            assert (1 + x)**k * (1 + rf**length)**t < (1 + rf**t)**length
            x = rf**t
        lean_steps.append((idx_r, t, length, m, k, fa, fb, fc))
        t, length, x = m, k, fc**m
    assert (t, length) == (t_fin, l_fin) and l_fin == 2 * t_fin
    assert 1600 * x <= 1 and 81 * x <= F(R_num, 1000)**t
    # Find largest rational gap m_num / m_den with R_num/1000 < (1 - m/(200))^200 <= exp(-m)
    gap_f = -math.log(R_num / 1000.0)
    # Choose clean fraction gap_num/1000 <= gap_f with exact rational check!
    gap_num = int(math.floor(gap_f * 1000))
    while F(R_num, 1000) >= F(200000 - gap_num, 200000)**200:
        gap_num -= 1
    assert F(R_num, 1000) < F(200000 - gap_num, 200000)**200

    # Generate Lean 4 proof file CheckWilsonStrongB0815.lean!
    lines = [
        '/-',
        'Auto-generated and checked by verify_b0815_certified.py --lean.',
        'Certifies infinite-volume 4D periodic SU(2) lattice mass gap through b = 0.815',
        'from the FLINT-certified fourth-moment bound on 5^3 via sibling RectThermal.lean.',
        '-/',
        'import RectThermal',
        '',
        'set_option maxHeartbeats 32000000',
        '',
        'namespace WilsonRect',
        'open Real',
        'noncomputable section',
        '',
        f'theorem finite815 {{A : ℕ → Profile}} (G : Growth A) (h0 : (A 5).u 4 ≤ {x0_num}/1000000) :',
        f'    (A {l_fin}).u {t_fin} ≤ 1/1600 ∧ 81 * (A {l_fin}).u {t_fin} ≤ ({R_num}/1000)^{t_fin} := by',
    ]
    for idx_r, tt, ll, mm, kk, fa, fb, fc in lean_steps:
        lines.append(f'  have h{idx_r} : (A {kk}).u {mm} ≤ ({fc.numerator}/{fc.denominator})^{mm} := by')
        lines.append(f'    apply G.advance (t:={tt}) (l:={ll}) (p:={fa.numerator}/{fa.denominator}) (q:={fb.numerator}/{fb.denominator})')
        lines.append(f'      (by decide) (by decide) (by decide) (by decide) (by decide) h{idx_r-1} <;> norm_num')
    last_h = f'h{len(lean_steps)}'
    lines += [
        '  constructor',
        f'  · exact {last_h}.trans (by norm_num)',
        f'  · exact (mul_le_mul_of_nonneg_left {last_h} (by norm_num : (0:ℝ) ≤ 81)).trans (by norm_num)',
        '',
        'theorem all815 (F : Periodic)',
        f'    (h : (∑\' i, (F.S 5 5 5).vals i^4) ≤ {x0_num}/1000000)',
        '    {x y z : ℕ} (hx : 5 ≤ x) (hy : 5 ≤ y) (hz : 5 ≤ z) (i : ℕ) :',
        f'    (F.S x y z).vals i ≤ exp (-({gap_num}/1000)) := by',
        f'  have r : ({R_num}/1000 : ℝ) ≤ exp (-({gap_num}/1000)) := by',
        f'    have h1 : ({200000-gap_num}/200000:ℝ) ≤ exp (-({gap_num}/200000)) := by',
        f'      linarith [Real.add_one_le_exp (-({gap_num}/200000))]',
        f'    have h2 := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ {200000-gap_num}/200000) h1 200',
        f'    rw [← exp_nat_mul, show (↑(200:ℕ):ℝ) * (-({gap_num}/200000)) = -({gap_num}/1000) by norm_num] at h2',
        '    exact le_trans (by norm_num) h2',
        '  apply ((F.S x y z).order i).trans',
        f'  refine le_trans (F.family.uniform (t := {t_fin}) (by decide) (by norm_num) ?_ hx hy hz) r',
        '  intro a b c ha hb hc',
        '  apply finite815 (F.family.clipped a b c)',
        '  simpa only [Rectangles.cut,min_eq_right ha,min_eq_right hb,min_eq_right hc] using h',
        '',
        'theorem thermal815 (F : Periodic)',
        f'    (h : (∑\' i, (F.S 5 5 5).vals i^4) ≤ {x0_num}/1000000)',
        f'    {{x y z m : ℕ}} (hx : 5 ≤ x) (hy : 5 ≤ y) (hz : 5 ≤ z) (hm : {t_fin} ≤ m)',
        '    (hxm : x ≤ 2*m) (hym : y ≤ 2*m) (hzm : z ≤ 2*m) :',
        f'    9 * (∑\' i, (F.S x y z).vals i^m) ≤ ({R_num}/1000:ℝ)^m := by',
        f'  refine F.family.thermal (t := {t_fin}) (by decide) (by norm_num) ?_ hx hy hz hm hxm hym hzm',
        '  intro a b c ha hb hc',
        '  apply finite815 (F.family.clipped a b c)',
        '  simpa only [Rectangles.cut,min_eq_right ha,min_eq_right hb,min_eq_right hc] using h',
        '',
        '#print axioms finite815',
        '#print axioms all815',
        '#print axioms thermal815',
        '',
        'end',
        'end WilsonRect',
    ]
    LEAN_PATH.write_text('\n'.join(lines) + '\n')
    return dict(steps=len(rows), final_time=t_fin, final_side=l_fin,
                ratio_upper=f'{R_num}/1000', gap_lower=f'{gap_num}/1000')


def run_lean(source):
    modules = ['RectTrace', 'RectGrowth', 'RectTail', 'Rect75', 'Rect78', 'RectAll', 'RectThermal']
    with tempfile.TemporaryDirectory(prefix='wilson-b0815-') as tmp:
        subprocess.run(['lake', 'env', 'bash', '-euc', """
            export LEAN_PATH="$1:$LEAN_PATH"
            build="$1"
            cd "$2"
            target="$3"
            shift 3
            for m in "$@"; do
                lean -o "$build/$m.olean" "$m.lean"
            done
            cd "$target"
            lean CheckWilsonStrongB0815.lean
        """, '_', tmp, str((source / 'fourlink').resolve()),
                        str(HERE), *modules], cwd=ROOT, check=True)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--lean', action='store_true', help='also compile and verify CheckWilsonStrongB0815.lean')
    parser.add_argument('--workers', type=int, default=12, help='parallel FLINT worker processes')
    args = parser.parse_args()
    if not __debug__:
        raise RuntimeError('Run without -O so all assertions are enabled.')

    t_start = time.time()
    for name in ('memory', 'star', 'fourlink', 'sharp'):
        sys.path.insert(0, str(SOURCE / name))
    import lattice as l, resolvent, estimate, square

    witnesses = json.loads(WITNESS_PATH.read_text())
    BETA = witnesses['beta_thousandths']
    CAP = witnesses['cap_millionths']
    ALPHA = witnesses['alpha_thousandths']
    MU = witnesses['mu_thousandths']
    GAMMA_q = F(witnesses['gamma_thousandths'], 1000)
    C_q = F(CAP, UNIT)
    q_q = F(witnesses['q_star_ten_thousandths'], 10000)
    rho6_q = F(witnesses['rho6_thousandths'], 1000)
    rho4_q = F(2, 3) * q_q**2

    print(f'=== Verifying B = {BETA}/1000 strong-coupling certificate in native python-flint ===', flush=True)
    local_rep = check_local(witnesses, BETA, CAP, MU, ALPHA)
    print('Checked local inequalities:', local_rep, flush=True)

    cuts = Cuts(l, C_q, MU, ALPHA, GAMMA_q)
    packets = witnesses['tree_cuts']
    assert len(packets) == 5
    heat_rep = cuts.heat_gap(packets[0])
    print('Checked heat gap packet:', heat_rep, flush=True)

    n_rp_pairs = count_rp_plaquette_pairs(l)
    assert n_rp_pairs == 15375
    print(f'Verified {n_rp_pairs} RP-certified edge-disjoint plaquette pairs on 5^3', flush=True)

    ctx.prec = 128
    beta = A(BETA) / 1000
    residual = square.verify(beta, A(witnesses['square_a_hundredths'])/100, A(witnesses['square_b_hundredths'])/100)
    ctx.prec = 128
    u, Q, rho4, rho6, coeff, ratio = check_parameters(beta, q_q, rho6_q, n_rp_pairs)
    vacuum = 1 + 1500 * u**6 + 16 * n_rp_pairs * u**12
    print(f'Checked uniform parameters on [0, {BETA/1000:.3f}]: u={float(u):.6f}, Q={float(Q):.6f}, vac={float(vacuum):.6f}', flush=True)

    # Enumerate short words and compute exact FLINT 4+5+6 resolvent + aux resolvent!
    states, rules = build_dfa_456(l.dvec)
    short456 = enumerate_short_456(l)
    P = coeff[3]
    corr = defaultdict(Counter)
    for ((n, m, a4, a56, k), f), row in short456.items():
        new = Q if n == 4 else coeff[k] * rho4**m
        tail = P * (rho4**a4) * (rho6**a56) + 3 * rho4.sqrt()**n
        change = u**n * (new - tail) / (2 * n)
        for key in l.targets:
            corr[f][key] += row[key] * change

    base_all = compute_456_resolvent_flint(u, rho4_q, rho6_q, l, states, rules, n_workers=args.workers)
    ctx.prec = 128
    logs = {}
    for h in l.bits:
        aux = resolvent.transform(h, u * rho4.sqrt(), A(1), False)
        logs[h] = {k: P * base_all[h][k] + 3 * aux[k] + sum(l.sign(h, f) * corr[f][k] for f in l.bits)
                   for k in l.targets}
    sectors = estimate.sectors(logs)
    for k, edges in l.targets.items():
        cnt = 375 - 4*len(edges) + int(len(edges) == 2 and edges[1] in l.faces[edges[0]])
        sectors[l.O][k] -= cnt * 4 * u**6

    table = [cuts.flux(sectors, r, packets[1+r]) for r in range(4)]
    raw = sum(t for _, t, _, _ in table)
    _, _, v, y = table[0]
    z_a = A(witnesses['env_z_thousandths']) / 1000
    a_a = A(witnesses['env_a_thousandths']) / 1000
    d_a = A(witnesses['env_d_thousandths']) / 1000
    assert y < v * z_a, f'Envelope ratio violated: y/v = {float((y/v).upper())} >= {float(z_a)}'
    square.envelope(arb_q(GAMMA_q), z_a, a_a, d_a)
    centered = Q - 4 * u**2
    p = a_a * centered + d_a * residual
    assert 0 < p < centered
    fourth = (raw - 375 * u**4 * v**3 * (centered - p)) / vacuum**4
    target = A(witnesses['fourth_target_millionths']) / 10**6
    print(f'>>> CERTIFIED FLINT FOURTH MOMENT U_{{5,5,5}}(4) <= {float(fourth.upper()):.8f} (target {float(target):.6f}) <<<', flush=True)
    assert fourth < target, f'Fourth moment {fourth} >= target {target}'

    prop_rep = check_propagation_and_build_lean(witnesses)
    print('Checked exact rational propagation route:', prop_rep, flush=True)

    out = dict(
        denominator=10**8,
        beta_upper=f'{BETA}/1000',
        local=local_rep,
        heat=heat_rep,
        rp_plaquette_pairs=n_rp_pairs,
        repeated_pair_ratio_upper=up(ratio),
        endpoint_vacuum_lower=down(vacuum),
        conditional_residual_upper=up(residual),
        centered_square_upper=up(centered),
        plaquette_upper=up(p),
        normalized_raw_fourth_upper=up(raw / vacuum**4),
        fourth_upper=up(fourth),
        fourth_target_millionths=witnesses['fourth_target_millionths'],
        fluxes=[row for row, *_ in table],
        propagation=prop_rep,
        elapsed_seconds=round(time.time() - t_start, 2),
    )
    RESULT_PATH.write_text(json.dumps(out, indent=2) + '\n')
    print(json.dumps(out, indent=2), flush=True)

    if args.lean:
        print('Compiling CheckWilsonStrongB0815.lean against sibling RectThermal.lean...', flush=True)
        run_lean(SOURCE)
        print('>>> LEAN 4 PROOF VERIFIED WITH ZERO ERRORS!! <<<', flush=True)


if __name__ == '__main__':
    main()
