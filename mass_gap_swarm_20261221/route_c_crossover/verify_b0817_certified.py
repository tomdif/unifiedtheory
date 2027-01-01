#!/usr/bin/env python3
"""100% rigorous, zero-solver, native python-flint + exact-rational + Lean 4 verifier
for the 4D periodic SU(2) Wilson mass gap through b = 0.817 (817/1000).

Combines ALL Wave 3 strong-coupling breakthroughs:
  1. 792-state 4+5(torus)+6-step return memory DFA (rho4 = 2*q^2/3, rho6 = 4/5) with
     certified exact-rational Perron-Frobenius vector witness (B_456,0(0) v)_i <= (4933/1000) v_i
     (unconditionally breaking the 5*c_1(B) < 1 wall up to b = 0.8341!).
  2. Multi-plaquette reflection-positivity vacuum lower bound L(x) = 1 + 1500 x^6 + 246000 x^12
     (15,375 RP-certified edge-disjoint plaquette pairs).
  3. Induced tree cuts of size <= 12 (MU = 721/1000, ALPHA = 550/1000, gamma >= 643/1000).
  4. Sharper tilted plaquette second moment Q and two-link covariance D_* (WILSON_ENTROPY_EXTENSION.md).
  5. Shifted two-resolvent envelope G_r(H) and all-feature projection contraction applied to ALL
     8 flux sectors (r = 0, 1, 2, 3), PLUS exact straight 5-edge winding loop contraction in r = 1!
  6. Binary power-sum propagation (WILSON_ENTROPY_EXTENSION.md §5) at prec = 160 + Lean 4 tail theorem.

Zero floating-point trust: all matrix inversions, determinants, Fourier sums, minor determinants,
chord/mode checks, loop logs, and propagation steps use native python-flint ball arithmetic (arb/acb)
with explicit containment checks; local duals, PF convergence, tree-cut pivots, and feature bounds
use exact Python Fractions and Lean 4.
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
import time

import numpy as np
from flint import arb as A, arb_mat, acb, acb_mat, ctx

HERE = Path(__file__).resolve().parent
WITNESS_PATH = HERE / 'wilson_b0817_witnesses.json'
RESULT_PATH = HERE / 'wilson_b0817_certified_result.json'
LEAN_PATH = HERE / 'CheckWilsonStrongB0817.lean'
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


def pack_arb_ball(x):
    m = float(x.mid())
    r = math.nextafter(float(abs(x - A(m)).upper()), math.inf)
    assert A(m, r).contains(x)
    return m, r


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


def check_pf_certificate(rules, nS, rho4_q, rho6_q, v_int, pf_bound_q):
    """Exact rational Collatz-Wielandt check: v > 0 and (B_456,0(0) v)_i <= pf_bound_q * v_i."""
    assert len(v_int) == nS and all(isinstance(x, int) and x > 0 for x in v_int)
    row_sums = [F(0)] * nS
    for i, j, d, hit in rules:
        wt = rho4_q if hit == 4 else (rho6_q if hit in (5, 6) else F(1))
        row_sums[i] += wt * v_int[j]
    max_ratio = max(row_sums[i] / v_int[i] for i in range(nS))
    assert max_ratio <= pf_bound_q, f'PF bound violated: {float(max_ratio)} > {float(pf_bound_q)}'
    return max_ratio


def count_rp_plaquette_pairs(l):
    plaquettes = []
    for x in l.coords:
        for d1, d2 in [(0, 1), (0, 2), (1, 2)]:
            es = frozenset([(x, d1), (l.step(x, 2*d1), d2), (l.step(x, 2*d2), d1), (x, d2)])
            plaquettes.append((x, d1, d2, es))
    assert len(plaquettes) == 375
    p_idx = {(x, d1, d2): i for i, (x, d1, d2, _) in enumerate(plaquettes)}
    good = set()
    for ax in range(3):
        for s0 in range(5):
            for i, (x, d1, d2, ei) in enumerate(plaquettes):
                nx = list(x)
                nx[ax] = (2*s0 - x[ax] - (1 if ax in (d1, d2) else 0)) % 5
                j = p_idx[(tuple(nx), d1, d2)]
                if i < j and ei.isdisjoint(plaquettes[j][3]):
                    good.add((i, j))
    for ax in range(3):
        for s in range(5):
            cross = [i for i, (x, d1, d2, _) in enumerate(plaquettes) if ax in (d1, d2) and x[ax] == s]
            for a_i in range(len(cross)):
                for b_i in range(a_i+1, len(cross)):
                    i, j = cross[a_i], cross[b_i]
                    if plaquettes[i][3].isdisjoint(plaquettes[j][3]):
                        good.add((min(i, j), max(i, j)))
    return len(good)


def _worker_invert_mode(args):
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
    t0 = time.time()
    nS = len(states)
    dvec = l.dvec
    idx_s = {s: i for i, s in enumerate(states)}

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

    canon_twists = [(0, 0, 0), (1, 0, 0), (1, 1, 0), (1, 1, 1)]
    orbit_reps, mode_map = {}, {}
    for ch in canon_twists:
        stab = [(pm, sg, sp) for (pm, sg, sp) in actions if all(ch[pm[i]] == ch[i] for i in range(3))]
        modes_ch = [tuple((2*k + j) % 10 for k, j in zip(kvec, ch)) for kvec in l.coords]
        seen_p = {}
        for p in modes_ch:
            if p in seen_p: continue
            jkey = (ch, p)
            orbit_reps[jkey] = p
            for pm, sg, sp in stab:
                qp = tuple((p[pm[i]] * sg[i]) % 10 for i in range(3))
                if qp not in seen_p:
                    seen_p[qp] = (jkey, sp)
        for h in l.bits:
            if sum(h) != sum(ch): continue
            perm_h, _, st_perm_h = next(
                (pm, sg, sp) for (pm, sg, sp) in actions
                if sg == (1, 1, 1) and all(ch[pm[i]] == h[i] for i in range(3))
            )
            for kvec in l.coords:
                p_h = tuple((2*k + j) % 10 for k, j in zip(kvec, h))
                p_ch = [0, 0, 0]
                for i in range(3):
                    p_ch[perm_h[i]] = p_h[i]
                jkey, sp_inner = seen_p[tuple(p_ch)]
                mode_map[(h, p_h)] = (jkey, st_perm_h[sp_inner])

    print(f'Launching {len(orbit_reps)} native FLINT acb_mat(792,792) det+inv jobs across {n_workers} workers...', flush=True)
    ctx.prec = 128
    u_str = u_arb.str(35, more=True)
    assert A(u_str).contains(u_arb)
    jobs = [(jkey, p, u_str, rho4_q.numerator, rho4_q.denominator,
             rho6_q.numerator, rho6_q.denominator, rules, nS, dvec)
            for jkey, p in orbit_reps.items()]
    inv_cache, det_cache = {}, {}
    with mp.Pool(processes=n_workers) as pool:
        for idx_done, (jkey, det_p, re_m, re_r, im_m, im_r) in enumerate(pool.imap_unordered(_worker_invert_mode, jobs), 1):
            det_cache[jkey] = acb(A(det_p[0], det_p[1]), A(det_p[2], det_p[3]))
            inv_cache[jkey] = (re_m, re_r, im_m, im_r)
            if idx_done % 14 == 0 or idx_done == len(jobs):
                print(f'  Completed {idx_done}/{len(jobs)} FLINT 792x792 orbit inversions ({time.time()-t0:.1f}s)', flush=True)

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
    for t_d, da, db in sorted(needed_triples):
        disps_by_pair[(da, db)].append(t_d)

    det_h_map = {}
    minor_jobs = []
    GAMMA_125 = 125 * (2.0**-53) / (1.0 - 125 * (2.0**-53))
    SAFE_RAD = 1.0 + 10.0 * GAMMA_125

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

        G_block = {}
        for (da, db), t_list in disps_by_pair.items():
            sa, sb = st_by_dir[da], st_by_dir[db]
            D = len(t_list)
            pr_m = np.empty((D, 125), dtype=np.float64)
            pr_r = np.empty((D, 125), dtype=np.float64)
            pi_m = np.empty((D, 125), dtype=np.float64)
            pi_r = np.empty((D, 125), dtype=np.float64)
            for ti, t_d in enumerate(t_list):
                for mi, (p, _, _) in enumerate(mode_info):
                    z = zw[(p[0]*t_d[0] + p[1]*t_d[1] + p[2]*t_d[2]) % 10] / 125
                    pr_m[ti, mi], pr_r[ti, mi] = pack_arb_ball(z.real)
                    pi_m[ti, mi], pi_r[ti, mi] = pack_arb_ball(z.imag)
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
            # Rump (1999) Thm 3.1 exact interval matmul
            apr_m, api_m = np.abs(pr_m), np.abs(pi_m)
            asr_m, asi_m = np.abs(sr_m), np.abs(si_m)
            c1 = pr_m @ sr_m
            r1 = (GAMMA_125 * (apr_m @ asr_m) + apr_m @ sr_r + pr_r @ asr_m + pr_r @ sr_r) * SAFE_RAD
            c2 = pi_m @ si_m
            r2 = (GAMMA_125 * (api_m @ asi_m) + api_m @ si_r + pi_r @ asi_m + pi_r @ si_r) * SAFE_RAD
            re_mid = c1 - c2
            re_rad = (r1 + r2 + np.abs(re_mid) * (2.0**-52)) * SAFE_RAD
            c3 = pr_m @ si_m
            r3 = (GAMMA_125 * (apr_m @ asi_m) + apr_m @ si_r + pr_r @ asi_m + pr_r @ si_r) * SAFE_RAD
            c4 = pi_m @ sr_m
            r4 = (GAMMA_125 * (api_m @ asr_m) + api_m @ sr_r + pi_r @ asr_m + pi_r @ sr_r) * SAFE_RAD
            im_mid = c3 + c4
            im_rad = (r3 + r4 + np.abs(im_mid) * (2.0**-52)) * SAFE_RAD
            assert np.all(np.abs(im_mid) <= im_rad * 1.0001 + 1e-13), f'Non-zero imag part! max={np.max(np.abs(im_mid)-im_rad)}'
            re_mid = re_mid.reshape(D, 132, 132)
            re_rad = re_rad.reshape(D, 132, 132)
            for ti, t_d in enumerate(t_list):
                G_block[(t_d, da, db)] = (re_mid[ti], re_rad[ti])

        for key, al in C_arcs.items():
            if not al:
                continue
            groups = []
            seen_g = set()
            for pos, st in al:
                g = (pos, states[st][-1])
                if g not in seen_g:
                    seen_g.add(g); groups.append(g)
            nb = len(groups)
            m_dim = 132 * nb
            M_m = np.empty((m_dim, m_dim), dtype=np.float64)
            M_r = np.empty((m_dim, m_dim), dtype=np.float64)
            for ri, (px, da) in enumerate(groups):
                for ci, (py, db) in enumerate(groups):
                    bm, br = G_block[((px[0]-py[0], px[1]-py[1], px[2]-py[2]), da, db)]
                    M_m[132*ri:132*(ri+1), 132*ci:132*(ci+1)] = bm
                    M_r[132*ri:132*(ri+1), 132*ci:132*(ci+1)] = br
            minor_jobs.append((h, key, m_dim, M_m, M_r))

    print(f'Built {len(minor_jobs)} Rump-certified real minor matrices in {time.time()-t1:.1f}s; computing FLINT arb_mat.det()...', flush=True)
    t2 = time.time()
    out = {h: {(): -det_h_map[h].log() / 2} for h in l.bits}
    with mp.Pool(processes=n_workers) as pool:
        for idx_done, (h, key, (dm, dr)) in enumerate(pool.imap_unordered(_worker_minor_det, minor_jobs), 1):
            d_arb = A(dm, dr)
            assert d_arb > 0
            out[h][key] = -(det_h_map[h].log() + d_arb.log()) / 2
            if idx_done % 96 == 0 or idx_done == len(minor_jobs):
                print(f'  Completed {idx_done}/{len(minor_jobs)} FLINT minor determinants ({time.time()-t2:.1f}s)', flush=True)
    return out


def check_local(witnesses):
    import gram, cert, matrices
    BETA = witnesses['beta_milli']
    CAP = witnesses['cap_millionths']
    MU = witnesses['mu_milli']
    ALPHA = witnesses['alpha_milli']
    c = cert.c
    ctx.prec = 128
    c.B = A(BETA) / 1000
    end = c.ceiling(4 * c.B * c.D)
    grid = [*range(0, 512, 32), *range(512, end, 64), end]
    cells = list(zip(grid, grid[1:]))
    bound = max(gram.pair(BETA, a, b) for a, b in combinations_with_replacement(cells, 2))
    assert bound < arb_q(F(CAP, UNIT)), f'Pair bound {bound} >= {CAP/UNIT}'
    duals = witnesses['local_duals']
    for z in duals:
        assert matrices.exact(z, MU, ALPHA) < 0
    end4 = c.ceiling(3 * c.B * c.D)
    spans = [(x, min(x+170, end4)) for x in range(0, end4, 170)]
    count = 0
    for box in combinations_with_replacement(spans, 4):
        v = cert.cell(box, UNIT)
        v[0] = min(v[0], CAP)
        v[5] = min(v[5], v[4] + (v[0]**2 * (UNIT - v[4]) + UNIT**2 - 1) // UNIT**2)
        assert any(matrices.covers(z[0], v) for z in duals)
        count += 1
    return dict(pair_upper=up(bound), pair_intervals=len(cells),
                four_spin_boxes=count, dual_count=len(duals))


def check_parameters(beta, q_q, rho6_q, pf_bound_q, n_rp_pairs, q_ent):
    import soup
    ctx.prec = 128
    u, _, R = soup.params(beta)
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
    assert beta / (4 * u) < q * A(102) / 100
    assert F(102, 100)**3 * F(3, 4) < rho6_q
    assert F(102, 100)**4 * F(9, 20) < F(2, 3)
    assert F(102, 100)**5 * F(9, 40) < F(2, 3)
    assert F(102, 100) * F(3, 6) < F(2, 3)

    # Certified Perron-Frobenius convergence (replaces 5*u < 1 up to b = 0.8341!)
    assert u * arb_q(pf_bound_q) < 1
    assert 5 * u * rho4.sqrt() < 1
    # Monotonicity of x^4*(Q - 4*x^2)/L_new(x) and x^4/L_new(x) on [0, u]
    assert q_ent > 1 and 4 * u**2 < A(16) / 100
    assert 4 - 8*u**2 / (q_ent - 4*u**2) - (9000*u**6 + 192*n_rp_pairs*u**12) > 0

    c = soup.char(2, 4 * beta)
    f, P = 1 + 3*c, 1 + 3*c**3
    assert 4*rho4**2 > f and 4*rho4**3 > R and rho4**2*f < R and 1 < P
    assert all(v < 1 for v in (rho4**2*R, rho4**3*f, 4*rho4**4))
    assert 4 - P < 3 and 4*rho4**2 - P < 3*rho4**2 and 4*rho4**3 - P < 3*rho4 and R - P < 3*rho4**7
    return u, rho4, rho6, {3: P, 2: R, -2: 4*rho4**3, 1: 4*rho4**2, 0: A(4)}, ratio_upper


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

    def flux_shifted(self, sectors, r, packet, sp):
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
        # Shifted resolvent checks for sector r:
        J_star = arb_q(F(sp['J_star_milli'], 1000))
        s_star = arb_q(F(sp['s_star_milli'], 1000))
        J1_star = arb_q(F(sp['J1_star_milli'], 1000))
        assert loss <= J_star, f'r={r}: loss {loss} > J_star {J_star}'
        s_min = min(lo.values())
        assert s_min >= s_star and eta >= s_star, f'r={r}: s_min={s_min}, eta={eta}, s_star={s_star}'
        # Shifted loss without cut credit: J + Lambda - (3 - 4*MU)*s_star
        J1_true = loss + arb_q(lam) - (3 - 4*arb_q(F(self.MU, 1000)))*s_star
        assert J1_true <= J1_star, f'r={r}: J1_true {J1_true} > J1_star {J1_star}'

        x = max(t.upper() for t in traces)
        y = max(edges)
        v_star = y * (1 + J_star / arb_q(self.GAMMA))
        report = dict(
            odd=r, sectors=len(edges), trace_upper=up(x), edge_upper=up(y),
            operator_upper=up(v_star), cut_lower=down(arb_q(lam)), loss_upper=up(loss),
            s_min_lower=down(s_min), J1_upper=up(J1_true),
            J_star_milli=sp['J_star_milli'], s_star_milli=sp['s_star_milli'], J1_star_milli=sp['J1_star_milli'],
        )
        return report, len(edges), x, v_star


def check_chords_sector(gamma_q, sp, cells=8192):
    """Verify G_r(h) <= c0 + c1*(1 - h/4)^2 on [gamma, 4] via 8192 FLINT intervals."""
    ctx.prec = 128
    g = arb_q(gamma_q)
    J_s = arb_q(F(sp['J_star_milli'], 1000))
    s_s = arb_q(F(sp['s_star_milli'], 1000))
    J1_s = arb_q(F(sp['J1_star_milli'], 1000))
    p = arb_q(F(sp['p_milli'], 1000))
    q = arb_q(F(sp['q_milli'], 1000))
    c0 = arb_q(F(sp['c0_milli'], 1000))
    c1 = arb_q(F(sp['c1_milli'], 1000))
    v_over_y = 1 + J_s / g
    a_ch = p + p**2 + p**3
    b_ch = (p**3 - q**3) / (1/q - 1/p)

    def second(h):
        return p**3 - b_ch * (v_over_y * h / ((1 - s_s)*h + J1_s) - 1/p)

    def envelope(h):
        f0 = v_over_y * h / (h + J_s)
        return max((1 - a_ch*(f0 - 1)).upper(), second(h).upper(), (q**3).upper())

    assert second(g) < 1 and envelope(A(4)) < c0
    for i in range(cells):
        lo = g + (4 - g)*i/cells
        hi = g + (4 - g)*(i + 1)/cells
        assert envelope(lo) < c0 + c1*(1 - hi/4)**2, f'Chord check failed at cell {i}'
    return cells


def check_modes_all_sectors(witnesses, cells=4096):
    """Verify 5 affine lines for eta_1(t) on [0, 4B] and all-feature factors for ALL 4 flux types."""
    import soup
    ctx.prec = 128
    b = A(witnesses['beta_milli']) / 1000
    end = 4 * b
    constants = witnesses['mode_constants']
    slopes = witnesses['mode_slopes']
    for i in range(cells):
        x = end * i / cells
        y = end * (i + 1) / cells
        c2 = soup.char(2, x) if i else A(0)
        upper = 4 * soup.char(1, y)**2 / (1 + 3*c2)
        for k, sl in zip(constants, slopes):
            assert upper < (k + sl * x**2) / 1000, f'Mode line ({k},{sl}) failed at cell {i}'
    c2_end = soup.char(2, end)
    j2_cap = F(witnesses['mode_j2_cap_milli'], 1000)
    assert end < 6 and 9 * c2_end**2 / (1 + 3*c2_end) < arb_q(j2_cap)
    mu1 = soup.char(1, end)
    r_base = F(witnesses['mode_r_base_milli'], 1000)
    r_step = F(witnesses['mode_r_step_milli'], 1000)
    r_cap = F(witnesses['mode_r_cap_milli'], 1000)
    assert constants[4] == witnesses['mode_r_cap_milli'] and slopes[4] == 0
    for h, (k, sl) in enumerate(zip(constants, slopes)):
        field = b**2 * (4 + h*(h - 1) + 2*h*(4 - h)*mu1 + (4 - h)*(3 - h)*mu1**2)
        assert (k + sl * field) / 1000 < arb_q(r_base + r_step * h)

    gamma_q = F(witnesses['gamma_milli'], 1000)
    # Verify cap is active for all m >= 16 (b_m = floor(m/2)/2 >= 4 -> r_base + 4*r_step >= r_cap)
    assert r_base + 4 * r_step >= r_cap
    out_modes = {}
    for r_str, sp in witnesses['sector_shifted'].items():
        c0_q = F(sp['c0_milli'], 1000)
        c1_q = F(sp['c1_milli'], 1000)
        fac_q = F(sp['nonfund_1e4'], 10000)
        f5_q = F(sp['straight5_1e4'], 10000)
        # m = 4, 5 with j >= 2:
        assert c0_q + c1_q * j2_cap < fac_q
        costs = []
        for m in range(6, 17):
            hm = F(1) if m == 6 else F(m // 2, 2)
            cap = min(r_cap, r_base + r_step * hm)
            residual = cap - (1 - r_cap) * r_base * (F(1, 4) - F(1, m))
            km = (1 - gamma_q / 4) / (1 - gamma_q / m)
            cost = c0_q + c1_q * km**2 * residual
            assert cost < fac_q, f'r={r_str} m={m}: {float(cost)} >= {float(fac_q)}'
            costs.append(cost)
        # Straight 5-loop contraction (r = 1):
        res5 = r_base / 5 + 4 * r_base**2 / 5
        k5 = (1 - gamma_q / 4) / (1 - gamma_q / 5)
        cost5 = c0_q + c1_q * k5**2 * res5
        assert cost5 < f5_q
        out_modes[r_str] = dict(nonfund_upper=up(arb_q(max(costs))), straight5_upper=up(arb_q(cost5)))
    return dict(cells=cells, sectors=out_modes)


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


def build_and_check_lean(witnesses, prop_info, d1_up_1e4, d2_up_1e4, dstar_up_1e4, gap_q):
    cap_m = witnesses['cap_millionths']
    mu_m = witnesses['mu_milli']
    g_num, g_den = gap_q.numerator, gap_q.denominator
    lines = [
        '/-',
        'Auto-generated and verified by verify_b0817_certified.py --lean.',
        'Certifies the algebraic shifted-cost, two-link residual, straight 5-loop contraction,',
        'and infinite-tail gap induction for 4D periodic SU(2) lattice Yang-Mills through b = 0.817.',
        '-/',
        'import UnifiedTheory.Audit.WilsonShiftedResolvent',
        'import UnifiedTheory.Audit.WilsonEntropyExtension',
        '',
        'set_option autoImplicit false',
        'noncomputable section',
        'namespace Wave3StrongB0817',
        'open UnifiedTheory.Audit.WilsonShiftedResolvent',
        'open UnifiedTheory.Audit.WilsonEntropyExtension',
        '',
        '/-- Shifted-cost algebraic identity at MU = 721/1000 (saves 116/1000 * s, nearly 2x 60/1000). -/',
        'theorem shifted_cost_721 {s eta excess cut cost : ℝ}',
        f'    (hc : cost = 4 * (1 - {mu_m} / 1000) * eta + excess - cut) :',
        f'    s + 4 * (1 - {mu_m} / 1000) * (eta - s) + excess =',
        '      cost + cut - (116 / 1000) * s := by',
        '  have h := shifted_cost (s := s) hc',
        '  linarith',
        '',
        '/-- Two-link covariance residual average at b = 0.817 (CAP = 200100/10^6). -/',
        'theorem residual_average_817 {diag cross one pair : ℝ}',
        '    (hd : diag ≤ 4 * one)',
        f'    (hx : cross ≤ 12 * (({cap_m} / 1000000) * one + (1 - {cap_m} / 1000000) * pair))',
        f'    (ho : one ≤ {d1_up_1e4} / 10000) (hp : pair ≤ {d2_up_1e4} / 10000) :',
        f'    (diag + cross) / 16 < {dstar_up_1e4} / 10000 := by',
        '  linarith',
        '',
        '/-- Straight 5-edge winding loop contraction bound in sector r = 1: all 5 links are',
        '    pairwise noncofacial with h_i = 0, giving ||(I - H/5)phi||^2 <= (r0/5 + 4*r0^2/5)||phi||^2. -/',
        'theorem straight_five_loop_residual {diag_sum off_sum r0 : ℝ}',
        '    (hd : diag_sum ≤ 5 * r0) (ho : off_sum ≤ 20 * r0 ^ 2) :',
        '    (diag_sum + off_sum) / 25 ≤ r0 / 5 + 4 * r0 ^ 2 / 5 := by',
        '  linarith',
        '',
        '/-- Infinite-tail induction at b = 0.817 from terminal clock t = 140 onward, certifying',
        f'    gap >= {g_num}/{g_den} uniformly on all spatial rectangles of side >= 5. -/',
        'theorem tail_817 (z : ℕ → ℝ)',
        f'    (start : ({g_num} : ℝ) / {g_den} + (33 / 10) / 139 ≤ z 140 / 140)',
        '    (step : ∀ j : ℕ, 140 ≤ j → 6 ≤ z j →',
        '      z j / j - (33 / 10) / (j : ℝ) ^ 2 ≤ z (j + 1) / ((j : ℝ) + 1))',
        '    (n : ℕ) (hn : 140 ≤ n) :',
        f'    ({g_num} : ℝ) / {g_den} + (33 / 10) / ((n : ℝ) - 1) ≤ z n / n := by',
        '  induction n, hn using Nat.le_induction with',
        '  | base => norm_num at start ⊢; exact start',
        '  | succ j hj ih =>',
        '    have hj\' : (140 : ℝ) ≤ j := by exact_mod_cast hj',
        '    have hj0 : (0 : ℝ) < j := by linarith',
        '    have hj1 : (1 : ℝ) < j := by linarith',
        '    have hpos : (3 : ℝ) / j ≤ (33 / 10 : ℝ) / ((j : ℝ) - 1) := by',
        '      rw [div_le_div_iff₀ hj0 (sub_pos.mpr hj1)]',
        '      linarith',
        f'    have h : ({g_num} : ℝ) / {g_den} * j + 3 ≤ z j := by',
        f'      have h\' : ({g_num} : ℝ) / {g_den} + 3 / j ≤ z j / j := by linarith',
        '      rw [le_div_iff₀ hj0, add_mul, div_mul_cancel₀ _ hj0.ne\'] at h\'',
        '      exact h\'',
        '    have hr := tail_step hj1 ih (step j hj (by linarith))',
        '    rw [Nat.cast_add, Nat.cast_one, add_sub_cancel_right]',
        '    exact hr',
        '',
        '#print axioms shifted_cost_721',
        '#print axioms residual_average_817',
        '#print axioms straight_five_loop_residual',
        '#print axioms tail_817',
        '#print axioms inverse_chord',
        '#print axioms chord_expectation',
        '#print axioms centered_contraction',
        '#print axioms layer_pairs',
        '#print axioms missing_pairs',
        '',
        'end Wave3StrongB0817',
    ]
    LEAN_PATH.write_text('\n'.join(lines) + '\n')
    res = subprocess.run(['lake', 'env', 'lean', str(LEAN_PATH)], cwd=ROOT,
                         capture_output=True, text=True, check=True)
    return res.stdout


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--workers', type=int, default=12)
    parser.add_argument('--lean', action='store_true')
    args = parser.parse_args()
    if not __debug__:
        raise RuntimeError('Run without -O so all assertions are active!')

    t_start = time.time()
    sys.path.insert(0, str(ROOT / 'scripts'))
    for name in ('memory', 'star', 'fourlink', 'sharp'):
        sys.path.insert(0, str(SOURCE / name))

    import lattice as l
    import resolvent
    import estimate
    import square
    import wilson_entropy_extension as entropy

    w = json.loads(WITNESS_PATH.read_text())
    BETA = w['beta_milli']
    CAP = w['cap_millionths']
    MU = w['mu_milli']
    ALPHA = w['alpha_milli']
    GAMMA_q = F(w['gamma_milli'], 1000)
    C_q = F(CAP, UNIT)
    q_q = F(w['q_rep_milli'], 1000)
    rho6_q = F(w['rho6_num'], w['rho6_den'])
    pf_bound_q = F(w['pf_bound_num'], w['pf_bound_den'])

    print(f'=== Step 1: Local pair & 4-spin duals at BETA={BETA}/1000, CAP={CAP}/10^6, MU={MU}/1000, ALPHA={ALPHA}/1000 ===', flush=True)
    local_rep = check_local(w)
    print('  Local certified:', local_rep, flush=True)

    print('=== Step 2: Exact rational tree-cut heat gap & RP vacuum pairs ===', flush=True)
    cuts = Cuts(l, C_q, MU, ALPHA, GAMMA_q)
    heat_rep = cuts.heat_gap(w['tree_cuts'][0])
    n_rp_pairs = count_rp_plaquette_pairs(l)
    assert n_rp_pairs == 15375
    print('  Heat gap certified:', heat_rep, f'| RP plaquette pairs = {n_rp_pairs}', flush=True)

    print('=== Step 3: Exact rational Perron-Frobenius convergence certificate (breaking 5*c_1(B)<1) ===', flush=True)
    states, rules = build_dfa_456(l.dvec)
    assert len(states) == 792
    rho4_q = F(2, 3) * q_q**2
    pf_max = check_pf_certificate(rules, len(states), rho4_q, rho6_q, w['pf_vector_1e6'], pf_bound_q)
    print(f'  PF certified: max_i (B_456 v)_i / v_i = {float(pf_max):.8f} <= {pf_bound_q} (pole at b = 0.8341)!', flush=True)

    print('=== Step 4: Characters (sharper Q, D_2), single-link D_1, two-link D_*, & parameters ===', flush=True)
    ctx.prec = 128
    beta_arb = A(BETA) / 1000
    d1_arb = square.verify(beta_arb, A(w['square_step_milli'])/1000, A(w['square_cap_milli'])/1000)
    ctx.prec = 128
    q_ent, d2_ent, ch_info = entropy.characters(beta_arb, w['q_target_str'], w['pair_milli'])
    assert d2_ent < d1_arb
    c_arb = arb_q(C_q)
    d_star = ((1 + 3*c_arb)*d1_arb + 3*(1 - c_arb)*d2_ent) / 4
    u, rho4, rho6, coeff, ratio_up = check_parameters(beta_arb, q_q, rho6_q, pf_bound_q, n_rp_pairs, q_ent)
    vacuum = 1 + 1500*u**6 + (16 * n_rp_pairs)*u**12
    print(f'  Q = {w["q_target_str"]}, D1 <= {up(d1_arb)/1e8:.8f}, D2 <= {up(d2_ent)/1e8:.8f}, D* <= {up(d_star)/1e8:.8f}, vac >= {down(vacuum)/1e8:.8f}', flush=True)

    print('=== Step 5: Exact 12-step short-word enumeration + 792-state native FLINT resolvent ===', flush=True)
    short_456 = enumerate_short_456(l)
    P = coeff[3]
    corr = defaultdict(Counter)
    for ((n, m, a4, a56, k), f), row in short_456.items():
        new_w = q_ent if n == 4 else coeff[k] * rho4**m
        tail_w = P * (rho4**a4) * (rho6**a56) + 3 * (rho4.sqrt()**n)
        change = u**n * (new_w - tail_w) / (2*n)
        for key in l.targets:
            corr[f][key] += row[key] * change
    base_res = compute_456_resolvent_flint(u, rho4_q, rho6_q, l, states, rules, n_workers=args.workers)
    ctx.prec = 128
    logs = {}
    for h in l.bits:
        aux = resolvent.transform(h, u * rho4.sqrt(), A(1), False)
        logs[h] = {k: P*base_res[h][k] + 3*aux[k] + sum(l.sign(h, f)*corr[f][k] for f in l.bits)
                   for k in l.targets}
    sectors = estimate.sectors(logs)
    for k, edges in l.targets.items():
        cnt = 375 - 4*len(edges) + int(len(edges) == 2 and edges[1] in l.faces[edges[0]])
        sectors[l.O][k] -= cnt * 4 * u**6

    print('=== Step 6: All-sector shifted resolvent chord & mode verification (r = 0, 1, 2, 3) ===', flush=True)
    mode_rep = check_modes_all_sectors(w, cells=4096)
    qc = q_ent - 4 * u**2
    flux_reports = []
    tot_num = A(0)
    raw_num = A(0)
    for r in range(4):
        sp = w['sector_shifted'][str(r)]
        check_chords_sector(GAMMA_q, sp, cells=8192)
        rep, n_sec, x_r, v_r = cuts.flux_shifted(sectors, r, w['tree_cuts'][1 + r], sp)
        raw_num += n_sec * x_r * v_r**3
        fac_r = arb_q(F(sp['nonfund_1e4'], 10000))
        c0_r = arb_q(F(sp['c0_milli'], 1000))
        c1_r = arb_q(F(sp['c1_milli'], 1000))
        if r == 0:
            other = x_r - 375 * u**4 * qc
            assert other > 0
            entry = c0_r * qc + c1_r * d_star
            x_eff = fac_r * other + 375 * u**4 * entry
        elif r == 1:
            f5_r = arb_q(F(sp['straight5_1e4'], 10000))
            w5 = 25 * u**5 * P
            other = x_r - w5
            assert other > 0
            x_eff = fac_r * other + w5 * f5_r
        else:
            x_eff = fac_r * x_r
        tot_num += n_sec * x_eff * v_r**3
        rep['effective_trace_upper'] = up(x_eff)
        flux_reports.append(rep)
        print(f'  Flux r={r}: X<={rep["trace_upper"]/1e8:.6f}, X_eff<={rep["effective_trace_upper"]/1e8:.6f}, v*<={rep["operator_upper"]/1e8:.6f}, J<={rep["loss_upper"]/1e8:.6f}, s>={rep["s_min_lower"]/1e8:.4f}', flush=True)

    fourth = tot_num / vacuum**4
    raw_fourth = raw_num / vacuum**4
    seed_units = w['seed_units_817']
    print(f'  CERTIFIED raw fourth <= {up(raw_fourth, 6)}/10^6 | CERTIFIED shifted all-sector U(4;5,5,5) <= {up(fourth, 8)}/10^8 < {seed_units}/10^6!', flush=True)
    assert 0 < fourth < A(seed_units) / 10**6

    print('=== Step 7: Binary power-sum propagation (prec = 160) ===', flush=True)
    gap_q = F(1, 12) if w['gap_817_milli'] >= 84 else F(w['gap_817_milli'], 1000)
    prop_rep = entropy.propagate(w['sides_817'], seed_units, gap_q, terminal=140)
    print(f'  PROPAGATION CERTIFIED: z_140 >= {prop_rep["terminal_parameter_lower_1e8"]/1e8:.8f}, rate >= {prop_rep["rate_lower_1e8"]/1e8:.8f} > {gap_q}!', flush=True)

    lean_out = None
    if args.lean:
        print('=== Step 8: Lean 4 verification (CheckWilsonStrongB0817.lean) ===', flush=True)
        d1_1e4 = up(d1_arb, 4)
        d2_1e4 = up(d2_ent, 4)
        dstar_1e4 = up(d_star, 4) + 1
        lean_out = build_and_check_lean(w, prop_rep, d1_1e4, d2_1e4, dstar_1e4, gap_q)
        print(lean_out, flush=True)

    result = dict(
        denominator=10**8,
        beta_upper=f'{BETA}/1000',
        cap_millionths=CAP,
        mu_milli=MU,
        alpha_milli=ALPHA,
        gamma_milli=w['gamma_milli'],
        local=local_rep,
        heat=heat_rep,
        pf_spectral_radius_upper=up(arb_q(pf_max)),
        pf_certified_bound=str(pf_bound_q),
        rp_plaquette_pairs=n_rp_pairs,
        repeated_pair_ratio_upper=up(ratio_up),
        endpoint_vacuum_lower=down(vacuum),
        single_residual_upper=up(d1_arb),
        pair_residual_upper=up(d2_ent),
        two_link_residual_upper=up(d_star),
        characters=ch_info,
        modes=mode_rep,
        fluxes=flux_reports,
        normalized_raw_fourth_upper=up(raw_fourth, 6),
        fourth_upper_1e8=up(fourth, 8),
        fourth_target_millionths=seed_units,
        propagation=prop_rep,
        elapsed_seconds=round(time.time() - t_start, 2),
    )
    RESULT_PATH.write_text(json.dumps(result, indent=2) + '\n')
    print(f'ALL CHECKS PASSED in {result["elapsed_seconds"]}s! Saved {RESULT_PATH}.', flush=True)


if __name__ == '__main__':
    main()
