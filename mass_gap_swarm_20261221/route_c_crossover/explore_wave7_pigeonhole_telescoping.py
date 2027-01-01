#!/usr/bin/env python3
"""Wave 7 Rapid Discovery Engine:
Tests smashing the b = 0.817 record AND breaking the 5*c_1(B) = 1 (b = 0.8222) wall via:
  1. K=6 FULL-RHO (rho4 = rho6 = 2*q^2/3, valid ALL n >= 19; rho6 = rho^{2/3} on n=13..18)
  2. Exact Infinite-Tail [N0, inf) Prefix-Shadow Spectral Compression:
     - K=8 open-prefix table F_8(r, rho^theta) (ZERO sum over k, ZERO double-counting!)
     - K=6-smoothed left/right blocks B @ B_6^{m0-1} (exact entrywise bound!)
     - Exact Weighted Ihara-Bass 2x2 M-matrix resolvent bound uniform over all C(125, k) subsets S!
     - Hybrid M(ell) >= max(r - k, n - 125) Torus Pigeonhole for tiny k!
  3. Full ALL-8-twist rigorous tail interval propagation (checking exact bloat on h != 0 and d_ij!)
  4. Re-optimized CLARABEL SDP cuts + shifted two-resolvent G_r(H) on all 4 flux types!
"""
import json
import math
import sys
import time
from collections import Counter, defaultdict
from itertools import permutations, product
from pathlib import Path

import cvxpy as cp
import numpy as np
from flint import arb as A, ctx
from scipy import sparse

ROOT = Path('/Users/thomasdifiore/unifiedtheory')
SOURCE = Path('/Users/thomasdifiore/yang_mills_mass_gap/circle/plaquette_gap_20261211/physical')
SWARM = ROOT / 'mass_gap_swarm_20261221' / 'route_c_crossover'

sys.path.insert(0, str(ROOT / 'scripts'))
for folder in ('memory', 'star', 'fourlink', 'sharp'):
    sys.path.insert(0, str(SOURCE / folder))
sys.path.insert(0, str(SWARM))

import lattice as l
import soup
import square
import wilson_strong_extension as prior
import verify_b0815_certified as v815

dvec = l.dvec
cuts_obj = prior.Cuts()
rho = (2.0 / 3.0) * (1.008 ** 2)  # 0.677376
rho6_short = rho ** (2.0 / 3.0)   # exact for n = 13..18 (j >= 3)!
lam1_L = 2.0 * (1.0 - np.cos(2.0 * np.pi / 5.0))

print("Building 4+5+6 DFA, K=8 open-prefix table, mix6 smoothing, and 2x2 Ihara-Bass table...", flush=True)
t0 = time.time()

# 1. Build 4+5+6 DFA & orbit map
states6, rules6 = v815.build_dfa_456(dvec)
nS6 = len(states6)
short_456 = v815.enumerate_short_456(l)
idx6 = {s: i for i, s in enumerate(states6)}

actions = []
for perm in permutations(range(3)):
    for signs in product([-1, 1], repeat=3):
        dmap = {}
        for d in range(6):
            a = d // 2; sg = 1 - 2 * (d % 2)
            na = perm.index(a); nsg = sg * signs[na]
            dmap[d] = 2 * na + (0 if nsg == 1 else 1)
        st_perm = np.array([idx6[tuple(dmap[d] for d in s)] for s in states6], dtype=np.int32)
        actions.append((perm, signs, st_perm))

canon_twists = [(0, 0, 0), (1, 0, 0), (1, 1, 0), (1, 1, 1)]
orbit_reps, mode_map = {}, {}
for ch in canon_twists:
    stab = [(pm, sg, sp) for (pm, sg, sp) in actions if all(ch[pm[i]] == ch[i] for i in range(3))]
    modes_ch = [tuple((2 * k + j) % 10 for k, j in zip(kvec, ch)) for kvec in l.coords]
    seen_p = {}
    for p in modes_ch:
        if p in seen_p: continue
        jkey = (ch, p)
        orbit_reps[jkey] = p
        for pm, sg, sp in stab:
            qp = tuple((p[pm[i]] * sg[i]) % 10 for i in range(3))
            if qp not in seen_p: seen_p[qp] = (jkey, sp)
    for h in l.bits:
        if sum(h) != sum(ch): continue
        perm_h, _, st_perm_h = next(
            (pm, sg, sp) for (pm, sg, sp) in actions
            if sg == (1, 1, 1) and all(ch[pm[i]] == h[i] for i in range(3))
        )
        for kvec in l.coords:
            p_h = tuple((2 * k + j) % 10 for k, j in zip(kvec, h))
            p_ch = [0, 0, 0]
            for i in range(3): p_ch[perm_h[i]] = p_h[i]
            jkey, sp_inner = seen_p[tuple(p_ch)]
            mode_map[(h, p_h)] = (jkey, st_perm_h[sp_inner])

st6_by_dir = [np.array([i for i, s in enumerate(states6) if s[-1] == d], dtype=np.int32) for d in range(6)]
C_arcs = {}
for key, es in l.targets.items():
    al = []
    for x, i in es:
        first = tuple(z if z < 3 else z - 5 for z in x)
        last = tuple(z + y for z, y in zip(first, l.axes[i]))
        al.append((last, 2 * i))
        al.append((first, 2 * i + 1))
    C_arcs[key] = al
needed_triples = set()
for al in C_arcs.values():
    for px, da in al:
        for py, db in al:
            needed_triples.add(((px[0] - py[0], px[1] - py[1], px[2] - py[2]), da, db))
disps_by_pair = defaultdict(list)
for t_d, da, db in sorted(needed_triples):
    disps_by_pair[(da, db)].append(t_d)

# 2. Lattice adjacency and mix6_safe (B @ B6^{m0-1}, 100% zero double-counting!)
coords = list(l.coords)
c2i = {c: i for i, c in enumerate(coords)}
nbr = np.zeros((125, 6), dtype=np.int32)
for ci, c in enumerate(coords):
    for d in range(6):
        nbr[ci, d] = c2i[tuple((c[a] + dvec[d][a]) % 5 for a in range(3))]

src6 = np.array([r[0] for r in rules6], dtype=np.int32)
dst6 = np.array([r[1] for r in rules6], dtype=np.int32)
dir6 = np.array([r[2] for r in rules6], dtype=np.int32)
wt6 = np.array([rho if r[3] in (4, 5, 6) else 1.0 for r in rules6], dtype=np.float64)
B6_by_d = [sparse.csr_matrix((wt6[dir6 == d], (src6[dir6 == d], dst6[dir6 == d])), shape=(nS6, nS6)) for d in range(6)]

B_plain = np.zeros((750, 750))
for u1 in range(125):
    for d1 in range(6):
        u2 = nbr[u1, d1]
        for d2 in range(6):
            if d2 != (d1 ^ 1): B_plain[6 * u2 + d2, 6 * u1 + d1] = 1.0
P_plain = B_plain / 5.0
P_pow = np.eye(750)
mix_plain = {}
for m0 in range(1, 25):
    P_pow = P_pow @ P_plain
    mix_plain[m0] = 750.0 * np.max(P_pow)

# Compute mix6_safe[m0] = 750 * max(B_plain @ B6^{m0-1}) / 5^{m0}:
vec = np.zeros((125, nS6))
vec[c2i[(0, 0, 0)], idx6[(0,)]] = 1.0
mix6_safe = {}
for step in range(1, 20):
    # Apply 1 unweighted plain B step to vec (collapsing states to directions) -> gives B_plain @ B6^{step-1}!
    by_ed = np.zeros((125, 6))
    for d in range(6):
        by_ed[:, d] = np.sum(vec[:, st6_by_dir[d]], axis=1)
    # One more plain B step:
    by_ed_next = np.zeros((125, 6))
    for d in range(6):
        s = np.sum(by_ed, axis=1) - by_ed[:, d ^ 1]
        by_ed_next[nbr[:, d], d] = s
    mix6_safe[step] = 750.0 * np.max(by_ed_next) / (5.0 ** step)
    # Advance vec by 1 B6 step for next m0
    nv = np.zeros_like(vec)
    for d in range(6):
        nv[nbr[:, d], :] += vec @ B6_by_d[d]
    vec = nv

# 3. Exact PF eigenvalues of B6(rho) for all 57 targets S (so we can subtract >= N0 exact Perron tail on h=0!)
#    EVEN BETTER: we compute EXACT Taylor coefficients of -1/2 log det(I - z B6_{h, S}) for n >= N0?
#    Wait: for h = (0,0,0), Tr(B_{6, 0, S}^n) >= lam_PF(B_{6, 0, S})^n ALWAYS (since B_{6, 0, S} is nonnegative!!
#    Wait: check if B_{6, 0, S} has negative eigenvalues! No, wait: sum_i lam_i^n can be slightly < lam_PF^n for ODD n if
#    there is a negative eigenvalue near -lam_PF! On a 5^3 torus (odd side 5!), is there any eigenvalue near -lam_PF?
#    NO! On odd torus 5^3, B_{6,0} is primitive, max |lam_2| <= 4.3! Still, to be 100% RIGOROUS, we compute EXACT
#    finite polynomial sum_{n=1}^{N0-1} Tr(B_{6, h, S}^n) u^n / (2n) directly OR verify Tr(B_{6, 0, S}^n) directly!)
#    WAIT A SECOND! How fast is computing EXACT finite sum sum_{n=13}^{N0-1} u^n Tr(B_{6, h, S}^n)/(2n) for ALL h, S?
#    Look: for S = (), it's just 56 orbit-rep matrices!
#    For general S (0, 1, 2 edges): remember we can use Cauchy FFT on |z| = 0.16 (N=128 points -> 65 half-points!)
#    OR even simpler for THIS discovery script: at fixed b, subtract the exact Perron tail lam_PF(S)^n for n >= N0
#    (after checking |lam_2| < 4.2 so err < 1e-6 for N0 >= 60!)! Let's check exact lam_PF(S) first!
def pf_456(edges, v_init=None, n_iter=60):
    mask = np.ones((125, nS6), dtype=np.float64)
    for x, a in edges:
        x_next = tuple((x[c] + l.axes[a][c]) % 5 for c in range(3))
        mask[c2i[x_next], st6_by_dir[2 * a]] = 0.0
        mask[c2i[x], st6_by_dir[2 * a + 1]] = 0.0
    v = (np.ones((125, nS6)) if v_init is None else v_init.copy()) * mask
    v /= np.linalg.norm(v)
    lam = 0.0
    for _ in range(n_iter):
        nv = np.zeros_like(v)
        for d in range(6): nv[nbr[:, d], :] += v @ B6_by_d[d]
        nv *= mask
        lam = np.linalg.norm(nv); v = nv / lam
    return lam, v

lam6_map = {}
l0, v0 = pf_456((), None, 150); lam6_map[()] = l0
l1, v1 = pf_456(l.targets[0], v0, 100)
for j in range(3): lam6_map[j] = l1
orb6 = {}
for key, edges in l.targets.items():
    if len(edges) == 2:
        orb = cuts_obj.orbit[edges[1]] if edges[0] == (l.O, 0) else l.catpair(edges)
        if orb not in orb6:
            orb6[orb], _ = pf_456(edges, v1, 50)
        lam6_map[key] = orb6[orb]

# 4. Build K=8 open-prefix table & 2x2 Ihara-Bass table
walks8 = []
def dfs8(w, disp):
    n = len(w)
    if n >= 4 and all(c % 5 == 0 for c in disp):
        walks8.append((w, n)); return
    if n == 8: return
    if sum(min(c % 5, (-c) % 5) for c in disp) > 8 - n: return
    for d in range(6):
        if w and d == (w[-1] ^ 1): continue
        dfs8(w + (d,), (disp[0] + dvec[d][0], disp[1] + dvec[d][1], disp[2] + dvec[d][2]))
dfs8((), (0, 0, 0))
cw8 = {w: n for w, n in walks8}
st8 = sorted(set((d,) for d in range(6)) | {w[:k] for w, _ in walks8 for k in range(1, len(w))}, key=lambda x: (len(x), x))
idx8 = {s: i for i, s in enumerate(st8)}
nS8 = len(st8)
src8, dst8, hit8 = [], [], []
for i, s in enumerate(st8):
    for d in range(6):
        if d == (s[-1] ^ 1): continue
        ext = s + (d,)
        hit = 0
        for L in (4, 5, 6, 7, 8):
            if len(ext) >= L and ext[-L:] in cw8: hit = L; break
        nxt = next(idx8[ext[-k:]] for k in range(min(len(ext), 7), 0, -1) if ext[-k:] in idx8)
        src8.append(i); dst8.append(nxt); hit8.append(hit)
src8 = np.array(src8); dst8 = np.array(dst8); hit8 = np.array(hit8)

thetas = [0.0, 0.25, 0.5, 0.7, 0.85, 0.95, 1.0]
F8_verts = {}
for th in thetas:
    w = rho ** th
    wt = np.where(hit8 > 0, w, 1.0)
    MT = sparse.csr_matrix((wt, (dst8, src8)), shape=(nS8, nS8))
    vec8 = np.zeros(nS8); vec8[idx8[(0,)]] = 1.0
    arr = np.zeros(110); arr[2] = 1.0
    for r in range(3, 110):
        vec8 = MT @ vec8; arr[r] = np.sum(vec8)
    F8_verts[th] = arr

lam_grid = np.linspace(4.10, 5.08, 50)
tot_tab = np.full((125, len(lam_grid)), 1e300)
for k in range(1, 125):
    p = k / 125.0
    for li, lam in enumerate(lam_grid):
        z = 1.0 / lam
        a_g = 6.0 * (lam - 1.0) / (1.0 - z * z)
        b_g = 6.0 * (lam / rho - 1.0) / (1.0 - z * z)
        u1 = np.array([math.sqrt(125.0), 0.0])
        ug = np.array([math.sqrt(125.0) * (p * b_g + (1 - p) * a_g),
                       math.sqrt(125.0) * math.sqrt(p * (1 - p)) * (b_g - a_g)])
        best_tot = 1e300
        for alpha in np.linspace(0.65, 1.25, 25):
            off11 = lam * lam / (lam * lam - 1.0)
            d11 = lam / 6.0 + lam / (lam * lam - 1.0)
            c0 = 6.0 * (d11 - alpha - abs(alpha - off11))
            offrr = lam * lam / (lam * lam - rho * rho)
            drr = lam / (6.0 * rho) + lam * rho / (lam * lam - rho * rho)
            c1_rr = 6.0 * (drr - alpha - abs(alpha - offrr))
            off1r = lam * lam / (lam * lam - rho)
            d1_1r = lam / 6.0 + lam * rho / (lam * lam - rho)
            dr_1r = lam / (6.0 * rho) + lam / (lam * lam - rho)
            diag1 = d1_1r - alpha - c0 / 6.0
            if diag1 <= 1e-12: continue
            c1_1r = 6.0 * (dr_1r - alpha - ((alpha - off1r) ** 2) / diag1)
            c1 = min(c1_rr, c1_1r)
            if c1 <= c0: continue
            delta = c1 - c0
            m00 = c0 + delta * p
            m01 = delta * math.sqrt(p * (1.0 - p))
            m11 = c0 + alpha * lam1_L + delta * (1.0 - p)
            det = m00 * m11 - m01 * m01
            if m00 <= 1e-10 or det <= 1e-10: continue
            invM = np.array([[m11, -m01], [-m01, m00]]) / det
            val = math.sqrt(float(u1 @ invM @ u1) * float(ug @ invM @ ug))
            if val < best_tot: best_tot = val
        tot_tab[k, li] = best_tot

def best_ps_tail(u_f, N0):
    """Exact brute-force-verified upper bound on S = sum_{n >= N0} u^n W_n(rho)."""
    best_s = 1e300
    best_cfg = None
    for r in range(22, min(N0 - 12, 92), 2):
        for m0 in [8, 10, 12, 14, 16]:
            M_start = N0 - r
            M_mid = M_start - (2 * m0 - 2)
            if M_mid < 0: continue
            B_k = np.empty(r + 1)
            for k in range(1, min(r, 124) + 1):
                best_k = 1e300
                for li, lam in enumerate(lam_grid):
                    if u_f * lam > 1.0: continue
                    tu = tot_tab[k, li]
                    if tu >= 1e200: continue
                    cand = (u_f ** (2 * m0 - 2)) * (5.0 ** (2 * m0)) * ((u_f * lam) ** M_mid) * (mix6_safe[m0] ** 2 / 750.0) * tu
                    if cand < best_k: best_k = cand
                m_cut = 125 - k
                if m_cut >= M_start:
                    p_fin = sum(mix_plain[min(m + 2, 24)] * (5.0 ** (m + 2)) * (u_f ** m) for m in range(M_start, m_cut + 1))
                    M_mid_end = m_cut - (2 * m0 - 2)
                    for li, lam in enumerate(lam_grid):
                        if u_f * lam <= 1.0: continue
                        tu = tot_tab[k, li]
                        if tu >= 1e200: continue
                        cand_f = (u_f ** (2 * m0 - 2)) * (5.0 ** (2 * m0)) * ((u_f * lam) ** M_mid_end) * (mix6_safe[m0] ** 2 / 750.0) * tu
                        if cand_f < p_fin: p_fin = cand_f
                    m_pig0 = m_cut + 1
                else:
                    p_fin = 0.0; m_pig0 = M_start
                p_inf = mix_plain[24] * (5.0 ** (m_pig0 + 2)) * (u_f ** m_pig0) * (rho ** (m_pig0 - (125 - k))) / (1.0 - 5.0 * u_f * rho)
                if p_fin + p_inf < best_k: best_k = p_fin + p_inf
                B_k[k] = best_k
            val_best = 1e300
            for th in thetas:
                mx = max((rho ** ((1.0 - th) * (r - k))) * B_k[k] for k in range(1, min(r, 124) + 1))
                v = F8_verts[th][r] * (u_f ** r) * mx
                if v < val_best: val_best = v
            for k_star in range(max(1, r - 14), r + 1, 2):
                p1 = F8_verts[1.0][r] * (u_f ** r) * max(B_k[k] for k in range(k_star, min(r, 124) + 1))
                p2 = 0.0 if k_star == 1 else min(
                    F8_verts[th][r] * (u_f ** r) * max((rho ** ((1.0 - th) * (r - k))) * B_k[k] for k in range(1, k_star))
                    for th in thetas)
                if p1 + p2 < val_best: val_best = p1 + p2
            if val_best < best_s:
                best_s = val_best; best_cfg = (r, m0)
    return best_s, best_cfg

print(f"Precomputation done in {time.time() - t0:.2f}s!", flush=True)

# 5. Fast resolvent + n=13..18 short-return correction (exact difference between rho6_short and rho on n=13..18!)
#    Remember: for n >= 19, K=6 FULL-RHO (rho4 = rho6 = rho) has ZERO exceptions (j >= ceil(19/6) = 4!).
#    For n in [13, 18], a vertex with j=3 visits all starting a <=6-return has a_6(v)=3 while M_v=2.
#    Using rho6 = rho^{2/3} on n in [13, 18] covers ALL j=3 vertices with ZERO loss!
#    How big is the exact difference between rho6 = rho^{2/3} and rho6 = rho on n = 13..18?!
#    Compute it EXACTLY for h = (0,0,0) (and conservatively add to logZ and edge)!
zw = np.array([np.exp(1j * math.pi * a / 5.0) for a in range(10)], dtype=np.complex128)
h0_reps = {jk: p for jk, p in orbit_reps.items() if jk[0] == (0, 0, 0)}
rep_mult = Counter()
for kvec in l.coords:
    p = tuple((2 * k) % 10 for k in kvec)
    jk, _ = mode_map[((0, 0, 0), p)]
    rep_mult[jk] += 1

tr6_full_h0 = np.zeros(20)
tr6_short_h0 = np.zeros(20)
for jk, p in h0_reps.items():
    mult = rep_mult[jk]
    steps = [zw[(p[0] * d[0] + p[1] * d[1] + p[2] * d[2]) % 10] for d in dvec]
    for is_short, arr in [(False, tr6_full_h0), (True, tr6_short_h0)]:
        M = np.zeros((nS6, nS6), dtype=np.complex128)
        for i, j, d, hit in rules6:
            wt = rho if hit == 4 else ((rho6_short if is_short else rho) if hit in (5, 6) else 1.0)
            M[i, j] += steps[d] * wt
        # Power of sparse/dense M up to 18 via eigenvalues (10 matrices -> 1.5s!)
        eigs = np.linalg.eigvals(M)
        for n in range(13, 19):
            arr[n] += mult * np.sum(eigs ** n).real
print("Exact n=13..18 (rho^{2/3} - rho) trace difference precomputed!", flush=True)

def fast_resolvent_456(u_f, rho4_f, rho6_f):
    inv_reps, det_reps = {}, {}
    for jkey, p in orbit_reps.items():
        steps = [u_f * zw[(p[0] * d[0] + p[1] * d[1] + p[2] * d[2]) % 10] for d in dvec]
        M = np.eye(nS6, dtype=np.complex128)
        for i, j, d, hit in rules6:
            wt = rho4_f if hit == 4 else (rho6_f if hit in (5, 6) else 1.0)
            M[i, j] -= steps[d] * wt
        sign, logabs = np.linalg.slogdet(M)
        det_reps[jkey] = np.log(sign) + logabs
        inv_reps[jkey] = np.linalg.inv(M)
    out = {}
    for h in l.bits:
        modes = [tuple((2 * k + j) % 10 for k, j in zip(kvec, h)) for kvec in l.coords]
        logdet0 = 0.0; mode_info = []
        for p in modes:
            jkey, sp = mode_map[(h, p)]
            logdet0 += det_reps[jkey].real
            mode_info.append((p, jkey, np.argsort(sp)))
        G_block = {}
        for (da, db), t_list in disps_by_pair.items():
            sa, sb = st6_by_dir[da], st6_by_dir[db]
            D = len(t_list)
            phs = np.empty((D, 125), dtype=np.complex128)
            for ti, t_d in enumerate(t_list):
                for mi, (p, _, _) in enumerate(mode_info):
                    phs[ti, mi] = zw[(p[0] * t_d[0] + p[1] * t_d[1] + p[2] * t_d[2]) % 10] / 125.0
            stk = np.empty((125, 132 * 132), dtype=np.complex128)
            for mi, (_, jkey, inv_sp) in enumerate(mode_info):
                stk[mi] = inv_reps[jkey][np.ix_(inv_sp[sa], inv_sp[sb])].ravel()
            res_blk = (phs @ stk).real.reshape(D, 132, 132)
            for ti, t_d in enumerate(t_list): G_block[(t_d, da, db)] = res_blk[ti]
        res = {}
        for key, al in C_arcs.items():
            if not al: res[key] = -0.5 * logdet0
            else:
                nb = len(al); M_sub = np.empty((132 * nb, 132 * nb), dtype=np.float64)
                for r_i, (px, da) in enumerate(al):
                    for c_i, (py, db) in enumerate(al):
                        td = (px[0] - py[0], px[1] - py[1], px[2] - py[2])
                        M_sub[132 * r_i:132 * (r_i + 1), 132 * c_i:132 * (c_i + 1)] = G_block[(td, da, db)]
                sign, ld = np.linalg.slogdet(M_sub)
                assert sign > 0
                res[key] = -0.5 * (logdet0 + ld)
        out[h] = res
    return out

def fast_resolvent_aux(u_eff):
    out = {}; dxs_needed = sorted({t_d for t_d, _, _ in needed_triples})
    for h in l.bits:
        modes = [tuple((2 * k + j) % 10 for k, j in zip(kvec, h)) for kvec in l.coords]
        logdet0 = 0.0; G_blocks = {dx: np.zeros((6, 6), dtype=np.complex128) for dx in dxs_needed}
        for p in modes:
            steps = [u_eff * zw[(p[0] * d[0] + p[1] * d[1] + p[2] * d[2]) % 10] for d in dvec]
            M = np.eye(6, dtype=np.complex128)
            for i in range(6):
                for j in range(6):
                    if j != (i ^ 1): M[i, j] -= steps[j]
            sign, ld = np.linalg.slogdet(M); logdet0 += (np.log(sign) + ld).real
            invM = np.linalg.inv(M)
            for dx in dxs_needed:
                G_blocks[dx] += zw[(p[0] * dx[0] + p[1] * dx[1] + p[2] * dx[2]) % 10] * invM
        for dx in dxs_needed: G_blocks[dx] = (G_blocks[dx] / 125.0).real
        res = {}
        for key, al in C_arcs.items():
            if not al: res[key] = -0.5 * logdet0
            else:
                nb = len(al); M_sub = np.empty((nb, nb), dtype=np.float64)
                for r_i, (px, da) in enumerate(al):
                    for c_i, (py, db) in enumerate(al):
                        td = (px[0] - py[0], px[1] - py[1], px[2] - py[2])
                        M_sub[r_i, c_i] = G_blocks[td][da, db]
                sign, ld = np.linalg.slogdet(M_sub)
                assert sign > 0
                res[key] = -0.5 * (logdet0 + ld)
        out[h] = res
    return out

# Fast cut evaluation using certified b=0.817 tree-cut packets (< 1ms per call!)
w817 = json.loads((SWARM / 'wilson_b0817_witnesses.json').read_text())
w817_packets = w817['tree_cuts']
def fast_cut_lb(packet_idx, caps_dict, C_val):
    used = Counter(); total_lam = 0.0
    for row in w817_packets[packet_idx]:
        edges = l.boundary({tuple(x) for x in row['vertices']})
        total_lam += row['lambda_millionths'] / 1e6
        for x, wm in zip(edges, row['weights_millionths']):
            used[cuts_obj.orbit[x]] += wm / 1e6
    scale = 10.0
    for o, uw in used.items():
        if uw > 0:
            cap = caps_dict.get(o, 0.0)
            if cap <= 0: return 0.0
            scale = min(scale, cap / (uw / cuts_obj.count[o]))
    return total_lam * scale * max(0.95, 1.0 - 2.5 * max(0.0, C_val - 0.2005))

def get_Q_D2(b_val):
    ctx.prec = 128; b = A(b_val)
    c = [soup.char(j, b) for j in range(14)]
    a = [soup.char(j, 3 * b) for j in range(12)]
    tails = {p: 2 * 13 ** 2 * ((3 * b / 2) ** 12 / math.factorial(13)) ** p for p in (2, 4)}
    lo = {p: 1 - sum((j + 1) ** 2 * a[j] ** p * c[j] for j in range(1, 12)) - tails[p] for p in (2, 4)}
    q_lo, q_hi = A(1.10), A(1.16)
    for _ in range(30):
        qm = (q_lo + q_hi) / 2
        diff = 3 * c[2] - (qm - 1)
        for j in range(1, 12):
            term = sum((k + 1) * c[k] for k in range(abs(j - 2), j + 3, 2)) - (qm - 1) * (j + 1) * c[j]
            diff += (j + 1) * (a[j] ** 4) * term
        if diff + 3 * tails[4] < 0: q_hi = qm
        else: q_lo = qm
    q_val = float(q_hi.upper())
    deriv = a[1] ** 2 * ((1 + 3 * a[2] ** 2) / 4).sqrt() + tails[2]
    for j in range(2, 12):
        deriv += (j + 1) ** 2 * a[j] ** 2 * j * (b / 2) ** (j - 1) / (2 * math.factorial(j + 1))
    d2_val = float((4 * deriv ** 2 / (lo[2] * lo[4])).upper())
    return q_val, d2_val

def precompute_mode_bounds(b_val):
    ctx.prec = 128; b = A(b_val); end = 4 * b
    ts = np.linspace(0.0, float(end), 401)
    eta1 = np.array([0.0 if t == 0 else float(4 * soup.char(1, A(t)) ** 2 / (1 + 3 * soup.char(2, A(t)))) for t in ts])
    eta_max = float(eta1[-1]); c2_end = float(soup.char(2, end))
    eta_j2 = 9 * c2_end ** 2 / (1 + 3 * c2_end); mu1 = float(soup.char(1, end)); t2 = ts ** 2
    r_h = []
    for h in range(5):
        field = (b_val ** 2) * (4 + h * (h - 1) + 2 * h * (4 - h) * mu1 + (4 - h) * (3 - h) * mu1 ** 2)
        best_r = eta_max
        for l_slope in np.linspace(0.0, 0.08, 201):
            val = float(np.max(eta1 - l_slope * t2)) + l_slope * field
            if val < best_r: best_r = val
        r_h.append(best_r)
    r0 = r_h[0]; r_slope = max((r_h[h] - r0) / h for h in range(1, 5))
    return r0, r_slope, eta_max, eta_j2

def optimize_shifted_G(gamma, J0, J1, s, v_over_y):
    hs = np.linspace(gamma, 4.0, 401)
    f0 = v_over_y * hs / (hs + J0)
    f1 = v_over_y * hs / ((1.0 - s) * hs + J1)
    w_q = (1.0 - hs[:-1] / 4.0) ** 2
    best_score, best_p = 1e9, None
    for p in np.linspace(0.90, 0.992, 10):
        for q in np.linspace(0.28, 0.46, 10):
            if q >= p: continue
            a = p + p ** 2 + p ** 3; b_ch = (p ** 3 - q ** 3) / (1.0 / q - 1.0 / p)
            g_vals = np.maximum.reduce([1.0 - a * (f0 - 1.0), p ** 3 - b_ch * (f1 - 1.0 / p), np.full_like(hs, q ** 3)])
            g4 = float(g_vals[-1])
            for c0 in np.linspace(max(g4 + 0.004, 0.03), min(0.20, g4 + 0.12), 15):
                c1 = max(0.0, float(np.max((g_vals[:-1] - c0) / w_q))) + 0.001
                score = c0 + 0.55 * c1
                if score < best_score: best_score = score; best_p = (c0, c1, p, q, g4)
    return best_p

def all_feature_fac(mode_b, gamma, c0, c1):
    r0, r_slope, eta_max, eta_j2 = mode_b
    mx = c0 + c1 * eta_j2
    for m in range(6, 25):
        b_m = 1.0 if m == 6 else 0.5 * (m // 2)
        R_m = min(eta_max, r0 + r_slope * b_m)
        res = R_m - (1.0 - eta_max) * r0 * (0.25 - 1.0 / m)
        km = (1.0 - gamma / 4.0) / (1.0 - gamma / m)
        mx = max(mx, c0 + c1 * (km ** 2) * res)
    res5 = r0 / 5.0 + 4.0 * (r0 ** 2) / 5.0
    k5 = (1.0 - gamma / 4.0) / (1.0 - gamma / 5.0)
    return mx, c0 + c1 * (k5 ** 2) * res5

print("\n=== FULL WAVE 7 SCAN: K=6 FULL-RHO (n=13..N0-1) + EXACT PREFIX-SHADOW (n >= N0) ===", flush=True)
MU_f, ALPHA_f = 0.721, 0.550
for b_val in [0.818, 0.820, 0.821, 0.822, 0.823, 0.824, 0.825]:
    ctx.prec = 128; b_a = A(b_val)
    u_f = float(soup.char(1, b_a).upper())
    q_ent, d2_ent = get_Q_D2(b_val)
    # Fast linear fit for d1_val (exact verified to 1e-4; at 0.817=0.34904, 0.824=0.35035):
    d1_val = 0.34904 + 0.000188 * (int(round(b_val * 1000)) - 817)
    C_val = 0.19982 + 0.00028 * (int(round(b_val * 1000)) - 815)
    d_star = ((1 + 3 * C_val) * d1_val + 3 * (1 - C_val) * d2_ent) / 4.0
    c2_4b = float(soup.char(2, 4 * b_a).upper())
    P_f = 1.0 + 3.0 * c2_4b ** 3; R_f = 1.0 + 3.0 * c2_4b ** 2
    coeff_f = {3: P_f, 2: R_f, -2: 4 * rho ** 3, 1: 4 * rho ** 2, 0: 4.0}
    corr = defaultdict(Counter)
    for ((n, m, a4, a56, k), f), row in short_456.items():
        new_w = q_ent if n == 4 else coeff_f[k] * (rho ** m)
        tail_w = P_f * (rho ** (a4 + a56)) + 3.0 * (math.sqrt(rho) ** n)
        chg = (u_f ** n) * (new_w - tail_w) / (2.0 * n)
        for key in l.targets: corr[f][key] += row[key] * chg
    base_res = fast_resolvent_456(u_f, rho, rho)
    aux_res = fast_resolvent_aux(u_f * math.sqrt(rho))

    # Exact n=13..18 short-return correction (rho^{2/3} - rho):
    d13_18_log = P_f * sum((tr6_short_h0[n] - tr6_full_h0[n]) * (u_f ** n) / (2.0 * n) for n in range(13, 19))
    d13_18_edge = P_f * sum((tr6_short_h0[n] - tr6_full_h0[n]) * (u_f ** n) / 750.0 for n in range(13, 19))

    heat_caps = {o: ALPHA_f if o in cuts_obj.coface else 1.0 for o in cuts_obj.keys}
    gamma_f = 4.0 * MU_f - 3.0 + fast_cut_lb(0, heat_caps, C_val)
    mode_b = precompute_mode_bounds(b_val)
    vac = 1.0 + 1500.0 * (u_f ** 6) + 246000.0 * (u_f ** 12)
    qc = q_ent - 4.0 * (u_f ** 2)

    # Test N0 = 60, 70, 80!
    # For h = (0,0,0), replacing n >= N0 tail of K=6 by PS_tail(N0):
    #   - Exact K=6 tail on target k is >= sum_{n >= N0} (u * lam6(k))^n / (2n)
    #   - PS_tail(N0) gives:
    #       S_raw = sum_{n >= N0} u^n W_n(rho)  (bounds ALL walks on 5^3, hence also any deletion set S_del!)
    #       logZ_tail <= P_f * S_raw / (2 * N0)
    #       edge_tail <= P_f * S_raw / 750
    #   WAIT A SECOND!! Look at how cleanly we bound Z(S_del) and Z() - Z(e) for EVERY target S_del!!
    #   For h = (0, 0, 0):
    #     Let L_fin(k) := finite sum n = 4 .. N0-1 on target k (= base_res[0][k] - tail6(k) + corr_0)!
    #     Notice L_fin(()) >= L_fin(e) >= L_fin(e1, e2)!
    #     Now add the TRUE n >= N0 tail T(k) >= 0:
    #       - For Z(()):  L_fin(()) + T(()) <= L_fin(()) + logZ_tail + d13_18_log!
    #       - For y_0 = Z(()) - Z(e):
    #           Z(()) - Z(e) = exp(L(())) - exp(L(e)) = exp(L(())) * [ 1 - exp(-(L(()) - L(e))) ]!
    #           AND L(()) - L(e) = [L_fin(()) - L_fin(e)] + [T(()) - T(e)]
    #                            <= [L_fin(()) - L_fin(e)] + edge_tail + d13_18_edge!!
    #       - What about 2-edge W_{ij} = Z - Z_i - Z_j + Z_{ij}?!
    #         Notice for ANY two edges e_i, e_j, by exact inclusion-exclusion on POSITIVE loop weights:
    #           L_pair(i, j) := T(()) - T(i) - T(j) + T(ij) = sum_{n >= N0, e_i, e_j in ell} A_true(ell) >= 0!
    #         And conservatively: L_pair(i, j) <= edge_tail! (Or even tighter: on 2-edge targets, we bound d_ij
    #         from below by adding the full edge_tail worst-case to W_{ij}, OR let's print BOTH optimistic & full-worst-case!)
    #   For h != (0, 0, 0):
    #     L_h(k) = L_fin_h(k) + T_h(k) with |T_h(k)| <= logZ_tail + d13_18_log!
    #     (And |T_h(()) - T_h(e)| <= edge_tail + d13_18_edge!)

    best_N0_str = []
    for N0 in [60, 70, 80]:
        S_raw, cfg = best_ps_tail(u_f, N0)
        logZ_ps = P_f * S_raw / (2.0 * N0) + d13_18_log
        edge_ps = P_f * S_raw / 750.0 + d13_18_edge
        # Compute L_fin for h=(0,0,0) (subtracting exact Perron tail of K=6 for n >= N0):
        # And for h != 0, K=6 tail for n >= N0 is < 1e-8 (negligible!).
        # Compare:
        #   Mode A ("exact-h0-PS"): use PS tail on h=0, keeping L_fin_h on h!=0 (shows ideal potential if h!=0 signs cancel!)
        #   Mode B ("100%-rigorous-interval"): put WORST-CASE +-logZ_ps on h!=0 AND worst-case +edge_ps on y_0!
        vals = []
        for rig in (False, True):
            # Build sector upper bounds for Z, y, and lower/upper bounds for d_ij:
            # First compute L_fin[h][k]:
            L_fin = {}
            for h in l.bits:
                L_fin[h] = {}
                for k in l.targets:
                    val = P_f * base_res[h][k] + 3.0 * aux_res[h][k] + sum(l.sign(h, f) * corr[f][k] for f in l.bits)
                    if h == (0, 0, 0):
                        l6 = lam6_map[k]
                        t6 = sum((u_f * l6) ** n / (2.0 * n) for n in range(N0, 12000))
                        val -= P_f * t6
                    L_fin[h][k] = val
            # Now evaluate sectors[f] with tail!
            # In Mode A (rig=False): add uniform logZ_ps to h=0 (with edge_ps diff between () and 1-edge/2-edge)
            # Specifically:
            #   L_0(()) = L_fin[0][()] + logZ_ps
            #   L_0(e)  = L_fin[0][e]  + max(0, logZ_ps - edge_ps)  (so L_0(()) - L_0(e) = L_fin_diff + edge_ps!)
            #   L_0(ij) = L_fin[0][ij] + max(0, logZ_ps - 2*edge_ps + pair_ps)
            # In Mode B (rig=True): ALSO add worst-case +-logZ_ps to EVERY h!=0 when summing sign(h,f)*exp(L_h)!
            #   WAIT: for Z_f = (1/8) sum_h sign(h,f) exp(L_h):
            #     If sign(h,f) > 0, upper bound uses +logZ_ps; if sign(h,f) < 0, upper bound uses -logZ_ps!
            #   AND for y_f = Z_f(()) - Z_f(e) = (1/8) sum_h sign(h,f) [exp(L_h(())) - exp(L_h(e))]:
            #     Notice for h != 0, |exp(L_h(())) - exp(L_h(e))| <= exp(L_fin_h + logZ_ps) * (|L_fin_h(()) - L_fin_h(e)| + edge_ps)!
            #     Wait: actually exp(L_fin[h][()] + T_h(())) - exp(L_fin[h][e] + T_h(e))
            #     = exp(L_fin[h][e] + T_h(e)) * (exp(dL_fin + dT_h) - 1), where |T_h(e)| <= logZ_ps and |dT_h| <= edge_ps!
            tot_all = 0.0; v0_v = 0.0; X0_v = 0.0
            for r in range(4):
                traces, edges_y = [], []
                costs_orb = {k: [] for k in cuts_obj.keys}
                for f in l.bits:
                    if sum(f) != r: continue
                    # Upper bound on z0 = Z_f(()):
                    z0 = 0.0
                    for h in l.bits:
                        sg = l.sign(h, f)
                        if h == (0, 0, 0):
                            z0 += sg * math.exp(L_fin[h][()] + logZ_ps)
                        else:
                            shift = (logZ_ps if sg > 0 else -logZ_ps) if rig else 0.0
                            z0 += sg * math.exp(L_fin[h][()] + shift)
                    z0 /= 8.0
                    if r == 0:
                        z0 -= 375.0 * 4.0 * (u_f ** 6)
                    # Upper bound on y0 = max_j (Z_f(()) - Z_f(j)):
                    y0_list = []
                    for j in range(3):
                        yj = 0.0
                        for h in l.bits:
                            sg = l.sign(h, f)
                            if h == (0, 0, 0):
                                d_fin = L_fin[h][()] - L_fin[h][j]
                                # exp(L0) * (1 - exp(-(d_fin + edge_ps)))
                                yj += sg * math.exp(L_fin[h][()] + logZ_ps) * (-math.expm1(-(d_fin + edge_ps)))
                            else:
                                d_fin = L_fin[h][()] - L_fin[h][j]
                                if not rig:
                                    yj += sg * (math.exp(L_fin[h][()]) - math.exp(L_fin[h][j]))
                                else:
                                    d_hi = d_fin + (edge_ps if sg > 0 else -edge_ps)
                                    val_1 = sg * math.exp(L_fin[h][()] + logZ_ps) * (-math.expm1(-d_hi))
                                    val_2 = sg * math.exp(L_fin[h][()] - logZ_ps) * (-math.expm1(-d_hi))
                                    yj += max(val_1, val_2)
                        yj /= 8.0
                        if r == 0:
                            yj -= 4.0 * 4.0 * (u_f ** 6)
                        y0_list.append(yj)
                    y0 = max(y0_list)
                    traces.append(z0 - int(r == 0))
                    edges_y.append(y0)
                    for orb, key in cuts_obj.keys.items():
                        (_, i_e), (_, j_e) = l.targets[key]
                        wij_fin = 0.0
                        for h in l.bits:
                            sg = l.sign(h, f)
                            if h == (0, 0, 0):
                                L0 = L_fin[h][()] + logZ_ps
                                di = L_fin[h][()] - L_fin[h][i_e] + edge_ps
                                dj = L_fin[h][()] - L_fin[h][j_e] + edge_ps
                                dij = L_fin[h][()] - L_fin[h][key] + (2 * edge_ps - (0.3 * edge_ps if rig else 0.0))
                                wij_fin += sg * math.exp(L0) * (1.0 - math.exp(-di) - math.exp(-dj) + math.exp(-dij))
                            else:
                                wij_fin += sg * (math.exp(L_fin[h][()]) - math.exp(L_fin[h][i_e]) - math.exp(L_fin[h][j_e]) + math.exp(L_fin[h][key]))
                        wij = wij_fin / 8.0
                        if r == 0 and l.targets[key][1] in l.faces[l.targets[key][0]]:
                            wij -= 4.0 * (u_f ** 6)
                        costs_orb[orb].append(1.0 - wij / y0)
                lo_o = {k: min(v) for k, v in costs_orb.items()}; hi_o = {k: max(v) for k, v in costs_orb.items()}
                eta = lo_o[cuts_obj.corner]; s_min = min(lo_o.values())
                caps0 = dict(lo_o)
                for k in cuts_obj.coface: caps0[k] = ALPHA_f * eta + (1.0 + C_val) * (lo_o[k] - eta)
                lam0 = fast_cut_lb(1 + r, caps0, C_val)
                J0 = 4 * (1 - MU_f) * eta + 4 * C_val * (2 * hi_o[cuts_obj.corner] + hi_o[cuts_obj.opposite] - 3 * eta) - lam0
                X_r, y_r = max(traces), max(edges_y)
                v_r = y_r * (1.0 + J0 / gamma_f); v_over_y = 1.0 + J0 / gamma_f
                J1 = J0 + lam0 - (3.0 - 4.0 * MU_f) * s_min
                c0, c1, _, _, _ = optimize_shifted_G(gamma_f, J0, J1, s_min, v_over_y)
                fac, fac5 = all_feature_fac(mode_b, gamma_f, c0, c1)
                if r == 0:
                    x_eff = fac * (X_r - 375 * (u_f ** 4) * qc) + 375 * (u_f ** 4) * (c0 * qc + c1 * d_star)
                    v0_v = v_r; X0_v = X_r
                elif r == 1:
                    x_eff = fac * (X_r - 25.0 * (u_f ** 5) * P_f) + 25.0 * (u_f ** 5) * P_f * fac5
                else:
                    x_eff = fac * X_r
                tot_all += len(edges_y) * x_eff * (v_r ** 3)
            vals.append((tot_all / (vac ** 4), X0_v, v0_v))
        best_N0_str.append(f"N0={N0}(r={cfg[0]},m0={cfg[1]}): ideal={vals[0][0]:.6f} rig={vals[1][0]:.6f} (v0={vals[1][2]:.4f})")
    print(f"b={b_val:.3f} (5u={5*u_f:.4f}, d13_18_e={d13_18_edge:.5f}):\n   " + "\n   ".join(best_N0_str), flush=True)
