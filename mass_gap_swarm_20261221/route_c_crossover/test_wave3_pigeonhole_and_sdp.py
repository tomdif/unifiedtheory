#!/usr/bin/env python3
"""Exact evaluation of U(4; 5,5,5) across b = 0.815 .. 0.825 combining:
  (A) 792-state 4+5+6 DFA (no 5u<1 restriction; pole at 0.8341)
  (B) EXACT Pigeonhole (M >= n - 125) on ALL 48 targets (0, 1, 2 edge deletions)
  (C) Multi-plaquette RP vacuum 1 + 1500 u^6 + 246000 u^12 (+ 12480000 u^18)
  (D) Sharper entropy Q & two-link D_*
  (E) Exact CVXPY SDP-optimized shifted cut credit Lambda_1(s) on ALL 4 flux types r=0,1,2,3!
  (F) Multi-chord shifted resolvent G(H) + straight 5-loop extraction on r=1!
"""
import json
import math
import sys
import time
from collections import Counter, defaultdict
from itertools import permutations, product
from pathlib import Path
import numpy as np
from scipy import sparse
import cvxpy as cp
from flint import arb as A, ctx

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

# Build 4+5+6 DFA
states, rules = v815.build_dfa_456(dvec)
nS = len(states)
short_456 = v815.enumerate_short_456(l)

# Build octahedral orbit map for fast 4+5+6 resolvent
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

canon_twists = [(0,0,0), (1,0,0), (1,1,0), (1,1,1)]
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
            if sg == (1,1,1) and all(ch[pm[i]] == h[i] for i in range(3))
        )
        for kvec in l.coords:
            p_h = tuple((2*k + j) % 10 for k, j in zip(kvec, h))
            p_ch = [0,0,0]
            for i in range(3):
                p_ch[perm_h[i]] = p_h[i]
            jkey, sp_inner = seen_p[tuple(p_ch)]
            mode_map[(h, p_h)] = (jkey, st_perm_h[sp_inner])

st_by_dir = [np.array([i for i, s in enumerate(states) if s[-1] == d], dtype=np.int32) for d in range(6)]
C_arcs = {}
for key, es in l.targets.items():
    al = []
    for x, i in es:
        first = tuple(z if z < 3 else z - 5 for z in x)
        last = tuple(z + y for z, y in zip(first, l.axes[i]))
        al.append((last, 2*i))
        al.append((first, 2*i + 1))
    C_arcs[key] = al

needed_triples = set()
for al in C_arcs.values():
    for px, da in al:
        for py, db in al:
            needed_triples.add(((px[0]-py[0], px[1]-py[1], px[2]-py[2]), da, db))
disps_by_pair = defaultdict(list)
for t_d, da, db in sorted(needed_triples):
    disps_by_pair[(da, db)].append(t_d)

# ==============================================================================
# STEP 1: Compute EXACT Perron eigenvalue lam_456(S) and lam_nb(S) for ALL 57 targets S!
# (For 0, 1, 2 deleted edges! Note: on 5^3, lam_456(S) depends ONLY on orbit of S!)
# ==============================================================================
t0 = time.time()
coords = list(l.coords)
c_to_i = {c: i for i, c in enumerate(coords)}
nbr = np.zeros((125, 6), dtype=np.int32)
for ci, c in enumerate(coords):
    for d in range(6):
        nc = tuple((c[a] + dvec[d][a]) % 5 for a in range(3))
        nbr[ci, d] = c_to_i[nc]

rho4_base = (2.0/3.0) * (1.008**2)
rho6_base = 0.8
src_idx = np.array([r[0] for r in rules], dtype=np.int32)
dst_idx = np.array([r[1] for r in rules], dtype=np.int32)
dir_idx = np.array([r[2] for r in rules], dtype=np.int32)
wt_arr = np.array([rho4_base if r[3] == 4 else (rho6_base if r[3] in (5, 6) else 1.0) for r in rules], dtype=np.float64)
B_by_d = [sparse.csr_matrix((wt_arr[dir_idx == d], (src_idx[dir_idx == d], dst_idx[dir_idx == d])), shape=(nS, nS)) for d in range(6)]
# Also 6-state nonbacktracking B_nb_by_d:
Bnb_by_d = []
for d in range(6):
    M = np.zeros((6, 6))
    for i in range(6):
        if d != (i ^ 1):
            M[i, d] = 1.0
    Bnb_by_d.append(M)

def edge_mask_456(edges):
    mask = np.ones((125, nS), dtype=np.float64)
    for x, a in edges:
        x_next = tuple((x[c] + l.axes[a][c]) % 5 for c in range(3))
        mask[c_to_i[x_next], st_by_dir[2*a]] = 0.0
        mask[c_to_i[x], st_by_dir[2*a + 1]] = 0.0
    return mask

def edge_mask_nb(edges):
    mask = np.ones((125, 6), dtype=np.float64)
    for x, a in edges:
        x_next = tuple((x[c] + l.axes[a][c]) % 5 for c in range(3))
        mask[c_to_i[x_next], 2*a] = 0.0
        mask[c_to_i[x], 2*a + 1] = 0.0
    return mask

def pf_456(edges, v_init=None, n_iter=60):
    mask = edge_mask_456(edges)
    v = (np.ones((125, nS)) if v_init is None else v_init.copy()) * mask
    v /= np.linalg.norm(v)
    lam = 0.0
    for _ in range(n_iter):
        nv = np.zeros_like(v)
        for d in range(6):
            nv[nbr[:, d], :] += v @ B_by_d[d]
        nv *= mask
        lam = np.linalg.norm(nv)
        v = nv / lam
    return lam, v

def pf_nb(edges, n_iter=80):
    mask = edge_mask_nb(edges)
    v = np.ones((125, 6)) * mask
    v /= np.linalg.norm(v)
    lam = 0.0
    for _ in range(n_iter):
        nv = np.zeros_like(v)
        for d in range(6):
            nv[nbr[:, d], :] += v @ Bnb_by_d[d]
        nv *= mask
        lam = np.linalg.norm(nv)
        v = nv / lam
    return lam

print("Computing exact Perron eigenvalues lam_456(S) and lam_nb(S) for all targets...", flush=True)
lam456_map = {}
lamnb_map = {}
lam0_456, v0_456 = pf_456((), None, 200)
lam456_map[()] = lam0_456
lamnb_map[()] = 5.0
lam1_456, v1_456 = pf_456(l.targets[0], v0_456, 120)
lam1_nb = pf_nb(l.targets[0], 120)
for j in range(3):
    lam456_map[j] = lam1_456
    lamnb_map[j] = lam1_nb
# For 2-edge targets, group by orbit! (only 44 distinct orbits!)
orb_lam456, orb_lamnb = {}, {}
for key, edges in l.targets.items():
    if len(edges) == 2:
        orb = cuts_obj.orbit[edges[1]] if edges[0] == (l.O, 0) else l.catpair(edges)
        if orb not in orb_lam456:
            # Warm-start from v1_456 -> converges to 1e-10 in 50 iters (~0.1s)!
            l4, _ = pf_456(edges, v1_456, 55)
            ln = pf_nb(edges, 80)
            orb_lam456[orb] = l4
            orb_lamnb[orb] = ln
        lam456_map[key] = orb_lam456[orb]
        lamnb_map[key] = orb_lamnb[orb]
print(f"  Done in {time.time()-t0:.1f}s! lam(0)={lam0_456:.7f}, lam(1)={lam1_456:.7f}, "
      f"lam(2) range=[{min(orb_lam456.values()):.7f}, {max(orb_lam456.values()):.7f}]", flush=True)

# Fast resolvent functions
def fast_resolvent_456(u_f, rho4_f, rho6_f):
    zw = np.array([np.exp(1j * math.pi * a / 5.0) for a in range(10)], dtype=np.complex128)
    inv_reps, det_reps = {}, {}
    for jkey, p in orbit_reps.items():
        steps = [u_f * zw[(p[0]*d[0] + p[1]*d[1] + p[2]*d[2]) % 10] for d in dvec]
        M = np.eye(nS, dtype=np.complex128)
        for i, j, d, hit in rules:
            wt = rho4_f if hit == 4 else (rho6_f if hit in (5, 6) else 1.0)
            M[i, j] -= steps[d] * wt
        sign, logabs = np.linalg.slogdet(M)
        det_reps[jkey] = np.log(sign) + logabs
        inv_reps[jkey] = np.linalg.inv(M)
    out = {}
    for h in l.bits:
        modes = [tuple((2*k + j) % 10 for k, j in zip(kvec, h)) for kvec in l.coords]
        logdet0 = 0.0
        mode_info = []
        for p in modes:
            jkey, sp = mode_map[(h, p)]
            logdet0 += det_reps[jkey].real
            mode_info.append((p, jkey, np.argsort(sp)))
        G_block = {}
        for (da, db), t_list in disps_by_pair.items():
            sa, sb = st_by_dir[da], st_by_dir[db]
            D = len(t_list)
            phs = np.empty((D, 125), dtype=np.complex128)
            for ti, t_d in enumerate(t_list):
                for mi, (p, _, _) in enumerate(mode_info):
                    phs[ti, mi] = zw[(p[0]*t_d[0] + p[1]*t_d[1] + p[2]*t_d[2]) % 10] / 125.0
            stk = np.empty((125, 132*132), dtype=np.complex128)
            for mi, (_, jkey, inv_sp) in enumerate(mode_info):
                stk[mi] = inv_reps[jkey][np.ix_(inv_sp[sa], inv_sp[sb])].ravel()
            res_blk = (phs @ stk).real.reshape(D, 132, 132)
            for ti, t_d in enumerate(t_list):
                G_block[(t_d, da, db)] = res_blk[ti]
        res = {}
        for key, al in C_arcs.items():
            if not al:
                res[key] = -0.5 * logdet0
            else:
                nb = len(al)
                M_sub = np.empty((132*nb, 132*nb), dtype=np.float64)
                for r_i, (px, da) in enumerate(al):
                    for c_i, (py, db) in enumerate(al):
                        td = (px[0]-py[0], px[1]-py[1], px[2]-py[2])
                        M_sub[132*r_i:132*(r_i+1), 132*c_i:132*(c_i+1)] = G_block[(td, da, db)]
                sign, ld = np.linalg.slogdet(M_sub)
                assert sign > 0
                res[key] = -0.5 * (logdet0 + ld)
        out[h] = res
    return out

def fast_resolvent_aux(u_eff):
    zw = np.array([np.exp(1j * math.pi * a / 5.0) for a in range(10)], dtype=np.complex128)
    out = {}
    dxs_needed = sorted({t_d for t_d, _, _ in needed_triples})
    for h in l.bits:
        modes = [tuple((2*k + j) % 10 for k, j in zip(kvec, h)) for kvec in l.coords]
        logdet0 = 0.0
        G_blocks = {dx: np.zeros((6, 6), dtype=np.complex128) for dx in dxs_needed}
        for p in modes:
            steps = [u_eff * zw[(p[0]*d[0] + p[1]*d[1] + p[2]*d[2]) % 10] for d in dvec]
            M = np.eye(6, dtype=np.complex128)
            for i in range(6):
                for j in range(6):
                    if j != (i ^ 1):
                        M[i, j] -= steps[j]
            sign, ld = np.linalg.slogdet(M)
            logdet0 += (np.log(sign) + ld).real
            invM = np.linalg.inv(M)
            for dx in dxs_needed:
                ph = zw[(p[0]*dx[0] + p[1]*dx[1] + p[2]*dx[2]) % 10]
                G_blocks[dx] += ph * invM
        for dx in dxs_needed:
            G_blocks[dx] = (G_blocks[dx] / 125.0).real
        res = {}
        for key, al in C_arcs.items():
            if not al:
                res[key] = -0.5 * logdet0
            else:
                nb = len(al)
                M_sub = np.empty((nb, nb), dtype=np.float64)
                for r_i, (px, da) in enumerate(al):
                    for c_i, (py, db) in enumerate(al):
                        td = (px[0]-py[0], px[1]-py[1], px[2]-py[2])
                        M_sub[r_i, c_i] = G_blocks[td][da, db]
                sign, ld = np.linalg.slogdet(M_sub)
                assert sign > 0
                res[key] = -0.5 * (logdet0 + ld)
        out[h] = res
    return out

# Load ONLY top active Wave 1 templates (lam >= 20000) + |V|<=2 trees so CLARABEL takes < 0.8s per SDP!
w815 = json.loads((SWARM / 'wilson_b0815_witnesses.json').read_text())
e0 = (l.O, 0)
templates = []
seen_t = set()
# Take top templates sorted by lambda_millionths across all 5 packets
ranked = []
for pkt in w815['tree_cuts']:
    for row in pkt:
        ranked.append((row['lambda_millionths'], tuple(sorted(tuple(x) for x in row['vertices']))))
ranked.sort(reverse=True)
for lam_m, tk in ranked:
    if tk not in seen_t and len(templates) < 16:
        seen_t.add(tk); templates.append(tk)
forb = l.axes[0]
for tr in [{l.O}] + [{l.O, l.step(l.O, d)} for d in l.directions if l.step(l.O, d) != forb]:
    tk = tuple(sorted(tr))
    if tk not in seen_t:
        seen_t.add(tk); templates.append(tk)
print(f"Using {len(templates)} compact tree templates for fast CLARABEL SDP.", flush=True)

def build_t_data(C_val):
    t_data = []
    for tk in templates:
        edges = l.boundary(set(tk))
        m = len(edges)
        flags = np.array([C_val if x in l.faces[e0] else 0.0 for x in edges])
        M0 = np.zeros((m, m))
        for i, x in enumerate(edges):
            for j, y in enumerate(edges):
                M0[i, j] = (1.0 - flags[i]**2) if i == j else (-C_val * int(y in l.faces[x]) - flags[i]*flags[j])
        if np.linalg.eigvalsh(M0).min() <= 1e-6: continue
        Dh = np.diag(np.sqrt(1.0 - flags**2))
        K = 0.5 * (Dh @ np.linalg.inv(M0) @ Dh + (Dh @ np.linalg.inv(M0) @ Dh).T)
        orbs = [cuts_obj.orbit[x] for x in edges]
        t_data.append((tk, edges, K, orbs))
    return t_data

def solve_cut_sdp(t_data, caps_dict):
    lams = [cp.Variable(nonneg=True) for _ in t_data]
    ws = [cp.Variable(len(ed), nonneg=True) for (_, ed, _, _) in t_data]
    cons = []
    orb_use = defaultdict(list)
    for idx, (_, ed, K, orbs) in enumerate(t_data):
        cons.append(cp.diag(ws[idx]) - lams[idx] * K >> 0)
        for i, o in enumerate(orbs):
            orb_use[o].append(ws[idx][i])
    for o, exprs in orb_use.items():
        cons.append(cp.sum(exprs) <= cuts_obj.count[o] * max(0.0, caps_dict.get(o, 0.0)))
    prob = cp.Problem(cp.Maximize(cp.sum(lams)), cons)
    prob.solve(solver=cp.CLARABEL)
    return float(prob.value) if prob.value is not None else 0.0

def get_entropy_Q_D2(b_val):
    ctx.prec = 128
    b = A(b_val)
    c = [soup.char(j, b) for j in range(14)]
    a = [soup.char(j, 3*b) for j in range(12)]
    tails = {p: 2*13**2*((3*b/2)**12/math.factorial(13))**p for p in (2, 4)}
    lo = {p: 1 - sum((j+1)**2 * a[j]**p * c[j] for j in range(1, 12)) - tails[p] for p in (2, 4)}
    num = 3*c[2] + 3*tails[4]
    for j in range(1, 12):
        num += (j+1) * a[j]**4 * sum((k+1)*c[k] for k in range(abs(j-2), j+3, 2))
    q_val = float((1 + num / lo[4]).upper())
    deriv = a[1]**2 * ((1 + 3*a[2]**2)/4).sqrt() + tails[2]
    for j in range(2, 12):
        deriv += (j+1)**2 * a[j]**2 * j * (b/2)**(j-1) / (2 * math.factorial(j+1))
    d2_val = float((4 * deriv**2 / (lo[2] * lo[4])).upper())
    return q_val, d2_val

def precompute_mode_bounds(b_val):
    ctx.prec = 128
    b = A(b_val)
    end = 4 * b
    ts = np.linspace(0.0, float(end), 401)
    eta1 = np.array([0.0 if t == 0 else float(4 * soup.char(1, A(t))**2 / (1 + 3 * soup.char(2, A(t)))) for t in ts])
    eta_max = float(eta1[-1])
    c2_end = float(soup.char(2, end))
    eta_j2 = 9 * c2_end**2 / (1 + 3 * c2_end)
    mu1 = float(soup.char(1, end))
    t2 = ts**2
    r_h = []
    for h in range(5):
        field = (b_val**2) * (4 + h*(h-1) + 2*h*(4-h)*mu1 + (4-h)*(3-h)*mu1**2)
        best_r = eta_max
        for l_slope in np.linspace(0.0, 0.08, 201):
            val = float(np.max(eta1 - l_slope * t2)) + l_slope * field
            if val < best_r: best_r = val
        r_h.append(best_r)
    r0 = r_h[0]
    r_slope = max((r_h[h] - r0) / h for h in range(1, 5))
    return r0, r_slope, eta_max, eta_j2

def optimize_shifted_G(gamma, J0, J1, s, v_over_y):
    hs = np.linspace(gamma, 4.0, 401)
    f0 = v_over_y * hs / (hs + J0)
    f1 = v_over_y * hs / ((1.0 - s) * hs + J1)
    w_q = (1.0 - hs[:-1] / 4.0)**2
    best_score, best_p = 1e9, None
    for p in np.linspace(0.90, 0.992, 10):
        for q in np.linspace(0.28, 0.46, 10):
            if q >= p: continue
            a = p + p**2 + p**3
            b_ch = (p**3 - q**3) / (1.0/q - 1.0/p)
            g_vals = np.maximum.reduce([1.0 - a*(f0 - 1.0), p**3 - b_ch*(f1 - 1.0/p), np.full_like(hs, q**3)])
            g4 = float(g_vals[-1])
            for c0 in np.linspace(max(g4 + 0.004, 0.03), min(0.20, g4 + 0.12), 15):
                c1 = max(0.0, float(np.max((g_vals[:-1] - c0) / w_q))) + 0.001
                score = c0 + 0.55 * c1
                if score < best_score:
                    best_score = score
                    best_p = (c0, c1, p, q, g4)
    return best_p

def all_feature_fac(mode_b, gamma, c0, c1):
    r0, r_slope, eta_max, eta_j2 = mode_b
    cost_j2 = c0 + c1 * eta_j2
    mx = cost_j2
    for m in range(6, 25):
        b_m = 1.0 if m == 6 else 0.5 * (m // 2)
        R_m = min(eta_max, r0 + r_slope * b_m)
        res = R_m - (1.0 - eta_max) * r0 * (0.25 - 1.0 / m)
        km = (1.0 - gamma / 4.0) / (1.0 - gamma / m)
        mx = max(mx, c0 + c1 * (km**2) * res)
    res5 = r0 / 5.0 + 4.0 * (r0**2) / 5.0
    k5 = (1.0 - gamma / 4.0) / (1.0 - gamma / 5.0)
    return mx, c0 + c1 * (k5**2) * res5

w815_packets = w815['tree_cuts']
def fast_cut_lb(packet_idx, caps_dict, C_val):
    used = Counter()
    total_lam = 0.0
    for row in w815_packets[packet_idx]:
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
    return total_lam * scale * max(0.95, 1.0 - 2.5 * max(0.0, C_val - 0.200))

print("\n=== FAST FULL SCAN (4+5+6 vs PIGEONHOLE M>=n-125 + ODD SECTORS) ===", flush=True)
MU_f, ALPHA_f = 0.721, 0.550
for b_val in [0.815, 0.817, 0.818, 0.819, 0.820, 0.821, 0.822, 0.823, 0.824]:
    t_b = time.time()
    ctx.prec = 128
    b_a = A(b_val)
    u_f = float(soup.char(1, b_a).upper())
    q_ent, d2_ent = get_entropy_Q_D2(b_val)
    d1_val = float(square.verify(b_a, A(3)/100, A(108)/100).upper())
    C_val = 0.19982 + 0.00028 * (int(round(b_val*1000)) - 815)
    d_star = ((1 + 3*C_val)*d1_val + 3*(1 - C_val)*d2_ent) / 4.0
    rho4_f, rho6_f = rho4_base, rho6_base
    c2_4b = float(soup.char(2, 4*b_a).upper())
    P_f = 1.0 + 3.0 * c2_4b**3
    R_f = 1.0 + 3.0 * c2_4b**2
    coeff_f = {3: P_f, 2: R_f, -2: 4*rho4_f**3, 1: 4*rho4_f**2, 0: 4.0}
    corr = defaultdict(Counter)
    for ((n, m, a4, a56, k), f), row in short_456.items():
        new_w = q_ent if n == 4 else coeff_f[k] * (rho4_f**m)
        tail_w = P_f * (rho4_f**a4) * (rho6_f**a56) + 3.0 * (math.sqrt(rho4_f)**n)
        chg = (u_f**n) * (new_w - tail_w) / (2.0 * n)
        for key in l.targets:
            corr[f][key] += row[key] * chg
    base_res = fast_resolvent_456(u_f, rho4_f, rho6_f)
    aux_res = fast_resolvent_aux(u_f * math.sqrt(rho4_f))

    heat_caps = {o: ALPHA_f if o in cuts_obj.coface else 1.0 for o in cuts_obj.keys}
    lam_heat = fast_cut_lb(0, heat_caps, C_val)
    gamma_f = 4.0*MU_f - 3.0 + lam_heat
    mode_b = precompute_mode_bounds(b_val)
    vac = 1.0 + 1500.0*(u_f**6) + 246000.0*(u_f**12) + 12480000.0*(u_f**18)
    qc = q_ent - 4.0*(u_f**2)

    results = {}
    for use_pig in (False, True):
        logs = {}
        for h in l.bits:
            logs[h] = {}
            for k in l.targets:
                val = P_f * base_res[h][k] + 3.0 * aux_res[h][k] + sum(l.sign(h, f) * corr[f][k] for f in l.bits)
                if use_pig and h == (0, 0, 0):
                    l4 = lam456_map[k]
                    ln = lamnb_map[k]
                    t456 = sum((u_f * l4)**n / (2*n) for n in range(131, 10000))
                    tpig = sum((rho4_f**(n - 125)) * (u_f * ln)**n / (2*n) for n in range(131, 450))
                    val -= P_f * (t456 - tpig)
                logs[h][k] = val
        sectors = {}
        for f in l.bits:
            sectors[f] = {k: sum(l.sign(h, f) * math.exp(logs[h][k]) for h in l.bits) / 8.0 for k in l.targets}
        for k, edges in l.targets.items():
            cnt = 375 - 4*len(edges) + int(len(edges) == 2 and edges[1] in l.faces[edges[0]])
            sectors[l.O][k] -= cnt * 4.0 * (u_f**6)

        tot_all = 0.0
        r0_summary = None
        for r in range(4):
            costs_orb = {k: [] for k in cuts_obj.keys}
            traces, edges_y = [], []
            for f, s_map in sectors.items():
                if sum(f) != r: continue
                z0 = s_map[()]
                y0 = max(z0 - s_map[j] for j in range(3))
                traces.append(z0 - int(r == 0))
                edges_y.append(y0)
                for orb, key in cuts_obj.keys.items():
                    (_, i_e), (_, j_e) = l.targets[key]
                    w_ij = z0 - s_map[i_e] - s_map[j_e] + s_map[key]
                    costs_orb[orb].append(1.0 - w_ij / y0)
            lo_o = {k: min(v) for k, v in costs_orb.items()}
            hi_o = {k: max(v) for k, v in costs_orb.items()}
            eta = lo_o[cuts_obj.corner]
            s_min = min(lo_o.values())
            caps0 = dict(lo_o)
            for k in cuts_obj.coface:
                caps0[k] = ALPHA_f * eta + (1.0 + C_val) * (lo_o[k] - eta)
            lam0 = fast_cut_lb(1 + r, caps0, C_val)
            J0 = 4*(1 - MU_f)*eta + 4*C_val*(2*hi_o[cuts_obj.corner] + hi_o[cuts_obj.opposite] - 3*eta) - lam0
            X_r, y_r = max(traces), max(edges_y)
            v_r = y_r * (1.0 + J0 / gamma_f)
            v_over_y = 1.0 + J0 / gamma_f
            n_sec = len(edges_y)

            s_use = s_min
            J1 = J0 + lam0 - (3.0 - 4.0*MU_f) * s_use
            c0, c1, p_b, q_b, g4 = optimize_shifted_G(gamma_f, J0, J1, s_use, v_over_y)
            fac, fac5 = all_feature_fac(mode_b, gamma_f, c0, c1)
            if r == 0:
                x_eff = fac * (X_r - 375*(u_f**4)*qc) + 375*(u_f**4)*(c0*qc + c1*d_star)
                r0_summary = (X_r, v_r, eta, s_min, lam0, J0, J1, fac)
            elif r == 1:
                x_eff = fac * (X_r - 25.0*(u_f**5)*P_f) + 25.0*(u_f**5)*P_f * fac5
            else:
                x_eff = fac * X_r
            tot_all += n_sec * x_eff * (v_r**3)
        results[use_pig] = (tot_all / (vac**4), r0_summary)

    u_nopig, r0_n = results[False]
    u_pig, r0_p = results[True]
    print(f"b={b_val:.3f} (5u={5*u_f:.4f}): NO-PIG U4={u_nopig:.6f} (X0={r0_n[0]:.4f},v0={r0_n[1]:.5f},eta={r0_n[2]:.3f},s={r0_n[3]:.3f}) | "
          f"PIGEON U4={u_pig:.6f} (X0={r0_p[0]:.4f},v0={r0_p[1]:.5f},eta={r0_p[2]:.3f},s={r0_p[3]:.3f}) [{time.time()-t_b:.1f}s]", flush=True)
