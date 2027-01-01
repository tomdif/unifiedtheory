#!/usr/bin/env python3
"""Test ALL FOUR Wave 3 Strong-Coupling Weapons fast:
1. Exact top eigenvalues of B_456,h(empty) and B_456,h({e}) -> measure exact Pigeonhole gain on y_0 and v_0^3!
2. Measure exact spectral radius of a 4+5+6+8 return-memory DFA (and check state count!).
3. Run exact CVXPY SDP for SHIFTED tree cuts Lambda_1(s) on r=0,1,2,3 (vs Wave 1 scaled packet!).
4. Check 3-plaquette RP vacuum sets and optimal (MU, ALPHA) at b = 0.817..0.824!
"""
import json
import math
import sys
import time
from collections import Counter, defaultdict
from pathlib import Path
import numpy as np
import cvxpy as cp
from flint import arb as A, ctx

ROOT = Path('/Users/thomasdifiore/unifiedtheory')
SOURCE = Path('/Users/thomasdifiore/yang_mills_mass_gap/circle/plaquette_gap_20261211/physical')
SWARM = ROOT / 'mass_gap_swarm_20261221' / 'route_c_crossover'

sys.path.insert(0, str(ROOT / 'scripts'))
for folder in ('memory', 'star', 'fourlink', 'sharp'):
    sys.path.insert(0, str(SOURCE / folder))

import lattice as l
import soup
import wilson_strong_extension as prior

dvec = l.dvec
cuts_obj = prior.Cuts()

# ==============================================================================
# WEAPON 1: Exact eigenvalue spectrum of B_456,h AND exact impact of Pigeonhole on y_0!
# ==============================================================================
print("=== WEAPON 1: Exact Spectrum of B_456,h & Pigeonhole Impact on X_0, y_0, v_0^3 ===", flush=True)
def build_dfa_456():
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

states, rules = build_dfa_456()
nS = len(states)
rho4_f = (2.0/3.0) * (1.008**2)
rho6_f = 0.8

def top_eig_mode(p):
    zw = [np.exp(1j * math.pi * a / 5.0) for a in range(10)]
    steps = [zw[(p[0]*d[0] + p[1]*d[1] + p[2]*d[2]) % 10] for d in dvec]
    B = np.zeros((nS, nS), dtype=np.complex128)
    for i, j, d, hit in rules:
        wt = rho4_f if hit == 4 else (rho6_f if hit in (5, 6) else 1.0)
        B[i, j] += steps[d] * wt
    # Power iteration / eigvals
    evals = np.linalg.eigvals(B)
    idx_max = np.argmax(np.abs(evals))
    return evals[idx_max]

for name, p in [("h=(0,0,0) p=(0,0,0)", (0,0,0)),
                ("h=(0,0,0) p=(2,0,0)", (2,0,0)),
                ("h=(1,0,0) p=(1,0,0)", (1,0,0)),
                ("h=(1,1,0) p=(1,1,0)", (1,1,0)),
                ("h=(1,1,1) p=(1,1,1)", (1,1,1))]:
    ev = top_eig_mode(p)
    print(f"  {name}: top eig = {ev.real:.6f} + {ev.imag:.6f}i (|ev|={abs(ev):.6f})", flush=True)

# EXACTLY compute top eigenvalue of B_456,h({e}) using sparse power iteration on 125*792 = 99000 states?
# Even simpler: at z = 1/lam_e, det_{S x S}([(I - z B)^{-1}]_{S,S}) = 0!
# Let's find the exact root lam_e of det_{S x S}([(I - (1/lam) B)^{-1}]_{S, S}) = 0 by bisection!
# Even faster: sparse matrix-vector multiply on (125, 792) array! Takes 0.002s per step!
src_idx = np.array([r[0] for r in rules], dtype=np.int32)
dst_idx = np.array([r[1] for r in rules], dtype=np.int32)
dir_idx = np.array([r[2] for r in rules], dtype=np.int32)
wt_arr = np.array([rho4_f if r[3] == 4 else (rho6_f if r[3] in (5, 6) else 1.0) for r in rules], dtype=np.float64)

# Build site neighbor map for 5x5x5 torus
coords = list(l.coords)
c_to_i = {c: i for i, c in enumerate(coords)}
nbr = np.zeros((125, 6), dtype=np.int32)
for ci, c in enumerate(coords):
    for d in range(6):
        nc = tuple((c[a] + dvec[d][a]) % 5 for a in range(3))
        nbr[ci, d] = c_to_i[nc]

# States belonging to edge e = ((0,0,0), 0): dir 0 arriving at (1,0,0), dir 1 arriving at (0,0,0)
mask_e = np.ones((125, nS), dtype=np.float64)
s_dir0 = [i for i, s in enumerate(states) if s[-1] == 0]
s_dir1 = [i for i, s in enumerate(states) if s[-1] == 1]
mask_e[c_to_i[(1,0,0)], s_dir0] = 0.0
mask_e[c_to_i[(0,0,0)], s_dir1] = 0.0

# Precompute transition matrices B_d (792 x 792 sparse or grouped by d) for fast matmul!
from scipy import sparse
B_by_d = []
for d in range(6):
    m_d = (dir_idx == d)
    B_by_d.append(sparse.csr_matrix((wt_arr[m_d], (src_idx[m_d], dst_idx[m_d])), shape=(nS, nS)))

def power_iter_B(mask=None, n_iter=300):
    v = np.ones((125, nS), dtype=np.float64)
    if mask is not None:
        v *= mask
    v /= np.linalg.norm(v)
    lam = 0.0
    for _ in range(n_iter):
        nv = np.zeros_like(v)
        for d in range(6):
            # Walk goes from site x, state i -> site nbr[x, d], state j (with weight B_by_d[d][i, j])
            # So nv[nbr[x, d], :] += v[x, :] @ B_by_d[d]
            nv[nbr[:, d], :] += v @ B_by_d[d]
        if mask is not None:
            nv *= mask
        lam = np.linalg.norm(nv)
        v = nv / lam
    return lam

t0 = time.time()
lam_full = power_iter_B(None, 250)
lam_del1 = power_iter_B(mask_e, 250)
print(f"  Exact sparse PF: lam(empty) = {lam_full:.8f}, lam(del 1 edge) = {lam_del1:.8f}, "
      f"ratio = {lam_del1/lam_full:.8f} (1 - 1/375 = {1 - 1/375:.8f}) [{time.time()-t0:.2f}s]", flush=True)

# Now compute EXACT difference on y_0 AND X_0 from Pigeonhole (n >= 131)!
# Wait: for h = (0,0,0), the ONLY mode surviving at n >= 131 is lam_full (for empty) and lam_del1 (for 1 del)!
# Check the EXACT log-difference for n >= 131:
print("\n  Exact Pigeonhole Impact on log(Xi_0), log(Xi_0) - log(Xi_0({e})), and approx U4:", flush=True)
for b_val in [0.815, 0.817, 0.818, 0.819, 0.820, 0.822, 0.824]:
    u_f = float(soup.char(1, A(b_val)))
    c2 = float(soup.char(2, A(4*b_val)))
    P_f = 1.0 + 3.0 * c2**3
    # Full 456 n >= 131 contribution to log Xi_0(empty) and log Xi_0({e}):
    t_empty_456 = sum((u_f * lam_full)**n / (2*n) for n in range(131, 10000))
    t_del1_456  = sum((u_f * lam_del1)**n / (2*n) for n in range(131, 10000))
    # Pigeonhole n >= 131 (using 5 and 5*(1-1/375) for nb walks):
    t_empty_pig = sum((rho4_f**(n - 125)) * (5.0 * u_f)**n / (2*n) for n in range(131, 400))
    t_del1_pig  = sum((rho4_f**(n - 125)) * (5.0*(1 - 1/375) * u_f)**n / (2*n) for n in range(131, 400))
    d_logZ = P_f * (t_empty_456 - t_empty_pig)
    d_log_diff = P_f * ((t_empty_456 - t_del1_456) - (t_empty_pig - t_del1_pig))
    print(f"    b={b_val:.3f}: d_log(Xi_0)={d_logZ:.5f} (Xi_0 factor={math.exp(-d_logZ):.4f}), "
          f"d_log(Xi_0/Xi_0e)={d_log_diff:.6f}", flush=True)

# ==============================================================================
# WEAPON 2: Exact spectral radius of 4+5+6+8 DFA (or 4+5+6+7+8)!
# Wait: how many states does 4+5+6+8 have?! Let's count!
# ==============================================================================
print("\n=== WEAPON 2: Counting 7- and 8-step return DFA states ===", flush=True)
t0 = time.time()
walks8 = []
def dfs8(w, disp):
    n = len(w)
    if n == 4 and disp == (0,0,0): walks8.append((w, 4)); return
    if n == 5 and all(c % 5 == 0 for c in disp) and disp != (0,0,0): walks8.append((w, 5)); return
    if n == 6 and disp == (0,0,0): walks8.append((w, 6)); return
    if n == 7 and all(c % 5 == 0 for c in disp) and disp != (0,0,0): walks8.append((w, 7)); return
    if n == 8 and disp == (0,0,0): walks8.append((w, 8)); return
    if n == 8: return
    for d in range(6):
        if w and d == (w[-1] ^ 1): continue
        nd = (disp[0]+dvec[d][0], disp[1]+dvec[d][1], disp[2]+dvec[d][2])
        md = abs(nd[0]) + abs(nd[1]) + abs(nd[2])
        # Check reachability to (0,0,0) in 8-(n+1) steps, OR to a winding point (+-5,0,0) in 7-(n+1) steps!
        rem = 8 - (n + 1)
        ok_zero = (md <= rem)
        # Winding in 7 steps: min dist to {+-5 along one axis}
        md_w = min(abs(nd[a] - s5) + abs(nd[(a+1)%3]) + abs(nd[(a+2)%3]) for a in range(3) for s5 in (-5, 5))
        ok_wind = (n + 1 <= 7 and md_w <= 7 - (n + 1))
        if ok_zero or ok_wind:
            dfs8(w + (d,), nd)

dfs8((), (0,0,0))
cnt_by_len = Counter(t for _, t in walks8)
prefixes = set((d,) for d in range(6)) | {w[:k] for w, _ in walks8 for k in range(1, len(w))}
print(f"  Walk counts by length: {dict(sorted(cnt_by_len.items()))} | Total DFA states = {len(prefixes)} [{time.time()-t0:.2f}s]", flush=True)

# ==============================================================================
# WEAPON 3: Exact CVXPY SDP for SHIFTED TREE CUTS Lambda_1(s) at b = 0.815!
# ==============================================================================
print("\n=== WEAPON 3: Exact CVXPY SDP for Shifted Tree Cuts Lambda_1(s) ===", flush=True)
w815 = json.loads((SWARM / 'wilson_b0815_witnesses.json').read_text())
# Collect unique tree templates from all 5 packets of w815!
templates = []
seen_t = set()
for pkt in w815['tree_cuts']:
    for row in pkt:
        t_key = tuple(sorted(tuple(x) for x in row['vertices']))
        if t_key not in seen_t:
            seen_t.add(t_key)
            templates.append(t_key)
print(f"  Loaded {len(templates)} unique induced tree templates (|V| <= 12) from Wave 1.", flush=True)

# Also add simple small trees (sizes 1..4) so shifted cuts have plenty of small-boundary templates!
e0 = (l.O, 0)
def add_small_trees(max_sz=4):
    # BFS all induced trees containing O and not containing axes[0] up to size max_sz
    forb = l.axes[0]
    frontier = {frozenset([l.O])}
    all_t = set(frontier)
    for sz in range(2, max_sz + 1):
        nxt = set()
        for tr in frontier:
            # Find vertices adjacent to EXACTLY ONE vertex of tr (induced tree condition!)
            cand = Counter()
            for v in tr:
                for d in l.directions:
                    nv = l.step(v, d)
                    if nv not in tr and nv != forb:
                        cand[nv] += 1
            for nv, deg in cand.items():
                if deg == 1:
                    nxt.add(tr | {nv})
        all_t |= nxt
        frontier = nxt
    added = 0
    for tr in all_t:
        tk = tuple(sorted(tr))
        if tk not in seen_t:
            seen_t.add(tk)
            templates.append(tk)
            added += 1
    return added

n_add = add_small_trees(3)
print(f"  Added {n_add} small induced trees (|V| <= 3) -> {len(templates)} templates total.", flush=True)

# Precompute M0^{-1} and D^{1/2} M0^{-1} D^{1/2} for each template at C = 0.2005!
C_test = 0.2005
t_data = []
for tk in templates:
    edges = l.boundary(set(tk))
    m = len(edges)
    flags = np.array([C_test if x in l.faces[e0] else 0.0 for x in edges])
    M0 = np.zeros((m, m))
    for i, x in enumerate(edges):
        for j, y in enumerate(edges):
            if i == j:
                M0[i, j] = 1.0 - flags[i]**2
            else:
                M0[i, j] = -C_test * int(y in l.faces[x]) - flags[i] * flags[j]
    # Check M0 PD
    ev = np.linalg.eigvalsh(M0)
    if ev.min() <= 1e-6:
        continue
    D_half = np.diag(np.sqrt(1.0 - flags**2))
    K_mat = D_half @ np.linalg.inv(M0) @ D_half
    # Symmetrize
    K_mat = 0.5 * (K_mat + K_mat.T)
    orbs = [cuts_obj.orbit[x] for x in edges]
    t_data.append((tk, edges, K_mat, orbs))

def solve_cut_sdp(caps_dict):
    """Maximize sum_t lam_t s.t. diag(w_t) >= lam_t K_t, sum w_{t,i} <= count[o]*caps[o]."""
    lams = [cp.Variable(nonneg=True) for _ in t_data]
    ws = [cp.Variable(len(ed), nonneg=True) for (_, ed, _, _) in t_data]
    cons = []
    orb_use = defaultdict(list)
    for idx, (_, ed, K_mat, orbs) in enumerate(t_data):
        cons.append(cp.diag(ws[idx]) - lams[idx] * K_mat >> 0)
        for i, o in enumerate(orbs):
            orb_use[o].append(ws[idx][i])
    for o, exprs in orb_use.items():
        cap = max(0.0, caps_dict.get(o, 0.0))
        cons.append(cp.sum(exprs) <= cuts_obj.count[o] * cap)
    prob = cp.Problem(cp.Maximize(cp.sum(lams)), cons)
    prob.solve(solver=cp.CLARABEL)
    return float(prob.value) if prob.value is not None else 0.0

# Test at approximate b=0.817 neutral capacities (eta ≈ 0.89, s_min ≈ 0.706, most orbits ≈ 0.96):
# Wait: get ACTUAL b=0.817 capacities quickly? Let's test typical shifted capacities!
# At b=0.817: eta = 0.89, lo_opp = 0.91, tightest non-coface orbit = 0.706 (only 1 or 2 orbits!), rest ~ 0.95!
# Let's check exact caps at s=0 vs s=0.60 vs s=0.68 vs s=0.705!
fake_lo = {o: 0.95 for o in cuts_obj.keys}
fake_lo[cuts_obj.corner] = 0.89
fake_lo[cuts_obj.opposite] = 0.91
# Find the orbit of adjacent collinear edge (at (1,0,0), dir 0) — usually the smallest d_ij!
orb_collin = cuts_obj.orbit[((1,0,0), 0)]
fake_lo[orb_collin] = 0.706

ALPHA_f = 0.550
for s_val in [0.0, 0.50, 0.60, 0.65, 0.68, 0.705]:
    caps_s = {o: fake_lo[o] - s_val for o in cuts_obj.keys}
    for o in cuts_obj.coface:
        caps_s[o] = ALPHA_f * (fake_lo[cuts_obj.corner] - s_val) + (1.0 + C_test) * (fake_lo[o] - fake_lo[cuts_obj.corner])
    lam_opt = solve_cut_sdp(caps_s)
    print(f"  s = {s_val:.3f} -> OPTIMAL SDP Lambda_1(s) = {lam_opt:.6f}  (vs scaled Wave 1 ≈ {max(0, 0.60*(0.706-s_val)/0.706):.4f})", flush=True)

# ==============================================================================
# WEAPON 4: Count 3-plaquette RP vacuum sets? Wait: on 5^3, how many edge-disjoint triples
# lie on the SAME seam? Every seam has 50 crossing plaquettes (25x2)!
# ==============================================================================
print("\n=== WEAPON 4: 3-Plaquette RP Vacuum Count (Same Crossing Seam) ===", flush=True)
plaquettes = []
for x in l.coords:
    for d1, d2 in [(0, 1), (0, 2), (1, 2)]:
        es = frozenset([(x, d1), (l.step(x, 2*d1), d2), (l.step(x, 2*d2), d1), (x, d2)])
        plaquettes.append((x, d1, d2, es))
triples = set()
for ax in range(3):
    for s in range(5):
        cross = [i for i, (x, d1, d2, _) in enumerate(plaquettes) if ax in (d1, d2) and x[ax] == s]
        # Disjoint triples among the 50 plaquettes crossing seam (ax, s):
        # Wait: each crossing plaquette uses 2 seam edges + 2 face edges; fast backtrack
        for a_i in range(len(cross)):
            i = cross[a_i]
            ei = plaquettes[i][3]
            for b_i in range(a_i+1, len(cross)):
                j = cross[b_i]
                ej = plaquettes[j][3]
                if not ei.isdisjoint(ej): continue
                eij = ei | ej
                for c_i in range(b_i+1, len(cross)):
                    k = cross[c_i]
                    if eij.isdisjoint(plaquettes[k][3]):
                        triples.add(tuple(sorted((i, j, k))))
print(f"  Same-seam edge-disjoint RP triples: {len(triples)} -> adds {64*len(triples)} * u^18 ≈ {64*len(triples)*(0.199**18):.8f} to vac!", flush=True)
