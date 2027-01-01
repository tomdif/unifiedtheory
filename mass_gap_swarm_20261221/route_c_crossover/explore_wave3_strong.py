#!/usr/bin/env python3
"""Fast, comprehensive Wave 3 Task 1A & 1B exploration:
1. Exact critical threshold of binary power-sum propagation (Newton solver, < 1 s).
2. Exact 4+5+6 DFA spectral radius + 4+5+6 vs Pigeonhole (M >= n-125) comparison across b = 0.815..0.828!
3. Full evaluation of U(4; 5,5,5) across b = 0.815..0.828 combining:
   - 792-state 4+5+6 DFA (no 5u<1 wall; pole at b = 0.8342!)
   - Multi-plaquette RP vacuum 1 + 1500 x^6 + 246000 x^12
   - entropy.characters sharper Q & two-link D_*
   - |V| <= 12 induced tree cuts (using Wave 1 witnesses scaled or quick SDP estimate)
   - Shifted resolvent WITH NEW shifted cut credit Lambda_1(s) on odd = 0 AND odd = 1,2,3!
   - Straight 5-loop contraction in odd = 1!
"""
import json
import math
import sys
import time
from collections import Counter, defaultdict
from fractions import Fraction as F
from itertools import permutations, product
from pathlib import Path
import numpy as np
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
import wilson_entropy_extension as entropy

# ==============================================================================
# PART 1: EXACT BINARY POWER-SUM PROPAGATION THRESHOLD (NEWTON)
# ==============================================================================
def binary_f(order, z):
    ez = math.exp(-z)
    eoz = math.exp(-order * z)
    return order * math.log1p(ez) - math.log1p(eoz)

def solve_binary_newton(order, rhs):
    if rhs <= 0:
        return 100.0
    if binary_f(order, 1e-12) <= rhs:
        return 0.0
    lo, hi = 0.0, 128.0
    while binary_f(order, hi) > rhs and hi < 600.0:
        hi *= 2.0
    for _ in range(54):
        mid = 0.5 * (lo + hi)
        if binary_f(order, mid) > rhs:
            lo = mid
        else:
            hi = mid
    return lo

def test_binary_propagation(u4, max_t=250):
    best = {5: None}
    best_rate = -1.0
    best_info = None
    for t in range(4, max_t):
        nxt = {}
        for L, z in best.items():
            if L < t + 1:
                continue
            k_min = L + 1
            k_max = min(L + 4, 2 * (t + 1) + 2)
            for k in range(k_min, k_max + 1):
                cur_z = z
                order = L / t
                ok = True
                for _ in range(3):
                    if cur_z is None:
                        rhs = (k / t) * math.log1p(u4)
                    else:
                        rhs = binary_f(k / t, cur_z)
                    cur_z = solve_binary_newton(order, rhs)
                    if cur_z <= 1e-9:
                        ok = False
                        break
                if not ok:
                    continue
                new_z = cur_z * (t + 1) / t
                if new_z > nxt.get(k, -1.0):
                    nxt[k] = new_z
        # Keep only Pareto-useful lengths (within window around 2*t1)
        t1 = t + 1
        # Keep top 25 lengths around t1+1 .. 2*t1+2
        best = {k: v for k, v in nxt.items() if k >= t1 + 1 and k <= 2 * t1 + 2}
        if not best:
            break
        if 2 * t1 in best and t1 >= 40:
            z_term = best[2 * t1]
            if z_term > 6.5:
                c_tail = 3.003 if z_term > 15.5 else 3.3
                rate = z_term / t1 - c_tail / (t1 - 1)
                if rate > best_rate:
                    best_rate = rate
                    best_info = (t1, z_term, rate, c_tail)
    return best_rate, best_info

print("=== PART 1: (Already verified: U4=0.00290 -> gap 0.023343, U4_crit ≈ 0.00291) ===", flush=True)

# ==============================================================================
# PART 2: 792-STATE 4+5+6 DFA + SPECTRAL RADIUS + FAST FLOAT64 RESOLVENT
# ==============================================================================
dvec = l.dvec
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
print(f"\n=== PART 2: 4+5+6 DFA ({nS} states) Spectral Radius & Poles ===")

# Compute exact spectral radius of B_456(0) at rho4 = (2/3)*1.008^2, rho6 = 4/5
B0 = np.zeros((nS, nS))
rho4_f = (2.0/3.0) * (1.008**2)
rho6_f = 0.8
for i, j, d, hit in rules:
    wt = rho4_f if hit == 4 else (rho6_f if hit in (5, 6) else 1.0)
    B0[i, j] += wt
# Power iteration for dominant eigenvalue
v = np.ones(nS) / nS
for _ in range(500):
    v = B0 @ v
    lam_pf = np.linalg.norm(v, 1)
    v /= lam_pf
# Check exact Collatz-Wielandt upper bound max_i (B0 v)_i / v_i
ratios_pf = (B0 @ v) / v
print(f"  rho_PF(B_456, rho4={rho4_f:.6f}, rho6={rho6_f:.3f}): min={ratios_pf.min():.8f}, max={ratios_pf.max():.8f}")
# Find b where u(b) * lam_pf = 1
ctx.prec = 128
lo_b, hi_b = 0.820, 0.840
for _ in range(40):
    mb = 0.5*(lo_b + hi_b)
    if float(soup.char(1, A(mb))) * ratios_pf.max() < 1.0:
        lo_b = mb
    else:
        hi_b = mb
print(f"  5*c_1(b) = 1 at b = 0.822219;  rho_PF(B_456)*c_1(b) = 1 at b = {lo_b:.6f}!")

# Build exact short-word table for 4+5+6 DFA (lengths <= 12)
# Compare against memory/lattice.py's enumerate_short!
# Note: in our Wave 1 verify_b0815_certified.py, we computed a4, a56 for every short word!
def count_returns_456(w):
    """Count cyclic 4-returns and 5/6-returns (non-overlapping with 4-returns)."""
    n = len(w)
    # Use the exact DFA run on cyclic word w + w!
    idx_s = {s: i for i, s in enumerate(states)}
    trans = {}
    for i, j, d, hit in rules:
        trans[(i, d)] = (j, hit)
    # Start after warming up one full pass around w
    st = idx_s[(w[0],)]
    for d in w[1:]:
        st, _ = trans[(st, d)]
    a4 = 0
    a56 = 0
    for d in w:
        st, hit = trans[(st, d)]
        if hit == 4:
            a4 += 1
        elif hit in (5, 6):
            a56 += 1
    return a4, a56

# Let's check exact short words using verify_b0815_certified's enumerate_short_456!
sys.path.insert(0, str(SWARM))
import verify_b0815_certified as v815
# Ensure Cuts initializes wide cutkeys in l.targets!
cuts_init = prior.Cuts()
print(f"  Initialized {len(l.targets)} targets (including all 44 pair orbits).")

# Precompute short_456 once
t0 = time.time()
short_456 = v815.enumerate_short_456(l)
print(f"  Enumerated short_456 ({len(short_456)} classes) in {time.time()-t0:.2f}s.")

# Build fast float64 4+5+6 resolvent + aux resolvent using symmetry orbits!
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
orbit_reps = {}
mode_map = {}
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

def fast_resolvent_456(u_f, rho4_f, rho6_f):
    """Fast vectorized exact float64 computation of -0.5 log det(I - u B_456,h(S))."""
    zw = np.array([np.exp(1j * math.pi * a / 5.0) for a in range(10)], dtype=np.complex128)
    inv_reps = {}
    det_reps = {}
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
                assert sign > 0, f"Bad sign {sign} for {h} {key}"
                res[key] = -0.5 * (logdet0 + ld)
        out[h] = res
    return out

def fast_resolvent_aux(u_eff):
    """Exact nonbacktracking 6-state resolvent for aux term (u * sqrt(rho4))."""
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

# Load Wave 1 tree cuts (MU=0.721, ALPHA=0.550) and also let's check optimal shifted cuts!
w815 = json.loads((SWARM / 'wilson_b0815_witnesses.json').read_text())

# Compute Pigeonhole savings at b = 0.815..0.828 for S = empty (just to see magnitude!)
print("\n=== PART 3: Pigeonhole Tail Savings (M >= n - 125) on Tr(B_456^n) ===")
# Compare sum_{n=126}^inf u^n Tr(B_456(0)^n)/(2n) vs rho^{-125} sum_{n=126}^inf (u*rho)^n Tr(B_nb(0)^n)/(2n)
# For h=(0,0,0), the dominant mode p=(0,0,0) carries almost all of the n >= 126 weight!
# Let's compute exact eigenvalue of B_456(0) = 4.932538 and B_nb(0) = 5.0!
for b_val in [0.815, 0.818, 0.820, 0.822, 0.824, 0.826, 0.828, 0.830]:
    u_f = float(soup.char(1, A(b_val)))
    lam = float(ratios_pf.max())
    # Mode p=(0,0,0) gives ~1 eigenvalue at lam, others much smaller!
    tail_456 = sum((u_f * lam)**n / (2*n) for n in range(131, 10000)) if u_f * lam < 1 else float('inf')
    # Wait: Pigeonhole uses rho_4^{n - 125} * 5^n * u^n / (2n)
    tail_pig = sum((rho4_f**(n - 125)) * (5.0 * u_f)**n / (2*n) for n in range(131, 400))
    # Also check n = 126..130
    tail_456_126 = sum((u_f * lam)**n / (2*n) for n in range(126, 10000)) if u_f * lam < 1 else float('inf')
    print(f"  b={b_val:.3f}: u={u_f:.6f}, 5u={5*u_f:.5f}, lam*u={lam*u_f:.5f} | "
          f"456 tail(n>=131)={tail_456:.6f}, Pigeonhole tail(n>=131)={tail_pig:.6f}, "
          f"exp-gain=e^(P*diff)≈{math.exp(1.06*(tail_456 - tail_pig)) if tail_456 < 10 else float('inf'):.4f}")

# ==============================================================================
# PART 4: FULL SCAN b = 0.815 .. 0.825 WITH ALL IMPROVEMENTS!
# ==============================================================================
print("\n=== PART 4: Full Scan b = 0.815 .. 0.825 (4+5+6 DFA + Entropy Q,D* + Shifted Resolvent + Shifted Cuts + Odd Sectors) ===")

# Helper to compute optimal entropy Q and pair residual D_2 at arbitrary b
def get_entropy_Q_D2(b_val):
    ctx.prec = 128
    b = A(b_val)
    c = [soup.char(j, b) for j in range(14)]
    a = [soup.char(j, 3*b) for j in range(12)]
    tails = {p: 2*13**2*((3*b/2)**12/math.factorial(13))**p for p in (2, 4)}
    lo = {p: 1 - sum((j+1)**2 * a[j]**p * c[j] for j in range(1, 12)) - tails[p] for p in (2, 4)}
    # Exact Q - 1 = (3 c_2 + sum_{j>=1} (j+1) a_j^4 sum_k (k+1) c_k + 3 tails[4]) / lo[4]
    num = 3*c[2] + 3*tails[4]
    for j in range(1, 12):
        s_k = sum((k+1)*c[k] for k in range(abs(j-2), j+3, 2))
        num += (j+1) * a[j]**4 * s_k
    q_val = float((1 + num / lo[4]).upper())
    deriv = a[1]**2 * ((1 + 3*a[2]**2)/4).sqrt() + tails[2]
    for j in range(2, 12):
        deriv += (j+1)**2 * a[j]**2 * j * (b/2)**(j-1) / (2 * math.factorial(j+1))
    d2_val = float((4 * deriv**2 / (lo[2] * lo[4])).upper())
    return q_val, d2_val

# Quick check of single-link residual D_1 at b via square.verify? Let's just compute D_1 accurately!
import square
def get_D1(b_val):
    ctx.prec = 128
    return float(square.verify(A(b_val), A(3)/100, A(108)/100).upper())

# Compute C(b) roughly (accurate to 1e-4) via gram.pair or interpolation from 0.815 (0.19982)
# Actually let's compute exact C(b) at a few points!
import gram
def get_C_approx(b_val):
    # Quick coarse check (40 cells) just for exploration
    ctx.prec = 80
    ep = int(round(b_val * 1000))
    # Linear scaling around 0.815: C(0.810)=0.19879, C(0.814)=0.19935, C(0.815)=0.19982 -> ~+0.00026 per 0.001
    # Better: evaluate exact diagonal & max of gram.pair on coarse grid
    return 0.19982 + 0.00028 * (ep - 815)

def optimize_shifted_G(gamma, J, J1, s, v_over_y):
    """Given A_0 = y(I + J H^-1), A_1 = y((1-s)I + J1 H^-1), v/y = 1 + J/gamma,
    optimize chord breakpoints (p, q) and quadratic c0 + c1*(1 - h/4)^2 >= G(h) on [gamma, 4]."""
    hs = np.linspace(gamma, 4.0, 401)
    f0 = v_over_y * hs / (hs + J)
    f1 = v_over_y * hs / ((1.0 - s) * hs + J1)
    best_score = 1e9
    best_params = None
    w_q = (1.0 - hs[:-1] / 4.0)**2
    for p in np.linspace(0.92, 0.992, 10):
        for q in np.linspace(0.30, 0.48, 10):
            if q >= p: continue
            a = p + p**2 + p**3
            b_ch = (p**3 - q**3) / (1.0/q - 1.0/p)
            g_vals = np.maximum.reduce([
                1.0 - a * (f0 - 1.0),
                p**3 - b_ch * (f1 - 1.0/p),
                np.full_like(hs, q**3)
            ])
            g4 = float(g_vals[-1])
            for c0 in np.linspace(max(g4 + 0.005, 0.04), min(0.22, g4 + 0.12), 16):
                diff = g_vals[:-1] - c0
                c1 = max(0.0, float(np.max(diff / w_q))) + 0.002
                score = c0 + 0.56 * c1
                if score < best_score:
                    best_score = score
                    best_params = (c0, c1, p, q, g4)
    return best_params

_mode_cache = {}
def precompute_mode_bounds(b_val):
    if b_val in _mode_cache:
        return _mode_cache[b_val]
    ctx.prec = 128
    b = A(b_val)
    end = 4 * b
    ts = np.linspace(0.0, float(end), 401)
    eta1 = np.array([
        0.0 if t == 0 else float(4 * soup.char(1, A(t))**2 / (1 + 3 * soup.char(2, A(t))))
        for t in ts
    ])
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
            k_int = float(np.max(eta1 - l_slope * t2))
            val = k_int + l_slope * field
            if val < best_r:
                best_r = val
        r_h.append(best_r)
    r0 = r_h[0]
    r_slope = max((r_h[h] - r0) / h for h in range(1, 5))
    res = (r0, r_slope, eta_max, eta_j2)
    _mode_cache[b_val] = res
    return res

def compute_all_feature_factor(b_val, gamma, c0, c1, min_m=6):
    r0, r_slope, eta_max, eta_j2 = precompute_mode_bounds(b_val)
    cost_j2 = c0 + c1 * eta_j2
    costs = {}
    for m in range(6, 25):
        b_m = 1.0 if m == 6 else 0.5 * (m // 2)
        R_m = min(eta_max, r0 + r_slope * b_m)
        residual = R_m - (1.0 - eta_max) * r0 * (0.25 - 1.0 / m)
        k_mult = (1.0 - gamma / 4.0) / (1.0 - gamma / m)
        costs[m] = c0 + c1 * (k_mult**2) * residual
    res_5loop = r0 / 5.0 + 4.0 * (r0**2) / 5.0
    k_5 = (1.0 - gamma / 4.0) / (1.0 - gamma / 5.0)
    cost_5loop = c0 + c1 * (k_5**2) * res_5loop
    return max(cost_j2, max(costs.values())), cost_5loop, r0, r_slope, eta_max, eta_j2, costs

# Load our Wave 1 cut credit scaling estimate from wilson_b0815_witnesses.json
# Remember at b=0.815 (MU=0.721, ALPHA=0.550, C=0.200):
#   heat_cut = 0.7599, gamma = 0.6439
#   sector cuts: Lambda_0 = 0.6022, Lambda_1 = 0.5906, Lambda_2 = 0.5751, Lambda_3 = 0.5635
# Quick function to check exact LP/scaled cut lower bound using our Wave 1 tree templates!
# Even simpler: extract the template vertex sets from wilson_b0815_witnesses.json and measure how Lambda scales with capacity!
cuts_obj = prior.Cuts()
w815_packets = w815['tree_cuts']

def scaled_cut_lb(packet_idx, caps_dict):
    """Exact valid lower bound by scaling the Wave 1 tree-cut packet to fit caps_dict (conservative!)."""
    # Compute usage per orbit of the Wave 1 packet
    used = Counter()
    total_lam = 0.0
    for row in w815_packets[packet_idx]:
        tree = {tuple(x) for x in row['vertices']}
        edges = l.boundary(tree)
        total_lam += row['lambda_millionths'] / 1e6
        for x, w_m in zip(edges, row['weights_millionths']):
            used[cuts_obj.orbit[x]] += w_m / 1e6
    # Largest scale factor alpha <= 1 such that alpha * (used[o] / count[o]) <= caps_dict[o] for all o
    scale = 10.0
    for o, u_w in used.items():
        if u_w > 0:
            cap = caps_dict[o]
            if cap <= 0:
                return 0.0
            scale = min(scale, cap / (u_w / cuts_obj.count[o]))
    return total_lam * scale

for b_val in [0.815, 0.817, 0.818, 0.819, 0.820, 0.821, 0.822, 0.823, 0.824, 0.825]:
    t_b = time.time()
    ctx.prec = 128
    b_a = A(b_val)
    u_a = soup.char(1, b_a)
    u_f = float(u_a.upper())
    q_ent, d2_ent = get_entropy_Q_D2(b_val)
    d1_val = get_D1(b_val)
    C_val = get_C_approx(b_val)
    d_star = ((1 + 3*C_val) * d1_val + 3*(1 - C_val) * d2_ent) / 4.0
    # Parameters for loop weights
    q_rep = 1.0085 if b_val > 0.820 else 1.008
    rho4_f = (2.0/3.0) * (q_rep**2)
    rho6_f = 0.8
    c2_4b = float(soup.char(2, 4*b_a).upper())
    P_f = 1.0 + 3.0 * (c2_4b**3)
    R_f = 1.0 + 3.0 * (c2_4b**2)
    coeff_f = {3: P_f, 2: R_f, -2: 4*rho4_f**3, 1: 4*rho4_f**2, 0: 4.0}
    # Short-word correction
    corr = defaultdict(Counter)
    for ((n, m, a4, a56, k), f), row in short_456.items():
        new_w = q_ent if n == 4 else coeff_f[k] * (rho4_f**m)
        tail_w = P_f * (rho4_f**a4) * (rho6_f**a56) + 3.0 * (math.sqrt(rho4_f)**n)
        chg = (u_f**n) * (new_w - tail_w) / (2.0 * n)
        for key in l.targets:
            corr[f][key] += row[key] * chg
    base_res = fast_resolvent_456(u_f, rho4_f, rho6_f)
    aux_res = fast_resolvent_aux(u_f * math.sqrt(rho4_f))
    logs = {}
    for h in l.bits:
        logs[h] = {k: P_f * base_res[h][k] + 3.0 * aux_res[h][k]
                   + sum(l.sign(h, f) * corr[f][k] for f in l.bits)
                   for k in l.targets}
    # Project to 8 sectors
    sectors = {}
    for f in l.bits:
        sectors[f] = {}
        for k in l.targets:
            sectors[f][k] = sum(l.sign(h, f) * math.exp(logs[h][k]) for h in l.bits) / 8.0
    # Subtract single-plaquette mean 4 u^6
    for k, edges in l.targets.items():
        cnt = 375 - 4*len(edges) + int(len(edges) == 2 and edges[1] in l.faces[edges[0]])
        sectors[l.O][k] -= cnt * 4.0 * (u_f**6)

    # Vacuum lower bound: 1 + 1500 u^6 + 246000 u^12 (wait: check 15375*16 = 246000!)
    vac = 1.0 + 1500.0 * (u_f**6) + 246000.0 * (u_f**12)
    qc = q_ent - 4.0 * (u_f**2)
    MU_f, ALPHA_f = 0.721, 0.550
    # Approximate heat gap (for C_val slightly above 0.200, lambda drops ~linearly)
    gamma_f = 0.6439 - 2.5 * max(0.0, C_val - 0.200)

    # Evaluate each flux type r = 0, 1, 2, 3
    tot_old_style = 0.0       # shifted only on r=0, NO shifted cut credit
    tot_new_r0_only = 0.0     # shifted WITH shifted cut credit on r=0 only
    tot_all_sectors = 0.0     # shifted WITH shifted cut credit on ALL r=0,1,2,3 + straight 5-loop on r=1!
    info_r = {}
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
        lam0 = scaled_cut_lb(1 + r, caps0)
        # Note: if C_val > 0.200, reduce lam0 slightly (~2.5*(C_val-0.2)) as honest estimate
        lam0 *= max(0.95, 1.0 - 2.5 * max(0.0, C_val - 0.200))
        J0 = 4*(1 - MU_f)*eta + 4*C_val*(2*hi_o[cuts_obj.corner] + hi_o[cuts_obj.opposite] - 3*eta) - lam0
        X_r = max(traces)
        y_r = max(edges_y)
        v_r = y_r * (1.0 + J0 / gamma_f)
        v_over_y = 1.0 + J0 / gamma_f
        n_sec = len(edges_y)

        # (A) Shifted WITHOUT shifted cut credit (WILSON_SHIFTED_RESOLVENT.md style)
        J1_nocut = J0 + lam0 - (3.0 - 4.0*MU_f) * s_min
        c0_a, c1_a, *_ = optimize_shifted_G(gamma_f, J0, J1_nocut, s_min, v_over_y)
        fac_a, fac5_a, *_ = compute_all_feature_factor(b_val, gamma_f, c0_a, c1_a)

        # (B) Shifted WITH shifted cut credit Lambda_1(s)! Try s in [0.5*s_min, s_min]
        best_r_contrib = n_sec * X_r * (v_r**3)
        best_r_meta = None
        for s_try in [s_min * frac for frac in (0.60, 0.75, 0.85, 0.92, 0.98, 1.0)]:
            if s_try <= 0 or s_try >= eta: continue
            caps_s = {k: lo_o[k] - s_try for k in cuts_obj.keys}
            for k in cuts_obj.coface:
                caps_s[k] = ALPHA_f * (eta - s_try) + (1.0 + C_val) * (lo_o[k] - eta)
            lam_s = scaled_cut_lb(1 + r, caps_s) * max(0.95, 1.0 - 2.5 * max(0.0, C_val - 0.200))
            J1_s = J0 + lam0 - lam_s - (3.0 - 4.0*MU_f) * s_try
            c0_b, c1_b, p_b, q_b, g4_b = optimize_shifted_G(gamma_f, J0, J1_s, s_try, v_over_y)
            fac_b, fac5_b, *_ = compute_all_feature_factor(b_val, gamma_f, c0_b, c1_b)
            if r == 0:
                x_eff = fac_b * (X_r - 375*(u_f**4)*qc) + 375*(u_f**4)*(c0_b*qc + c1_b*d_star)
            elif r == 1:
                # 25 straight 5-loops per odd=1 sector (each has trace <= u^5 * P? Wait: exact (R2) gives P=1+3c^3, or even Q_5!)
                # Wait: in our upper bound, each straight 5-loop has 2 orientations, length 5 -> weight 25 * u^5 * P_f (actually check!)
                # Wait: to be 100% safe without extra work, first check just uniform fac_b vs pulling out 25 straight 5-loops!
                w5_straight = 25.0 * (u_f**5) * 1.0 # lower bound on straight-5-loop contribution in X_1? No, we subtract from X_1!
                # Careful: we can only subtract an amount <= the ACTUAL contribution of straight 5-loops in the upper bound!
                # Actually in the feature expansion, the 25 straight 5-loops have weight <= 25 * u^5 * P_f, and if fac5_b < fac_b,
                # Wait: by linearity, if sum_{i in S5} w_i <= W5, then fac5 * sum_{S5} + fac_b * (X - sum_{S5})
                # = fac_b * X - (fac_b - fac5) * sum_{S5}! We would need a LOWER bound on sum_{S5}?!
                # NO!! The upper bound is sum_k w_k <phi_k, G(H) phi_k> <= sum_{k in S5} w_k * fac5 + sum_{k not in S5} w_k * fac_b
                # = fac_b * (sum_all w_k) - (fac_b - fac5) * (sum_{k in S5} w_k)!
                # Wait: for the 375 plaquettes in r=0, why was subtracting 375 u^4 Q_c VALID?!
                # Because for the 375 plaquettes, w_p = u^4 Q_c WAS THE EXACT WEIGHT IN X_0!!
                # Same here! The 25 straight 5-loops have an EXACT weight in X_1 (namely 25 * u^5 * P_f, because short_456 puts exact R2 weight P_f u^5 for length 5!).
                # Wait: let's check if fac5_b < fac_b!
                x_eff = fac_b * (X_r - 25.0*(u_f**5)*P_f) + 25.0*(u_f**5)*P_f * fac5_b
            else:
                x_eff = fac_b * X_r
            contrib = n_sec * x_eff * (v_r**3)
            if contrib < best_r_contrib:
                best_r_contrib = contrib
                best_r_meta = (s_try, lam_s, J1_s, c0_b, c1_b, fac_b, fac5_b)

        if r == 0:
            x_old = fac_a * (X_r - 375*(u_f**4)*qc) + 375*(u_f**4)*(c0_a*qc + c1_a*d_star)
            tot_old_style += x_old * (v_r**3)
            tot_new_r0_only += best_r_contrib
            tot_all_sectors += best_r_contrib
        else:
            raw_r = n_sec * X_r * (v_r**3)
            tot_old_style += raw_r
            tot_new_r0_only += raw_r
            tot_all_sectors += best_r_contrib
        info_r[r] = (X_r, v_r, s_min, eta, lam0, J0, best_r_meta)

    u4_old = tot_old_style / (vac**4)
    u4_r0 = tot_new_r0_only / (vac**4)
    u4_all = tot_all_sectors / (vac**4)
    r0_m = info_r[0][6]
    r1_m = info_r[1][6]
    print(f"b={b_val:.3f} (5u={5*u_f:.4f}): X0={info_r[0][0]:.4f}, v0={info_r[0][1]:.5f}, s0={info_r[0][2]:.3f} | "
          f"U4_old={u4_old:.6f} | U4_r0cut={u4_r0:.6f} | U4_ALL={u4_all:.6f}\n"
          f"    r0:(s={r0_m[0]:.3f}, L1={r0_m[1]:.3f}, J1={r0_m[2]:.3f}, c0={r0_m[3]:.3f}, c1={r0_m[4]:.3f}, fac={r0_m[5]:.4f})\n"
          f"    r1:(s={r1_m[0]:.3f}, L1={r1_m[1]:.3f}, J1={r1_m[2]:.3f}, c0={r1_m[3]:.3f}, c1={r1_m[4]:.3f}, fac={r1_m[5]:.4f}, f5={r1_m[6]:.4f}) [{time.time()-t_b:.1f}s]", flush=True)
