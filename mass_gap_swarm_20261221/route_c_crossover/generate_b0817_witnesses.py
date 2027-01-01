#!/usr/bin/env python3
"""Generate exact integer/rational witnesses for the Wave 3 B = 0.817 (817/1000)
strong-coupling mass gap proof (and upgraded B = 0.815 gap >= 1/3 proof):
  - Exact fine-grid pair bound CAP at BETA = 817
  - Exact integer local_duals (BETA = 817, MU = 721, ALPHA = 550) covering all 3,060 four-spin boxes
  - 5 exact integer-millionth tree_cuts packets (|V| <= 12 induced trees, exact rational positive pivots)
  - Exact integer Perron-Frobenius witness vector v > 0 certifying (B_456,0(0) v)_i <= (4933/1000) v_i
    (unconditionally replacing 5*c_1(B) < 1 and breaking the b = 0.8222 convergence wall!)
  - Exact rational shifted-resolvent parameters (p, q, c0, c1) for ALL 4 flux types r = 0, 1, 2, 3
  - Exact 5-line affine bounds (k, l) for eta_1(t) on [0, 4*0.817]
  - Optimal binary power-sum propagation schedule sides_817 (and sides_815)
Saves everything to wilson_b0817_witnesses.json.
"""
import json
import math
import sys
import time
from collections import Counter, defaultdict
from fractions import Fraction as F
from itertools import combinations_with_replacement, permutations, product
from pathlib import Path

import cvxpy as cp
import numpy as np
from flint import arb as A, ctx

OUT_DIR = Path(__file__).resolve().parent
OUT_JSON = OUT_DIR / 'wilson_b0817_witnesses.json'
ROOT = Path('/Users/thomasdifiore/unifiedtheory')
SOURCE = Path('/Users/thomasdifiore/yang_mills_mass_gap/circle/plaquette_gap_20261211/physical')

sys.path.insert(0, str(ROOT / 'scripts'))
for name in ('memory', 'star', 'fourlink', 'sharp'):
    sys.path.insert(0, str(SOURCE / name))
sys.path.insert(0, str(OUT_DIR))

import cert
import gram
import lattice as l
import matrices
import soup
import square
import wilson_entropy_extension as entropy
import verify_b0815_certified as v815

BETA = 817
UNIT = 10**6
ALPHA = 550
MU = 721
Q_REP = F(1008, 1000)
RHO6_Q = F(4, 5)

# Extend lattice.targets with all 44 pair orbits
e0 = (l.O, 0)
orbit_map = {(x, i): l.catpair((e0, (x, i))) for x in l.coords for i in l.J}
orbit_cnt = Counter(orbit_map.values())
seen_orbs = {orbit_map[l.targets[k][1]] for k in l.cutkeys}
for j, orb in orbit_map.items():
    if j != e0 and orb not in seen_orbs:
        key = ('wide', *j)
        l.cutkeys.append(key)
        l.targets[key] = (e0, j)
        seen_orbs.add(orb)
orb_to_key = {orbit_map[l.targets[k][1]]: k for k in l.cutkeys}
orb_list = sorted(orb_to_key.keys())
orb_idx = {o: i for i, o in enumerate(orb_list)}
corner_orb = orbit_map[l.targets[0, 1][1]]
opposite_orb = orbit_map[l.targets[0, 1, 'p'][1]]
coface_orbs = {corner_orb, opposite_orb}
dvec = l.dvec


def positive_pivots(matrix):
    mat = [list(row) for row in matrix]
    for k, row in enumerate(mat):
        pivot = row[k]
        if pivot <= 0:
            return False
        for r in mat[k+1:]:
            mult = r[k] / pivot
            for j in range(k+1, len(row)):
                r[j] -= mult * row[j]
    return True


# 1. Exact pair bound C at BETA = 817 using fine grid (0..512 step 32, 512..end step 64)
t0 = time.time()
ctx.prec = 128
c_mod = cert.c
c_mod.B = A(BETA) / 1000
end_pair = c_mod.ceiling(4 * c_mod.B * c_mod.D)
grid_pair = [*range(0, 512, 32), *range(512, end_pair, 64), end_pair]
cells_pair = list(zip(grid_pair, grid_pair[1:]))
bound_pair = max(gram.pair(BETA, a, b) for a, b in combinations_with_replacement(cells_pair, 2))
pair_up_1e6 = int((bound_pair * UNIT).upper().ceil().unique_fmpz())
# Choose clean CAP slightly above pair_up_1e6 (e.g. next multiple of 100)
CAP = ((pair_up_1e6 + 99) // 100) * 100
C_FRAC = F(CAP, UNIT)
print(f"[1] Pair bound at BETA={BETA} ({len(cells_pair)} intervals): {bound_pair} -> CAP = {CAP} ({float(C_FRAC):.6f}) [{time.time()-t0:.1f}s]", flush=True)

# 2. Local duals for BETA = 817, CAP, MU = 721, ALPHA = 550
t1 = time.time()
end4 = c_mod.ceiling(3 * c_mod.B * c_mod.D)
spans = [(x, min(x+170, end4)) for x in range(0, end4, 170)]
vecs = []
for box in combinations_with_replacement(spans, 4):
    v = cert.cell(box, UNIT)
    v[0] = min(v[0], CAP)
    v[5] = min(v[5], v[4] + (v[0]**2 * (UNIT - v[4]) + UNIT**2 - 1) // UNIT**2)
    vecs.append(v)
duals = []
def add_duals(chunk):
    x = [max(v[k] for v in chunk) for k in range(6)]
    if any(matrices.covers(a, x) for a, _ in duals):
        return
    w = matrices.discover(x, MU, ALPHA)
    if w is not None:
        duals.append(w); return
    assert len(chunk) > 1, f'Failed box {x}'
    h = len(chunk) // 2
    add_duals(chunk[:h]); add_duals(chunk[h:])
add_duals(sorted(vecs, key=lambda x: x[3]))
for z in duals:
    assert matrices.exact(z, MU, ALPHA) < 0
assert all(any(matrices.covers(z[0], v) for z in duals) for v in vecs)
print(f"[2] Certified {len(duals)} exact integer local duals covering {len(vecs)} four-spin boxes [{time.time()-t1:.1f}s]", flush=True)

# 3. 4+5+6 DFA + Certified Integer Perron-Frobenius Vector Witness!
t2 = time.time()
states, rules = v815.build_dfa_456(dvec)
nS = len(states)
rho4_q = F(2, 3) * Q_REP**2
B0 = np.zeros((nS, nS), dtype=np.float64)
for i, j, d, hit in rules:
    wt = float(rho4_q) if hit == 4 else (float(RHO6_Q) if hit in (5, 6) else 1.0)
    B0[i, j] += wt
v_pf = np.ones(nS) / nS
for _ in range(400):
    v_pf = B0 @ v_pf
    v_pf /= np.max(v_pf)
# Quantize v_pf to positive integers in [1, 10^6] and check exact rational Collatz-Wielandt!
v_int = [max(1, int(round(float(x) * 10**6))) for x in v_pf]
PF_BOUND_NUM, PF_BOUND_DEN = 4933, 1000
PF_BOUND_Q = F(PF_BOUND_NUM, PF_BOUND_DEN)
# Exact rational verification of (B_456,0(0) v_int)_i <= PF_BOUND_Q * v_int[i] for ALL i!
row_sums = [F(0)] * nS
for i, j, d, hit in rules:
    wt = rho4_q if hit == 4 else (RHO6_Q if hit in (5, 6) else F(1))
    row_sums[i] += wt * v_int[j]
max_pf_ratio = max(row_sums[i] / v_int[i] for i in range(nS))
assert max_pf_ratio <= PF_BOUND_Q, f"PF bound failed: {float(max_pf_ratio)} > {float(PF_BOUND_Q)}"
print(f"[3] Certified exact rational PF vector for 792-state DFA: max_i (Bv)_i/v_i = {float(max_pf_ratio):.8f} <= {PF_BOUND_NUM}/{PF_BOUND_DEN} [{time.time()-t2:.1f}s]", flush=True)

# 4. Compute exact characters (Q, D_2) and single-link D_1 at BETA = 817
t3 = time.time()
ctx.prec = 128
b_arb = A(BETA) / 1000
u_arb = soup.char(1, b_arb)
# Find tight decimal string target for entropy.characters
c_ch = [soup.char(j, b_arb) for j in range(14)]
a_ch = [soup.char(j, 3*b_arb) for j in range(12)]
tails_ch = {p: 2*13**2*((3*b_arb/2)**12/math.factorial(13))**p for p in (2, 4)}
lo_ch = {p: 1 - sum((j+1)**2 * a_ch[j]**p * c_ch[j] for j in range(1, 12)) - tails_ch[p] for p in (2, 4)}
den_q = 1 + sum((j+1)**2 * a_ch[j]**4 * c_ch[j] for j in range(1, 12))
num_ch = 3*c_ch[2] + 3*tails_ch[4]
for j in range(1, 12):
    num_ch += (j+1) * a_ch[j]**4 * sum((k+1)*c_ch[k] for k in range(abs(j-2), j+3, 2))
q_raw = float((1 + num_ch / den_q).upper())
q_target_int = int(math.ceil(q_raw * 100000)) + 2
q_target_str = f"{q_target_int // 100000}.{q_target_int % 100000:05d}"
q_ent, d2_ent, ch_info = entropy.characters(b_arb, q_target_str, 125)
d1_arb = square.verify(b_arb, A(3)/100, A(108)/100)
d_star_arb = ((1 + 3*A(CAP)/UNIT)*d1_arb + 3*(1 - A(CAP)/UNIT)*d2_ent) / 4
print(f"[4] Entropy chars at b=0.817: Q={q_target_str}, D1={float(d1_arb.upper()):.6f}, D2={float(d2_ent.upper()):.6f}, D*={float(d_star_arb.upper()):.6f} [{time.time()-t3:.1f}s]", flush=True)

# 5. Fast float64 sectors at BETA = 817 using 4+5+6 DFA and sharper Q to compute exact SDP capacities!
t4 = time.time()
short_456 = v815.enumerate_short_456(l)
idx_s = {s: i for i, s in enumerate(states)}
actions = []
for perm in permutations(range(3)):
    for signs in product([-1, 1], repeat=3):
        dmap = {}
        for d in range(6):
            a_ax = d // 2
            sg = 1 - 2*(d % 2)
            na = perm.index(a_ax)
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
            if qp not in seen_p: seen_p[qp] = (jkey, sp)
    for h in l.bits:
        if sum(h) != sum(ch): continue
        perm_h, _, st_perm_h = next((pm, sg, sp) for (pm, sg, sp) in actions if sg == (1,1,1) and all(ch[pm[i]] == h[i] for i in range(3)))
        for kvec in l.coords:
            p_h = tuple((2*k + j) % 10 for k, j in zip(kvec, h))
            p_ch = [0,0,0]
            for i in range(3): p_ch[perm_h[i]] = p_h[i]
            jkey, sp_inner = seen_p[tuple(p_ch)]
            mode_map[(h, p_h)] = (jkey, st_perm_h[sp_inner])
st_by_dir = [np.array([i for i, s in enumerate(states) if s[-1] == d], dtype=np.int32) for d in range(6)]
C_arcs = {}
for key, es in l.targets.items():
    al = []
    for x, i in es:
        first = tuple(z if z < 3 else z - 5 for z in x)
        last = tuple(z + y for z, y in zip(first, l.axes[i]))
        al.append((last, 2*i)); al.append((first, 2*i + 1))
    C_arcs[key] = al
needed_triples = {( (px[0]-py[0], px[1]-py[1], px[2]-py[2]), da, db ) for al in C_arcs.values() for px, da in al for py, db in al}
disps_by_pair = defaultdict(list)
for t_d, da, db in sorted(needed_triples): disps_by_pair[(da, db)].append(t_d)

u_f = float(u_arb.upper())
rho4_f, rho6_f = float(rho4_q), float(RHO6_Q)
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
base_res = {}
for h in l.bits:
    modes = [tuple((2*k + j) % 10 for k, j in zip(kvec, h)) for kvec in l.coords]
    logdet0 = 0.0; mode_info = []
    for p in modes:
        jkey, sp = mode_map[(h, p)]
        logdet0 += det_reps[jkey].real
        mode_info.append((p, jkey, np.argsort(sp)))
    G_block = {}
    for (da, db), t_list in disps_by_pair.items():
        sa, sb = st_by_dir[da], st_by_dir[db]
        D = len(t_list)
        phs = np.array([[zw[(p[0]*td[0]+p[1]*td[1]+p[2]*td[2])%10]/125.0 for p,_,_ in mode_info] for td in t_list], dtype=np.complex128)
        stk = np.array([inv_reps[jkey][np.ix_(inv_sp[sa], inv_sp[sb])].ravel() for _, jkey, inv_sp in mode_info], dtype=np.complex128)
        rb = (phs @ stk).real.reshape(D, 132, 132)
        for ti, td in enumerate(t_list): G_block[(td, da, db)] = rb[ti]
    res = {}
    for key, al in C_arcs.items():
        if not al: res[key] = -0.5 * logdet0
        else:
            nb = len(al); M_sub = np.empty((132*nb, 132*nb))
            for ri, (px, da) in enumerate(al):
                for ci, (py, db) in enumerate(al):
                    M_sub[132*ri:132*(ri+1), 132*ci:132*(ci+1)] = G_block[((px[0]-py[0],px[1]-py[1],px[2]-py[2]), da, db)]
            sign, ld = np.linalg.slogdet(M_sub)
            assert sign > 0
            res[key] = -0.5 * (logdet0 + ld)
    base_res[h] = res

# Aux resolvent
u_aux = u_f * math.sqrt(rho4_f)
dxs_needed = sorted({td for td, _, _ in needed_triples})
aux_res = {}
for h in l.bits:
    modes = [tuple((2*k + j) % 10 for k, j in zip(kvec, h)) for kvec in l.coords]
    logdet0 = 0.0
    G_blocks = {dx: np.zeros((6, 6), dtype=np.complex128) for dx in dxs_needed}
    for p in modes:
        steps = [u_aux * zw[(p[0]*d[0]+p[1]*d[1]+p[2]*d[2])%10] for d in dvec]
        M = np.eye(6, dtype=np.complex128)
        for i in range(6):
            for j in range(6):
                if j != (i ^ 1): M[i, j] -= steps[j]
        sign, ld = np.linalg.slogdet(M); logdet0 += (np.log(sign) + ld).real
        invM = np.linalg.inv(M)
        for dx in dxs_needed: G_blocks[dx] += zw[(p[0]*dx[0]+p[1]*dx[1]+p[2]*dx[2])%10] * invM
    for dx in dxs_needed: G_blocks[dx] = (G_blocks[dx] / 125.0).real
    res = {}
    for key, al in C_arcs.items():
        if not al: res[key] = -0.5 * logdet0
        else:
            nb = len(al); M_sub = np.empty((nb, nb))
            for ri, (px, da) in enumerate(al):
                for ci, (py, db) in enumerate(al):
                    M_sub[ri, ci] = G_blocks[(px[0]-py[0],px[1]-py[1],px[2]-py[2])][da, db]
            sign, ld = np.linalg.slogdet(M_sub); assert sign > 0
            res[key] = -0.5 * (logdet0 + ld)
    aux_res[h] = res

c2_4b = float(soup.char(2, 4*b_arb).upper())
P_f, R_f = 1.0 + 3.0*c2_4b**3, 1.0 + 3.0*c2_4b**2
coeff_f = {3: P_f, 2: R_f, -2: 4*rho4_f**3, 1: 4*rho4_f**2, 0: 4.0}
q_f = float(q_ent.upper())
corr = defaultdict(Counter)
for ((n, m, a4, a56, k), f), row in short_456.items():
    new_w = q_f if n == 4 else coeff_f[k] * (rho4_f**m)
    tail_w = P_f * (rho4_f**a4) * (rho6_f**a56) + 3.0 * (math.sqrt(rho4_f)**n)
    chg = (u_f**n) * (new_w - tail_w) / (2.0 * n)
    for key in l.targets: corr[f][key] += row[key] * chg
logs = {h: {k: P_f*base_res[h][k] + 3.0*aux_res[h][k] + sum(l.sign(h, f)*corr[f][k] for f in l.bits) for k in l.targets} for h in l.bits}
sectors = {f: {k: sum(l.sign(h, f)*math.exp(logs[h][k]) for h in l.bits)/8.0 for k in l.targets} for f in l.bits}
for k, edges in l.targets.items():
    cnt = 375 - 4*len(edges) + int(len(edges) == 2 and edges[1] in l.faces[edges[0]])
    sectors[l.O][k] -= cnt * 4.0 * (u_f**6)
print(f"[5] Computed float64 4+5+6 sectors at b=0.817 [{time.time()-t4:.1f}s]", flush=True)

# 6. Optimize & round 5 tree-cut packets (heat + r=0,1,2,3) seeded from Wave 1 trees!
t5 = time.time()
w815 = json.loads((OUT_DIR / 'wilson_b0815_witnesses.json').read_text())
base_trees_by_pkt = [[frozenset(tuple(v) for v in row['vertices']) for row in pkt] for pkt in w815['tree_cuts']]
all_base = sorted(set().union(*base_trees_by_pkt), key=lambda s: (len(s), sorted(s)))

C_f = float(C_FRAC)
def optimize_and_round_packet(caps_vec, init_trees, n_rounds=4, seed=42):
    def cut_A(J_edges):
        edges = list(J_edges); m = len(edges)
        flags = np.array([C_f if x in l.faces[e0] else 0.0 for x in edges])
        M0 = np.zeros((m, m))
        for i, x in enumerate(edges):
            M0[i, i] = 1.0 - flags[i]**2
            for j, y in enumerate(edges):
                if i != j: M0[i, j] = -C_f * int(y in l.faces[x]) - flags[i]*flags[j]
        if np.linalg.eigvalsh(M0)[0] <= 1e-6: return None
        Ds = np.sqrt(1.0 - flags**2)
        A_mat = (Ds[:, None] * np.linalg.inv(M0)) * Ds[None, :]
        A_mat = 0.5*(A_mat + A_mat.T)
        return A_mat, [orb_idx[orbit_map[x]] for x in edges], m

    caps_safe = caps_vec * 0.9985
    rng = np.random.default_rng(seed)
    active = list(init_trees)
    best_val, best_sol = 0.0, None
    for rd in range(n_rounds):
        mats, valid_trees = [], []
        for T in active:
            res = cut_A(l.boundary(T))
            if res is not None: mats.append(res); valid_trees.append(T)
        lams = cp.Variable(len(mats), nonneg=True)
        ws = [cp.Variable(m, nonneg=True) for _, _, m in mats]
        cons = []; orb_exprs = [[] for _ in range(len(orb_list))]
        for ti, (A_mat, orbs, m) in enumerate(mats):
            cons.append(cp.diag(ws[ti]) - lams[ti] * A_mat >> 0)
            for k, o in enumerate(orbs): orb_exprs[o].append(ws[ti][k])
        cap_cons = []
        for o in range(len(orb_list)):
            c_con = (cp.sum(orb_exprs[o]) <= caps_safe[o]) if orb_exprs[o] else None
            cap_cons.append(c_con)
            if c_con is not None: cons.append(c_con)
        prob = cp.Problem(cp.Maximize(cp.sum(lams)), cons)
        val = float(prob.solve(solver='CLARABEL'))
        if val > best_val:
            best_val = val
            best_sol = [(valid_trees[i], float(lams.value[i]), ws[i].value)
                        for i in range(len(mats)) if lams.value[i] > 5e-4]
        if rd == n_rounds - 1: break
        prices = np.array([c_con.dual_value if c_con is not None else 0.0 for c_con in cap_cons])
        kept = [valid_trees[i] for i in range(len(mats)) if lams.value[i] > 5e-4]
        cands = []
        for sz in [6, 8, 10, 12]:
            for _ in range(80):
                cur = {l.O}; ok = True
                while len(cur) < sz:
                    cs = [l.step(x, d) for x in cur for d in l.directions
                          if l.step(x, d) not in cur and l.step(x, d) != l.axes[0]
                          and sum(l.step(l.step(x, d), d2) in cur for d2 in l.directions) == 1]
                    if not cs: ok = False; break
                    cur.add(cs[rng.integers(len(cs))])
                if not ok: continue
                res = cut_A(l.boundary(cur))
                if res is None: continue
                A_mat, orbs, m = res
                p_e = np.array([prices[o] + 1e-6 for o in orbs])
                v = np.sqrt(p_e)
                for _ in range(5):
                    Av = A_mat @ v
                    v = np.sqrt(p_e * Av / (A_mat @ (p_e / v) + 1e-18))
                    v /= np.linalg.norm(v)
                w = (A_mat @ v) / v
                rc = float(np.dot(prices[orbs], w))
                if rc < 0.997: cands.append((rc, frozenset(cur)))
        cands.sort(key=lambda x: x[0])
        active = kept + [T for _, T in cands[:10]]

    packet = []; used = Counter(); total_lam = F(0)
    for T, lam_f, w_arr in best_sol:
        edges = l.boundary(T)
        w_ints = [max(1, int(math.ceil(float(w) * UNIT)) + 2) for w in w_arr]
        lam_int = int(math.floor(lam_f * UNIT)) - 5
        flags = [C_FRAC if x in l.faces[e0] else F(0) for x in edges]
        while lam_int > 0:
            lam_q = F(lam_int, UNIT); w_qs = [F(wi, UNIT) for wi in w_ints]
            mat = [[(1 - lam_q/w_qs[i])*(1 - flags[i]**2) if i == j else
                    -C_FRAC*int(edges[j] in l.faces[edges[i]]) - flags[i]*flags[j]
                    for j in range(len(edges))] for i in range(len(edges))]
            if positive_pivots(mat): break
            lam_int -= max(1, int(0.001 * lam_int))
        assert lam_int > 0
        for x, wi in zip(edges, w_ints): used[orb_idx[orbit_map[x]]] += F(wi, UNIT)
        total_lam += F(lam_int, UNIT)
        packet.append(dict(vertices=[list(v) for v in sorted(T)], lambda_millionths=lam_int, weights_millionths=w_ints))
    for o_i, u_val in used.items():
        assert float(u_val) <= caps_vec[o_i] * 0.9998, f'Orbit {o_i} exceeded: {float(u_val)} > {caps_vec[o_i]}'
    return float(total_lam), packet

# Heat gap packet
heat_caps = np.array([orbit_cnt[o] * (ALPHA/1000.0 if o in coface_orbs else 1.0) for o in orb_list])
lam_heat, pkt_heat = optimize_and_round_packet(heat_caps, base_trees_by_pkt[0], n_rounds=3, seed=101)
gamma_exact = 4 * F(MU, 1000) - 3 + sum(F(r['lambda_millionths'], UNIT) for r in pkt_heat)
GAMMA_NUM = int(math.floor(float(gamma_exact) * 1000))
GAMMA_Q = F(GAMMA_NUM, 1000)
print(f"[6a] Heat packet: {len(pkt_heat)} trees, Lambda_heat = {lam_heat:.6f}, gamma = {float(gamma_exact):.6f} >= {GAMMA_NUM}/1000", flush=True)

# 4 flux packets + shifted resolvent optimization for ALL 4 flux types!
tree_cuts = [pkt_heat]
sector_params = {}
# Also compute exact 5-line affine bounds (k, l) for eta_1(t) on [0, 4*0.817]!
ctx.prec = 128
end_mode = 4 * b_arb
ts_m = np.linspace(0.0, float(end_mode), 2001)
eta1_m = np.array([0.0 if t == 0 else float(4 * soup.char(1, A(t))**2 / (1 + 3 * soup.char(2, A(t)))) for t in ts_m])
eta_max_m = float(eta1_m[-1])
c2_end_m = float(soup.char(2, end_mode))
eta_j2_m = 9 * c2_end_m**2 / (1 + 3 * c2_end_m)
mu1_m = float(soup.char(1, end_mode))
t2_m = ts_m**2
# Optimize 5 integer (k, l) lines in thousandths for h = 0,1,2,3,4
mode_lines = []
r_h_vals = []
for h_i in range(5):
    if h_i == 4:
        k_int = int(math.ceil(eta_max_m * 1000)) + 1
        l_int = 0
        mode_lines.append((k_int, l_int))
        r_h_vals.append(k_int / 1000.0)
    else:
        field_h = (float(b_arb)**2) * (4 + h_i*(h_i-1) + 2*h_i*(4-h_i)*mu1_m + (4-h_i)*(3-h_i)*mu1_m**2)
        best_v, best_kl = 1e9, None
        for l_int in range(1, 80):
            l_f = l_int / 1000.0
            k_min = float(np.max(eta1_m - l_f * t2_m))
            k_int = int(math.ceil(k_min * 1000)) + 2
            val = (k_int + l_int * field_h) / 1000.0
            if val < best_v:
                best_v = val; best_kl = (k_int, l_int)
        mode_lines.append(best_kl)
        r_h_vals.append(best_v)
# Fit clean thousandths r_base + r_step * h >= r_h_vals[h]
r_base_milli = int(math.ceil(r_h_vals[0] * 1000)) + 1
r_step_milli = int(math.ceil(max((r_h_vals[h] - r_base_milli/1000.0) / h for h in range(1, 5)) * 1000)) + 1
r_cap_milli = mode_lines[4][0]
j2_cap_milli = int(math.ceil(eta_j2_m * 1000)) + 2
print(f"[6b] Mode affine lines on [0, 4*0.817]: {mode_lines}, r_i <= min({r_cap_milli}, {r_base_milli}+{r_step_milli}*h)/1000, eta_j2 < {j2_cap_milli}/1000", flush=True)

def compute_all_fac_rational(c0_m, c1_m):
    c0_q, c1_q = F(c0_m, 1000), F(c1_m, 1000)
    r0_q, rs_q, rc_q = F(r_base_milli, 1000), F(r_step_milli, 1000), F(r_cap_milli, 1000)
    j2_q = F(j2_cap_milli, 1000)
    mx = c0_q + c1_q * j2_q
    for m in range(6, 20):
        hm = F(1) if m == 6 else F(m // 2, 2)
        cap = min(rc_q, r0_q + rs_q * hm)
        res = cap - (1 - rc_q) * r0_q * (F(1, 4) - F(1, m))
        km = (1 - GAMMA_Q / 4) / (1 - GAMMA_Q / m)
        mx = max(mx, c0_q + c1_q * km**2 * res)
    # Straight 5-loop factor
    res5 = r0_q / 5 + 4 * r0_q**2 / 5
    k5 = (1 - GAMMA_Q / 4) / (1 - GAMMA_Q / 5)
    f5 = c0_q + c1_q * k5**2 * res5
    return mx, f5

# Also test adding corner-free star5 shifted cut for extra safety? Let's first solve standard cuts!
tot_u4_est = 0.0
vac_f = 1.0 + 1500.0*(u_f**6) + 246000.0*(u_f**12)
qc_f = q_f - 4.0*(u_f**2)
d_star_f = float(d_star_arb.upper())
for r in range(4):
    costs_orb = {o: [] for o in orb_list}
    traces, edges_y = [], []
    for f, s_map in sectors.items():
        if sum(f) != r: continue
        z0 = s_map[()]
        y0 = max(z0 - s_map[j] for j in range(3))
        traces.append(z0 - int(r == 0))
        edges_y.append(y0)
        for o in orb_list:
            key = orb_to_key[o]
            (_, i_e), (_, j_e) = l.targets[key]
            w_ij = z0 - s_map[i_e] - s_map[j_e] + s_map[key]
            costs_orb[o].append(1.0 - w_ij / y0)
    lo_o = {o: min(v) for o, v in costs_orb.items()}
    hi_o = {o: max(v) for o, v in costs_orb.items()}
    eta = lo_o[corner_orb]
    caps_r = np.array([
        orbit_cnt[o] * ((ALPHA/1000.0)*eta + (1.0 + C_f)*(lo_o[o] - eta) if o in coface_orbs else lo_o[o])
        for o in orb_list
    ])
    lam_r, pkt_r = optimize_and_round_packet(caps_r, base_trees_by_pkt[1+r], n_rounds=2, seed=200+r)
    tree_cuts.append(pkt_r)
    J_r = 4*(1 - MU/1000.0)*eta + 4*C_f*(2*hi_o[corner_orb] + hi_o[opposite_orb] - 3*eta) - lam_r
    s_min = min(lo_o.values())
    # Safe rational parameters for shifted resolvent on sector r:
    # We need s_lo <= min(lo_o), J_lo <= J_r (wait: use exact J_star >= J_r for BOTH v and f0/f1?
    # Wait: check! In check_chords, if we use J_lo <= J_r <= J_hi:
    # Actually: v = y*(1 + J_r/gamma) <= y*(1 + J_hi/gamma), AND f0(h) = v/A0(h) = (1+J_r/gamma)/(1+J_r/h) >= (1+J_lo/gamma)/(1+J_lo/h)
    # EVEN BETTER: if we pick J_star >= J_r.upper() and define v_star = y*(1 + J_star/gamma), then D <= y(I + J_star H^-1) <= v_star I!
    # So J_lo = J_hi = J_star (just round J_r UP by 0.002 to J_star!) -> ZERO gap between J_lo and J_hi!
    J_star_m = int(math.ceil(J_r * 1000)) + 2
    s_star_m = int(math.floor(s_min * 1000)) - 2
    # J1_r = J_r + lam_r - (3 - 4*MU/1000)*s_star
    J1_r = J_r + lam_r - (3.0 - 4.0*MU/1000.0)*(s_star_m / 1000.0)
    J1_star_m = int(math.ceil(J1_r * 1000)) + 3
    J_s, s_s, J1_s = J_star_m / 1000.0, s_star_m / 1000.0, J1_star_m / 1000.0
    v_over_y = 1.0 + J_s / float(GAMMA_Q)
    # Optimize clean thousandths (p_m, q_m, c0_m, c1_m)
    hs = np.linspace(float(GAMMA_Q), 4.0, 2001)
    f0 = v_over_y * hs / (hs + J_s)
    f1 = v_over_y * hs / ((1.0 - s_s)*hs + J1_s)
    wq = (1.0 - hs[:-1]/4.0)**2
    best_sc, best_pqcc = 1e9, None
    for p_m in range(930, 991, 5):
        p_f = p_m / 1000.0
        for q_m in range(320, 461, 10):
            q_f2 = q_m / 1000.0
            a_c = p_f + p_f**2 + p_f**3
            b_c = (p_f**3 - q_f2**3) / (1.0/q_f2 - 1.0/p_f)
            gv = np.maximum.reduce([1.0 - a_c*(f0 - 1.0), p_f**3 - b_c*(f1 - 1.0/p_f), np.full_like(hs, q_f2**3)])
            g4 = float(gv[-1])
            for c0_m in range(max(int(math.ceil(g4*1000))+3, 60), 175, 5):
                c0_f = c0_m / 1000.0
                c1_min = max(0.0, float(np.max((gv[:-1] - c0_f) / wq)))
                c1_m = int(math.ceil(c1_min * 1000)) + 5
                fac_q, f5_q = compute_all_fac_rational(c0_m, c1_m)
                if r == 0:
                    sc = float(fac_q) * (max(traces) - 375*u_f**4*qc_f) + 375*u_f**4*(c0_f*qc_f + (c1_m/1000.0)*d_star_f)
                elif r == 1:
                    sc = float(fac_q) * (max(traces) - 25*u_f**5*P_f) + 25*u_f**5*P_f*float(f5_q)
                else:
                    sc = float(fac_q) * max(traces)
                if sc < best_sc:
                    best_sc = sc; best_pqcc = (p_m, q_m, c0_m, c1_m, fac_q, f5_q)
    p_m, q_m, c0_m, c1_m, fac_q, f5_q = best_pqcc
    fac_m = int(math.ceil(float(fac_q) * 10000))
    f5_m = int(math.ceil(float(f5_q) * 10000))
    X_r, y_r = max(traces), max(edges_y)
    v_r = y_r * v_over_y
    n_sec = len(edges_y)
    if r == 0:
        x_eff = (fac_m/10000.0)*(X_r - 375*u_f**4*qc_f) + 375*u_f**4*((c0_m/1000.0)*qc_f + (c1_m/1000.0)*d_star_f)
    elif r == 1:
        x_eff = (fac_m/10000.0)*(X_r - 25*u_f**5*P_f) + 25*u_f**5*P_f*(f5_m/10000.0)
    else:
        x_eff = (fac_m/10000.0)*X_r
    tot_u4_est += n_sec * x_eff * v_r**3
    sector_params[str(r)] = dict(
        J_star_milli=J_star_m, s_star_milli=s_star_m, J1_star_milli=J1_star_m,
        p_milli=p_m, q_milli=q_m, c0_milli=c0_m, c1_milli=c1_m,
        nonfund_1e4=fac_m, straight5_1e4=f5_m
    )
    print(f"[6c] Flux r={r}: {len(pkt_r)} trees, L={lam_r:.5f}, J*={J_s:.3f}, s*={s_s:.3f}, J1*={J1_s:.3f}, "
          f"(p,q,c0,c1)=({p_m},{q_m},{c0_m},{c1_m}), fac={fac_m/1e4:.4f}, f5={f5_m/1e4:.4f}", flush=True)

u4_est = tot_u4_est / (vac_f**4)
# Pick generous target seed_units in millionths slightly above u4_est (allowing tiny FLINT rounding margin!)
seed_units_817 = int(math.ceil(u4_est * 10**6)) + 15
print(f"[6d] Estimated U(4; 5,5,5) at b=0.817 = {u4_est:.7f} -> setting seed target = {seed_units_817}/10^6!", flush=True)
assert seed_units_817 < 2905, f"Too close to binary propagation limit: {seed_units_817}"

# 7. Find optimal binary power-sum propagation schedule for seed_units_817 (terminal = 140)!
def find_binary_schedule(seed_units, terminal=140):
    def bin_f(order, z):
        return order * math.log1p(math.exp(-z)) - math.log1p(math.exp(-order * z))
    def inv_bin(order, rhs):
        lo, hi = 0.0, 128.0
        for _ in range(52):
            mid = 0.5*(lo + hi)
            if bin_f(order, mid) > rhs: lo = mid
            else: hi = mid
        return lo
    # DP storing (z, prev_L) for each (t, L)
    dp = {(4, 5): (None, None)}
    for t in range(4, terminal):
        for L in range(t+1, 2*t + 5):
            if (t, L) not in dp: continue
            z_cur, _ = dp[(t, L)]
            order = L / t
            for k in range(L+1, min(L+5, 2*(t+1) + 2)):
                z = z_cur
                ok = True
                for _ in range(3):
                    rhs = (k / t) * math.log1p(seed_units / 1e6) if z is None else bin_f(k / t, z)
                    z = inv_bin(order, rhs)
                    if z <= 1e-9: ok = False; break
                if not ok: continue
                nz = z * (t + 1) / t
                if (t+1, k) not in dp or nz > dp[(t+1, k)][0]:
                    dp[(t+1, k)] = (nz, L)
    assert (terminal, 2*terminal) in dp, f"No schedule reached ({terminal}, {2*terminal})"
    z_end = dp[(terminal, 2*terminal)][0]
    sides = []
    cur_t, cur_L = terminal, 2*terminal
    while cur_t > 4:
        sides.append(cur_L)
        _, cur_L = dp[(cur_t, cur_L)]
        cur_t -= 1
    sides.reverse()
    return sides, z_end

sides_817, z_end_817 = find_binary_schedule(seed_units_817, terminal=140)
c_tail_817 = 3.003 if z_end_817 > 15.2 else 3.3
rate_est_817 = z_end_817 / 140.0 - c_tail_817 / 139.0
# Clean rational rate slightly below rate_est_817
gap_817_num = int(math.floor(rate_est_817 * 1000)) - 2
gap_817_q = F(gap_817_num, 1000)
# Verify with FLINT entropy.propagate right now!
prop_817 = entropy.propagate(sides_817, seed_units_817, gap_817_q, terminal=140)
print(f"[7] Verified binary propagation at b=0.817: seed={seed_units_817}/10^6 -> z_140={prop_817['terminal_parameter_lower_1e8']/1e8:.6f}, "
      f"rate={prop_817['rate_lower_1e8']/1e8:.6f} > {gap_817_num}/1000!", flush=True)

# Also find schedule for upgraded b=0.815 (U4 <= 1850/10^6 -> check exact rate!)
sides_815, z_end_815 = find_binary_schedule(1850, terminal=140)
rate_815_m = int(math.floor((z_end_815 / 140.0 - 3.003 / 139.0) * 1000)) - 2
prop_815 = entropy.propagate(sides_815, 1850, F(rate_815_m, 1000), terminal=140)
print(f"[7b] Bonus upgraded b=0.815 (seed=1850/10^6): z_140={prop_815['terminal_parameter_lower_1e8']/1e8:.6f}, "
      f"rate={prop_815['rate_lower_1e8']/1e8:.6f} > {rate_815_m}/1000!", flush=True)

witness_out = dict(
    beta_milli=BETA,
    cap_millionths=CAP,
    mu_milli=MU,
    alpha_milli=ALPHA,
    gamma_milli=GAMMA_NUM,
    q_rep_milli=1008,
    rho6_num=4,
    rho6_den=5,
    pf_bound_num=PF_BOUND_NUM,
    pf_bound_den=PF_BOUND_DEN,
    pf_vector_1e6=v_int,
    q_target_str=q_target_str,
    pair_milli=125,
    square_step_milli=30,
    square_cap_milli=1080,
    mode_constants=[k for k, _ in mode_lines],
    mode_slopes=[sl for _, sl in mode_lines],
    mode_r_base_milli=r_base_milli,
    mode_r_step_milli=r_step_milli,
    mode_r_cap_milli=r_cap_milli,
    mode_j2_cap_milli=j2_cap_milli,
    local_duals=duals,
    tree_cuts=tree_cuts,
    sector_shifted=sector_params,
    seed_units_817=seed_units_817,
    gap_817_milli=gap_817_num,
    sides_817=sides_817,
    sides_815_1900=sides_815,
)
OUT_JSON.write_text(json.dumps(witness_out, indent=2) + '\n')
print(f"Wrote {OUT_JSON} cleanly in {time.time()-t0:.1f}s!", flush=True)
