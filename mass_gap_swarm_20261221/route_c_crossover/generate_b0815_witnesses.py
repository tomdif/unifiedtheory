#!/usr/bin/env python3
"""Generate exact integer/rational witnesses for the B = 0.815 strong-coupling mass gap proof:
  - local_duals (BETA=815, CAP=200000, ALPHA=550, MU=721)
  - tree_cuts (5 packets of induced trees of size <= 12, integer millionths, exact rational positive pivots)
  - square.verify parameters, (z, a, d) envelope parameters
  - route_100000 rational propagation route for RectTail.lean / RectThermal.lean
Saves everything to wilson_b0815_witnesses.json.
"""
import sys, json, math, time
from pathlib import Path
from fractions import Fraction as F
from collections import defaultdict, Counter
from itertools import combinations_with_replacement, product, permutations
from math import factorial

import numpy as np
import cvxpy as cp
from scipy.optimize import linprog
from flint import arb as A, ctx

OUT_DIR = Path(__file__).resolve().parent
OUT_JSON = OUT_DIR / 'wilson_b0815_witnesses.json'
SOURCE = Path('/Users/thomasdifiore/yang_mills_mass_gap/circle/plaquette_gap_20261211/physical')
for name in ('memory', 'star', 'fourlink', 'sharp'):
    sys.path.insert(0, str(SOURCE / name))

import lattice as l
import resolvent
import soup
import gram
import cert
import matrices
import square

BETA = 815
UNIT = 10**6
CAP = 200000
ALPHA = 550
MU = 721
C_FRAC = F(CAP, UNIT)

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


def generate_local_duals():
    ctx.prec = 128
    c = cert.c
    c.B = A(BETA) / 1000
    end = c.ceiling(3 * c.B * c.D)
    spans = [(x, min(x+170, end)) for x in range(0, end, 170)]
    vecs = []
    for box in combinations_with_replacement(spans, 4):
        v = cert.cell(box, UNIT)
        v[0] = min(v[0], CAP)
        v[5] = min(v[5], v[4] + (v[0]**2 * (UNIT - v[4]) + UNIT**2 - 1) // UNIT**2)
        vecs.append(v)
    duals = []
    def add(chunk):
        x = [max(v[k] for v in chunk) for k in range(6)]
        if any(matrices.covers(a, x) for a, _ in duals):
            return
        w = matrices.discover(x, MU, ALPHA)
        if w is not None:
            duals.append(w); return
        assert len(chunk) > 1, f'Failed box {x}'
        h = len(chunk) // 2
        add(chunk[:h]); add(chunk[h:])
    add(sorted(vecs, key=lambda x: x[3]))
    for z in duals:
        assert matrices.exact(z, MU, ALPHA) < 0
    assert all(any(matrices.covers(z[0], v) for z in duals) for v in vecs)
    print(f'Certified {len(duals)} exact rational local duals covering {len(vecs)} boxes at BETA={BETA}, MU={MU}, ALPHA={ALPHA}', flush=True)
    return duals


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


def enumerate_short_456():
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


def build_sym_action(states):
    idx = {s: i for i, s in enumerate(states)}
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
            st_perm = np.array([idx[tuple(dmap[d] for d in s)] for s in states], dtype=np.int32)
            actions.append((perm, signs, st_perm))
    return actions


def transform_456_fast(h, u, rho4, rho6, states, rules, actions):
    nS = len(states)
    rows_r = np.array([i for i, j, d, hit in rules])
    cols_r = np.array([j for i, j, d, hit in rules])
    dirs_r = np.array([d for i, j, d, hit in rules])
    wts_r = np.array([rho4 if hit == 4 else (rho6 if hit in (5, 6) else 1.0) for i, j, d, hit in rules])
    stab = [(perm, signs, st_perm) for (perm, signs, st_perm) in actions
            if all(h[perm[i]] == h[i] for i in range(3))]
    modes = [tuple((2*k + j) % 10 for k, j in zip(kvec, h)) for kvec in l.coords]
    mode_to_orbit = {}
    orbit_reps = []
    for p in modes:
        if p in mode_to_orbit: continue
        rep_idx = len(orbit_reps)
        orbit_reps.append(p)
        for perm, signs, st_perm in stab:
            qp = tuple((p[perm[i]] * signs[i]) % 10 for i in range(3))
            if qp not in mode_to_orbit:
                mode_to_orbit[qp] = (rep_idx, st_perm)
    rep_invs, rep_logdets = [], []
    for p in orbit_reps:
        steps = np.array([np.exp(1j * math.pi * (p[0]*d[0]+p[1]*d[1]+p[2]*d[2]) / 5.0) for d in dvec])
        M = np.eye(nS, dtype=np.complex128)
        M[rows_r, cols_r] -= u * steps[dirs_r] * wts_r
        _, ld = np.linalg.slogdet(M)
        rep_logdets.append(ld)
        rep_invs.append(np.linalg.inv(M))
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
    st_by_dir = [[i for i, s in enumerate(states) if s[-1] == d] for d in range(6)]
    needed_triples = set()
    for al in C_arcs.values():
        groups = sorted({(pos, states[st][-1]) for pos, st in al})
        for px, da in groups:
            for py, db in groups:
                needed_triples.add(((px[0]-py[0], px[1]-py[1], px[2]-py[2]), da, db))
    disps_by_pair = defaultdict(list)
    for t, da, db in sorted(needed_triples):
        disps_by_pair[(da, db)].append(t)
    tot_log = 0.0
    mode_info = []
    for p in modes:
        rep_idx, st_perm = mode_to_orbit[p]
        tot_log += -0.5 * rep_logdets[rep_idx]
        mode_info.append((p, rep_idx, np.argsort(st_perm)))
    modes_arr = np.array(modes)
    G_block = {}
    for (da, db), t_list in disps_by_pair.items():
        sa, sb = st_by_dir[da], st_by_dir[db]
        stack = np.empty((125, 132, 132), dtype=np.complex128)
        for m_i, (p, rep_idx, inv_perm) in enumerate(mode_info):
            ia, ib = inv_perm[sa], inv_perm[sb]
            stack[m_i] = rep_invs[rep_idx][np.ix_(ia, ib)]
        t_arr = np.array(t_list)
        phs = np.exp(1j * math.pi * (t_arr @ modes_arr.T) / 5.0) / 125.0
        res = (phs.real @ stack.real.reshape(125, -1) - phs.imag @ stack.imag.reshape(125, -1)).reshape(len(t_list), 132, 132)
        for ti, t in enumerate(t_list):
            G_block[(t, da, db)] = res[ti]
    out = {}
    for key, al in C_arcs.items():
        if not al:
            out[key] = tot_log; continue
        m = len(al)
        R = np.empty((m, m), dtype=np.float64)
        blocks = defaultdict(list)
        for idx_a, (pos, st) in enumerate(al):
            blocks[(pos, states[st][-1])].append(idx_a)
        for (px, da), ix in blocks.items():
            for (py, db), iy in blocks.items():
                t = (px[0]-py[0], px[1]-py[1], px[2]-py[2])
                R[np.ix_(ix, iy)] = G_block[(t, da, db)]
        sign, ld = np.linalg.slogdet(R)
        assert sign > 0
        out[key] = tot_log - 0.5 * ld
    return out


def aux_transform_fast(h, u_aux):
    S6 = resolvent.states[:6]
    jumps6 = resolvent.rules(False)
    modes = [tuple((2*k + j) % 10 for k, j in zip(kvec, h)) for kvec in l.coords]
    tot_log = 0.0
    invs = []
    for p in modes:
        steps = [u_aux * np.exp(1j * math.pi * (p[0]*d[0]+p[1]*d[1]+p[2]*d[2]) / 5.0) for d in dvec]
        M = np.eye(6, dtype=np.complex128)
        for i, j, d, _ in jumps6: M[i, j] -= steps[d]
        _, ld = np.linalg.slogdet(M)
        tot_log += -0.5 * ld
        invs.append(np.linalg.inv(M))
    C_arcs = {key: resolvent.arcs(es, S6) for key, es in l.targets.items()}
    needed_disps = sorted({(x[0]-y[0], x[1]-y[1], x[2]-y[2]) for al in C_arcs.values() for x, _ in al for y, _ in al})
    disp_arr = np.array(needed_disps)
    G_disp = {t: np.zeros((6, 6), dtype=np.float64) for t in needed_disps}
    for p, invM in zip(modes, invs):
        phs = np.exp(1j * math.pi * (disp_arr @ np.array(p)) / 5.0)
        for ti, t in enumerate(needed_disps):
            G_disp[t] += np.real(phs[ti] * invM) / 125.0
    out = {}
    for key, al in C_arcs.items():
        if not al: out[key] = tot_log; continue
        R = np.array([[G_disp[(x[0]-y[0], x[1]-y[1], x[2]-y[2])][i, j] for y, j in al] for x, i in al])
        _, ld = np.linalg.slogdet(R)
        out[key] = tot_log - 0.5 * ld
    return out


def optimize_and_round_packet(caps_vec, C_val, base_trees, n_rounds=6, seed=42):
    """Find high-Lambda induced tree packet (size <= 12) and round to exact certified integer millionths."""
    def cut_A(J_edges):
        edges = list(J_edges)
        m = len(edges)
        flags = np.array([C_val if x in l.faces[e0] else 0.0 for x in edges])
        M0 = np.zeros((m, m))
        for i, x in enumerate(edges):
            M0[i, i] = 1.0 - flags[i]**2
            for j, y in enumerate(edges):
                if i != j:
                    M0[i, j] = -C_val * (1.0 if y in l.faces[x] else 0.0) - flags[i]*flags[j]
        if np.linalg.eigvalsh(M0)[0] <= 1e-6:
            return None
        D_sqrt = np.sqrt(1.0 - flags**2)
        A_mat = (D_sqrt[:, None] * np.linalg.inv(M0)) * D_sqrt[None, :]
        return A_mat, [orb_idx[orbit_map[x]] for x in edges], m

    # Shrink caps slightly (0.9992) during optimization so upward rounding of weights stays strictly feasible!
    caps_safe = caps_vec * 0.9990
    rng = np.random.default_rng(seed)
    active = list(base_trees)
    best_val = 0.0
    best_sol = None
    for rd in range(n_rounds):
        mats, valid_trees = [], []
        for T in active:
            res = cut_A(l.boundary(T))
            if res is not None:
                mats.append(res); valid_trees.append(T)
        lams = cp.Variable(len(mats), nonneg=True)
        ws = [cp.Variable(m, nonneg=True) for _, _, m in mats]
        cons = []
        orb_exprs = [[] for _ in range(len(orb_list))]
        for ti, (A_mat, orbs, m) in enumerate(mats):
            cons.append(cp.diag(ws[ti]) - lams[ti] * A_mat >> 0)
            for k, o in enumerate(orbs): orb_exprs[o].append(ws[ti][k])
        cap_cons = []
        for o in range(len(orb_list)):
            c = (cp.sum(orb_exprs[o]) <= caps_safe[o]) if orb_exprs[o] else None
            cap_cons.append(c)
            if c is not None: cons.append(c)
        prob = cp.Problem(cp.Maximize(cp.sum(lams)), cons)
        val = float(prob.solve(solver='CLARABEL'))
        if val > best_val:
            best_val = val
            best_sol = [(valid_trees[i], float(lams.value[i]), ws[i].value)
                        for i in range(len(mats)) if lams.value[i] > 5e-4]
        if rd == n_rounds - 1: break
        prices = np.array([c.dual_value if c is not None else 0.0 for c in cap_cons])
        kept = [valid_trees[i] for i in range(len(mats)) if lams.value[i] > 5e-4]
        cands = []
        for sz in [6, 7, 8, 9, 10, 12]:
            for _ in range(120):
                cur = {l.O}
                ok = True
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
                for _ in range(6):
                    Av = A_mat @ v
                    v = np.sqrt(p_e * Av / (A_mat @ (p_e / v) + 1e-18))
                    v /= np.linalg.norm(v)
                w = (A_mat @ v) / v
                rc = float(np.dot(prices[orbs], w))
                if rc < 0.997: cands.append((rc, frozenset(cur)))
        cands.sort(key=lambda x: x[0])
        active = kept + [T for _, T in cands[:12]]

    # Round each tree in best_sol to exact integer millionths and check exact rational positive_pivots!
    packet = []
    used = Counter()
    total_lam = F(0)
    for T, lam_f, w_arr in best_sol:
        edges = l.boundary(T)
        # Round weights UP with small margin, round lambda DOWN until exact rational positive_pivots passes!
        w_ints = [max(1, int(math.ceil(float(w) * UNIT)) + 2) for w in w_arr]
        lam_int = int(math.floor(lam_f * UNIT)) - 5
        flags = [C_FRAC if x in l.faces[e0] else F(0) for x in edges]
        while lam_int > 0:
            lam_q = F(lam_int, UNIT)
            w_qs = [F(wi, UNIT) for wi in w_ints]
            mat = [[(1 - lam_q/w_qs[i])*(1 - flags[i]**2) if i == j else
                    -C_FRAC*int(edges[j] in l.faces[edges[i]]) - flags[i]*flags[j]
                    for j in range(len(edges))] for i in range(len(edges))]
            if positive_pivots(mat):
                break
            lam_int -= max(1, int(0.001 * lam_int))
        assert lam_int > 0
        for x, wi in zip(edges, w_ints):
            used[orb_idx[orbit_map[x]]] += F(wi, UNIT)
        total_lam += F(lam_int, UNIT)
        packet.append(dict(
            vertices=[list(v) for v in sorted(T)],
            lambda_millionths=lam_int,
            weights_millionths=w_ints,
        ))
    # Verify exact orbit capacities with small safety buffer
    for o_i, u_val in used.items():
        assert float(u_val) <= caps_vec[o_i] * 0.9999, f'Orbit {o_i} exceeded: {float(u_val)} > {caps_vec[o_i]}'
    return float(total_lam), packet


def find_rational_route(x0_num, x0_den=10**6, max_l=200):
    """Find a short, exact rational integer-clock route (t, l) -> (t_fin, 2*t_fin) with 1600*x <= 1 and small R."""
    # First run DP in float to find optimal (m, k) schedule from (4, 5) to (t_fin, 2*t_fin)
    x0 = x0_num / x0_den
    def min_r(x, t, l_len, k):
        if k*math.log1p(x) + t*math.log(2) >= l_len*math.log(2):
            return None
        lo, hi = 0.0, 1.0
        for _ in range(55):
            mid = 0.5*(lo + hi)
            if k*math.log1p(x) + t*math.log1p(mid**l_len) < l_len*math.log1p(mid**t): hi = mid
            else: lo = mid
        return hi
    def step_3d(x, t, l_len, k):
        xx = x
        rs = []
        for _ in range(3):
            r = min_r(xx, t, l_len, k)
            if r is None: return None
            rs.append(r)
            xx = r**t
        return rs

    # DP recording predecessors
    best = {(4, 5): x0}
    parent = {}
    best_final = (1.0, None)
    for l_len in range(5, max_l):
        ts = [t for (t, ll) in best if ll == l_len]
        for t in ts:
            x = best[(t, l_len)]
            if l_len >= 2*t and x <= 1/1600 and 81*x < 1.0:
                r_eff = (81*x)**(1.0/t)
                if r_eff < best_final[0]:
                    best_final = (r_eff, (t, l_len))
            for k in range(l_len+1, min(2*l_len+1, l_len+25, max_l+1)):
                rs = step_3d(x, t, l_len, k)
                if rs is None or rs[-1] >= 0.999: continue
                r = rs[-1]
                ms = range(t+1, k) if k <= 40 else sorted(set([t+1, t+2, k//2, int(0.6*k), int(0.7*k), int(0.8*k), k-1]))
                for m in ms:
                    if m <= t or m >= k: continue
                    xm = r**m
                    if xm < best.get((m, k), 1e9):
                        best[(m, k)] = xm
                        parent[(m, k)] = (t, l_len)
    assert best_final[1] is not None, f'No route found from x0={x0}'
    # Reconstruct schedule
    sched = []
    cur = best_final[1]
    while cur != (4, 5):
        prev = parent[cur]
        sched.append(cur)
        cur = prev
    sched.reverse()
    # Now convert to exact rational choices in units of 10^-5 (strictly verified with Fraction!)
    x = F(x0_num, x0_den)
    t, l_len = 4, 5
    rows = []
    for m, k in sched:
        r_ints = []
        for _ in range(3):
            lo, hi = 0, 100000
            while hi - lo > 1:
                mid = (lo + hi) // 2
                rf = F(mid, 100000)
                if (1 + x)**k * (1 + rf**l_len)**t < (1 + rf**t)**l_len:
                    hi = mid
                else:
                    lo = mid
            rf = F(hi, 100000)
            assert (1 + x)**k * (1 + rf**l_len)**t < (1 + rf**t)**l_len
            r_ints.append(hi)
            x = rf**t
        rows.append([m, k, r_ints[0], r_ints[1], r_ints[2]])
        t, l_len, x = m, k, F(r_ints[2], 100000)**m
    assert l_len >= 2*t and 1600*x <= 1
    # Find clean rational R_num / 1000 with 81 * x <= R^t
    r_float = float((81 * float(x))**(1.0 / t))
    R_num = int(math.ceil(r_float * 1000))
    while 81 * x > F(R_num, 1000)**t:
        R_num += 1
    print(f'Certified exact rational route from x0={x0_num}/{x0_den}: {len(rows)} steps -> (t={t}, l={l_len}), R={R_num}/1000 (gap >= {-math.log(R_num/1000):.5f})', flush=True)
    return rows, t, l_len, R_num


def main():
    t0 = time.time()
    duals = generate_local_duals()
    states, rules = build_dfa_456()
    actions = build_sym_action(states)
    short456 = enumerate_short_456()

    ctx.prec = 128
    beta = A(BETA) / 1000
    u_arb = soup.char(1, beta)
    u = float(u_arb)
    q_star = F(10085, 10000)
    rho4 = float(F(2, 3) * q_star**2)
    rho6 = 0.80
    c = float(soup.char(2, 4*beta))
    P = 1 + 3*c**3
    R_val = 1 + 3*c**2
    Z = A(1); N = 3*soup.char(2, beta)
    for j in range(1, 12):
        hh = soup.char(j, 3*beta)**4
        Z -= (j+1)**2 * hh * soup.char(j, beta)
        N += (j+1) * hh * sum((k+1)*soup.char(k, beta) for k in range(abs(j-2), j+3, 2))
    E = 2*13**2*((3*beta/2)**12/factorial(13))**4
    Q = float(1 + (N + 3*E)/(Z - E))
    coeff = {3: P, 2: R_val, -2: 4*rho4**3, 1: 4*rho4**2, 0: 4.0}
    corr = defaultdict(Counter)
    for ((n, m, a4, a56, k), f), row in short456.items():
        new = Q if n == 4 else coeff[k]*rho4**m
        tail = P*(rho4**a4)*(rho6**a56) + 3*(rho4**0.5)**n
        change = (u**n)*(new - tail)/(2*n)
        for key in l.targets:
            corr[f][key] += row[key]*change
    print(f'Computing float64 sectors for tree-cut optimization ({time.time()-t0:.1f}s)...', flush=True)
    logs = {}
    for h in l.bits:
        base = transform_456_fast(h, u, rho4, rho6, states, rules, actions)
        aux = aux_transform_fast(h, u*(rho4**0.5))
        logs[h] = {k: P*base[k] + 3*aux[k] + sum(l.sign(h, f)*corr[f][k] for f in l.bits) for k in l.targets}
    sectors = {}
    for f in l.bits:
        sectors[f] = {k: sum(l.sign(h, f)*math.exp(logs[h][k]) for h in l.bits)/8.0 for k in l.targets}
    for k, edges in l.targets.items():
        cnt = 375 - 4*len(edges) + int(len(edges) == 2 and edges[1] in l.faces[edges[0]])
        sectors[l.O][k] -= cnt * 4 * u**6

    orig_data = json.loads(Path('/Users/thomasdifiore/unifiedtheory/data/wilson_strong_extension.json').read_text())
    orig_trees = [frozenset(tuple(x) for x in r['vertices']) for r in orig_data['tree_cuts'][0]]

    # Generate 5 exact rational tree-cut packets!
    packets = []
    C_val = float(C_FRAC)
    alpha_f = ALPHA / 1000.0
    mu_f = MU / 1000.0
    cap_heat = np.array([(alpha_f if o in coface_orbs else 1.0) * orbit_cnt[o] for o in orb_list])
    lam_heat, pkt0 = optimize_and_round_packet(cap_heat, C_val, orig_trees, n_rounds=7, seed=101)
    packets.append(pkt0)
    gamma_exact = 4*mu_f - 3 + lam_heat
    gamma_int = int(math.floor(gamma_exact * 1000)) # rounded down to thousandths
    gamma_f = gamma_int / 1000.0
    print(f'Packet 0 (heat): {len(pkt0)} trees, lam_heat={lam_heat:.6f}, gamma={gamma_exact:.6f} >= {gamma_f:.3f}', flush=True)

    raw = 0.0
    v0 = y0 = 0.0
    for r in range(4):
        costs = {o: [] for o in orb_list}
        traces, ys = [], []
        for f, s in sectors.items():
            if sum(f) != r: continue
            z = s[()]
            y = max(z - s[j] for j in range(3))
            traces.append(z - int(r == 0))
            ys.append(y)
            for o, key in orb_to_key.items():
                (_, i), (_, j) = l.targets[key]
                w = z - s[i] - s[j] + s[key]
                costs[o].append(1.0 - w/y)
        lo = {o: min(v) for o, v in costs.items()}
        hi = {o: max(v) for o, v in costs.items()}
        eta = lo[corner_orb]
        caps_r = np.array([(alpha_f*eta + (1 + C_val)*(lo[o] - eta) if o in coface_orbs else lo[o]) * orbit_cnt[o]
                           for o in orb_list])
        lam_r, pkt_r = optimize_and_round_packet(caps_r, C_val, orig_trees, n_rounds=6 if r == 0 else 3, seed=200+r)
        packets.append(pkt_r)
        J = 4*(1 - mu_f)*eta + 4*C_val*(2*hi[corner_orb] + hi[opposite_orb] - 3*eta) - lam_r
        x_r, y_r = max(traces), max(ys)
        v_r = y_r * (1 + J / gamma_f)
        raw += len(ys) * x_r * v_r**3
        print(f'Packet {r+1} (r={r}): {len(pkt_r)} trees, lam={lam_r:.6f}, J={J:.5f}, y={y_r:.5f}, v={v_r:.5f}', flush=True)
        if r == 0:
            v0, y0 = v_r, y_r

    # Find exact square.verify residual and optimal rational envelope (z, a, d)!
    ctx.prec = 128
    res_arb = square.verify(A(BETA)/1000, A(3)/100, A(108)/100)
    res_f = float(res_arb.upper())
    print(f'square.verify(0.815, 0.03, 1.08) -> residual <= {res_f:.8f}', flush=True)
    z_int = int(math.ceil((y0 / v0) * 1000)) + 2
    z_f = z_int / 1000.0
    hs = np.linspace(gamma_f, 20.0, 5000)
    fh = (z_f + (1 - z_f)*gamma_f/hs)**3
    Qc = Q - 4*u**2
    A_e = np.column_stack([-np.ones_like(hs), -(1 - hs/4.0)**2])
    r4 = linprog([Qc, res_f], A_ub=A_e, b_ub=-fh, bounds=[(0,None),(0,None)], method='highs')
    a_int = int(math.ceil(r4.x[0] * 1000)) + 2
    d_int = int(math.ceil(r4.x[1] * 1000)) + 2
    # Certify envelope immediately in flint!
    square.envelope(A(gamma_int)/1000, A(z_int)/1000, A(a_int)/1000, A(d_int)/1000)
    P_star = (a_int/1000.0)*Qc + (d_int/1000.0)*res_f
    vac = 1 + 1500*u**6 + 246000*u**12
    u4 = (raw - 375*u**4*v0**3*(Qc - P_star)) / vac**4
    print(f'Envelope (z={z_int}, a={a_int}, d={d_int}): P*={P_star:.6f}, U4_est={u4:.8f}', flush=True)

    # Choose conservative fourth-moment target slightly above u4!
    target_u4_millionths = int(math.ceil(u4 * 10**6)) + 15
    route_rows, t_fin, l_fin, R_num = find_rational_route(target_u4_millionths, 10**6, max_l=200)

    record = dict(
        beta_thousandths=BETA,
        cap_millionths=CAP,
        alpha_thousandths=ALPHA,
        mu_thousandths=MU,
        gamma_thousandths=gamma_int,
        q_star_ten_thousandths=10085,
        rho6_thousandths=800,
        square_a_hundredths=3,
        square_b_hundredths=108,
        env_z_thousandths=z_int,
        env_a_thousandths=a_int,
        env_d_thousandths=d_int,
        fourth_target_millionths=target_u4_millionths,
        final_time=t_fin,
        final_side=l_fin,
        ratio_thousandths=R_num,
        local_duals=duals,
        tree_cuts=packets,
        route_100000=route_rows,
    )
    OUT_JSON.write_text(json.dumps(record, indent=2) + '\n')
    print(f'Wrote {OUT_JSON} in {time.time()-t0:.1f}s!!', flush=True)


if __name__ == '__main__':
    main()
