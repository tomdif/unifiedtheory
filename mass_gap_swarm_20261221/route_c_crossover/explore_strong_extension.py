#!/usr/bin/env python3
"""Explore maximum certifiable strong-coupling endpoint B > 0.81 using:
  1. 4+5(torus)+6-step return memory DFA (792 states, rho4 = 2 q_*^2 / 3, rho6 = 0.80)
  2. Multi-plaquette reflection-positivity vacuum lower bound L_new(u) = 1 + 1500 u^6 + 15375*16 u^12
  3. Larger induced trees (sizes 6..12) + optimized (ALPHA, MU) local inequality
  4. Single-plaquette + 67,875 edge-disjoint 2-plaquette A_0^3 residual discount
  5. Exact symmetry-orbit resolvent computation for all 8 twists and all 44 pair orbits
"""
import sys, math, time, json
from pathlib import Path
from collections import defaultdict, Counter
from itertools import combinations_with_replacement, product
from math import factorial

import numpy as np
import cvxpy as cp
from scipy.optimize import linprog
from flint import arb as A, ctx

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

# Extend lattice.targets with all 44 pair orbits (exactly like wilson_strong_extension.py)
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
assert len(seen_orbs) == 44
orb_to_key = {orbit_map[l.targets[k][1]]: k for k in l.cutkeys}
orb_list = sorted(orb_to_key.keys())
orb_idx = {o: i for i, o in enumerate(orb_list)}
corner_orb = orbit_map[l.targets[0, 1][1]]
opposite_orb = orbit_map[l.targets[0, 1, 'p'][1]]
coface_orbs = {corner_orb, opposite_orb}

dvec = l.dvec


def build_dfa_456():
    walks = []
    def dfs(w, disp):
        n = len(w)
        if n == 4 and disp == (0, 0, 0):
            walks.append((w, 4)); return
        if n == 5 and all(c % 5 == 0 for c in disp) and disp != (0, 0, 0):
            walks.append((w, 5)); return
        if n == 6 and disp == (0, 0, 0):
            walks.append((w, 6)); return
        if n == 6:
            return
        for d in range(6):
            if w and d == (w[-1] ^ 1):
                continue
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
            if d == (s[-1] ^ 1):
                continue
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
        if k == 2 and len(sing) == 2:
            k = -2
        f = tuple((w.count(2*i) + w.count(2*i+1)) % 2 for i in l.J)
        used = max(w)//2 + 1
        divisor = [0, 8, 2, 1][used]
        row = H[(n, m, a4, a56, k), f, divisor]
        row['total'] += 125
        for x, i in es:
            row[i] += 1
        for ((x, i), (y, j)) in [(a, b) for a in es for b in es if a != b]:
            aa = (i, j, l.minus(y, x))
            if aa in hits:
                row[aa] += 1
    out = defaultdict(Counter)
    for (s, f, divisor), row in H.items():
        for m_idx, (p, g) in enumerate(l.rots):
            y = tuple(f[p.index(i)] for i in l.J)
            z = out[s, y]
            for k, e in l.targets.items():
                count = row['total'] - sum(row[p.index(i)] for x, i in e)
                if len(e) == 2:
                    count += row[pre[k, m_idx]]
                z[k] += count * (8 // divisor)
    for key, z in out.items():
        for k in z:
            assert z[k] % 8 == 0
            z[k] //= 8
    return out


def build_sym_action(states):
    """Build exact state permutation for every signed axis permutation in l.rots."""
    idx = {s: i for i, s in enumerate(states)}
    sym_perms = []
    for p, _ in l.rots:
        # extract (p, v) from l.rots order! Remember l.rotations() iterates permutations(J) then product([-1,1], repeat=3)
        pass
    from itertools import permutations
    actions = []
    for perm in permutations(range(3)):
        for signs in product([-1, 1], repeat=3):
            # maps direction d (axis a=d//2, sign s=1-2*(d%2)) to new axis perm.index(a) with sign s*signs[new_ax]
            # Check consistency with l.rotations(): q(x)[i] = x[perm[i]] * signs[i]
            # So unit vector e_{perm[i]} maps to signs[i] * e_i!
            # Thus axis a = perm[i] maps to i = perm.index(a) with sign flip signs[i]!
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
    """Exact float64 computation of all 48 target logs for 4+5+6 DFA at twist h using symmetry orbits!"""
    nS = len(states)
    rows_r = np.array([i for i, j, d, hit in rules])
    cols_r = np.array([j for i, j, d, hit in rules])
    dirs_r = np.array([d for i, j, d, hit in rules])
    wts_r = np.array([rho4 if hit == 4 else (rho6 if hit in (5, 6) else 1.0) for i, j, d, hit in rules])

    # Symmetries preserving h (mod 2): (perm, signs) s.t. h[perm[i]] == h[i]
    stab = [(perm, signs, st_perm) for (perm, signs, st_perm) in actions
            if all(h[perm[i]] == h[i] for i in range(3))]

    # Partition 125 modes p = 2*k + h into orbits under stab!
    # Map mode p -> q(p) where q(p)[i] = (p[perm[i]] * signs[i]) % 10
    modes = [tuple((2*k + j) % 10 for k, j in zip(kvec, h)) for kvec in l.coords]
    mode_to_orbit = {}
    orbit_reps = []
    for p in modes:
        if p in mode_to_orbit:
            continue
        rep_idx = len(orbit_reps)
        orbit_reps.append(p)
        for perm, signs, st_perm in stab:
            qp = tuple((p[perm[i]] * signs[i]) % 10 for i in range(3))
            if qp not in mode_to_orbit:
                mode_to_orbit[qp] = (rep_idx, st_perm)

    # Invert ONLY len(orbit_reps) matrices (10 for r=0,3; 18 for r=1,2)!!
    rep_invs = []
    rep_logdets = []
    for p in orbit_reps:
        steps = np.array([np.exp(1j * math.pi * (p[0]*d[0]+p[1]*d[1]+p[2]*d[2]) / 5.0) for d in dvec])
        M = np.eye(nS, dtype=np.complex128)
        M[rows_r, cols_r] -= u * steps[dirs_r] * wts_r
        sign, ld = np.linalg.slogdet(M)
        rep_logdets.append(ld)
        rep_invs.append(np.linalg.inv(M))

    # Reconstruct full 125 invs via permutation: inv(qp)[st_perm[i], st_perm[j]] = inv(p)[i, j]
    # i.e. inv(qp) = inv(p)[inv_perm, :][:, inv_perm]
    tot_log = 0.0
    # Compute all needed displacement blocks invsub[disp] = (1/125) sum_p inv(p) * exp(i pi p.disp / 5)!
    # First collect which displacements (x - y) occur among arcs of targets!
    # Lift arcs just like resolvent.py!
    C_arcs = {}
    for key, es in l.targets.items():
        arc_list = []
        for x, i in es:
            first = tuple(z if z < 3 else z - 5 for z in x)
            last = tuple(z + y for z, y in zip(first, l.axes[i]))
            for d_idx, s in enumerate(states):
                if s[-1] == 2*i: arc_list.append((last, d_idx))
                if s[-1] == 2*i + 1: arc_list.append((first, d_idx))
        C_arcs[key] = arc_list

    # Accumulate Fourier transform G_disp[t] = (1/125) sum_p exp(i pi p.t / 5) * inv(p) using C BLAS!
    # First stack all 125 reconstructed invM matrices? Wait: 125 * 792 * 792 is 1.2 GB, so instead
    # compute ONLY for the 6x6 blocks (dir_a, dir_b) that actually appear at each displacement t!
    # Wait: even simpler, store invM ONLY for the 10..18 orbit reps and sum per-orbit!
    # For each rep r, gather the list of (p, st_perm) in its orbit:
    # Actually, 125 * 792 * 792 float64 real/imag split: we only have <= 45 displacements,
    # and in fact by chunking rows in blocks of 132 (each dir block!), memory is ONLY 125*132*792*16 = 200 MB
    # and BLAS matmul takes 0.05s!!
    st_by_dir = [[i for i, s in enumerate(states) if s[-1] == d] for d in range(6)]
    # Collect which (disp, dir_a, dir_b) triples are actually needed across all targets!
    needed_triples = set()
    for arc_list in C_arcs.values():
        # each arc is (pos, st); group by (pos, last_dir)
        groups = sorted({(pos, states[st][-1]) for pos, st in arc_list})
        for px, da in groups:
            for py, db in groups:
                needed_triples.add(((px[0]-py[0], px[1]-py[1], px[2]-py[2]), da, db))
    # Map (da, db) -> list of needed disps
    disps_by_pair = defaultdict(list)
    for t, da, db in sorted(needed_triples):
        disps_by_pair[(da, db)].append(t)

    # Precompute inv_perm for all 125 modes
    mode_info = []
    for p in modes:
        rep_idx, st_perm = mode_to_orbit[p]
        tot_log += -0.5 * rep_logdets[rep_idx]
        mode_info.append((p, rep_idx, np.argsort(st_perm)))

    modes_arr = np.array(modes) # (125, 3)
    # Now for each needed (da, db) pair, assemble (125, 132, 132) and do ONE BLAS tensordot!
    G_block = {} # (t, da, db) -> (132, 132) float64
    for (da, db), t_list in disps_by_pair.items():
        sa, sb = st_by_dir[da], st_by_dir[db]
        stack = np.empty((125, 132, 132), dtype=np.complex128)
        for m_i, (p, rep_idx, inv_perm) in enumerate(mode_info):
            ia = inv_perm[sa]
            ib = inv_perm[sb]
            stack[m_i] = rep_invs[rep_idx][np.ix_(ia, ib)]
        t_arr = np.array(t_list) # (D, 3)
        phs = np.exp(1j * math.pi * (t_arr @ modes_arr.T) / 5.0) / 125.0 # (D, 125)
        # Real part of phs @ stack = Re(phs)@Re(stack) - Im(phs)@Im(stack)
        flat_re = stack.real.reshape(125, -1)
        flat_im = stack.imag.reshape(125, -1)
        res = (phs.real @ flat_re - phs.imag @ flat_im).reshape(len(t_list), 132, 132)
        for ti, t in enumerate(t_list):
            G_block[(t, da, db)] = res[ti]

    # Evaluate minor determinants for all targets!
    out = {}
    for key, arc_list in C_arcs.items():
        if not arc_list:
            out[key] = tot_log
            continue
        m = len(arc_list)
        R = np.empty((m, m), dtype=np.float64)
        # Partition arc_list by (pos, last_dir) — each block has size 132!
        blocks = defaultdict(list)
        for idx_a, (pos, st) in enumerate(arc_list):
            blocks[(pos, states[st][-1])].append(idx_a)
        for (px, da), ix in blocks.items():
            for (py, db), iy in blocks.items():
                t = (px[0]-py[0], px[1]-py[1], px[2]-py[2])
                R[np.ix_(ix, iy)] = G_block[(t, da, db)]
        sign, ld = np.linalg.slogdet(R)
        assert sign > 0, f'Non-positive minor det for {key}'
        out[key] = tot_log - 0.5 * ld
    return out


def aux_transform_fast(h, u_aux):
    """Exact float64 6-state resolvent for all targets."""
    S6 = resolvent.states[:6]
    jumps6 = resolvent.rules(False)
    modes = [tuple((2*k + j) % 10 for k, j in zip(kvec, h)) for kvec in l.coords]
    tot_log = 0.0
    invs = []
    for p in modes:
        steps = [u_aux * np.exp(1j * math.pi * (p[0]*d[0]+p[1]*d[1]+p[2]*d[2]) / 5.0) for d in dvec]
        M = np.eye(6, dtype=np.complex128)
        for i, j, d, _ in jumps6:
            M[i, j] -= steps[d]
        sign, ld = np.linalg.slogdet(M)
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
        if not al:
            out[key] = tot_log; continue
        m = len(al)
        R = np.array([[G_disp[(x[0]-y[0], x[1]-y[1], x[2]-y[2])][i, j] for y, j in al] for x, i in al])
        sign, ld = np.linalg.slogdet(R)
        out[key] = tot_log - 0.5 * ld
    return out


def optimize_tree_cuts(caps, C_val, base_trees, n_rounds=5, seed=42):
    """Iterative SDP pricing to find high-Lambda induced tree packets of size 6..12."""
    def cut_A(J_edges):
        edges = sorted(J_edges)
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
        A = (D_sqrt[:, None] * np.linalg.inv(M0)) * D_sqrt[None, :]
        return A, [orb_idx[orbit_map[x]] for x in edges], m

    rng = np.random.default_rng(seed)
    active = list(base_trees)
    best_val = 0.0
    best_sol = None
    for rd in range(n_rounds):
        mats = []
        valid_trees = []
        for T in active:
            res = cut_A(l.boundary(T))
            if res is not None:
                mats.append(res); valid_trees.append(T)
        lams = cp.Variable(len(mats), nonneg=True)
        ws = [cp.Variable(m, nonneg=True) for _, _, m in mats]
        cons = []
        orb_exprs = [[] for _ in range(len(orb_list))]
        for ti, (A, orbs, m) in enumerate(mats):
            cons.append(cp.diag(ws[ti]) - lams[ti] * A >> 0)
            for k, o in enumerate(orbs):
                orb_exprs[o].append(ws[ti][k])
        cap_cons = []
        for o in range(len(orb_list)):
            c = (cp.sum(orb_exprs[o]) <= caps[o]) if orb_exprs[o] else None
            cap_cons.append(c)
            if c is not None: cons.append(c)
        prob = cp.Problem(cp.Maximize(cp.sum(lams)), cons)
        val = float(prob.solve(solver='CLARABEL'))
        if val > best_val:
            best_val = val
            best_sol = [(valid_trees[i], float(lams.value[i]), ws[i].value)
                        for i in range(len(mats)) if lams.value[i] > 1e-5]
        if rd == n_rounds - 1:
            break
        prices = np.array([c.dual_value if c is not None else 0.0 for c in cap_cons])
        kept = [valid_trees[i] for i in range(len(mats)) if lams.value[i] > 1e-5]
        cands = []
        for sz in [6, 7, 8, 9, 10, 12]:
            for _ in range(100):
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
                A, orbs, m = res
                p_e = np.array([prices[o] + 1e-6 for o in orbs])
                v = np.sqrt(p_e)
                for _ in range(6):
                    Av = A @ v
                    v = np.sqrt(p_e * Av / (A @ (p_e / v) + 1e-18))
                    v /= np.linalg.norm(v)
                w = (A @ v) / v
                rc = float(np.dot(prices[orbs], w))
                if rc < 0.997:
                    cands.append((rc, frozenset(cur)))
        cands.sort(key=lambda x: x[0])
        active = kept + [T for _, T in cands[:12]]
    return best_val, best_sol


def main():
    t0 = time.time()
    states, rules = build_dfa_456()
    actions = build_sym_action(states)
    short456 = enumerate_short_456()
    print(f'Init DFA ({len(states)} states) + short456 in {time.time()-t0:.2f}s', flush=True)

    orig_data = json.loads(Path('/Users/thomasdifiore/unifiedtheory/data/wilson_strong_extension.json').read_text())
    orig_trees = [frozenset(tuple(x) for x in r['vertices']) for r in orig_data['tree_cuts'][0]]

    # Test B = 0.815, 0.816, 0.817, 0.818!
    for b_int, cap_val, alpha_val, mu_val in [
        (815, 0.2000, 0.55, 0.720),
        (816, 0.2002, 0.55, 0.719),
        (817, 0.2005, 0.55, 0.718),
        (818, 0.2007, 0.55, 0.717),
    ]:
        t1 = time.time()
        ctx.prec = 128
        beta = A(b_int) / 1000
        u = float(soup.char(1, beta))
        def radial(j, x): return A(1) if x.is_zero() else factorial(j+1)*x.bessel_i(j+1)/(x/2)**(j+1)
        q_lo = (radial(0, beta)*radial(2, beta)/radial(1, beta)**2).sqrt()
        q_crude = beta / (4 * soup.char(1, beta))
        q_star = max(float(q_lo.upper()) + 0.0004, float(q_crude.upper())/1.02 + 0.0003)
        rho4 = 2 * q_star**2 / 3
        rho6 = 0.8000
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
        # Optimize heat gap packet with larger trees!
        cap_heat = np.array([(alpha_val if o in coface_orbs else 1.0) * orbit_cnt[o] for o in orb_list])
        lam_heat, _ = optimize_tree_cuts(cap_heat, cap_val, orig_trees, n_rounds=5, seed=10)
        gamma = 4*mu_val - 3 + lam_heat
        # Compute flux packets!
        raw = 0.0
        v0 = y0 = 0.0
        for r in range(4):
            costs = {o: [] for o in orb_list}
            traces = []; ys = []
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
            caps_r = np.array([(alpha_val*eta + (1+cap_val)*(lo[o]-eta) if o in coface_orbs else lo[o]) * orbit_cnt[o] for o in orb_list])
            lam_r, _ = optimize_tree_cuts(caps_r, cap_val, orig_trees, n_rounds=4 if r == 0 else 2, seed=20+r)
            J = 4*(1-mu_val)*eta + 4*cap_val*(2*hi[corner_orb] + hi[opposite_orb] - 3*eta) - lam_r
            x_r = max(traces); y_r = max(ys); v_r = y_r * (1 + J/gamma)
            raw += len(ys) * x_r * v_r**3
            if r == 0:
                v0, y0 = v_r, y_r
                J0, lam0, x0 = J, lam_r, x_r
        # Optimize 1-plaquette and 2-plaquette A_0^3 envelopes!
        z_rat = y0 / v0
        hs = np.linspace(gamma, 20.0, 4000)
        fh = (z_rat + (1 - z_rat)*gamma/hs)**3
        Qc = Q - 4*u**2
        D_star = 0.3465
        A_e = np.column_stack([-np.ones_like(hs), -(1 - hs/4.0)**2])
        r4 = linprog([Qc, D_star], A_ub=A_e, b_ub=-fh, bounds=[(0,None),(0,None)], method='highs')
        P4 = r4.fun
        # 2-plaquette disjoint (67875 pairs): D0*Q ~ 0.695*Q
        D0Q = 0.695 * Q
        A_e8 = np.column_stack([-np.ones_like(hs), -(1 - hs/8.0)**2])
        r8 = linprog([Q**2, D0Q], A_ub=A_e8, b_ub=-fh, bounds=[(0,None),(0,None)], method='highs')
        P8 = r8.fun
        vac = 1 + 1500*u**6 + 15375*16*u**12
        u4_1p = (raw - 375*u**4*v0**3*(Qc - P4)) / vac**4
        u4_2p = (raw - 375*u**4*v0**3*(Qc - P4) - 67875*u**8*v0**3*(Q**2 - P8)) / vac**4
        print(f'B={b_int/1000:.3f} ({time.time()-t1:.1f}s): gam={gamma:.4f} (Lh={lam_heat:.4f}), X0={x0:.4f}, y0={y0:.5f}, v0={v0:.5f} (J0={J0:.4f}, L0={lam0:.4f}) | U4(1p)={u4_1p:.6f}, U4(1p+2p)={u4_2p:.6f} [thresh=0.00265]', flush=True)


if __name__ == '__main__':
    main()
