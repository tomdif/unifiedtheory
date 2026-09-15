#!/usr/bin/env python3
"""THE SMEARED 4D ACTION-NORMALIZATION SCAN — registered follow-up #2 of
FOUR_D_ACTION_NORMALIZATION.md ("the smeared-action variant of the scan
(eps-dependence of the branching set; does smearing shrink the window
toward a point?)").

Combines two existing repo components that have never been run together:
  * Dowker-Glaser smeared 4D weights (smeared_4d_gate.py):
        W_eps(k) = eps (1-eps)^k sum_i C_i C(k,i-1) (eps/(1-eps))^(i-1),
        C = (1,-9,16,-8);  S_eps(C) = N - sum_relations W_eps(k).
    Sharp limit eps -> 1 recovers the integer bracket (1,-9,16,-8).
  * The bi-normalized (double-conservation) branching machinery of
    four_d_action_normalization.py: per parent, sum_c mu_c b_c = 1 and
    sum_c mu_c |b_c|^2 = 1 with b_c = rho_c e^{i g_c phi}, rho_c >= 0;
    max-entropy selection; branching iff effN(NMAX) > 1.5, no mass leak.

WHY THIS IS THE COMPLETION TEST.  The sharp 4D check passes only "by
membership": 282/315 grid phases branch, so a random phase passes 90%
of the time and phi4 = 4/sqrt6 = 1.63299 is barely constrained.  The
reason 4D gives windows where 2D gives a point is that SHARP 4D chain
growth is action-free (the 2-chain has the same bracket as the point,
gap 0), so the root cannot quantize the phase.  Smearing lifts exactly
that zero mode: the minimal-cover gap becomes 1-eps != 0.  If the
branching set contracts with eps toward a point, the phase is
quantized and the gravitational/quantum pairing becomes a derivation
rather than a consistency check.

PRE-REGISTERED READINGS (fixed before the run):
  (A) CONTRACTION ONTO phi4.  Branching measure shrinks with eps and the
      surviving set contracts toward 4/sqrt6 (|phi* - 1.63299| within the
      grid resolution).  -> the pairing is DERIVED; first unit-carrying
      cross-sector prediction of the program.
  (B) CONTRACTION ELSEWHERE.  Measure shrinks to a point phi* with
      |phi* - 1.63299| above resolution.  -> the pairing is FALSIFIED at
      mesoscale eps; report the recalibration M_disc' = M_P/sqrt(8 pi
      phi*/(4/sqrt6)) and whether it stays in the unification window.
  (C) NO CONTRACTION.  Branching measure stays O(1) as eps -> 0 (window
      structure persists).  -> smearing does not quantize the 4D phase
      either; the action-freeness lift is not sufficient, and the
      membership check is the end of this route.
  (D) COLLAPSE.  Branching set empties at physical eps.  -> the smeared
      bi-normalized 4D theory does not exist; double conservation is a
      2D-only mechanism.
Reported either way: branching measure vs eps, window list, effN and
r(NMAX) at phi4, and the sharp-limit control (eps -> 1 must reproduce
the 282/315 membership result).
"""
import itertools, math, sys, time
import numpy as np
from scipy.optimize import linprog, minimize

T0 = time.time()
def log(*a): print(f"[{time.time()-T0:7.1f}s]", *a, flush=True)

NMAX = int(sys.argv[1]) if len(sys.argv) > 1 else 6
PHI_MAX = float(sys.argv[2]) if len(sys.argv) > 2 else 2 * math.pi
DPHI = float(sys.argv[3]) if len(sys.argv) > 3 else 0.02
PHI_GRAV = 4.0 / math.sqrt(6.0)
C4 = [1.0, -9.0, 16.0, -8.0]

def W_eps(k, eps):
    if abs(1.0 - eps) < 1e-12:                      # sharp limit
        return C4[k] if k < 4 else 0.0
    tot = 0.0
    for i in range(1, 5):
        tot += C4[i - 1] * math.comb(k, i - 1) * (eps / (1 - eps)) ** (i - 1)
    return eps * (1 - eps) ** k * tot

def canon_fast(n, rel):
    if not rel: return (n, ())
    up = [[] for _ in range(n)]; dn = [[] for _ in range(n)]
    for a, b in rel: up[a].append(b); dn[b].append(a)
    col = [(len(up[v]), len(dn[v])) for v in range(n)]
    vals = sorted(set(col)); mm = {c: i for i, c in enumerate(vals)}
    col = [mm[c] for c in col]
    for _ in range(n):
        nc = [(col[v], tuple(sorted(col[w] for w in up[v])),
               tuple(sorted(col[w] for w in dn[v]))) for v in range(n)]
        vals = sorted(set(nc)); mm = {c: i for i, c in enumerate(vals)}
        nc = [mm[c] for c in nc]
        if nc == col: break
        col = nc
    classes = {}
    for v in range(n): classes.setdefault(col[v], []).append(v)
    parts = [classes[c] for c in sorted(classes)]
    best = None
    for pp in itertools.product(*[itertools.permutations(c) for c in parts]):
        pos = {}; i = 0
        for part in pp:
            for v in part: pos[v] = i; i += 1
        r = tuple(sorted((pos[a], pos[b]) for (a, b) in rel))
        if best is None or r < best: best = r
    return (n, best)

def downsets_of(m, rel):
    below = {x: {a for (a, b) in rel if b == x} for x in range(m)}
    out = []
    for mask in range(1 << m):
        D = frozenset(i for i in range(m) if mask >> i & 1)
        if all(below[x] <= D for x in D): out.append(D)
    return out

def layers(rel, n):
    """L[k] = # relations (a,b) whose open interval has k elements."""
    relset = set(rel); L = [0] * (n + 1)
    for (a, b) in rel:
        k = sum(1 for z in range(n) if (a, z) in relset and (z, b) in relset)
        L[k] += 1
    return L

# ---- tree -----------------------------------------------------------------
levels = {1: {canon_fast(1, ()): (1, ())}}
for n in range(1, NMAX):
    nxt = {}
    for key, (m, rel) in levels[n].items():
        for D in downsets_of(m, rel):
            nr = tuple(sorted(set(rel) | {(d, m) for d in D}))
            nxt[canon_fast(m + 1, nr)] = (m + 1, nr)
    levels[n + 1] = nxt
log("levels:", {n: len(v) for n, v in levels.items()})
root = canon_fast(1, ())
def nelem(key): return key[0]
allkeys = [k for n in range(1, NMAX + 1) for k in sorted(levels[n])]
LAY = {k: layers(levels[nelem(k)][k][1], nelem(k)) for k in allkeys}

# sharp-bracket anchor check (matches four_d_action_normalization.py)
def bracket_sharp(k):
    L = LAY[k]
    return nelem(k) - sum(L[j] * C4[j] for j in range(min(4, len(L))))
assert sorted(bracket_sharp(k) for k in levels[2]) == [1, 2]
assert sorted(bracket_sharp(k) for k in levels[3]) == [1, 1, 2, 3, 10]
log("sharp 4D bracket anchors verified (levels 2,3)")

children = {}
for n in range(1, NMAX):
    for key, (m, rel) in sorted(levels[n].items()):
        kid = {}
        for D in downsets_of(m, rel):
            nr = tuple(sorted(set(rel) | {(d, m) for d in D}))
            ck = canon_fast(m + 1, nr)
            kid[ck] = kid.get(ck, 0) + 1
        children[key] = kid
NPAR = sum(1 for k in allkeys if nelem(k) < NMAX)
log(f"parents {NPAR}; causets {len(allkeys)}")

# delta-layer vector per edge -> gap(eps) = 1 - sum_k dL[k] W_eps(k)
DL = {}
for p, kids in children.items():
    for ck in kids:
        a, b = LAY[p], LAY[ck]
        DL[(p, ck)] = [b[j] - (a[j] if j < len(a) else 0)
                       for j in range(len(b))]

def gap(p, ck, Wk):
    d = DL[(p, ck)]
    return 1.0 - sum(d[j] * Wk[j] for j in range(len(d)) if d[j])

# ---- bi-normalized per-parent solve (verbatim from the pi/4 unit) ---------
rng = np.random.default_rng(0)
def born_point(mu, A, b):
    K = A.shape[1]
    r = linprog(np.zeros(K), A_eq=A, b_eq=b, bounds=[(0, None)] * K,
                method="highs")
    if not r.success: return None
    x0 = r.x
    res = minimize(lambda x: float(np.dot(mu, x * x)), x0,
                   jac=lambda x: 2 * mu * x,
                   constraints=[{"type": "eq", "fun": lambda x: A @ x - b,
                                 "jac": lambda x: A}],
                   bounds=[(0, None)] * K, method="SLSQP",
                   options={"maxiter": 200, "ftol": 1e-13})
    xm = res.x if res.success else x0
    if float(np.dot(mu, xm * xm)) > 1 + 1e-7: return None
    xhi = None
    for t in range(6):
        c = -np.ones(K) if t == 0 else rng.normal(size=K)
        v = linprog(c, A_eq=A, b_eq=b, bounds=[(0, None)] * K, method="highs")
        if v.success and float(np.dot(mu, v.x * v.x)) >= 1 - 1e-9:
            xhi = v.x; break
    if xhi is None:
        rc = linprog(-np.ones(K), A_eq=A, b_eq=np.zeros(2),
                     bounds=[(0, 1)] * K, method="highs")
        if rc.success and (-rc.fun) > 1e-9:
            d = rc.x / np.linalg.norm(rc.x); t = 1.0
            while float(np.dot(mu, (xm + t * d) ** 2)) < 1: t *= 2
            xhi = xm + t * d
        else:
            best = None
            for i, j in itertools.combinations(range(K), 2):
                M2 = A[:, [i, j]]
                det = M2[0, 0] * M2[1, 1] - M2[0, 1] * M2[1, 0]
                if abs(det) < 1e-12: continue
                s = np.linalg.solve(M2, b)
                if s.min() < -1e-12: continue
                v = np.zeros(K); v[i], v[j] = s
                val = float(np.dot(mu, v * v))
                if best is None or val > best[0]: best = (val, v)
            if best is None or best[0] < 1 - 1e-7: return None
            xhi = best[1]
    f = lambda t: float(np.dot(mu, ((1 - t) * xm + t * xhi) ** 2)) - 1.0
    lo, hi = 0.0, 1.0
    for _ in range(80):
        mid = 0.5 * (lo + hi)
        if f(mid) <= 0: lo = mid
        else: hi = mid
    xfe = np.maximum((1 - lo) * xm + lo * xhi, 0.0)
    def negH(x):
        q = mu * x * x
        return float(np.sum(q * np.log(q + 1e-300)))
    cons = [{"type": "eq", "fun": lambda x: A @ x - b, "jac": lambda x: A},
            {"type": "eq", "fun": lambda x: float(np.dot(mu, x * x)) - 1.0,
             "jac": lambda x: 2 * mu * x}]
    best = (negH(xfe), xfe)
    r2 = minimize(negH, xfe, constraints=cons, bounds=[(0, None)] * K,
                  method="SLSQP", options={"maxiter": 200, "ftol": 1e-12})
    if r2.success:
        x2 = np.maximum(r2.x, 0.0)
        if (abs(float(np.dot(mu, x2 * x2)) - 1) < 1e-6 and
                np.max(np.abs(A @ x2 - b)) < 1e-6 and negH(x2) < best[0]):
            best = (negH(x2), x2)
    return best[1]

B = np.array([1.0, 0.0])
def theory_at(phi, Wk, detail=False):
    law = {}; support = {root}; frontier = [root]
    while frontier:
        nxt = []
        for p in frontier:
            if nelem(p) >= NMAX: continue
            cls = [(ck, mu, gap(p, ck, Wk)) for ck, mu in children[p].items()]
            muv = np.array([m for _, m, _ in cls], float)
            gv = np.array([g for _, _, g in cls], float)
            A = np.vstack([muv * np.cos(gv * phi), muv * np.sin(gv * phi)])
            x = born_point(muv, A, B)
            if x is None: continue
            for i, (ck, mc, g) in enumerate(cls):
                if x[i] > 1e-9:
                    law[(p, ck)] = x[i]
                    if ck not in support: support.add(ck); nxt.append(ck)
        frontier = nxt
    W = {k: 0.0 for k in allkeys}; W[root] = 1.0
    for p in allkeys:
        for ck, mu in children.get(p, {}).items():
            if (p, ck) in law:
                W[ck] += W[p] * mu * law[(p, ck)] ** 2
    tot = sum(W[k] for k in levels[NMAX])
    ss = sum(W[k] ** 2 for k in levels[NMAX])
    effN = tot ** 2 / max(ss, 1e-300)
    if detail:
        r = (sum(W[k] * len(levels[NMAX][k][1]) for k in levels[NMAX]) /
             max(tot, 1e-300) / (NMAX * (NMAX - 1) / 2))
        sup = {}
        for k in support: sup[nelem(k)] = sup.get(nelem(k), 0) + 1
        return tot, effN, r, sup
    return tot, effN

# ---- scan ------------------------------------------------------------------
EPSS = [float(x) for x in
        (sys.argv[4].split(",") if len(sys.argv) > 4 else
         ["0.045", "0.05", "0.0625", "0.1", "0.2", "0.4", "0.7", "1.0"])]
grid = sorted(set([round(p, 6) for p in np.arange(DPHI, PHI_MAX + 1e-9, DPHI)]
                  + [round(PHI_GRAV, 6)]))
log(f"NMAX={NMAX}  phi grid: {len(grid)} points on (0,{PHI_MAX:.3f}] "
    f"step {DPHI}  eps values: {EPSS}")
log(f"gravitational phase phi4 = 4/sqrt6 = {PHI_GRAV:.6f}")

summary = []
for eps in EPSS:
    Wk = [W_eps(k, eps) for k in range(NMAX + 1)]
    gv = sorted(set(round(gap(p, c, Wk), 6) for (p, c) in DL))
    branchy = []; alive = []
    for phi in grid:
        tot, effN = theory_at(phi, Wk)
        if tot > 0.99: alive.append(phi)
        if effN > 1.5 and tot > 0.99: branchy.append(phi)
    meas = len(branchy) * DPHI; ameas = len(alive) * DPHI
    wins = []
    if branchy:
        s = prev = branchy[0]
        for x in branchy[1:]:
            if x - prev > 1.5 * DPHI: wins.append((s, prev)); s = x
            prev = x
        wins.append((s, prev))
    inset = any(abs(PHI_GRAV - p) < DPHI * 0.6 for p in branchy)
    tot4, effN4, r4, sup4 = theory_at(PHI_GRAV, Wk, detail=True)
    log(f"eps={eps:<9.6g} gaps[{gv[0]:+.4f},{gv[-1]:+.4f}] ({len(gv)} vals)"
        f"  EXISTS {len(alive)}/{len(grid)} (measure {ameas:.3f})"
        f"  BRANCHES {len(branchy)}/{len(grid)} (measure {meas:.3f},"
        f" {100*len(branchy)/len(grid):.1f}%)")
    awins = []
    if alive:
        s0 = pv = alive[0]
        for x in alive[1:]:
            if x - pv > 1.5 * DPHI: awins.append((s0, pv)); s0 = x
            pv = x
        awins.append((s0, pv))
    log("            existence windows: " + ("  ".join(f"[{a:.3f},{b:.3f}]"
        for a, b in awins[:8]) + (" ..." if len(awins) > 8 else "")
        if awins else "EMPTY"))
    log(f"            windows: " + ("  ".join(f"[{a:.3f},{b:.3f}]"
        for a, b in wins[:8]) + (" ..." if len(wins) > 8 else ""))
        if wins else "            windows: EMPTY")
    log(f"            at phi4: mass={tot4:.4f} effN={effN4:.3f} "
        f"r({NMAX})={r4:.4f} branching={inset}  support={sup4}")
    summary.append((eps, ameas, meas, len(wins), inset, effN4))

log("=== SUMMARY: branching measure vs eps ===")
for eps, ameas, meas, nw, inset, e4 in summary:
    log(f"  eps={eps:<9.6g} exists_measure={ameas:7.3f}  "
        f"branch_measure={meas:7.3f}  windows={nw:<4d} "
        f"phi4_branching={str(inset):<5s} effN(phi4)={e4:.3f}")
log("DONE")
