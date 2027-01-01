#!/usr/bin/env python3
"""CDT AS A DYNAMICS FOR THE CAUSAL ORDER - stage 1: 1+1 dimensions.

QUESTION.  The free-downset growth law gives an INVERTED dimension
profile (UV ~2.5 -> IR ~1.7; HOW_TO_GET_4D.md, MANIFOLD_LEDGER.md).
Is that the dynamics or the instruments?  Causal dynamical
triangulations (CDT) is a different dynamics for a discrete causal
structure whose 1+1 answer is known exactly (d_H = 2, d_s = 2,
Durhuus-Jonsson-Wheater).  So: sample the 1+1 CDT ensemble, read off
its causal ORDER, and run the repo's own instruments on it.

ENSEMBLE (exact, no Markov chain).  A 1+1 causal triangulation is a
stack of spatial circles S_0, S_1, ...; every vertex of S_t is joined
to a contiguous arc of S_{t+1}.  Deleting from each vertex its
leftmost future link (and all spatial links) leaves a planar tree;
this is a bijection, so the uniform measure on triangulations with N
vertices (the 2D CDT measure at fixed volume: the 2D Einstein-Hilbert
action is topological, only the cosmological term weights) is the
uniform measure on plane trees with N vertices.  Uniform plane trees
are sampled exactly by the cycle lemma.  S_0 is a single vertex; the
last slice is a free boundary (triangle count differs from 2N by the
boundary sizes only).

CAUSAL ORDER.  x < y iff a future-directed path of timelike links
runs from x to y.  Every timelike link joins adjacent slices, so the
Hasse (covering) graph is exactly the timelike-link graph and the
longest chain between related x, y is exactly their slice difference.

INSTRUMENTS (same definitions as deep_uvir_stress.py / spectral_flow.py)
  1. d_int(k): ordering fraction of order intervals of size k,
     inverted through the Myrheim-Meyer table (monotone inverter).
  2. V(L): interval volume against proper time L; log-slope = dimension.
  3. d_s(sigma): lazy random walk return probability, on the Hasse
     graph (repo instrument) and on the full triangulation graph
     (the standard CDT instrument).
CALIBRATION COLUMNS: flat CDT (every vertex one child: the regular
light-cone lattice) through the identical code path, and sprinkled 2D
diamonds for d_int.

REGISTERED READINGS (written before the run)
  (i)   d ~ 2 at every scale on all three instruments: the instruments
        read a known 2D quantum geometry correctly; the inverted flow
        of free growth is the growth law, not the estimator.
  (ii)  CDT also reads off-2 / flowing on the ORDER instruments while
        the triangulation-graph d_s reads 2: the link-path causal order
        of a CDT is not a faithful causal set (instrument/definition
        problem, not dynamics).
  (iii) everything off, including the flat-lattice calibration: the
        code is wrong.

usage: cdt_causal_order_2d.py [N=131072] [NGRAPH=6] [NPAIR=1500]
"""
import math, sys, time
import numpy as np
import scipy.sparse as sp

T0 = time.time()
def log(*a): print(f"[{time.time()-T0:7.1f}s]", *a, flush=True)

N = int(sys.argv[1]) if len(sys.argv) > 1 else 131072
NGRAPH = int(sys.argv[2]) if len(sys.argv) > 2 else 6
NPAIR = int(sys.argv[3]) if len(sys.argv) > 3 else 1500
NSTART = 128
KCAP = 6000
rng = np.random.default_rng(20261123)

# ---------------------------------------------------------------- ensemble
def uniform_plane_tree_counts(n):
    """offspring counts in breadth-first order of a uniform plane tree
    with n vertices (cycle lemma on a uniform weak composition)."""
    seq = np.zeros(2 * n - 2, dtype=np.int8)
    seq[rng.choice(2 * n - 2, size=n - 1, replace=False)] = 1   # 1 = star
    bars = np.nonzero(seq == 0)[0]                 # n-1 bars -> n bins
    edges = np.concatenate([[-1], bars, [2 * n - 2]])
    c = np.diff(edges) - 1                          # stars per bin, sum n-1
    walk = np.cumsum(c - 1)
    r = int(np.argmin(walk))                        # first minimum
    return np.roll(c, -(r + 1))

def slices_from_bfs(c):
    """split a breadth-first offspring sequence into generations."""
    out = []; i = 0; width = 1
    while width > 0:
        cs = c[i:i + width]; out.append(cs)
        i += width; width = int(cs.sum())
    assert i == len(c), "not a valid tree encoding"
    return out

def flat_counts(width, height):
    return [np.ones(width, dtype=np.int64) for _ in range(height)]

class Geometry:
    """counts[t][j] = number of children of the j-th vertex of slice t.
    Future neighbours of that vertex: its children plus the slice-(t+1)
    vertex immediately left of its first child (cyclically)."""
    def __init__(self, counts):
        sizes = [len(c) for c in counts]
        last = int(counts[-1].sum())
        if last > 0:
            sizes.append(last)
        self.sizes = np.array(sizes)
        self.off = np.concatenate([[0], np.cumsum(self.sizes)])
        n = int(self.off[-1]); self.n = n
        self.slice_of = np.repeat(np.arange(len(sizes)), self.sizes)
        src = []; dst = []
        for t in range(len(sizes) - 1):
            c = np.asarray(counts[t], dtype=np.int64); m = sizes[t + 1]
            p = np.cumsum(c) - c
            v = self.off[t] + np.arange(sizes[t])
            src.append(v); dst.append(self.off[t + 1] + (p - 1) % m)
            src.append(np.repeat(v, c)); dst.append(self.off[t + 1] + np.arange(m))
        src = np.concatenate(src); dst = np.concatenate(dst)
        F = sp.csr_matrix((np.ones(len(src), dtype=np.int8), (src, dst)), shape=(n, n))
        F.data[:] = 1                                # duplicates merged
        F.sum_duplicates(); F.data[:] = 1
        self.F = F; self.P = F.T.tocsr()
        s_src = []; s_dst = []
        for t in range(len(sizes)):
            m = sizes[t]
            if m < 2: continue
            v = self.off[t] + np.arange(m)
            s_src.append(v); s_dst.append(self.off[t] + (np.arange(m) + 1) % m)
        s_src = np.concatenate(s_src); s_dst = np.concatenate(s_dst)
        S = sp.csr_matrix((np.ones(len(s_src), dtype=np.int8), (s_src, s_dst)), shape=(n, n))
        self.hasse = ((F + F.T) > 0).astype(np.float32).tocsr()
        self.full = ((F + F.T + S + S.T) > 0).astype(np.float32).tocsr()

def expand(front, M):
    ip = M.indptr; cnt = ip[front + 1] - ip[front]
    tot = int(cnt.sum())
    if tot == 0: return np.empty(0, dtype=np.int64)
    base = np.repeat(ip[front], cnt)
    within = np.arange(tot) - np.repeat(np.cumsum(cnt) - cnt, cnt)
    return np.unique(M.indices[base + within]).astype(np.int64)

def cone(g, x, steps, M):
    """vertices reachable from x in 1..steps link steps; also whether the
    cone ever fills a whole spatial slice (wrap-around = topology)."""
    layers = []; f = np.array([x], dtype=np.int64); wrapped = False
    for _ in range(steps):
        f = expand(f, M)
        if len(f) == 0: break
        if len(f) >= g.sizes[g.slice_of[f[0]]]: wrapped = True
        layers.append(f)
    return layers, wrapped

# ------------------------------------------------------------- instruments
MM_D = np.array([1.5, 2, 3, 4, 5, 6, 8, 10], float)
MM_F = np.array([0.75, 0.5000, 0.2296, 0.0994, 0.0417, 0.0170, 0.00287, 0.000496])
_ORD = np.argsort(-np.log(MM_F)); _XP = (-np.log(MM_F))[_ORD]; _FP = MM_D[_ORD]
assert np.all(np.diff(_XP) > 0), "MM inverter must be monotone"
def d_from_f(f):
    if f is None or f <= 0: return float("nan")
    return float(np.interp(-math.log(f), _XP, _FP))

LS = [2, 3, 4, 6, 8, 12, 16, 24, 32, 48, 64, 96, 128]

def interval_stats(g, x, L, central):
    """pick y in the future of x at proper time L - uniformly, or
    (central) at the middle of the future arc, the pair "at rest";
    return (interior size k, ordering fraction f or None, wrapped).
    A lattice is not Lorentz invariant: near-null pairs span thin,
    almost totally ordered intervals, so uniform sampling reads low
    even on the flat lattice.  Central pairs remove that shape bias."""
    fwd, wrapped = cone(g, x, L, g.F)
    if len(fwd) < L: return None
    if central:
        arc = fwd[-1]; t1 = g.slice_of[arc[0]]; m = g.sizes[t1]
        pos = arc - g.off[t1]
        if len(arc) < m:                             # unwrap the cyclic arc
            gaps = np.diff(np.concatenate([pos, [pos[0] + m]]))
            start = (int(np.argmax(gaps)) + 1) % len(pos)
            pos = np.roll(pos, -start)
        y = int(g.off[t1] + pos[len(pos) // 2])
    else:
        y = int(rng.choice(fwd[-1]))
    bwd, w2 = cone(g, y, L, g.P)
    wrapped = wrapped or w2
    if L == 1: return 0, None, wrapped
    a = np.concatenate(fwd[:-1]); b = np.concatenate(bwd[:-1])
    inter = np.intersect1d(a, b)                    # sorted = slice order
    k = len(inter)
    if k < 4 or k > KCAP: return k, None, wrapped
    rows = np.zeros((k, k), dtype=bool)
    ip = g.F.indptr; ind = g.F.indices
    for i in range(k - 1, -1, -1):
        nb = ind[ip[inter[i]]:ip[inter[i] + 1]]
        j = np.searchsorted(inter, nb)
        ok = (j < k)
        j = j[ok]; j = j[inter[j] == nb[ok]]
        for jj in j:
            rows[i] |= rows[jj]
        rows[i, j] = True
    return k, rows.sum() / (k * (k - 1) / 2), wrapped

def order_profile(g, npair, central):
    tmax = len(g.sizes) - 1
    V = {L: [] for L in LS}; prof = {}; wraps = {L: [0, 0] for L in LS}
    lo, hi = int(0.2 * tmax), int(0.8 * tmax)
    for L in LS:
        if hi - L <= lo: continue
        want = max(40, npair // len(LS)); tries = 0; got = 0
        while got < want and tries < 20 * want:
            tries += 1
            t = int(rng.integers(lo, hi - L))
            x = int(g.off[t] + rng.integers(g.sizes[t]))
            r = interval_stats(g, x, L, central)
            if r is None: continue
            k, f, wrapped = r
            wraps[L][1] += 1
            if wrapped: wraps[L][0] += 1; continue
            got += 1
            V[L].append(k + 2)
            if f is not None:
                prof.setdefault(2 ** int(math.log2(k)), []).append(f)
    return V, prof, wraps

SIGMAS = [2, 3, 4, 6, 8, 12, 16, 24, 32, 48, 64, 96, 128, 192, 256, 384, 512]

def return_probs(g, A):
    n = g.n
    deg = np.asarray(A.sum(axis=1)).ravel(); deg[deg == 0] = 1
    W = sp.diags((0.5 / deg).astype(np.float32)) @ A + sp.identity(n, dtype=np.float32, format="csr") * 0.5
    WT = W.T.tocsr()
    tmax = len(g.sizes) - 1
    cand = np.nonzero((g.slice_of > 0.3 * tmax) & (g.slice_of < 0.7 * tmax))[0]
    starts = rng.choice(cand, size=min(NSTART, len(cand)), replace=False)
    X = np.zeros((n, len(starts)), dtype=np.float32)
    X[starts, np.arange(len(starts))] = 1.0
    out = {}
    for s in range(1, max(SIGMAS) + 1):
        X = WT @ X
        if s in SIGMAS:
            out[s] = float(np.mean(X[starts, np.arange(len(starts))]))
    return out

def sprinkled_f(k):
    u = rng.random(k); v = rng.random(k)
    rel = ((u[:, None] < u[None, :]) & (v[:, None] < v[None, :])).sum()
    return rel / (k * (k - 1) / 2)

# --------------------------------------------------------------------- run
def run(label, geoms):
    Vall = {L: [] for L in LS}; Pall = {}; Wall = {L: [0, 0] for L in LS}
    Pcen = {}
    RH = {s: [] for s in SIGMAS}; RF = {s: [] for s in SIGMAS}
    for i, g in enumerate(geoms):
        V, prof, wraps = order_profile(g, NPAIR, False)
        for L in LS:
            Vall[L].extend(V[L]); Wall[L][0] += wraps[L][0]; Wall[L][1] += wraps[L][1]
        for b, fs in prof.items(): Pall.setdefault(b, []).extend(fs)
        _, profc, _ = order_profile(g, NPAIR, True)
        for b, fs in profc.items(): Pcen.setdefault(b, []).extend(fs)
        rh = return_probs(g, g.hasse); rf = return_probs(g, g.full)
        for s in SIGMAS: RH[s].append(rh[s]); RF[s].append(rf[s])
        log(f"  {label} {i+1}/{len(geoms)}: n={g.n} slices={len(g.sizes)} "
            f"median width={int(np.median(g.sizes))}")
    return Vall, Pall, Wall, RH, RF, Pcen

log(f"N={N} NGRAPH={NGRAPH} NPAIR={NPAIR}")
cdt = [Geometry(slices_from_bfs(uniform_plane_tree_counts(N))) for _ in range(NGRAPH)]
log("CDT ensemble sampled")
w = int(round(math.sqrt(N)))
flat = [Geometry(flat_counts(w, w))]
C = run("cdt", cdt)
Fl = run("flat", flat)

def slope_table(name, Vall, Wall):
    print(f"\n-- {name}: interval volume V against proper time L --")
    print("     L     <V>        n   wrapped%   local slope d ln<V>/d ln L")
    prev = None
    for L in LS:
        v = Vall[L]
        if len(v) < 20: continue
        m = float(np.mean(v)); wr = 100.0 * Wall[L][0] / max(1, Wall[L][1])
        s = "" if prev is None else f"{(math.log(m)-math.log(prev[1]))/(math.log(L)-math.log(prev[0])):.2f}"
        print(f"   {L:4d}  {m:9.1f}  {len(v):6d}   {wr:5.1f}     {s}")
        prev = (L, m)

print("\n==================== RESULTS ====================")
slope_table("CDT", C[0], C[2]); slope_table("flat lattice", Fl[0], Fl[2])

def dint_table(title, PC, PF):
    print(f"\n-- {title}: ordering fraction f(k), Myrheim-Meyer d_int(k) --")
    print("     k~     CDT f        d_int  (n)      flat f   d_int  (n)     sprinkled-2D d_int")
    for b in sorted(set(PC) | set(PF)):
        fc = PC.get(b, []); ff = PF.get(b, [])
        if len(fc) < 20: continue
        fs = float(np.mean([sprinkled_f(int(rng.integers(b, 2 * b))) for _ in range(200 if b <= 512 else 40)]))
        mc = float(np.mean(fc)); se = float(np.std(fc) / math.sqrt(len(fc)))
        fl = f"{np.mean(ff):.4f}   {d_from_f(float(np.mean(ff))):.2f}  ({len(ff)})" if len(ff) >= 20 else "   --"
        print(f"   {b:5d}   {mc:.4f}({int(round(se*1e4)):d})  {d_from_f(mc):.2f}  ({len(fc)})   {fl}     {d_from_f(fs):.2f}")
dint_table("uniform pairs (repo sampling)", C[1], Fl[1])
dint_table("central pairs (shape-controlled)", C[5], Fl[5])

def spec_table(name, R, n):
    print(f"\n-- {name}: spectral dimension, lazy walk (floor 1/N = {1.0/n:.2e}) --")
    print("   sigma   P_return        d_s")
    prev = None
    for s in SIGMAS:
        P = float(np.mean(R[s]))
        d = "" if prev is None else f"{-2*(math.log(P)-math.log(prev[1]))/(math.log(s)-math.log(prev[0])):.2f}"
        flag = "" if P > 2.0 / n else "  (floor-limited)"
        print(f"   {s:5d}   {P:.6f}    {d}{flag}")
        prev = (s, P)

spec_table("CDT, Hasse (timelike-link) graph", C[3], cdt[0].n)
spec_table("CDT, full triangulation graph", C[4], cdt[0].n)
spec_table("flat, Hasse graph", Fl[3], flat[0].n)
spec_table("flat, full triangulation graph", Fl[4], flat[0].n)
log("DONE-CDT-2D")
