#!/usr/bin/env python3
"""CDT AS A DYNAMICS FOR THE CAUSAL ORDER - stage 5: 3+1 dimensions.

Same instruments as stages 1-2 (cdt_causal_order_2d.py, _3d.py), run on
3+1 CDT configurations from the repo's own Monte Carlo (cdt_mc/cdt,
phase C point k0=2.2, delta=0.6).  Spatial topology S^3, time periodic.

CAUSAL ORDER.  x < y iff a future-directed path of timelike links
(4-simplex edges joining adjacent slices) runs from x to y.  The Hasse
graph is the timelike-link graph.

INSTRUMENTS: vertex volume profile, V(L), Myrheim-Meyer d_int(k) on
order intervals (exact Myrheim-Meyer inverter, not the tabulated one of
the 3d script), spectral dimension on the Hasse graph and on the full
vertex graph.  References at matched k: sprinkled 4D Minkowski interval,
cube-cone (max-norm), simplex-cone (4D product order).

REGISTERED READINGS (written before the run)
  (i)   AGREE: order instruments (d_int, V(L) slope) approach 4 where
        the dual-graph spectral dimension does (it peaked at ~3.9-4.0
        on the N41=160k configurations).
  (ii)  OVERSHOOT, as in 2+1: the vertex-graph spectral dimension and
        d_int read above 4 because vertex coordination is large and
        cones fill a slice within a few steps.  Then the link-path
        order is not a faithful causal set at this size and the
        instruments do not test dimension.
  (iii) UNDERSHOOT / no window: cones fill the slice before any
        scaling window opens (slices hold only a few hundred vertices).

OUTER-BOUND MODE (--fat).  Timelike links are timelike curves, so the
link-path order is CONTAINED in the true causal order of the piecewise
flat geometry: true light cones are at least as wide.  --fat widens the
cone to "one timelike link, then at most one spatial link" per time step.
For a (4,1) simplex with timelike link^2 = -alpha a^2 the slab height is
h = a sqrt(alpha + 3/8) and the timelike neighbours of a vertex sit at
spatial radius a sqrt(3/8) = 0.61a from its foot, so for alpha <= 1 light
(reach h <= 1.17a) stays inside neighbours-plus-one-spatial-link (<= 1.61a).
The true order is thus bracketed in cone width between the two modes
(estimate assuming alpha <= 1; curvature at hinges ignored).

usage: cdt_causal_order_4d.py [--fat] conf1.cfg [conf2.cfg ...]   (cdt_mc format)
"""
import math, sys, time
import numpy as np
import scipy.sparse as sp

T0 = time.time()
def log(*a): print(f"[{time.time()-T0:7.1f}s]", *a, flush=True)
rng = np.random.default_rng(20261123)
NPAIR = 600; NSTART = 96; KCAP = 5000
LS = [2, 3, 4, 5, 6, 8, 10, 12]
SIGMAS = [2, 3, 4, 6, 8, 12, 16, 24, 32, 48, 64, 96, 128, 192, 256, 384, 512]

FAT = '--fat' in sys.argv
class Geometry:
    def __init__(self, path):
        d = np.array(open(path).read().split(), dtype=np.int64)
        D = int(d[0]); assert D == 4
        self.T = int(d[1]); n0 = int(d[2]); self.time = d[3:3 + n0]
        n3 = int(d[3 + n0]); body = d[4 + n0:4 + n0 + 10 * n3].reshape(n3, 10)
        assert len(d) == 4 + n0 + 10 * n3
        tv = body[:, :5]
        self.n = n0; self.n3 = n3
        T = self.T
        pairs = np.concatenate([tv[:, [a, b]] for a in range(5) for b in range(a + 1, 5)])
        ta = self.time[pairs[:, 0]]; tb = self.time[pairs[:, 1]]
        same = ta == tb
        up = (tb - ta) % T == 1; dn = (ta - tb) % T == 1
        assert np.all(same | up | dn)
        src = np.concatenate([pairs[up, 0], pairs[dn, 1]])
        dst = np.concatenate([pairs[up, 1], pairs[dn, 0]])
        F = sp.csr_matrix((np.ones(len(src), dtype=np.int32), (src, dst)), shape=(n0, n0))
        F.sum_duplicates(); F.data[:] = 1
        S = sp.csr_matrix((np.ones(int(same.sum()), dtype=np.int32),
                           (pairs[same, 0], pairs[same, 1])), shape=(n0, n0))
        S.sum_duplicates(); S.data[:] = 1
        Ssym = ((S + S.T) > 0).astype(np.int32).tocsr(); self.S = Ssym
        if FAT:
            F = (F + F @ Ssym).tocsr(); F.sum_duplicates(); F.data[:] = 1
        self.F = F; self.P = F.T.tocsr()
        self.hasse = ((F + F.T) > 0).astype(np.float32).tocsr()
        self.full = ((F + F.T + S + S.T) > 0).astype(np.float32).tocsr()
        self.sizes = np.bincount(self.time, minlength=T)
        tt = self.time[tv]; c0 = (tt == tt[:, :1]).sum(1)
        self.n31 = int(((c0 == 1) | (c0 == 4)).sum())          # N41: (4,1) and (1,4) simplices
        self.deg_t = float(self.hasse.sum() / n0); self.deg_all = float(self.full.sum() / n0)
        # centre the blob: circular centre of mass of the slice sizes
        ang = 2 * math.pi * np.arange(T) / T
        c = math.atan2((self.sizes * np.sin(ang)).sum(), (self.sizes * np.cos(ang)).sum())
        self.centre = int(round(c / (2 * math.pi) * T)) % T
        self.rel = (np.arange(T) - self.centre + T // 2) % T - T // 2   # slice -> offset
        self.profile = self.sizes[(self.centre + np.arange(-(T // 2), T - T // 2)) % T]

def expand(front, M):
    ip = M.indptr; cnt = ip[front + 1] - ip[front]
    tot = int(cnt.sum())
    if tot == 0: return np.empty(0, dtype=np.int64)
    base = np.repeat(ip[front], cnt)
    within = np.arange(tot) - np.repeat(np.cumsum(cnt) - cnt, cnt)
    return np.unique(M.indices[base + within]).astype(np.int64)

def cone(g, x, steps, M):
    layers = []; f = np.array([x], dtype=np.int64); full = False
    for _ in range(steps):
        f = expand(f, M)
        if len(f) >= g.sizes[g.time[f[0]]]: full = True
        layers.append(f)
    return layers, full

MM_D = np.linspace(1.0, 14.0, 1301)
MM_F = np.array([math.gamma(d + 1) * math.gamma(d / 2) / (2 * math.gamma(1.5 * d)) for d in MM_D])
_ORD = np.argsort(-np.log(MM_F)); _XP = (-np.log(MM_F))[_ORD]; _FP = MM_D[_ORD]
assert np.all(np.diff(_XP) > 0)
def d_from_f(f):
    if f is None or f <= 0: return float("nan")
    return float(np.interp(-math.log(f), _XP, _FP))

def interval(g, x, y, fwd, L):
    """interior of [x, y] and its ordering fraction; y in fwd[L-1]."""
    bwd, _ = cone(g, y, L - 1, g.P)
    ids = []; lay = []
    for s in range(L - 1):                 # forward layer s+1 meets backward layer L-1-s
        m = np.intersect1d(fwd[s], bwd[L - 2 - s])
        ids.append(m); lay.append(np.full(len(m), s))
    ids = np.concatenate(ids); k = len(ids)
    if k < 4 or k > KCAP: return k, None
    loc = {int(v): i for i, v in enumerate(ids)}     # ids are layer-ordered
    rows = np.zeros((k, k), dtype=bool)
    ip = g.F.indptr; ind = g.F.indices
    for i in range(k - 1, -1, -1):
        for w in ind[ip[ids[i]]:ip[ids[i] + 1]]:
            j = loc.get(int(w))
            if j is not None:
                rows[i] |= rows[j]; rows[i, j] = True
    return k, rows.sum() / (k * (k - 1) / 2)

def order_profile(g, halfwidth):
    V = {L: [] for L in LS}; prof = {}; fat = {}; full = {L: [0, 0] for L in LS}
    blob = np.nonzero(np.abs(g.rel[g.time]) <= halfwidth)[0]
    for L in LS:
        if L > 2 * halfwidth: continue
        ok = blob[g.rel[g.time[blob]] + L <= halfwidth]
        if len(ok) == 0: continue
        for _ in range(max(30, NPAIR // len(LS))):
            x = int(rng.choice(ok))
            fwd, fl = cone(g, x, L, g.F)
            full[L][1] += 1
            if fl: full[L][0] += 1
            cands = rng.choice(fwd[-1], size=min(6, len(fwd[-1])), replace=False)
            best = None
            for ci, y in enumerate(cands):
                k, f = interval(g, x, int(y), fwd, L)
                if ci == 0:
                    V[L].append(k + 2)
                    if f is not None: prof.setdefault(2 ** int(math.log2(k)), []).append(f)
                if f is not None and (best is None or k > best[0]): best = (k, f)
            if best is not None:
                fat.setdefault(2 ** int(math.log2(best[0])), []).append(best[1])
    return V, prof, fat, full

def return_probs(g, A, halfwidth):
    n = g.n
    deg = np.asarray(A.sum(axis=1)).ravel(); deg[deg == 0] = 1
    W = sp.diags((0.5 / deg).astype(np.float32)) @ A + sp.identity(n, dtype=np.float32, format="csr") * 0.5
    WT = W.T.tocsr()
    cand = np.nonzero(np.abs(g.rel[g.time]) <= max(1, halfwidth // 3))[0]
    starts = rng.choice(cand, size=min(NSTART, len(cand)), replace=False)
    X = np.zeros((n, len(starts)), dtype=np.float32)
    X[starts, np.arange(len(starts))] = 1.0
    out = {}
    for s in range(1, max(SIGMAS) + 1):
        X = WT @ X
        if s in SIGMAS: out[s] = float(np.mean(X[starts, np.arange(len(starts))]))
    return out

def cone_reference(kind, k, trials=60):
    """ordering fraction of k points in a 4D continuum order interval:
    'mink' = Minkowski, 'cube' = max-norm cone, 'simplex' = product order."""
    fs = []
    for _ in range(trials):
        if kind == "simplex":
            p = rng.random((k, 4)); rel = np.all(p[:, None, :] < p[None, :, :], axis=2).sum()
        else:
            pts = np.empty((0, 4))
            while len(pts) < k:
                q = rng.random((40 * k, 4)) - [0.5, 0.5, 0.5, 0]
                r = np.linalg.norm(q[:, :3], axis=1) if kind == "mink" else np.max(np.abs(q[:, :3]), axis=1)
                keep = (r < q[:, 3]) & (r < 1 - q[:, 3])
                pts = np.concatenate([pts, q[keep]])
            pts = pts[:k]
            dt = pts[None, :, 3] - pts[:, None, 3]
            dx = pts[None, :, :3] - pts[:, None, :3]
            r = np.linalg.norm(dx, axis=2) if kind == "mink" else np.max(np.abs(dx), axis=2)
            rel = (r < dt).sum()
        fs.append(rel / (k * (k - 1) / 2))
    return float(np.mean(fs))

# --------------------------------------------------------------------- run
files = [a for a in sys.argv[1:] if a != '--fat']
print('MODE:', 'OUTER BOUND (timelike link + one spatial link per step)' if FAT else 'link-path order (inner bound)')
geoms = []
for f in files:
    g = Geometry(f); geoms.append(g)
log(f"{len(geoms)} configurations; T={geoms[0].T}")
print("\n-- volume profile (vertices per slice, blob-centred) --")
prof = np.mean([g.profile for g in geoms], axis=0)
T = geoms[0].T; offs = np.arange(-(T // 2), T - T // 2)
stalk = float(np.median(np.sort(prof)[:max(3, T // 6)]))
thresh = 0.15 * float(prof.max())           # a true stalk is a few vertices per slice
inblob = prof > thresh
has_stalk = not inblob.all()
halfwidth = int(np.max(np.abs(offs[inblob])))
core = max(2, int(0.6 * halfwidth)) if has_stalk else T // 4
if not has_stalk: stalk = 0.0
print("   offset: " + " ".join(f"{o:4d}" for o in offs))
print("   <N0>  : " + " ".join(f"{int(round(v)):4d}" for v in prof))
for i, g in enumerate(geoms):
    print(f"   conf {i:2d}: N0={g.n} N4={g.n3} N41={g.n31} links/vertex timelike {g.deg_t:.1f} all {g.deg_all:.1f} max slice={g.profile.max()} "
          f"blob slices(>{thresh:.0f})={(g.profile > thresh).sum()}")
print(f"   {'stalk present' if has_stalk else 'NO STALK: universe fills the whole time circle'}; "
      f"min slice {prof.min():.0f}, max {prof.max():.0f}; blob half-width {halfwidth}; order sampling within +-{core}")
# cos^3 check (3+1 de Sitter: N(t) ~ cos^3(t/B))
w = offs[inblob]; pv = prof[inblob] - stalk
best = None
for B in np.linspace(1.0, T, 400):
    arg = w / B
    m = np.where(np.abs(arg) < math.pi / 2, np.cos(arg), 0.0)
    for p, name in ((m ** 3, "cos^3"), (m ** 2, "cos^2")):
        if p.sum() == 0: continue
        a = (pv * p).sum() / (p * p).sum()
        r2 = 1 - ((pv - a * p) ** 2).sum() / ((pv - pv.mean()) ** 2).sum()
        if best is None or r2 > best[0]: best = (r2, name, B)
if best is not None and has_stalk:
    print(f"   best blob fit: {best[1]}(t/{best[2]:.2f}), R^2 = {best[0]:.4f}")

# spatial size of the slices in link units (BFS on the spatial-link graph)
print("\n-- spatial extent of the central slices (spatial-link graph distance) --")
ds = []; ecc = []; degs = []
for g in geoms:
    for off in (-1, 0, 1):
        sl = np.nonzero(g.rel[g.time] == off)[0]
        for x in rng.choice(sl, size=min(8, len(sl)), replace=False):
            seen = np.zeros(g.n, dtype=bool); seen[x] = True; f = np.array([x]); d = 0; tot = 0; cnt = 0
            while True:
                nf = expand(f, g.S); nf = nf[~seen[nf]]
                if len(nf) == 0: break
                d += 1; seen[nf] = True; tot += d * len(nf); cnt += len(nf); f = nf
            if cnt: ds.append(tot / cnt); ecc.append(d)
        degs.append(float(g.S[sl].sum() / len(sl)))
print(f"   spatial links per vertex {np.mean(degs):.1f}; mean distance between two vertices of a slice {np.mean(ds):.2f} links; "
      f"farthest vertex {np.mean(ecc):.1f} links (max {max(ecc)})")

Vall = {L: [] for L in LS}; Pall = {}; Fall = {}; Full = {L: [0, 0] for L in LS}
RH = {s: [] for s in SIGMAS}; RF = {s: [] for s in SIGMAS}
for i, g in enumerate(geoms):
    V, pr, fat, fl = order_profile(g, core)
    for L in LS:
        Vall[L].extend(V[L]); Full[L][0] += fl[L][0]; Full[L][1] += fl[L][1]
    for b, fs in pr.items(): Pall.setdefault(b, []).extend(fs)
    for b, fs in fat.items(): Fall.setdefault(b, []).extend(fs)
    rh = return_probs(g, g.hasse, halfwidth); rf = return_probs(g, g.full, halfwidth)
    for s in SIGMAS: RH[s].append(rh[s]); RF[s].append(rf[s])
    log(f"  measured conf {i+1}/{len(geoms)}")

print("\n-- interval volume V against proper time L --")
print("     L     <V>        n   cone fills slice%   local slope")
prev = None
for L in LS:
    v = Vall[L]
    if len(v) < 20: continue
    m = float(np.mean(v)); fr = 100.0 * Full[L][0] / max(1, Full[L][1])
    s = "" if prev is None else f"{(math.log(m)-math.log(prev[1]))/(math.log(L)-math.log(prev[0])):.2f}"
    print(f"   {L:4d}  {m:9.1f}  {len(v):6d}   {fr:5.1f}             {s}")
    prev = (L, m)

def dint_table(title, P):
    print(f"\n-- {title}: ordering fraction f(k), Myrheim-Meyer d_int(k) --")
    print("     k~     CDT f        d_int  (n)     references: Minkowski-4D  cube-cone  simplex-cone")
    for b in sorted(P):
        fc = P[b]
        if len(fc) < 20: continue
        mc = float(np.mean(fc)); se = float(np.std(fc) / math.sqrt(len(fc)))
        kk = min(int(1.5 * b), 400)
        refs = "  ".join(f"{d_from_f(cone_reference(kind, kk, 30)):.2f}" for kind in ("mink", "cube", "simplex"))
        print(f"   {b:5d}   {mc:.4f}({int(round(se*1e4)):d})  {d_from_f(mc):.2f}  ({len(fc)})        {refs}")
dint_table("uniform pairs", Pall)
dint_table("fattest-of-6 pairs", Fall)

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
spec_table("Hasse (timelike-link) graph", RH, geoms[0].n)
spec_table("full vertex graph", RF, geoms[0].n)
log("DONE-CDT-4D")
