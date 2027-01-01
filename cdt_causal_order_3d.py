#!/usr/bin/env python3
"""CDT AS A DYNAMICS FOR THE CAUSAL ORDER - stage 2: 2+1 dimensions.

Stage 1 (cdt_causal_order_2d.py) calibrated the instruments on 1+1 CDT,
where nothing flows.  2+1 CDT is the smallest case with a non-trivial
gravitational answer: in its extended ("de Sitter") phase the volume
profile is a cos^2 blob and the spectral dimension is reported to run
from ~2 at short scales to ~3 at large scales (Benedetti-Henson 2009).
The free-downset growth law runs the other way (HOW_TO_GET_4D.md).

INPUT.  Configurations exported by the public Monte Carlo code of
Brunekreef-Goerlich-Loll (arXiv:2310.16744, github JorenB/3d-cdt):
vertex slice labels + tetrahedra.  Spatial topology S^2, time periodic.

CAUSAL ORDER.  x < y iff a future-directed path of timelike links
(tetrahedron edges joining adjacent slices) runs from x to y, read
locally (time is periodic; only cones much shorter than the period
are used).  The Hasse graph is the timelike-link graph.

INSTRUMENTS, as in stage 1: volume profile (thermalisation / phase
check), V(L), Myrheim-Meyer d_int(k) on order intervals, spectral
dimension on the Hasse graph and on the full vertex graph.

REGISTERED READINGS (written before the run)
  (i)   FLOW UP: d_s rises with sigma toward ~3 over the resolvable
        window and the order instruments rise with scale: CDT dynamics
        produces, on the repo's instruments, the profile the growth
        law does not.
  (ii)  FLAT / DOWN: no rise - either not thermalised into the de
        Sitter phase (check the volume profile) or window too small.
  (iii) spectral rises but the order instruments do not: the
        link-path causal order of a CDT is a poor causal set at this
        size (consistent with the stage-1 Myrheim-Meyer deficit).

usage: cdt_causal_order_3d.py conf1.cdt [conf2.cdt ...]
"""
import math, sys, time
import numpy as np
import scipy.sparse as sp

T0 = time.time()
def log(*a): print(f"[{time.time()-T0:7.1f}s]", *a, flush=True)
rng = np.random.default_rng(20261123)
NPAIR = 600; NSTART = 192; KCAP = 5000
LS = [2, 3, 4, 5, 6, 8, 10, 12]
SIGMAS = [2, 3, 4, 6, 8, 12, 16, 24, 32, 48, 64, 96, 128, 192, 256, 384, 512]

class Geometry:
    def __init__(self, path):
        d = np.array(open(path).read().split(), dtype=np.int64)
        n0 = int(d[1]); self.time = d[2:2 + n0]
        assert d[2 + n0] == n0
        n3 = int(d[3 + n0]); body = d[4 + n0:4 + n0 + 8 * n3].reshape(n3, 8)
        assert d[4 + n0 + 8 * n3] == n3
        tv = body[:, :4]
        self.n = n0; self.n3 = n3; self.T = int(self.time.max()) + 1
        T = self.T
        pairs = np.concatenate([tv[:, [a, b]] for a in range(4) for b in range(a + 1, 4)])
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
        self.F = F; self.P = F.T.tocsr()
        self.hasse = ((F + F.T) > 0).astype(np.float32).tocsr()
        self.full = ((F + F.T + S + S.T) > 0).astype(np.float32).tocsr()
        self.sizes = np.bincount(self.time, minlength=T)
        self.n31 = int(((self.time[tv[:, 0]] == self.time[tv[:, 1]]) &
                        (self.time[tv[:, 1]] == self.time[tv[:, 2]])).sum())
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

MM_D = np.array([1.5, 2, 3, 4, 5, 6, 8, 10], float)
MM_F = np.array([0.75, 0.5000, 0.2296, 0.0994, 0.0417, 0.0170, 0.00287, 0.000496])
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
    """ordering fraction of k points in a continuum order interval:
    'mink' = 3D Minkowski, 'square' = square-pyramid cone (regular
    prism lattice), 'simplex' = simplicial cone (product order)."""
    fs = []
    for _ in range(trials):
        if kind == "simplex":
            p = rng.random((k, 3)); rel = np.all(p[:, None, :] < p[None, :, :], axis=2).sum()
        else:
            pts = np.empty((0, 3))
            while len(pts) < k:
                q = rng.random((4 * k, 3)) * [1, 1, 1] - [0.5, 0.5, 0]
                r = np.hypot(q[:, 0], q[:, 1]) if kind == "mink" else np.max(np.abs(q[:, :2]), axis=1)
                keep = (r < q[:, 2]) & (r < 1 - q[:, 2])
                pts = np.concatenate([pts, q[keep]])
            pts = pts[:k]
            dt = pts[None, :, 2] - pts[:, None, 2]
            dx = pts[None, :, 0] - pts[:, None, 0]; dy = pts[None, :, 1] - pts[:, None, 1]
            r = np.hypot(dx, dy) if kind == "mink" else np.maximum(np.abs(dx), np.abs(dy))
            rel = (r < dt).sum()
        fs.append(rel / (k * (k - 1) / 2))
    return float(np.mean(fs))

# --------------------------------------------------------------------- run
files = sys.argv[1:]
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
    print(f"   conf {i:2d}: N0={g.n} N3={g.n3} N31={g.n31} max slice={g.profile.max()} "
          f"blob slices(>{thresh:.0f})={(g.profile > thresh).sum()}")
print(f"   {'stalk present' if has_stalk else 'NO STALK: universe fills the whole time circle'}; "
      f"min slice {prof.min():.0f}, max {prof.max():.0f}; blob half-width {halfwidth}; order sampling within +-{core}")
# cos^2 check (2+1 de Sitter: N(t) ~ cos^2(t/B))
w = offs[inblob]; pv = prof[inblob] - stalk
best = None
for B in np.linspace(1.0, T, 400):
    arg = w / B
    m = np.where(np.abs(arg) < math.pi / 2, np.cos(arg) ** 2, 0.0)
    for p, name in ((m, "cos^2"), (np.sqrt(m), "cos")):
        if p.sum() == 0: continue
        a = (pv * p).sum() / (p * p).sum()
        r2 = 1 - ((pv - a * p) ** 2).sum() / ((pv - pv.mean()) ** 2).sum()
        if best is None or r2 > best[0]: best = (r2, name, B)
if best is not None and has_stalk:
    print(f"   best blob fit: {best[1]}(t/{best[2]:.2f}), R^2 = {best[0]:.4f}")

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
    print("     k~     CDT f        d_int  (n)     references: Minkowski-3D  square-cone  simplex-cone")
    for b in sorted(P):
        fc = P[b]
        if len(fc) < 20: continue
        mc = float(np.mean(fc)); se = float(np.std(fc) / math.sqrt(len(fc)))
        kk = min(int(1.5 * b), 600)
        refs = "  ".join(f"{d_from_f(cone_reference(kind, kk, 30)):.2f}" for kind in ("mink", "square", "simplex"))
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
log("DONE-CDT-3D")
