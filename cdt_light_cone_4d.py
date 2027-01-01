#!/usr/bin/env python3
"""HOW MANY LIGHT-CROSSING TIMES ACROSS IS A 3+1 CDT SPATIAL SLICE?

Why the causal-set instruments find no scaling window on the 3+1
configurations (stage 5).  Timelike links are timelike curves, so the
link-path order is CONTAINED in the true causal order of the piecewise
flat geometry: the true light cone is at least as wide as the link cone.
An outer estimate widens the cone by one spatial link per time step
(see the --fat note in cdt_causal_order_4d.py; assumes alpha <= 1).

Measured per ensemble, from random vertices near the centre of the blob:
  - spatial size of a slice in spatial links (mean distance, farthest
    vertex, ball growth),
  - fraction of the slice L steps later that lies inside the cone, for
    the inner (link) and outer (link + one spatial link) cones.

usage: cdt_light_cone_4d.py conf1.cfg [conf2.cfg ...]
"""
import math, sys
import numpy as np
import scipy.sparse as sp
rng = np.random.default_rng(20261124)

def load(path):
    d = np.array(open(path).read().split(), dtype=np.int64)
    T = int(d[1]); n = int(d[2]); tm = d[3:3 + n]; ns = int(d[3 + n])
    tv = d[4 + n:4 + n + 10 * ns].reshape(ns, 10)[:, :5]
    pr = np.concatenate([tv[:, [a, b]] for a in range(5) for b in range(a + 1, 5)])
    ta = tm[pr[:, 0]]; tb = tm[pr[:, 1]]; same = ta == tb
    up = (tb - ta) % T == 1; dn = (ta - tb) % T == 1
    def mat(r, c):
        M = sp.csr_matrix((np.ones(len(r), dtype=np.int32), (r, c)), shape=(n, n)); M.sum_duplicates(); M.data[:] = 1; return M
    F = mat(np.concatenate([pr[up, 0], pr[dn, 1]]), np.concatenate([pr[up, 1], pr[dn, 0]]))
    S = mat(np.concatenate([pr[same, 0], pr[same, 1]]), np.concatenate([pr[same, 1], pr[same, 0]]))
    Ffat = (F + F @ S).tocsr(); Ffat.data[:] = 1
    sizes = np.bincount(tm, minlength=T)
    ang = 2 * math.pi * np.arange(T) / T
    c = int(round(math.atan2((sizes * np.sin(ang)).sum(), (sizes * np.cos(ang)).sum()) / (2 * math.pi) * T)) % T
    return T, n, tm, F, Ffat, S, sizes, c

def expand(front, M):
    ip = M.indptr
    return np.unique(np.concatenate([M.indices[ip[v]:ip[v + 1]] for v in front])) if len(front) else front

LMAX = 8; RMAX = 8
fill = {"inner": [[] for _ in range(LMAX)], "outer": [[] for _ in range(LMAX)]}
ball = [[] for _ in range(RMAX + 1)]; mean_d = []; ecc = []; slice_n = []
for path in sys.argv[1:]:
    T, n, tm, F, Ffat, S, sizes, c = load(path)
    start_slice = (c - 3) % T                      # cones run through the fattest part of the blob
    sl = np.nonzero(tm == start_slice)[0]
    for x in rng.choice(sl, size=min(30, len(sl)), replace=False):
        for name, M in (("inner", F), ("outer", Ffat)):
            f = np.array([x])
            for L in range(LMAX):
                f = expand(f, M)
                fill[name][L].append(len(f) / sizes[(start_slice + L + 1) % T])
    cs = np.nonzero(tm == c)[0]; slice_n.append(len(cs))
    for x in rng.choice(cs, size=min(30, len(cs)), replace=False):
        seen = np.zeros(n, dtype=bool); seen[x] = True; f = np.array([x]); r = 0; tot = 0; cum = 1
        ball[0].append(1)
        while True:
            nf = expand(f, S); nf = nf[~seen[nf]]
            if len(nf) == 0: break
            r += 1; seen[nf] = True; tot += r * len(nf); cum += len(nf); f = nf
            if r <= RMAX: ball[r].append(cum)
        for rr in range(r + 1, RMAX + 1): ball[rr].append(cum)
        mean_d.append(tot / (cum - 1)); ecc.append(r)
print(f"{len(sys.argv)-1} configurations; central slice holds {np.mean(slice_n):.0f} vertices")
print(f"spatial size: mean distance between two vertices {np.mean(mean_d):.2f} links; farthest vertex {np.mean(ecc):.1f} links (max {max(ecc)})")
print("spatial ball |B(r)| (vertices within r spatial links), and local growth exponent:")
prev = None
for r in range(1, RMAX + 1):
    m = float(np.mean(ball[r])); frac = m / np.mean(slice_n)
    s = "" if prev is None else f"{(math.log(m) - math.log(prev[1])) / (math.log(r) - math.log(prev[0])):.2f}"
    print(f"   r={r}  {m:8.1f}  ({100*frac:5.1f}% of slice)  {s}")
    prev = (r, m)
    if frac > 0.999: break
print("fraction of the slice L steps later inside the light cone:")
print("    L    inner (link cone)   outer (link + 1 spatial)")
for L in range(LMAX):
    print(f"   {L+1:2d}        {100*np.mean(fill['inner'][L]):5.1f}%              {100*np.mean(fill['outer'][L]):5.1f}%")
