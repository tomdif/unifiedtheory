#!/usr/bin/env python3
"""Spectral dimension of 2+1 CDT on the DUAL graph (tetrahedra joined
across shared triangles; 4-regular) - the instrument used in the CDT
literature (Benedetti-Henson 2009).  Companion to
cdt_causal_order_3d.py, which walks on the vertex graphs.
usage: cdt_dual_spectral_3d.py conf1.cdt [conf2.cdt ...]"""
import math, sys
import numpy as np
import scipy.sparse as sp
rng = np.random.default_rng(20261123)
SIG = [2, 4, 8, 16, 24, 32, 48, 64, 96, 128, 192, 256, 384, 512, 768, 1024, 1536, 2048]
acc = {s: [] for s in SIG}
for path in sys.argv[1:]:
    d = np.array(open(path).read().split(), dtype=np.int64)
    n0 = int(d[1]); time = d[2:2 + n0]; n3 = int(d[3 + n0])
    body = d[4 + n0:4 + n0 + 8 * n3].reshape(n3, 8)
    T = int(time.max()) + 1
    sizes = np.bincount(time, minlength=T)
    ang = 2 * math.pi * np.arange(T) / T
    c = int(round(math.atan2((sizes * np.sin(ang)).sum(), (sizes * np.cos(ang)).sum()) / (2 * math.pi) * T)) % T
    rel = (np.arange(T) - c + T // 2) % T - T // 2
    A = sp.csr_matrix((np.ones(4 * n3, dtype=np.float32),
                       (np.repeat(np.arange(n3), 4), body[:, 4:].ravel())), shape=(n3, n3))
    W = (0.5 * sp.identity(n3, dtype=np.float32, format="csr") + 0.125 * A).T.tocsr()
    cand = np.nonzero(np.abs(rel[time[body[:, 0]]]) <= 3)[0]
    starts = rng.choice(cand, size=128, replace=False)
    X = np.zeros((n3, 128), dtype=np.float32); X[starts, np.arange(128)] = 1.0
    for s in range(1, max(SIG) + 1):
        X = W @ X
        if s in SIG: acc[s].append(float(np.mean(X[starts, np.arange(128)])))
    print(f"done {path.split('/')[-1]}  N3={n3}", flush=True)
print(f"\n-- dual (tetrahedron) graph: spectral dimension, lazy walk (floor 1/N3 = {1.0/n3:.2e}) --")
print("   sigma   P_return        d_s")
prev = None
for s in SIG:
    P = float(np.mean(acc[s]))
    dd = "" if prev is None else f"{-2*(math.log(P)-math.log(prev[1]))/(math.log(s)-math.log(prev[0])):.2f}"
    print(f"   {s:5d}   {P:.6f}    {dd}{'' if P > 2.0/n3 else '  (floor-limited)'}")
    prev = (s, P)
