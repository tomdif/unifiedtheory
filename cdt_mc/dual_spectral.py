#!/usr/bin/env python3
"""Spectral dimension on the dual graph (top simplices joined across shared
facets) for configurations written by cdt_mc/cdt (D = 3 or 4).
usage: dual_spectral.py cfg1 [cfg2 ...]"""
import math, sys
import numpy as np
import scipy.sparse as sp
rng = np.random.default_rng(20261123)
SIG = [2, 4, 8, 16, 24, 32, 48, 64, 96, 128, 192, 256, 384, 512, 768, 1024, 1536, 2048, 3072, 4096]
NS = 64
acc = {s: [] for s in SIG}
for path in sys.argv[1:]:
    d = np.array(open(path).read().split(), dtype=np.int64)
    D, T, nv = int(d[0]), int(d[1]), int(d[2]); time = d[3:3 + nv]; ns = int(d[3 + nv])
    body = d[4 + nv:4 + nv + 2 * (D + 1) * ns].reshape(ns, 2 * (D + 1))
    sizes = np.bincount(time, minlength=T)
    ang = 2 * math.pi * np.arange(T) / T
    c = int(round(math.atan2((sizes * np.sin(ang)).sum(), (sizes * np.cos(ang)).sum()) / (2 * math.pi) * T)) % T
    rel = (np.arange(T) - c + T // 2) % T - T // 2
    A = sp.csr_matrix((np.ones((D + 1) * ns, dtype=np.float32),
                       (np.repeat(np.arange(ns), D + 1), body[:, D + 1:].ravel())), shape=(ns, ns))
    W = (0.5 * sp.identity(ns, dtype=np.float32, format="csr") + (0.5 / (D + 1)) * A).T.tocsr()
    cand = np.nonzero(np.abs(rel[time[body[:, 0]]]) <= 2)[0]
    starts = rng.choice(cand, size=NS, replace=False)
    X = np.zeros((ns, NS), dtype=np.float32); X[starts, np.arange(NS)] = 1.0
    for s in range(1, max(SIG) + 1):
        X = W @ X
        if s in SIG: acc[s].append(float(np.mean(X[starts, np.arange(NS)])))
    print(f"done {path.split('/')[-1]}  D={D} N={ns} N0={nv}", flush=True)
print(f"\n-- dual graph: spectral dimension, lazy walk (floor 1/N = {1.0/ns:.2e}) --")
print("   sigma   P_return        d_s")
prev = None
for s in SIG:
    P = float(np.mean(acc[s]))
    dd = "" if prev is None else f"{-2*(math.log(P)-math.log(prev[1]))/(math.log(s)-math.log(prev[0])):.2f}"
    print(f"   {s:5d}   {P:.6f}    {dd}{'' if P > 2.0/ns else '  (floor-limited)'}")
    prev = (s, P)
