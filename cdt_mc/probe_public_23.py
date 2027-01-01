#!/usr/bin/env python3
"""On a public-code 2+1 configuration: for every (3,1)/(2,2) neighbour pair
(a candidate (2,3) move), does the edge the move would create already
exist, and would the public code's local test notice?"""
import sys, numpy as np
from collections import defaultdict
d = np.array(open(sys.argv[1]).read().split(), dtype=np.int64)
n0 = int(d[1]); time = d[2:2 + n0]; n3 = int(d[3 + n0])
body = d[4 + n0:4 + n0 + 8 * n3].reshape(n3, 8); tv = body[:, :4]; tn = body[:, 4:]
T = int(time.max()) + 1
adj = defaultdict(set)
for r in tv.tolist():
    for a in r:
        for b in r:
            if a != b: adj[a].add(b)
sets = [set(r) for r in tv.tolist()]
free = local = glob = 0
for i in range(n3):
    ts = time[tv[i]]
    lo = [v for v in tv[i] if (time[v] - ts.min()) % T == 0] if (ts.max() - ts.min()) == 1 else None
    vals, cnt = np.unique(ts, return_counts=True)
    if len(vals) != 2 or 3 not in cnt: continue          # a (3,1) or (1,3)
    base = [int(v) for v in tv[i] if (ts == time[v]).sum() == 3]
    apex = [int(v) for v in tv[i] if v not in base][0]
    for j in map(int, tn[i]):
        tsj = time[tv[j]]
        if sorted(np.unique(tsj, return_counts=True)[1].tolist()) != [2, 2]: continue
        shared = sets[i] & sets[j]
        if len(shared) != 3: continue
        a = (sets[i] - shared).pop(); b = (sets[j] - shared).pop()
        if b not in adj[a]: free += 1; continue
        loc = False
        for x, y in ((i, j), (j, i)):
            for nb in map(int, tn[x]):
                if nb in (i, j): continue
                if a in sets[nb] and b in sets[nb]: loc = True
        if loc: local += 1
        else: glob += 1
print(f"{sys.argv[1].split('/')[-1]}: candidate (2,3) moves: new edge free {free}; exists and local test sees it {local}; exists, only a global test sees it {glob}")
