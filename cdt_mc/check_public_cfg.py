#!/usr/bin/env python3
"""Is a configuration exported by the public 2+1 code a strict simplicial
manifold?  Counts (a) tetrahedra with a repeated vertex set, (b) edges
whose star is not a single cycle of tetrahedra (a doubled edge)."""
import sys, numpy as np
from collections import defaultdict
d = np.array(open(sys.argv[1]).read().split(), dtype=np.int64)
n0 = int(d[1]); n3 = int(d[3 + n0]); body = d[4 + n0:4 + n0 + 8 * n3].reshape(n3, 8)
tv = np.sort(body[:, :4], axis=1); tn = body[:, 4:]
keys = defaultdict(int)
for r in map(tuple, tv): keys[r] += 1
dup = sum(1 for v in keys.values() if v > 1)
star = defaultdict(list)
for i, r in enumerate(tv):
    for a in range(4):
        for b in range(a + 1, 4): star[(r[a], r[b])].append(i)
sets = [set(r) for r in tv.tolist()]
bad = 0
for (a, b), ts in star.items():
    tsset = set(ts); seen = {ts[0]}; stack = [ts[0]]
    while stack:
        x = stack.pop()
        for y in tn[x]:
            y = int(y)
            if y in tsset and y not in seen and a in sets[y] and b in sets[y]: seen.add(y); stack.append(y)
    if len(seen) != len(ts): bad += 1
print(f"{sys.argv[1].split('/')[-1]}: N0={n0} N3={n3} edges={len(star)} duplicate tetrahedra={dup} edges with disconnected star={bad}")
