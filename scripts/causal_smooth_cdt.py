#!/usr/bin/env python3
"""All periodic cuts of a saved triangulation, using the repository link order.

Only the past-count cap is tested. Each cut has its own unwrapped order.
All vertices in all possible final slices are checked. Once a whole
spatial slice is reached, all earlier slices are ancestors by the verified
outgoing-link property. No proper times or physical aspect ratio are assumed.
"""
from pathlib import Path
import hashlib
import json
import numpy as np
from scipy.sparse import csr_matrix
from causal_smooth_selection import budget, cap, popcount
from math import isqrt


def read(path):
    data = path.read_bytes()
    d = np.fromstring(data, dtype=np.int64, sep=" ")
    dim, T, n = map(int, d[:3])
    assert dim == 4 and T > 2
    times = d[3:3+n]
    body = d[n+4:].reshape(-1, 10)
    assert len(body) == d[n+3]
    rows, cols = [], []
    for i in range(5):
        for j in range(i+1, 5):
            a, b = body[:, i], body[:, j]
            dt = (times[b]-times[a]) % T
            assert np.isin(dt, [0, 1, T-1]).all()
            rows.extend([a[dt == 1], b[dt == T-1]])
            cols.extend([b[dt == 1], a[dt == T-1]])
    src, dst = np.concatenate(rows), np.concatenate(cols)
    pred = csr_matrix((np.ones(len(src), dtype=bool), (dst, src)), shape=(n, n))
    assert (pred.getnnz(axis=1) > 0).all() and (pred.getnnz(axis=0) > 0).all()
    slices = [np.flatnonzero(times == j) for j in range(T)]
    return hashlib.sha256(data).hexdigest(), slices, pred


def inspect(path):
    digest, slices, pred = read(path)
    sizes = list(map(len, slices))
    T, n = len(sizes), sum(sizes)
    limit = min(n-1, (n-1+isqrt(2*(n-1)*budget(n-1)))//2)
    assert cap(n-1, limit) and not cap(n-1, limit+1)
    # Each row is an integer bit set in local coordinates on the previous slice.
    backs = []
    for j in range(T):
        adjacency = pred[slices[j]][:, slices[j-1]].toarray()
        backs.append([int.from_bytes(v.tobytes(), "little") for v in
                      np.packbits(adjacency, axis=1, bitorder="little")])
    rows = []
    for j in range(T):
        values = []
        for start in range(sizes[j]):
            mask = 1 << start
            total, remain = 0, n-sizes[j]
            for k in range(1,T):
                reach = 0
                table = backs[(j-k+1) % T]
                while mask:
                    low = mask & -mask
                    reach |= table[low.bit_length()-1]
                    mask ^= low
                count = popcount(reach)
                width = sizes[(j-k) % T]
                if count == width:
                    total += remain
                    break
                total += count
                remain -= width
                mask = reach
            values.append(total)
        # Independent sparse propagation for one vertex per cut.
        vec = np.zeros(n, dtype=bool)
        vec[slices[j][0]] = True
        expected = 0
        for k in range(1, T):
            vec = pred.T @ vec
            expected += int(np.count_nonzero(vec))
        assert expected == values[0]
        rows.append(dict(last_slice=j, first_slice=(j+1) % T,
                         min_past=min(values), max_past=max(values),
                         vertices=len(values), over_cap=sum(v > limit for v in values)))
    return dict(file=path.name, sha256=digest, vertices=n, T=T, largest_possible_cap=limit,
                cuts_with_a_witness=sum(r["over_cap"] > 0 for r in rows),
                cuts_with_every_final_vertex_over=sum(r["over_cap"] == r["vertices"] for r in rows),
                smallest_max_fraction=min(r["max_past"] for r in rows)/n,
                largest_max_fraction=max(r["max_past"] for r in rows)/n,
                cuts=rows)


if __name__ == "__main__":
    print(json.dumps([inspect(Path(f"cdt_mc/runs/v4_big.cfg.{tag}"))
                      for tag in (3600, 4800, 6000)], indent=2))
