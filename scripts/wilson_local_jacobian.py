"""Exact rank certificate for the local price derivatives in WILSON_LOCAL_JACOBIAN.md."""
from itertools import combinations, product
from math import isqrt
import json

if not __debug__:
    raise RuntimeError("Run without -O to check every pivot.")

P = 1009
SIZES = (2, 2, 2, 3)
AXES = range(4)
assert all(P % q != 0 for q in range(2, isqrt(P)+1))


def shift(x, i, d=1):
    return tuple(v+d*(j == i) for j, v in enumerate(x))


def border(face):
    x, i, j = face
    return ((x, i, 1), (shift(x, i), j, 1), (shift(x, j), i, -1), (x, j, -1))


def witness():
    edges = [(x, i) for i in AXES
             for x in product(*(range(s+(k != i)) for k, s in enumerate(SIZES)))]
    idx = {e: i for i, e in enumerate(edges)}
    faces = sorted({(y, min(i, j), max(i, j)) for x, i in edges for j in AXES
                    if j != i for y in (x, shift(x, j, -1))})
    # Independent check that the exterior faces have all been included.
    all_bases = tuple(product(*(range(-1, s+1) for s in SIZES)))
    assert set(faces) == {
        (x, i, j) for x in all_bases for i, j in combinations(AXES, 2)
        if any((y, l) in idx for y, l, _ in border((x, i, j)))}
    assert len(edges) == 297 and len(faces) == 864
    links = sorted({(x, i) for f in faces for x, i, _ in border(f)})
    a = {}
    t = 1
    for e in links:
        for c in range(3):
            t = 48271*t % 2147483647
            a[e, c] = t % P
    columns = []
    for f in sorted(faces, key=lambda f: sum((x, i) in idx for x, i, _ in border(f))):
        b = border(f)
        g = [sum(a[(x, i), c]*s for x, i, s in b) % P for c in range(3)]
        columns.append({3*idx[x, i]+c: s*z % P for x, i, s in b if (x, i) in idx
                        for c, z in enumerate(g) if z})
    return columns, len(links)


def eliminate(columns):
    # Each new pivot selects one additional output row of a square minor.
    pivots = {}
    prod = 1
    for data in columns:
        col = dict(data)
        while col:
            k = min(col)
            z = col[k]
            if k not in pivots:
                inv = pow(z, -1, P)
                pivots[k] = {i: v*inv % P for i, v in col.items()}
                prod = prod*z % P
                break
            for i, v in pivots[k].items():
                t = (col.get(i, 0)-v*z) % P
                if t:
                    col[i] = t
                else:
                    col.pop(i, None)
        else:
            raise AssertionError("Dependent column")
    return list(pivots), prod


def determinant(columns, rows):
    # Check the selected minor separately by dense row operations, working
    # from the opposite corner. Entries after reduction are always < P.
    import numpy as np
    a = np.array([[c.get(i, 0) for c in columns] for i in rows], dtype=np.int64)
    det = 1
    for j in reversed(range(len(rows))):
        i = int(np.flatnonzero(a[:j+1, j])[0])
        if i != j:
            a[[i, j]] = a[[j, i]]
            det = -det
        pivot = int(a[j, j])
        det = det*pivot % P
        nz = np.flatnonzero(a[:j, j])
        if nz.size:
            m = (a[nz, j]*pow(pivot, -1, P)) % P
            a[nz, :j+1] = (a[nz, :j+1]-m[:, None]*a[j, :j+1]) % P
    return det


if __name__ == '__main__':
    vectors, nlinks = witness()
    rows, residue = eliminate(vectors)
    assert len(rows) == 864 and residue == determinant(vectors, rows) != 0
    print(json.dumps(dict(box=SIZES, all_links=nlinks, edges=297, rows=891,
                          columns=len(vectors), rank=len(rows), modulus=P,
                          omitted_rows=sorted(set(range(891))-set(rows)),
                          determinant_in_pivot_order=residue), indent=2, sort_keys=True))
