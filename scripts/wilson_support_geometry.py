"""Exact finite checks for the four-dimensional support counting note."""
import argparse
from collections import Counter
from itertools import product
from pathlib import Path
import json
import random

if not __debug__:
    raise RuntimeError("Enable assertions")
OUT = Path(__file__).resolve().parents[1] / "data/wilson_support_geometry.json"
AXES = range(4)
MOVES = tuple((j, s) for j in AXES for s in (-1, 1))
CORNERS = list(product(range(2), repeat=4))


def step(u, j, s):
    return u[:j] + (u[j]+s,) + u[j+1:]


def coarse(x, side):
    return tuple(j//side for j in x)


def label(x, side, t):
    return tuple(j//side+int(j % side >= t) for j in x)


def tree(points):
    reached = {min(points)}
    queue = list(reached)
    edges = []
    for x in queue:
        for j, s in MOVES:
            z = step(x, j, s)
            if z in points and z not in reached:
                reached.add(z)
                queue.append(z)
                edges.append((x,z,j,s))
    assert reached == points
    return edges


def checked(S, L):
    B = {coarse(x,L) for x in S}
    n, m = len(S), len(B)
    T = tree(S)
    inter = [(a,b) for a,b,_,_ in T if coarse(a,L) != coarse(b,L)]
    inside = len(T)-len(inter)
    assert n >= m+inside
    changes = 0
    for t in range(1,L):
        c = {x:label(x,L,t) for x in S}
        assert all(c[a] == c[b] for a,b in inter)
        vertices = set(c.values())
        k = len(vertices)-1
        mod = sum(c[a] != c[b] for a,b,_,_ in T)
        assert k <= mod and m <= 16+8*k
        changes += mod
    assert changes == inside
    outside = any(max(a)-min(a)>1 for a in zip(*B))
    if outside:
        assert (24+L-1)*m <= 24*n
    if n==m:
        assert not outside
    assert (8+L-1)*m <= 8*n+16*(L-1)
    return n,m


def stages(L,h):
    S = set(product((L-1,L),repeat=4))
    for j in range(1,h+1):
        S.update((i,L,L,L) for i in range(j*L+1,(j+1)*L))
        S.update(((j+1)*L,)+a for a in product((L-1,L),repeat=3))
    n,m = checked(S,L)
    assert m == 16+8*h and n == m+(L-1)*h
    return [n,m]


def equality_lifts():
    # Explore crossing edges from one fine-root candidate, using no
    # assumptions about inactive or active coordinates in the count.
    nbr = [sum(1 << (x^(1<<j)) for j in AXES) for x in range(16)]
    hist, lifts = Counter(), Counter()
    for B in range(1,1<<16):
        root = (B & -B).bit_length()-1
        seen = frontier = 1 << root
        while frontier:
            i = (frontier & -frontier).bit_length()-1
            fresh = nbr[i] & B & ~seen
            seen |= fresh
            frontier = (frontier ^ (1<<i)) | fresh
        if seen != B:
            continue
        cells = [x for x in range(16) if B>>x & 1]
        d = sum(len({CORNERS[x][j] for x in cells})==2 for j in AXES)
        h = 0
        for offset in range(16):
            # Across a side-2 cell wall, only outward-facing bits
            # allow motion. An allowed move flips the offset bit.
            queue = [(root,offset)]
            reached = 1<<root
            for x,r in queue:
                for j in AXES:
                    bit = 1<<j
                    if not ((r^x)&bit):
                        continue
                    z = x^bit
                    if (B>>z)&1 and not (reached>>z)&1:
                        queue.append((z,r^bit))
                        reached |= 1<<z
            h += reached == B
        assert h == 2**(4-d)
        hist[d] += 1
        lifts[d] += h
    return [hist[i] for i in range(5)], [lifts[i] for i in range(5)]


def main():
    h,l = equality_lifts()
    rng = random.Random(270)
    roots = 0
    for L in (2,3,4,5,7,8,12,16):
        for _ in range(32):
            x = tuple(rng.randrange(-L,L) for _ in AXES)
            S = {x}
            for _ in range(120):
                x = step(x,*rng.choice(MOVES))
                S.add(x)
            checked(S,L)
            roots += 1
    return dict(corner_subsets_examined=65535, connected_by_active_axes=h,
                exact_lifts_by_active_axes_side2=l, walks_checked=roots,
                sharp={str(L):[stages(L,h) for h in (1,2,3,12)]
                       for L in (2,3,4,5,7,8,12,16)})


if __name__ == "__main__":
    p = argparse.ArgumentParser()
    p.add_argument("--write", action="store_true")
    opts = p.parse_args()
    result = main()
    output = json.dumps(result,sort_keys=True,indent=2)+"\n"
    if opts.write:
        OUT.write_text(output)
    assert OUT.read_text() == output
    print(json.dumps(result))
