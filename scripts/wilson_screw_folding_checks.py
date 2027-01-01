"""Symbolic Wilson plaquettes, twisted seams and translated endpoint laws."""
import argparse
from collections import Counter
import json
from pathlib import Path
from itertools import product, combinations

if not __debug__:
    raise RuntimeError("Use assertions")

OUT=Path(__file__).resolve().parents[1]/"data/wilson_screw_folding_checks.json"

def cyclic_trace(w):
    rev = tuple(-i for i in reversed(w))
    return min(r[i:] + r[:i] for r in (w, rev) for i in range(4))


def compare(t, h, N, a, b, cnt):
    s = 2*h

    def reduce_point(x, y, u, v):
        wrap, y0 = divmod(y, s)
        return x % t, y0, (u-2*a*wrap) % N, (v-2*b*wrap) % N

    def inversion(p):
        x, y, u, v = p
        return reduce_point(x, -y, 1-u, 1-v)

    def step(p, k, fold):
        q = list(p)
        q[k] += 1
        if fold:
            x, w, u, v = q
            assert w <= h
            return x % (2*t), w, u % N, v % N
        q = reduce_point(*q)
        return inversion(q) if k == 0 and q[0] == 0 else q

    def half_sign(p, k):
        # On the first half, the two transverse signs are changed only
        # at the last wall, by the coboundary of the specified bands.
        _, w, u, v = p
        assert w <= h and (k != 1 or w < h)
        if k == 1 and w == h-1:
            return (2 if 0 < u <= a else 0) | (4 if 0 < v <= b else 0)
        if k == 2:
            return 2 if u == (a if w == h else 0) else 0
        if k == 3:
            return 4 if v == (b if w == h else 0) else 0
        return 0

    def eta(p, k):
        assert k != 0
        if p[1] < h or (p[1] == h and k != 1):
            return half_sign(p, k)
        return half_sign(inversion(step(p, k, False)), k)

    def label(p, k):
        x, y, u, v = p
        assert 0 <= x < t and 0 <= y < s and 0 <= u < N and 0 <= v < N
        return 1+k+4*(v+N*(u+N*(y+s*x)))

    def edge(p, k, fold):
        x, w, u, v = p
        if not fold or x < t:
            return label(p, k), 0
        orig = (x-t, w, u, v)
        if k == 0:
            return label(inversion(orig), k), int(w == 0 and x == 2*t-1)
        return -label(inversion(step(orig, k, False)), k), half_sign(p, k)

    def plaquette(p, i, j, fold):
        q, r = step(p, i, fold), step(p, j, fold)
        seam = not fold and i == 0 and p[0] == t-1
        q1 = step(r, i, fold) if seam else q
        if seam:
            assert step(q1, j, fold) == q
        else:
            assert step(r, i, fold) == step(q, j, fold)
        e0, f0 = edge(p, i, fold)
        e1, f1 = edge(q1, j, fold)
        e2, f2 = edge(r, i, fold)
        e3, f3 = edge(p, j, fold)
        mask = f0 ^ f1 ^ f2 ^ f3
        if seam:
            mask ^= eta(p, j) ^ (1 if j == 1 and p[1] == s-1 else 0)
            assert eta(p, j) == eta(q1, j)
        if not fold and i:
            assert eta(p, i) ^ eta(q, j) ^ eta(r, i) ^ eta(p, j) == 0
        return cyclic_trace((e0, -e1 if seam else e1, -e2, -e3)), mask

    def endpoint(p, k):
        x, w, u, v = p
        d, e = (0, 0) if w == 0 else (a, b)
        j = ((x+t) % (2*t), w,
             (1+2*d-u-int(k == 2)) % N, (1+2*e-v-int(k == 3)) % N)
        v0, f0 = edge(p, k, True)
        v1, f1 = edge(j, k, True)
        assert v0 == (v1 if k == 0 else -v1)
        expect = half_sign(p, k)
        if w == 0 and k == 0 and x % t == t-1:
            expect ^= 1
        assert f0 ^ f1 == expect
        cnt["endpoint_link_tests"] += 1

    def tally(fold):
        edges, sq = Counter(), Counter()
        for p in product(range(2*t if fold else t), range(h+1 if fold else s),
                         range(N), range(N)):
            boundary = fold and p[1] in (0, h)
            if not fold:
                assert inversion(inversion(p)) == p
            for k in range(4):
                if fold and k == 1 and p[1] == h:
                    continue
                if boundary and k != 1:
                    endpoint(p, k)
                edges[abs(edge(p, k, fold)[0])] += 1 if boundary and k != 1 else 2
            for i, j in combinations(range(4), 2):
                if fold and p[1] == h and 1 in (i, j):
                    continue
                sq[plaquette(p, i, j, fold)] += 1 if boundary and 1 not in (i, j) else 2
        assert len(edges) == 4*t*s*N*N and set(edges.values()) == {2}
        assert sum(sq.values()) == 2*6*t*s*N*N
        return sq

    left, right = tally(False), tally(True)
    assert left == right, (t, h, N, a, b, list((left-right).items())[:2],
                           list((right-left).items())[:2])
    cnt["geometries"] += 1
    cnt["distinct_original_links"] += 4*t*s*N*N
    cnt["original_plaquettes"] += 6*t*s*N*N
    cnt["plaquettes_times_sign_choices"] += 8*6*t*s*N*N


def check(cnt):
    for t, h, n in [(4,2,4), (4,3,4), (5,3,6), (6,4,6)]:
        for a, b in product(range(n), repeat=2):
            compare(t,h,n,a,b,cnt)


def main():
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument("--write",action="store_true")
    args=p.parse_args()
    cnt=Counter()
    check(cnt)
    s=json.dumps({"counts":cnt, "scope":"finite symbolic checks of the twisted inversion fold only"},sort_keys=True,indent=2)+"\n"
    if args.write:
        OUT.write_text(s)
    assert OUT.read_text()==s
    print(s)


if __name__=="__main__":
    main()

