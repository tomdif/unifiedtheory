"""Finite checks for WILSON_STRAIGHT_SEGMENTS.md. No Monte Carlo estimates."""
import json
from fractions import Fraction as Q
from itertools import combinations, product
from math import prod
from random import Random

if not __debug__:
    raise RuntimeError("Assertions are required.")


def weight(x):
    return bin(x).count("1")


def private_geometry():
    # Enumerate all possible initial sums and all local steps on a face.
    faces = intervals = 0
    for dim in (3, 4):
        q = 3*dim
        for h, di, dj in product(range(q), (1, 2), (1, 2)):
            for i, j in combinations(range(dim), 2):
                hits = [h == 3*i, h == 3*j, (h+di) % q == 3*j, (h+dj) % q == 3*i]
                assert sum(hits) <= 1
                faces += 1
        for n in [q, q+1, 2*q-1, 5*q, 7*q+1, 8*q-2]:
            r = (-n) % q
            marks = [0]
            for step in [1]*(n-r)+[2]*r:
                marks.append((marks[-1]+step) % q)
            assert marks.pop() == 0
            for target in range(q):
                seq = [int(h == target) for h in marks]*2
                partial = [0]
                for bit in seq:
                    partial.append(partial[-1]+bit)
                for start in range(n):
                    for length in range(1, n+1):
                        count = partial[start+length]-partial[start]
                        assert q*(count+3) >= length
                        intervals += 1
    return dict(face_patterns=faces, cyclic_intervals=intervals)


def rectangle_geometry():
    # Binary flux retains the exact set of occupied links by XOR.
    n, side = 13, 5
    def edge(x, y, j):
        return 1 << (2*((x % n)*n + y % n)+j)

    def rectangle(x, y, w, h):
        return (sum(edge(x+s, y+t, 0) for s in range(w) for t in (0, h)) +
                sum(edge(x+t, y+s, 1) for s in range(h) for t in (0, w)))

    rect = [rectangle(*v) for v in product((-1, 0, 6), (-1, 0, 6), (5, 6), (5, 6))]
    minima = []
    counts = []
    for k in range(1, 5):
        smallest, count = 2*n*n, 0
        for group in combinations(rect, k):
            bits = 0
            for word in group:
                bits ^= word
            if bits:
                smallest = min(smallest, weight(bits))
                count += 1
        assert smallest >= (side if k < 4 else 4)
        minima.append(smallest)
        counts.append(count)
    a, b, c, d = rect[:4]
    assert a ^ b ^ c ^ d == rectangle(4, 4, 1, 1)
    assert minima[-1] == 4
    return dict(period=n, side=side, nonzero=counts, smallest_support=minima)


def projections():
    # On a binary circle a frame change toggles the two incident bits.
    rng = Random(39317)
    n = 7
    full = 2**n-1
    turns = [((1 << j) | (1 << ((j-1) % n))) for j in range(n)]
    f = [rng.randrange(-100, 101) for _ in range(2**n)]
    def subsets(s):
        t = s
        while True:
            yield t
            if not t:
                break
            t = (t-1) & s
    coeff = [sum(v*(-1)**(weight((j & mask))) for j, v in enumerate(f))
             for mask in range(2**n)]
    sectors = [0]*(2**n)
    for links, c in enumerate(coeff):
        s = sum(1 << j for j, t in enumerate(turns) if weight((links & t)) == 1)
        # With no turn inside a segment the link frequencies there agree.
        for j in range(n):
            if not (s & (1 << j)):
                assert (links & turns[j]) in (0, turns[j])
        sectors[s] += c
    derivatives = [sum(sectors[u | t] for t in subsets(full ^ u)) for u in range(2**n)]
    for s in range(2**n):
        assert sectors[s] == sum((-1)**weight(t)*derivatives[t | s]
                                 for t in subsets(full ^ s))
    assert sum(sectors) == f[0]*(2**n)
    return dict(frame_sectors=len(sectors), reconstructed=sum(sectors))


def mixtures():
    # Two mixtures conditioned on a rough short bit with distinct biases.
    rng = Random(62231)
    cases = 0
    for _ in range(12):
        lengths = [rng.randrange(2, 8) for _ in range(5)]
        coeff = [[Q(rng.randrange(-8, 9), 8*2**l) for l in lengths] for _ in range(4)]
        for short in range(2):
            p = []
            for y in product([-1, 1], repeat=len(lengths)):
                def density(i):
                    return prod(1+c*v for c, v in zip(coeff[i], y))
                p.append((density(2*short)+2*density(2*short+1))/3)
            assert sum(p) == len(p)
            haar = {}
            for u in product([0, 1], repeat=len(lengths)):
                w = sum(l*t for l, t in zip(lengths, u))
                c = sum(v*(-1)**(weight((i & int(''.join(map(str, u)), 2))))
                        for i, v in enumerate(p))/len(p)
                haar[w] = haar.get(w, 0)+c*c
            assert sum(haar.values()) == sum(x*x for x in p)/len(p)
            for r in range(sum(lengths)+1):
                total = sum(v for w, v in haar.items() if w >= r)
                assert total*2**r <= prod(1+Q(1, 2**l) for l in lengths)
                cases += 1
    return cases


if __name__ == "__main__":
    print(json.dumps(dict(geometry=private_geometry(), rectangles=rectangle_geometry(),
                          projections=projections(), mixture_tails=mixtures()),
                     sort_keys=True, indent=2))
