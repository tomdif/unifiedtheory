#!/usr/bin/env python3
"""Check the slab geometry and the plane-transfer twist identities."""

from fractions import Fraction
from itertools import product
from math import acos, cos, isclose, pi, sin, sqrt
from random import Random


def quaternion_product(q, r):
    a, b, c, d = q
    e, f, g, h = r
    return (a*e-b*f-c*g-d*h, a*f+b*e+c*h-d*g,
            a*g-b*h+c*e+d*f, a*h+b*g-c*f+d*e)


def inverse(q):
    return (q[0], -q[1], -q[2], -q[3])


def check_strip_and_walls():
    rng = Random(1976)
    for n in range(2, 19):
        for _ in range(50):
            angles = [rng.uniform(0, pi) for _ in range(n)]
            d = min(pi, sum(angles)) * rng.random()
            assert sum(1-cos(a) for a in angles) >= n*(1-cos(d/n))-1e-12
        # Noncommuting temporal connectors conjugate each next winding word.
        spins = []
        for _ in range(3*n):
            raw = [rng.gauss(0, 1) for _ in range(4)]
            norm = sqrt(sum(a*a for a in raw))
            spins.append(tuple(a/norm for a in raw))
        lower, upper, vertical = spins[:n], spins[n:2*n], spins[2*n:]
        lower_word = upper_word = (1, 0, 0, 0)
        price = 0
        for i in range(n):
            lower_word = quaternion_product(lower_word, lower[i])
            upper_word = quaternion_product(upper_word, upper[i])
            face = quaternion_product(lower[i], vertical[(i+1) % n])
            face = quaternion_product(quaternion_product(face, inverse(upper[i])), inverse(vertical[i]))
            price += 1-face[0]
        d = acos(lower_word[0])-acos(upper_word[0])
        assert price >= n*(1-cos(d/n))-1e-12
        u, v = 0.24, 1.59
        qa = (cos(u/n), sin(u/n), 0, 0)
        qb = (cos(v/n), sin(v/n), 0, 0)
        assert isclose(1-quaternion_product(qa,inverse(qb))[0], 1-cos((u-v)/n), abs_tol=1e-14)


def check_private_edges():
    for n in (6, 8, 10):
        def private(x, direction):
            return (sum(min(i, n-i) for i in x[:3])+x[3]) % 16 == 4*direction

        def step(x, direction):
            y = list(x)
            y[direction] = (y[direction]+1) % n if direction < 3 else y[direction]+1
            return tuple(y)

        for root in product(range(n), repeat=4):
            for i in range(4):
                for j in range(i):
                    occurrences = (private(root,i), private(step(root,j),i),
                                   private(root,j), private(step(root,i),j))
                    assert sum(occurrences) <= 1
    for n in (66, 128, 142):
        for start, offset in product(range(n), range(16)):
            for length in (17, 41, 65):
                coords = [(start+t) % n for t in range(length)]
                count = sum((min(x,n-x)+offset) % 16 == 0 for x in coords)
                assert count >= length//16-2


def check_twisted_trace():
    spins = [tuple(s if j==i else 0 for j in range(4)) for i in range(4) for s in (-1,1)]
    planes = list(product(spins, repeat=2))
    indices = {plane:i for i,plane in enumerate(planes)}
    def w(q, r):
        return 2**(1+sum(a*b for a,b in zip(q,r)))
    kernel = [[w(*a)*w(a[0],b[0])*w(a[1],b[1])*w(*b) for b in planes] for a in planes]
    half = [[sum(i*j for i,j in zip(u,v)) for v in kernel] for u in kernel]
    full = [[sum(i*j for i,j in zip(u,v)) for v in half] for u in half]
    z = sum(full[i][i] for i in range(len(planes)))
    for l, r in product(spins, repeat=2):
        def rotate(q):
            return quaternion_product(l, quaternion_product(q,inverse(r)))
        rot = [indices[tuple(rotate(q) for q in p)] for p in planes]
        twist = sum(full[i][j] for i,j in enumerate(rot))
        affinity = sum(row[j]*row[k] for row in half for j,k in enumerate(rot))
        assert 0 < twist == affinity <= z
    for n in (4,6,10,24):
        edge_current = Fraction(1,2*n*n)
        assert n*(n**2)*edge_current**2 == Fraction(1,4*n)


if __name__ == '__main__':
    check_strip_and_walls()
    check_private_edges()
    check_twisted_trace()
    print('Strip costs, four-direction private edges, plane resistance and 64 exact twisted traces passed.')
