"""Checks for the scalar cell variance and susceptibility comparison."""
import json
from math import cos, exp, pi, sin
from itertools import combinations, product
from fractions import Fraction as Q
import numpy as np

if not __debug__:
    raise RuntimeError("Assertions are required.")


def faces():
    n = 5
    def shift(x, i):
        return tuple((v+(j == i)) % n for j, v in enumerate(x))

    def edges(p):
        x, i, j = p
        return {(x, i), (x, j), (shift(x, i), j), (shift(x, j), i)}
    count, per_edge = {}, {}
    for v in product(range(n), repeat=4):
        for i, j in combinations(range(4), 2):
            k, l = sorted(set(range(4))-{i, j})
            for x in [v, shift(v, k), shift(v, l), shift(shift(v, k), l)]:
                p = x, i, j
                count[p] = count.get(p, 0)+1
            p = v, i, j
            for edge in edges(p):
                per_edge.setdefault(edge, set()).add(p)
    assert set(count.values()) == {4} and set(map(len, per_edge.values())) == {6}
    max_size = 0
    for p in count:
        x, i, j = p
        assert per_edge[x, i] & per_edge[shift(x, j), i] == {p}
        around = {u for e in edges(p) for q in per_edge[e] for f in edges(q) for u in per_edge[f]}
        assert p in around and len(around) <= 576
        max_size = max(max_size, len(around))
    return dict(plaquettes=len(count), opposite_pairs=len(count), max_conflict_including_self=max_size)


def quat(x):
    a, b, c, d = x
    return np.array([[a+1j*b, c+1j*d], [-c+1j*d, a-1j*b]])


def tangent():
    rng = np.random.default_rng(67412)
    for _ in range(40):
        frames = [[quat(col) for col in np.linalg.qr(rng.normal(size=(4, 4)))[0].T[1:]]
                  for _ in range(2)]
        # Reversal permutes the tangent planes by an orthogonal map.
        total = sum(((a@b.conj().T)[0, 0].real)**2
                    for a, b in product(*frames))/9
        assert total >= 2/9-1e-11
    assert Q(1, 3)-Q(1, 2)**2 == Q(1, 12)
    assert Q(2, 9)/4**2 == Q(1, 72)
    return 40


def filters():
    cases = 0
    for n in (4, 5, 12, 31, 91):
        for t in [-0.1, 0, 0.0001, 0.05, 0.1, 1, 35]:
            for theta in [0, 0.0001, 0.1, 1, 37]:
                if t <= theta:
                    assert sum(exp(-k*t) for k in range(n-1))*(theta+1/(n-1)) >= 1-1e-12
                    cases += 1
        for j in range(n):
            w = 2*pi*j/n
            for p in [0, 0.2, 0.8, 0.99]:
                weights = [p**r+p**(n-r) for r in range(n)]
                assert sum(cos(w*r)*v for r, v in enumerate(weights)) <= sum(weights)+1e-12
        assert sin(1/n)**4 >= (0.5/n)**4
    return cases


if __name__ == "__main__":
    print(json.dumps(dict(geometry=faces(), quaternion_frames=tangent(),
                          signed_energy_tests=filters()), sort_keys=True, indent=2))
