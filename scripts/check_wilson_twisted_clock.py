"""Exact finite checks for WILSON_TWISTED_CLOCK.md.

These checks cover the discrete bookkeeping, not the analytic estimates.
"""
from collections import Counter
from fractions import Fraction as F
from itertools import product
import json


# Signed quaternion units. The four positive labels are 1, i, j, k.
TABLE = [[1, 2, 3, 4], [2, -1, 4, -3], [3, -4, -1, 2], [4, 3, -2, -1]]
UNITS = tuple(range(1, 5)) + tuple(range(-4, 0))


def mul(a, b):
    return (1 if a*b > 0 else -1)*TABLE[abs(a)-1][abs(b)-1]


def sign(a, b):
    return 1 if mul(a, b) == mul(b, a) else -1


def chi(x, y):
    return (-1)**bin(x & y).count("1")


def classify():
    counts = Counter()
    representatives = Counter()
    for h in product(UNITS, repeat=4):
        if any(sign(h[i], h[j]) < 0 for i in range(3) for j in range(i)):
            continue
        eta = sum(1 << i for i in range(3) if sign(h[i], h[3]) < 0)
        if not eta:
            continue
        counts[eta] += 1
        signs = {tuple(sign(k, u) for u in h) for k in (2, 3, 4)}
        assert len(signs) == 3 and (1, 1, 1, 1) not in signs
        a = next(i for i in range(3) if eta & (1 << i))
        if h[a] == 2 and h[3] == 3:
            representatives[eta] += 1
    assert [counts[i] for i in range(1, 8)] == [96]*7
    assert [representatives[i] for i in range(1, 8)] == [4]*7
    return dict(discrete_solutions=sum(counts.values()), fixed_pair_reps=sum(representatives.values()))


def path(x):
    return [axis for axis, steps in enumerate(x) for _ in range(steps)]


def verify_swaps(L):
    periods = (L, L, L, L//2)
    checks = Counter()
    for x in product(*(range(n) for n in periods)):
        for i in range(4):
            y = list(x)
            y[i] = (x[i]+1) % periods[i]
            wrap = y[i] == 0
            word = path(x)+[i]
            count = 0

            def exchange(j):
                a, b = word[j:j+2]
                assert a != b
                # A signed face requires simultaneous wrapping in two axes.
                prefix = word[:j]
                assert any(prefix.count(k) % periods[k] != periods[k]-1 for k in (a, b))
                word[j], word[j+1] = b, a

            p = len(word)-1
            while p and word[p-1] > i:
                exchange(p-1)
                count += 1
                p -= 1
            if wrap:
                length = sum(x[:i])
                for u in range(periods[i]):
                    for j in range(length+u-1, u-1, -1):
                        exchange(j)
                        count += 1
            assert word == ([i]*periods[i] if wrap else []) + path(y)
            assert count <= (4*L*L if wrap else 3*L)
            checks["links"] += 1
            checks["wraps"] += int(wrap)
            checks["swaps"] += count
    assert checks["links"] == 2*L**4 and checks["wraps"] == 5*L**3//2
    return dict(L=L, **checks)


def sectors():
    assert F(94805, 100000)**2 < 2*F(9494, 10000)-1
    assert ((1+7*F(98, 100))/8)**2 * F(984, 1000) == F(94986135, 10**8)
    assert F(94986135, 10**8) > F(9494, 10000)
    for a, b in product(range(8), repeat=2):
        assert sum(chi(a, i)*chi(b, i) for i in range(8)) == 8*int(a == b)
    tested = 0
    for weights in product(range(3), repeat=8):
        if not sum(weights):
            continue
        w = [sum(chi(i, j)*weights[j] for j in range(8)) for i in range(8)]
        q = sum(a*a for a in weights)
        assert 8*q == sum(a*a for a in w)
        assert all(2*q <= w[0]**2 + a*a for a in w)
        tested += 1
    return tested


def main():
    if not __debug__:
        raise RuntimeError("Use Python with assertions enabled.")
    print(json.dumps(dict(scope="Finite algebra only. No Wilson trace estimated.",
                          holonomies=classify(), path_tests=[verify_swaps(n) for n in (4, 8, 12)],
                          weight_vectors=sectors()), indent=2))


if __name__ == "__main__":
    main()
