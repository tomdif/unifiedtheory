"""Exact physical-space check from the 79 directed paths and gauge shift."""

from collections import defaultdict
from fractions import Fraction as F
from itertools import combinations, product
from pathlib import Path
import argparse
import json
from wilson_isotropic_aliases import paths

if not __debug__:
    raise RuntimeError("Enable assertions")
OUT = Path(__file__).resolve().parents[1] / "data/wilson_current_subdivision.json"
A = range(4)
O = (0,) * 4
subsets = list(map(frozenset, (s for n in range(5) for s in combinations(A, n))))


def mv(x, j, b):
    a = list(x)
    a[j] += b
    return tuple(a)


def mult_x(c, j):
    a = defaultdict(F)
    for k, v in c.items():
        a[k] += v / 2
        a[mv(k, j, -1)] -= v / 4
        a[mv(k, j, 1)] -= v / 4
    return a


def poly(j):
    c = defaultdict(F)
    c[O] = F(1)
    ids = [r for r in A if r != j]
    for a in ids:
        for p, w in mult_x({O: F(1)}, a).items():
            c[p] -= w / 2
    for a, b in combinations(ids, 2):
        for p, w in mult_x(mult_x({O: F(1)}, a), b).items():
            c[p] += w / 3
    return c


def current(i):
    c = defaultdict(F)
    pp = list(paths(i))
    assert len(pp) == 79
    for w, p in pp:
        x = O
        for j, u in p:
            if u < 0:
                x = mv(x, j, -1)
            c[x, j] += 8 * w * u
            if u > 0:
                x = mv(x, j, 1)
        assert x == mv(O, i, 2)
    for j in A:
        for x, u in poly(j).items():
            for o, sign in [(2, 1), (0, -1)]:
                y = mv(x, i, o)
                c[y, j] += 2 * u * sign
                c[mv(y, j, -1), j] -= 2 * u * sign
    return {k: v for k, v in c.items() if v}


def md(S, d):
    a = sum(d)
    mu = a / 4
    z = [v - mu for v in d]
    h = sum(z[i] for i in S)
    r = len(S)

    def row(j):
        if j in S:
            return (0, 7 * z[j] / 3, 2 * h / 3, h / 3, 0)[r]
        return (-4 * z[j] / 3, z[j] / 3 - 2 * h / 3, 2 * z[j] / 3 - h / 3, z[j], 0)[r]

    return [row(j) + mu * (r % 2) for j in A]


def matrix(S):
    return [md(S, [F(int(i == j)) for j in A]) for i in A]  # columns


def check(i):
    t = current(i)
    lhs = defaultdict(F)
    for (x, j), v in t.items():
        lhs[x, j] += v
        lhs[mv(x, j, 1), j] -= v
    rhs = defaultdict(F)
    for x, w in [(O, F(1)), (mv(O, i, 1), -F(1))]:
        for S in subsets:
            v = matrix(S)[i]
            for offset in product(*[(-1, 1) if a in S else (0,) for a in A]):
                y = tuple(2 * u + t for u, t in zip(x, offset))
                for j in A:
                    rhs[y, j] += w * v[j] / (2 ** len(S))
    keys = set(lhs) | set(rhs)
    for k in keys:
        assert lhs[k] == rhs[k], (i, k, lhs[k], rhs[k])
    return len(t), len(keys)


def gram():
    bysize = []
    for r, m in enumerate([16, 68, 40, 12, 0]):
        a = [[F(0) for _ in A] for _ in A]
        for S in subsets:
            if len(S) != r:
                continue
            b = matrix(S)
            for i, j, k in product(A, repeat=3):
                a[i][j] += b[i][k] * b[j][k]
        for i, j in product(A, repeat=2):
            assert a[i][j] == F(m, 9) * (int(i == j) - F(1, 4)) + (1 if r % 2 else 0)
        bysize.append(m)
    return F(sum(bysize), 9 * 16)


def dual(v):
    # l-infinity norm on zero-sum data, dual distance from constants.
    t = sorted(v)[1]
    return sum(abs(x - t) for x in v)


def adjacent():
    entries = []
    for j in A:
        for S in subsets:
            if j in S:
                continue
            x, y = matrix(S), matrix(S | {j})
            a = [x[i][j] / 2 + y[i][j] / 4 for i in A]
            b = [y[i][j] / 4 for i in A]
            bound = dual(a) + dual(b)
            assert bound == [F(2, 3), F(5, 6), F(2, 3), F(1, 2)][len(S)]
            entries.append(bound)
    return len(entries), max(entries)


def main():
    tests = [check(i) for i in A]
    g = gram()
    k, h = adjacent()
    assert g == F(17, 18)
    return {
        "impulse_entries": [v for v, n in tests],
        "difference_comparisons": sum(n for v, n in tests),
        "parity_matrices": 16,
        "square_mean_factor": str(g),
        "adjacent_pair_classes": k,
        "largest_neighbor_average": str(h),
        "exceptional_two_step_factor": str(7 * h / 3),
    }


if __name__ == "__main__":
    par = argparse.ArgumentParser()
    par.add_argument("--write", action="store_true")
    args = par.parse_args()
    data = json.dumps(main(), indent=2, sort_keys=True) + "\n"
    if args.write:
        OUT.write_text(data)
    assert OUT.read_text() == data
    print(data, end="")
