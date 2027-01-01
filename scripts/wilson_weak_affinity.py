"""Exact finite checks for WILSON_WEAK_AFFINITY.md."""

import argparse
import itertools as it
import json
from collections import defaultdict
from fractions import Fraction as Q
from pathlib import Path

if not __debug__:
    raise RuntimeError("Assertions required")


def path_integral():
    # 8 signed coordinate axes give the exact S^3 integrals through degree two.
    basis = [tuple((j == i) * s for j in range(4)) for i in range(4) for s in (-1, 1)]

    def dot(x, y):
        return sum(a * b for a, b in zip(x, y))

    n = 0
    for a, b, c, d in it.product(basis, repeat=4):
        n += dot(a, b) * dot(b, c) * dot(c, d) * dot(d, a)
    value = Q(n, len(basis) ** 4)
    assert value == Q(1, 64)
    return str(value)


def characters():
    # tensoring by the spin-1/2 normalized character at each degree
    p = {0: Q(1)}
    checks = 0
    for k in range(45):
        assert sum(p.values()) == 1
        fourier = defaultdict(Q)
        for n, w in p.items():
            assert n <= k and w > 0
            a = sum((n - 2 * j) ** 2 for j in range(n + 1))
            assert 3 * a == n * (n + 1) * (n + 2)
            for j in range(n + 1):
                fourier[n - 2 * j] += w / (n + 1)
        # independently compare the ordinary binomial coefficients
        b = Q(1, 2**k)
        for i in range(k + 1):
            assert fourier[k - 2 * i] == b
            b = b * (k - i) / (i + 1)
            checks += 1
        nxt = defaultdict(Q)
        for n, w in p.items():
            nxt[n + 1] += w * (n + 2) / (2 * (n + 1))
            if n:
                nxt[n - 1] += w * n / (2 * (n + 1))
        p = nxt
    return checks


def mixed():
    n = 0
    for m in range(2, 26):
        for v in range(1, 7):
            w = [Q((k + 1) ** v, 13**k) for k in range(m)]
            p = [x / sum(w) for x in w]
            # Use derivatives from the Fourier representation.
            lam = [Q(sum((k - 2 * j) ** 2 for j in range(k + 1)), k + 1) for k in range(m)]
            f20 = -sum(a * b for a, b in zip(p, lam))
            f22 = sum(a * b * b for a, b in zip(p, lam))
            curv = f22 - f20**2
            assert curv >= p[0] * p[1]
            assert curv == sum(
                p[i] * p[j] * (lam[i] - lam[j]) ** 2 for i, j in it.combinations(range(m), 2)
            )
            assert -f20 >= p[1]
            n += 1
    return n


def exterior():
    count = 0
    for j in range(1, 301):
        r = Q(j, 300)
        for k in range(101):
            beta = Q(k, 100) * r / (1 + r)
            assert (1 - beta) * r**2 + beta <= r
            count += 1
    return count


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--check", action="store_true")
    args = ap.parse_args()
    obj = {
        "path": path_integral(),
        "character_coefficients": characters(),
        "mixed_derivatives": mixed(),
        "exterior_combinations": exterior(),
    }
    record = json.dumps(obj, indent=2, sort_keys=True) + "\n"
    path = Path(__file__).resolve().parents[1] / "data" / "wilson_weak_affinity.json"
    if args.check:
        assert path.read_text() == record
        print("Verified", path.name)
    else:
        print(record, end="")


if __name__ == "__main__":
    main()
