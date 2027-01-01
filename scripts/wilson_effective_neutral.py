"""Exact arithmetic for WILSON_EFFECTIVE_NEUTRAL.md.

The grids at the theorem's numerical threshold are handled symbolically.
The explicit grids below are small controls. This does not estimate a
neutral Wilson partition function or verify the analytic continuation.
"""

import argparse
from fractions import Fraction as Q
import itertools as it
import json
from math import prod, factorial
from pathlib import Path

if not __debug__:
    raise RuntimeError("Assertions required")


def threshold(n):
    # The inequalities on log D propagate since D(n+1)/D(n) <= 13/3.
    assert n >= 12
    m = 2**n
    k = 512 * n * m
    t = 4 * m
    d = k * t
    j = d // 16
    assert 8 * d * d <= 2 ** (8 * n)
    assert (4 * Q(n + 1, n)) ** 2 <= 2**8
    assert 8 * n <= k // 8 and 2 * j <= t * k
    assert 16 * t <= d // 2
    assert 1 + k // 64 <= d // 2
    assert 2 + 8 * n * m + 7 * d // 32 + 8 * t - 7 * d // 8 <= -9 * d // 16
    assert 1 - 9 * d // 16 <= -d // 2
    assert -d // 2 + 6 * j == -d // 8
    assert j // (2 * t) == k // 32
    assert max(-d // 8, 12 - k // 64, -d) + 2 <= -k // 128
    assert m + 1 <= 2**m and k // 128 >= 48 * m
    assert max(m - k // 128, 12 - 184 * (m // 4096)) + 1 <= -5 * m // 128
    assert 4 - 2 * k <= -5 * m // 256
    assert 11 - 5 * m // 256 <= -69
    assert Q(m, 640) * Q(1501, 1000) <= Q(m, 300) - Q(301, 100)
    return {
        "n": n,
        "m": m,
        "K": k,
        "clock_nodes": j,
        "polynomial_degree": d,
        "pair_exponent": 5 * m // 128,
        "cube_exponent": 5 * m // 256 - 11,
        "gap_times_s": str(Q(m, 640)),
    }


def constants():
    assert (Q(31, 32) ** 4096) * (2**184) < 1
    # exp(1) < 11/4 by a geometric tail after index four
    assert sum(Q(1, factorial(i)) for i in range(5)) + Q(1, 120) * Q(6, 5) < Q(11, 4)
    assert 16 * Q(11, 4) * Q(4, 3) < 64
    assert Q(751, 1000) ** 14 < Q(1, 50)
    assert Q(1, 12) - Q(3, 50) * Q(9, 8) >= Q(1, 64)
    assert Q(3, 50) * 9 <= 1
    assert 32 * 64 <= 46**2 and 46 + 9 <= 64 and 29 * 64 <= 2**11
    assert Q(1, 2**69) < Q(1, 10**20)
    assert Q(4096, 300) < 14
    assert Q(2 * 7**3, 2**31) * Q(11, 4) ** 14 < 1
    assert Q(11, 4) ** 14 < 2**40
    return {
        "first_threshold": threshold(12),
        "extra_exponents_checked": [threshold(n)["K"] for n in range(13, 25)],
    }


def interpolation():
    # Exact half-plane cardinal interpolation on rounded grids.
    count = 0
    for t, j, L in [(3, 7, 19), (5, 10, 271), (7, 32, 256), (20, 64, 555)]:
        nodes = [Q((Q(t * i, j) + t) * L // 1, L) for i in range(j)]
        denom = []
        for i, x in enumerate(nodes):
            h = Q(1)
            for k, y in enumerate(nodes):
                if i == k:
                    continue
                b = (x - y) / (x + y - 1)
                assert abs(x - y) >= Q(abs(i - k) * t, 2 * j)
                assert Q(abs(i - k), 8 * j) <= abs(b) < 1
                h *= b
                count += 1
            denom.append(h)
        assert (
            sum(1 / abs(h) for h in denom) <= Q((16 * j) ** (j - 1), factorial(j - 1)) <= 2 ** (6 * j)
        )
        assert prod((x - 1) / x for x in nodes) <= (1 - Q(1, 2 * t)) ** j
        if j < 12:
            # Check cardinality at every node, including the signs.
            for i, y in enumerate(nodes):
                for x in nodes:
                    assert prod((x - z) / (x + z - 1) for z in nodes if z != y) / denom[i] == int(
                        x == y
                    )
    return count


def pair_control():
    # A(q,r) = (1 + 2^(-8qr))^3.  Four copies per term on the other axis.
    count = 0
    for q, r8 in it.product(range(1, 12), range(8, 20)):
        c = [Q(1, 2 ** (r8 * k)) for k in [0, 1, 1, 1, 2, 2, 2, 3]]
        h = sum((x * y) ** q for x, y in it.combinations(c, 2))
        H = sum(x * y for x, y in it.combinations(c, 2))
        a = (1 + Q(1, 2 ** (q * r8))) ** 3
        b = (1 + Q(1, 2 ** (2 * q * r8))) ** 3
        assert h == (a**2 - b) / 2 and 0 <= h <= H**q
        count += 1
    return count


def tail_controls():
    count = 0
    den = 16

    def parts(num, bound):
        if num == 0:
            yield ()
        for x in range(1, min(bound, num) + 1):
            for p in parts(num - x, x):
                yield (x,) + p

    # All unordered partitions of the remaining three units on this mesh.
    # Keep denominators as powers of 16, avoiding large fractional sums.
    scale = den**16
    for p in parts(3 * den, den):
        ys = [scale] + [x**16 for x in p] + [0] * 4
        d = 4 * scale - sum(ys[:4])
        assert 50 * sum(ys[4:]) * scale <= d * d
        assert 64 * sum(y * y for y in ys) - 16 * sum(ys) ** 2 >= d * d
        count += 1
    for a in [10, 100, 10000, 10**10]:
        b = [Q(1)] + [1 - Q(1, a)] * 3 + [Q(3, 16 * a)] * 16
        d = 4 - sum(x**16 for x in b[:4])
        assert sum(x**32 for x in b) - sum(x**16 for x in b) ** 2 / 4 >= d * d / 64
    return {"partitions": count, "near_ties": 4}


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--check", action="store_true")
    args = ap.parse_args()
    result = {
        "constants": constants(),
        "factor_pairs": interpolation(),
        "pair_tests": pair_control(),
        "four_and_tail": tail_controls(),
    }
    record = json.dumps(result, sort_keys=True, indent=2) + "\n"
    path = Path(__file__).resolve().parents[1] / "data" / "wilson_effective_neutral.json"
    if args.check:
        assert path.read_text() == record
        print("Verified", path.name)
    else:
        print(record, end="")


if __name__ == "__main__":
    main()
