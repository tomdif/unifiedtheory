"""Exact finite controls for WILSON_EXCHANGE_CLOCKS.md."""

from argparse import ArgumentParser
from fractions import Fraction as F
from hashlib import sha256
from itertools import permutations, product
import json
from pathlib import Path

if not __debug__:
    raise RuntimeError("Run with assertions enabled")

OUT = Path(__file__).resolve().parents[1] / "data" / "wilson_exchange_clocks.json"


def determinant(seq):
    ans = 0
    for row in permutations(range(3)):
        inversions = sum(row[i] > row[j] for i in range(3) for j in range(i + 1, 3))
        ans += (-1) ** inversions * seq[row[0]] * seq[1 + row[1]] * seq[2 + row[2]]
    return ans


def moment_controls():
    count = distinct = 0
    for a, b, x, y in product(
        [F(1, 3), F(1, 2), F(3, 4), F(1)],
        [F(i, 5) for i in range(11)],
        [F(i, 8) for i in range(8, 17)],
        [F(i, 8) for i in range(17)],
    ):
        if y > x:
            continue
        r = [a * x**i + b * y**i for i in range(5)]
        assert determinant(r) == 0
        d = determinant([t * t for t in r])
        assert d == 2 * a**3 * b**3 * x * x * y * y * (x + y) ** 2 * (x - y) ** 6
        if y < 1:
            assert (b * y * (1 - y)) ** 6 <= 108 * d
            assert r[1] - r[4] <= 3 * b * y * (1 - y)
        else:
            assert r[1] <= r[4]
        count += 1
        distinct += int(d > 0)
    return dict(trials=count, positive=distinct)


def exchange_controls():
    # S interchanges a pair. Positive, symmetric matrices commute with S.
    # The two spectral projections can be computed before or after a power.
    count = 0
    for a, b, x, y, k in product(range(6), range(6), range(1, 7), range(7), range(1, 8)):
        if b > a:
            continue
        u, v = x, y
        for _ in range(k):
            u, v = a * u + b * v, b * u + a * v
        assert x * u + y * v >= x * v + y * u >= 0
        twice_even = (x + y) ** 2 * (a + b) ** k
        twice_odd = (x - y) ** 2 * (a - b) ** k
        assert twice_even - twice_odd == 2 * (x * v + y * u)
        assert twice_even + twice_odd == 2 * (x * u + y * v)
        count += 1
    return count


def schedule(q, p):
    # Work only with binary logarithms of the lengths, also for gigantic examples.
    assert q & (q - 1) == 0 and p <= q**4
    n0 = 40 * (q.bit_length() - 1)
    n = n0
    target = 2**24 * p * (1 + (q - 1).bit_length())
    steps = 0
    while n < target:
        m = 8 * ((3 * n + 15) // 16)
        assert 3 * n <= 2 * m < 3 * n + 16
        n = m
        steps += 1
    # log 2 is between 1/2 and 1. The later clock loses 2^18 P at most.
    assert 24 * p * (2**18 + 2 + n0) < n
    # 2^10 B^(-2/15)<1/4 at the last step.
    assert 2 * n > 15 * 12
    return dict(Q=q, P=p, first_exponent=n0, log2_B=n, steps=steps)


def run():
    assert F(1, 80) - F(1, 2**15) > F(1, 200)
    assert 6 * 3 * 4**2 * 8 < 3000
    return dict(
        sha256=sha256(Path(__file__).read_bytes()).hexdigest(),
        hankel=moment_controls(),
        paired_endpoint_examples=exchange_controls(),
        schedules=[schedule(2**n, 2**m) for n in [8, 24, 64] for m in [0, n, 3 * n, 4 * n]],
    )


if __name__ == "__main__":
    parser = ArgumentParser()
    parser.add_argument("--write", action="store_true")
    text = json.dumps(run(), indent=2, sort_keys=True) + "\n"
    if parser.parse_args().write:
        OUT.write_text(text)
    print(text, end="")
