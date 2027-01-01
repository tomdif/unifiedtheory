"""Exact tests for aligned mixed readings in WILSON_ADJACENT_READINGS."""

from fractions import Fraction as Q
from itertools import product
from math import comb
from pathlib import Path
from random import Random
import argparse
import json

if not __debug__:
    raise RuntimeError("Enable assertions")
OUT = Path(__file__).resolve().parents[1] / "data/wilson_adjacent_readings.json"


def channel(rng, size):
    # A strictly positive reflected joint law of two halves.
    L = [[rng.randrange(1, 7) for i in range(size)] for j in range(4)]
    prob = [[sum(row[i] * row[j] for row in L) for j in range(size)] for i in range(size)]
    z = sum(map(sum, prob))
    # Each side has a conditional two-level path (a,b) and two word values.
    prob = [[Q(p, z) for p in row] for row in prob]
    atom = list(product(range(2), repeat=2))
    cond = []
    f = []
    for x in range(size):
        weights = [rng.randrange(1, 10) for t in atom]
        cond.append([Q(w, sum(weights)) for w in weights])
        coins = [[rng.randrange(-5, 6) for _ in range(2)] for l in (0, 1)]
        f.append([[coins[l][ab[l]] for ab in atom] for l in (0, 1)])

    def avg(x, l):
        return sum(w * u for w, u in zip(cond[x], f[x][l]))

    def mixed(k, l):
        direct = sum(
            prob[x][y] * cond[x][i] * cond[y][j] * f[x][k][i] * f[y][l][j]
            for x, y, i, j in product(range(size), range(size), range(4), range(4))
        )
        sample = sum(prob[x][y] * avg(x, k) * avg(y, l) for x, y in product(range(size), repeat=2))
        assert direct == sample
        return direct

    a, b, c, d = [mixed(k, l) for k, l in product((0, 1), repeat=2)]
    assert b == c and a >= 0 and d >= 0 and a * d >= b * b
    assert 0 <= a + d - b - c <= 2 * max(abs(a - b), abs(d - c))


def arrays():
    # Infinite-grid residues replaced here by fixed finite dyadic arrays.
    seen = set()
    total = 0
    for n in range(1, 17):
        grid = 2 ** (12 + n)
        # Approach the tied residues 0 and 1/2 in two primaries.
        for i in range(n):
            for v in (2 * i + 1, grid // 2 + 2 * i + 1):
                y = Q(v, grid)
                assert y % 1 not in seen and (-y) % 1 not in seen and (2 * y) % 1
                assert min(y, abs(y - Q(1, 2))) < Q(1, n)
                seen.add(y % 1)
                seen.add((-y) % 1)
                total += 1
        for r in (2, 4):
            collisions = sum(len(set(labels)) < r for labels in product(range(n), repeat=r))
            assert collisions <= comb(r, 2) * n ** (r - 1)
    return total


def main():
    rng = Random(2612266)
    for n in range(2, 7):
        for j in range(8):
            channel(rng, n)
    # A symmetric sign has conditional mean zero, but reusing it produces +1.
    signs = (-1, 1)
    separate = sum(x * y for x, y in product(signs, repeat=2)) // 4
    shared = sum(x * x for x in signs) // 2
    assert (separate, shared) == (0, 1)
    return {
        "adjacent_channels": 40,
        "mixed_comparisons": 160,
        "distinct_dyadic_positions": arrays(),
        "repeated_label_counts": 32,
        "independent_and_reused": [separate, shared],
    }


if __name__ == "__main__":
    par = argparse.ArgumentParser()
    par.add_argument("--write", action="store_true")
    args = par.parse_args()
    data = json.dumps(main(), sort_keys=True, indent=2) + "\n"
    if args.write:
        OUT.write_text(data)
    assert OUT.read_text() == data
    print(data, end="")
