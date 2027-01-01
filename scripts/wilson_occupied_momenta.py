"""Finite checks of the estimates in WILSON_OCCUPIED_MOMENTA."""

from pathlib import Path
from random import Random
from fractions import Fraction as Q
from itertools import product
import json
import argparse

if not __debug__:
    raise RuntimeError("Enable assertions")
OUT = Path(__file__).resolve().parents[1] / "data/wilson_occupied_momenta.json"


def estimate(n, r):
    # j, exact momentum index and a positive signed-energy weight z^l.
    levels = [Q(1)] + [Q(r.randrange(1, 13), 12) for _ in range(n - 1)]
    q = [r.randrange(-12, 12) for _ in levels]
    a = [[(r.randrange(-5, 6), r.randrange(-5, 6)) for i in levels] for j in levels]
    b = [[(x + r.randrange(-1, 2), y + r.randrange(-1, 2)) for x, y in row] for row in a]

    def sq(pair):
        x, y = pair
        return x * x + y * y

    ntest = 0
    for l in (0, 1, 3, 8):
        for exact in (False, True):
            cap_a = cap_b = norm = error = mass = Q(0)
            for j, h in enumerate(levels):
                diff = {}
                for i, g in enumerate(levels):
                    k = (q[i] - q[j] + 12) % 24 - 12
                    alias = (k + 3) % 6 - 3
                    if exact and k != alias:
                        continue
                    weight = h ** (24 - 2 * 3 - l) * g**l
                    a0, b0 = a[j][i], b[j][i]
                    x, y = sq(a0), sq(b0)
                    norm += weight * sq((a0[0] - b0[0], a0[1] - b0[1]))
                    cap_a += weight * x
                    cap_b += weight * y
                    diff[alias] = diff.get(alias, 0) + weight * (x - y)
                    mass += weight * abs(x - y)
                error += sum(map(abs, diff.values()))
            assert error <= mass
            # (mass^2-norm*(a+b))_+ <= 2*norm*sqrt(a*b)
            assert max(0, mass**2 - norm * (cap_a + cap_b)) ** 2 <= 4 * norm**2 * cap_a * cap_b
            ntest += 1
    return ntest


def hole_check(r):
    n = 0
    for size in (4, 7, 32, 71):
        # Random sets that depend on column and mesh. Missing mass makes
        # a lower bound for L1 errors of nonnegative profiles.
        for m in range(5):
            masks = [r.randrange(2 ** (m + 1)) for _ in range(size)]
            count = sum(bin(mask).count("1") <= m for mask in masks)
            assert count <= sum(sum(not (mask & (1 << i)) for mask in masks) for i in range(m + 1))
            for i in range(m + 1):
                w = [r.randrange(1, 25) for _ in range(size)]
                a = [[r.randrange(0, 9) for _ in range(size)] for _ in range(3)]
                b = [
                    [r.randrange(0, 9) if mask & (1 << i) else 0 for mask in masks] for _ in range(3)
                ]
                error = sum(w[j] * abs(x[j] - y[j]) for x, y in zip(a, b) for j in range(size))
                for eta in range(1, 25):
                    missing = sum(
                        w[j]
                        for j, mask in enumerate(masks)
                        if not mask & (1 << i) and sum(x[j] for x in a) >= eta
                    )
                    assert error >= eta * missing
                    n += 1
    return n


def main():
    r = Random(2612265)
    count = sum(estimate(n, r) for n in range(2, 10) for rep in range(4))
    holes = hole_check(r)
    tails = 0
    for z, b, k in product((Q(2), Q(13, 6), Q(39), Q(91, 2)), range(9), range(12)):
        assert 2**k * z**b <= z ** (b + k)
        tails += 1
    beta, v = Q(3, 2), Q(2)
    return {
        "weighted_folded_and_unfolded_comparisons": count,
        "missing_cell_inequalities": holes,
        "negative_energy_tail_bounds": tails,
        "annulus_gap_squared": str(v**2 - beta**2),
        "bounded_multiplicity_gap_squared": str((v**2 - beta**2) / 4),
    }


if __name__ == "__main__":
    par = argparse.ArgumentParser()
    par.add_argument("--write", action="store_true")
    opts = par.parse_args()
    data = json.dumps(main(), indent=2, sort_keys=True) + "\n"
    if opts.write:
        OUT.write_text(data)
    assert OUT.read_text() == data
    print(data, end="")
