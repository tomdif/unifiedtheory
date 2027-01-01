"""Finite tests of the phase, permutation and power-sum controls for WILSON_PARITY_CLOCKS.md."""

from argparse import ArgumentParser
from fractions import Fraction as F
from hashlib import sha256
from itertools import combinations_with_replacement, permutations, product
import json
from pathlib import Path

if not __debug__:
    raise RuntimeError("Run with assertions enabled")

OUT = Path(__file__).resolve().parents[1] / "data" / "wilson_parity_clocks.json"
PERMS = list(permutations(range(3)))
N = 3 * 4**3


def parity(sigma):
    return sum(sigma[i] > sigma[j] for i in range(3) for j in range(i + 1, 3)) % 2


def losses():
    count = 0
    for increments in combinations_with_replacement(range(-15, 1), 4):
        h = [100]
        for v in increments:
            h.append(h[-1] + v)
        a, b, c, d, e = h
        coeff = [[], []]
        for sigma in PERMS:
            val = a + c + e - sum(h[i + sigma[i]] for i in range(3))
            assert val >= 0
            coeff[parity(sigma)].append(val)
        assert min(coeff[0]) == 0
        assert sorted(coeff[1]) == sorted([a + c - 2 * b, c + e - 2 * d, a + e - 2 * c])
        assert min(coeff[1]) == min(a + c - 2 * b, c + e - 2 * d)
        count += 1
    return count


def powers(roots):
    # Direct power sums, followed by integer Newton recurrence through degree 192.
    v = [1] * len(roots)
    p = [0]
    e = [1]
    for k in range(1, N + 1):
        v = [a * b for a, b in zip(v, roots)]
        p.append(sum(v))
        value = sum((-1) ** (i + 1) * p[i] * e[k - i] for i in range(1, k + 1))
        assert value % k == 0
        e.append(value // k)
    return p, e


def eval_at(e, x):
    y = 1
    for i in range(1, len(e)):
        y = x * y + (-1) ** i * e[i]
    return y


def determinants():
    checks = 0
    for s in [1, 2, 3]:
        # Powers of two mean h_i are integers in units log 2.
        # The final example has degenerate slopes and repeated entries.
        levels = [6, 4, 3, 2, 2] if s == 1 else ([6, 4, 3, 3, 3] if s == 2 else [5, 4, 3, 2, 1])
        rows = [[1 << h, 1 << (h - 1), 1 << (h - 1), 1] for h in levels]
        if s == 3:
            rows = [[(1 << h)] * 4 for h in levels]
        D = rows[0][0] * rows[2][0] * rows[4][0]
        lists = [[], []]
        for sigma in PERMS:
            for x, y, z in product(*(rows[i + sigma[i]] for i in range(3))):
                lists[parity(sigma)].append(x * y * z)
        assert max(lists[0]) == D and max(lists[1]) <= D
        assert len(lists[0]) == len(lists[1]) == N
        p0, e0 = powers(lists[0])
        p1, e1 = powers(lists[1])
        assert eval_at(e0, D) == 0
        assert (eval_at(e1, D) == 0) == (max(lists[1]) == D)
        for k in range(1, N + 1):
            a, b, c, d, e = [sum(x**k for x in row) for row in rows]
            assert a * c * e + 2 * b * c * d - b * b * e - a * d * d - c**3 == p0[k] - p1[k]
            checks += 1
        if s == 3:
            assert p0 == p1 and e0 == e1
    return checks


def phases():
    count = 0
    for p in range(-12, 13):
        for i in range(1, 6):
            for j in range(i + 1, 6):
                mult = 2 ** (j - i)
                assert mult * 2**i * p - 2**j * p == 0
                assert (-1) ** mult * (-1) == -1
                assert mult <= 17 - 1
                count += 1
    eta = F(1, 10**8)
    assert F(5, 4) * F(8, 9) ** 2 == F(80, 81)
    assert (F(1, 200)) ** 2 > 8 * eta
    assert F(199, 200) ** 2 > F(99, 100)
    assert 5 * 4 + 20 * 4 * 17**2 * eta < (5 * F(99, 100)) ** 2
    assert 4**2 * F(4, 10**5) * (4 + F(4, 10**5)) < F(1, 100)
    return count


def run():
    return dict(
        sha256=sha256(Path(__file__).read_bytes()).hexdigest(),
        odd_pair_checks=phases(),
        convex_lists=losses(),
        powers_per_list=N,
        hankel_power_expansions=determinants(),
    )


if __name__ == "__main__":
    parser = ArgumentParser()
    parser.add_argument("--write", action="store_true")
    text = json.dumps(run(), indent=2, sort_keys=True) + "\n"
    if parser.parse_args().write:
        OUT.write_text(text)
    print(text, end="")
