"""Finite controls for WILSON_NEUTRAL_PURITY.md.

The small sign model tests indexing and factors. Its weights are not SU(2)
numerical inputs. The sequential compactness proof is analytic.
"""

import argparse
from fractions import Fraction as F
from itertools import combinations, permutations, product
from math import prod
from pathlib import Path
import json
from flint import arb as A, ctx

if not __debug__:
    raise RuntimeError("Assertions must be enabled.")

ROOT = Path(__file__).resolve().parents[1]
OUT = ROOT / "data/wilson_neutral_purity.json"
AXES = range(4)
PAIRS = list(combinations(AXES, 2))
MASKS = range(64)


def unit(x, y):
    return 1 << PAIRS.index(tuple(sorted((x, y))))


def permuted(omega, perm):
    return sum(unit(perm[i], perm[j]) for p, (i, j) in enumerate(PAIRS) if (omega >> p) & 1)


def timebits(x):
    return sum(unit(x, j) for j in AXES if j != x)


def parity(x):
    return bin(x).count("1") % 2


def basis(rows):
    pivots = {}
    for r in rows:
        while r:
            j = r.bit_length()
            if j not in pivots:
                pivots[j] = r
                break
            r ^= pivots[j]
    return list(pivots.values())


def sign_model(lengths):
    # Exact Z2 gauge integral with costs 2 for a satisfied face and 1 otherwise.
    # Build plaquette coboundaries and count each distinct one once.
    sites = list(product(*(range(n) for n in lengths)))

    def step(x, i):
        return tuple((u + (j == i)) % lengths[j] for j, u in enumerate(x))

    moves = {(x, i): 0 for x in sites for i in AXES}
    stacks = [0] * 6
    for l, x in enumerate(sites):
        for p, (i, j) in enumerate(PAIRS):
            bit = 1 << (6 * l + p)
            for e in ((x, i), (step(x, i), j), (step(x, j), i), (x, j)):
                moves[e] ^= bit
            if x[i] == 0 and x[j] == 0:
                stacks[p] ^= bit
    rows = basis(moves.values())
    assert len(rows) == 3 * len(sites) - 3
    assert len(basis(rows + stacks)) == len(rows) + 6
    words = [0]
    for z in rows:
        words += [v ^ z for v in words]
    index = [2 ** (6 * len(sites) - j) for j in range(1 + 6 * len(sites))]
    zs = []
    for omega in MASKS:
        d = 0
        for j, t in enumerate(stacks):
            if omega >> j & 1:
                d ^= t
        zs.append(sum(index[bin(v ^ d).count("1")] for v in words))
    return zs, len(words)


def sheets(lengths, p=F(1, 2)):
    # Product of independent 2D Z2 sheets with all possible plane orientations.
    # A background sign is repeated over the entire stack of corresponding sheets.
    return [
        prod(
            (1 + (-1) ** ((m >> j) & 1) * p ** (lengths[x] * lengths[y]))
            ** (prod(lengths) // (lengths[x] * lengths[y]))
            for j, (x, y) in enumerate(PAIRS)
        )
        for m in MASKS
    ]


def check(z):
    n = 0
    d = 0
    assert len(z) == 64 and min(z) > 0
    for x in AXES:
        a = timebits(x)
        neutral = sum(z[w] for w in MASKS if w & a == w) / F(8)
        assert z[0] / F(8) <= neutral <= z[0]
        magnetic = [m for m in MASKS if not m & a]
        electric = [h for h in MASKS if h & a == h]
        s = {
            (m, e): sum((-1) ** parity(h & e) * z[m | h] for h in electric) / F(8)
            for m, e in product(magnetic, electric)
        }
        assert min(s.values()) >= 0
        assert sum(s[m, 0] for m in magnetic) == sum(z) / F(8)
        assert s[0, 0] == neutral
        for omega in MASKS:
            assert z[omega] <= z[omega & ~a]
            n += 1
        for y in AXES:
            if x == y:
                continue
            b = timebits(y)
            # Read Z^y in time x.
            rhs = sum(
                s[m, e] for m, e in product(magnetic, electric) if not m & ~b and not e & b
            ) / F(4)
            assert rhs == sum(z[w] for w in MASKS if w & b == w) / F(8)
            assert sum(s[0, e] for e in electric if e & b) == (z[0] - z[unit(x, y)]) / F(2)
            c = unit(*(set(AXES) - {x, y}))
            assert sum(s[m, 0] for m in magnetic if m & c) == sum(z[w] for w in MASKS if w & c) / F(8)
            swap = list(AXES)
            swap[x], swap[y] = y, x
            assert permuted(c, swap) == c and permuted(unit(x, y), swap) == unit(x, y)
            d += 1
    return n, d


def resolve():
    # The weights of characters 1 and 2 are integer in the limiting proof.
    # Leave the weight of character 3 variable on [0,1] and intersect affine
    # inequalities exactly. A one-point test on that weight would not suffice.
    cases = []
    for a, b in product(range(2), repeat=2):

        def fourier(t, w):
            return sum((1, a, b, t)[bin(e).count("1")] * (-1) ** parity(e & w) for e in range(8))

        def slack(t):
            r = [fourier(t, w) for w in (1, 3, 7)]
            return r + [r[0] - r[1], r[0] - r[2]]

        lo, hi = F(0), F(1)
        for p, q in zip(slack(0), slack(1)):
            if q > p:
                lo = max(lo, F(-p, q - p))
            elif q < p:
                hi = min(hi, F(-p, q - p))
            elif p < 0:
                hi = F(-1)
        if lo <= hi:
            assert lo == hi
            cases.append([a, b, int(lo)])
    assert cases == [[0, 0, 0], [1, 1, 1]]
    return cases


def constants():
    # s>=1000, ceil(3s/2) <= (3001/2000)s
    r = F(3001, 2000)
    assert 2 * r / (2 - r) < 7 and 12 - F(301, 100) > 5 * r
    H = 2 * 7**3 * (A(128) / 10**20).sqrt()
    assert H < (-A(12)).exp()
    assert A(2).log() < 1 and A(1).exp() > 2 and (A(1) / 2).exp() < 2
    assert 3 * (2 - F(11, 10)) / 8 + 1 == F(107, 80)
    return dict(
        amplified_cost_upper_1e12=int((H * 10**12).upper().ceil().unique_fmpz()),
        rate_numerator=5,
        spatial_factor=7,
        clock_ceiling=str(r),
    )


def main(bits):
    ctx.prec = bits
    small = [1, 2, 3, 1]
    z, rank = sign_model(small)
    # Cross-check rotation in a separately generated twisted model.
    perm = (2, 0, 3, 1)
    shape = [small[perm.index(i)] for i in AXES]
    w, _ = sign_model(shape)
    assert all(z[t] == w[permuted(t, perm)] for t in MASKS)
    counts = [check(z), check(w)]
    q = [2, 3, 4, 5]
    z = sheets(q)
    counts.append(check(z))
    for p in permutations(AXES):
        rotated = sheets([q[p.index(i)] for i in AXES])
        assert all(z[t] == rotated[permuted(t, p)] for t in MASKS)
    return dict(
        limiting_cases=resolve(),
        shape=small,
        coboundaries=rank,
        gauge_controls=2 * 64 * rank,
        rotation_checks=25 * 64,
        twist_erasures=sum(n for n, c in counts),
        sector_triples=sum(c for n, c in counts),
        bounds=constants(),
    )


if __name__ == "__main__":
    s = argparse.ArgumentParser(description=__doc__)
    s.add_argument("--bits", type=int, choices=(160, 256), default=160)
    s.add_argument("--write", action="store_true")
    args = s.parse_args()
    record = json.dumps(main(args.bits), sort_keys=True, indent=2, allow_nan=False) + "\n"
    if args.write:
        OUT.write_text(record)
    print(record, end="")
