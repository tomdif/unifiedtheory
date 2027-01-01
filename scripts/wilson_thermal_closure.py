#!/usr/bin/env python3
"""Finite checks for WILSON_THERMAL_CLOSURE.md. No Wilson simulation."""

import argparse
from collections import defaultdict
from fractions import Fraction
from itertools import product
from math import comb
import json
from pathlib import Path

if not __debug__:
    raise RuntimeError('Run without -O to enable the certificate checks.')

OUTPUT = Path(__file__).resolve().parents[1] / 'data' / 'wilson_thermal_closure.json'


def grid_checks():
    cases = uneven = 0
    for side in range(8, 301):
        for d in range(1, side // 8 + 1):
            m = side // (8 * d)
            front = [2 * d + 4 * d * j for j in range(m)]
            combined = sorted(front + [-x for x in front])
            assert min(front) >= 2 * d and 2 * max(front) <= side - 4 * d
            assert len(combined) <= side // (4 * d)
            assert all(x == 2 * d + 4 * d * (i - m) for i, x in enumerate(combined))
            assert side + combined[0] - combined[-1] >= 4 * d
            cases += 1
            uneven += int(side % (4 * d) != 0)
    return {'cases': cases, 'nondivisible': uneven}


def channel_checks(n):
    """Integer masses with Y binary. Bit masks encode U,V, and R=U XOR V."""
    size = 1 << n
    masks = range(size)
    states = list(product(masks, masks, range(2)))
    p = {}
    agreement = defaultdict(int)
    for u, v, y in states:
        w = 1 + (u * u + 7 * v + 11 * y + u * v * (y + 1)) % 23
        p[u, v, y] = size * w
        agreement[u ^ v, y] += w
    q = {(u, v, y): agreement[u ^ v, y] for u, v, y in states}
    denominator = sum(p.values())
    assert sum(q.values()) == denominator
    local = 0
    for i in range(n):
        bit = 1 << i
        twice_tv = sum(abs(p[u, v, y] - p[u ^ bit, v ^ bit, y]) for u, v, y in states)
        bias_u, bias_v = defaultdict(int), defaultdict(int)
        for u, v, y in states:
            key = (u & ~bit, v & ~bit, y)
            bias_u[key] += (-1 if u & bit else 1) * p[u, v, y]
            bias_v[key] += (-1 if v & bit else 1) * p[u, v, y]
        assert twice_tv <= 2 * (sum(map(abs, bias_u.values())) + sum(map(abs, bias_v.values())))
        local += twice_tv
    distance = sum(abs(p[state] - q[state]) for state in states)
    # Averaging over all products of flips costs at most half the sum of generator TVs.
    assert 2 * distance <= local and distance > 0
    marginals = atoms = disjoint = 0
    for left, right in product(masks, repeat=2):
        common = left & right
        observed = defaultdict(int)
        known = defaultdict(int)
        for u, v, y in states:
            observed[u & left, v & right, y] += q[u, v, y]
            known[(u ^ v) & common, y] += p[u, v, y]
        factor = 1 << bin(left | right).count("1")
        for (u, v, y), mass in observed.items():
            assert factor * mass == known[(u ^ v) & common, y]
            atoms += 1
        marginals += 1
        if not common:
            # Also disclose R and both signs outside the two observed lists.
            outside = (size - 1) ^ (left | right)
            conditional = defaultdict(int)
            for u, v, y in states:
                key = (u ^ v, u & outside, v & outside, y)
                conditional[key] += q[u, v, y]
            for u, v, y in states:
                key = (u ^ v, u & outside, v & outside, y)
                assert conditional[key] == factor * q[u, v, y]
            disjoint += 1
    return {'sites': n, 'marginal_pairs': marginals, 'atoms': atoms,
            'disjoint_pairs': disjoint, 'tv_numerator': distance,
            'tv_denominator': 2 * denominator, 'sum_flip_tv_numerator': local}


# Two-state matrices as four row-major integers. No spectral rounding.
def multiply(a, b):
    return tuple(a[2 * i] * b[j] + a[2 * i + 1] * b[2 + j]
                 for i, j in product(range(2), repeat=2))


def power(a, n):
    result = (1, 0, 0, 1)
    for _ in range(n):
        result = multiply(result, a)
    return result


def trace(a):
    return a[0] + a[3]


def tilt_checks():
    cases = indefinite = noncommuting = both = 0
    for k in ((3, 1, 1, 3), (2, 1, 1, 4)):
        assert k[0] * k[3] > k[1] ** 2
        for signs in product((-1, 1), repeat=4):
            mark = tuple(a * z for a, z in zip(k, signs))
            adjoint = (mark[0], mark[2], mark[1], mark[3])
            for q in range(1, 6):
                length = q + 2
                c = power(k, length)
                j = multiply(adjoint, multiply(power(k, q), mark))
                assert j[1] == j[2] and j[0] >= 0 and j[3] >= 0 and j[0] * j[3] >= j[1] ** 2
                a = tuple(2 * x - y for x, y in zip(c, j))  # twice the tilted length-L strip
                assert min(a) >= 0
                block = multiply(a, c)  # move the two half-powers together by trace cyclicity
                negative = a[0] * a[3] < a[1] ** 2
                mismatch = block != multiply(c, a)
                for n, residual in product((1, 3, 5, 7), (2, 4, 8)):
                    num = trace(multiply(power(block, n), power(k, residual)))
                    den = (2 ** n) * trace(power(k, 2 * length * n + residual))
                    assert 0 < num <= den
                    cases += 1
                    indefinite += negative
                    noncommuting += mismatch
                    both += negative and mismatch
    assert both
    # With no inter-strip padding, the even analogue can fail for a real sign mark.
    k = (3, 1, 1, 3)
    mark = (3, -1, 1, -3)
    j = multiply((3, 1, -1, -3), multiply(power(k, 8), mark))
    a = tuple(2 * x - y for x, y in zip(power(k, 10), j))
    num = trace(multiply(power(a, 2), power(k, 2)))
    den = 4 * trace(power(k, 22))
    assert num > den
    return {'odd_tests': cases, 'indefinite': indefinite, 'noncommuting': noncommuting,
            'indefinite_and_noncommuting': both,
            'even_unpadded_violation': {'numerator': num, 'denominator': den}}


def polynomial_checks():
    # Majorant at rational points on both sides of the unit interval.
    majorants = 0
    for n, r in product(range(1, 8), range(1, 8)):
        m = r + 4 * n + 5
        x = Fraction(r, r + 2 * n)
        phi = x ** r * ((1 - x) / 2) ** (2 * n)
        epsilon = Fraction(n, m - r) ** (2 * n)
        for y in [Fraction(j, 16) for j in range(65)] + [x, Fraction(m - r, m - r - 2 * n)]:
            assert y ** r * ((y - 1) / 2) ** (2 * n) <= phi + epsilon * y ** m
            majorants += 1
    # Conjugate root choices of (1+t^2)^m. If C(t)=prod(t+sign), then
    # Q(t)=prod(t+i*sign) has coefficient i^(m-k)*C[k] in degree k.
    splits = 0
    for m in range(1, 11):
        norms = []
        for signs in product((-1, 1), repeat=m):
            c = [1]
            for sign in signs:
                c = [sign * a + b for a, b in zip(c + [0], [0] + c)]
            h = [0] * (m + 1)
            for parity in range(2):
                coeffs = [(-1) ** j * x for j, x in enumerate(c[parity::2])]
                for i, a in enumerate(coeffs):
                    for j, b in enumerate(coeffs):
                        h[i + j + parity] += a * b
            assert h == [comb(m, k) for k in range(m + 1)]
            norms.append(sum(map(abs, c)))
            splits += 1
        assert min(norms) == 2 ** ((m + 1) // 2) and max(norms) == 2 ** m
    return {'rational_majorants': majorants, 'conjugate_root_splits': splits}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--write', action='store_true', help='also update the stored JSON record')
    args = parser.parse_args()
    report = {
        'scope': 'Exact finite grid, sign-channel, transfer and polynomial checks. No Wilson gap estimate.',
        'grids': grid_checks(),
        'channels': [channel_checks(n) for n in (3, 4, 5)],
        'tilt': tilt_checks(),
        'polynomial': polynomial_checks(),
    }
    output = json.dumps(report, sort_keys=True, indent=2) + '\n'
    if args.write:
        OUTPUT.write_text(output, encoding='utf-8')
    print(output, end='')


if __name__ == '__main__':
    main()
