#!/usr/bin/env python3
"""Finite tests for WILSON_NEUTRAL_REDUCTION.md. Read only unless --write."""
import argparse
from itertools import combinations, product
import json
from fractions import Fraction
from pathlib import Path

OUT = Path(__file__).resolve().parents[1] / 'data' / 'wilson_neutral_reduction.json'


def rank(rows):
    basis = {}
    for x in rows:
        while x:
            bit = x.bit_length() - 1
            if bit not in basis:
                basis[bit] = x
                break
            x ^= basis[bit]
    return len(basis)


def gf_mul(a, b):
    # GF(32), polynomial x^5 + x^2 + 1.
    out = 0
    while b:
        if b & 1:
            out ^= a
        a *= 2
        if a >= 32:
            a ^= 0b100101
        b //= 2
    return out


def lattice(n=8):
    assert n % 2 == 0
    for a in range(1, 32):
        assert len({gf_mul(a, b) for b in range(32)}) == 32
    columns = [1 + (x << 5) + (gf_mul(x, x) << 10) for x in range(24)]
    for j in range(1, 4):
        assert all(rank(subset) == j for subset in combinations(columns, j))
    assert columns[0] ^ columns[1] ^ columns[2] ^ columns[3] == 0

    def edge(x, i):
        return 1 << (3 * ((x[0]*n + x[1])*n + x[2]) + i)

    def step(x, i):
        return tuple((v + (k == i)) % n for k, v in enumerate(x))

    sites = list(product(range(n), repeat=3))
    packed = sum(edge(x, i) for x in sites for i in range(3)
                 if x[(i+1) % 3] % 2 == 0 and x[(i+2) % 3] % 2 == 1)
    packed_count = bin(packed).count('1')
    assert packed_count == 3*n**3//4
    cells = {}
    for x in sites:
        box = tuple(v // 2 for v in x)
        for i, j in combinations(range(3), 2):
            sides = edge(x, i) ^ edge(step(x, i), j) ^ edge(step(x, j), i) ^ edge(x, j)
            assert bin(sides & packed).count('1') == 1
            cells.setdefault(box, []).append(sides)
    all_faces = [face for box in cells.values() for face in box]
    original = rank(all_faces)
    assert original == 2*n**3 - 2
    assert len(all_faces) == 4*packed_count
    assert rank(face & packed for face in all_faces) == packed_count
    residual = []
    for box in cells.values():
        assert len(box) == len(columns)
        for bit in range(15):
            row = 0
            for col, face in zip(columns, box):
                if col & (1 << bit):
                    row ^= face
            residual.append(row)
    h = rank(residual)
    assert 0 < h <= len(cells)*rank(columns) < original
    return dict(side=n, boxes=len(cells), parity_bits=original, residual_bits=h,
                local_rows=rank(columns), minimum_local_support=4, packed_links=packed_count,
                covered_faces=len(all_faces))


def matmul(a, b):
    return [[sum(x*y for x, y in zip(row, col)) for col in zip(*b)] for row in a]


def trace_product(matrices):
    it = iter(matrices)
    a = next(it)
    for b in it:
        a = matmul(a, b)
    return sum(a[i][i] for i in range(len(a)))


def trace_check():
    # Two incident links take +/-I with the other spatial links frozen.
    # b=log(2), multiply the raw kernel by 2^16 for integer arithmetic.
    m = [0, 4, 4, 6]
    k = [[1 << (16-m[i]-m[j]-2*bin(i ^ j).count('1')) for j in range(4)]
         for i in range(4)]
    dk = [[[k[i ^ s][j] for j in range(4)] for i in range(4)] for s in range(4)]
    powers = []
    for chi in range(4):
        sign = [(-1)**bin(s & chi).count('1') for s in range(4)]
        # Product of 4 times the rank-one character projector minus I with K.
        err = [[sum((sign[i ^ h] - int(i == h)) * k[h][j] for h in range(4))
                for j in range(4)] for i in range(4)]
        tr = trace_product([err]*6)
        total = 0
        for word in product(range(1, 4), repeat=6):
            phase = 1
            for s in word:
                phase *= sign[s]
            term = trace_product(dk[s] for s in word)
            assert term > 0
            total += phase * term
        assert total == tr and 0 < tr <= (powers[0] if powers else tr)
        powers.append(tr)
    return dict(period=6, nonempty_words=3**6, scaled_trace_powers=list(map(str, powers)))


def rotation_check():
    c1, s1 = Fraction(99, 101), Fraction(20, 101)
    c2, s2 = Fraction(3599, 3601), Fraction(120, 3601)
    # Consecutive points give cos(angle difference) by dot product.
    path = [(1, 0), (c2, s2), (c1, s1), (0, 1), (c1, -s1), (c2, -s2), (1, 0)]
    assert all(x*x+y*y == 1 for x, y in path)
    signs = (1, 1, 1, -1, 1, 1)
    temporal = sum(1 - sign*(x*u+y*v)
                   for (x, y), (u, v), sign in zip(path, path[1:], signs))
    assert temporal == 2*(1-s1) + 2*(1-c1*c2-s1*s2) + 2*(1-c2)
    spatial = 4 + 8*(2-c1-c2)
    cost = spatial + temporal
    assert cost == Fraction(2107802, 363701)
    assert 5 < cost < 6 and (16-cost)**2 > 4*26
    return dict(pairs=[[str(c1), str(s1)], [str(c2), str(s2)]],
                temporal=str(temporal), spatial=str(spatial), exact=str(cost), total=float(cost))


if __name__ == '__main__':
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument('--write', action='store_true')
    args = ap.parse_args()
    if not __debug__:
        raise RuntimeError('Run without -O to enable the checks.')
    result = dict(lattice=lattice(), rotations=rotation_check(), trace=trace_check())
    text = json.dumps(result, sort_keys=True, indent=2, allow_nan=False)+'\n'
    if args.write:
        OUT.write_text(text)
    print(text, end='')
