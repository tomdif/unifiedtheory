#!/usr/bin/env python3
"""Arithmetic and small geometry tests for WILSON_SLAB_TRUNCATION.md."""
from argparse import ArgumentParser
from collections import Counter
from fractions import Fraction as Q
from itertools import combinations, combinations_with_replacement, product
from pathlib import Path
import json
from flint import arb, ctx

DATA = Path(__file__).resolve().parents[1]/'data'/'wilson_slab_truncation.json'


def require(condition, tag):
    if not condition:
        raise ArithmeticError(tag)


def geometry():
    # Link neighborhoods of one face in the infinite 4D lattice.
    origin = (0, 0, 0, 0)

    def add(x, i, sign=1):
        return tuple(a + sign*(j == i) for j, a in enumerate(x))

    def edges(x, i, j):
        return {(x, i), (x, j), (add(x, i), j), (add(x, j), i)}

    for i, j in combinations(range(4), 2):
        row = Counter()
        for base, a in edges(origin, i, j):
            for b in set(range(4))-{a}:
                for x in (base, add(base, b, -1)):
                    row[(x, *sorted((a, b)))] += 1
        require(row.pop((origin, i, j)) == 4, 'face incidence')
        require(len(row) == 20 and set(row.values()) == {1}, 'degree')
    cases = 0
    for s, blocks in product(range(1, 10), (2, 4, 6, 8)):
        seen = set()
        for j in range(blocks):
            for a, b in combinations(range(4), 2):
                for t in range(s) if a == 0 else range(1, s):
                    forward = j*s+t
                    backward = (j+1)*s-t-int(a == 0)
                    require(j*s <= backward < (j+1)*s, 'reflected face')
                    key = (backward if j % 2 else forward, a, b)
                    require(key not in seen, 'disjoint copies')
                    seen.add(key)
        require(len(seen) == blocks*(6*s-3), 'time faces')
        cases += 1
    return cases


def purity_checks():
    # Entries are squared singular values, in increasing order.
    def ratio(z):
        return (1+z*z)/(1+z)**2

    threshold = ratio(Q(1, 4))
    require(threshold == Q(17, 25), 'two-slab threshold')
    cases = 0
    for a in combinations_with_replacement(range(13), 6):
        if not a[-1]:
            continue
        z = Q(a[-2], a[-1])
        p = Q(sum(i*i for i in a), sum(a)**2)
        require(p <= ratio(z), 'purity upper')
        require(p < threshold or z <= Q(1, 4), 'singular value bound')
        cases += 1
    return dict(half_ratio_threshold=str(threshold), sample_spectra=cases)


def run():
    ctx.prec = 160
    B = Q(1, 18)
    y = B/(1+B)**19
    root = y*(1+B)**20
    require(root == Q(19, 324), 'root series')
    xi = 11/(3*arb.pi()**2)
    out = []
    for inv, h, c, p in [(64, 11000, 9, 22), (1024, 10780, 11, 0)]:
        tilt = 1-arb(1)/inv
        C = arb(6*inv).log()*3/4
        room = tilt*c - C + (arb(y.numerator)/y.denominator).log()
        power = tilt*xi*h/1000-4
        require(room > arb(47)/100, 'tree sum')
        require(power > arb(p)/1000 and power > arb(97)/10**5, 'slab power')
        out.append(dict(lambda_inverse=inv, H_thousandths=h, cost=c,
                        tree_margin_down_1e9=int((room*10**9).lower().floor().unique_fmpz()),
                        power_margin_down_1e9=int((power*10**9).lower().floor().unique_fmpz())))
    require(Q(345, 32) > Q(1078, 100), 'rough cluster')
    return dict(rows=out, y=str(y), root_value=str(root), degree=20,
                reflected_geometries=geometry(), purity=purity_checks(),
                scope='Counting, slope arithmetic and sample spectra. The Wilson estimates are analytic.')


if __name__ == '__main__':
    parser = ArgumentParser(description=__doc__)
    parser.add_argument('--write', action='store_true')
    text = json.dumps(run(), sort_keys=True, indent=2)+'\n'
    if parser.parse_args().write:
        DATA.write_text(text)
    else:
        print(text, end='')
