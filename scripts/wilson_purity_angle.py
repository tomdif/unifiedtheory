#!/usr/bin/env python3
"""Rational enclosures for the angular purity transfer. No simulated input."""
from argparse import ArgumentParser
from fractions import Fraction as F
import json
from pathlib import Path

DATA = Path(__file__).resolve().parents[1]/'data'/'wilson_purity_angle.json'
DEN = 10**10


def check(cond, msg):
    if not cond:
        raise ArithmeticError(msg)


def unit(num):
    a = F(num, DEN)
    c, s = (1-a*a)/(1+a*a), 2*a/(1+a*a)
    check(c*c+s*s == 1, 'unit circle')
    return c, s


def first(lo, hi, ok):
    check(ok(hi), 'upper end')
    while lo < hi:
        mid = (lo+hi)//2
        if ok(mid):
            hi = mid
        else:
            lo = mid+1
    return lo


def ceil6(x):
    k = -((-x*10**6)//1)
    return f'{k//10**6}.{k%10**6:06d}'


def budget(target, j, m, epsilon):
    q, err = F(target), j*F(epsilon)
    # Round the target cosine up and the error sine up on rational circles.
    u = first(0, DEN, lambda z: unit(z)[0]**m < q**j)-1
    v = first(0, DEN, lambda z: unit(z)[1] >= err)
    t, s = unit(u)
    c, a = unit(v)
    check(t**m >= q**j and a >= err > 0 and c*s > a*t, 'angle hypotheses')
    dot = c*t+a*s
    million = 10**6
    p = first(0, million, lambda z: F(z, million)**j > dot**m)
    cut = F(p, million)
    check(cut**j > dot**m >= F(p-1, million)**j, 'strict rounded threshold')
    old = q/(1-F(epsilon))**m
    check(cut < old, 'improvement')
    # Round down the complement of the target in the Schatten 2j norm.
    degree = 2*j
    z = first(0, DEN, lambda z: (1-F(z, DEN)**degree)**m < q**degree)-1
    lower = F(z, DEN)
    upper = 1-lower**degree
    check(upper**m >= q**degree and lower > F(epsilon), 'target complement')
    ratio = upper/(upper+(lower-F(epsilon))**degree)
    b = first(0, million, lambda h: F(h, million)**degree > ratio**m)
    best = F(b, million)
    check(best**degree > ratio**m >= F(b-1, million)**degree, 'sharp strict threshold')
    check(best <= cut, 'complement comparison')
    return dict(epsilon=epsilon, j=j, m=m, exact_cut=target,
                complement_floor=z, sharp_sufficient=ceil6(best),
                target_circle=u, error_circle=v, angular_sufficient=ceil6(cut),
                denominator_only=ceil6(old))


def run():
    check(F(10000, 10313)**2 > F(940218, 10**6), 'finite wall threshold')
    rows = []
    for target, j, m in [('0.936900', 1, 4), ('0.936899', 1, 4), ('0.899425', 2, 9)]:
        for eps in ('0.0001', '0.001', '0.005', '0.01', '0.05', '0.1'):
            rows.append(budget(target, j, m, eps))
    return dict(scope='Sufficient purity thresholds only. No Wilson purity is estimated.',
                circle_denominator=DEN, rows=rows)


if __name__ == '__main__':
    parser = ArgumentParser(description=__doc__)
    parser.add_argument('--write', action='store_true')
    args = parser.parse_args()
    out = json.dumps(run(), sort_keys=True, indent=2)+'\n'
    if args.write:
        DATA.write_text(out)
    else:
        print(out, end='')
