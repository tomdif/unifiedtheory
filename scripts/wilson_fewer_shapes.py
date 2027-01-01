"""Finite rational checks for WILSON_FEWER_SHAPES.md."""
import argparse
from fractions import Fraction as F
from itertools import combinations_with_replacement, product
from math import comb, prod
from pathlib import Path
import json

if not __debug__:
    raise RuntimeError('Run without -O to enable the certificate checks.')

r = F(13, 10)
b = r*r
a = b/2
half = F(1, 2)
nodes = (half, F(1), b, F(2))
p = {half: 2*(b-1), 1: 1-2*b, b: 1}
q = {1: (2-b)/(b-1), b: -1/(b-1), 2: 1}
D = {half: 2, 1: -3, 2: 1}


def apply(stencil, f):
    return sum(v*f(x) for x, v in stencil.items())


def commute():
    for t in nodes:
        assert D.get(t, 0) == p.get(t, 0)/(b-1) + q.get(t, 0)
    for s, t in combinations_with_replacement(nodes, 2):
        def line(op, u):
            return apply(op, lambda v: int(tuple(sorted((u, v))) == (s, t)))
        left = line(p, b)/(b-1) + 2*(b-1)*line(q, half) + line(q, b)
        right = line(p, 2) + (2*b-1)*line(D, 1) - 3*line(p, 1)
        assert left == right
    assert (1-a)*(3*b-2) == F(9517, 20000) < half
    return 10


def edges():
    # Affine functions plus hinge functions generate all convex grid values.
    knots = sorted(set(nodes+(a, 2*b)))
    for w in knots:
        def f(t):
            return max(F(0), t-w)
        error = f(a)-f(1)+(1-a)*(f(b)-f(1))/(b-1)
        assert 0 <= error <= (1-a)*apply(p, f)/(b-1)
        assert 0 <= error <= apply(D, lambda u: f(b*u))/2
        assert apply(q, f) >= 0 and apply(p, f) >= 0
    return len(knots)


def extrapolation():
    def bound(k):
        return ((1+(r-1)/(1-a))**k - 1)/2
    weights = {1: r/(r-1), r: -1/(r-1)}
    cost = sum(comb(4, k)*r**(4-k)*bound(k if k % 2 == 0 else 4-k)
               for k in range(5))/(r-1)**4
    total = 0
    grid = list(product((F(1), r), repeat=4))
    for x in grid:
        coeff = prod(weights[t] for t in x)
        k = sum(1 for t in x if 1 < t < b)
        other = sum(1 for t in x if 1 < r*t < b)
        assert k + other == 4
        total += abs(coeff)*bound(k if coeff > 0 else other)
    assert total == cost == F(575757004400, 24935067) < 24000
    for mask in product((0, 1), repeat=4):
        assert sum(prod(weights[t]*t**l for t, l in zip(x, mask))
                   for x in grid) == int(not any(mask))
    return str(cost)


def rounding():
    assert F(5, 3) < b
    assert 1/half**3 + 2/half**2 + 3/half == 22
    for i in range(201):
        z = F(i, 50)
        assert 1-4*z**3+3*z**4 == (1-z)**2*(1+2*z+3*z**2)
        assert abs(int(z >= half)-4*z**3+3*z**4) <= 22*z**3*(1-z)**2
    return 201


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--write', action='store_true')
    args = parser.parse_args()
    record = dict(shape_ratio=str(b), scale_ratio=str(r), commuting_nodes=commute(),
                  convex_hinges=edges(), overlap_cost=extrapolation(),
                  rounding_samples=rounding(), extrapolated_monomials=16)
    output = json.dumps(record, sort_keys=True, indent=2) + '\n'
    if args.write:
        path = Path(__file__).resolve().parents[1]/'data'/'wilson_fewer_shapes.json'
        path.write_text(output, encoding='utf-8')
    print(output, end='')


if __name__ == '__main__':
    main()
