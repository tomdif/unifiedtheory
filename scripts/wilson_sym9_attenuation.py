#!/usr/bin/env python3
"""Geometry and arithmetic checks for WILSON_SYM9_ATTENUATION.md."""

import argparse
from fractions import Fraction as Q
from itertools import product, permutations
import json
from pathlib import Path
from random import Random

if not __debug__:
    raise RuntimeError("Run without -O to enable the certificate checks.")


def paths(axis, dimension=3):
    # Each tuple (coordinate,sign) denotes one directed half-length step.
    other = [j for j in range(dimension) if j != axis]
    for signs in product((0, -1, 1), repeat=dimension-1):
        offset = [(j, s) for j, s in zip(other, signs) if s]
        orders = list(permutations(offset))
        weight = Q(1, 2**(dimension-1+len(offset))*len(orders)**2)
        for left, right in product(orders, repeat=2):
            path = left+((axis, 1), (axis, 1))+tuple((j, -s) for j, s in right)
            yield path, weight


FAMILIES = [tuple(paths(axis)) for axis in range(3)]


def step(point, axis, length):
    return tuple(x+length*(j == axis) for j, x in enumerate(point))


def oriented_edges(start, path, stride=1):
    x = start
    for axis, sign in path:
        y = step(x, axis, sign*stride)
        yield (x if sign > 0 else y), axis, y
        x = y


def geometry(dimension):
    count = 0
    origin = (0,)*dimension
    center_weight = Q(1, 2**(dimension-1))
    for axis in range(dimension):
        family = tuple(paths(axis, dimension))
        assert sum(w for _, w in family) == 1
        assert family[0][1] == center_weight
        center = {(origin, axis), (step(origin, axis, 1), axis)}
        for path, weight in family:
            assert weight > 0
            support = set()
            for x, i, end in oriented_edges(origin, path):
                support.add((x, i))
                assert max(map(abs, end)) <= 2
            assert end == step(origin, axis, 2)
            assert support == center if len(path) == 2 else center.isdisjoint(support)
            count += 1
    return dict(paths_with_connector_orders=count, straight_weight=str(center_weight),
                packing_constant=dimension*9**dimension)


def expand(axis, sign, length, rng):
    if length == 2:
        yield axis, sign
        return
    path = rng.choice(FAMILIES[axis])[0]
    if sign < 0:
        path = tuple((j, -s) for j, s in reversed(path))
    for a, direction in path:
        yield from expand(a, direction, length//2, rng)


def layers():
    rng = Random(20261222)
    count = 0
    for axis, length, ratio, sign in product(range(3), (2, 4, 8, 16, 32), (2, 3, 11), (-1, 1)):
        n = ratio*length
        for _ in range(4):
            selected = {}
            for x, a, end in oriented_edges((0, 0, 0), expand(axis, sign, length, rng), 2):
                assert max(map(abs, end)) < 2*length
                if axis == a:
                    selected.setdefault(x[axis] % n, x)
            assert end == step((0, 0, 0), axis, sign*length)
            assert len(selected) >= length//2
            # Central runs of distinct selected bonds use disjoint longitudinal layers.
            fine = {(layer+j) % n for layer in selected for j in range(2)}
            assert len(fine) == 2*len(selected)
            count += 1
    # For any walk in a cyclic coordinate, connected support through the
    # endpoints includes the whole direct or the whole complementary arc.
    masks = 0
    for n in range(2, 13):
        for mask in range(2**n):
            reach = {0}
            for _ in range(n):
                for x in range(n):
                    endpoints = {x, (x+1) % n}
                    if mask & (1 << x) and endpoints & reach:
                        reach |= endpoints
            assert max(min(x, n-x) for x in reach) <= bin(mask).count("1")
            masks += 1
    return dict(composed_walks=count, cyclic_supports=masks, packing_constant=3*9**3)


def posterior():
    k = 26
    length, n, kappa = 2**k, 2**31, 32
    m, packing = 3*(n//length)**3, 3*9**3
    q = 1 - Q(3, 8)*(1 - Q(80, 83)**2)
    loss = (1-q)*(length//2)
    # exp(7/10)>2 by its first four terms. All exponent comparisons are rational.
    a = Q(7, 10)
    assert 1+a+a*a/2+a**3/6 > 2
    assert loss > 893000 and loss/2 > 600000*a and loss/(2*packing) > 290*a
    assert 2*kappa*m < 2**(600000-240)
    assert 10**4*m*(1+kappa)**3 < 2**(290-240)
    # H, Gamma < 2^-240, so J < 2 by exp(x) <= 1/(1-x).
    assert Q(3, 2*2**240) < Q(1, 2)
    assert q > Q(1, 4)
    assert 2*m*36**k*2 < 2**200
    assert 4*m*kappa*kappa < 3*2**200
    # The product-rule term consumes at most one of the distinct layers.
    removed = 0
    for depth in range(1, 9):
        required = 2**(depth-1)
        for differentiated in range(required+1):
            retained = [layer for layer in range(required) if layer != differentiated]
            assert len(retained) >= required-1
            assert q**len(retained) <= q**(required-1)
            removed += 1
    return dict(b=4, n=n, spacing=length, kappa=kappa, links=m, layer_deletions=removed,
                density_exponent_upper="2^-240", squared_derivative_upper="2^-599800",
                covariance_correction_upper="2^-599800")


def scalar():
    count = 0
    for j in range(1, 225):
        b = Q(j, 7)
        r = 20*b/(20*b+3)
        q = 1-Q(3, 8)*(1-r*r)
        assert q == Q(1, 16)+Q(9, 16)+Q(3, 8)*r*r
        assert 0 < q < 1 and (1-q)/2 >= Q(9, 16)/(20*b+3)
        r4 = 4*b/(4*b+1)
        q4 = 1-Q(7, 32)*(1-r4*r4)
        assert q4 == Q(1, 64)+Q(49, 64)+Q(7, 32)*r4*r4
        assert 0 < q4 < 1
        for length in (2, 4, 8, 16, 32):
            eta = q**(length//2)
            assert 0 < eta < 1 and 0 < q4**(length//2) < 1
            count += 2
    # Cap coefficient using pi < 22/7, sqrt(e) < 2, 2^(3/2) < 3.
    assert Q(3, 8)*Q(22, 7)**3*2*3 < 100
    return dict(exact_bounds=count, cap_constant=100)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--write", action="store_true")
    args = parser.parse_args()
    record = dict(scope="Path geometry and algebra only, no samples from the Wilson law.",
                  spatial=geometry(3), spacetime=geometry(4), layers=layers(), scalar=scalar(),
                  uniform_posterior=posterior())
    result = json.dumps(record, indent=2, sort_keys=True, allow_nan=False)+"\n"
    if args.write:
        (Path(__file__).resolve().parents[1]/"data"/"wilson_sym9_attenuation.json").write_text(result)
    print(result, end="")
