#!/usr/bin/env python3
"""Finite geometry, graph averaging and conditional-projection checks."""

import argparse
import json
from fractions import Fraction as Q
from itertools import combinations, product
from math import comb, prod
from pathlib import Path

OUTPUT = Path(__file__).resolve().parents[1] / "data" / "wilson_graph_exclusion.json"


def step(x, i, length, n):
    return x[:i] + ((x[i] + length) % n,) + x[i+1:]


def check_grid(n, d):
    k = n // d
    assert d >= 4 and k >= 4
    anchors = range(0, k*d, d)
    adj = {x: set() for x in product(anchors, repeat=3)}
    private = set()
    for x in adj:
        for i in range(3):
            length = d if x[i] < (k-1)*d else n - x[i]
            y = step(x, i, length, n)
            adj[x].add(y)
            adj[y].add(x)
            for a in range(1, d-1):
                private.add((step(x, i, a, n), i))
    assert len(private) == 3 * k**3 * (d-2)
    assert all(len(v) == 6 for v in adj.values())
    assert all(not adj[x].intersection(adj[y]) for x in adj for y in adj[x])
    assert len(adj[(0, 0, 0)].intersection(adj[(d, d, 0)])) == 2
    touched = 0
    for x in product(range(n), repeat=3):
        for i, j in combinations(range(3), 2):
            face = {(x, i), (x, j), (step(x, i, 1, n), j), (step(x, j, 1, n), i)}
            hits = len(face.intersection(private))
            assert hits <= 1
            touched += hits
    assert touched == 4 * len(private)
    return {"n": n, "d": d, "coarse_edges": 3*k**3, "girth": 4,
            "private_links": len(private), "spatial_faces_touched": touched}


def subsets(n):
    for j in range(n+1):
        yield from combinations(range(n), j)


def check_frames(pins):
    # Z/2 toy group on a pair of adjacent squares.
    edges = [(0, 1), (1, 2), (3, 4), (4, 5), (0, 3), (1, 4), (2, 5)]
    free = [i for i in range(6) if i not in pins]
    surviving = [s for s in subsets(len(edges)) if all(
        sum(v in edges[i] for i in s) % 2 == 0 for v in free)]
    sizes = [len(s) for s in surviving if s]
    if pins:
        assert sizes[0] == 3
    else:
        assert sizes == [4, 4, 6]
    frames = []
    for signs in product((-1, 1), repeat=len(free)):
        g = dict.fromkeys(pins, 1)
        g.update(zip(free, signs))
        frames.append([g[i]*g[j] for i, j in edges])
    beta = Q(1, 8)
    variance = 0
    for z in product((-1, 1), repeat=len(edges)):
        value = Q(sum(prod(8+a*b for a, b in zip(z, frame)) for frame in frames),
                  len(frames)*8**len(edges))
        expanded = sum(beta**len(s)*prod(z[i] for i in s) for s in surviving)
        assert value == expanded > 0
        variance += (value-1)**2
    variance /= 2**len(edges)
    assert variance == sum(beta**(2*j) for j in sizes)
    return {"pins": list(pins), "surviving_nonempty_degrees": sizes,
            "variance_at_one_eighth": str(variance)}


def check_projection():
    # Independent nonuniform binary signs. The orthogonal factors of 1
    # in L^2(rho_i) are 1 - delta_i*x_i and delta_i*x_i.
    k = 5
    delta = [Q(1, i+3) for i in range(k)]
    p = [d*d for d in delta]
    masks = list(subsets(k))
    labels = list(product((-1, 1), repeat=k))
    w = {x: prod(1+d*a for a, d in zip(x, delta)) / 2**k for x in labels}
    assert sum(w.values()) == 1
    projections = {}
    for x in labels:
        v = [a*d for a, d in zip(x, delta)]
        projections[x] = {s: prod(t if i in s else 1-t for i, t in enumerate(v))
                          for s in masks}
    tails = []
    for r in range(1, k+1):
        high = [s for s in masks if len(s) >= r]
        f = {x: sum(projections[x][s] for s in high) for x in labels}
        for low in masks:
            if len(low) < r:
                assert sum(f[x]*prod(x[i] for i in low) for x in labels) == 0
        tail = sum(prod(t if i in s else 1-t for i, t in enumerate(p)) for s in high)
        upper = sum(comb(k, j)*max(p)**j*(1-max(p))**(k-j) for j in range(r, k+1))
        assert 0 < tail <= upper
        assert sum(w[x]*f[x] for x in labels) == sum(w[x]*f[x]**2 for x in labels) == tail
        tails.append(str(tail))
    return {"tilts": list(map(str, delta)), "exact_squared_norms": tails}


def check_constants():
    assert (1+Q(1, 2))/(1-Q(1, 2))**3 - 1 == 22*Q(1, 2)
    for degree in range(1, 25):
        h = 128*(degree+1)
        delta = Q(1, 4*h)
        assert 120*degree <= h*h and 16*degree <= h
        assert (1-delta)**(2*degree) >= Q(1, 2)
    martingale_cost = Q(8**2, 8)
    inverse_cost = (2+2**2)*martingale_cost
    conditional_cost = (2+inverse_cost)/2
    assert (martingale_cost, inverse_cost, conditional_cost) == (8, 48, 25)
    rank_tests = 0
    dimensions = [1] + [0]*11
    for k in range(1, 11):
        dimensions = [sum(dimensions[j-i]*(i+1)**2 for i in range(j+1))
                      for j in range(12)]
        for r in range(1, 13):
            assert sum(dimensions[:r]) <= comb(4*k+r-1, r-1)
            rank_tests += 1
    return {"inverse_cost": int(inverse_cost), "conditional_cost": int(conditional_cost),
            "rank_tests": rank_tests}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--write", action="store_true")
    args = parser.parse_args()
    record = {
        "scope": "Finite grid checks and exact binary product examples. No measured Wilson spectrum.",
        "cubic_grid": [check_grid(19, 4), check_grid(25, 5)],
        "binary_frame_averages": [check_frames(()), check_frames((0, 5))],
        "binary_projection": check_projection(),
        "constants": check_constants(),
    }
    output = json.dumps(record, indent=2, sort_keys=True) + "\n"
    if args.write:
        OUTPUT.write_text(output, encoding="utf-8")
    print(output, end="")


if __name__ == "__main__":
    main()
