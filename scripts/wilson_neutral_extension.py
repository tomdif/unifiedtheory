#!/usr/bin/env python3
"""Finite checks for WILSON_NEUTRAL_EXTENSION.md. Use --write to refresh JSON."""

import argparse
import json
from itertools import product
from math import ceil, comb
from pathlib import Path

import numpy as np


OUTPUT = Path(__file__).resolve().parents[1] / "data" / "wilson_neutral_extension.json"


def check_tree(n):
    sites = list(product(range(n), repeat=3))

    def step(x, axis):
        return tuple((v + int(i == axis)) % n for i, v in enumerate(x))

    def face(x, i, j):
        return {(x, i), (step(x, i), j), (step(x, j), i), (x, j)}

    edges = set(product(sites, range(3)))
    tree = {
        (x, i) for x, i in edges if x[i] < n - 1 and all(v == 0 for v in x[:i])
    }
    assert len(tree) == n**3 - 1
    pivots = {(x, i) for x, i in edges if i != 0 and x[0] > 0}
    base = edges - tree - pivots
    seen = tree | base
    for x in sites:
        if x[0] < n - 1:
            for j in (1, 2):
                fresh = face(x, 0, j) - seen
                assert fresh == {(step(x, 0), j)}
                seen |= fresh
    assert seen == edges
    used = set()
    for x in sites:
        if x[0] % 2 == x[1] % 2 == 0:
            square = face(x, 0, 1)
            assert square - tree and not (square & used)
            used |= square
    assert len(used) == n**3
    return dict(side=n, tree_edges=len(tree), base_links=len(base),
                pivot_links=len(pivots), separated_faces=len(used) // 4)


def cosine_rule(degree):
    h = degree + 1
    theta = np.pi * (2 * np.arange(h) + 1) / (2 * h)
    weights = np.ones(h)
    for j in range(1, (h - 1) // 2 + 1):
        weights -= 2 * np.cos(2 * j * theta) / (4 * j * j - 1)
    return np.cos(theta), weights / h


def check_cubature(dimension=3, degree=4):
    x, w = cosine_rule(degree)
    assert np.all(w > 0)
    nodes, weights = np.zeros((1, 0)), np.ones(1)
    for k in range(1, dimension + 1):
        previous = np.repeat(nodes, len(x), axis=0)
        nodes = np.column_stack([previous, np.tile(x, len(weights))])
        weights = np.kron(weights, w)
        powers = np.array([a for a in product(range(degree + 1), repeat=k)
                           if sum(a) <= degree])
        columns = np.prod(nodes[None, :, :] ** powers[:, None, :], axis=2)
        exact = np.prod((powers % 2 == 0) / (1 + powers), axis=1)
        assert len(exact) == comb(k + degree, degree)
        while len(weights) > len(exact):
            # Look for a dependence among the first one-too-many columns.
            stop = len(exact) + 1
            dependence = np.linalg.svd(columns[:, :stop], full_matrices=True)[2][-1]
            positive = np.flatnonzero(dependence > 0)
            zero = positive[np.argmin(weights[positive] / dependence[positive])]
            weights[:stop] -= weights[zero] / dependence[zero] * dependence
            weights = np.delete(weights, zero)
            nodes = np.delete(nodes, zero, axis=0)
            columns = np.delete(columns, zero, axis=1)
        assert np.min(weights) >= -1e-14
        assert np.max(np.abs(columns @ weights - exact)) <= 1e-11
    return dict(dimension=dimension, total_degree=degree,
                initial_tensor_nodes=(degree + 1)**dimension,
                final_nodes=len(weights), moment_error_below=1e-11)


def check_history():
    # A four-state weighted bit kernel, with both characters of the low bit.
    length = 6
    w = np.array([1, .28, .83, .45])
    k = np.array([[.4 ** bin(x ^ y).count("1") for y in range(4)] for x in range(4)])
    p = k * np.outer(w, w)
    flip = p[[1, 0, 3, 2]]
    characters = [1, -1, -1, 1, -1, 1]
    matrices = [p + sign * flip for sign in characters]
    ordinary = np.trace(np.linalg.matrix_power(p, length))
    majorant = np.trace(np.linalg.matrix_power(p + flip, length)) - ordinary
    values = []
    for path in product(range(4), repeat=length):
        pairs = list(zip(path, path[1:] + path[:1]))
        original = np.prod([p[i, j] for i, j in pairs])
        signed = np.prod([m[i, j] for m, (i, j) in zip(matrices, pairs)])
        values.append((original, signed))
    values = np.array(values)
    tv = np.abs(values[:, 1] - values[:, 0]).sum()
    assert tv <= majorant + 1e-12
    assert np.min(values[:, 1]) < 0
    assert abs(ordinary - values[:, 0].sum()) < 1e-12
    assert abs(np.trace(np.linalg.multi_dot(matrices)) - values[:, 1].sum()) < 1e-12
    return dict(model="four-state signed bit example", paths=len(values),
                character_signs=characters, total_variation_norm=round(float(tv), 10),
                nonempty_word_bound=round(float(majorant), 10))


def check_barriers():
    # A small positive definite Gram matrix with nonuniform diagonal weights.
    x = np.linspace(-1.4, 1.7, 18)
    w = 1 / (1 + .2 * (x - .15)**2)
    b = np.exp(-(x[:, None] - x[None, :])**2) * np.outer(w, w)
    b /= np.linalg.eigvalsh(b)[-1]
    half = np.linalg.matrix_power(b, 3)
    d = half @ half
    s = np.trace(np.linalg.matrix_power(d, 8))**.125
    cols = []
    for i in range(len(d)):
        for sign in (1, -1):
            cols.append(np.r_[half[:, i] / np.sqrt(s),
                              sign * np.sqrt(d[i, i] / np.trace(d))] / np.sqrt(2))
    cols = np.array(cols)
    a = cols.T @ cols
    assert abs(np.linalg.norm(a, 2) - 1) < 1e-11
    delta = .18
    alpha = delta / 4
    u = np.trace(a) / alpha
    count = ceil(u / delta)
    weights = np.zeros(len(d))
    eye = np.eye(len(a))
    current = np.zeros_like(a)

    def potential(inverse):
        return np.trace(a @ inverse)

    def costs(inverse, difference, sign):
        z = cols @ inverse
        return (z @ a * z).sum(axis=1) / difference + sign * (z * cols).sum(axis=1)

    high = low = eye / u
    for j in range(1, count + 1):
        upper = (1 + delta) * j * a + u * eye
        lower = (1 - delta) * j * a - u * eye
        high_move = np.linalg.inv(upper - current)
        low_move = np.linalg.inv(current - lower)
        up = costs(high_move, potential(high) - potential(high_move), 1)
        down = costs(low_move, potential(low_move) - potential(low), -1)
        assert down.sum() > up.sum()
        index = int(np.argmax(down - up))
        t = 2 / (down[index] + up[index])
        current += t * np.outer(cols[index], cols[index])
        weights[index // 2] += t / (2 * count)
        np.linalg.cholesky(upper - current)
        np.linalg.cholesky(current - lower)
        high = np.linalg.inv(upper - current)
        low = np.linalg.inv(current - lower)
        assert max(potential(high), potential(low)) <= alpha + 1e-11

    assert np.linalg.norm(current / count - a, 2) <= 2 * delta
    assert np.linalg.norm((half * weights) @ half - d, 2) <= 2 * delta * s
    weighted = d * np.sqrt(np.outer(weights, weights))
    assert abs(np.trace(weighted) / np.trace(d) - 1) <= 2 * delta
    assert np.max(np.abs(np.linalg.eigvalsh(weighted) -
                         np.linalg.eigvalsh((half * weights) @ half))) < 1e-11
    assert np.count_nonzero(weights) < len(d)
    return dict(input_rows=len(d), doubled_columns=len(cols), steps=count,
                delta=delta, both_potentials_bounded=True, strict_row_reduction=True,
                weighted_gram_spectrum_error_below=1e-11)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--write", action="store_true")
    args = parser.parse_args()
    result = dict(tree=[check_tree(n) for n in (4, 8, 16)],
                  cubature=check_cubature(), history=check_history(),
                  barriers=check_barriers())
    text = json.dumps(result, indent=2, sort_keys=True) + "\n"
    if args.write:
        OUTPUT.write_text(text, encoding="utf-8")
    else:
        print(text, end="")


if __name__ == "__main__":
    main()

