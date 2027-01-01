#!/usr/bin/env python3
"""Finite checks for WILSON_WALL_STRIP.md. No input from measured Wilson spectra."""
from argparse import ArgumentParser
from itertools import combinations, product
from pathlib import Path
import json
import os

for env in ('OPENBLAS_NUM_THREADS', 'VECLIB_MAXIMUM_THREADS', 'OMP_NUM_THREADS', 'MKL_NUM_THREADS'):
    os.environ[env] = '1'
import numpy as np

DATA = Path(__file__).resolve().parents[1]/'data'/'wilson_wall_strip.json'


def check(p, name):
    if not p:
        raise ArithmeticError(name)


def powers():
    # Exponents in L. W and m are the local window radius and run length.
    b, rho, delta, W, m, h, k = 100, -26, -60, 30, 35, 102, 64
    slack, chart = -16, -4
    check(4+delta <= 2*rho-2, 'initial frame')
    check(k + b + delta > b and k < h-m, 'witness savings')
    check(W < m < h and h-2 == b, 'time division')
    check(W+2*rho < 0, 'first filling')
    slice_price = 3-W
    cut_square = 4+max(slice_price, 2*rho)
    refill = 3+max(W+2*rho, cut_square)
    check(refill < slack, 'refill')
    chord_square = 4+max(slack, 2*rho)
    check(chord_square < 2*chart and chart < -3, 'convex chart')
    check(b+slack > max(3+W, m-2), 'uniform tails')
    return dict(cut_square=cut_square, refill=refill, central_square=chord_square,
                witness=k+b+delta, negative_tail=b+slack, core_decay=m-2)


def step(p, mu):
    return tuple(z + int(i == mu) for i, z in enumerate(p))


def geometry(dims, test_weight):
    # Spatial axes 1,2,3. Time 0. All lengths are in edges.
    T, X, Y, Z = dims
    sites = list(product(*(range(s+1) for s in dims)))

    def interior(p):
        return all(0 < p[i] < dims[i] for i in (1, 2, 3))

    def free(p, i):
        if p[i] == dims[i]:
            return False
        if i == 0:
            return interior(p)
        if p[0] in (0, T) or not (interior(p) or interior(step(p, i))):
            return False
        return i != 1 or p[1] == X-1

    links = [(p, i) for p in sites for i in range(4) if free(p, i)]
    ix = {e: i for i, e in enumerate(links)}
    faces, rows = {}, []
    for p in sites:
        for a, b in combinations((1, 0, 2, 3), 2):
            if p[a] == dims[a] or p[b] == dims[b]:
                continue
            seq = [(p, a, 1), (step(p, a), b, 1), (step(p, b), a, -1), (p, b, -1)]
            row = [(ix[q, i], s) for q, i, s in seq if (q, i) in ix]
            if row:
                faces[p, a, b] = len(rows)
                rows.append(row)

    # Reconstruct each unknown from axial faces with integer coefficients.
    left = []
    col = np.zeros(len(rows), dtype=int)
    for j, ((t, x, y, z), i) in enumerate(links):
        if i == 1:
            terms = [(((t, u, v, z), 1, 2), -1) for u in range(X) for v in range(y)]
        else:
            terms = [(((t, u, y, z), 1, i), 1) for u in range(x)]
        coeff = {}
        for f, sign in terms:
            if f not in faces:
                continue
            k = faces[f]
            col[k] += 1
            for e, value in rows[k]:
                coeff[e] = coeff.get(e, 0)+sign*value
        check({e: a for e, a in coeff.items() if a} == {j: 1}, 'axial left inverse')
        left.append(len(terms))
    check(max(left) <= X*Y and max(col) <= X+Y, 'row/column sums')
    if test_weight:
        F = np.zeros((len(rows), len(links)), dtype=np.int32)
        for k, row in enumerate(rows):
            for j, a in row:
                F[k, j] = a
        H = (F.T@F).astype(float)
        t = np.array([p[0] for p, _ in links])
        dis = np.abs(t[:, None]-t[None, :])
        check(np.all(H[dis > 1] == 0), 'time bandwidth')
        lo, hi = np.linalg.eigvalsh(H)[[0, -1]]
        check(lo*X*Y*(X+Y) >= 1-1e-10 and hi <= 24+1e-10, 'curl coercivity')
        for alpha in (0.03, 0.1, 0.25):
            wt = np.exp(alpha*t)
            A = (H * wt[:, None])/wt[None, :]
            shift = (A+A.T)/2-H
            check(np.max(np.abs(shift-H*(np.cosh(alpha*dis)-1))) < 1e-11, 'weight identity')
            check(np.max(abs(np.linalg.eigvalsh(shift))) <=
                  2*hi*(np.cosh(alpha)-1)+1e-11, 'weighted Hessian loss')
    return len(links)


def run():
    n = operators = coordinates = 0
    for dims in product(range(2, 6), repeat=4):
        dense = max(dims) <= 3 or dims in [(4, 2, 3, 4), (3, 4, 4, 3), (5, 2, 4, 2)]
        coordinates += geometry(dims, dense)
        n += 1
        operators += int(dense)
    return dict(boxes=n, reconstructed_coordinates=coordinates, weighted_matrices=3*operators,
                L_powers=powers(), scope='Exact axial reconstruction, exponents and finite Hessian tests.')


if __name__ == '__main__':
    parser = ArgumentParser(description=__doc__)
    parser.add_argument('--write', action='store_true')
    out = json.dumps(run(), sort_keys=True, indent=2)+'\n'
    if parser.parse_args().write:
        DATA.write_text(out)
    else:
        print(out, end='')
