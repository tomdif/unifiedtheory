#!/usr/bin/env python3
"""Independent finite checks for WILSON_CONDITIONAL_LINK and the patch gauge identity."""
from fractions import Fraction as Q
from itertools import combinations, product
import json
from random import Random

import numpy as np
from scipy.sparse import coo_matrix
from scipy.sparse.linalg import lsmr, splu


def check(ok, message):
    if not ok:
        raise ValueError(message)


def step(x, i, sign=1):
    return tuple(t+sign*(k == i) for k, t in enumerate(x))


def complex4(length):
    vertices = {x: j for j, x in enumerate(product(range(1, length), repeat=4))}
    edges = {}
    grad, curl = [], []
    faces = 0
    for x in product(range(length+1), repeat=4):
        for i in range(4):
            y = step(x, i)
            if x in vertices or y in vertices:
                k = len(edges)
                edges[x, i] = k
                for z, value in [(x, -1), (y, 1)]:
                    if z in vertices:
                        grad.append((k, vertices[z], value))
        for i, j in combinations(range(4), 2):
            if max(x[i], x[j]) == length:
                continue
            for edge, value in [((x, i), 1), ((step(x, i), j), 1),
                                ((step(x, j), i), -1), ((x, j), -1)]:
                curl.append((faces, edge, value))
            faces += 1
    check(len(edges) == 4*length*(length-1)**3, 'edge count')
    check(faces == 6*length**2*(length+1)**2, 'face count')

    def incidence(triples, m, n):
        rows, cols, values = zip(*triples)
        return coo_matrix((values, (rows, cols)), shape=(m, n), dtype=float).tocsr()

    d0 = incidence(grad, len(edges), len(vertices))
    d1 = incidence(((i, edges[e], a) for i, e, a in curl if e in edges),
                   faces, len(edges))
    check((d1 @ d0).nnz == 0, 'curl of a gradient')
    return vertices, edges, d0, d1


def cycles(pins, e, edges):
    # Use a forest in the observed graph only. The new chord is always last.
    graph = {}
    rows = []
    for k in sorted(pins)+[e]:
        x, i = edges[k]
        y = step(x, i)
        seen = {y: None}
        queue = [y]
        for w in queue:
            for z, edge, s in graph.get(w, []):
                if z not in seen:
                    seen[z] = w, edge, s
                    queue.append(z)
        if x in seen:
            row = np.zeros(len(edges))
            row[k] = 1.
            while x != y:
                x, j, s = seen[x]
                row[j] = s
            rows.append(row)
        else:
            check(k != e, 'missing detour')
            graph.setdefault(x, []).append((y, k, 1))
            graph.setdefault(y, []).append((x, k, -1))
    return np.stack(rows)


def models(length):
    vertices, edge_ids, d0, d1 = complex4(length)
    edge = list(edge_ids)
    hodge = (d1.T @ d1+d0 @ d0.T).tocsc()
    inverse = splu(hodge)
    m = length//2
    origin = (m,)*4
    spatial = [k for k, (x, i) in enumerate(edge) if i < 3 and x[-1] == m
               and x in vertices and step(x, i) in vertices]
    invisible = {edge_ids[step(origin, i, -1), i] for i in (1, 2)}
    k_other = edge_ids[step(step(origin, 1, -1), 0), 1]
    results = []
    for i in (1, 2):
        e = edge_ids[step(origin, i, -1), i]
        for kind in ('sweep', 'last', 'holes'):
            pins = set(spatial)-{e}
            if kind == 'sweep':
                pins = {k for k in pins if (step(*edge[k]), edge[k][1]) < (origin, i)}
                check(len(pins & invisible) == i-1, 'incoming order')
            if kind == 'holes':
                pins = {k for k in pins if edge[k][1] != i or
                        (sum(edge[k][0])-sum(edge[e][0])) % 2}
                if i == 1:
                    check(k_other in pins, 'wrong parity')
            a = cycles(pins, e, edge)
            check(np.max(np.abs(a @ d0)) == 0., 'cycle divergence')
            check(np.sum(np.abs(a[:, e])) == a[-1, e] == 1, 'new chord')
            # Gaussian conditional variance from the full box via the Hodge Green matrix.
            cov = a @ inverse.solve(a.T.copy())
            target = a[:, e]
            weights = np.linalg.solve(cov, target)
            c = weights[-1]
            var = cov[-1, -1]
            if len(target) > 1:
                var -= cov[-1, :-1] @ np.linalg.solve(cov[:-1, :-1], cov[:-1, -1])
            check(abs(var*c-1) < 1e-9, 'posterior variance')
            current = a.T @ weights
            w = d1 @ inverse.solve(current)
            check(np.max(np.abs(d1.T @ w-current)) < 1e-9, 'dual current')
            check(abs(w @ w-c) < 1e-9 and 1 <= c <= 6, 'energy identity')
            # Solve the independent pinned least-squares problem in edge coordinates.
            free = sorted(set(range(len(edge)))-pins-{e})
            v = np.zeros(len(edge))
            v[e] = 1.
            v[free] = lsmr(d1[:, free], -(d1 @ v), atol=1e-13, btol=1e-13)[0]
            check(np.linalg.norm(d1 @ v-w) < 1e-8, 'Dirichlet minimizer')
            # Force support down to the central cube and test the exact price difference.
            small = [k for k in free if all(1 < t < length-1 for t in edge[k][0])
                     or all(1 < t < length-1 for t in step(*edge[k]))]
            v[free] = 0
            if small:
                v[small] = lsmr(d1[:, small], -(d1 @ v), atol=1e-13, btol=1e-13)[0]
            z = d1 @ v
            check(abs((z-w) @ (z-w) - (z @ z-c)) < 1e-9, 'supported variation')
            results.append(dict(geometry=kind, incoming=i+1, cycles=len(a),
                                capacity=round(float(c), 9), local=round(float(z @ z), 9)))
    return results

def gauge_identity():
    # Second-order imaginary coefficients in the quaternion product.
    rng = Random(221226)

    def vec():
        return np.array([rng.randrange(-8, 9) for _ in range(3)], dtype=np.int64)

    def quadratic(word):
        return sum(np.cross(a, b) for a, b in combinations(word, 2))

    for _ in range(128):
        y = [vec() for _ in range(4)]
        phi = [vec() for _ in range(4)]
        triples = [(-phi[i], y[i], phi[(i+1) % 4]) for i in range(4)]
        actual = quadratic([sum(t) for t in triples])+sum(map(quadratic, triples))
        expected = quadratic(y)-2*np.cross(phi[0], sum(y))
        check(np.array_equal(actual, expected), 'quaternion gauge differentiation')
    return 128


def common_cubic():
    rng = Random(122126)
    rotations = [(1, 1, 1), (1, -1, -1), (-1, 1, -1), (-1, -1, 1)]

    def fields():
        return np.array([[rng.randint(-5, 5) for _ in range(3)] for _ in range(4)],
                        dtype=np.int64)

    def cubic(word):
        curl = sum(word)
        quad = sum(np.cross(a, b) for a, b in combinations(word, 2))
        return int(curl @ quad)

    nonzero = 0
    for _ in range(128):
        y = fields()
        common = cubic(y)
        nonzero += int(common != 0)
        for boundary in [fields(), fields()]:
            lhs = sum(cubic(boundary+y*rotation)-cubic(boundary) for rotation in rotations)
            check(lhs == 4*common, 'common cubic after color averaging')
        length = rng.randint(3, 4096)
        radius = rng.randint(1, length)
        b = rng.randint(length**10, length**20)
        delta = Q((radius+1)**4, length**4)
        d2 = Q(length**6, b)
        check((delta+d2)**2 <= 4*delta**2, 'squared shift budget')
    check(nonzero > 90, 'degenerate cubic test')
    return dict(boundary_pairs=128, nonzero_common=nonzero, scale_checks=128)


def subsets():
    # Complete positive transfers on four-bit cuts. Check every subset of
    # positions, including nonconsecutive ones, on eight restricted laws.
    rng = np.random.default_rng(220126)
    x = np.arange(16)

    def increments(law):
        rows = []
        for size in (8, 4, 2, 1):
            # The histories are the most significant bits, before / after
            # disclosing the current bit. The column retains the other cut.
            def mass(width):
                return law.reshape(-1, width, len(x)).sum(1)[x//width]

            after, before = mass(size), mass(2*size)
            conditional = after/before
            unpinned = after.sum(1)/before.sum(1)
            rows.append(np.log(conditional/unpinned[:, None]))
        return np.stack(rows)

    trials = 0
    for strength in (0., .001, .03, .15):
        for _ in range(2):
            a = rng.random((16, 24))
            kernel = a @ a.T + np.diag(10*rng.random(16))
            kernel /= np.linalg.eigvalsh(kernel)[-1]
            trace2 = np.sum(kernel**2)
            original = kernel**2/trace2
            v = rng.random((16, 16))
            r = 1-strength*(v+v.T)/2
            restricted = original*r**2
            mass = restricted.sum()
            restricted /= mass
            eps = np.sqrt(np.sum(original*(1-r)**2))
            d = -np.log1p(-2*eps**2)
            i, j = increments(original), increments(restricted)
            raw = (original*i).sum(axis=(1, 2))
            fit = (restricted*j).sum(axis=(1, 2))
            B = np.trace(kernel)
            check(sum(abs(raw-fit)) <= 2*d+4*eps*np.sqrt(
                4*np.log(B)+18*B**(2/3))/(1-eps)**2+1e-11, 'all increments')
            for m in product((False, True), repeat=4):
                mask = np.array(m)
                s = i[mask].sum(axis=0)
                b = max(0., raw[mask].sum())
                check(abs(np.sum(original*np.exp(-s))-1) < 1e-11, 'hybrid law')
                check(np.sum(original*np.exp(s/3)) <= B**(2/3)+1e-11, 'hybrid tail')
                y = np.sum(restricted*s)
                check(abs(fit[mask].sum()-y) <= d+1e-11, 'subset penalty')
                cost = (b+2*eps*np.sqrt(2*b))/(1-eps)**2
                check(np.log(trace2) <= fit[~mask].sum()+2*d+cost+1e-11, 'subset seed')
                trials += 1
    return trials


def shells():
    rng = Random(231226)
    q = Q(3, 4)
    count = 0
    for c in [1, 2, 5, 16, 50, 256]:
        k = 3
        while c*q**k > Q(1, 2):
            k += 1
        for _ in range(12):
            masses = [Q(rng.randrange(1, 10)) for _ in range(3*k)]
            past = sum(q**(k-j)*masses[j] for j in range(k))
            drop = sum(masses[k:2*k])
            # Saturate the constraint on the tail beyond the next block.
            tail = c*(past+drop)/(1-c*q**k)
            next_past = sum(q**(2*k-j)*masses[j] for j in range(2*k))
            check(tail <= c*(past+drop)+tail/2, 'far tail absorption')
            check(next_past <= q*(past+drop), 'past recurrence')
            factor = 1-Q(1, 4*(1+2*c))
            check(tail+next_past <= factor*(past+drop+tail), 'shell contraction')
            count += 1
    return count


if __name__ == '__main__':
    print(json.dumps(dict(boxes={str(n): models(n) for n in (4, 5)},
                          exact_gauge_identities=gauge_identity(), exact_shells=shells(),
                          cubic=common_cubic(), subset_checks=subsets()),
                     indent=2, sort_keys=True))
