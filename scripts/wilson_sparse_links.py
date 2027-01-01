#!/usr/bin/env python3
"""Finite cycle, curl and SU(2) checks for WILSON_SPARSE_LINKS.md."""
import argparse
from collections import Counter, defaultdict
from itertools import combinations, product
import json
import math
from pathlib import Path

import numpy as np

if not __debug__:
    raise RuntimeError("Run without -O to enable the certificate checks.")


def step(v, axis, shift=1):
    return v[:axis]+(v[axis]+shift,)+v[axis+1:]


def square(f):
    v, i, j = f
    return [(v, i), (step(v, i), j), (step(v, j), i), (v, j)]


def graphs():
    """All links have interior transverse coordinates in the indicated box."""
    a = (1, 1, 1, 1)
    for mask in range(1, 16):
        yield 3, [e for i, e in enumerate(square((a, 0, 1))) if mask >> i & 1]
    # Separated cycles, a disconnected path, and a cycle with pendant stems.
    yield 4, square((a, 0, 1))+square(((1, 1, 2, 3), 1, 2))
    yield 4, square((a, 0, 1))+[((1, 2, 3, 3), 0), ((2, 2, 3, 3), 1)]
    yield 5, square(((2, 1, 1, 1), 0, 1))+[((1, 1, 1, 1), 0), ((3, 1, 1, 1), 0)]
    # A long cycle enclosing multiple elementary squares.
    yield 5, [((x, y, 2, 3), 0) for x in range(1, 4) for y in (1, 4)] + [
              ((y, x, 2, 3), 1) for x in range(1, 4) for y in (1, 4)]
    cube = [(v, i) for v in product((1, 2), repeat=4) for i in range(4) if v[i] == 1]
    yield 3, cube
    for i, j in combinations(range(4), 2):
        yield 3, [e for e in cube if e[1] in (i, j)]
    for mask in range(1, 17):
        yield 3, [e for k, e in enumerate(cube) if (mask*(k+1)+k*k) % 17 < 10]


def forest(edges):
    """Return parent traversals, component bounds and a fundamental cycle basis."""
    adj = defaultdict(list)
    for j, (v, axis) in enumerate(edges):
        u = step(v, axis)
        adj[v].append((u, j, 1))
        adj[u].append((v, j, -1))
    paths, boxes = {}, {}
    order, roots, tree = [], [], set()
    for root in sorted(adj):
        if root in paths:
            continue
        roots.append(root)
        paths[root] = np.zeros(len(edges), dtype=int)
        component = [root]
        for v in component:
            for u, j, sign in adj[v]:
                if u not in paths:
                    paths[u] = paths[v].copy()
                    paths[u][j] += sign
                    order.append((v, u, j, sign))
                    tree.add(j)
                    component.append(u)
        lower = tuple(map(min, zip(*component)))
        span = max(max(c)-min(c) for c in zip(*component))
        for v in component:
            boxes[v] = (lower, span)

    chords = sorted(set(range(len(edges)))-tree)
    cycles = np.zeros((len(chords), len(edges)), dtype=int)
    for i, j in enumerate(chords):
        v, axis = edges[j]
        cycles[i] = paths[v]-paths[step(v, axis)]
        cycles[i, j] += 1
    assert len(chords) == len(edges)-len(adj)+len(roots)
    assert np.array_equal(cycles[:, chords], np.eye(len(chords), dtype=int))
    return roots, order, boxes, chords, cycles


def curl_check(L, edges, boxes, cycles, H, counts):
    # Sort the extra final edge into the increasing coordinate path from the
    # component's lower corner. Each swap adds a negative oriented square.
    faces = set()
    swaps = []
    for v, i in edges:
        lower, span = boxes[v]
        assert all(0 < c < L for u in (v, step(v, i)) for c in u)
        for j in range(4):
            if i != j:
                faces.update((x, min(i, j), max(i, j)) for x in (v, step(v, j, -1)))
        tail, used = v, []
        for j in range(3, i, -1):
            while tail[j] > lower[j]:
                tail = step(tail, j, -1)
                used.append((tail, i, j))
        assert len(set(used)) == len(used) <= 4*span
        faces.update(used)
        swaps.append(used)
    faces = sorted(faces)
    # Keep every face hit by the selected links, even outside their component.
    # Auxiliary edges here are unrestricted, so both tree gauges are covered.
    extra = sorted({e for f in faces for e in square(f)}-set(edges))
    index = {e: i for i, e in enumerate(edges+extra)}
    D = np.zeros((len(faces), len(index)), dtype=int)
    for i, f in enumerate(faces):
        for e, sign in zip(square(f), (1, 1, -1, -1)):
            D[i, index[e]] = sign
    assert np.all(np.abs(D[:, :len(edges)]).sum(axis=0) == 6)
    A = np.zeros((len(edges), len(faces)), dtype=int)
    for j, cells in enumerate(swaps):
        for f in cells:
            A[j, faces.index(f)] = -1

    # Identity for arbitrary edge potentials, before choosing a tree gauge.
    F = np.pad(cycles, ((0, 0), (0, len(extra))))
    assert np.array_equal((cycles @ A) @ D, F)
    vertices = sorted({v for v, _ in edges} | {step(*e) for e in edges})
    gradient = np.zeros((len(edges), len(vertices)), dtype=int)
    for j, (v, i) in enumerate(edges):
        gradient[j, vertices.index(v)] = -1
        gradient[j, vertices.index(step(v, i))] = 1
    assert not (cycles @ gradient).any()
    # Compare two additive gauges on a zero-boundary full box cochain. The
    # first tree uses sorted paths from the origin. The second fixes the
    # incoming fourth-axis links at interior vertices only.
    def potential(v, i):
        if any(c in (0, L) for j, c in enumerate(v) if i != j):
            return 0
        return 1 + 7*i + sum((j+1)*(i+1)**j*c for j, c in enumerate(v))

    def rooted(v):
        return sum(potential(v[:i]+(a,)+(0,)*(3-i), i)
                   for i in range(4) for a in range(v[i]))

    def dirichlet(v):
        if min(v) == 0 or max(v) == L:
            return 0
        return sum(potential(v[:3]+(a,), 3) for a in range(v[3]))

    raw = np.array([potential(v, i) for v, i in index], dtype=int)
    for phi in (rooted, dirichlet):
        gauged = raw+np.array([phi(v)-phi(step(v, i)) for v, i in index], dtype=int)
        assert np.array_equal(D @ gauged, D @ raw)
        assert np.array_equal(F @ gauged, F @ raw)
        assert np.allclose(H @ gauged[:len(edges)], H @ A @ (D @ raw),
                           atol=1e-10, rtol=0)
        counts["box_gauge_comparisons"] += 1

    if len(H):
        B = H @ A
        right = D[:, :len(edges)] @ H.T
        assert np.allclose(B @ right, np.eye(len(H)), atol=1e-12, rtol=0)
        assert np.linalg.norm(right, 2) <= 4+1e-12
        # The right inverse lies in the Dirichlet curl range. Projecting to
        # its smaller range already gives the 1/16 lower covariance bound.
        U = np.linalg.qr(right, mode="reduced")[0]
        probe = B @ U
        assert np.linalg.eigvalsh(probe @ probe.T)[0] >= 1/16-1e-12
        assert np.sum(B*B) <= sum(4*boxes[v][1] for v, _ in edges)+1e-10
        counts["right_inverses"] += 1
    counts["sorted_edges"] += len(edges)
    counts["square_swaps"] += sum(map(len, swaps))


# Unit quaternions in scalar-first order, without commuting adjacent factors.
def mul(x, y):
    a, b, c, d = x
    p, q, r, s = y
    return np.array((a*p-b*q-c*r-d*s, a*q+b*p+c*s-d*r,
                     a*r-b*s+c*p+d*q, a*s+b*r-c*q+d*p))


def inv(x):
    return x*np.array((1., -1., -1., -1.))


def qexp(x):
    t = math.sqrt(x @ x)
    return np.r_[math.cos(t), x*(math.sin(t)/t if t else 1)]


def qlog(x):
    assert x[0] > .9
    t = math.sqrt(x[1:] @ x[1:])
    return x[1:]*(math.atan2(t, x[0])/t if t else 1)


def group_check(edges, roots, order, chords, H, rng, counts):
    identity = np.array((1., 0., 0., 0.))

    def canonical(U):
        g = {root: identity for root in roots}
        source = {root: root for root in roots}
        for v, u, j, sign in order:
            g[u] = mul(g[v], U[j] if sign > 0 else inv(U[j]))
            source[u] = source[v]
        fixed = np.array([mul(mul(g[v], U[i]), inv(g[step(v, a)]))
                          for i, (v, a) in enumerate(edges)])
        for _, _, j, _ in order:
            assert np.linalg.norm(fixed[j]-identity) < 1e-12
        return fixed, source

    def coordinates(x):
        fixed, _ = canonical([qexp(v) for v in x])
        return H @ np.array([qlog(v) for v in fixed])

    x = rng.uniform(-1, 1, (len(edges), 3))
    scale = .02
    links = [qexp(scale*v) for v in x]
    fixed, source = canonical(links)
    logs = np.array([qlog(v) for v in fixed])
    if chords:
        assert np.linalg.norm(mul(*links[:2])-mul(*links[:2][::-1])) > 1e-10
        # Restriction to nonforest coordinates recovers the canonical representative.
        recovered = np.linalg.solve(H[:, chords], H @ logs)
        assert np.max(abs(np.array([qexp(v) for v in recovered])-fixed[chords])) < 1e-11
        counts["recovered_chords"] += len(chords)

    # A general vertex rotation acts by the same root conjugation throughout
    # its component, even when the measured links do not commute.
    rotation = {v: qexp(rng.normal(size=3)) for v in source}
    changed = [mul(mul(rotation[v], links[i]), inv(rotation[step(v, a)]))
               for i, (v, a) in enumerate(edges)]
    after, _ = canonical(changed)
    for i, (v, _) in enumerate(edges):
        r = rotation[source[v]]
        assert np.linalg.norm(after[i]-mul(mul(r, fixed[i]), inv(r))) < 1e-11
    counts["rotated_edges"] += len(edges)

    if not chords:
        assert (H @ logs).shape == (0, 3)
        return
    # Test the derivative along general variations and along d H^T directions.
    h = 1e-6
    for direction in (x, H.T @ rng.normal(size=(len(chords), 3))):
        derivative = (coordinates(h*direction)-coordinates(-h*direction))/(2*h)
        assert np.linalg.norm(derivative-H @ direction) < 1e-8
        counts["derivatives_at_identity"] += 1
    # Uniform Taylor remainder and its derivative on a small neighborhood.
    u = scale*x
    e = coordinates(u)-H @ u
    cap = np.linalg.norm(u, axis=1).sum()
    assert np.linalg.norm(e) <= 8*math.sqrt(len(edges))*cap**2
    if len(chords) <= 3:
        # On right inverse directions the corrected map is v -> F(u+H^T v).
        value = H @ u+e
        assert np.linalg.norm(H @ (u+H.T @ e)-value) < 1e-12
        jac = []
        for probe in np.eye(3*len(chords)):
            increment = h*(H.T @ probe.reshape(-1, 3))
            column = (coordinates(u+increment)-coordinates(u-increment))/(2*h)
            jac.append(column.ravel())
        jac = np.array(jac).T
        defect = np.linalg.norm(jac-np.eye(len(jac)), 2)
        sign, logdet = np.linalg.slogdet(jac)
        assert sign > 0 and defect < .5
        assert abs(logdet) <= 2*len(jac)*defect+1e-10
        counts["change_of_variables_jacobians"] += 1


def verify():
    counts = Counter()
    rng = np.random.default_rng(412390)
    for L, graph in graphs():
        assert len(set(graph)) == len(graph) > 0
        counts["graphs"] += 1
        for edges in (graph, graph[::-1]):
            roots, order, boxes, chords, cycles = forest(edges)
            H = np.linalg.qr(cycles.T, mode="reduced")[0].T
            assert np.allclose(H @ H.T, np.eye(len(chords)), atol=1e-12, rtol=0)
            counts["cyclic_cases" if chords else "forest_cases"] += 1
            counts["disconnected_cases"] += int(len(roots) > 1)
            curl_check(L, edges, boxes, cycles, H, counts)
            group_check(edges, roots, order, chords, H, rng, counts)
    assert all(counts[k] for k in ("cyclic_cases", "forest_cases", "disconnected_cases"))
    return dict(scope="Finite graph identities and SU(2) coordinate checks only.",
                checks=dict(counts))


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--write", action="store_true")
    args = parser.parse_args()
    result = json.dumps(verify(), indent=2, sort_keys=True, allow_nan=False)+"\n"
    if args.write:
        (Path(__file__).resolve().parents[1]/"data"/"wilson_sparse_links.json").write_text(result)
    print(result, end="")
