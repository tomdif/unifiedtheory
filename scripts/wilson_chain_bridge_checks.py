"""Finite tests for Wilson path crossing, separated junctions and compression."""
import argparse
from collections import Counter, defaultdict
from itertools import product
import json
from math import log, pi, sqrt
from pathlib import Path

import numpy as np

if not __debug__:
    raise RuntimeError("Run with assertions enabled")

OUT = Path(__file__).resolve().parents[1] / "data/wilson_chain_bridge_checks.json"


def unit(x):
    return x / np.linalg.norm(x, axis=-1, keepdims=True)


def near(x, y, tol=1e-9):
    assert np.max(np.abs(np.asarray(x)-np.asarray(y))) < tol


def cross(counts, rng):
    # Test score differences for arbitrary input strings, including exact
    # degeneracies of the mean and the difference.
    for j in range(7):
        for _ in range(240):
            x, y = unit(rng.normal(size=(2, 4, 4)))
            if j in (1, 2):
                y[j] = x[j]
            if j in (3, 4):
                y[j-2] = -x[j-2]
            if j == 5:
                x[2], y[2] = x[1], y[1]
            if j == 6:
                x[:] = x[0]
                y[:] = -x
            m, q = (x+y)/2, (x-y)/2
            A, B = rng.normal(size=(2, 4))*3

            def score(z):
                return np.sum(z[:-1]*z[1:]) + A@z[1] + B@z[2]

            w1 = np.linalg.svd([q[1], m[1], m[2]], full_matrices=True)[2][-1]
            proj = w1.copy()
            if q[2]@q[2] > 0:
                proj -= (proj@unit(q[2]))*unit(q[2])
            if np.linalg.norm(proj) > 1e-8:
                w2 = unit(proj)
            else:
                w2 = np.linalg.svd([q[2], m[2]], full_matrices=True)[2][-1]
            l1, l2 = map(np.linalg.norm, q[1:3])
            assert l1*l2*(w1@w2) >= q[1]@q[2]-1e-10
            avg = 0.
            for sign in (-1, 1):
                p = np.array([q[0], q[1]/2+sign*sqrt(3)*l1*w1/2,
                              -q[2]/2+sign*sqrt(3)*l2*w2/2, -q[3]])
                z, t = m+p, m-p
                near(np.linalg.norm([z, t], axis=-1), 1)
                near([z[0], t[0], z[3], t[3]], [x[0], y[0], y[3], x[3]])
                avg += (score(z)+score(t))/2
            loss = score(x)+score(y)-avg
            assert loss <= 3+1e-9
            if j == 6:
                near(loss, 3)
                counts["sharp_examples"] += 1
            counts["paired_strings"] += 1


def ratios(counts, rng):
    # Discrete positive kernels exercise the normalization and splice
    # calculations independently of the estimates on continuous spins.
    for n in (2, 3, 6, 10):
        for _ in range(50):
            a = np.exp(rng.normal(size=(n, n)))
            k = np.max(a[:, None, :, None]*a[None, :, None, :] /
                       (a[:, None, None, :]*a[None, :, :, None]))
            eta = (sqrt(k)-1)/(sqrt(k)+1)
            joint = np.exp(rng.normal(size=(n, 1)))*a*np.exp(rng.normal(size=n))
            joint /= joint.sum()
            prod = joint.sum(1)[:, None]*joint.sum(0)
            assert np.max(prod/joint) <= k+1e-10
            t = joint/joint.sum(1)[:, None]
            for power in range(1, 6):
                m = np.linalg.matrix_power(t, power)
                tv = np.abs(m[None, :, :]-m[:, None, :]).sum(-1).max()/2
                assert tv <= eta**power+1e-10
                counts["row_contractions"] += 1
            counts["splice_bounds"] += 1


def compress(counts, rng):
    # Q is an isometric inclusion of the retained space, J its complement.
    for n in (4, 8, 18):
        for k in range(1, n):
            for _ in range(8):
                orth = np.linalg.qr(rng.normal(size=(n, n)))[0]
                q, j = orth[:, :k], orth[:, k:]
                m = rng.normal(size=(n-2, n))
                a = m.T@m
                b = q.T@a@q - q.T@a@j@np.linalg.solve(
                    np.eye(n-k)+j.T@a@j, j.T@a@q)
                near(np.linalg.inv(np.eye(k)+b), q.T@np.linalg.solve(np.eye(n)+a, q))
                assert np.linalg.eigvalsh(b).min() > -1e-10
                h = unit(rng.normal(size=n))
                g = q.T@h
                r = np.linalg.norm(j.T@h)
                assert g@b@g <= h@a@h+r*r+1e-10
                d = h@a@np.linalg.solve(np.eye(n)+a, h)
                dp = g@b@np.linalg.solve(np.eye(k)+b, g)
                assert abs(d-dp) <= 2*r+1e-10
                counts["resolvent_compressions"] += 1


def shifted(x, i, d=1):
    return tuple(a+d*(i == j) for j, a in enumerate(x))


def network(counts, h, side):
    # The finite drawing uses open boundaries, with ample padding available
    # before periodic extension. Coordinates 0,1,2,3 correspond to x,y,z,t.
    links, intended = set(), set()
    spacing = 8*h

    def wire(path):
        links.update(path)
        intended.update(frozenset([a, b]) for a, b in zip(path, path[1:]))

    for grid in product(range(side), repeat=4):
        x, y, z, t = base = tuple(spacing*a for a in grid)
        corners = [(x+i*2*h, y+j*2*h, z, t)
                   for i, j in ((1, 1), (-1, 1), (-1, -1), (1, -1), (1, 1))]
        for a, b in zip(corners, corners[1:]):
            axis = next(i for i in (0, 1) if a[i] != b[i])
            s = 1 if b[axis] > a[axis] else -1
            wire([(shifted(a, axis, s*i), 3) for i in range(4*h+1)])
        for axis in range(4):
            if grid[axis]+1 >= side:
                continue
            if axis < 2:
                wire([(shifted(base, axis, i), 3) for i in range(2*h, 6*h+1)])
            else:
                u = x+(-1)**grid[axis]*h
                p = (u, y+(2 if axis == 2 else -2)*h, z, t)
                end = shifted(p, axis, spacing)
                if axis == 2:
                    wire([(shifted(p, axis, i), 3) for i in range(spacing+1)])
                else:
                    wire([(p, 3)]+[(shifted(p, axis, i), 2)
                                    for i in range(1, spacing+1)]+[(end, 3)])
    # Independently list every positive plaquette incident on a free link.
    faces = defaultdict(set)
    for p, i in links:
        for j in range(4):
            if i != j:
                for q in (p, shifted(p, j, -1)):
                    faces[q, min(i, j), max(i, j)].add((p, i))
    assert sum(map(len, faces.values())) == 6*len(links)
    assert max(map(len, faces.values())) == 2
    actual = [frozenset(f) for f in faces.values() if len(f) == 2]
    assert len(actual) == len(intended) and set(actual) == intended
    adj = defaultdict(set)
    for e in actual:
        i, j = tuple(e)
        adj[i].add(j)
        adj[j].add(i)
    assert set(adj) == links
    reached = set()
    stack = [next(iter(links))]
    while stack:
        v = stack.pop()
        if v not in reached:
            reached.add(v)
            stack.extend(adj[v]-reached)
    assert reached == links
    branches = {v for v in links if len(adj[v]) == 3}
    assert all(2 <= len(adj[v]) <= 3 for v in links)
    assert len(branches) == 8*side**3*(side-1)
    lengths = []
    for v in branches:
        for u in adj[v]:
            prev, curr, length = v, u, 1
            while curr not in branches:
                prev, curr = curr, next(iter(adj[curr]-{prev}))
                length += 1
            lengths.append(length)
    assert min(lengths) >= h
    assert sum(lengths) == 2*len(actual)
    counts["incident_plaquettes"] += len(faces)
    return dict(links=len(links), interactions=len(actual), junctions=len(branches),
                min_wire=min(lengths), cycles=len(actual)-len(links)+1,
                grid_side=side, port_unit=h)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--write", action="store_true")
    args = parser.parse_args()
    counts = Counter()
    rng = np.random.default_rng(30122606)
    cross(counts, rng)
    ratios(counts, rng)
    compress(counts, rng)
    grids = [network(counts, h, s) for h, s in ((3, 2), (5, 3), (6, 4))]
    out = {"counts": counts, "four_dimensional_networks": grids,
           "powers_at_example_schedule": {
               str(j): round(-2+j*11/(3*pi**2), 10) for j in (3, 4.5, 5)},
           "scope": "Finite geometry and algebra. No continuum or analytic certification."}
    record = json.dumps(out, sort_keys=True, indent=2)+"\n"
    if args.write:
        OUT.write_text(record)
    assert OUT.read_text() == record
    print(record, end="")


if __name__ == "__main__":
    main()
