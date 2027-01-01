#!/usr/bin/env python3
"""Exact finite checks for the Wilson box and variable collar estimates."""

import argparse
from collections import Counter
from fractions import Fraction as Q
from functools import lru_cache
from itertools import combinations, product
import json
from pathlib import Path

if not __debug__:
    raise RuntimeError("Run without -O to enable the certificate checks.")


AXES = range(4)
PLANES = tuple(combinations(AXES, 2))


def step(x, i, delta=1):
    return x[:i]+(x[i]+delta,)+x[i+1:]


def radius(x):
    return max(map(abs, x))


def sides(vertices):
    return zip(vertices, vertices[1:]+vertices[:1])


def edge(x, y):
    return (x, y) if x < y else (y, x)


def square(x, i, j):
    a, c = step(x, i), step(x, j)
    return x, a, step(a, j), c


def boundary_counts(r):
    return 64*r**3+16*r, 192*r**3+16*r, 192*r**3


def project(x, r):
    m = radius(x)
    assert (r+1)//2 <= m <= 2*r
    # floor(r*x/m + 1/2), including negative half-integers.
    p = tuple((2*r*v+m)//(2*m) for v in x)
    assert all(-m <= 2*(r*v-m*w) < m for v, w in zip(x, p))
    assert radius(p) == r and (m != r or p == x)
    return p


def join(p, q, r, jump=1):
    # Called only for the positive orientation. Reverse the whole path otherwise.
    assert any(a == b and abs(a) == r for a, b in zip(p, q))
    path = [p]
    for i in AXES:
        assert abs(q[i]-p[i]) <= jump
        for _ in range(abs(q[i]-p[i])):
            path.append(step(path[-1], i, 1 if q[i] > p[i] else -1))
            assert radius(path[-1]) == r
    assert path[-1] == q and len(path) <= 4*jump+1
    return tuple(path)


def fill(loop, r, jump=1):
    """Contract by coordinate clamps. Check each swept cell before counting it."""
    if not loop:
        return ()
    hull = [(min(row), max(row)) for row in zip(*loop)]
    assert all(b-a <= 2*jump and (a, b) != (-r, r) for a, b in hull)
    apex = tuple(b if b == r else a for a, b in hull)
    assert radius(apex) == r
    tiles = []
    for i, (a, b) in enumerate(hull):
        for _ in range(b-a):
            new = tuple(step(x, i, (x[i] < apex[i])-(x[i] > apex[i])) for x in loop)
            assert all(radius(x) == r for x in new)
            for (x, y), (u, v) in zip(sides(loop), sides(new)):
                cell = x, y, v, u
                if len(set(cell)) < 4:
                    # Includes a parallel sweep. Even as a noncommutative
                    # boundary word each such cell must cancel by backtracks.
                    stack = []
                    for w, z in sides(cell):
                        if w != z:
                            if stack and stack[-1] == (z, w):
                                stack.pop()
                            else:
                                stack.append((w, z))
                    assert not stack
                    continue
                dims = [j for j in AXES if x[j] != y[j]]
                assert len(dims) == 1 and dims[0] != i
                base = tuple(map(min, zip(*cell)))
                assert set(cell) == set(square(base, i, dims[0]))
                assert any(abs(base[j]) == r for j in AXES if j not in (i, dims[0]))
                assert all(lo <= w <= hi for (lo, hi), w in zip(hull, base))
                tiles.append(tuple(sorted(cell)))
            loop = new
    assert set(loop) == {apex} and len(tiles) <= 128*jump**2
    return tuple(tiles)


def weight(cell):
    return 1+sum((i+1)*v for i, v in enumerate(cell[0])) % 3


def annulus(r):
    image, fibers, paths = {}, Counter(), {}
    for x in product(range(-2*r, 2*r+1), repeat=4):
        if radius(x) >= r:
            image[x] = project(x, r)
            fibers[radius(x), image[x]] += 1
    nv, ne, nf = boundary_counts(r)
    assert len(set(image.values())) == nv and max(fibers.values()) <= 16
    pulls, powers = Counter(), {}
    for x, p in image.items():
        for i in AXES:
            y = step(x, i)
            if y not in image:
                continue
            path = join(p, image[y], r)
            paths[x, y] = path
            powers[x, y] = 2*r-max(radius(x), radius(y))
            if radius(x) == radius(y) == r:
                assert path == (x, y) and powers[x, y] == r
            if radius(x) == radius(y) == 2*r:
                assert powers[x, y] == 0
            pulls.update(edge(u, v) for u, v in zip(path, path[1:]))
    assert len(paths) == 4*(4*r)*(4*r+1)**3-4*(2*r)*(2*r-1)**3
    assert len(pulls) == ne and max(pulls.values()) <= 4*3**4*16*(r+1)

    # Scalar test data only. Boundary edge and face sizes are h/(d*r) and
    # g/(d*r^2). Check the quadratic summation with common denominator d^4 r^4.
    d = 2048
    multiplicity, uses = Counter(), Counter()
    nfaces = length = area = cost = 0
    contract = lru_cache(None)(lambda loop: fill(loop, r))
    for x in image:
        for i, j in PLANES:
            face = square(x, i, j)
            if not all(y in image for y in face):
                continue
            nfaces += 1
            loop, taper = [], []
            for a, b in sides(face):
                path = paths[edge(a, b)]
                if a > b:
                    path = path[::-1]
                assert path[0] == image[a] and path[-1] == image[b]
                loop.extend(path[:-1])
                taper.append(powers[edge(a, b)])
            assert 0 <= min(taper) <= max(taper) <= r and max(taper)-min(taper) <= 1
            assert len(loop) <= 16
            tiles = contract(tuple(loop))
            if min(taper) == r:
                assert tuple(loop) == face and tiles == (tuple(sorted(face)),)
            links = [edge(a, b) for a, b in sides(loop)]
            multiplicity.update(tiles)
            uses.update(links)
            length, area = max(length, len(loop)), max(area, len(tiles))
            g, h = list(map(weight, tiles)), list(map(weight, links))
            # (sum face sizes + sum link sizes / r + 4(sum link sizes)^2)^2
            local = (d*(sum(g)+sum(h))+4*sum(h)**2)**2
            assert local <= 3*(128*d*d*sum(u*u for u in g)
                               +16*d*d*sum(u*u for u in h)+16**4*sum(u**4 for u in h))
            cost += local
    assert nfaces == 6*(4*r)**2*(4*r+1)**2-6*(2*r)**2*(2*r-1)**2
    assert len(multiplicity) == nf and len(uses) == ne
    mf, me = max(multiplicity.values()), max(uses.values())
    assert mf <= 128*6*5**4*16*(r+1)
    assert all(uses[e] <= 6*pulls[e] for e in uses)
    energy = Q(sum(weight(f)**2 for f in multiplicity), d*d*r**4)
    second = Q(sum(weight(e)**2 for e in uses), d*d*r**2)
    fourth = Q(sum(weight(e)**4 for e in uses), d**4*r**4)
    assert r*energy <= 1 and fourth <= r*energy**2
    assert second**2 <= ne*fourth and second <= 15*r*r*energy
    bound = 3*(128*mf*energy+me*(16*second/r**2+16**4*fourth))
    assert Q(cost, d**4*r**4) <= bound <= 3*(128*mf+(240+16**4)*me)*energy
    return dict(vertices=len(image), edges=len(paths), faces=nfaces, boundary_edges=ne,
                boundary_faces=nf, max_preimages_per_radius=max(fibers.values()),
                max_path=max(map(len, paths.values()))-1, max_loop=length, max_tiles=area,
                max_edge_pulls=max(pulls.values()), max_face_uses=mf, max_link_uses=me,
                scalar_radius_times_energy=str(r*energy), scalar_cost=str(Q(cost, d**4*r**4)))


def dirichlet(n):
    """Recover every free link by a distinct triangular face equation."""
    interior = set(product(range(1, n), repeat=4))
    variable, active = set(), set()
    for x in product(range(n+1), repeat=4):
        for i in AXES:
            y = step(x, i)
            if x in interior or y in interior:
                variable.add((x, y))
        for i, j in PLANES:
            f = square(x, i, j)
            if interior.intersection(f):
                active.add(f)
    tree = {(step(y, 3, -1), y) for y in interior}
    free = variable-tree
    assert len(tree) == (n-1)**4 and tree <= variable
    assert len(free) == (3*n+1)*(n-1)**3 and len(active) == 6*n*n*(n-1)**2
    solved = set()
    for x, y in sorted(free, key=lambda e: (e[1][3], e[0][0])):
        i = next(i for i in AXES if x[i] != y[i])
        if i == 3:
            assert y[3] == n
            f = square(step(x, 0, -1), 0, 3)
        else:
            f = square(step(x, 3, -1), i, 3)
        active.remove(f)
        assert ({edge(a, b) for a, b in sides(f)} & free)-solved == {(x, y)}
        solved.add((x, y))
    assert solved == free
    return dict(tree=len(tree), free=len(free), pivot_faces=len(solved),
                variable_faces=len(active)+len(solved))


def shell_selection():
    # The four dyadic blocks are disjoint. Synthetic squared chords sum to 2A.
    start, blocks = 5, 4
    stop = start*2**blocks
    m = 2*stop+1
    shells = range(start, (m-3)//2+1)
    e = {r: Q(1+r % 5, r**2) for r in shells}
    action = sum(e.values())/2
    harmonic = sum(Q(1, r) for r in shells)
    best = min(shells, key=lambda r: r*e[r])
    assert harmonic >= Q(blocks, 2)
    assert best*e[best] <= 2*action/harmonic <= 4*action/blocks
    return dict(box_radius=m, first=start, last=stop-1, picked=best, blocks=blocks)


def variable_collar(r):
    """Sample both orientations of the radial collar and the cutoff on exact rationals."""
    result = {}
    for direction in (-1, 1):
        active = mixed = face_count = max_area = max_path = 0
        for index in range(420):
            # A deterministic mix of tangential and transverse squares, with
            # extra samples around corners and the far end of each annulus.
            normal = (index//6) % 4
            i, j = PLANES[index % len(PLANES)]
            depth = (index//24) % (r//8+2)
            if index % 13 == 0:
                depth = r//2 if direction < 0 else r
            radial = r+direction*depth
            x = [(k*19+index*index*7+index*(31+23*k)) % (2*radial)-radial for k in AXES]
            x[normal] = radial-(normal in (i, j)) if index % 5 else -radial
            if index % 3 == 1:
                x[(normal+1) % 4] = -radial
            face = square(tuple(x), i, j)
            if any(direction*(radius(y)-r) < 0 or radius(y) < (r+1)//2 for y in face):
                continue
            face_count += 1
            projected = {y: project(y, r) for y in face}
            loop, data = [], []
            for y, z in sides(face):
                u, v = edge(y, z)
                path = join(projected[u], projected[v], r, jump=2)
                max_path = max(max_path, len(path)-1)
                loop.extend((path if y == u else path[::-1])[:-1])
                d = max(abs(radius(u)-r), abs(radius(v)-r))
                h = min(Q(r, 8), 1+abs(projected[u][0])//5)
                a = max(Q(0), 1-Q(d)/h)
                if d == 0:
                    assert a == 1 and path == (u, v)
                if d == (r//2 if direction < 0 else r):
                    assert a == 0
                data.append((d, h, a))
            for (d, h, a), (t, k, w) in combinations(data, 2):
                assert abs(d-t) <= 1 and abs(h-k) <= 4
                assert min(h, k)*abs(a-w) <= abs(d-t)+abs(h-k)
            tiles = fill(tuple(loop), r, jump=2)
            max_area = max(max_area, len(tiles))
            if any(a for _, _, a in data):
                active += 1
                mixed += int(any(not a for _, _, a in data))
                for tile in tiles:
                    fheight = min(Q(r, 8), 1+abs(tile[0][0])//5)
                    assert depth <= fheight+5
        assert 0 < mixed < active < face_count
        result['inward' if direction < 0 else 'outward'] = dict(
            faces=face_count, active=active, mixed=mixed, max_tiles=max_area, max_path=max_path)
    return result


def axial_counts(l):
    rank = 0
    for d in range(2, 5):
        rank += (d-1)*l*l*(l+1)**(d-2)
        assert rank == d*l*(l+1)**(d-1)-(l+1)**d+1
    return rank


def scattered_cubes():
    """Two groups of growth rounds, including early and late mergers on a torus."""
    period = 8**50
    roots = [(0, 0, 0, 0), (period-19, 0, 0, 0),
             (0, 91, 0, 0), (0, 0, 21*8**4, 0),
             (0, 0, 0, 13*8**16), (period//3, 0, 0, 0)]

    def dist(x, y):
        return max(min(abs(a-b), period-abs(a-b)) for a, b in zip(x, y))

    def merge(boxes):
        while True:
            for i, j in combinations(range(len(boxes)), 2):
                x, r = boxes[i]
                y, t = boxes[j]
                if dist(x, y) <= r+t+3:
                    larger = r+2*t+3
                    assert dist(x, y)+t <= larger < period//10
                    boxes[i] = (x, larger)
                    del boxes[j]
                    break
            else:
                return boxes

    cubes = merge([(x, 10) for x in roots])
    groups = [[], []]
    excluded = []
    width = 2*len(roots)
    for step_index in range(2*width):
        after = merge([(x, 8*r) for x, r in cubes])
        if len(after) == len(cubes):
            for (x, r), (y, t) in combinations(cubes, 2):
                assert dist(x, y) > 8*(r+t)+3
            groups[step_index//width].append(cubes)
        else:
            excluded.append(step_index)
        cubes = after
    assert len(cubes) == 2
    assert all(len(g) >= width-len(roots)+1 for g in groups)
    assert min(excluded) < width <= max(excluded)
    pairs = 0
    for first, second in combinations(groups[0]+groups[1], 2):
        for x, r in first:
            # All possible first exterior tapers end by 6r. The worst-case
            # second inward taper is already identity inside its incoming cube.
            assert 6*r+2 <= 8*r
            assert sum(dist(x, y)+8*r <= t for y, t in second) == 1
            pairs += 1
    assert all(any(dist(x, y)+10 <= t for y, t in cubes) for x in roots)
    return dict(roots=len(roots), rounds_per_group=width, merger_rounds=excluded,
                usable=list(map(len, groups)), ancestry_checks=pairs, final=len(cubes))


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--write", action="store_true")
    args = parser.parse_args()
    record = dict(scope="Finite geometry, Dirichlet pivots and scalar arithmetic only.",
                  annuli={r: annulus(r) for r in (1, 2, 3)},
                  dirichlet={n: dirichlet(n) for n in (2, 3, 4, 5)},
                  scattered_cubes=scattered_cubes(),
                  variable_collar={r: variable_collar(r) for r in (16, 25, 43, 81)},
                  open_box_chords={l: axial_counts(l) for l in (1, 2, 3, 6, 20)},
                  shell_selection=shell_selection())
    result = json.dumps(record, sort_keys=True, allow_nan=False, indent=2)+"\n"
    if args.write:
        (Path(__file__).resolve().parents[1]/"data"/"wilson_box_extension.json").write_text(result)
    print(result, end="")
