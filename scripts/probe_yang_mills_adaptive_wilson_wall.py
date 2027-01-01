"""Finite geometry, stopping-law and nonabelian surgery checks for Wilson walls."""

from collections import defaultdict
from itertools import product
from math import cos, isclose, pi, sin, sqrt
from random import Random


def distance(x, y, side):
    return sum(min(abs(a - b), side - abs(a - b)) for a, b in zip(x, y))


def build_wall(sites, side, bad, depth):
    heights = dict.fromkeys(sites, 0)
    queried = set()
    while True:
        for x in sites:
            key = (x, heights[x])
            queried.add(key)
            if key in bad:
                break
        else:
            return heights, queried
        level = heights[x] + 1
        if level == depth:
            return None, queried
        heights = {y: max(h, level - distance(x, y, side)) for y, h in heights.items()}


def check_minimality():
    # Exhaust all 512 bad-site patterns and every candidate on this circle.
    side, depth = 3, 3
    sites = list(product(range(side), repeat=1))
    marks = list(product(sites, range(depth)))
    candidates = [
        h for h in product(range(depth), repeat=side)
        if all(abs(h[j] - h[(j + 1) % side]) <= 1 for j in range(side))
    ]
    for mask in range(1 << len(marks)):
        bad = {key for j, key in enumerate(marks) if mask & (1 << j)}
        result, queried = build_wall(sites, side, bad, depth)
        allowed = [h for h in candidates if all((x, k) not in bad for x, k in zip(sites, h))]
        assert bool(allowed) == (result is not None)
        if allowed:
            assert all(result[x] == min(h[j] for h in allowed) for j, x in enumerate(sites))
            assert all(k <= result[x] for x, k in queried)
            above = {key for key in marks if key[1] > result[key[0]]}
            assert build_wall(sites, side, bad ^ above, depth)[0] == result
    print("512 obstacle patterns: least feasible wall and stopping measurability checked.")


def cube_links(base, side):
    for axis in range(4):
        for offsets in product(range(2), repeat=3):
            bits = iter(offsets)
            vertex = [x + (0 if i == axis else next(bits)) for i, x in enumerate(base)]
            yield tuple(x % side if i < 3 else x for i, x in enumerate(vertex)), axis


def check_incidence():
    side, radius = 3, 2
    sites = list(product(range(side), repeat=3))
    rng = Random(503)
    for trial in range(8):
        if trial == 0:
            heights = {x: distance(x, sites[0], side) for x in sites}
        else:
            bad = {(x, j) for x in sites for j in range(8) if rng.random() < 0.18}
            heights, _ = build_wall(sites, side, bad, 8)
            assert heights is not None
        regions = defaultdict(set)
        for x in sites:
            for tick in range(-radius - 2, max(heights.values()) + radius + 3):
                offset = tick - heights[x]
                region = "past" if offset < -radius else "future" if offset > radius else "wall"
                regions[region].update(cube_links((*x, tick), side))
        assert not ((regions["past"] - regions["wall"]) & (regions["future"] - regions["wall"]))
        # Every temporal plaquette needed to pull a recorded spatial edge
        # to the canonical height belongs to at least one recorded cube.
        for v, axis in regions["wall"]:
            if axis == 3:
                continue
            base = v[:3]
            possible_columns = [
                x for x in sites
                if x[axis] == base[axis]
                and all((base[j] - x[j]) % side in (0, 1) for j in range(3) if j != axis)
            ]
            for tick in range(min(v[3], heights[base]), max(v[3], heights[base])):
                assert any(abs(tick - heights[x]) <= radius for x in possible_columns)
    print("Eight nonflat four-dimensional collars: edge separation and vertical strips checked.")


def check_stopped_gram():
    transfer = [[0.82, 0.18], [0.18, 0.82]]
    weights = defaultdict(lambda: [0.0, 0.0, 0.0])
    gram = bad = 0.0
    for path in product(range(2), repeat=4):
        prob = 0.5
        for left, right in zip(path, path[1:]):
            prob *= transfer[left][right]
        first, last = 1 - 2 * path[0], 1 - 2 * path[-1]
        record = next((j for j in (1, 2) if path[j] == 0), None)
        if record is None:
            bad += prob * first * last
        else:
            totals = weights[record]
            totals[0] += prob
            totals[1] += prob * first
            totals[2] += prob * last
            gram += prob * first * last
    recovered = sum(left * right / mass for mass, left, right in weights.values())
    assert isclose(recovered, gram, abs_tol=1e-12)
    assert isclose(recovered + bad, (0.82 - 0.18) ** 3, abs_tol=1e-12)
    print("Stopped two-state transfer: exact successful-wall conditional Gram checked.")


def qmul(a, b):
    s, x, y, z = a
    t, u, v, w = b
    return (s*t-x*u-y*v-z*w, s*u+t*x+y*w-z*v,
            s*v+t*y+z*u-x*w, s*w+t*z+x*v-y*u)


def conj(q):
    return (q[0], -q[1], -q[2], -q[3])


def normalized(q):
    length = sqrt(sum(v*v for v in q))
    return tuple(v / length for v in q)


def check_surgery():
    rng = Random(4301)
    identity = (1.0, 0.0, 0.0, 0.0)
    for angle in (pi / 2, 0.13):
        for _ in range(100):
            edges = [normalized([rng.gauss(0, 1) for _ in range(4)]) for _ in range(4)]
            prefixes = [identity]
            for edge in edges:
                prefixes.append(qmul(prefixes[-1], edge))
            full = prefixes[-1]
            # Pick a perpendicular imaginary quaternion (almost surely nonzero).
            axis = normalized((0, -full[2], full[1], 0))
            observed = []
            for sign in (-1, 1):
                rotation = (cos(angle/4), *(sign * sin(angle/4) * v for v in axis[1:]))
                changed = identity
                for prefix, edge in zip(prefixes, edges):
                    in_frame = qmul(qmul(conj(prefix), rotation), prefix)
                    changed = qmul(changed, qmul(in_frame, edge))
                observed.append(changed[0])
            assert all(isclose(u, cos(angle)*full[0], abs_tol=2e-13) for u in observed)
    kappa = 1 + 20 * (1 - cos(pi / 8))
    assert kappa * 11 / (3 * pi**2) < 1
    print("200 noncommuting plaquettes: both signs of the four-edge rotation checked.")


def check_wall_coordinates():
    # Random links in the fixed coordinate tree gauge, with every seam free.
    rng = Random(510)
    side = 4
    last = side - 1
    identity = (1.0, 0.0, 0.0, 0.0)
    vertices = list(product(range(side), repeat=3))

    def shift(v, axis):
        w = list(v)
        w[axis] = (w[axis] + 1) % side
        return tuple(w)

    def tree_edge(v, axis):
        return v[axis] < last and all(c == 0 for c in v[axis + 1:])

    link = {
        (v, i): identity if tree_edge(v, i) else normalized([rng.gauss(0, 1) for _ in range(4)])
        for v in vertices for i in range(3)
    }
    face = {}
    for v in vertices:
        for i, j in ((0, 1), (0, 2), (1, 2)):
            bottom = qmul(link[v, i], link[shift(v, i), j])
            top = qmul(link[v, j], link[shift(v, j), i])
            face[v, i, j] = qmul(bottom, conj(top))

    known = {key: identity for key in link if tree_edge(*key)}
    for i in range(3):
        root_seam = tuple(last if k == i else 0 for k in range(3))
        known[root_seam, i] = link[root_seam, i]

    def propagate(v, i, j):
        known[shift(v, j), i] = qmul(conj(face[v, i, j]), known[v, i])

    def propagate_seam(v, i, j):
        first = qmul(conj(known[v, i]), face[v, i, j])
        known[shift(v, i), j] = qmul(first, qmul(known[v, j], known[shift(v, j), i]))

    for x in range(side):
        for y in range(last):
            propagate((x, y, 0), 0, 1)
    for x in range(last):
        propagate_seam((x, last, 0), 0, 1)
    for x, y in product(range(side), repeat=2):
        for z in range(last):
            for i in (0, 1):
                propagate((x, y, z), i, 2)
    for x in range(last):
        propagate_seam((x, 0, last), 0, 2)
    for x in range(side):
        for y in range(last):
            propagate_seam((x, y, last), 1, 2)
    assert set(known) == set(link)
    assert max(abs(a - b) for key in link for a, b in zip(link[key], known[key])) < 1e-12
    print("192 periodic nonabelian links reconstructed from faces and three windings.")


if __name__ == "__main__":
    check_minimality()
    check_incidence()
    check_stopped_gram()
    check_surgery()
    check_wall_coordinates()
