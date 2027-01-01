"""Finite geometric and conditional-density checks for WILSON_GRID_ERASURE.md."""
from fractions import Fraction as Q
from itertools import combinations, product
import json


def word(n, d):
    m, r = divmod(n, d)
    assert m >= d >= 6
    # Use opposite ends of the tie convention for the two sorted lists.
    first, second = r * (m + 1), (d - r) * m
    points = [(Q(j, first), 0, j % r) for j in range(first)]
    points += [(Q(j, second), 1, r + j % (d - r)) for j in range(second)]
    return [v for _, _, v in sorted(points)]


def gaps(xs, n):
    return [y - x for x, y in zip(xs, xs[1:] + [xs[0] + n])]


def geometry():
    checks = 0
    lengths = {}
    for d in range(6, 23):
        for m, r in product([d, d + 1, 2*d + 5], range(d)):
            n = m*d + r
            labels = word(n, d)
            for u in range(d):
                xs = [i for i, v in enumerate(labels) if v == u]
                assert len(xs) == m + (u < r)
                for g in gaps(xs, n):
                    assert d-1 <= g <= d+1
                    lengths[g-d] = lengths.get(g-d, 0) + 1
            checks += 1
    pairs = 0
    for D in (3, 4):
        for d in range(6, 13):
            shifts = [p + (sum(p) % d,) for p in product(range(d), repeat=D-1)]
            for axis in range(D):
                projections = {p[:axis] + p[axis+1:] for p in shifts}
                assert len(projections) == len(shifts) == d**(D-1)
                pairs += len(shifts)
    return dict(cyclic_words=checks, lengths_relative_to_d=lengths, projected_shifts=pairs)


def direct_cover():
    """Enumerate every fine edge and check the private plaquette condition."""
    n, d = 37, 6
    labels = word(n, d)
    parts = [[i for i, v in enumerate(labels) if v == u] for u in range(d)]

    def move(x, i, h):
        return x[:i] + ((x[i]+h) % n,) + x[i+1:]

    fine = set()
    vertices = set()
    private_count = 0
    segments = 0
    for u, v in product(range(d), repeat=2):
        coords = [parts[i] for i in (u, v, (u+v) % d)]
        steps = [dict(zip(xs, gaps(xs, n))) for xs in coords]
        private = set()
        for x in product(*coords):
            assert x not in vertices
            vertices.add(x)
            for i in range(3):
                g = steps[i][x[i]]
                segments += 1
                for h in range(g):
                    edge = (move(x, i, h), i)
                    assert edge not in fine
                    fine.add(edge)
                    if 1 <= h <= d-3:
                        assert h < g-1
                        private.add(edge)
        for x, i in private:
            for j in range(3):
                if i == j:
                    continue
                for y in (x, move(x, j, -1)):
                    face = {(y, i), (y, j), (move(y, i, 1), j), (move(y, j, 1), i)}
                    assert len(face & private) == 1
        private_count += len(private)
    assert segments == 3*len(vertices)
    assert private_count == (d-3)*segments
    assert len(fine) == 3*n**3
    return dict(n=n, d=d, edges=len(fine), private=private_count, segments=segments,
                disjoint_coarse_vertices=len(vertices))


def conditional_tower():
    """Exact check for dependent binary outputs with latent, history-dependent tilts."""
    depth = 6
    # Densities relative to the fair binary product law.
    fourth = ((1+Q(1, 3))**4 + (1-Q(1, 3))**4)/2
    inverse = ((1+Q(1, 3))**-2 + (1-Q(1, 3))**-2)/2
    tests = 0
    for exterior in [-1, 1]:
        p = {(): Q(1)}
        for k in range(1, depth+1):
            q = {}
            for history, old in p.items():
                weight = Q(2*k + exterior + sum(history), 4*k)
                assert 0 < weight < 1
                for sign in [-1, 1]:
                    q[history+(sign,)] = old * (weight*(1+Q(sign, 3))
                                                + (1-weight)*(1-Q(sign, 4)))
            p = q
            assert sum(p.values()) == 2**k
            assert sum(x**4 for x in p.values()) <= 2**k * fourth**k
            assert sum(x**-2 for x in p.values()) <= 2**k * inverse**k
            cost = sum(1/x for x in p.values())/2**k - 1
            assert cost >= 0 and (cost + 1)**2 <= inverse**k
            for subset_size in range(k+1):
                for subset in combinations(range(k), subset_size):
                    f = {z: Q(sum(z[i] for i in subset)**3 + z[-1], k) for z in p}
                    delta = sum(f[z]*(x-1) for z, x in p.items())/2**k
                    assert delta**2 <= cost * sum(x*f[z]**2 for z, x in p.items())/2**k
                    tests += 1
    return dict(depth=depth, weighted_cauchy_checks=tests, exterior_values=2)


if __name__ == '__main__':
    print(json.dumps(dict(geometry=geometry(), direct=direct_cover(), tower=conditional_tower()),
                     indent=2, sort_keys=True))
