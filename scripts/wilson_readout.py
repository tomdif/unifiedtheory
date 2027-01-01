"""Exact small-system controls for the Wilson finite-observation calculations.

Run with python3 -B scripts/wilson_readout.py. The controls are finite,
and do not certify the analytic assumptions about the Wilson flow.
"""

import argparse
from collections import defaultdict
from fractions import Fraction as Q
from functools import lru_cache
from itertools import product
import json
from math import prod
from pathlib import Path


def character_product(a, b):
    """Product in the U_n basis using integer range additions."""
    delta = [0] * (len(a) + len(b) + 1)
    for j, x in enumerate(a):
        for k, y in enumerate(b):
            delta[abs(j - k)] += x * y
            delta[j + k + 2] -= x * y
    for j in range(2, len(delta)):
        delta[j] += delta[j - 2]
    assert not any(delta[-2:])
    return delta[:-2]


def moment_checks():
    out = []
    for ell in [1, 2, 4, 8, 16, 32, 64]:
        for p in [2, 3, 5]:
            d = [0] * (ell - 1) + [1, 1]
            a = [1]
            for _ in range(p):
                a = character_product(a, d)
            c = character_product(a, a)
            assert c[0] == sum(x * x for x in a)
            assert sum((1 + j) * x for j, x in enumerate(c)) == (2 * ell + 1) ** (2 * p)
            assert len(c) == 2 * p * ell + 1
            norm = c[0]
            error = 2 - Q(c[1], norm)
            assert 0 < error < 2
            if p >= 3:
                assert error * ell**2 < 4
            out.append(dict(ell=ell, p=p, mass=norm, scaled_mse=str(error * ell**2)))
    return out


def posterior():
    """A hard site test, two possible nonlocal records, and positive splittings."""
    states = []
    for x in product(range(2), repeat=4):
        # Unmarked cells with a double one at the initial edge are forbidden.
        for z in range(3):
            if not z and x[0] * x[1]:
                continue
            states.append((x, z))
    # z>0 ties the two middle cells and supplies a record at both.
    supports = [(0, 1), (1, 2), (2, 3), (0, 3)]

    def factor(j, a, b):
        return 4 + j + (a == b) * (1 + j % 2) + int(a < b)

    def weights(x):
        return tuple(factor(j, x[a], x[b]) for j, (a, b) in enumerate(supports))

    def record(x, z):
        return 15 if z == 0 else (z + 1 + x[1] + 2 * x[2])

    def channel(x, o):
        return prod(3 if x[i] == v else 2 for i, v in enumerate(o))

    @lru_cache(None)
    def options(x, y, z, w):
        marks = bool(z or w)
        force = []
        if marks:
            force.append((1, 2))
        if max(x[0], y[0]) * max(x[1], y[1]):
            force.append((0, 1))
        split = []
        for j, (a, b) in enumerate(supports):
            h = factor(j, x[a], x[b]) * factor(j, y[a], y[b])
            l = min(h, factor(j, y[a], x[b]) * factor(j, x[a], y[b]))
            # Use a global lower bound for the long term.
            if j == 3:
                l = (4 + j) ** 2
            split.append((l, h - l))
        return force, split

    def mask(force, bits):
        connected = {0}
        for _ in range(4):
            for a, b in force + [s for s, d in zip(supports, bits) if d]:
                if a in connected or b in connected:
                    connected.update([a, b])
        if 3 in connected:
            return 0
        return sum(1 << i for i in connected)

    def reassign(st, st2, m):
        x, z = st
        y, w = st2
        return tuple(y[i] if m >> i & 1 else x[i] for i in range(4)), (w if m & 2 else z)

    switches = []
    for X, Y in product(states, repeat=2):
        x, z = X
        y, w = Y
        force, split = options(x, y, z, w)
        acc = 0
        for bits in product([0, 1], repeat=4):
            m = mask(force, bits)
            pair = prod(ab[t] for ab, t in zip(split, bits))
            acc += pair
            if not pair:
                continue
            J = reassign(X, Y, m)
            K = reassign(Y, X, m)
            assert J in states and K in states
            assert reassign(J, K, m) == X and reassign(K, J, m) == Y
            assert J[0][3] == x[3]
            assert m == 0 or J[0][0] == y[0]
            force2, split2 = options(J[0], K[0], J[1], K[1])
            assert force2 == force and mask(force2, bits) == m
            assert pair == prod(ab[t] for ab, t in zip(split2, bits))
            rec = record(x, z) * record(y, w)
            assert rec == record(*J) * record(*K)
            switches.append((x, y, J[0], K[0], pair * rec, m))
        assert acc == prod(weights(x)) * prod(weights(y))
    obs = []
    for o in product([0, 1], repeat=3):
        chan = {x: channel(x, o) for x, z in states}
        joint = defaultdict(int)
        for x, z in states:
            joint[x[0], x[3]] += chan[x] * record(x, z) * prod(weights(x))
        Z = sum(joint.values())
        separate = {
            (a, b): sum(joint[a, d] for d in range(2)) * sum(joint[e, b] for e in range(2))
            for a, b in product([0, 1], repeat=2)
        }
        tv = sum(abs(joint[k] * Z - separate[k]) for k in joint)
        failed = 0
        out = defaultdict(int)
        for x, y, j, k, pair, m in switches:
            assert chan[x] * chan[y] == chan[j] * chan[k]
            mass = chan[x] * chan[y] * pair
            if m == 0:
                failed += mass
            out[j[0], j[3]] += mass
        assert all(out[k] == Z * v for k, v in joint.items())
        assert 0 < tv <= 2 * failed < 2 * Z * Z
        obs.append(dict(observation=o, tv=str(Q(tv, 2 * Z * Z)), failure=str(Q(failed, Z * Z))))
    return dict(states=len(states), positive_patterns=len(switches), observations=obs)


def graph_tests(nx, ny, height):
    """Shortest path with zero and one costs. Height zero is free."""
    n = nx * ny
    down = []
    for i in range(n):
        x, y = divmod(i, ny)
        down.append(
            {
                ((x + dx) % nx) * ny + (y + dy) % ny
                for dx, dy in [(0, 0), (1, 0), (-1, 0), (0, 1), (0, -1)]
            }
        )
    total = 1 << (n * height)
    counts = [0] * (height + 1)
    graphs = 0
    for bits in range(total):
        costs = [0] * n + [height + 1] * (n * height)
        parent = [None] * len(costs)
        todo = list(range(n))
        while todo:
            i = todo.pop()
            z, x = divmod(i, n)

            def relax(j, c):
                if costs[j] > costs[i] + c:
                    costs[j] = costs[i] + c
                    parent[j] = i
                    todo.append(j)

            if z < height:
                relax(i + n, 1 - ((bits >> i) & 1))
            if z > 0:
                for y in down[x]:
                    relax((z - 1) * n + y, 0)
        end = min(range(n * height, n * (1 + height)), key=costs.__getitem__)
        top = costs[end]
        counts[top] += 1
        path = [end]
        while parent[path[-1]] is not None:
            path.append(parent[path[-1]])
        assert len(set(path)) == len(path) and path[-1] < n
        bad = sum((bits >> y) & 1 for x, y in zip(path, path[1:]) if x == y + n)
        if 4 * top <= height:
            assert 4 * bad >= len(path) - 1
        last = [0] * n
        for budget in range(top):
            g = [1 + max(z for z in range(height) if costs[z * n + x] <= budget) for x in range(n)]
            assert all(
                gg > zz and not (bits >> ((gg - 1) * n + x) & 1)
                for x, (gg, zz) in enumerate(zip(g, last))
            )
            assert all(abs(g[x] - g[y]) <= 1 for x in range(n) for y in down[x])
            last = g
            graphs += 1
    assert sum(counts) == total
    return dict(shape=[nx, ny, height], masks=total, minimum_costs=counts, good_graphs=graphs)


def joining():
    count = kept = changed = 0
    for t, s in [(11, 17), (15, 15), (14, 43)]:
        for g in product(range(4, 8), repeat=4):
            if any(abs(g[x] - g[(x + 1) % 4]) > 1 for x in range(4)):
                continue
            count += 1
            image = set()

            def to(i, r, x):
                return r + s * int((r >= g[x]) != bool(i))

            for i, u in enumerate((t, s)):
                for r, x in product(range(u), range(4)):
                    y = to(i, r, x)
                    assert (y, x) not in image and 0 <= y < t + s
                    image.add((y, x))
                    for dr, dx in [(0, 1), (1, 0)]:
                        new = to(i, (r + dr) % u, (x + dx) % 4)
                        if new == (y + dr) % (s + t):
                            kept += 1
                        else:
                            assert abs(r - g[x]) <= 1
                            changed += 1
            assert len(image) == 4 * (t + s)
    return dict(graphs=count, preserved_edges=kept, crossings=changed)


def spectral():
    """Asymmetric endpoint reporting for two independent binary Markov spins."""
    states = list(product((-1, 1), repeat=2))
    lam = Q(99, 100)
    mix = Q(1, 12)
    noise = Q(1, 80)
    a = 2

    def kernel(n):
        return [
            [prod((1 + x[j] * y[j] * lam**n) / 2 for j in range(2)) for y in states] for x in states
        ]

    def tr(x):
        return list(map(list, zip(*x)))

    def mul(a, b):
        return [[sum(i * j for i, j in zip(row, col)) for col in zip(*b)] for row in a]

    def report(u, v, w):
        return noise / 4 + (1 - noise) * ((1 - mix) * (u == w) + mix * ((-v[1], v[0]) == w))

    both = kernel(2 * a)
    idx = list(range(4))
    left = [
        [sum(both[i][j] * report(states[i], states[j], w) for j in idx) for w in states] for i in idx
    ]
    right = [
        [sum(both[j][i] * report(states[j], states[i], w) for j in idx) for w in states] for i in idx
    ]
    assert all(sum(x) == 1 for x in tr(left) + tr(right) + left + right)
    walsh = [[1, x, y, x * y] for x, y in states]
    g = lam ** (2 * a)
    l2 = (1 - noise) ** 2 * ((1 - mix) ** 2 + (mix * g) ** 2)
    r2 = (1 - noise) ** 2 * (((1 - mix) * g) ** 2 + mix**2)
    z2 = (1 - noise) ** 4 * ((1 - mix) - mix * g**2) ** 2 * ((1 - mix) * g**2 - mix) ** 2
    measurements = []
    for s in [12, 24, 48, 96, 192]:
        gap = s - 2 * a
        p = kernel(gap)
        c = mul(mul(tr(right), p), left)
        assert c != tr(c)
        # Independent calculation by enumeration of the four endpoints.
        tab = defaultdict(int)
        for i, j, k, l in product(idx, repeat=4):
            z = both[i][j] * p[j][k] * both[k][l]
            for u, v in product(idx, repeat=2):
                tab[u, v] += (
                    z
                    * report(states[i], states[j], states[u])
                    * report(states[k], states[l], states[v])
                )
        assert all(tab[i, j] == c[i][j] for i, j in product(idx, repeat=2))
        e2 = [Q(1), r2 * l2 * lam ** (2 * gap), r2 * l2 * lam ** (2 * gap), z2 * lam ** (4 * gap)]
        calc = mul(mul(tr(c), c), walsh)
        assert all(calc[i][j] == e2[j] * walsh[i][j] for i, j in product(idx, repeat=2))
        assert e2[0] > e2[1] == e2[2] > e2[3] > 0
        for j, e in enumerate((1, lam, lam, lam * lam)):
            assert e ** (2 * s) / 4 <= e2[j] <= e ** (2 * gap)
        measurements.append(dict(s=s, repeated_sq=str(e2[1]), last_sq=str(e2[3])))
    return dict(time_asymmetry=True, clock_data=measurements)


def main():
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument("--output", type=Path)
    args = cli.parse_args()
    result = dict(
        channel=moment_checks(),
        posterior=posterior(),
        graphs=[graph_tests(3, 1, 4), graph_tests(2, 2, 3), graph_tests(2, 1, 7)],
        join=joining(),
        spectral=spectral(),
    )
    text = json.dumps(result, sort_keys=True, indent=2)
    if args.output:
        args.output.write_text(text + "\n")
    print(text)


if __name__ == "__main__":
    main()
