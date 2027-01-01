"""Exact finite tests for WILSON_BINARY_LOOPS and WILSON_MIRROR_LOOPS.

Only Python's standard library is needed. Quaternion ranks are certified by
nonzero minors modulo a prime after harmless integer scalings. The second
experiment uses a strictly positive finite transfer with a degenerate first
excited space invisible to the individual generators.
"""

from fractions import Fraction as F
from itertools import product, permutations
from math import prod
from pathlib import Path
from random import Random
import json

OUT = Path(__file__).resolve().parents[1] / "data" / "wilson_mirror_loops.json"
POINTS = dict(
    zip(
        "OABCPDRH",
        [(0, 0, 0), (1, 0, 0), (0, 1, 0), (0, 0, 1), (1, 1, 0), (1, 0, 1), (0, 1, 1), (1, 1, 1)],
    )
)
FIRST = ["PAD", "PAOCD", "PBOAD", "PBOCD"]
SECOND = ["RBPH", "RCDH", "RBOADH", "RCOAPH"]
CUBE = (
    ["OAPB", "OBRC", "OCDA", "APBRCD", "OAPBRC", "OBRCDA", "OCDAPB"]
    + [s + "H" for s in FIRST]
    + SECOND
)
PRIME = 1000003
UNIT = (1, 0, 0, 0)
BASIS = [tuple(int(i == j) for i in range(4)) for j in range(4)]


def qmul(x, y):
    a, b, c, d = x
    p, q, r, s = y
    return (
        a * p - b * q - c * r - d * s,
        a * q + b * p + c * s - d * r,
        a * r - b * s + c * p + d * q,
        a * s + b * r - c * q + d * p,
    )


def inv(x):
    return (x[0], -x[1], -x[2], -x[3])


def witness(paths):
    def edges(path):
        return [tuple(sorted(e)) for e in zip(path, path[1:])]

    es = sorted(set(sum(map(edges, paths), [])))
    assert all(len(set(p)) == len(p) for p in paths)
    # A concrete quaternion assignment proving nonzero determinant.
    for count in range(1, len(es) + 1):
        from itertools import combinations

        for selected in combinations(es, count):
            for labels in product(range(1, 4), repeat=count):
                label = dict(zip(selected, labels))
                vectors = []
                for p in paths:
                    v = UNIT
                    for a, b in zip(p, p[1:]):
                        w = BASIS[label.get(tuple(sorted((a, b))), 0)]
                        v = qmul(v, w if a < b else inv(w))
                    vectors.append(v)
                if len(set(tuple(map(abs, v)) for v in vectors)) == 4:
                    return {
                        "paths": paths,
                        "assignment": {"".join(k): "1ijk"[v] for k, v in label.items()},
                        "columns": vectors,
                    }
    raise AssertionError("No nonzero assignment")


def add(s, i, d, N):
    return tuple((x + d * (i == j)) % N for j, x in enumerate(s))


def schedule(N):
    sites = list(product(range(N), repeat=3))
    for x in sites:

        def at(name):
            return tuple((a + b) % N for a, b in zip(x, POINTS[name]))

        for path in CUBE:
            yield [at(t) for t in path]
        # For each face based at x take the two adjacent edges out of x.
        for i, j in permutations(range(3), 2):
            u = add(x, i, -1, N)
            v = add(x, i, 1, N)
            yield [x, v, add(v, j, 1, N), add(x, j, 1, N), add(u, j, 1, N), u]
    for i in range(3):
        yield [add((0, 0, 0), i, k, N) for k in range(N)]


def directed(s, t, N):
    for i in range(3):
        if add(s, i, 1, N) == t:
            return s, i, 1
        if add(t, i, 1, N) == s:
            return t, i, -1
    raise ValueError((s, t))


def orbit_rank(N):
    p = PRIME
    rng = Random(6102 + N)
    grid = list(product(range(N), repeat=3))
    keys = list(product(grid, range(3)))
    q = {k: tuple(rng.randrange(-25, 26) for _ in range(4)) for k in keys}
    assert all(0 < sum(y * y for y in v) < p for v in q.values())
    ids = {k: 3 * i for i, k in enumerate(keys)}
    piv = {}
    count = 0
    num = 0
    for vertices in schedule(N):
        count += 1
        assert len(vertices) == len(set(vertices))
        if count <= 21 * N**3:
            assert len(vertices) in (4, 6)
        path = [directed(s, t, N) for s, t in zip(vertices, vertices[1:] + vertices[:1])]
        links = [q[x, i] if d == 1 else inv(q[x, i]) for x, i, d in path]
        prefix = [UNIT]
        for link in links:
            prefix.append(qmul(prefix[-1], link))
        if count > 21 * N**3:
            assert prefix[-1][0] % p != 0
        suffix = UNIT
        row = {}
        # Derivative of the real part under U -> exp(t e_a) U.
        # Each row omits its own fixed positive normalization.
        for j in reversed(range(len(path))):
            x, i, d = path[j]
            nxt = qmul(links[j], suffix)
            y = qmul(nxt, prefix[j]) if d == 1 else qmul(suffix, prefix[j + 1])
            for k in range(3):
                z = (-d * y[k + 1]) % p
                if z:
                    row[ids[x, i] + k] = z
            suffix = nxt
        assert suffix == prefix[-1]
        while row:
            i = min(row)
            if i not in piv:
                a = pow(row[i], -1, p)
                piv[i] = {k: v * a % p for k, v in row.items()}
                break
            coef = row[i]
            for k, v in piv[i].items():
                t = (row.get(k, 0) - coef * v) % p
                if t:
                    row[k] = t
                else:
                    row.pop(k, None)
        if count == 21 * N**3:
            num = len(piv)
    assert num == len(piv) == 6 * N**3
    assert count == 21 * N**3 + 3
    return dict(period=N, links=3 * N**3, loops=count, local_rank=num, rank=len(piv))


def haar(l):
    # The eight quaternion units have the correct second moments.
    group = BASIS + [tuple(-t for t in v) for v in BASIS]
    rng = Random(l + 121)
    fixed = [tuple(rng.randrange(1, 8) for _ in range(4)) for i in range(l)]
    u = UNIT
    for w in fixed:
        u = qmul(u, w)
    assert u[0]
    total = 0
    for start in group:
        row = {start: 1}
        for w in fixed:
            row = {g: sum(a * qmul(qmul(h, w), inv(g))[0] for h, a in row.items()) for g in group}
        total += row[start]
    ratio = F(total, len(group) ** l * u[0])
    assert ratio == F(1, 4 ** (l - 1))
    return str(ratio)


def mirror():
    states = range(8)

    def sign(i, j):
        return (-1) ** bin(i & j).count("1")

    q = [[F(11 * (i == j) + 6 * (i ^ 7 == j), 20) + F(3, 160) for j in states] for i in states]
    assert all(min(row) > 0 and sum(row) == 1 for row in q)
    levels = [sum(q[0][j] * sign(i, j) for j in states) for i in states]
    high = max(levels[1:])
    slow = {i for i in states if levels[i] == high}
    assert slow == {3, 5, 6} and high == F(17, 20)
    assert all(levels[i] == F(1, 4) for i in (1, 2, 4))

    def mm(a, b):
        return [[sum(x * y for x, y in zip(row, col)) for col in zip(*b)] for row in a]

    def power(k):
        if k == 1:
            return [row[:] for row in q]
        t = power(k // 2)
        return mm(mm(t, t), q) if k % 2 else mm(t, t)

    def trace(k):
        return sum(x**k for x in levels)

    def folded(n, w, m):
        def reading(s, reverse):
            K = power(s)
            for j in range(w + 1):
                index = j if reverse else w - j
                a = F(1, 2 ** (index + 2))
                mask = 1 << (index % 3)
                for x, y in product(states, repeat=2):
                    K[x][y] *= (1 + a * sign(x ^ y, mask)) / (1 + a)
                if j < w:
                    K = mm(mm(q, K), q)
            B = mm(K, power(m * n - s))
            return sum(B[i][i] for i in states)

        return sum(reading(n, b) - reading(2 * n, b) for b in (False, True)) / (
            2 * trace(m * n + 2 * w)
        )

    def spectral(n, w, m):
        mass = 0
        visible = set()
        for bits in product((False, True), repeat=w + 1):
            p = prod(F(1 if bit else 2 ** (j + 2), 1 + 2 ** (j + 2)) for j, bit in enumerate(bits))
            for i in states:
                j = i
                weight = F(1)
                for k, b in enumerate(bits):
                    if k:
                        weight *= levels[j]
                    if b:
                        j ^= 1 << (k % 3)
                if i == 0 and j in slow:
                    visible.add(j)
                x, y = levels[i] ** n, levels[j] ** n
                factor = x * y * (x - y) * (x ** (m - 3) - y ** (m - 3))
                assert factor >= 0
                mass += p * weight**2 * factor
        assert len(visible) == (0, 1, 3)[min(w, 2)]
        return mass / (2 * trace(m * n + 2 * w))

    results = []
    for n, w, m in ((1, 0, 5), (1, 1, 5), (2, 2, 5), (3, 3, 4), (2, 4, 7), (14, 4, 5), (42, 4, 5)):
        a = folded(n, w, m)
        z = spectral(n, w, m)
        assert 0 < a == z <= (trace(n) - 1) / trace(m * n + 2 * w)
        results.append(
            dict(
                n=n, w=w, m=m, exact=str(z) if n < 3 else None, D=float(z), scaled=float(z / high**n)
            )
        )
    return dict(
        generator_eigenvalue=str(levels[1]),
        leading_hidden_eigenvalue=str(high),
        hidden_rank=3,
        rows=results,
    )


def leakage():
    # Two neutral cut classes, each with two sheets. The neutral kernel has
    # a tiny second eigenvalue and a distinct excited pair exists on the
    # other sheet character. All entries of the physical kernel are positive.
    a, b, h = F(9, 20), F(7, 20), F(1, 10000)
    A = [[(1 + h) / 2, (1 - h) / 2], [(1 - h) / 2, (1 + h) / 2]]
    # Nonzero off-diagonal in the eigenbasis of the charged block is needed.
    # Rotate diag(a,b) by the two-class Walsh matrix.
    B = [[(a + b) / 2, (a - b) / 2], [(a - b) / 2, (a + b) / 2]]
    q = [
        [(A[i][j] + s * t * B[i][j]) / 2 for j, t in product(range(2), (-1, 1))]
        for i, s in product(range(2), (-1, 1))
    ]
    assert all(min(row) > 0 and sum(row) == 1 for row in q)
    states = list(product(range(2), (-1, 1)))
    vectors = [
        [1 for i, s in states],
        [(-1) ** i for i, s in states],
        [s for i, s in states],
        [s * (-1) ** i for i, s in states],
    ]
    for v, x in zip(vectors, (1, h, a, b)):
        assert all(sum(r * t for r, t in zip(row, v)) == x * y for row, y in zip(q, v))
    assert all(vectors[1][k] * vectors[2][k] == vectors[3][k] for k in range(4))
    assert a**4 * b > h and a**11 * b < h
    return dict(
        neutral=str(h),
        charged=[str(a), str(b)],
        m5_charged_rate_base=str(a**4 * b),
        m12_charged_rate_base=str(a**11 * b),
    )


def run():
    assert all(PRIME % i for i in range(2, 1001))
    results = {
        "cube": [witness(FIRST), witness(SECOND)],
        "prime": PRIME,
        "ranks": [orbit_rank(n) for n in (3, 4)],
        "haar": [haar(n) for n in (4, 6)],
        "positive_chain": mirror(),
        "leakage": leakage(),
    }
    text = json.dumps(results, indent=2) + "\n"
    OUT.write_text(text)
    print(text, end="")


if __name__ == "__main__":
    run()
