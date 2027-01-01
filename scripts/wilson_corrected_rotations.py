"""Checks for WILSON_CORRECTED_ROTATIONS.md and WILSON_SLOW_NEUTRAL.md.

Quaternion derivatives, the discrete Hodge identity, the dyadic path
calculation, the conditional support count and the powers use exact
arithmetic. The separate spectral stress tests use floating point.
"""

import argparse
import collections
import itertools as it
import json
from fractions import Fraction as Q
from pathlib import Path
import numpy as np

if not __debug__:
    raise RuntimeError("Assertions required")


def quat(p, q):
    a, b, c, d = p
    x, y, z, w = q
    return (
        a * x - b * y - c * z - d * w,
        a * y + b * x + c * w - d * z,
        a * z - b * w + c * x + d * y,
        a * w + b * z - c * y + d * x,
    )


def star(q):
    return (q[0], -q[1], -q[2], -q[3])


def sub(x, y):
    return tuple(a - b for a, b in zip(x, y))


def add(x, y):
    return tuple(a + b for a, b in zip(x, y))


def rot(q, v):
    return quat(quat(q, v), star(q))


ID = (1, 0, 0, 0)
AXES = [(0, 1, 0, 0), (0, 0, 1, 0), (0, 0, 0, 1)]
ZERO = (0, 0, 0, 0)


def variations():
    group = [ID, *AXES, (Q(1, 2),) * 4, (Q(-1, 2), Q(1, 2), Q(-1, 2), Q(1, 2))]
    count = 0
    for x, y, z, w in it.product(group, repeat=4):
        # Differentiate x y z^-1 w^-1, varying x and z on the left.
        f = quat(quat(x, y), star(quat(w, z)))
        for a in AXES:
            for c in AXES:
                b = rot(w, c)
                left = quat(quat(quat(a, x), y), star(quat(w, z)))
                right = quat(quat(x, y), star(quat(w, quat(c, z))))
                test = add(left, right)
                assert -test[0] == sum(v * u for v, u in zip(sub(a, b), f))
                first = tuple(f[0] * v for v in sub(a, b)[1:])
                cross = quat(add(a, b), (0, *f[1:]))[1:]
                assert test[1:] == add(first, cross)
                count += 1
    return count


def d(f, k):
    # oriented fields with increasing coordinate indices
    out = {}
    for cell in it.combinations(range(4), k + 1):
        out[cell] = sum(
            (-1) ** i
            * (np.roll(f[cell[:i] + cell[i + 1 :]], -1, axis=j) - f[cell[:i] + cell[i + 1 :]])
            for i, j in enumerate(cell)
        )
    return out


def adj(f, k):
    out = {}
    for cell in it.combinations(range(4), k - 1):
        terms = []
        for j in range(4):
            if j in cell:
                continue
            src = tuple(sorted((*cell, j)))
            terms.append((-1) ** src.index(j) * (np.roll(f[src], 1, axis=j) - f[src]))
        out[cell] = sum(terms)
    return out


def hodge():
    rng = np.random.default_rng(11929)
    count = 0
    for n in [4, 5, 7, 10]:
        f = {a: rng.integers(-500, 501, size=(n,) * 4) for a in it.combinations(range(4), 2)}
        exact = d(adj(f, 2), 1)
        coex = adj(d(f, 2), 3)
        for a, v in f.items():
            delta = sum(2 * v - np.roll(v, -1, axis=j) - np.roll(v, 1, axis=j) for j in range(4))
            assert np.array_equal(exact[a] + coex[a], delta)
            count += v.size
    return count


def hierarchy():
    count = 0
    for r in [2, 4, 8, 16, 32]:
        length = 16 * r
        for d in range(1, r + 1):
            hist = collections.Counter()
            for shift in range(length):
                points = []
                for v in [r, r + d]:
                    rep = [
                        max(-4 * r, (v - shift) // u * u + shift)
                        for u in (2**j for j in range(length.bit_length()))
                    ] + [-4 * r]
                    assert rep == sorted(rep, reverse=True) and rep[0] == v
                    points.append(rep)
                k = next(i for i, (x, y) in enumerate(zip(*points)) if x == y)
                hist[2**k] += 1
                count += 1
            assert all(q * u <= 2 * d * length for u, q in hist.items())
    return count


def marked():
    # Enumerate all pivot choices on two independent ends, with shared height.
    # The masks retain choices of link, without the four identical coordinate factors.
    def stairs(h, y, p, rev, n):
        edges = []
        x = u = 0
        for j in range(1, h + 1):
            t = p[j - 1]
            v = y // (2 ** (h - j))
            edges.extend((n - 1 - i if rev else i, u, 0) for i in range(x, t))
            edges.extend((n - t if rev else t, a, 1) for a in range(u, v))
            x = t
            u = v
        return edges, x

    count = 0
    for h in [0, 1, 2]:
        w = 2**h
        n = 8 * w
        paths = []
        opts = list(it.product(*(range(2 ** (j - 1), 2**j) for j in range(1, h + 1))))
        for y, p, q in it.product(range(w), opts, opts):
            a, x = stairs(h, y, p, False, n)
            b, t = stairs(h, y, q, True, n)
            path = a + b + [(i, y, 0) for i in range(x, n - t)]
            assert len(path) == len(set(path)) <= n + 2 * w
            paths.append(set(path))
        # sum_I p_I^2 = expected falling factorial of overlap length
        for j in range(1, 9):
            total = first = 0
            for a, b in it.product(paths, repeat=2):
                k = len(a & b)
                z = 1
                for i in range(j):
                    z *= k - i
                first += k
                total += z
            assert total <= first * (n + 2 * w) ** (j - 1)
            count += 1
    return count


def exponents():
    r = Q(15, 14)
    t = Q(2, 7)
    a = Q(8, 15)
    charges = {
        "displacement_tail": r - 1 - (1 - a) * t,
        "moment": 2 * r - 2 - t / 2,
        "transport": (2 + a) * r + t - 3,
        "remainder": 2 * r + 3 * t - 3,
        "regularization": 1 + 4 * (r * a - 1),
        "one_tick_ratio": r - 2,
        "bias": r * a - 1,
    }
    assert all(v <= 0 for v in charges.values())
    assert [k for k, v in charges.items() if v == 0] == ["moment", "transport", "remainder"]
    return {k: str(v) for k, v in charges.items()}


def projection():
    rng = np.random.default_rng(6986021)
    count = 0
    for n in [8, 15, 27]:
        j = np.eye(n)[:, :3]
        p = j @ j.T
        for alpha in [1 / 16, 1 / 32, 1 / 64, 1 / 128]:
            for _ in range(25):
                x = rng.normal(size=(n, n))
                u = x + x.T
                k = p + u * alpha / (3 * np.linalg.norm(u, ord=2)) - p * (alpha / 2)
                assert np.linalg.norm(k, ord=2) <= 1 and np.linalg.norm(k - p, ord=2) <= alpha
                power = np.linalg.matrix_power(k, 4)
                h = power @ j
                for mode in [0, 1]:
                    z = rng.normal(size=n)
                    if mode:
                        z -= p @ z
                    z /= np.linalg.norm(z)
                    y = power @ z
                    assert np.linalg.norm(h.T @ y) + 2 * alpha**4 + 1e-14 >= np.linalg.norm(y) / 2
                    scale = 1 / np.sqrt(1 + y @ y)
                    dp = scale * (np.eye(n) - scale**2 * np.outer(y, y))
                    assert np.linalg.eigvalsh(h.T @ dp @ h).min() + 1e-13 >= scale**3 / 4
                    count += 1
    return count


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--check", action="store_true")
    args = ap.parse_args()
    out = {
        "plaquette_variations": variations(),
        "hodge_components": hodge(),
        "nested_pairs": hierarchy(),
        "marked_sums": marked(),
        "exponents": exponents(),
        "projection_controls_numerical": projection(),
    }
    record = json.dumps(out, sort_keys=True, indent=2) + "\n"
    path = Path(__file__).resolve().parents[1] / "data" / "wilson_corrected_rotations.json"
    if args.check:
        assert path.read_text() == record
        print("Verified", path.name)
    else:
        print(record, end="")


if __name__ == "__main__":
    main()
