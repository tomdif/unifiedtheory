"""Rational checks for the winding, open-path and averaged-color notes.

The logarithmic recurrence and the links to the Wilson model are analytic
proofs in the notes. These computations check finite ingredients.
"""

from fractions import Fraction as Q
from collections import defaultdict
from pathlib import Path
from math import factorial
import json
import argparse

if not __debug__:
    raise RuntimeError("Enable assertions")


def shell_rows():
    out = []
    for N in range(2, 131):
        spatial = Q()
        cubic = Q()
        for j in range(1, 1 + N // 2):
            m = min(N, 2 * j + 1)
            n = 2 * j - 1
            c2 = m**2 - n**2
            c3 = m**3 - n**3
            spatial += c2 * (Q(N, 2 * j) - Q(1, 2)) / N**2
            cubic += Q(c3, 8 * j * j * N)
        assert spatial <= Q(3, 2) and cubic <= Q(13, 8)
        if N in (2, 3, 4, 5, 6, 7, 16, 31, 32, 63, 128, 129):
            out.append(dict(N=N, spatial=str(spatial), cubic=str(cubic)))
    return out


def cones():
    x = Q(1, 4)
    exp_hi = sum(x**j / factorial(j) for j in range(4)) + x**4 / 24 * Q(20, 19)
    t = (exp_hi - 1) / 4
    v = Q(1, 4) - Q(3, 2) * t
    assert t < Q(1, 14) and v > Q(1, 7)
    assert t / (2 * v) < Q(1, 4)
    w = Q(1, 2044)
    u3 = Q(3, 2036)
    W = Q(1, 64) - Q(27, 2) * w
    assert W > Q(1, 128) and u3 / (2 * W) < Q(1, 8)
    return {"first": str(t / (2 * v)), "all": str(u3 / (2 * W))}


# Enumerate direction changes with precisely cyclic boundary conditions in
# the finite-time Fourier inequality. Use complex phases of orders 2, 4
# and real cosine weights at orders 3 and 6, all over the rationals.
def fourier():
    chars = {
        2: [1, -1],
        3: [1, Q(-1, 2), Q(-1, 2)],
        4: [1, 0, -1, 0],
        6: [1, Q(1, 2), Q(-1, 2), -1, Q(-1, 2), Q(1, 2)],
    }
    hits = 0
    for m, w in chars.items():
        for N in range(m, 40, m):
            for i, j in [(0, 1), (1, 2), (2, 3), (3, 3), (3, 5), (5, 6)]:
                a = [i**l * j ** (N - l) + j**l * i ** (N - l) for l in range(N)]
                d = [a[l] - Q(a[(l - 1) % N] + a[(l + 1) % N], 2) for l in range(N)]
                assert sum(d) == 0 and max(d[1:]) <= 0
                rhs = sum(c * w[l % m] for l, c in enumerate(d))
                lhs = (1 - w[1]) * sum(c * w[l % m] for l, c in enumerate(a))
                assert 0 <= lhs == rhs <= 2 * d[0]
                hits += 1
    return hits


def increments(dist):
    # Operator U=M+shift where the noncommuting endpoint factors are
    # represented here by finite signed permutations.
    a = list(range(1, 1 + len(dist)))
    return dict(zip(a, dist))


def avgcheck():
    def act(T, x):
        return [(1 if j > 0 else -1) * x[abs(j) - 1] for j in T.values()]

    def adj(T):
        return dict(sorted((abs(j), k if j > 0 else -k) for k, j in T.items()))

    def avg(T, x, w):
        def iterate(T, x):
            vec = [x]
            for i in range(w):
                vec.append(act(T, vec[-1]))
            return [sum(row, Q()) / (w + 1) for row in zip(*vec)]

        return iterate(adj(T), iterate(T, x))

    def sq(a, b):
        return sum((x - y) ** 2 for x, y in zip(a, b))

    def err(U, x, w):
        y = x
        costs = []
        for _ in range(w):
            y = act(U, y)
            costs.append(sq(y, x))
        return max(costs)

    U = increments([2, -4, 1, 5, 3])
    V = increments([3, 1, -5, -2, 4])
    x = [12, -3, 4, 9, -2]
    assert act(U, act(V, x)) != act(V, act(U, x))
    for w in range(1, 34):
        d = sq(x, avg(U, avg(V, x, w), w))
        assert d <= max(err(U, x, w), err(V, x, w))
    return 33


def uniform(a, b):
    return {i: Q(1, b - a) for i in range(a, b)}


def triangle(d):
    return {i: Q(d + 1 - abs(i), (d + 1) ** 2) for i in range(-d, d + 1)}


# Compute expected link loads from products of one-coordinate
# distributions. At a step along coordinate j, a unit edge is traversed
# exactly when its lower endpoint separates the two positions.
def step(load, x, y, order=(0, 1, 2)):
    q = list(x)
    for j in order:
        along = defaultdict(Q)
        for a, p in q[j].items():
            for b, r in y[j].items():
                for k in range(min(a, b), max(a, b)):
                    along[k] += p * r
        i = (j + 1) % 3
        l = (j + 2) % 3
        for k, p in along.items():
            for a, r in q[i].items():
                for b, s in q[l].items():
                    load[j, k, a, b] += p * r * s
        q[j] = y[j]


def loads(w):
    # Left chain at the origin, followed by the final connector
    # in §4 of WILSON_OPEN_PATHS. This is an exact finite check of one end.
    out = defaultdict(Q)
    x = [{0: Q(1)}] * 3
    d = 1
    while d <= w // 4:
        y = [uniform(d, 2 * d)] * 3
        step(out, x, y)
        x = y
        d *= 2
    dyad = sum(t * t for t in out.values())
    last = defaultdict(Q)
    Y = triangle(w)
    assert sum(Y.values()) == 1
    step(last, x, [{w: Q(1)}, Y, Y], (1, 2, 0))
    assert max(last.values()) <= Q(16, w * w)
    assert sum(last.values()) <= 5 * w
    assert sum(out.values()) <= 2 * w
    assert dyad <= 75
    return {
        "w": w,
        "dyadic_sq": str(dyad),
        "last_sq": str(sum(t * t for t in last.values())),
        "last_sup": str(max(last.values())),
    }


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("--check", action="store_true")
    o = parser.parse_args()
    record = {
        "coefficients": cones(),
        "checked_shells": 129,
        "examples": shell_rows(),
        "cyclic": fourier(),
        "noncommuting": avgcheck(),
        "connector": [loads(w) for w in (4, 8, 16)],
    }
    p = Path(__file__).resolve().parents[1] / "data" / "wilson_winding_infrared.json"
    s = json.dumps(record, indent=2, sort_keys=True) + "\n"
    if o.check:
        assert s == p.read_text()
    else:
        p.write_text(s)
    print(
        "passed",
        record["coefficients"],
        record["cyclic"],
        record["checked_shells"],
        record["noncommuting"],
    )


if __name__ == "__main__":
    main()
