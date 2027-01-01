"""Exact checks for WILSON_MOMENTUM_PARALLELOGRAM. Standard library only."""

import argparse
import json
from itertools import product
from pathlib import Path
from random import Random

if not __debug__:
    raise RuntimeError("Enable assertions")
OUT = Path(__file__).resolve().parents[1] / "data/wilson_momentum_parallelogram.json"


def geometry():
    n = pairs = wrap = 0
    for p in range(2, 81):
        counts = [0] * (p // 2 + 1)

        def dist(x):
            return min(x % p, (-x) % p)

        for x, y in product(range(p), repeat=2):
            pts = (0, x, y, x + y)
            a = max(min(dist(t - u) for j, u in enumerate(pts) if i != j) for i, t in enumerate(pts))
            b = min(dist(x), dist(y), max(dist(x - y), dist(x + y)))
            assert a == b
            counts[a] += 1
            n += 1
            if dist(x) > a:
                if dist(y) <= a:
                    pairing = ((0, 2), (1, 3))
                else:
                    pairing = ((0, 3), (1, 2))
                    wrap += 1
                for i, j in pairing:
                    assert i < 2 <= j and dist(pts[i] - pts[j]) <= a
                pairs += 1
        for r in range(len(counts)):
            assert (
                sum(counts[: r + 1]) <= 2 * p * (2 * r + 1) + 2 * (2 * r + 1) ** 2 <= 12 * p * (r + 1)
            )
    return n, pairs, wrap


# Characters on (Z/4)^3. Integer representatives of Gaussian integers.
X = list(product(range(4), repeat=3))


def phase(q, x):
    return sum(t * u for t, u in zip(q, x)) % 4


def fourier(vals):
    return (vals[0] - vals[2], vals[1] - vals[3])


def sq(z):
    return z[0] ** 2 + z[1] ** 2


def matrix(rng, n, t):
    # With integer marks A and lambda_i = h_i/9 we multiply all terms of
    # (3) by z(s)*9^(s-4w). The remaining quantities are integers.
    w, s = 2, 24
    H = s // 2 - 2 * w - t
    h = [9] + [rng.randrange(1, 9) for _ in range(n - 1)]
    labels = [rng.choice(X) for _ in range(n)]
    labels[-1] = labels[0]
    ix = range(n)
    A = [[rng.randrange(-3, 4) for _ in ix] for _ in ix]
    chars = [[phase(q, x) for q in labels] for x in X]
    gram = [[h[i] ** H * h[j] ** H for j in ix] for i in ix]
    diag_sum = 0
    for p in chars:
        # Build entries of B_x by explicit Fourier conjugation.
        b = []
        for i, j in product(ix, repeat=2):
            row = [0] * 4
            for k in ix:
                row[(p[k] - p[j]) % 4] += A[k][i] * A[k][j] * h[k] ** t
            b.append((i, j, fourier(row)))
        diagonal = sum(sq(z) * gram[i][j] for i, j, z in b if i == j)
        diag_sum += diagonal
        averaged = sum(sq(z) * gram[i][j] for i, j, z in b if labels[i] == labels[j])
        # Explicit trace against each shifted copy.
        c = [0] * 4
        for i, j, z in b:
            v = sq(z) * gram[i][j]
            for py in chars:
                c[(py[i] - py[j]) % 4] += v
        assert fourier(c) == (64 * averaged, 0)
        assert diagonal <= averaged
    parseval = 0
    for j in ix:
        qsum = {}
        for i in ix:
            q = tuple((x - y) % 4 for x, y in zip(labels[i], labels[j]))
            qsum[q] = qsum.get(q, 0) + A[i][j] ** 2 * h[i] ** t
        parseval += h[j] ** (2 * H) * sum(v * v for v in qsum.values())
    assert diag_sum == 64 * parseval
    return len(X)


def gaps(rng, n):
    # (11) after clearing normalization and a common eigenvalue denominator.
    idx = range(n)
    h = [9] + [rng.randrange(1, 9) for _ in range(n - 1)]
    entries = [(i, j, rng.randrange(-4, 5), rng.randrange(-4, 5)) for i, j in product(idx, repeat=2)]
    q1, q2 = [], []
    matches = 0
    for u in range(21):
        products = [(h[i] ** (20 - u) * h[j] ** u, x, y) for i, j, x, y in entries]
        a = sum(x * x * z for z, x, y in products)
        b = sum(y * y * z for z, x, y in products)
        c = sum(x * y * z for z, x, y in products)
        assert c * c <= a * b
        q1.append(a)
        q2.append(b)
    for q in (q1, q2):
        for u in range(1, 20):
            assert 2 * q[u] <= q[u - 1] + q[u + 1]
        for r in range(1, 6):
            for u in range(2 * r, 21 - 2 * r):
                assert q[u] <= max(q[2 * r], q[20 - 2 * r])
                matches += 1
    return matches


def main():
    rng = Random(261226)
    g, p, h = geometry()
    mc = gc = 0
    for n in range(2, 9):
        for t in (0, 1, 3, 5):
            mc += matrix(rng, n, t)
            gc += gaps(rng, n)
    return {
        "one_axis_configurations": g,
        "two_cluster_configurations": p,
        "crossed_pairings": h,
        "transfer_directions": mc,
        "translated_trace_terms": 64 * mc,
        "gap_endpoint_inequalities": gc,
    }


if __name__ == "__main__":
    par = argparse.ArgumentParser()
    par.add_argument("--write", action="store_true")
    args = par.parse_args()
    b = json.dumps(main(), indent=2, sort_keys=True) + "\n"
    if args.write:
        OUT.write_text(b)
    assert b == OUT.read_text()
    print(b, end="")
