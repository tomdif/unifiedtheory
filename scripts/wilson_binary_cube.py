"""Finite geometry and rank controls of WILSON_BINARY_CUBE.md.
The independent transfer checks use two-dimensional Ising test weights.
They are checks of the choice of periods, not numerical Wilson evidence.
"""

from argparse import ArgumentParser
from fractions import Fraction as F
from hashlib import sha256
from itertools import product
from pathlib import Path
import json


if not __debug__:
    raise RuntimeError("Run with assertions enabled")

OUT = Path(__file__).resolve().parents[1] / "data" / "wilson_binary_cube.json"


def cross(x, w, r):
    assert x % 2 == 0 and w % r == 0
    L = r * x - w
    q = x // 2
    shift = -x // 2
    # p=L d_- + r v, v=q d_+ + shift d_-
    assert (q + shift, q - shift) == (0, x)
    assert (L + r * (q + shift), -L + r * (q - shift)) == (L, w)
    u = q - w // r
    v_new = (u + shift, u - shift)
    p_new = (L + r * v_new[0], -L + r * v_new[1])
    assert v_new == (-w // r, x - w // r)
    assert p_new == (r * x - 2 * w, 0)
    assert 2 * q * L == x * L and 2 * u * L == p_new[0] * v_new[1]
    return (p_new[0], v_new[1]), (q, u, L)


def paths():
    steps = 0
    loops = 0
    for k in range(4, 17):
        n = 2**k
        a = n // 2
        for i in range(2, k + 1):
            s = n >> i
            m = n // (2 * s) + 2
            (x, t), (u, v, l) = cross(n, -2 * s, 2)
            assert (x, t) == (2 * n + 4 * s, n + s)
            assert a <= u <= v <= 3 * a and a <= l <= 3 * n
            steps += 1
            prev_x, prev_t = 3 * n, 3 * n
            prev_l, prev_q = 3 * n, 3 * a
            for j in range(m):
                (y, t), (q, p, L) = cross(x, s, 1)
                assert (y, t) == (x - 2 * s, x - s)
                assert a <= p <= q <= prev_q and a <= L <= prev_l
                assert a <= y <= x <= prev_x and a <= t <= prev_t
                prev_x, prev_t = y, t
                prev_l, prev_q = L, p
                x = y
                steps += 1
            assert x == n and s * (1 << i) == n
            loops += 1
    return dict(crossings=steps, chains=loops, maximum_side=n)


def axial(t, n, shift):
    """Direct Ising domain sums. Closing (t,shift) gives row 0 at j-shift."""
    total = 0
    for bits in range(1 << (t * n)):

        def bit(i, j):
            return bits >> (i * n + (j % n)) & 1

        score = 0
        for i in range(t):
            for j in range(n):
                score += bit(i, j) == bit(i, j + 1)
                top = bit(i + 1, j) if i + 1 < t else bit(0, j - shift)
                score += bit(i, j) == top
        total += 1 << score
    return total


def diagonal(q, L, shift):
    """Enumerate in horizontal height layers with row coordinates (i+j,i-j)."""
    total = 0
    for bits in range(1 << (2 * q * L)):

        def bit(h, z):
            assert (h - z) % 2 == 0
            if h == 2 * q:
                h = 0
                z -= 2 * shift
            return bits >> (h * L + (z // 2) % L) & 1

        score = 0
        for h in range(2 * q):
            for i in range(L):
                z = 2 * i + (h % 2)
                score += bit(h, z) == bit(h + 1, z + 1)
                score += bit(h, z) == bit(h + 1, z - 1)
        total += 1 << score
    return total


def rotate(x, n, k):
    k = k % n
    return ((x << k) | (x >> (n - k))) & ((1 << n) - 1)


def times(m, n):
    cols = list(zip(*n))
    return [[sum(x * y for x, y in zip(row, col)) for col in cols] for row in m]


def layer_sum(diag, t, n, shift):
    rows = range(1 << n)

    def count(x, y):
        return n - bin(x ^ y).count("1")

    if diag:
        mat = [[1 << (count(x, y) + count(x, rotate(y, n, 1))) for y in rows] for x in rows]
        one = times(mat, list(zip(*mat)))
    else:
        one = [[1 << (count(x, rotate(x, n, 1)) + count(x, y)) for y in rows] for x in rows]
    m = one
    for j in range(t - 1):
        m = times(m, one)
    return sum(m[x][rotate(x, n, shift)] for x in rows)


def transfer():
    cases = []
    for x, w, r in [(2, -1, 1), (2, -2, 2), (4, 1, 1), (4, 2, 2)]:
        (y, t), (q, p, L) = cross(x, w, r)
        assert min(p, t, y, L) > 0
        before = layer_sum(False, L, x, w)
        after = layer_sum(False, t, y, -w // r)
        assert before == layer_sum(True, q, L, -q)
        assert after == layer_sum(True, p, L, -q)
        if 2 * q * L <= 16:
            assert before == axial(L, x, w) == diagonal(q, L, -q)
        if 2 * p * L <= 16:
            assert after == axial(t, y, -w // r) == diagonal(p, L, -q)
        cases.append([x, w, r, before, after])
    for T in (1, 2):
        assert axial(T, 4 * T, T) == diagonal(T, 2 * T, 0) >= axial(2 * T, 2 * T, 0)
        assert axial(T, 2 * T, T) == diagonal(T, T, 0)
    return cases


def nested():
    # Orthogonal sum of periodic permutation orbits with distinct orders.
    count = 0
    for orders in product(range(1, 6), repeat=3):
        sizes = [1 << r for r in orders]
        z = sum(sizes)
        for k in (5, 12, 40):
            groups = []
            for i in range(k + 1):
                active = {j for j, y in enumerate(sizes) if (1 << (k - i)) % y}
                mass = sum(sizes[j] for j in active)
                groups.append((active, mass))
            assert all(a <= b for (a, _), (b, _) in zip(groups, groups[1:]))
            jump = max(y - x for (_, x), (_, y) in zip(groups, groups[1:]))
            assert groups[-1][1] == z and z <= len(sizes) * jump
            for tol in (F(0), F(1, 100), F(1, 5), F(1, 2)):
                last = 0
                subsets = []
                for i in range(1, k + 1):
                    mass = groups[i][1] - groups[last][1]
                    if mass > 0 and mass >= tol * z:
                        inc = groups[i][0] - groups[last][0]
                        assert mass <= tol * z + jump and all(inc.isdisjoint(s) for s in subsets)
                        subsets.append(inc)
                        last = i
                assert len(subsets) <= len(sizes)
                assert z <= len(subsets) * (tol * z + jump) + tol * z
                count += 1
    return count


def run():
    assert 2 * (1568 + 1086) + 1568 + 81 == 6957 < 8000
    assert 8000 + 8 * 48 < 8400
    return dict(
        sha256=sha256(Path(__file__).read_bytes()).hexdigest(),
        paths=paths(),
        toy_ising=transfer(),
        nested=nested(),
    )


if __name__ == "__main__":
    parser = ArgumentParser()
    parser.add_argument("--write", action="store_true")
    text = json.dumps(run(), indent=2, sort_keys=True) + "\n"
    if parser.parse_args().write:
        OUT.write_text(text)
    print(text, end="")
