"""Replay the proposed moving barriers by a separate Arb evaluation at their endpoints.

Only the nodes, including times and bounds, are supplied by the integer generator.
All plaquette prices, differential inequalities, endpoint and strip checks are new.
"""

from functools import lru_cache, reduce
from itertools import combinations
import json
from flint import arb, ctx
import wilson_square_tangent as cert

if not __debug__:
    raise RuntimeError("Assertions required")


def largest(xs):
    return reduce(arb.max, xs)


def coefficients(lower, upper, C, R, u0):
    c = C * upper**4
    a = 3 * c
    b = a + R
    y = (1 + b) / lower

    def right(k, local=False):
        if k == 0:
            return arb(0)
        choices = (10, 20, 30, 40, 60, 100, 200) if k < 4 else (6, 8, 10, 13, 15, 20, 30, 40, 60)
        costs = []
        for top in choices:
            theta = arb(top) / 10
            m = (4 + k * theta) / 16 if k < 4 else (theta + arb(1) / 4) ** 2 / theta
            total = arb(0)
            for j in range(k + 1):
                for vacant in combinations(range(k), j):
                    term = y ** (2 * j)
                    if local and 0 in vacant:
                        term = (b / lower) ** 2 * y ** (2 * (j - 1))
                    total += term / (1 + j * theta)
            costs.append(upper ** (4 - k) * (m * total).sqrt())
        return reduce(arb.min, costs) + (C / 2 if k == 4 else 0)

    def left(k):
        if k == 0:
            return arb(0)
        s = (
            sum(y ** (2 * bits.bit_count()) for bits in range(1 << (k - 1)))
            if hasattr(int, "bit_count")
            else sum(y ** (2 * bin(bits).count("1")) for bits in range(1 << (k - 1)))
        )
        return s.sqrt() * (upper ** (3 - k) / 4 if k < 4 else 1 / (2 * lower))

    def families(vals):
        @lru_cache(None)
        def rec(i, j):
            if j == 0:
                return vals[i]
            possible = [
                a * rec(i + 1, j - 1) + R * rec(i + t, j - 1) / t for t in range(1, 6 - i - j)
            ]
            return largest(possible) * (4 - i) / j

        return [sum(rec(i, j) for j in range(5 - i)) for i in range(5)]

    fr = [right(k) for k in range(5)]
    U = families(fr)
    G = families([left(k) for k in range(5)])
    local = families(fr[:4] + [right(4, True)])[0] + C * b * (1 + b) ** 3 / 2
    Z = families(list(map(arb, [0, 0, 0, 0, 1])))[0]
    W = a * G[1] + R * largest(G[1:]) + C * (1 + b) ** 3 / 2
    D = largest([(U[i] + W) / i for i in range(1, 5)])
    Q = U[1] + W - C / 2
    J = ((1 + b) ** 4 - 1 + Z) / (2 * lower**4)
    r_source = 4 * local + 36 * c * Q
    c_source = (1 + 2 * C + 13 * C * C) / 2 + 4 * R * largest(
        [lower ** (-k) / (6 if k < 8 else 8) for k in [6, 7, 8]]
    )
    low = u0**4 * largest([lower**-k for k in range(6, 9)])
    high = (12 * Q + J) * (upper / u0) ** 4
    return 4 * D, c_source, r_source, 1 + 13 * C, low, high


def check():
    ctx.prec = 144
    scale = 10**15
    start = arb(104) / 100
    prev = [104 * scale // 100, 0, 10**9, 10**9, scale, scale // 100]
    count = 0

    def compare(row):
        nonlocal prev, count
        assert row[0] == prev[0] - scale // 20000
        assert row[1] - prev[1] == row[7] > 0
        assert all(row[i] > prev[i] for i in range(2, 6))
        convert = lambda xs: [arb(n) / scale for n in xs]
        old, _, c, r, l, y = convert(prev)
        u, _, C, R, L, Y, _, dt = convert(row)
        # Direct enclosures using the actual terminal barriers.
        speed, dC, source, A, B, H = coefficients(u, old, C, R, start)
        assert old * dt * speed < old - u
        assert dt * dC < C - c
        assert dt * (source - speed * r) < R - r
        assert dt * (A * L + B * Y) < L - l
        assert dt * H * L < Y - y
        prev = row[:6]
        count += 1

    rows = cert.flow(visitor=compare)
    assert count == 9000 and rows == json.loads(cert.OUT.read_text())["flow"]
    u, time, C, R, L, Y = [arb(x) / scale for x in prev]
    k = arb(1) / 40
    assert k**4 * C < arb("1e-6") and (k * start / u) ** 6 * R < arb("1e-6")
    assert L < arb("1.69") and 100 * k * k * (start / u) ** 6 * Y < arb("1.69")
    r = arb("0.096")
    A = (1 - r * r / 8) / ((1 - r * r / 12) * (1 - r * r / 4))
    assert time > r and r * A / 4 < k and arb("1.69") * (7 * A / 8) ** 4 < 1
    inner = arb("0.09595")
    assert inner + inner**2 / (200 - 2 * inner**2) < r
    ratio = 4 * (arb("3.5") / r).log() / (-(3 * arb.pi() ** 2 * inner / 22).tanh().log())
    assert ratio > 7
    print(
        f"{count} strict moving-barrier checks at {ctx.prec} bits, flow time {time}, strip coefficient {ratio}"
    )


if __name__ == "__main__":
    check()
