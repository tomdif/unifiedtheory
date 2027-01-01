"""Independent exact finite checks for WILSON_DIRECTIONAL_GROWTH.md.

Run with Python 3.9+ (standard library).  No Wilson pressure bound is assumed
or inferred in this arithmetic replay.
"""

from fractions import Fraction as F
from itertools import product
from math import lcm
import json


def common_units(k, n):
    """Clear the side coefficients in reverse order. M can be any integer."""
    s = F(1, k * n)
    C = [1, 1]
    for i in [1, 0]:
        for u, v in product(range(n), repeat=2):
            ds = (s * u, s * v)
            t = 1 - sum(ds[:i])
            d = ds[i]
            if not d:
                continue
            h = 1 / (t + d)
            m = h * t / (t - d)
            factors = [1 / d, h, m]
            if i == 0:
                factors.extend([h * ds[1] / C[1], m * ds[1] / C[1]])
            for scale in factors:
                C[i] = lcm(C[i], scale.denominator)
    return tuple(C)


def integer(x):
    assert x.denominator == 1
    return x.numerator


def combination(a, p, b, q, c, r):
    return tuple(a * x + b * y + c * z for x, y, z in zip(p, q, r))


def geometry(k, n, M):
    assert k >= 16 and n >= 2
    s = F(1, k * n)
    X = tuple(M * c for c in common_units(k, n))
    A = X[0] * X[1]
    ticks = 2 * k * n
    shells = [0] * n
    steps = 0
    weight = avg2 = avg4 = loss = F(0)
    for a, b in product(range(1 - n, n), repeat=2):
        D = (a * s, b * s)
        prob = F((n - abs(a)) * (n - abs(b)), n**4)
        assert 0 < prob <= F(1, n**2)
        weight += prob
        j = max(abs(a), abs(b))
        shells[j] += 1
        z = max(abs(x) for x in D)
        assert z == j * s
        if j:
            i = int(abs(b) > abs(a))
            sign = 1 if D[i] > 0 else -1
            q = integer(X[i] / z)
            p = (s, D[i], D[1 - i])
            e = (0, X[i], 0)
            assert combination(q, p, -sign, e, 0, e) == (q * s, 0, q * D[1 - i])
            assert z * q * s * X[1 - i] == s * A
        avg2 += prob * s / max(s, z) ** 2
        avg4 += prob * s / max(s, z) ** 4
        t = F(1)
        wide = list(X)
        scale = F(1)
        sent = F(0)
        sent_volume = F(0)
        for i in (0, 1):
            d = abs(D[i])
            if not d:
                continue
            y = D[1] if i == 0 else F(0)
            B = wide[1 - i]
            h = integer(wide[i] / (t + d))
            l = h * t
            p = (t, d, y)
            e = (0, wide[i], 0)
            f = (0, 0, B)
            second = combination(h, p, -1, e, -integer(h * y / B), f)
            assert second == (l, -l, 0)
            U, V = (t + d) / 2, (t - d) / 2
            r = V / 2
            assert p == (U + V, U - V, y)
            nxt = (2 * V, 0, y)
            q = integer(l / (2 * V))
            assert combination(1, second, -q, nxt, integer(q * y / B), f) == (0, -l, 0)
            early = (r, r, 0)
            assert combination(1, second, -integer(l / r), early, 0, e) == (0, -2 * l, 0)
            epsi = 4 * d / (t - d)
            assert U == (1 + epsi) * V - epsi * r
            assert 0 < epsi <= F(4, k - 2) <= F(5, k)
            assert F(1, 5) <= r <= F(1, 4)
            ticks = lcm(ticks, *(2 * x.denominator for x in [U, V, r, l, t, d, y]))
            assert 2 * U * l == t * wide[i] and l <= wide[i]
            sent_volume += scale * epsi * 2 * r * l * B
            sent += scale * epsi
            scale *= 1 + epsi
            t -= d
            wide[i] = l
            steps += 1
        assert 1 - F(2, k) <= t <= F(wide[0] * wide[1], A) <= 1
        assert scale - sent == 1
        assert scale <= (1 + F(5, k)) ** 2
        # Affine substitution sends a term proportional to volume to itself.
        assert A + sent_volume == scale * t * wide[0] * wide[1]
        loss = max(loss, k * (scale * (1 - t) + 10 * sent))
        assert 250 * k * sent <= 3000
    assert shells == [1] + [8 * j for j in range(1, n)] and weight == 1
    assert avg2 <= F(k, n) * (1 + 8 * sum(F(1, j) for j in range(1, n)))
    assert avg4 <= F(269, 25) * k**3 * n
    assert loss <= 120
    return dict(
        K=k,
        J=n,
        M=M,
        displacements=sum(shells),
        diagonal_steps=steps,
        period_digits=[len(str(x)) for x in X],
        tick_digits=len(str(ticks)),
        upper_middle_loss_times_K=str(loss),
        early_quadratic=str(avg2),
        early_quartic=str(avg4),
    )


def kernel_checks():
    """Two cyclic nearest-neighbor transfers. Diagonal >= 2 gives PSD."""
    k, n, v = 16, 3, 2
    mid = k * n
    end = v * mid

    def powers(L, d):
        x = [1] + [0] * (L - 1)
        r = []
        for i in range(end + 1):
            r.append([F(L * m, (d + 2) ** i) for m in x])
            x = [d * x[j] + x[j - 1] + x[(j + 1) % L] for j in range(L)]
        return r

    X, Y = powers(5, 2), powers(7, 3)

    def Q(t, a, b):
        return X[t][a % 5] * Y[t][b % 7]

    def second(a, b):
        return (end - mid) * Q(1, a, b) + (mid - 1) * Q(end, a, b) - (end - 1) * Q(mid, a, b)

    margins = [second(i - j, l - m) for i, j, l, m in product(range(n), repeat=4)]
    assert min(margins) < 0 and sum(margins) > 0
    # Young tangent and the stronger multiplicative form, all even readings.
    triples = 0
    for r in range(2, 9, 2):
        for V in range(r + 2, 15, 2):
            for U in range(V + 2, 21, 2):
                for a, b in product(range(5), range(7)):
                    A, B, C = Q(r, 0, 0), Q(V, a, b), Q(U, a, b)
                    assert C ** (V - r) * A ** (U - V) >= B ** (U - r)
                    assert (V - r) * C >= (U - r) * B - (U - V) * A
                    triples += 1
    return dict(
        periods=[5, 7],
        clocks=[1, mid, end],
        differences=len(margins),
        negative_differences=sum(x < 0 for x in margins),
        positive_average=sum(margins) > 0,
        return_tests=triples,
    )


def universal():
    # K >= 16 makes each of the following expressions maximal at the endpoint.
    x = F(1, 16)
    S = 10 + 25 * x
    assert 2 * (1 + 5 * x) ** 2 + 10 * S < 120
    assert 250 * S < 3000
    cubic = 1 + F(1, 8) + F(1, 27) + F(1, 18)
    assert cubic < F(61, 50)
    assert 1 + 8 * cubic <= F(269, 25)
    assert 3000 <= F(6, 25) * 16**4 * 2
    assert F(269, 25) + F(6, 25) == 11
    return dict(
        worst_middle_constant=str(2 * (1 + 5 * x) ** 2 + 10 * S),
        worst_thermal_constant=str(250 * S),
        cubic_series_upper=str(cubic),
    )


def main():
    tests = [geometry(*p) for p in [(16, 2, 1), (16, 3, 5), (17, 8, 2), (32, 17, 1), (200, 31, 3)]]
    return dict(
        scope="Exact finite tests only. No continuum input.",
        constants=universal(),
        transfer=kernel_checks(),
        geometries=tests,
        displacements=sum(t["displacements"] for t in tests),
        diagonal_steps=sum(t["diagonal_steps"] for t in tests),
    )


if __name__ == "__main__":
    print(json.dumps(main(), sort_keys=True, indent=2))
