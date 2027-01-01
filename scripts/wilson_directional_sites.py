"""Exact rational checks of the directional site, surface and spectral estimates."""

from fractions import Fraction as F
from itertools import combinations
import json

if not __debug__:
    raise RuntimeError("Assertions are required.")


def exp_up(x):
    assert 0 < x < 5
    y = F(1)
    ans = y
    for j in range(1, 40):
        y *= x / j
        ans += y
    return ans + 2 * y * x / 40


def check_case(s, t, eps):
    # L[k] squares and z^2.  All values and comparisons are rational.
    L = [(s / (s + 3 * t * k)) ** 3 / (1 - 1 / s) ** 2 for k in (1, 2, 3, 4)]
    a, b, c, d = L
    z = (1 - F(3, 64 * t)) ** 2 * F(7, 22) / (32 * t) ** 3
    assert all(0 < x < 1 for x in L)
    assert b > a * a and c * c > b**3 and a**3 <= d and b**3 <= d * d
    # Check L_k <= L_4^(k/4) with L denoting the squared price.
    assert all(L[k - 1] ** 4 <= d**k for k in (1, 2, 3, 4))
    e = exp_up(t * eps)
    # Price^6 = (e / z^0.5)^6 L[2]^9 L[3]^2.
    rate = F(106, 25)
    price6 = rate**6 * (e * e / z) ** 3 * b**9 * c**2
    assert price6 < F(99, 100) ** 6
    p = next(j for j in range(1, 1001) if F(j, 1000) ** 6 > price6)
    return dict(
        s=str(s),
        t=t,
        eps=str(eps),
        price_upper=str(F(p, 1000)),
        rate=str(rate),
        turn=str(F(81, 100)),
        spectral_floor=str(eps / 64),
    )


def surface():
    C = F(17, 4)
    assert (C - 1 / C) / 4 > 1
    # Integer verification of nearest integer choice via cubes.
    count = 0
    l = 1
    for m in range(1, 250001):
        if m <= C**3:
            continue
        while (2 * l + 1) ** 3 < m:
            l += 1
        assert (2 * l - 1) ** 3 <= m <= (2 * l + 1) ** 3 and l**3 < m
        count += 1
    return count


def count_contacts():
    # 5 available directions excluding the negative first one.
    directions = (1, 2, -2, 3, -3)
    for n in range(6):
        for b in combinations(directions, n):
            pairs = sum(i != -j for i, j in combinations(b, 2))
            assert pairs <= n * (n - 1) // 2 - max(0, n - 3)
    w = F(81, 100)
    rho = F(106, 25)
    assert 1 + 4 * w <= rho and 1 + 3 * w <= rho * w
    return 2 ** len(directions)


def edge():
    assert 1 - F(1, 400) > F(99, 100) ** 2
    assert F(1, 400) < F(49, 100) ** 2 / 90
    assert 3 - F(3, 30) - F(6, 90) - F(1, 10) >= F(5, 2)
    assert (9 - 2) ** 2 >= 40
    assert F(3, 8**2) * F(22, 7) ** 2 + F(3, 16) < 1
    assert F(3, 2) * (F(5, 2) - 1) == F(9, 4)
    return True


def main():
    return dict(
        cases=[check_case(F(805, 100), 22, F(17, 100)), check_case(F(669, 100), 18, F(21, 100))],
        grids=surface(),
        directions=count_contacts(),
        edge=edge(),
    )


if __name__ == "__main__":
    print(json.dumps(main(), sort_keys=True, indent=2))
