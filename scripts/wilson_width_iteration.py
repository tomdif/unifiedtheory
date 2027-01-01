"""Rational checks of the width iteration. No measurements or asymptotic fits."""

from fractions import Fraction as F
from itertools import product
from math import prod
import json


def absorption(k):
    # lambda = 1 - 1/k. Use 2^(-1/k) <= 1-1/(2k) by the chord.
    assert (1 - F(1, 2 * k)) ** k >= F(1, 2)
    lam = 1 - F(1, k)
    triple = 9 + 108 * 2 * k
    factor = 9 * (triple + 18)

    def power(x):
        j = 0
        while 2**j <= x:
            j += 1
        return j

    logK = power(factor * 602 * 432)
    logV = power(factor * 432)
    # K^(1+lambda) <= K^2.  J=2^(k*j), J^(lambda-1)=2^(-j).
    j = power(factor * (9 + 8 / lam) * 432) + 2 * logK
    price = factor * (
        F(602, 2**logK) + F(1, 2 ** (2 * logV)) + F(1, 2 ** (j - 2 * logK)) * (9 + 8 / lam)
    )
    assert price < F(1, 144)
    nu_min = 2 / (2 + lam)
    nu = nu_min + (nu_min - F(2, 3)) / 2
    assert nu_min < nu < 1
    q = (1 + nu * lam / (2 * (1 - nu))) / 2
    assert q > 1 and q * (1 - nu) < nu * lam / 2
    return dict(
        lam=str(lam),
        log2_K=logK,
        log2_v=logV,
        log2_J=j * k,
        normalized_price_upper=str(price),
        nu_min_exclusive=str(nu_min),
        sample_nu=str(nu),
        sample_window_power=str(q),
    )


def corners():
    count = 0
    for lengths in product([F(1), F(3, 2), F(2), F(7), F(71, 2), F(1024)], repeat=3):
        sides = sorted(lengths)
        far = [(x - 1) / (2 * x - 1) for x in sides]
        assert all(0 <= a <= F(1, 2) for a in far)
        total = F(0)
        for choice in product((0, 1), repeat=3):
            weight = prod(a if i else 1 - a for i, a in zip(choice, far))
            size = prod(2 * x if i else F(1) for x, i in zip(sides, choice))
            ratio = weight * size / prod(sides)
            if sum(choice) == 3:
                assert ratio <= 1
            else:
                assert ratio <= 1 / sides[0]
            total += weight
            count += 1
        assert total == 1
    return count


def terminal():
    count = 0
    for e in range(9, 151):
        p = F(1, 2**e)
        for b in [1, 9, 144, 2**18]:
            for m in [12, 139, 1024, 2**18, 2 ** (e // 3)]:
                if p * m * m * b > 1:
                    continue
                h = 1
                while p * m * m * b * (2 * h) ** 3 <= 1:
                    h *= 2
                assert p * m * m * b * h**3 <= 1 < p * m * m * b * (2 * h) ** 3
                assert p * (h * m) ** 2 <= 1
                # Cube the final comparison to avoid fractional powers.
                assert F(1, (h * m) ** 6) <= 64 * b * b * p * p / (m * m)
                count += 1
    return count


def clocks():
    # Check the exact earlier point and the integrated Euler identity on monomials.
    count = 0
    for x in [12, 15, 34, 53, 899]:
        for t in [1, F(6, 5), 2, 4, 11, 12]:
            r = F(1, 2) + (x - F(1, 2)) / t
            assert 1 <= r and r * t <= 2 * x
            for i in range(1, 7):
                # Phi(y)=y^i-1.  S=Phi+y Phi'/3.
                primitive = F(x ** (i + 1) - r ** (i + 1), i + 1)
                integral = primitive - (x - r)
                by_parts = (x * (x**i - 1) - r * (r**i - 1) + 2 * integral) / 3
                assert by_parts == integral + F(i, 3) * primitive
                assert by_parts / (x - F(1, 2)) <= F(2, 3) * (x**i - 1)
                count += 1
    return count


if __name__ == "__main__":
    print(
        json.dumps(
            dict(
                scope="Finite arithmetic checks only",
                parameters=[absorption(k) for k in (2, 3, 4, 8, 16, 64, 100)],
                corners=corners(),
                terminal_scales=terminal(),
                clock_integrals=clocks(),
            ),
            indent=2,
            sort_keys=True,
        )
    )
