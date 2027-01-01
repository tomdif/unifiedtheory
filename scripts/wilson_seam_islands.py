"""Rational return sum and analytic tail bounds for WILSON_SEAM_ISLANDS.

No numerical quadrature or special-function library is needed. The pi bounds
use Machin's identity with alternating series. All tests use integer arithmetic.
"""

from fractions import Fraction as F
from math import comb, isqrt
from pathlib import Path
import json

OUT = Path(__file__).resolve().parents[1] / "data" / "wilson_seam_islands.json"


def sqrt_bounds(q, bits=150):
    k = isqrt((q.numerator << (2 * bits)) // q.denominator)
    lo = F(k, 1 << bits)
    hi = F(k + 1, 1 << bits)
    assert lo * lo <= q < hi * hi
    return lo, hi


def atan_bounds(x, terms):
    assert terms % 2 == 0 and 0 < x < 1
    s = sum((-1) ** j * x ** (2 * j + 1) / (2 * j + 1) for j in range(terms))
    return s, s + x ** (2 * terms + 1) / (2 * terms + 1)


def decimal(x, digits, upper=False):
    if upper:
        k = -((-x.numerator * 10**digits) // x.denominator)
    else:
        k = x.numerator * 10**digits // x.denominator
    return str(k // 10**digits) + "." + str(k % 10**digits).zfill(digits)


def main(n=1024):
    a, b = atan_bounds(F(1, 5), 44)
    c, d = atan_bounds(F(1, 239), 14)
    pl = 16 * a - 4 * d
    ph = 16 * b - 4 * c
    assert F(31415926535, 10**10) < pl < ph < F(31415926536, 10**10)
    # Return probability asymptote A = 3 sqrt(3)/(4 pi^(3/2)).
    A0 = sqrt_bounds(27 / (16 * ph**3))[0]
    A1 = sqrt_bounds(27 / (16 * pl**3))[1]
    assert (F(135, 144) ** 2) * (F(12, 11) ** 7) < 4
    assert F(135, 72) < 2
    # Direct multinomial count. No recurrence for the walk numbers.
    central = [comb(2 * k, k) for k in range(n + 1)]
    acc = 0
    small = []
    for k in range(n + 1):
        binom = 1
        count = 0
        for i in range(k + 1):
            count += binom * binom * central[i]
            binom = binom * (k - i) // (i + 1)
        count *= central[k]
        if k < 6:
            small.append(count)
        acc = acc * 36 + count
    assert small == [1, 6, 90, 1860, 44730, 1172556]
    prefix = F(acc, 36**n)
    # Make the power correction one-sided in each direction. For the
    # subtracted tail use an upper bound on the whole sum of k^(-5/2).
    root0 = sqrt_bounds(F(n))[0]
    root1 = sqrt_bounds(F(n + 1))[1]
    low = 2 / root1 - 4 / (3 * n * root0)
    high = 2 / root0 + 4 / (3 * n * root0)
    geom = 2 * F(7, 8) ** (2 * (n + 1)) / (1 - F(7, 8) ** 2)
    gl = F(2, 3) * (prefix + A0 * low)
    gh = F(2, 3) * (prefix + A1 * high + geom)
    assert F(10109, 10000) < gl < gh < F(1011, 1000)
    row = dict(
        through=n,
        walks=small,
        lower=decimal(gl, 12),
        upper=decimal(gh, 12, True),
        prefix_lower=decimal(prefix, 14),
        prefix_upper=decimal(prefix, 14, True),
        asymptotic_A_lower=decimal(A0, 14),
        asymptotic_A_upper=decimal(A1, 14, True),
    )
    text = json.dumps(row, indent=2) + "\n"
    OUT.write_text(text)
    print(text, end="")


if __name__ == "__main__":
    main()
