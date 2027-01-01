"""Integer and rational checks for WILSON_PATCH_NECESSITY.md."""

from fractions import Fraction as F
from itertools import product
from math import isqrt
import json


UNIT = 10 ** 26
SMALL = F(1, 100000)
K = F("3.376")
# Each tuple gives the input bound a, denominator B and full doublings j.
ROWS = (
    (".08698", ".08843", 10),
    (".085", ".11172", 6),
    (".08", ".13568", 5),
    (".07", ".16687", 4),
    (".06", ".19111", 4),
    (".05", ".21209", 3),
    (".04", ".23108", 3),
    (".03", ".24869", 3),
    (".02", ".26527", 2),
    (".01", ".28107", 2),
    (".005", ".28874", 2),
    (".001", ".29475", 1),
    (".0001", ".29610", 1),
    (".00001", ".29620", 0),
)


def upward(a, b):
    assert a >= 0 and b > 0
    return (a + b - 1) // b


def sqrt_up(x):
    y = isqrt(x * UNIT)
    y += int(y * y < x * UNIT)
    assert (y - 1) ** 2 < x * UNIT <= y * y
    return y


def quadratic(q, v, p):
    """Scaled moment at the all-positive vertex, in units of UNIT^-1."""
    assert 0 <= p <= v
    num = 8 ** q * p ** 2 + 2 * 4 ** q * p * (v - p) + 3 ** q * (v - p) ** 2
    return upward(num, 8 ** q * UNIT)


def corners(u):
    v = u
    x = upward(u ** 2, UNIT)
    xs = [x]
    for q in range(1, 4):
        old_v, old_x = v, x
        v = upward((UNIT + old_v) ** 4, UNIT ** 3) - UNIT
        # Dividing by the amplitude invalidates an initial bound x <= v.
        x = upward(v ** 2, UNIT)
        for _ in range(110):
            c = sqrt_up(UNIT + x)
            v = min(v, upward((UNIT + old_v) ** 2 * c, UNIT ** 2) - UNIT)
            p = min(v, upward((UNIT + old_x) * c, UNIT) - UNIT)
            new = quadratic(q, v, p)
            if new >= x:
                break
            x = new
        xs.append(x)
    return xs


def axis_checks():
    thresholds = list(map(F, ("1", "2.038", "4.24", "9.25")))
    for a, b in zip(thresholds, thresholds[1:]):
        x, y = a / 86, b / 86
        assert (1 + x) ** 4 - 1 < 1
        assert (1 + y) ** 2 > (1 + x) ** 4 * (1 + y * y)
        assert 0 < y < 1
    assert thresholds[-1] ** 2 < 86
    assert 87 * 9 ** 2 < 86 ** 2
    # Bound e from the Taylor series, majorizing from degree 4 geometrically.
    e = F(11, 4)
    assert 1 + 1 + F(1, 2) + F(1, 6) + F(1, 24) / (1 - F(1, 5)) < e
    a, b = 4 * e, (3 + e ** 2) / 8
    assert a + b < 20 and (20 - a - b) ** 2 > 4 * a * b
    return list(map(str, thresholds))


def check_vertices():
    count = 0
    for q in range(1, 4):
        for f in (0, 1, 3, 4):
            v = UNIT // 8
            p = v * f // 4
            peak = F(0)
            for signs in product((-1, 1), repeat=2 ** q - 1):
                energies = []
                for i in range(2 ** q):
                    w = sum(sign * (-1) ** bin(i & j).count("1")
                            for j, sign in enumerate(signs, 1))
                    b = F(v + p * w, 2 ** q)
                    energies.append(b ** 2 / 2 ** bin(i).count("1"))
                peak = max(peak, sum(energies))
                count += 1
            assert upward(peak.numerator, peak.denominator * UNIT) == quadratic(q, v, p)
    return count


def check_tail():
    assert (SMALL * UNIT).denominator == 1
    xs = corners(int(SMALL * UNIT))
    assert F(xs[-1], UNIT) <= K * SMALL ** 2
    assert K * SMALL < 1 and K ** 2 > 9
    for q, x in enumerate(xs):
        assert (1 + F(x, UNIT)) ** (2 ** (3 - q)) - 1 <= 9 * SMALL ** 2
    return xs


def certify(spec):
    a, b, j = spec
    assert 0 < F(a) < F(b)
    start = F(a) * UNIT
    assert start.denominator == 1
    u = int(start)
    path = []
    for _ in range(j):
        assert u <= UNIT
        u = corners(u)[-1]
        path.append(u)
    assert F(u, UNIT) <= SMALL
    assert K * F(u, UNIT) <= (F(a) / F(b)) ** (2 ** j)
    return dict(a=a, B=b, j=j, full_doublings=path)


def main():
    if not __debug__:
        raise RuntimeError("Run without -O")
    report = dict(axis_multipliers=axis_checks(), units_denominator=UNIT,
                  checked_sign_vertices=check_vertices(), small_seed=str(SMALL),
                  K=str(K), small_corner_bounds=check_tail(),
                  rows=[certify(row) for row in ROWS],
                  scope="Finite inequality certificates only. No Wilson sample data.")
    print(json.dumps(report, indent=2, sort_keys=True))


if __name__ == "__main__":
    main()
