"""Integer and rational checks for WILSON_MATTHEWS_AUDIT.md.

Run from the repository root with python3 -B scripts/wilson_matthews_audit.py.
Only the scalar certificates are evaluated here. All output bounds are
outward rounded, using positive denominators throughout.
"""

from fractions import Fraction as F
import json
from math import isqrt


def up(x, decimal=10**10):
    return F(-(-x * decimal // 1), decimal)


def down(x, decimal=10**10):
    return F(x * decimal // 1, decimal)


def show(x):
    scale = 10**10
    n = x * scale
    assert n >= 0 and n.denominator == 1
    return f"{n.numerator // scale}.{n.numerator % scale:010d}"


def arc(inv, terms):
    return sum(F((-1) ** j, (2 * j + 1) * inv ** (2 * j + 1)) for j in range(terms))


def machin():
    # 4 atan(1/5) - atan(1/239) = pi/4.
    lower = 16 * arc(5, 12) - 4 * arc(239, 5)
    upper = 16 * arc(5, 13) - 4 * arc(239, 4)
    assert F("3.14159265358") < lower < upper < F("3.14159265360")
    return F("3.14159265358"), F("3.14159265360")


def primes(n):
    sieve = bytearray([1]) * (n + 1)
    for i in range(2, isqrt(n) + 1):
        if sieve[i]:
            for j in range(i * i, n + 1, i):
                sieve[j] = 0
    return [0] + [i for i in range(2, n + 1) if sieve[i]]


def contact(p, n=7980, a=67923378519, d=10**10):
    before, last = 0, 1
    for j in range(1, n + 1):
        diag = p[j + 1] ** 2 + (p[j] ** 2 if j < n else -3 * p[j])
        before, last = last, (d * diag - a) * last - (d * p[j - 1] * p[j + 1]) ** 2 * before
        assert last > 0, j
    assert last.bit_length() == 499606
    return dict(positive_minors=n, last_bits=last.bit_length(), last_prime=p[n + 1])


def weights(p, lo, hi, n=1024):
    assert p[n] == 8161
    cap = [None] + [p[j] ** 2 + p[j + 1] ** 2 for j in range(1, n + 1)]
    low = [F(0)] + [down(169 / (4 * hi * c), 10**13) for c in cap[1:]]
    high = [F(0)] + [up(169 / (4 * lo * c), 10**13) for c in cap[1:]]
    # Sum an integral from zero over j=n+1,... using p_(n+k) >= p_n+2k.
    t = 169 / (8 * lo)
    upper1 = up(sum(high) + t / (2 * p[n]))
    upper2 = up(sum(x * x for x in high) + t * t / (6 * p[n] ** 3))
    assert upper1 < F("1.865") and upper2 < F("1.270")
    assert sum(high[:3]) < F("1.44")
    assert F("5.7998") < 24 * lo / 13 < 24 * hi / 13 < F("5.8")
    return low, high, dict(weight_sum_upper=show(upper1), squared_sum_upper=show(upper2))


def schur(w, W, small=False):
    h = list(map(F, ("1", ".63", "2.385", "1.265", "1.036", "1", "1", "1")))
    S = F("1.27")
    T = S + sum((a - 1) * ((w[i] if a < 1 else W[i]) ** 2) for i, a in enumerate(h))
    assert T < F("1.100")
    a = F("5.7998")
    if small:
        m, q, u, b, c = map(F, ("1.44", ".52", ".178", "2.1", "5"))
    else:
        m, q, u, b, c = map(F, ("1.865", ".57", ".209", "1.285", "4.185"))
    # D(t)-q*t is increasing for this lower endpoint a and 0 <= t <= 1.
    assert (2 * m) ** 2 * a > q * (a + q) ** 2
    cost = (2 * m) ** 2 / (a + q)
    assert cost > q and a / 2 + q - cost > b and a + q - cost > c > b > 0
    # Round T upward once. For i>=6 omit the subtraction in d and use
    # the first admissible upper weights on the two neighbouring sites.
    rows = []
    for i in range(1, 7):
        d = S + F("1.1") / h[i] - (w[i] ** 2 if i < 6 else 0)
        r = sum((1 + h[j] / h[i]) * W[j] ** 2 for j in (i - 1, i + 1)) / 4
        rows.append(up(d / c + (1 / b - 1 / c) * r))
    assert max(rows) < q
    trial = sum(t * t for t in w[1 : (2 if small else 4)])
    assert u * (F("5.8") + u) < trial
    assert a - q + u >= F("5.4388")
    return dict(
        row_bounds=[show(x) for x in rows],
        weighted_sum_upper=show(up(T)),
        vector_trial_norm_squared_lower=show(down(trial)),
        gap_lower=show(a - q + u),
    )


def cell(lo):
    lam = 169 / (32 * lo**2)
    # Use round-down sqrt(3/2) and round-up sqrt(2).
    a, b = F("1.22474487"), F("1.41421357")
    assert a * a < F(3, 2) and b * b > 2
    cell_amplitude = a - b * lam * F(8, 9)
    assert cell_amplitude > 0 and cell_amplitude**2 > F(".3047")
    # Direct check of the number printed in the image, conditional on
    # the author's log derivative estimate.
    phi = (1 + F("2.23606797")) / 2
    assert (2 * phi - 1) ** 2 < 5
    g = 3 * phi / (3 + phi)
    original = a - b * lam / g
    assert original > 0 and original**2 > F(".253")
    return dict(
        image_formula_lower=show(down(original**2)),
        local_two_shell_lower=show(down(cell_amplitude**2)),
    )


def main():
    p = primes(85000)
    lo, hi = machin()
    w, W, bounds = weights(p, lo, hi)
    result = dict(
        contact=contact(p),
        series=bounds,
        cell=cell(lo),
        one_or_two_faces=schur(w, W, True),
        three_or_more_faces=schur(w, W),
    )
    print(json.dumps(result, indent=2, sort_keys=True))


if __name__ == "__main__":
    main()
