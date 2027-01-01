"""Exact certificate for WILSON_SLICED_CIRCUITS.md. No dependencies."""

from fractions import Fraction as Q
from functools import lru_cache
from math import comb, factorial
from pathlib import Path
import argparse
import json

DATA = Path(__file__).resolve().parents[1] / "data/wilson_sliced_circuits.json"
if not __debug__:
    raise RuntimeError("Assertions must be enabled")


@lru_cache(None)
def moment(d, n):
    """Number of unrestricted returns of n steps in Z^d."""
    if n % 2:
        return 0
    if d == 1:
        return comb(n, n // 2)
    return sum(comb(n, k) * comb(k, k // 2) * moment(d - 1, n - k) for k in range(0, n + 1, 2))


def step(d, u, v, first=False):
    """lambda v - (2d-1) u, or lambda v - 2d u for B2."""
    f = 2 * d - 1 + int(first)
    return [a - f * b for a, b in zip([0] + v, u + [0, 0])]


def returns(d, n):
    """Cyclically nonbacktracking counts with fixed first step."""
    a, b = [2], [0, 1]
    c = [0, 0]
    for m in range(2, n + 1):
        a, b = b, step(d, a, b)
        t = sum(v * moment(d, i) for i, v in enumerate(b)) + (2 * d - 2) * int(m % 2 == 0)
        assert t >= 0 and t % (2 * d) == 0
        c.append(t // (2 * d))
    return c


def squared_l2(d, k):
    a, b = [1], [0, 1]
    for i in range(2, k + 1):
        a, b = b, step(d, a, b, first=i == 2)
    return sum(v * w * moment(d, i + j) for i, v in enumerate(b) for j, w in enumerate(b))


def independent(d):
    """Check both polynomials by direct path recursion."""
    zero = (0,) * d
    counts = {(zero, -1): 1}
    for i in range(1, 13):
        new = {}
        for (x, last), c in counts.items():
            for j in range(2 * d):
                if j ^ 1 == last:
                    continue
                y = list(x)
                y[j // 2] += 1 - 2 * (j % 2)
                k = (tuple(y), j)
                new[k] = new.get(k, 0) + c
        if i <= 8:
            # Rotate and reflect the first step through all 2d options.
            s = {}
            for (x, last), c in new.items():
                if i == 1 and last != 0:
                    continue
                for j in range(2 * d):
                    a = list(x)
                    a[0] *= 1 - 2 * (j % 2)
                    a[0], a[j // 2] = a[j // 2], a[0]
                    z = tuple(a)
                    s[z] = s.get(z, 0) + c
            assert sum(c * c for c in s.values()) == squared_l2(d, i)
        if i == 1:
            new = {k: 1 for k in new if k[1] == 0}
        counts = new
        assert sum(c for (x, last), c in new.items() if x == zero and last != 1) == returns(d, i)[i]


def upper(q, n=14):
    a = -(-q.numerator * 10**n // q.denominator)
    return f"{a//10**n}.{a%10**n:0{n}d}"


def walk(d, x, k):
    independent(d)
    c = returns(d, 2 * k)
    small = sum(a * x**i for i, a in enumerate(c))
    h = squared_l2(d, k)
    tail = h * x ** (2 * k + 1) / (1 - (2 * d - 1) * x)
    assert tail > 0
    return small + tail, dict(
        k=k,
        rooted_through_14=c[:15],
        squared_l2=h,
        short_upper=upper(small),
        tail_upper=upper(tail),
        sum_upper=upper(small + tail),
    )


def bessel(b, n, m):
    """Series for I_n, first omitted ratio bounds the whole tail."""
    part = lambda i: (b / 2) ** (2 * i + n) / (factorial(i) * factorial(i + n))
    lo = sum(part(i) for i in range(m))
    r = (b / 2) ** 2 / ((m + 1) * (m + n + 1))
    return lo, lo + part(m) / (1 - r)


def main():
    x, y, z = map(Q, (".194", ".2776", ".555"))
    A, B, w, K = map(Q, (".0154", ".07055", ".26046", ".0465"))
    f3, rx = walk(3, x, 64)
    f2, ry = walk(2, y, 32)
    assert f3 < A and f2 < Q(".019222")
    q = 2 * (A + B)
    assert f2 + 2 * A * y / (1 - 3 * y) < B
    r = {
        "Y_continuation": 2 * A + 3 * y,
        "Y_isolated": A + 4 * y * (2 * A + 3 * y),
        "Y_adjacent": A + y + 3 * y * (A + 3 * y),
        "Z_one": q + z,
        "Z_two": q + 2 * z * (q + z),
        "Z_four": q + z + z * (q + z * (q + z * (q + z))),
        "price": w**6 / (x**3 * y**2 * z),
        "root": A**3 * B**2 * z / K**6,
    }
    assert max(r.values()) < 1
    ur = {}
    for b, t in [
        ("1.012", "1.072"),
        ("1.02", "1.064"),
        ("1.05", "1.036"),
        ("1.08", "1.010"),
        ("1.09", "1.002"),
        ("1.092", "1.0003"),
    ]:
        u = bessel(Q(b), 2, 30)[1] / bessel(Q(b), 1, 30)[0]
        assert u * Q(t) < w
        ur[b] = dict(u_upper=upper(u), area_multiplier=t)
    out = dict(
        X=rx,
        Y=ry,
        Y_activation_upper=upper(f2 + 2 * A * y / (1 - 3 * y)),
        rows_upper={k: upper(v) for k, v in r.items()},
        price=str(w),
        root_bound=str(K),
        wilson=ur,
    )
    return json.dumps(out, indent=2, sort_keys=True) + "\n"


if __name__ == "__main__":
    p = argparse.ArgumentParser()
    p.add_argument("--write", action="store_true")
    result = main()
    if p.parse_args().write:
        DATA.write_text(result)
    assert result == DATA.read_text()
    print(result, end="")
