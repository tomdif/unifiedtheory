#!/usr/bin/env python3
"""Rational replay for WILSON_SPIN_RESOLVENT.md.

All prices are upper bounds except the finite prefix masses. Those are
rounded DOWN so that every output tail is covered by the proposed measure.
No spectral truncation or volume-dependent enumeration is used.
"""
import argparse
import json
from functools import lru_cache
from math import isqrt
from pathlib import Path

from flint import fmpq as F

OUT = Path(__file__).resolve().parents[1] / "data/wilson_spin_resolvent.json"
GRID = 10**11
ONE = F(1)
A2 = F(161, 208)
# total spin, excess over the support, fraction of marked weight on 1,
# coefficient after removing x (first row) or x^2 (last three)
ROWS = ((4, 0, ONE, ONE), (6, 0, ONE, F(3, 8)), (8, 1, F(27, 35), F(35, 104)), (8, 4, F(0), F(1, 16)))
assert sum(row[3] for row in ROWS[1:]) == A2


def up(q):
    assert q >= 0
    return F((q.p * GRID + q.q - 1) // q.q, GRID)


def down(q):
    assert q >= 0
    return F(q.p * GRID // q.q, GRID)


def sqrt_ceiling(q):
    root = F(1 + isqrt(int(q.p * GRID**2 // q.q)), GRID)
    assert root * root >= q
    return root


def c(n):
    return n * (n + 2)


def w(n):
    return F(2 * c(n), n + 1)


@lru_cache(None)
def ratio(p, k):
    assert 0 <= k < p
    return F(9 * p - 2 * k, 9 * p + 6 * k)


@lru_cache(None)
def pair_bound(k):
    # The budget (i-1)+(j-1) for two distinct old links is at most k.
    worst = pair_bound(k - 1) ** 2 if k else F(0)
    for i in range(1, (k + 2) // 2 + 1):
        j = k + 2 - i
        for u in (1, 2):
            for v in (1, 2):
                denom = (w(i) * w(u) + w(j) * w(v)) / 6
                worst = max(worst, F(c(i) * c(u) + c(j) * c(v), 3) / denom**2)
    root = min(ONE, sqrt_ceiling(worst))
    assert root >= F(791, 1000)
    return root


def cubic():
    # Price of B(f1,f2) divided by x^3, in units of 1/384.
    # Entries are (total spin, excess, disjoint triples), price.
    rows = [
        ((4, 0, 1), ONE),
        ((12, 8, 1), ONE),
        ((10, 3, 2), 9 * F(7, 9)),
        ((12, 5, 2), 9 * F(65, 96)),
        ((10, 3, 2), 24 * F(15, 26) * F(7, 9)),
        ((12, 5, 2), 24 * F(15, 26) * F(65, 96)),
        ((10, 0, 3), 12 * F(8, 13)),
        ((12, 2, 3), 12 * F(8, 13) * F(23, 28)),
    ]
    count = 18 * 4 + 14 * 8
    rows += [
        ((8, 0, 2), F(count, 4)),
        ((10, 1, 2), F(count, 4) * F(11, 12)),
        ((10, 1, 2), F(9 * count, 52) * F(11, 12)),
        ((12, 2, 2), F(9 * count, 52) * F(13, 15)),
    ]
    # Cube corner. Couple both derivative links before taking absolute values.
    rows += [
        ((6, 0, 0), F(4)),
        ((10, 2, 0), 16 * F(19, 39) * F(3, 4) * sqrt_ceiling(F(3)) * F(43, 51)),
        ((12, 3, 0), 16 * F(1, 13) * F(9, 4) * sqrt_ceiling(F(2)) * F(17, 21)),
    ]
    assert sum(b for _, b in rows) / 384 < F(545197, 10**6)
    return [(s, b / 384) for s, b in rows]


class Prices:
    def __init__(self, d):
        self.x = F(2, 3) * d
        self.y = A2 * self.x**2
        self.alpha = 1 - 2 * (self.x + self.y)
        assert self.alpha > 0
        # Keep caches local to a single radius.
        self.value = lru_cache(None)(self.value)
        self.envelope = lru_cache(None)(self.envelope)

    def value(self, p, k, t, n):
        assert p % 2 == 0 and k >= 0 and p - k >= max(4, 3 * t) and t >= 0
        if not n:
            return ONE
        result = self.alpha
        for j, (q, h, b, z) in enumerate(ROWS):
            coeff = self.x if j == 0 else self.x**2 * z
            result += 2 * coeff * self.encounter(p, k, t, q, h, b, n - 1)
        assert self.alpha <= result <= 1
        return up(result)

    def envelope(self, L, k0, n):
        # Max R(p,k)*value(p,k,0,n) over even p<=L, k>=k0.
        if L < k0 + 4:
            return F(0)
        r = self.envelope(L - 2, k0, n)
        for k in range(k0, L - 3):
            if ratio(L, k) <= r:
                break
            r = max(r, ratio(L, k) * self.value(L, k, 0, n))
        return r

    def encounter(self, p, k, t, q, h, b, n):
        """Bound one interaction followed by n more levels of the estimate."""
        L = p + q
        D = k + h

        def tagged(i, j, r):
            if j < 0 or i - j < max(4, 3 * r):
                return F(0)
            return ratio(i, j) * self.value(i, j, r, n)

        def J(j):
            return self.envelope(L, j, n)

        j0 = J(0)
        residual = J(max(0, k - q))
        # For each group of unaligned marks in a multiple contact. A
        # single leftover mark costs at most sqrt(5/8) <= pair_bound(k).
        multi = min(pair_bound(k) * residual, (j0 + J(1)) / 2)
        triple = min(residual / 2, max((j0 + 3 * J(3)) / 8, (j0 + 2 * J(6)) / 6, J(3) / 2))
        corner = F(354, 1000) * min(2 * residual, j0 + J(2))
        assert 0 <= triple <= multi and 0 <= corner <= multi

        def charge(in_path, high):
            keep = max(0, t - in_path)
            result = F(0)
            if b:
                r = keep + 1
                single = (tagged(L, D + 1, r) + tagged(L - 2, D - high, r)) / 2
                price = max(multi, single)
                if in_path:
                    if q == 4:
                        price -= (price - triple) / 4
                    else:
                        price -= F(2, 9) * min(price - corner, (price - triple) / 2)
                result += b * price
            if b < 1:
                # A central 2 on the (8,1) row misses both outside paths.
                r = keep + (2 if h == 1 else 1)
                top = tagged(L, D + 1, r)
                if high:
                    other = max(
                        tagged(L - 4, D - 2, r), tagged(L - 4, D - 3, r), tagged(L - 2, D - 1, r)
                    )
                    single = F(15, 32) * (top + other)
                else:
                    single = (top + tagged(L - 2, D - 1, r)) / 2
                result += (1 - b) * max(multi, single)
            return result

        # The old marked link is sampled in proportion to w.
        eligible = F(27 * t, 9 * p - 2 * k)
        high_cap = min(ONE, F(16 * k, 9 * p - 2 * k))
        assert 0 <= eligible <= 1

        def mix(a, b):
            return max(b, eligible * b + (1 - eligible) * a)

        lo = charge(0, 0)
        lt = charge(1, 0) if t else lo
        result = mix(lo, lt)
        if k:
            hi = charge(0, 1)
            ht = charge(1, 1) if t else hi
            result = min(
                result + high_cap * max(F(0), hi - lo, ht - lt), mix(max(lo, hi), max(lt, ht))
            )
        assert 0 <= result <= 1
        return result


def replay(d, depth=9, limit=128, depth_pair=5, goal=F(23, 50)):
    assert limit % 2 == 0 and limit >= 16 and depth >= 1 and depth_pair >= 1
    z = Prices(d)
    x, y, alpha = z.x, z.y, z.alpha
    source = []
    # A source term of size <=p, total starting mass M, and bound r on
    # its total price after applying the normalized linear resolvent.
    for s, b in cubic():
        source.append((s[0], 2 * x**3 * b / alpha**2, z.value(*s, depth)))
    for p, k, _, a in ROWS[1:]:
        t = 1 if k == 4 else 2
        for q, h, b, g in ROWS[1:]:
            source.append((p + q, x**4 * a * g / alpha**2, z.encounter(p, k, t, q, h, b, depth)))
    total = sum(M * r for _, M, r in source)
    # Distribution of the maximum increase in total spin for an
    # undiscounted linear resolvent. The (6,0) incidence adds at most 6.
    tails = {i: ONE for i in range(-8, 1, 2)}
    step6 = F(3, 8) * x * x
    for i in range(2, limit + 1, 2):
        tails[i] = up(2 * (x * tails[i - 4] + step6 * tails[i - 6] + (y - step6) * tails[i - 8]))
        assert 0 <= tails[i] <= tails[i - 2]

    def atom(r, n, i):
        if i < n:
            return F(0)
        return min(r, tails[i - n]) - min(r, tails[i + 2 - n])

    prefixes = {}
    raw = {}
    r = {}
    improvement = F(0)
    for i in range(4, limit + 1, 2):
        if i >= 8:
            r[i] = up((z.envelope(i, 0, depth_pair) + z.envelope(i, 1, depth_pair)) / 2)
            if i > 8:
                assert r[i - 2] <= r[i] <= 1
            raw[i] = sum((prefixes[j] * prefixes[i - j] for j in range(4, i - 3, 2)), F(0))
            improvement += (1 - r[i]) * raw[i]
        rhs = sum(M * atom(v, n, i) for n, M, v in source)
        rhs += sum(raw[j] * atom(r[j], j, i) for j in raw)
        prefixes[i] = down(rhs)
        assert 0 <= prefixes[i] <= rhs
    lower = sum(prefixes.values())
    # Place the unused mass at infinity. Each output prefix is at
    # least its input prefix. The total mass inequality gives all tails.
    assert lower <= goal < F(1, 2)
    slack = goal - (total + goal**2 - improvement)
    assert slack > 0, (str(d), str(down(total)), str(down(improvement)), str(goal))
    margin = alpha * (F(1, 2) - goal)
    gap = min(18 * margin, 12 * margin + 12 * (1 - A2) * x)
    return dict(
        d=str(d),
        x=str(x),
        y=str(y),
        alpha=str(alpha),
        grid=GRID,
        depth=depth,
        max_spin=limit,
        pair_depth=depth_pair,
        c3_upper=str(up(sum(b for s, b in cubic()))),
        source_upper=str(up(total)),
        nonlinear_saving_lower=str(down(improvement)),
        finite_total=str(lower),
        mass=str(goal),
        slack_lower=str(down(slack)),
        gap=str(gap),
        gap_floor_millionths=int(10**6 * gap),
        prices=z.value.cache_info().currsize,
        finite_grid_masses=[int(GRID * v) for v in prefixes.values()],
        pair_grid_bounds=[int(GRID * v) for v in r.values()],
    )


def main():
    if not __debug__:
        raise RuntimeError("Use Python with assertions enabled")
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--write", action="store_true")
    args = parser.parse_args()
    out = [
        replay(F(101, 250), 6, 96, 4, F(101, 500)),
        replay(F(4183, 10000), 7, 96, 4, F(143, 500)),
        replay(F(17, 40), 8, 96, 5, F(71, 200)),
        replay(F(43, 100), 9, 128, 5, F(91, 200)),
        replay(F(861, 2000), 10, 152, 6, F(47, 100)),
    ]
    for record in out:
        print(json.dumps({k: v for k, v in record.items() if not isinstance(v, list)}, indent=2))
    if args.write:
        OUT.write_text(json.dumps(out, indent=2) + "\n")
    else:
        assert out == json.loads(OUT.read_text())


if __name__ == "__main__":
    main()
