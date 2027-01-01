#!/usr/bin/env python3
"""Checks for WILSON_THIN_CLOCK.md. Includes no measured Wilson data."""

import argparse
from fractions import Fraction as Q
from itertools import combinations_with_replacement, product
import json
from math import exp, floor, log, log1p
from pathlib import Path

if not __debug__:
    raise RuntimeError("Run without -O to enable the certificate checks.")


def packing():
    for j in range(2049):
        u = Q(j, 2048)
        b = int(u >= Q(1, 2))
        assert 2*u*u <= min(u+b, 3*u-b)
    branches = [0, 0]
    sharp = 0
    for length in range(1, 10):
        for a in combinations_with_replacement(range(9), length):
            k = max(1, (sum(a)+3)//8)
            assert sum(a) <= 8*k+4
            b = sum(u >= 4 for u in a)
            branches[int(b > k)] += 1
            squares = sum(u*u for u in a)
            limit = 64*k+16
            assert squares <= limit
            sharp += int(squares == limit)
    assert sharp > 0 and min(branches) > 0
    return dict(rounded_low=branches[0], rounded_high=branches[1], equality=sharp)


def aspects():
    # A rational lower bound on r follows from log(H)-log(H-1/4)>=1/(4H).
    checks = 0
    for k in (1, 2, 3, 5, 9, 11, 19, 72):
        h = Q(2*k+1, 2)
        d = 1/(4*h*h)
        assert d*h == 1/(4*h)
        assert (1+d)*log(h-Q(1, 4)) < log(h)
        for n in (int(2/d), int(2/d)+1, 10**6):
            x = n
            for _ in range(128):
                y = floor((1+d)*x)
                assert (1+d/2)*x <= y <= (1+d)*x
                x = y
                checks += 1
    return dict(integer_steps=checks, conservative_increment="1/(4H^2)")


def symmetric_transfer():
    # Z=K * [1+exp(-a V)]^p * product_i [1+exp(-b l_i)]^(V/l_i).
    # For each clock the three transverse factors are a common exponential.
    tests = 0
    long_boxes = 0
    worst = 0.0
    for k, p, n, b in product((1, 2, 5), (1, 4), (2**10, 2**16, 2**27), (8, 20, 40)):
        s = 4
        a = 1.25/n**3

        def phi(v):
            return log1p(exp(-v))

        def f(t, x):
            return (log(k)+p*phi(a*t*x*n*n)+x*n*n*phi(b*t)
                    +t*n*n*(phi(b*x)-x*phi(b*n)/n))

        first = f(s, n)
        if first > 12:
            continue
        h = max(1, floor(exp(first)+0.5))+0.5
        assert first <= log(h)+1e-12
        r = log(h)/log(h-0.25)
        if n*(r-1) < 2:
            continue
        t, x = s, n
        while 2*t <= n//2:
            y = floor(r*x)
            assert y >= (1+(r-1)/2)*x-1e-6
            assert f(2*t, x) <= log(h-0.25)+1e-11
            assert f(2*t, y) <= (y/x)*f(2*t, x)+1e-11
            assert f(2*t, y) <= log(h)+1e-11
            x, t = y, 2*t
            tests += 1
        m = x//n
        if m > 1:
            long_boxes += 1
        assert abs(f(n, m*n)-f(m*n, n)) < 1e-11
        cost = f(n//2, m*n)-f(n, m*n)/2
        assert -1e-11 <= cost <= log(h)+1e-11
        worst = max(worst, cost/log(h))
    assert long_boxes > 0
    return dict(iterations=tests, long_cases=long_boxes, max_cost_over_bound=worst)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--write", action="store_true")
    args = parser.parse_args()
    record = dict(scope="Trace rounding, integer aspects and synthetic symmetric transfers.",
                  packing=packing(), aspects=aspects(), spectra=symmetric_transfer())
    result = json.dumps(record, indent=2, sort_keys=True, allow_nan=False)+"\n"
    if args.write:
        (Path(__file__).resolve().parents[1]/"data"/"wilson_thin_clock.json").write_text(result)
    print(result, end="")


if __name__ == "__main__":
    main()
