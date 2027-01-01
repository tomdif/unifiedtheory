#!/usr/bin/env python3
"""Exact two-spin and spectral checks for WILSON_TYPICAL_PATCH.md."""
import argparse
from fractions import Fraction as Q
from math import isqrt
import json
from pathlib import Path

OUTPUT = Path(__file__).resolve().parents[1] / "data" / "wilson_typical_patch.json"
C = Q(13, 25)


def check(ok, label):
    if not ok:
        raise ArithmeticError(label)


def controls():
    """Two unbiased spins with correlation r<0, reading (X-Y)/2."""
    count = high = low = 0
    for L in (2, 3, 5, 8):
        for b in (Q(1, 2*L**2), Q(1, 2000), Q(1, 4), C, Q(2), Q(3)):
            r = -1+b/L**2
            norm = (1-r)/2
            check(-1 < r < 0 and norm > 0, "normalized pair law")
            # H has positive eigenvalues 1+r, 1-r, 2. Only b can violate (4).
            eta = max(Q(0), b*(C-b))
            check(min(L**2*(1-r), 2*L**2) > C, "remaining rates")
            # P first averages X, then Y, then X. Only its Y direction survives.
            u = Q(144)/(144+C/L**2)
            x = r*r
            v = (1+u)/2
            weight = norm**2
            for j in (0, 1, 4, 9, 25):
                n = 2*j
                m = weight*x**n*(x-u)/(1-u)
                if n == 0:
                    m -= (norm-weight)*u/(1-u)
                tail = weight if x >= v else Q(0)
                high += int(x >= v)
                low += int(x < v)
                loss = u**(n+1)/(n+1)
                check(((v-u)*v**n+loss)*tail <= (1-u)*m+loss*norm,
                      "signed moment converts to tail")
                for a in (1, 100, 10000):
                    # Exact comparison with (sqrt(memory) + sqrt(error))^2.
                    memory = norm/(1+a*b)
                    error = (1+2*isqrt(j))**2*norm/(a*L**2)
                    gap = m-a*eta/C-memory-error
                    check(gap <= 0 or gap**2 <= 4*memory*error, "moment bound")
                    check(norm*b/(1+a*b)**2 <= Q(1, 4*a), "odd energy")
                    count += 1
    check(high > 0 and low > 0, "both sides")
    return dict(moment_tests=count, above_threshold=high, below_threshold=low)


def scalar_checks():
    count = 0
    for i in range(1, 9):
        u = Q(i, 9)
        v = (2+u)/3
        for k in range(25):
            x = Q(k, 24)
            for n in (0, 1, 2, 7, 20, 80):
                check((u-x)*x**n <= u**(n+1)/(n+1), "negative moment")
                check((1-x**n)**2 <= n*(1-x), "sweep drift")
                if x >= v:
                    check((x-u)*x**n >= (v-u)*v**n, "upper interval")
                a = Q(n+1, 2)
                rate = 16*x
                check(C*(1-1/(1+a*rate))-rate <= a*(C*rate-rate**2)/(1+a*rate),
                      "regularization")
                count += 1
    return count


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--write", action="store_true")
    args = parser.parse_args()
    out = dict(scalar_checks=scalar_checks(), spin_pair=controls(),
               scope="Finite scalar and two-spin comparisons only. No Wilson memory input.")
    raw = json.dumps(out, sort_keys=True, indent=2)+"\n"
    if args.write:
        OUTPUT.write_text(raw)
    print(raw, end="")


if __name__ == "__main__":
    main()
