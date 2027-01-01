#!/usr/bin/env python3
"""Interval proof of the numerical threshold in WILSON_SIZE_AVERAGE.md."""
import argparse
from fractions import Fraction as Q
import json
from pathlib import Path
from flint import arb as A, ctx

OUTPUT = Path(__file__).resolve().parents[1] / "data" / "wilson_size_average.json"


def check(condition, label):
    if not condition:
        raise ArithmeticError(label)


def product(p, q):
    out = [Q(0)]*(len(p)+len(q)-1)
    for i, x in enumerate(p):
        for j, y in enumerate(q):
            out[i+j] += x*y
    return out


def lower_bound():
    ctx.prec = 192
    p = [1, -5, 1, -1]
    q = [3, Q(-3, 2), 1]
    b = product([1, -1], [1, Q(-1, 2), Q(1, 4), Q(-1, 2)])
    pb, qb = product(p, b), product(q, b)

    def primitive(t):
        u = (-t).exp()

        def term(z, i):
            return A(z.numerator)*u**i/(i*z.denominator)
        return (sum(term(z, i)*(t+A(1)/i) for i, z in enumerate(pb, 1)) -
                sum(term(z, i) for i, z in enumerate(qb, 1)))

    start, stop = A(7)/2, A(18)
    limit = Q(302, 10000)
    check((-start).exp() < A(limit.numerator)/limit.denominator, "u range")
    check(Q(1, 2)-16*limit-limit**2 > 0, "uniform sign of s")
    check(1-limit/2-limit**3/2 > 0, "sign of B")
    u = (-start).exp()
    check((1+u*u)/(1+u)**2 > A("0.94"), "amplification")
    xi = 11/(3*A.pi()**2)
    j_lower = primitive(start)-primitive(stop)
    check(A("0.09810652") < j_lower/xi < A("0.09810653"), "certified integral")
    return dict(power_coefficients=[str(x) for x in qb],
                log_coefficients=[str(x) for x in pb],
                range_x=[7, 36], precision_bits=ctx.prec,
                lower_integral_over_xi=["0.09810652", "0.09810653"])


def controls():
    t = Q(981, 10000)
    cap = 21
    check(cap >= 2/t, "cap")
    for i in range(1001):
        a = Q(i, 1000)
        reciprocal = min(cap, 1/a) if a else cap
        check(reciprocal >= 2/t-a/t**2, "arithmetic to reciprocal")
    j = Q(9, 250)
    left, right = Q(0), Q(0)
    for i in range(1, 121):
        factor = 1-Q(1, i+1)
        weight = Q(1, i)
        a = Q(i, 123)
        jm = j*factor
        b = jm**2/a
        left += j**2*weight*factor**3*min(cap, 1/a)
        right += weight*factor*b
        check(left <= right, "finite reciprocal sum")
        check((1-factor**3)*cap <= 3*(1-factor)*cap, "cubic loss")
    return dict(tangent_cases=1001, sum_prefixes=120, capped_at=cap)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--write", action="store_true")
    args = parser.parse_args()
    record = dict(integral=lower_bound(), scalar_checks=controls(),
                  scope="Finite checks, no Wilson covariance input.")
    raw = json.dumps(record, sort_keys=True, indent=2)+"\n"
    if args.write:
        OUTPUT.write_text(raw)
    print(raw, end="")


if __name__ == "__main__":
    main()
