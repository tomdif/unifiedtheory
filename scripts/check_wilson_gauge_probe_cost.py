"""Rational checks of WILSON_GAUGE_PROBE_COST.md and its local sharpness."""
import argparse
from collections import defaultdict
from fractions import Fraction as F
from functools import lru_cache
import json
import os

from flint import arb, ctx


@lru_cache(None)
def moment(m):
    # Exact round S^3 moment of the monomial with exponents m.
    if any(k % 2 for k in m):
        return F(0)
    if not sum(m):
        return F(1)
    i = next(i for i, k in enumerate(m) if k)
    return F(m[i]-1, 2+sum(m))*moment(tuple(k-2*(j == i) for j, k in enumerate(m)))


def shift(m, i, k=1):
    return tuple(x+k*(j == i) for j, x in enumerate(m))


def multiply(poly, a):
    out = defaultdict(int)
    for m, value in poly.items():
        out[m] += 2*value
        for i, x in enumerate(a):
            if x:
                out[shift(m, i)] += value*x
    return out


def integrate(poly, i=0, k=0):
    return sum(c*moment(shift(m, i, k)) for m, c in poly.items())


def tilted_sphere():
    base = {(0, 0, 0, 0): 1}
    examples = 0
    for pattern in range(8):
        poly = base
        for n in range(1, 10):
            axis = (pattern+n) % 4
            # Rational unit directions, including signs and rotations.
            a = [0]*4
            a[axis] = F((-1)**(n+pattern)*3, 5)
            a[(axis+1+(pattern % 3)) % 4] = F((-1)**(n*pattern)*4, 5)
            poly = multiply(poly, a)
            norm = integrate(poly)
            assert norm > 0
            means = [integrate(poly, i, 1)/norm for i in range(4)]
            var = [integrate(poly, i, 2)/norm for i in range(4)]
            assert sum(var) == 1
            assert sum(x*x for x in means) <= F(n, n+9)
            for x, v in zip(means, var):
                assert x*x <= v and 9*x*x <= n*(1-v)
                examples += 1
    return {"coordinate_mean_checks": examples, "joint_direction_checks": examples//4}


def repeated_axis():
    poly = {(0, 0, 0, 0): 1}
    for n in range(1, 257):
        poly = multiply(poly, (1, 0, 0, 0))
        m = integrate(poly, 0, 1)/integrate(poly)
        assert F(9, n+9) <= 1-m*m <= F(18, 2*n+5)
    return {"exact_repetitions_through": n,
            "lower_and_upper_times_n": [str(F(9*n, n+9)), str(F(18*n, 2*n+5))]}


def contraction():
    ctx.prec = 128
    count = 0
    for n in (0, 1, 2, 8, 10, 24, 100, 10**4, 10**10):
        d = 4-F(n, n+9)
        assert 3/d == 1-F(3, n+12)
        for j in range(1, 201):
            x = arb(j)/2400
            loss = arb(36)/(13*(n+12))
            assert (1+(1-arb(3)/(n+12))*x).log() < (1-loss)*(1+x).log()
            count += 1
    assert F(72, 13*8) == F(9, 13)
    return {"interval_log_checks": count, "limiting_coefficient": "9/13"}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--lean", action="store_true")
    args = parser.parse_args()
    checks = (tilted_sphere, repeated_axis, contraction)
    print(json.dumps({f.__name__: f() for f in checks}, indent=2, sort_keys=True), flush=True)
    if args.lean:
        import check_wilson_invariant_return as replay
        replay.AUDITS = ("ProbePaths", "ProbeScale", "GaugeProbeCost")
        replay.verify_lean(os.environ.copy())


if __name__ == "__main__":
    main()
