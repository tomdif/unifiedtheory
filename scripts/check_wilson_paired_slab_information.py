"""Check the finite identities used in WILSON_PAIRED_SLAB_INFORMATION.md."""
import argparse
from fractions import Fraction as F
from itertools import product
import json
import os

from flint import arb, ctx


def interval(x):
    y = F(x)
    return arb(y.numerator)/y.denominator


def xlog(x, ref):
    return interval(x)*interval(x/ref).log()


def check_near_zero(value):
    assert value.contains(0) and abs(value) < arb("1e-32"), value


def dot(a, b):
    return sum(x*y for x, y in zip(a, b))


def mul(a, b):
    return tuple(x*y for x, y in zip(a, b))


def histories(channels, rho, n):
    arrays = [[(F(1),)*len(channels[0])]]
    for _ in range(n):
        arrays.append([tuple(p*(1+s*rho*z)/(2*len(channels)) for p, z in zip(prev, row))
                       for prev in arrays[-1] for row in channels for s in (-1, 1)])
    for level in arrays:
        assert all(sum(p) == 1 for p in zip(*level))
    return arrays


def sign_histories():
    # A correlated four-atom prior with biased marginals. Use two possible
    # real coordinates on each side and independent designs with replacement.
    weights = (F(1, 11), F(5, 11), F(3, 11), F(2, 11))
    left = [(-1, F(3, 5), F(-4, 5), 0), (0, F(4, 5), F(-3, 5), 1)]
    right = [(F(3, 5), 0, F(5, 13), -1), (F(-4, 5), -1, F(-12, 13), 0)]
    n = 3
    cells = leaves = 0
    for rho in (F(1, 2), F(1, 5), F(1, 20)):
        a, b = histories(left, rho, n), histories(right, rho, n)
        full = arb(0)
        for u, v in product(a[n], b[n]):
            full += xlog(dot(weights, mul(u, v)), dot(weights, u)*dot(weights, v))
            leaves += 1
        table = arb(0)
        square = F(0)
        for i, j in product(range(n), repeat=2):
            for u, v in product(a[i], b[j]):
                m = mul(weights, mul(u, v))
                mass = sum(m)
                cond = tuple(z/mass for z in m)
                for e, f in product(left, right):
                    x, y, z = dot(cond, e), dot(cond, f), dot(cond, mul(e, f))
                    cov = z-x*y
                    info = arb(0)
                    for s, t in product((-1, 1), repeat=2):
                        joint = (1+s*rho*x+t*rho*y+s*t*rho*rho*z)/4
                        indep = (1+s*rho*x)*(1+t*rho*y)/4
                        assert joint-indep == s*t*rho**2*cov/4
                        info += xlog(joint, indep)
                    lower = rho**4*cov**2/2
                    if cov:
                        assert interval(lower) < info < interval(lower/(1-rho**2)**2)
                    else:
                        check_near_zero(info)
                    table += interval(mass/4)*info
                    square += mass*lower/4
                    cells += 1
        assert interval(square) < full < interval(square/(1-rho**2)**2)
        check_near_zero(table-full)
    return {"paired_record_leaves": leaves, "conditional_information_cells": cells,
            "telescoping_error_upper": "1e-32"}


def binary_information(q, x, y):
    def h(v):
        p = (1+v)/2
        return xlog(p, F(1))+xlog(1-p, F(1))
    return interval(q)*h(x)+interval(1-q)*h(y)-h(q*x+(1-q)*y)


def thinning():
    cases = 0
    for p, x, y, a in product(range(1, 5), range(-3, 4), range(-3, 4), range(1, 5)):
        if x == y:
            continue
        p, x, y, a = F(p, 5), F(x, 6), F(y, 6), F(a, 5)
        assert binary_information(p, a*x, a*y) < interval(a*a)*binary_information(p, x, y)
        cases += 1
    return {"nonconstant_channel_cases": cases}


def slabs():
    # Check the entropy comparison directly by summing the 16 boundary
    # configurations of two slabs in a periodic positive two-state transfer.
    cases = 0
    for n, q in product((20, 40, 60), (F(1, 3), F(4, 5), F(99, 100))):
        def kernel(j, x, y):
            return (1+x*y*q**j)/2
        z = 1+q**n
        def H(j):
            return sum(interval(kernel(j, x, y)*kernel(n-j, x, y)/z)
                       * interval(kernel(j, x, y)).log()
                       for x, y in product((-1, 1), repeat=2))
        center = interval(z).log()+2*H(n//2)-2*H(n)
        for h in range(1, (n-1)//16+1):
            d = n//2-2*h
            info = arb(0)
            total = 0
            for a, b, c, e in product((-1, 1), repeat=4):
                joint = kernel(2*h, a, b)*kernel(d, b, c)*kernel(2*h, c, e)*kernel(d, e, a)/z
                pa = kernel(2*h, a, b)*kernel(n-2*h, b, a)/z
                pb = kernel(2*h, c, e)*kernel(n-2*h, e, c)/z
                info += xlog(joint, pa*pb)
                total += joint
            assert total == 1
            check_near_zero(info-(interval(z).log()+2*H(d)-2*H(n-2*h)))
            assert center < info < center + interval(F(32*h, n))*interval(1+q**(n//4)).log()
            cases += 1
    return {"slab_laws": cases}


def constants():
    assert F(2**20, 512*128) == 16
    assert F(19*18, 10**6)+F(6*3*7, 512) < F(1, 4)
    assert 2*arb(8).sqrt()*arb(-16).exp() < arb("1e-6")
    assert 128*arb(2).log() > 88
    assert interval(F(1, 12)).exp()-1 < interval(F(8698, 100000))
    assert interval(F(-1, 16)).exp() > interval(F(9369, 10000))
    return {"threshold": "1/6", "excited_trace_upper": "0.08698",
            "alternative_threshold": "1/16", "purity_lower": "0.9369"}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--lean", action="store_true")
    args = parser.parse_args()
    ctx.prec = 192
    tests = (sign_histories, thinning, slabs, constants)
    print(json.dumps({f.__name__: f() for f in tests}, indent=2, sort_keys=True), flush=True)
    if args.lean:
        import check_wilson_invariant_return as replay
        replay.AUDITS = ("ProbePaths", "ProbeScale", "GaugeProbeCost", "PairedSlabInformation")
        replay.verify_lean(os.environ.copy())


if __name__ == "__main__":
    main()
