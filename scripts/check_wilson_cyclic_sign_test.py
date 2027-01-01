"""Check the finite assignment and stopping identities in WILSON_CYCLIC_SIGN_TEST.md."""
import argparse
from fractions import Fraction as F
from itertools import product
import json
from math import prod
import os

from flint import arb, ctx


def interval(x):
    y = F(x)
    return arb(y.numerator)/y.denominator


def zero(value):
    assert value.contains(0) and abs(value) < arb("1e-34"), value


def channels(n, theta, rho):
    # Hidden spin x. The visible second list is a single fair b.
    # Conditional on x each response in the first list has mean rho*x.
    joint, forecast = {}, {}
    for t in range(n+1):
        for b, signs in product((-1, 1), product((-1, 1), repeat=t)):
            ps = [(1+b*x*theta)/4*prod((1+r*x*rho)/2 for r in signs)
                  for x in (-1, 1)]
            joint[b, signs] = sum(ps)
            forecast[b, signs] = rho*(ps[1]-ps[0])/sum(ps)
    return joint, forecast


def gram(joint, q, n):
    # The Gram matrix on b has equal diagonal entries 1/2.
    rows = list(product((-1, 1), repeat=n))
    for b in (-1, 1):
        assert sum(joint[b, row] for row in rows) == F(1, 2)
    h = sum(interval(joint[1, row]*joint[-1, row]).sqrt() for row in rows)
    return (arb(1)/2+h)**q+(arb(1)/2-h)**q


def histories():
    leaves = branches = crossings = cases = 0
    L = arb(1)/4
    for q, (theta, rho), start in product(
            (2, 3, 4),
            ((F(1, 3), F(1, 4)), (F(4, 5), F(1, 2)), (F(19, 20), F(9, 10))),
            (0, 1)):
        n = 2
        joint, forecast = channels(n, theta, rho)
        early = gram(joint, q, start)
        final = gram(joint, q, n)
        mass = overlap = loss = total = paid = clipped = prob = moment = arb(0)
        for labels in product((-1, 1), repeat=q):
            # Depth-first recursion over all A signs conditional on B.
            # Store costs at the parent, before either successor is chosen.
            stack = [((), F(1), F(1), arb(0), arb(0), None)]
            while stack:
                prefix, p, r, cost, c, at_stop = stack.pop()
                w = 2*interval(p*r).sqrt()/interval(p+r)
                t = len(prefix)
                if t == n*q:
                    leaves += 1
                    weight = interval((p+r)/2**(q+1))
                    mass += weight
                    overlap += weight*w
                    total += weight*cost
                    loss += weight*c
                    moment += weight*(cost/2).exp()
                    if at_stop is not None:
                        assert cost > L
                        crossings += 1
                        prob += weight
                        paid += weight*at_stop
                        clipped += weight*L
                    else:
                        assert cost <= L
                        paid += weight*cost
                        clipped += weight*cost
                    continue
                branches += 1
                i = t % q
                row = prefix[i::q]
                u, v = (forecast[labels[j % q], row] for j in (i, i+1))
                if t >= q*start and u != v:
                    a = sum(interval((1+sign*u)*(1+sign*v)).sqrt()/2
                            for sign in (-1, 1))
                    x = interval((u-v)**2/8)
                    assert interval(1-rho*rho)*(1-a) < x < 1-a
                    new = cost+w*x
                    if at_stop is None and new > L:
                        assert cost <= L
                        at_stop = cost
                    cost = new
                    c += w*(1-a)
                for sign in (-1, 1):
                    stack.append((prefix+(sign,), p*(1+sign*u)/2, r*(1+sign*v)/2,
                                  cost, c, at_stop))
        zero(mass-1)
        zero(overlap-final)
        zero(loss-(early-final))
        assert interval(1-rho*rho)*loss < total < loss < 1
        assert moment < 2
        if prob > 0:
            assert total-paid < prob
            assert paid < clipped
            assert total < clipped+prob
        else:
            zero(paid-total)
            zero(clipped-paid)
        assert total < L+prob
        cases += 1
    assert crossings > 0
    return {"laws_and_windows": cases, "record_leaves": leaves,
            "prefix_checks": branches, "leaves_with_crossing": crossings,
            "interval_tolerance": "1e-34"}


def constants():
    s = 1/(1+F(8698, 100000))
    for q in (2, 3):
        assert interval(F(-q, 12)).exp() < interval(s**q+(1-s)**q)
    assert interval(s**4+(1-s)**4) < interval(1-F(2836, 10000)) < interval(F(-1, 3)).exp()
    assert F(1, 4)+F(1, 30) == F(17, 60) < F(2836, 10000)
    return {"copies": 4, "cost_limit": "1/4", "tail_target": "1/30",
            "mean_from_tail": "17/60", "mean_target": "0.2836",
            "excited_trace_upper": "0.08698"}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--lean", action="store_true")
    args = parser.parse_args()
    ctx.prec = 192
    tests = (histories, constants)
    print(json.dumps({f.__name__: f() for f in tests}, indent=2, sort_keys=True), flush=True)
    if args.lean:
        import check_wilson_invariant_return as replay
        replay.AUDITS = ("ProbePaths", "ProbeScale", "GaugeProbeCost",
                         "PairedSlabInformation", "CyclicSignTest")
        replay.verify_lean(os.environ.copy())


if __name__ == "__main__":
    main()
