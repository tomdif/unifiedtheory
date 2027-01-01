#!/usr/bin/env python3
"""Check the finite algebra and constants in WILSON_DILATION_RESPONSE.md."""
import argparse
from fractions import Fraction as Q
from itertools import permutations
import json
from math import prod
from pathlib import Path

from flint import arb as A, ctx

OUTPUT = Path(__file__).resolve().parents[1] / "data" / "wilson_dilation_response.json"


def check(condition, msg):
    if not condition:
        raise ArithmeticError(msg)


def constants():
    v = Q(5001, 5000)
    x = Q(29, 4)
    check((1-v/2)*x-Q(8, 5000) > Q(362, 100), "exponent")
    check((1-v/2)*(1+x) > 1, "monotone tail")
    check(A("3.62").exp() > 37, "exponential bound")
    z = (-A(29)/8).exp()
    check(2*(1+z).log()-(1+z*z).log() > A("0.05"), "cost range")
    margin = 8*(Q(37, 38)-Q(1, 37))-3*v**2*(2+(1+x)/37)
    drop = x*Q(37, 38)-6-4*v*(1+x)/37
    check(margin > 0 and drop > 0, "enlargement")
    c, ell = A(".373"), A(".0014")
    loss = ell/2 + c*c*((ell-1)/c).exp()/(9998*ell)
    check(A(".00138340") < loss < A(".00138341"), "taper")
    rows = []
    for t, upper, purity in ((".05", ".04993", ".95"), (".03", ".02995", ".97"),
                             (".01", ".00998", ".99")):
        check(A(upper) < A(t)*(1-loss), "unit-window budget")
        check((-A(t)).exp() > A(purity), "purity")
        rows.append(dict(cap=t, budget=upper, purity=purity))
    return dict(intermediate_margin=str(margin), derivative_margin=str(drop),
                unit_window_loss_upper=".00138341", rows=rows)


def entropy_paths():
    """Product of independent one-dimensional two-level rings, one per axis-line."""
    z = A(4)/5

    def free(shape):
        volume = prod(shape)
        return A(volume)/3 + sum((volume//l)*(1+z**l).log() for l in shape)

    def cost(n):
        return 2*free([n]+[2*n]*3)-free([2*n]*4)

    count = 0
    for n in [6, 14, 32, 80]:
        v = A(n+2)/n
        for order in permutations(range(4)):
            def ent(shape):
                result = []
                for axis in order:
                    l = shape[axis]
                    p = 1/(1+z**l)
                    # The tensor product multiplicity counts parallel lines.
                    hv = -(prod(shape)//l)*(p**v+(1-p)**v).log()/(v-1)
                    result.append(hv)
                    shape[axis] += 2*(l//n)
                return result

            left = ent([n]+[2*n]*3)
            right = ent([2*n]*4)
            r = cost(n)
            direct = r-cost(n+2)
            formula = (v-1)*sum(v**(3-i)*(2*left[i]-right[i]-r) for i in range(4))
            check(abs(direct-formula) < A("1e-30"), "directional entropy identity")
            count += 1
    return dict(paths=count, discrepancy_upper="1e-30")


def control():
    """Exact clipping, time reversal of the slope, taper and terminal truncation."""
    unit = Q(1, 10**6)
    h = [k*unit for k in [57, 40, 64, 67, 43, 60]]
    a = [Q(0)]
    for i, width in enumerate(h):
        # log(1+2/n) >= 2/(n+2).
        check(0 < width <= Q(373, 1000)*Q(2, 10002+2*i), "schedule")
        a.append(a[-1]+width)
    knots = [k*unit for k in [0, 29, 47, 87, 110, 146]]
    levels = [Q(k, 100000) for k in [0, 11000, 1800, 1825, 1300, 9500]]
    cap = Q(1, 20)
    u0, u1, ell = 18*unit, 130*unit, 42*unit
    b = knots[-1]
    check(a[-1] >= b+u1, "terminal schedule")

    def factor(i):
        return 1-Q(i, 20)

    def value(i, s):
        if s <= 0:
            return Q(0)
        for j, t in enumerate(knots[1:]):
            if s <= t:
                z = (s-knots[j])/(t-knots[j])
                return factor(i)*((1-z)*levels[j]+z*levels[j+1])
        raise ArithmeticError("out of path")

    def p(i, s):
        return min(cap, value(i, s))

    check(value(len(h), b) > cap, "failure control")
    split = set(knots)
    for i, x in enumerate(a):
        for u in [u0, u1-ell, u1]:
            if 0 < x-u < b:
                split.add(x-u)
        for t, r in zip(knots, knots[1:]):
            z = (cap-value(i, t))/(value(i, r)-value(i, t))
            if 0 < z < 1:
                split.add(t+z*(r-t))

    def g(z):
        return Q(0) if z < u0 else min(Q(1), max(Q(0), (u1-z)/ell))

    def primitive(z):
        if z <= u0:
            return Q(0)
        if z < u1-ell:
            return z-u0
        return u1-u0-ell/2-max(Q(0), u1-z)**2/(2*ell)

    def total(s):
        return sum((primitive(a[i+1]-s)-primitive(a[i]-s))*p(i, s)
                   for i in range(len(h)))

    split = sorted(split)
    area = Q(0)
    cancelled = 0
    for t, r in zip(split, split[1:]):
        slopes = [(p(i, r)-p(i, t))/(r-t) for i in range(len(a))]
        segment = Q(0)
        # Three interior points integrate the piecewise quadratic RHS of (5).
        for j, weight in [(1, Q(2, 3)), (2, Q(-1, 3)), (3, Q(2, 3))]:
            s = t+j*(r-t)/4
            for i, width in enumerate(h):
                x, y = a[i]-s, a[i+1]-s
                avg = (primitive(y)-primitive(x))/width
                drop = p(i, s)-p(i+1, s)
                residual = width*slopes[i]-drop
                check(0 <= avg <= 1 and drop >= 0, "weights and drops")
                check(avg-g(y) <= width/(2*ell), "taper")
                check(avg <= g(y) or y >= u1-ell, "taper support")
                lhs = max(Q(0), residual)
                raw = width*(value(i, r)-value(i, t))/(r-t)-value(i, s)+value(i+1, s)
                rhs = max(Q(0), raw) if value(i, s) < cap else Q(0)
                check(lhs == rhs, "clipped residual")
                cancelled += int(slopes[i] > 0 and residual <= 0 and avg > 0)
                segment += weight*(r-t)*(avg*residual+(avg-g(y))*drop)
        check(segment == total(r)-total(t), "taper derivative integral")
        area += segment
    check(area == cap*(u1-u0-ell/2), "taper endpoint")

    # Step telescope across initial and final partially traversed cells.
    partial = initial = 0
    trials = 257
    for k in range(trials):
        u = u0+(u1-u0)*k/(trials-1)
        gain = upper = Q(0)
        for i, width in enumerate(h):
            s = a[i]-u
            change = p(i+1, min(b, s+width))-p(i, min(b, s))
            gain += change
            if s >= b:
                check(change <= 0, "after terminal")
                continue
            t = min(width, b-s)
            partial += int(t < width)
            initial += int(s < 0 < s+t)
            candidates = [s, s+t]+[y for y in knots if s < y < s+t]
            delta = value(i, s)-value(i+1, s)
            charges = [max(Q(0), value(i+1, y)-value(i+1, s)-delta)
                       if value(i, s) < cap else Q(0) for y in candidates]
            check(change <= charges[1] <= max(charges), "finite truncation")
            upper += charges[1]
        check(gain == cap <= upper, "finite telescope")
    check(partial > 0 and initial > 0 and cancelled > 0, "edge cases")
    return dict(segments=len(split)-1, taper_area=str(area), offset_trials=trials,
                terminal_partial=partial, initial_partial=initial,
                positive_slopes_fully_cancelled=cancelled)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--write", action="store_true")
    args = parser.parse_args()
    ctx.prec = 192
    result = dict(constants=constants(), precision_bits=ctx.prec, entropy=entropy_paths(),
                  synthetic_paths=control(),
                  scope="Finite scalar checks and synthetic controls. No Wilson response bound.")
    raw = json.dumps(result, sort_keys=True, indent=2)+"\n"
    if args.write:
        OUTPUT.write_text(raw)
    print(raw, end="")


if __name__ == "__main__":
    main()
