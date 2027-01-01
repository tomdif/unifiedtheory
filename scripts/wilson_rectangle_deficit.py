#!/usr/bin/env python3
"""Exact finite checks for WILSON_RECTANGLE_DEFICIT.md."""
import argparse
from collections import Counter
from fractions import Fraction as Q
from itertools import combinations, combinations_with_replacement, product
import json
from math import prod
from pathlib import Path

OUTPUT = Path(__file__).resolve().parents[1] / "data" / "wilson_rectangle_deficit.json"


def check(condition, label):
    if not condition:
        raise ArithmeticError(label)


def tensor(*factors):
    """Collect the independent point evaluations by symmetric orbit."""
    out = Counter()
    for terms in product(*(f.items() for f in factors)):
        key = tuple(sorted(x for x, _ in terms))
        out[key] += prod(w for _, w in terms)
    return out


def apply(weights, values):
    return sum(w*values.get(key, 0) for key, w in weights.items())


def power(terms, n):
    return tensor(*([terms] * n))


def verify(b):
    lo, mid, hi = 1, b, b*b
    grid = (lo, mid, hi)
    nodes = list(combinations_with_replacement(grid, 4))
    center = (mid,)*4
    p = {lo: Q(b, b+1), hi: Q(1, b+1)}
    l = {lo: Q(b, b-1), mid: -Q(1, b-1)}
    r = {mid: Q(b, b-1), hi: -Q(1, b-1)}
    end, left, right = [power(t, 4) for t in (p, l, r)]
    for degree in range(5):
        basis = {v: sum(prod(a) for a in combinations(v, degree)) for v in nodes}
        check(apply(end, basis) == basis[center], "Jensen null space")
        check(apply(left, basis) == apply(right, basis) == int(degree == 0),
              "separately affine coefficients")
    gain = Q(1+3*b**4+4*b**3, (b-1)**4)
    extremal = {center: -1, (mid, mid, mid, hi): -(b+1)}
    check(apply(right, extremal)-apply(left, extremal) == gain,
          "sharp extrapolation")
    spectators = list(combinations_with_replacement(grid, 3))
    curve = {lo: b, mid: -b-1, hi: 1}
    for triple in spectators:
        check(apply(tensor(curve, *[{x: 1} for x in triple]), extremal) >= 0,
              "grid convexity")

    # Test the dual certificate on each node, including the signed terms.
    slack_1 = 4*b**4+4*b-6*b*(b+1)
    slack_2 = 6*b*b-4*b*(b+1)
    check(min(slack_1, slack_2) >= 0, "dual signs")
    dual = {center: 4*b**3*(b+1), (mid, mid, mid, hi): -4*b**3,
            (lo, mid, mid, mid): -4*b**4+6*b*(b+1)+slack_1,
            (lo, lo, mid, mid): -6*b*b, (mid, mid, hi, hi): 4*b*(b+1)+slack_2,
            (mid, hi, hi, hi): -4*b, (lo, lo, lo, mid): 4*b**3}
    for v in nodes:
        if mid in v:
            check((b-1)**4*(gain*int(v == center)-left[v]+right[v]) == dual.get(v, 0),
                  "dual certificate coefficient")
    # Check the 4-axis telescoping against every symmetric data table.
    g, h = Counter(), Counter()
    for i in range(4):
        for x, a in tensor(*([p]*i+[{mid: 1}]*(3-i))).items():
            g[x] += Q(a, b+1)
        for x, a in tensor(*([r]*i+[l]*(3-i))).items():
            h[x] -= Q(a, b-1)
    check(set(g) == set(spectators) and min(g.values()) > 0, "all triples")
    for v in nodes:
        vals = {v: 1}
        d = {x: apply(tensor(curve, *[{a: 1} for a in x]), vals) for x in spectators}
        check(apply(g, d) == end[v]-int(v == center), "ordinary telescoping")
        check(apply(h, d) == right[v]-left[v], "signed telescoping")
    check(sum(h[x]*prod(x) for x in spectators) == 0, "volume cancellation")
    mass = sum(max(h[x], 0)*prod(x) for x in spectators)
    if b == 2:
        check([h[x] for x in spectators] == [-8, 4, 4, -6, 4, -2, -5, 9, -5, 1],
              "signed table")
        check(mass == 264 and 1/(mass*Q(35, 1024)) == Q(128, 1155), "spread")
    return dict(ratio=b, cost=str(gain), positive_volume=str(mass),
                symmetric_nodes=len(nodes), spatial_shapes=len(spectators))


def area():
    """Check the complete grid identity, including the four residual chords."""
    def corner(x):
        return {x: 1}

    def potential(mult):
        return {(mult,)*4: -14, (mult,)*3+(2*mult,): 12,
                (mult,)*2+(2*mult,)*2: -11, (2*mult,)*4: 1}

    nodes = list(combinations_with_replacement((1, 2, 4), 4))
    interp = {x: {1: Q(4-x, 3), 4: Q(x-1, 3)} for x in (1, 2, 4)}
    for node in nodes:
        f = corner(node)

        def residual(key):
            x = tuple(map(int, key))
            return apply(tensor(*(interp[t] for t in x)), f)-f.get(x, 0)

        a, b, c, j, d, e = map(residual, ("1112", "1122", "1222", "2222", "2224", "2244"))
        deficit = (apply(potential(1), f)-apply(potential(2), f)/Q(4)
                   +81*j/4-f.get((1, 4, 4, 4), 0)+10*f.get((1,)*4, 0))
        slack = (6*(3*b-2*a)+Q(7, 2)*(3*c-2*b)+Q(11, 4)*(3*d-e)
                 +Q(21, 4)*(3*j-2*c-d))
        check(deficit == slack, "area comparison on grid")
    check((64-10*6)*4 == 16 and 81*12*3 == 2916 and 81*15*3 == 3645,
          "pressure constants")
    return len(nodes)


def weights():
    count = 0
    for n in (4, 6, 8, 16, 32, 64, 128, 256):
        h = n//2
        out = Counter()
        total = Q(0)
        for k in range(3*h-1):
            w = min(2*(k+1), 3*h-1-k)
            t = n+2*k
            out[t] += w
            out[t+2] -= 2*w
            out[t+4] += w
            total += Q(w*n**3, t**5)
            count += 1
        check({t: x for t, x in out.items() if x} == {n: 2, 2*n: -3, 4*n: 1},
              "clock weights")
        check(Q(35, 1024) <= total <= Q(35, 1024)*(1+Q(2, n))**5,
              "spatial normalization")
    return count


def ordinary_scores():
    # At one coupling use the transfer eigenbasis. K=diag(1,r),
    # K'=[[a,b],[b,c]]. Keep the two cross terms in the HS norm.
    trials = 0
    for n, r, (a, b, c) in product(
            (4, 6, 8, 12, 16), (Q(1, 5), Q(1, 2), Q(2, 3), Q(9, 10)),
            ((2, 1, 3), (1, 0, -1), (0, 3, 0), (1, -2, 4))):
        def z(t):
            return 1+r**t

        def mean(t):
            return (a+c*r**(t-1))/z(t)

        def cov(t):
            return ((a-mean(t))**2+(c-r*mean(t))**2*r**(t-2)
                    +2*b*b*r**(t//2-1))/z(t)

        gaps = []
        slopes = []
        for s in (n, 4*n):
            t = 2*n
            mid = (s+t)//2
            delta = z(s)*z(t)/z(mid)**2 - 1
            check(delta > 0, "strict curvature")
            for u in (s, t):
                check((mean(u)-mean(mid))**2 <= delta*cov(u), "HS projection")
            # Test (2) by squaring only the positive excess.
            ratio = (mean(s)-mean(t))**2/delta
            check(max(0, ratio-cov(s)-cov(t))**2 <= 4*cov(s)*cov(t), "pair bound")
            gaps.append(delta)
            slopes.append(ratio)
        gap = z(n)**2*z(4*n)/z(2*n)**3 - 1
        check(2*gaps[0]+gaps[1] <= gap, "combined clocks")
        deriv = 2*mean(n)-6*mean(2*n)+4*mean(4*n)
        check(deriv**2 <= (2*slopes[0]+16*slopes[1])*gap, "three-clock bound")
        trials += 1
    return trials


def result():
    return dict(scope="Exact finite algebra, no Wilson upper estimate",
                ratios=[verify(b) for b in range(2, 18)], weighted_differences=weights(),
                signed_coefficients=[-8, 4, 4, -6, 4, -2, -5, 9, -5, 1],
                dyadic_spread="128/1155", ordinary_score_trials=ordinary_scores(),
                ordinary_integral_limit=str(Q(4, 264)), area_identity_nodes=area())


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--write", action="store_true")
    args = parser.parse_args()
    payload = json.dumps(result(), sort_keys=True, indent=2, allow_nan=False) + "\n"
    if args.write:
        OUTPUT.write_text(payload)
    print(payload, end="")
