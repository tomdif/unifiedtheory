#!/usr/bin/env python3
"""Finite checks for WILSON_CLOCK_PROPAGATION.md, without Wilson quadrature."""

import argparse
from fractions import Fraction as Q
from itertools import combinations_with_replacement
import json
from math import exp, expm1, fsum, log, log1p, sqrt
from pathlib import Path

if not __debug__:
    raise RuntimeError("Run without -O to enable the certificate checks.")


def packing():
    """u_i=(k_i/d)^t. Clear denominators and raise both sides to power t."""
    count = active = equal = 0
    for t in range(1, 17):
        assert t*(Q(1, 2)-Q(t, 2*t+1)) == Q(t, 4*t+2)
        for d in (3, 6, 9):
            for row in combinations_with_replacement(range(d+1), 5):
                raw = sum(k**t for k in row)
                whole, frac = divmod(raw, d**t)
                excess = sum(k**(t+1) for k in row)-whole*d**(t+1)
                if excess > 0:
                    active += 1
                    assert excess**t <= frac**(t+1)
                if excess >= 0 and excess**t == frac**(t+1):
                    equal += 1
                count += 1
    assert 0 < equal < count and 0 < active < count
    return dict(vectors=count, positive_excess=active, equalities=equal,
                exact_mean_identities=16)


def bump(t, y):
    v = y-int(y)
    return 0. if v == 0. else -t*v*expm1(log(v)/t)


def grid():
    """Nonvacuous (5) for three curved quadratics. First grid is exact."""
    n = 2**18
    a = 2**13
    assert 128**2 == 2*a
    tests = 0
    for t, c in ((1, 4), (4, 3), (32, 5)):
        # g(v) = 1/8 + a (v-c/8)^2 on the unit interval.
        bound = Q(1, 8)+a*Q(max(c, 8-c), 8)**2
        err = Q(8, 128)+4*(bound+1)/n
        mean = Q(t, 4*t+2)
        assert err < mean
        den = n*n
        def fractions():
            for i in range(n):
                yield (den//8+a*(i-c*n//8)**2) % den
        if t == 1:
            av = Q(sum(z*(den-z) for z in fractions()), n*den**2)
        else:
            av = fsum(bump(t, z/den) for z in fractions())/n
        assert abs(av-mean) < err
        tests += 1
    return dict(quadratics=tests, grid_points_per_quadratic=n,
                exact_rational_grids=1, all_lower_bounds_positive=True)


def synthetic():
    """Line factors on four axes, times a common volume factor.

    With V=prod(l_i), the raw symmetric partition is
    (1+d exp(-v V/n^4)) prod_i (1+exp(-u l_i/n))^(V/l_i).
    All integer periods yield finite power sums with integer multiplicities.
    """
    tolerance = 1e-10

    def le(x, y):
        assert x <= y+tolerance*max(1., abs(x), abs(y)), (x, y)

    kinds = dict(first=0, middle=0, never=0)
    steps = points = 0
    for n in (16, 24, 32):
        N = n//2
        for s in (n//4, N-1):
            for target in (1.6, 3., 4.8):
                u = n/s*log(n**3/target)
                for d, v in ((0, 1.), (2, 1.), (3, 4.)):
                    def line(k):
                        return log1p(exp(-u*k/n))

                    def slope(t):
                        return n**3*line(t)-t*n*n*line(n)

                    def trace(t, x):
                        return exp(slope(t)*x+t*n*n*line(n*x))*(1+d*exp(-v*t*x/n))

                    def curvature(t):
                        # All terms using a nonempty transverse subset
                        # have negative slope because slope(t) < u.
                        a = slope(t)
                        assert 0 < a < u
                        b = max(0., a-v*t/n)
                        return a*a*exp(a)+d*b*b*exp(b)

                    def average(t, width):
                        length = n*width
                        assert int(length) == length
                        return fsum(trace(t, 1+i/n) for i in range(int(length)))/length

                    H = trace(s, 1.)
                    le(3*n**3*line(n), 14*slope(N))
                    for P in (1., 100., 100000.):
                        w, W = .25, 1.
                        anchor = next((t for t in range(s, N) if curvature(t) <= P), N)
                        kinds["first" if anchor == s else "never" if anchor == N else "middle"] += 1
                        E = W*exp(max(1., log(P))*W)*sqrt(H*P)
                        change = 0. if anchor == N else average(anchor, W)-average(anchor, w)
                        le(change, E)
                        losses = 0.
                        for t in range(s, N):
                            width = w if t < anchor else W
                            losses += average(t, width)-average(t+1, width)
                            for i in range(int(n*width)):
                                x = 1+i/n
                                z = trace(t, x)
                                le(bump(t, z)/t, z-trace(t+1, x))
                                le(1., trace(t+1, x))
                                le(z, H**(1+width))
                                points += 1
                            steps += 1
                        endpoint = average(s, w)-average(N, W if anchor != N else w)+change
                        le(losses, endpoint)
                        le(endpoint, losses)
                        le(losses, H**(1+w)+E)
                        err = max(8/(w*sqrt(P)), 8/(W*slope(N)))+4*(H**(1+W)+1)/(n*w)
                        le(fsum(1/(4*t+2) for t in range(s, N)),
                           losses+err*fsum(1/t for t in range(s, N)))
    assert min(kinds.values()) > 0
    return dict(switches=kinds, clock_steps=steps, grid_points=points,
                scaled_tolerance="1e-10")


def finite_example():
    """A nonvacuous exact parameter comparison for (7), with huge clocks.

    Assume a <= log R <= a+1 and H <= R/5, where R=log(n/s).
    Use 2 < exp(1), exp(y) <= 1/(1-y) for 0 <= y < 1,
    and R >= exp(a) >= a^2/2. The endpoint S_N >= 1/10 is impossible.
    """
    a, w, W, P = 2**20, Q(1, 2**30), 2**12, 2**80
    # H^(1+w)/R <= (1/5) exp(w(a+1)).
    assert w*(a+1) <= Q(1, 512)
    first = Q(512, 5*511)
    # E/R <= 2^52 exp(80 W-a/2) <= 2^-20.
    assert W**2*P == 2**104
    assert 80*W-a//2 <= -72
    switch = Q(1, 2**20)
    # log B <= (W+1)(a+1) <= R/2 so 4(B+1)/(nw) <= 2 exp(-R/2)/w.
    assert (W+1)*(a+1) <= a*a//4
    assert a*a//4 >= 51 and 2/w == 2**31
    grid_error = Q(1, 2**20)
    assert (2**40)**2 == P
    loss_error = max(Q(8, 1)/(w*2**40), Q(80, W))
    # sum 1/t <= R, sum 1/(4t+2) >= (R-1)/4 by integral comparison.
    lower = Q(1, 4)-Q(1, 2**20)
    assert a*a//2 >= 2**18
    upper = first+switch+grid_error+loss_error
    assert upper < Q(11, 50) < lower
    return dict(log_R_interval=[a, a+1], trace_over_R_cap="1/5",
                excluded_slope_at_least="1/10", lower_over_R=str(lower),
                upper_over_R=str(upper))


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--write", action="store_true")
    args = parser.parse_args()
    record = dict(scope="Finite arithmetic, grid bounds and synthetic positive transfers only.",
                  packing=packing(), grid=grid(), synthetic=synthetic(),
                  finite_example=finite_example())
    result = json.dumps(record, indent=2, sort_keys=True, allow_nan=False)+"\n"
    if args.write:
        (Path(__file__).resolve().parents[1]/"data"/"wilson_clock_propagation.json").write_text(result)
    print(result, end="")
