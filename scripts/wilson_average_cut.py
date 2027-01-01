#!/usr/bin/env python3
"""Finite checks of WILSON_AVERAGE_CUT.md, using synthetic spectra only."""

import argparse
from fractions import Fraction as Q
import json
from math import exp, log
from pathlib import Path

if not __debug__:
    raise RuntimeError("Run without -O to enable the certificate checks.")


def lam(j):
    return Q(2*j, 2*j+1)*Q(j-1, j)**3


def gamma(j):
    return 1-Q(2, j+1)+Q(1, j+2)


def basis(n):
    for i in range(n):
        yield [Q(i == k) for k in range(n)]


def secants():
    """Linear identities on a basis, including the nonnegative slack factors."""
    assert Q(3, 2)**3-1 == Q(19, 8)
    assert 2*Q(19, 8)*16 == 76
    count = 0
    for m in range(2, 66):
        # Spatial residual after each of the three extensions. In the actual
        # comparison q <= short and q/3 + 2p_i/3 >= p_{i-1}.
        for row in basis(8):
            short, p = row[0], row[1:5]
            errors = []
            for i, q in enumerate(row[5:], 1):
                interpolation = q/3+2*p[i]/3-p[i-1]
                slack = Q(3, 2)*interpolation+(short-q)/2
                assert short-p[i] == Q(3, 2)*(short-p[i-1])-slack
                errors.append(slack)
            cost = m*(short-p[0])/2
            upper_error = Q(19, 4)*cost-m*(p[0]-p[3])
            assert upper_error == m*sum(Q(3, 2)**(2-i)*z for i, z in enumerate(errors))
            count += 1
        # The later secant has greater slope and lies below the log
        # partition when extrapolated back to time 2n.
        t = 2*(m+1)
        for f1, f2, fm, ft in basis(4):
            early, late = f2-f1, (ft-fm)/(t-m)
            y = 2*f1-f2
            intercept = fm-m*late
            assert y-intercept == f2-fm+(m-2)*late+2*(late-early)
            clock_change = (fm-Q(m, t)*ft)/(8*m)
            assert 16*clock_change == (1-gamma(m-1))*intercept
            count += 1
        # The excess in (6) is the sum of the cumulative step slack,
        # the two secant errors, and the cost of bounding Y_next by R_next.
        j = m-1
        a, g = lam(j), gamma(j)
        assert 0 <= a < 1 and 0 < g < 1
        for r, next_r, theta, y, cost, spatial, intercept in basis(7):
            delta = spatial+(1-g)*intercept/16
            first = a*r+16*delta-next_r-2*a*theta
            second = a*r+76*cost/m-g*next_r-2*a*theta
            assert second == first+16*(Q(19, 4)*cost/m-spatial)+(1-g)*(y-intercept)+(1-g)*(next_r-y)
            count += 1
    return dict(clock_range=[2, 65], linear_identities_on_basis=count,
                spatial_factor="19/4", final_factor=76)


def summation():
    """Check both the summation identity and selection on rational data."""
    assert lam(1) == 0 and gamma(1) == Q(1, 3)
    assert Q(7, 9)-Q(1, 8) > Q(1, 2)
    assert Q(16, 17)*Q(7, 8)**3 == lam(8) > Q(1, 2)
    assert 4*76 == 304
    steps = 4096
    for j in range(2, steps+1):
        d = (j-1)*gamma(j-1)-j*lam(j)
        lower = (j-1)*(Q(1, j+1)-Q(1, j*j))
        assert d >= lower > 0
        if j >= 8:
            assert lower > Q(1, 2) and lam(j) >= lam(8)
    nmax = 192
    r = [Q((i*i+3*i+7) % 23, 29) for i in range(nmax+2)]
    theta = [Q((7*i+3) % 17, 19) for i in range(nmax+1)]
    left, right, total = Q(0), Q(0), Q(0)
    for n in range(1, nmax+1):
        slack = 1+Q(n % 5, 11)
        cost = (n+1)*(gamma(n)*r[n+1]+2*lam(n)*theta[n]-lam(n)*r[n]+slack)/76
        assert cost > 0
        if n >= 2:
            left += ((n-1)*gamma(n-1)-n*lam(n))*r[n]+2*n*lam(n)*theta[n]
        right += n*(76*cost/(n+1)-slack)
        total += cost
        assert n*gamma(n)*r[n+1]+left == right <= 76*total
        if n >= 16:
            tail = range((n+1)//2, n+1)
            assert 2*len(tail) >= n and min(tail) >= 8
            values = [r[i]+n*theta[i] for i in tail]
            assert sum(values) <= 2*left and min(values) <= 304*total/n
    return dict(weight_indices=steps-1, prefixes=nmax, selections=nmax-15,
                selection_constant=304)


def spectra():
    """Symmetric models with log Z(v)=log(sum_i exp(-s i^2 v)) in cube units."""
    count = 0
    tol = 1e-10
    for m in range(2, 50):
        j = m-1
        for k in (1, 3, 10):
            for scale in (1e-4, 1e-2, 1e-1, 1, 10):
                def f(v):
                    return log(sum(exp(-scale*i*i*v) for i in range(k)))

                cost = f(m/2)-f(m)/2
                r = 2*f(.5)-f(m)/m
                theta = f(.5)+f(1.5)-2*f(1)
                next_y = 2*f(8)-f(16)
                next_r = 2*f(8)-f(16*(m+1))/(m+1)
                spatial = f(m)/m-f(8*m)/(8*m)
                clock = f(8*m)/(8*m)-f(16*(m+1))/(16*(m+1))
                assert min(cost, r, theta, next_y, next_r-next_y, spatial, clock) >= -tol
                assert spatial <= 19*cost/(4*m)+tol
                assert 16*clock <= float(1-gamma(j))*next_y+tol
                assert float(gamma(j))*next_r+2*float(lam(j))*theta <= float(lam(j))*r+76*cost/m+tol
                count += 1
    return dict(synthetic_examples=count, absolute_tolerance="1e-10")


def clock_counterexample():
    x, copies = Q(1, 1000), 100
    target = Q(93690, 100000)
    short = ((1+x*x)/(1+x)**2)**copies
    long = ((1+x**4)/(1+x*x)**2)**copies
    assert short < Q(819, 1000) < target < long
    rho = 2*x/(1+x*x)
    joint = {(a, b): ((1+a*b*x)/2)**2/(1+x*x) for a in (-1, 1) for b in (-1, 1)}
    assert sum(joint.values()) == 1
    for (a, b), prob in joint.items():
        assert prob == (1+a*b*rho)/4
        assert joint[a, b]+joint[a, -b] == joint[a, b]+joint[-a, b] == Q(1, 2)
    mi = copies*rho**2/(2*(1-rho**2))
    tv = Q(101, 10000)
    # -log(p)/2 >= (1-p)/2. Use fourth powers to check the TV threshold.
    assert mi < Q(201, 10**6) < (1-target)/2
    assert mi/2 < tv**2 and (1-tv)**4 > target
    return dict(copies=copies, clock_eigenvalue=str(x), short_purity_below="0.819",
                long_purity_above="0.93690", long_mi_below="0.000201",
                long_tv_below="0.0101")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--write", action="store_true")
    args = parser.parse_args()
    record = dict(scope="Finite identities and synthetic transfers only.",
                  secants=secants(), summation=summation(), spectra=spectra(),
                  counterexample=clock_counterexample())
    result = json.dumps(record, indent=2, sort_keys=True, allow_nan=False)+"\n"
    if args.write:
        (Path(__file__).resolve().parents[1]/"data"/"wilson_average_cut.json").write_text(result)
    print(result, end="")
