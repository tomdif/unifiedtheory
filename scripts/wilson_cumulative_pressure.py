#!/usr/bin/env python3
"""Finite interpolation, spectral and counting checks for WILSON_CUMULATIVE_PRESSURE.md.

The spectral examples are synthetic positive power sums. They do not measure
the pressure on the refining Wilson sequence.
"""

import argparse
from fractions import Fraction as Q
import json
from math import exp, log
from pathlib import Path

if not __debug__:
    raise RuntimeError("Run without -O to enable the certificate checks.")


def multiplier(m):
    return Q(2*m-2, 2*m-1)*Q(m-2, m-1)**3


def interpolation():
    """Match every coefficient of (3) to a sum of nonnegative slacks."""
    checked = 0
    for m in range(2, 66):
        a, b = Q(2*m-2, 2*m-1), Q(m-2, m-1)
        lam = multiplier(m)
        assert 0 < a < 1 and 0 <= b < 1 and lam == a*b**3
        assert (lam == 0) == (m == 2)
        # Independent log entries at clocks 1/2, 1, 3/2, m, then the three
        # spatial doublings, their m-endpoints and the next scaled log B.
        # Checking a basis proves the linear identity for this m, even when
        # some boxes coincide. Also test a pure bulk term of one per site.
        volumes = [Q(1, 2), 1, Q(3, 2), m, 2, 4, 8, m, 2*m, 4*m, 16]
        basis = [[Q(i == j) for i in range(11)] for j in range(11)]
        for row in basis+[list(map(Q, volumes))]:
            half, whole, third, long = row[:4]
            scaled, next_scaled = long/m, row[10]
            delta = scaled-next_scaled/16
            r, next_r = 2*half-scaled, 2*row[6]-next_scaled
            theta = half+third-2*whole
            residual = [whole-scaled]+[row[3+i]-2**i*scaled for i in (1, 2, 3)]
            clock_slack = (1-Q(1, 2*m-2))*residual[0]-(third-Q(3, 2)*scaled)
            assert residual[0] == a*(r/2-theta-clock_slack)
            pieces = [(2*lam, clock_slack)]
            for i in (1, 2, 3):
                endpoint = row[6+i]-m*2**(i-1)*scaled
                slack = b*residual[i-1]+(1-b)*endpoint-residual[i]
                pieces += [(2*b**(3-i), slack), (2*b**(3-i)*(1-b), -endpoint)]
            assert all(coefficient >= 0 for coefficient, _ in pieces)
            assert lam*r+16*delta-next_r-2*lam*theta == sum(c*x for c, x in pieces)
            if row == volumes:
                assert r == next_r == delta == theta == 0
                assert all(x == 0 for _, x in pieces)
            checked += 1
    return dict(clocks=[2, 65], independent_log_entries=11, slack_terms=7,
                linear_and_bulk_checks=checked)


def spectra():
    """Positive power sums Z(V)=sum_i exp(-s i^2 V), with V in cube units."""
    checked = 0
    tol = 1e-12
    for k in range(1, 9):
        for scale in (0, 1e-3, .25, 1, 4):
            def f(volume):
                return log(sum(exp(-scale*i*i*volume) for i in range(k)))

            for m in range(2, 18):
                for t in range(max(2, (m+1)//2), 2*m+4):
                    assert 2*t >= m
                    b, next_b = f(m)/m, f(16*t)/t
                    delta = b-next_b/16
                    r, next_r = 2*f(.5)-b, 2*f(8)-next_b
                    y, theta = 2*f(.5)-f(1), f(.5)+f(1.5)-2*f(1)
                    assert min(delta, r-y, y, next_r, theta) >= -tol
                    assert next_r+2*float(multiplier(m))*theta <= float(multiplier(m))*r+16*delta+tol
                    if scale == 0:
                        assert abs(delta-(1/m-1/(16*t))*log(k)) <= tol
                        assert abs(theta) <= tol
                    checked += 1
    return dict(examples=checked, levels=[1, 8], absolute_tolerance="1e-12")


def products():
    """Check the squared bounds in (7) and the last segment in (6)."""
    checked = 0
    for n in range(2, 130):
        p = Q(1)
        for j in range(n, 0, -1):
            assert Q(j, n)**7 <= p*p <= 2*Q(j, n)**7
            lam = multiplier(j+1)
            assert 1-lam == Q(7*j*j-6*j+2, j*j*(2*j+1))
            assert Q(1, j) <= 1-lam <= Q(7, 2*j)
            p *= lam
            if 10*(j-1) >= 9*n:
                assert p >= Q(1, 2)
            checked += 1
        assert p == 0
    return dict(endpoints=[2, 129], rational_products=checked, weight_power="7/2")


def telescoping():
    """Generate scalar recurrences with slack and verify both sums independently."""
    checks = 0
    for clocks in (list(range(2, 82)), [2, 4, 8, 4, 3, 6, 3, 2]*10):
        lam = [multiplier(m) for m in clocks]
        assert lam[0] == 0 and all(2*y >= x for x, y in zip(clocks, clocks[1:]))
        r = [Q((i*5+2) % 13, 23) for i in range(len(lam)+1)]
        theta = [Q((i*7+3) % 11, 19) for i in range(len(lam))]
        slack = [Q(1)+Q(i % 7, 17) for i in range(len(lam))]
        cost = [r[i+1]-a*r[i]+2*a*theta[i]+slack[i] for i, a in enumerate(lam)]
        assert min(cost) >= 0  # cost is 16 times the pressure difference
        g = [Q(0)]
        for n in range(1, len(lam)+1):
            g.append(lam[n-1]*g[-1]+cost[n-1])
            p, total, gap = Q(1), Q(0), Q(0)
            for i in range(n-1, -1, -1):
                total += p*cost[i]
                gap += p*(2*lam[i]*theta[i]+slack[i])
                p *= lam[i]
                if i >= 1:
                    assert p*r[i] <= p*g[i] <= g[n]
            assert p == 0 and g[n] == total == r[n]+gap
            assert sum(cost[:n]) == r[n]+sum(slack[:n])+sum(
                (1-lam[i])*r[i]+2*lam[i]*theta[i] for i in range(1, n))
            checks += 1
    return dict(prefixes=checks, schedules=2)


def clusters():
    """The half-clock probabilities and the rank rounding in section 4."""
    checks = 0
    e = Q(1, 10)
    for k in range(1, 17):
        cap = k+1
        for perturb in (0, 1, 7):
            h = Q(perturb, 10**6*cap**4)
            weights = [1+i*h for i in range(k)]+[h, 2*h]
            probs = [w/sum(weights) for w in weights]
            p = max(probs)
            u = sum(x*x for x in probs)
            rho = sum(x**3 for x in probs)/u**2-1
            assert p >= u >= Q(1, cap) and 0 <= rho <= e**2/cap**3
            assert sum(x*(x-u)**2 for x in probs) == u*u*rho
            assert p*(p-u)**2 <= u*u*rho <= e**2*u**5 and p-u <= e*u*u
            assert 0 <= 1/u-1/p <= e and 0 <= 1/p-u/p**2 <= e
            count = sum(2*x >= p for x in probs)
            assert count == k and max(abs(v-count) for v in (1/u, 1/p, u/p**2)) <= 3*e
            checks += 1
    # A genuinely spread pair can pass the purity bound but fail curvature.
    u = Q(5, 9)  # probabilities 2/3, 1/3
    assert u >= Q(1, 2) and Q(1, 3)/u**2-1 > e**2/2**3
    return dict(rounded_examples=checks, rejected_examples=1, error=str(e))


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--write", action="store_true")
    args = parser.parse_args()
    record = dict(scope="Finite identities and synthetic spectra only.",
                  interpolation=interpolation(), spectra=spectra(), products=products(),
                  telescoping=telescoping(), clusters=clusters())
    result = json.dumps(record, indent=2, sort_keys=True, allow_nan=False)+"\n"
    if args.write:
        (Path(__file__).resolve().parents[1]/"data"/"wilson_cumulative_pressure.json").write_text(result)
    print(result, end="")
