#!/usr/bin/env python3
"""Finite arithmetic, transfer and information checks for WILSON_BULK_TRACE.md."""

import argparse
from fractions import Fraction as Q
from itertools import product
import json
from math import exp, fsum, gcd, isclose, log, log1p, pi, sqrt
from pathlib import Path

OUTPUT = Path(__file__).resolve().parents[1] / "data" / "wilson_bulk_trace.json"


def require(ok, what):
    if not ok:
        raise ArithmeticError(what)


def equal(a, b):
    require(isclose(a, b, abs_tol=2e-12, rel_tol=2e-12), (a, b))


def pressure_arithmetic():
    trials = 0
    for denominator in range(1, 65):
        # Use t=1 and P=1/rho. C0 is scaled to one.
        rho = Q(1, denominator)
        P = 1/rho
        u = rho**2
        for d, m2, m3 in product((Q(0), Q(2, 7), Q(1)), repeat=3):
            p2, p3 = d+m2, d+m2+m3
            mix = (1-u)**2*d + 2*u*(1-u)*p2 + u**2*p3
            require((mix-d)*P**2 == (2-u)*m2+u*m3, "spectator coefficients")
            for E in (p3, Q(6)):
                integral = E-d + 3*(2*m2*(P-1)+(m3-m2)*(1-rho))
                upper = rho**3*(E-d) + 3*rho**2*(1-rho)*((2-rho)*m2+rho*m3)
                require(integral/P**3 == upper, "integrated correction")
                require(0 <= upper <= 6*rho**2, "uniform upper")
                trials += 1
    # Right and left energy secants, C=1. Use the adverse endpoints
    # of Q-d at the two clocks separately.
    secants = 0
    for i, k in product(range(1, 17), repeat=2):
        rho, h = Q(i, 32), Q(k, 32)
        for d, delta in ((Q(1), Q(0)), (Q(1, 3), Q(1, 2)), (Q(0), Q(1))):
            short = d+delta + rho**2*(1-h)**2
            middle = d-rho**2
            long = d+rho**2*(1+h)**2
            lower = ((1-h)*middle-long/(1+h))/h
            upper = (short/(1-h)-(1+h)*middle)/h
            require(lower == -h*d/(1+h)-2*rho**2/h, "negative part")
            require(upper <= 2*h+2*delta/h+2*rho**2/h, "left secant")
            if rho == h:
                require(lower >= -3*rho, "choice of increment")
            secants += 1
    for a in range(1, 81):
        b, P = Q(a*5, 3), Q(a*5)
        # Twice the integrated bound on the negative part plus both endpoint errors.
        cost = ((a/P)**2 + (b/P)**2) + 2*3*(b-a)/P
        require(cost <= 2*(b/P)**2+6*(b-a)/P, "absolute integral")
    for j in range(10, 201):
        require(Q(3, 2) < 2*Q(j, j+1)**3 < 2, "late interval overlap")
    return {"pressure_cases": trials, "secant_cases": secants,
            "endpoint_checks": 80, "clock_ratios": 191}


def shift_arithmetic():
    cases = 0
    for m in range(2, 16):
        # Include both zero and nonzero transverse shifts. A permutation puts
        # the first nonzero coordinate first, with no change of denominator.
        P, t = 2*m*11, 11
        for coords in product(range(m), repeat=3):
            if not any(coords):
                continue
            i = next(i for i, x in enumerate(coords) if x)
            h, y, z = coords[i:]+coords[:i]
            a, q = h//gcd(h, m), m//gcd(h, m)
            b = pow(a, -1, q)
            c = a*b//q
            require(a*b-q*c == 1, "integer basis")
            e = (t, h*(P//m), y*(P//m), z*(P//m))
            f = (0, P, 0, 0)
            e1 = tuple(b*x-c*y0 for x, y0 in zip(e, f))
            f1 = tuple(q*x-a*y0 for x, y0 in zip(e, f))
            require(e1 == (b*t, P//q, b*e[2], b*e[3]), "new clock")
            require(f1 == (q*t, 0, q*e[2], q*e[3]), "new slice")
            r, ell = sorted((e1[1], f1[0]))
            require(2*t <= r <= ell <= P and r*ell == t*P, "exchanged sizes")
            require(ell**2 >= t*P, "volume error")
            cases += 1
    return {"nontrivial_translations": cases, "largest_modulus": 15}


def check_transfer(v, w, lam, mu, T):
    equal(fsum(x*x for x in v), 1.)
    equal(fsum(x*x for x in w), 1.)
    equal(fsum(x*y for x, y in zip(v, w)), 0.)
    n = len(v)
    indices = range(n)

    def kernel(t, i, j):
        return ((1-lam**t)*v[i]*v[j] + lam**t*(i == j)
                + (mu**t-lam**t)*w[i]*w[j])

    def z(t):
        return 1+(n-2)*lam**t+mu**t

    pairs = tuple(product(indices, repeat=2))
    require(min(kernel(1, i, j) for i, j in pairs) > 0, "positive kernel")
    p = [kernel(T, i, i)/z(T) for i in indices]
    joint = [[kernel(T//2, i, j)**2/z(T) for j in indices] for i in indices]
    for i in indices:
        equal(fsum(joint[i]), p[i])
    values = [(joint[i][j], log(joint[i][j]/p[i]/p[j])) for i, j in pairs]
    info = fsum(q*x for q, x in values)
    entropy = log(z(T))-T*((n-2)*lam**T*log(lam)+mu**T*log(mu))/z(T)
    require(log(z(T))-1e-12 <= info <= entropy+1e-12, "information bounds")
    require(fsum(q*exp(-x/2) for q, x in values) <= z(T)**(-.5)+1e-12,
            "affinity estimate")
    for alpha in (.01, .1, .25, .5, .95):
        lhs = fsum(q*exp(alpha*x) for q, x in values)
        rhs = z((1-alpha)*T)/z(T)**(1-alpha)
        require(lhs <= rhs+1e-12, "positive moment estimate")
    return {"clock": T, "Y": round(log(z(T)), 9),
            "information": round(info, 9), "entropy": round(entropy, 9)}


def finite_transfers():
    examples = []
    shapes = [([1/sqrt(3)]*3, [1/sqrt(2), -1/sqrt(2), 0.]),
              ([.5, .5, sqrt(.5)], [1/sqrt(2), -1/sqrt(2), 0.]),
              ([.4, .4, .2, .8], [1/sqrt(2), -1/sqrt(2), 0., 0.])]
    for v, w in shapes:
        for lam in (.01, .35, .7, .98):
            for mu in (lam/2, lam+(1-lam)/8):
                for T in (2, 4, 10, 32):
                    examples.append(check_transfer(v, w, lam, mu, T))
    return {"transfers_and_clocks": len(examples), "positive_moments": 5*len(examples),
            "nonuniform_example": examples[53]}


def log_b(x):
    # Series at the larger of the two modular arguments, as in the aspect check.
    s = max(x, 1/x)
    return (pi*s/12 + log1p(2*fsum(exp(-pi*s*k*k) for k in range(1, 13)))
            - fsum(log1p(-exp(-2*pi*s*k)) for k in range(1, 13)))


def rectangular_control():
    b = pi/12
    rows = []
    for t in (2, 4, 8, 16, 32):
        P = t**2
        U, V = log_b(t*P), log_b(t/P**3)
        Y = 2*U+V+log(3)+log1p(exp(U-V)/3)-3*b*t*P
        defect = (t*Y/P**3-b)*(P/t)**2
        correction = (exp(b*(t*P-P**3/t))/3+10*exp(-pi*t*P))/(P*t)
        require(abs(defect+b-log(3)/(P*t)) <= correction+2e-12, "asymptotic residual")
        require(-3*b <= defect <= 6*b, "two-sided size bound")
        rows.append({"t": t, "P": P, "error_over_rho_squared": round(defect, 10)})
    return {"asymptotic": round(-b, 10), "examples": rows}


def bit_control():
    rows = []
    for P, t in ((4, 2), (8, 4), (12, 4), (16, 4), (24, 6)):
        step = t/P**3
        y, b, information = 0., 0., 0.
        for k in range(1, P**4+1):
            u = k*step
            a = exp(-u)
            corr = 2*exp(-u/2)/(1+a)
            y += log1p(a)
            b += u*a/(1+a)
            information += ((1+corr)*log1p(corr)+(1-corr)*log1p(-corr))/2
            if k in (P**3, P**4):
                require(y-1e-9 <= information <= y+b+1e-9, "product information")
                rows.append({"P": P, "t": t, "bits": k, "Q": round(step*y, 9),
                             "B": round(step*b, 9), "I_over_S": round(step*information, 9)})
        # Integral comparison for the monotone summand and the omitted tail.
        d = pi**2/12
        require(d-step*log(2)-exp(-t*P)-1e-10 <= step*y <= d+1e-10,
                "Riemann sum for the extended model")
    return {"limiting_Q_extended": round(pi**2/12, 9), "sums": rows}


def record():
    return {"scope": "Rational estimates and finite comparison models. No Wilson measurements.",
            "arithmetic": pressure_arithmetic(), "shifts": shift_arithmetic(),
            "transfers": finite_transfers(), "rectangular_control": rectangular_control(),
            "bits": bit_control()}


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--write", action="store_true")
    args = parser.parse_args()
    out = json.dumps(record(), sort_keys=True, indent=2, allow_nan=False)+"\n"
    if args.write:
        OUTPUT.write_text(out)
    print(out, end="")
