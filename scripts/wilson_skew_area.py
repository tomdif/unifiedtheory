#!/usr/bin/env python3
"""Arithmetic and transfer checks for WILSON_SKEW_AREA.md."""
from fractions import Fraction as Q
from itertools import product
from math import cos, exp, factorial, fsum, gcd, isclose, lcm, log, pi
from pathlib import Path
import argparse
import json

OUTPUT = Path(__file__).resolve().parents[1]/"data"/"wilson_skew_area.json"


def require(test, context):
    if not test:
        raise ArithmeticError(context)


def generators():
    trials = changed = 0
    for denominator in range(2, 12):
        for nums in product(range(denominator), repeat=3):
            if not any(nums):
                continue
            fractions = [Q(n, denominator) for n in nums]
            order = lcm(*(x.denominator for x in fractions))
            for i in range(3):
                active, y, z = fractions[i:]+fractions[:i]
                a, k = active.numerator, active.denominator
                transverse_order = lcm((k*y).denominator, (k*z).denominator)
                require(k*transverse_order == order, "residual order")
                trials += 1
                if k == 1:
                    continue
                b = pow(a, -1, k)
                c = a*b//k
                require(c*k-a*b == -1, "basis determinant")
                # With the displayed period lengths the half-step divisibility
                # and the factorial roots for M<=5 are both exact.
                unit = 2*denominator*factorial(5)
                t, x, u, v = (r*unit for r in (5, 8, 11, 12))
                original = (t, active*x, y*u, z*v)
                spatial = (0, x, 0, 0)
                h = tuple(b*s-c*r for s, r in zip(original, spatial))
                w = tuple(k*s-a*r for s, r in zip(original, spatial))
                require(h[1] == x//k and w[1] == 0, "height")
                for j in (0, 2, 3):
                    require(h[j]*k == b*w[j], "fractional closing")
                    require(h[j] % factorial(5) == 0, "symmetry root")
                require(h[1]*w[0] == x*t, "volume")
                changed += 1
    return {"axes": trials, "nontrivial_basis_changes": changed}


def root_arithmetic():
    count = 0
    for m in range(1, 20):
        for r in range(1, 501):
            char_order = r//gcd(factorial(m), r)
            if char_order > 1:
                require(r > m, "order of root character")
                require(len({j % r for j in range(m+1)}) == m+1, "orthogonality")
                count += 1
    return count


def transport():
    count = 0
    for k, R, f, g in product(range(1, 11), range(1, 6), range(2, 9), range(1, 13)):
        a = k*R*f
        x = a*g
        factor = Q(k*R, a-k*R)*(1-Q(a, x))
        require(1+factor == Q((x-k*R)*a, x*(a-k*R)), "return coefficient")
        require(0 <= factor <= Q(k*R, a-k*R), "return loss")
        # Recover the shorter-clock value when the unscaled A3 is an equality.
        base, prev = Q(2, 5), Q(-1, 8)
        new = prev-factor*(base-prev)
        beta = Q(a-k*R, x-k*R)
        require(prev*a == beta*x*new + (1-beta)*k*R*base, "pressure normalization")
        count += 1
    return count


def circulants():
    # Reversible walks on a circle with uniform stationary measure.
    # K=(1-delta)I+delta*lazy_walk has positive spectrum. A small
    # independent uniform refresh makes all kernel entries positive.
    count = powers = 0
    for n, delta in product((6, 8, 9, 12, 16, 20), (.2, .5, .95)):
        eigen = [1.] + [.96*(1-delta*(1-cos(2*pi*j/n))/2) for j in range(1, n)]
        for r in (2, 4):
            z = fsum(x**r for x in eigen)
            for shift in range(1, n):
                char = [cos(2*pi*shift*j/n) for j in range(n)]
                def twist(t):
                    return fsum(a*x**t for a, x in zip(char, eigen))
                for a in (r+2, r+6, r+12):
                    x = a+8
                    w0, wa, wx = log(z)/r, log(twist(a))/a, log(twist(x))/x
                    lower = wa-r/(a-r)*(1-a/x)*(w0-wa)
                    require(wx+1e-12 >= lower, "return on circle")
                    count += 1
        for j, val in enumerate(eigen[1:], 1):
            for m in range(1, 8):
                power = eigen[(m*j) % n]
                require(1-power <= m*m*(1-val)+1e-12, "phase power")
                powers += 1
    return {"shifted_returns": count, "phase_powers": powers}


def budgets():
    # M <= 2 exp(Lambda/5).  Bound (exp(Lambda)-1)/M^2
    # below by exp(3 Lambda/5)/8 and retain two Taylor terms.
    for lam in (400, 1600, 10000, 10**6):
        require(Q(3*lam, 5)**2/16 > lam, "charged tail exponent")
        require(Q(6*lam, 100) < Q(lam, 10), "trace exponent")
        require(lam//10 > 1, "power budget")
    for seed in (Q(0), Q(3, 17), Q(1)):
        err = seed
        for _ in range(2):
            err = 2*err+24
        require(err == 4*seed+72, "two spectator secants")
    rates = []
    for q in (2, 3, 4, 5, 6, 12):
        factor = 1-Q(1, q*q)
        value = sum(factor/Q(q)**(2*j) for j in range(12))
        require(value == 1-Q(1, q**24), "inversion remainder")
        rates.append({"q": q, "area_coefficient": str(factor)})
    return {"spectator_loss": 72, "character_rates": rates}


def product_transfer():
    # A tensor power of a positive two-state transfer, with commuting
    # translations shifting the tensor factors. Each cycle contributes
    # exactly the trace at the multiplied period.
    cases = 0
    for n in (3, 4, 5, 6, 8):
        for shift in range(1, n):
            q = n//gcd(n, shift)
            for lam, t in product((.2, .7, .93), (2, 3, 5)):
                point = lam**t
                total = 0.
                for state in product((-1, 1), repeat=n):
                    weight = 1.
                    for i, a in enumerate(state):
                        weight *= (1+point*a*state[(i+shift) % n])/2
                    total += weight
                target = (1+lam**(q*t))**(n//q)
                require(isclose(total, target, rel_tol=1e-12), "cycle trace")
                require(total <= (1+point)**n+1e-12, "absolute shift")
                cases += 1
    return cases


def record():
    return {"scope": "Arithmetic and synthetic kernels only. No physical Wilson pressure measurement.",
            "generators": generators(), "charged_root_cases": root_arithmetic(),
            "return_normalizations": transport(), "circulants": circulants(),
            "budgets": budgets(), "product_traces": product_transfer()}


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--write", action="store_true")
    args = parser.parse_args()
    result = json.dumps(record(), indent=2, sort_keys=True, allow_nan=False)+"\n"
    if args.write:
        OUTPUT.write_text(result)
    print(result, end="")
