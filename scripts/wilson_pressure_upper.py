#!/usr/bin/env python3
"""Verify the Laurent-spectrum coordinate identities and one prime phase test."""

import json
from math import isqrt

import sympy as sp


def check_coordinates():
    t, x, u, k, y, p, q, m, n, tau = sp.symbols("t X u k Y p q M N tau", positive=True)
    a, b, c, d, top = sp.symbols("A B C D U", real=True)
    identities = []

    def verify(label, *pairs):
        for lhs, rhs in pairs:
            assert sp.simplify(lhs - rhs) == 0, (label, lhs, rhs)
        identities.append(label)

    def exponent(y0, p0, q0):
        return a*y0*p0/q0 + b*y0 + c*p0 + d*q0

    def ratios(t0, x0, u0):
        return t0*x0/u0, t0*u0/x0, t0/(x0*u0)

    direct = ratios(t, x, u)
    verify("Laurent exponent", (exponent(*direct), t*(a*x*u + b*x/u + c*u/x + d/(x*u))))
    t0, x0, u0 = sp.sqrt(y*p), sp.sqrt(y/q), sp.sqrt(p/q)
    verify("inverse coordinates", *zip(ratios(t0, x0, u0), (y, p, q)))
    verify("ordinary exchange", *zip(ratios(u0, x0, t0), (1/q, p, 1/y)))
    shifted = ratios(x0/k, k*t0, u0)
    verify("skew exchange", *zip(shifted, (y, 1/(k**2*q), 1/(k**2*p))))
    verify("unchanged Y slopes", (exponent(*shifted).diff(y), a*p/q + b))
    verify("unchanged p slopes", (exponent(1/q, p, 1/y).diff(p), a*y/q + c))
    verify("spectator threshold", (y/shifted[2]/k**2, y*p))
    scaling = ratios(x*sp.sqrt(m*n), x, sp.sqrt(m*n)*tau)
    verify("spectator scaling", *zip(scaling, (x**2/tau, m*n*tau, 1/tau)))
    rate = m*(top - x**2*a - c)
    verify("isolated rates", (exponent(*scaling) - m*n*tau*top, -n*tau*rate + (x**2*b+d)/tau))
    base = ratios(sp.sqrt(x*m), x, sp.sqrt(x*m))
    verify("summable majorant", (exponent(*base) - m*top, -rate + x*b + d/x))
    gap = sp.Symbol("C_gap", nonnegative=True)
    derivative = sp.diff(-gap/(k**2*q), q)
    verify("monotonicity sign", (derivative, gap/(k**2*q**2)))
    assert derivative.is_nonnegative
    s, r = sp.symbols("s r", positive=True)
    verify("bilinear in squared lengths",
           (exponent(*direct).subs({x: sp.sqrt(s), u: sp.sqrt(r)}) * sp.sqrt(s*r)/t,
            a*s*r+b*s+c*r+d))
    return identities


def check_phase():
    # Repeated characters are allowed. Store phase bins as exact integers.
    k, bins = 65537, 8
    residues = (1, 137, 4211, 19867, 55236)
    assert k > bins**len(residues)
    assert all(k % d for d in range(2, isqrt(k) + 1))
    seen = {}
    for j in range(k):
        box = tuple(bins*((r*j) % k)//k for r in residues)
        if box in seen:
            a = j - seen[box]
            b = pow(a, -1, k)
            distances = [min((a*r) % k, (-a*r) % k) for r in residues]
            assert 0 < a < k and (a*b) % k == 1
            assert max(distances)*bins < k
            return {
                "prime": k,
                "residues": list(residues),
                "bins_per_coordinate": bins,
                "aligned_power": a,
                "inverse_power": b,
                "maximum_phase_distance_in_turns": str(sp.Rational(max(distances), k)),
            }
        seen[box] = j
    raise AssertionError("No collision among prime phase powers")


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run without -O so that assertions are checked.")
    print(json.dumps({
        "scope": "Exact coordinate algebra and one finite phase test. No Wilson spectrum is estimated.",
        "identities": check_coordinates(),
        "phase_test": check_phase(),
    }, indent=2))
