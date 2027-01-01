#!/usr/bin/env python3
"""Finite posterior identities, Gaussian ring algebra and radial constants."""

from fractions import Fraction as F
import json
from itertools import product

import sympy as sp


def check_ring():
    states = (0, 1)
    records = [(F(1, 2), F(1, 5)), (F(1, 5), F(3, 5)), (F(3, 10), F(1, 5))]
    assert all(sum(f[i] for f in records) == 1 for i in states)
    means, grams = 0, 0
    for rate, period in product((F(1, 2), F(3, 5), F(9, 10)), (16, 24)):
        half = period // 2

        def transition(t, x, y):
            return (1 + (1 if x == y else -1)*rate**t)/2

        weights = {(x, y): transition(half, x, y)**2/(1+rate**period)
                   for x, y in product(states, repeat=2)}
        assert sum(weights.values()) == 1
        for f in records:
            mean = (f[0]+f[1])/2
            var = (f[0]-f[1])**2/4
            posterior = {}
            for t in range(1, half):
                for x, y in weights:
                    posterior[t, x, y] = sum(
                        transition(t, x, z)*f[z]*transition(half-t, z, y)
                        for z in states
                    )/transition(half, x, y)
                assert sum(w*posterior[t, x, y] for (x, y), w in weights.items()) == mean
                means += 1
            for t, s in product(range(1, half), repeat=2):
                gram = sum(w*(posterior[t, x, y]-mean)*(posterior[s, x, y]-mean)
                           for (x, y), w in weights.items())
                target = var*(rate**(t+s)+rate**(period-t-s))/(1+rate**period)
                assert gram == target
                grams += 1
    return {"rings": 6, "outcomes": len(records), "exact_means": means, "exact_gram_entries": grams}


def check_symbolic():
    a, b, d, u, v, q = sp.symbols("a b d u v q", positive=True)
    # Use sqrt probabilities u and v.
    delta = (u-v)**2 - (u**2-v**2)**2/(2*(u**2+v**2))
    assert sp.factor(delta - (u-v)**4/(2*(u**2+v**2))) == 0
    norm = 1+a*b*d
    rq, rs, r1 = (a+b*d)/norm, (a*b+d)/norm, (b+a*d)/norm
    assert sp.factor(1-rq**2 - (1-a**2)*(1-b**2*d**2)/norm**2) == 0
    reverse = (rs-rq*r1)**2/((1-rq**2)*(1-r1**2))
    predicted = d**2*(1-a**2)*(1-b**2)/((1-a**2*d**2)*(1-b**2*d**2))
    assert sp.factor(reverse-predicted) == 0
    forward = (rq-rs*r1)**2/((1-rs**2)*(1-r1**2))
    assert sp.factor((1-reverse)*(1-rq**2)-(1-forward)*(1-rs**2)) == 0
    # Radial expansion of -log(1-exp(-2q|p|)) in three dimensions.
    pressure = sp.simplify(4*sp.pi/(2*sp.pi)**3*sp.factorial(2)*sp.zeta(4)/(2*q)**3)
    assert pressure == sp.pi**2/(720*q**3)
    step = sp.limit(q**4*(pressure-pressure.subs(q, q+1))/2, q, sp.oo)
    assert step == sp.pi**2/480
    variance = 2*sp.pi*sp.factorial(1)/(2*q)**2
    derivative_variance = 2*sp.pi*sp.factorial(3)/(2*q)**4
    assert sp.simplify(q**2*derivative_variance/variance) == sp.Rational(3, 2)
    return {
        "hellinger_comparison": True,
        "gaussian_pair_identity": True,
        "gaussian_reverse_identity": True,
        "gaussian_chain_rule": True,
        "gaussian_thermal_log_per_volume": str(pressure),
        "gaussian_information_per_volume": str(pressure/2),
        "gaussian_increment_leading_coefficient": str(step),
        "radial_derivative_variance_ratio": "3/2",
    }


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run without -O so that assertions are checked.")
    print(json.dumps({
        "scope": "Finite two-state posterior and symbolic identities, without Wilson rate estimates.",
        "finite": check_ring(),
        "symbolic": check_symbolic(),
    }, indent=2))
