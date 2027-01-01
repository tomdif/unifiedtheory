#!/usr/bin/env python3
"""Pointwise quaternion checks for a Wilson Hessian defect decomposition.

No interacting-law samples or spectral-gap estimates are computed here.
Analytic argument: tmp/ym-next-integrated-curvature-audit.txt.
"""
import json
from itertools import combinations

import numpy as np

from probe_yang_mills_nonflat_hessian import adj, inv, jet, mul
from probe_yang_mills_linearized_blocking import qexp, qinv, qmul


def main():
    rng = np.random.default_rng(2026111412)
    one = np.array([1., 0., 0., 0.])
    errors, margins = [], []
    for scale in (0., 1e-6, .001, .1, 1., 3.):
        for _ in range(32):
            links = [qexp(rng.normal(size=3)) for _ in range(3)]
            target = qexp(scale*rng.normal(size=3))
            prefix = qmul(qmul(links[0], links[1]), qinv(links[2]))
            links.append(qmul(qinv(target), prefix))
            velocities = rng.normal(size=(4, 3))
            factors = [jet(q, h) for q, h in zip(links, velocities)]
            factors[2], factors[3] = inv(factors[2]), inv(factors[3])
            actual = mul(mul(mul(factors[0], factors[1]), factors[2]), factors[3])

            prefix = one.copy()
            transported = []
            for j, (q, h) in enumerate(zip(links, velocities)):
                if j < 2:
                    factor, tangent = q, h
                else:
                    factor, tangent = qinv(q), -adj(qinv(q), h)
                transported.append(adj(prefix, tangent))
                prefix = qmul(prefix, factor)
            total = sum(transported)
            crossed = sum(np.cross(transported[i], transported[j])
                          for i, j in combinations(range(4), 2))
            predicted = prefix[0]*(total@total)+2*(crossed@prefix[1:])
            observed = -actual[2][0]
            chord = np.linalg.norm(prefix-one)
            lower = total@total-(2*chord**2+3*chord)*np.sum(velocities**2)
            assert np.linalg.norm(prefix-target) < 1e-14
            assert abs(observed-predicted) < 1e-11
            assert observed >= lower-1e-11
            errors.append(abs(observed-predicted))
            margins.append(observed-lower)

    # The Young inequality used in the moment transfer is exact after
    # setting x=sqrt(Q): Q/128-3*lambda*sqrt(6Q)+1728*lambda^2
    # equals (x-192*sqrt(6)*lambda)^2/128.
    import sympy as s
    x, t = s.symbols('x t', real=True)
    assert s.simplify(x*x/128-3*t*s.sqrt(6)*x+1728*t*t
                      -(x-192*s.sqrt(6)*t)**2/128) == 0
    print(json.dumps({
        "pointwise_plaquette_cases": len(errors),
        "maximum_hessian_identity_error": max(errors),
        "minimum_lower_bound_margin": min(margins),
        "young_square_identity_exact": True,
        "weighted_entropy_absorption_proved": False,
        "physical_mass_gap_proved": False,
        "lean_verified": False,
    }, indent=2))


if __name__ == '__main__':
    main()
