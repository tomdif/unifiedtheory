#!/usr/bin/env python3
"""Check the posterior constants, Gaussian action and reflected ring identities."""

from fractions import Fraction as F
import json
from math import factorial

import sympy as sp


def timing_constants():
    theta = F(4, 5)
    sup_second = F(1, 16) + F(9, 8)**3 * F(4, 9)
    assert sup_second == F(89, 128)
    fisher = (F(3, 16)**2/(1-theta**2) + 2*sup_second/(theta*(1+theta))
              + 4*(1-theta)/(theta**2*(1+theta)))
    assert fisher < 2
    lower = F(factorial(5), 2**6)
    upper = 2*4**2*factorial(3)
    lag = F(1, 2)*4**2*factorial(3)
    assert lower == F(15, 8) and upper == 192 and lag == 48
    return {"second_derivative_factor": str(sup_second), "fisher_factor_upper": str(fisher),
            "inverse_moment_lower": str(lower), "inverse_moment_upper": upper,
            "lag_factor_upper": int(lag)}


def check_symbolic():
    m, r = sp.symbols("m r", positive=True)
    # One real Fourier mode after absorbing the staggering phases.
    d = sp.Matrix([[1, 2, 3, 4]])
    precision = m**2*sp.eye(4)+d.T*d
    cov = (d*precision.inv()*d.T)[0]
    assert sp.simplify(cov - 30/(m**2+30)) == 0
    for i in range(4):
        others = [j for j in range(4) if j != i]
        v = precision.extract([i], others)
        schur = precision[i, i] - (v*precision.extract(others, others).inv()*v.T)[0]
        target = m**2 + d[i]**2*m**2/(m**2+30-d[i]**2)
        assert sp.simplify(schur-target) == 0
    primitive = r**3/(3*(r**2+m**2)**sp.Rational(3, 2))
    assert sp.simplify(primitive.diff(r) - m**2*r**2/(r**2+m**2)**sp.Rational(5, 2)) == 0
    assert primitive.subs(r, 0) == 0 and sp.limit(primitive, r, sp.oo) == sp.Rational(1, 3)
    return {"covariance": str(sp.factor(cov)), "schur_axes": 4, "radial_integral": "1/3"}


def check_rings():
    # Time spacing 1.  Tangential integration leaves normal precision
    # a D^T D + m^2 and divergence a D B + independent noise of variance 1-a.
    rings, entries = 0, 0
    for n in (8, 12, 16):
        d = -sp.eye(n)
        for j in range(n):
            d[j, (j+1) % n] = 1
        lap = d.T*d
        identity = sp.eye(n)
        half = n//2
        cuts = [0, half]
        for mass_squared in (sp.Integer(1), sp.Rational(1, 4)):
            for transverse in (0, 2, 5):
                a = mass_squared/(mass_squared+transverse)
                normal = (a*lap+mass_squared*identity).inv()
                cell = a**2*d*normal*d.T + (1-a)*identity
                expected = identity-mass_squared*(lap+(transverse+mass_squared)*identity).inv()
                assert cell == expected
                regression = a*d*normal[:, cuts]
                gram = regression*normal.extract(cuts, cuts).inv()*regression.T
                for j in range(half):
                    for k in range(half):
                        assert gram[j, k] == -cell[j, n-1-k]
                        entries += 1
                rings += 1
    return {"rings": rings, "posterior_gram_entries": entries}


def logarithmic_example():
    # m_n=2^(-4^n), L(t)=1+log_2(t).  Use only the exponents of two.
    out = []
    for count in range(1, 7):
        total = sum(F(1, 2**n) for n in range(1, count+1))
        weighted = sum(F(4**n, 2**n) for n in range(1, count+1))
        assert total < 1 and weighted == 2**(count+1)-2
        out.append({"species": count, "weight_sum": str(total),
                    "weighted_sum": int(weighted)})
    return out


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run without -O so that assertions are checked.")
    print(json.dumps({
        "scope": "Exact constants and Gaussian comparison identities. No estimate of a Wilson mass.",
        "timing": timing_constants(),
        "symbolic": check_symbolic(),
        "finite": check_rings(),
        "logarithmic_example": logarithmic_example(),
    }, indent=2))
