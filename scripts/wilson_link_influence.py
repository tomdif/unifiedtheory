#!/usr/bin/env python3
"""Checks for WILSON_LINK_INFLUENCE.md. Only the scalar thresholds use Arb."""
import argparse
import json
import math
from pathlib import Path
from fractions import Fraction as Q

from flint import arb as A, ctx
import numpy as np

OUTPUT = Path(__file__).resolve().parents[1] / "data" / "wilson_link_influence.json"


def check(condition, label):
    if not condition:
        raise ArithmeticError(label)


def constants():
    ctx.prec = 160
    m = A(10000)
    beta = A("0.130895")
    alpha = A("0.02")
    p = 4*beta/(3*A.pi())
    spatial = 12+2*alpha.cosh()+4*(alpha/2).cosh()
    temporal = 6+12*(alpha/2).cosh()
    check(18*p < temporal*p < spatial*p < 1, "row bounds")
    check(4/m < alpha/4, "monotone response")
    check(192*m**4*(-alpha*(m/4-A(1)/2)).exp() < A(".000375"), "small coefficient")
    g = A("0.0135")
    check(3/m < (alpha-g)/2, "trace monotonicity")
    check(216*A.pi()*beta*alpha.exp()*m**3*(-(alpha-g)*m/2).exp() < 1,
          "signed band trace comparison")
    pref = A(64)*216/15*A(".104").exp()
    check(2*pref < 2100 and pref*(-A(".052")*m).exp() < 1, "trace")
    check(4/m < A(".026"), "conditional monotonicity")
    check(8*A(288*2100).sqrt()*m**4*(-A(".026")*m).exp() < A("1e-93"),
          "conditional coefficient")
    for i in range(100):
        z = Q(100+i, 100)
        check(12+2*(2*z*z-1)+4*z-(6+12*z) == 4*(z-1)**2, "row difference")
        r = Q(math.factorial(2*i+1)*(i+1), math.factorial(2*i+3))
        check(r == Q(1, 2*(2*i+3)), "derivative series")
    return dict(precision_bits=ctx.prec, beta="0.130895", gap="0.02",
                response_upper="0.000375", min_m=10000, signed_band="0.0135",
                conditional_response_upper_through_819="1e-93")


def marginal():
    """Chebyshev quadrature on the base semicircle, a diagnostic only."""
    size = 4096
    t = math.pi*np.arange(1, size+1)/(size+1)
    s, radial = np.cos(t), np.sin(t)
    count = 0
    for a in (0, .05, .1, .5, 1, 2, 3, 5, 10, 30):
        for b in (0, .05, .2, 1, 2, 4, 10, 20):
            weights = radial**2*np.exp(a*s)
            if b:
                weights *= np.sinh(b*radial)/(b*radial)
            weights /= weights.sum()
            mean = weights @ s
            derivative = weights @ np.maximum(s-mean, 0)
            check(derivative <= 2/(3*math.pi)+1e-7, "directional TV")
            if not a and not b:
                check(abs(derivative-2/(3*math.pi)) < 1e-7, "hemisphere")
            count += 1
    return dict(projection_cases=count, nodes=size)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--write", action="store_true")
    args = parser.parse_args()
    record = dict(scalar=constants(), numerical=marginal(),
                  scope="Arb thresholds and one-link diagnostics. No Wilson path simulation.")
    raw = json.dumps(record, sort_keys=True, indent=2)+"\n"
    if args.write:
        OUTPUT.write_text(raw)
    print(raw, end="")


if __name__ == "__main__":
    main()
