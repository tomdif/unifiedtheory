#!/usr/bin/env python3
"""Finite arithmetic and quadrature checks on the atoms-plus-sphere model."""

import argparse
import json
import math
from fractions import Fraction as Q
from pathlib import Path

OUTPUT = Path(__file__).resolve().parents[1] / "data" / "wilson_rotation_lower.json"


def check_blocks():
    # Atom mass is 1/4 each. The unit vectors have entries sqrt(2)*(1,+/-1).
    cases = 0
    for x in (Q(3, 2), Q(7, 3), Q(11)):
        for sign in (-1, 1):
            matrix = ((x, 1/x), (1/x, x))
            values = (1, sign)
            applied = [sum(a*b for a, b in zip(row, values))/4 for row in matrix]
            eigenvalue = (x+sign/x)/4
            assert applied == [eigenvalue, sign*eigenvalue]
            cases += 1
        for y in (Q(1, 17), Q(5, 8), Q(29)):
            # Couplings squared after removing the common sphere measure.
            plus, minus = (x+y)**2/8, (x-y)**2/8
            assert plus-minus == x*y/2
            cases += 1
    atom, sphere, coupling = 16, 3, 4
    shift = 2*coupling-atom
    vector = coupling-atom
    remainder = 2*coupling+sphere-2*atom
    vector_error = sphere+vector-atom
    cross = 2-atom
    defect = cross-atom
    assert shift == -8 and vector == -12
    assert remainder == -21 < -16 < cross == -14 and defect == -30
    assert vector_error == -25 and vector_error-(-15) == -10
    assert vector-10 == -22 < defect/2
    return {"cases": cases, "resolvent_error_exponent": remainder,
            "vector_error_exponent": vector_error, "loss_exponent": defect}


def check_hyperbolic():
    # Rational arguments for exp(4u), exp(4u') keep all identities exact.
    def cosh2(x):
        return (x+1/x)**2/4

    def tanh(x):
        return (x*x-1)/(x*x+1)

    values = [Q(1, 30), Q(3, 8), Q(1), Q(7, 4), Q(58)]
    for x in values:
        for y in values:
            lhs = min(cosh2(x), cosh2(y))*(tanh(x)-tanh(y))**2
            rhs = (cosh2(x/y)-1)/max(cosh2(x), cosh2(y))
            assert lhs == rhs
            r = x/y
            assert (cosh2(r)-1)*2/(r+1) == (r-1-1/r+1/r**2)/2
    return len(values)**2


def integrate(fun, lo, hi, n=4096):
    step = (hi-lo)/n
    return step/3*(fun(lo)+fun(hi)+math.fsum(
        (4 if j % 2 else 2)*fun(lo+j*step) for j in range(1, n)))


def check_limits():
    pi = math.pi
    clock = 8*math.sqrt(2/pi)
    derivative = 64/(3*pi)
    check_clock = 16/pi*integrate(lambda x: math.exp(-2*x*x), -8, 8)
    check_derivative = 128/(3*pi)*integrate(lambda u: 1/math.cosh(4*u)**2, -8, 8)
    assert abs(clock-check_clock) < 1e-11
    assert abs(derivative-check_derivative) < 1e-11
    assert abs(derivative/clock-8/(3*math.sqrt(2*pi))) < 1e-11
    accepted = []
    for c in (0.125, 0.5, 1.0):
        coefficient = integrate(
            lambda v: math.sinh(4*c*v)**2*(1-math.tanh(2*c*v)), 0, 1)/pi
        r = 4*c
        closed = ((math.exp(r)+math.exp(-r)-2)/r-1+(1-math.exp(-2*r))/(2*r))/(2*pi)
        assert abs(coefficient-closed) < 1e-11 and closed > 0
        accepted.append({"c": c, "A_c": round(closed, 9),
                         "scaled_accepted_over_loss": round(closed/clock, 9)})
    return {"loss": round(clock, 9), "derivative": round(derivative, 9),
            "scaled_derivative_over_loss": round(derivative/clock, 9),
            "accepted": accepted}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--write", action="store_true")
    args = parser.parse_args()
    record = {
        "scope": "Comparison model with two atoms and a sphere. No Wilson spectrum measured.",
        "parity_blocks": check_blocks(),
        "hyperbolic_cases": check_hyperbolic(),
        "limit_coefficients": check_limits(),
    }
    output = json.dumps(record, indent=2, sort_keys=True) + "\n"
    if args.write:
        OUTPUT.write_text(output, encoding="utf-8")
    print(output, end="")


if __name__ == "__main__":
    main()
