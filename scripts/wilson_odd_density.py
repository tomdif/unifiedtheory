#!/usr/bin/env python3
"""Finite rational identities behind the ordinary and angular Fourier bounds."""

import argparse
import json
from fractions import Fraction as Q
from itertools import product
from pathlib import Path

OUTPUT = Path(__file__).resolve().parents[1] / "data" / "wilson_odd_density.json"


def difference(rho, cosine):
    return (1 + rho) * (1 - cosine) / ((1 - rho)**2 + 2*rho*(1 - cosine))


def check_cosine():
    tests = 0
    for rho in (Q(1, 128), Q(1, 3), Q(3, 4), Q(1023, 1024)):
        for m in range(16, 33):
            u = Q(m, 32)
            u2 = 2*u*u - 1
            den = 1 - 2*rho*u + rho*rho
            den2 = 1 - 2*rho*u2 + rho*rho
            # Sum the real cosine series via its geometric recurrence.
            assert (1-rho) * (u-rho) / den == 1 - difference(rho, u)
            gap = difference(rho, u2) - difference(rho, u)
            assert gap == (1+rho)*(1-rho)**2*(u-u2)/(den*den2)
            assert 0 <= gap <= 2
            tests += 1
    # A >= t^2/16, cos(t) - cos(2t) >= 3t^2/8,
    # denominators <= 2t^2 and 5t^2 on the annulus of the proof.
    floor = Q(1, 16) * Q(3, 8) / (2 * 5)
    assert floor == Q(3, 1280)
    return {"cases": tests, "annular_lower_bound": str(floor)}


def check_signs():
    # Illustrative non-Wilson grid density. Its axial parameter is
    # exp(-y)=1/64, with y larger than every principal angular frequency.
    rho = Q(1, 64)
    angles = [1 - Q(1, 2**19)]
    for _ in range(9):
        angles.append(2*angles[-1]**2 - 1)
    assert min(angles) > 0
    values = [1 - difference(rho, v) for v in angles]
    cases = 0
    for signs in product((-1, 1), repeat=4):
        if min(signs) > 0:
            continue
        for axis in range(4):
            sign = signs[axis]
            same = sum(c == sign for c in signs)
            opposite = 4 - same
            # T = sign times (5 + sum_j signs[j] * (1-D_y(q_j))).
            baseline = [sign*5 + same*x - opposite for x in values]
            assert all(abs(x) <= 9 for x in baseline)
            telescoped = 0
            for k in range(len(values)-1):
                angular = opposite * (1 - values[k])
                loss = baseline[k] - baseline[k+1]
                one_axis = values[k] - values[k+1]
                assert 0 <= one_axis <= loss + angular
                assert 0 <= angular <= 2*opposite
                telescoped += loss
                cases += 1
            assert telescoped == baseline[0] - baseline[-1]
            assert 0 <= telescoped <= 18
    return {"parities": 15, "chosen_time_axes": 4, "scale_tests": cases}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--write", action="store_true")
    args = parser.parse_args()
    record = {
        "scope": "Finite cosine identities and a non-Wilson sign model. No measured spectrum.",
        "cosine_kernel": check_cosine(),
        "dyadic_telescoping": check_signs(),
        "opposite_sign_count_to_angular_power": {str(r): r+2 for r in range(1, 4)},
    }
    output = json.dumps(record, indent=2, sort_keys=True) + "\n"
    if args.write:
        OUTPUT.write_text(output, encoding="utf-8")
    print(output, end="")


if __name__ == "__main__":
    main()
