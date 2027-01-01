#!/usr/bin/env python3
"""Check scalar estimates in WILSON_SCALE_CLOSURE.md with exact arithmetic.

Run without options to print the deterministic JSON result. The check does
not construct continuum fields or evaluate the Wilson vacuum pressure.
"""
from fractions import Fraction as F
from itertools import combinations_with_replacement
import json
from math import factorial


def check_transport():
    # Compare affine functions of M >= 0 by constant and linear coefficients.
    # Assume c <= M d^8, c_shift <= 2 M d^8 and c <= d <= 1/4.
    r = F(1, 4)
    speed = F(3) - 1
    rate = speed / (1 + speed / 4)
    assert (speed, rate) == (2, F(4, 3))
    leading, slope = F(4), F(1)  # K = 4 + M for alpha = 2 + K d
    assert 3 / (1 - r) <= leading
    assert 6 * r**6 + 6 * r**3 / (1 - r) <= slope
    # exp(-d-c) >= 1 - 2d. The denominator of (13) is at least 1.
    assert 1 - 2 * r + speed / 4 >= 1
    decay = rate / 8
    assert decay == F(1, 6)
    # The excess coefficient above 4/3 divided by d is at most 6 + M.
    assert (1 - rate / 4) * leading + 2 * rate + decay <= 6
    assert (1 - rate / 4) * slope <= 1

    fixed = F(1, 16)
    fixed_speed = 3 / (1 - fixed) - 1
    fixed_rate_lower = fixed_speed / (1 + fixed_speed / 4)
    assert fixed_rate_lower > rate
    return {
        "leading_speed": str(speed),
        "moving_cutoff_exponent": "-1/8",
        "integrated_cutoff_cost_at_most": str(1 / decay),
        "speed_error_coefficient": "4+M",
        "growth_error_coefficient": "6+M",
        "trace_growth_coefficient": str(rate),
        "strict_logarithmic_threshold": str(1 / rate),
        "fixed_cutoff": str(fixed),
        "fixed_cutoff_coefficient_lower": str(fixed_rate_lower),
    }


def check_entropy():
    # For a_i=n_i/q, exponentiate -q times (5) to remove all logarithms.
    q = 12
    width = 5
    tested = 0
    equal = 0
    for row in combinations_with_replacement(range(q + 1), width):
        power = 1
        for n in row:
            power *= n**n  # Python uses 0**0 = 1, the continuous convention.
        remainder = sum(row) % q
        bound = q**(sum(row) - remainder) * remainder**remainder
        assert power <= bound
        assert (power == bound) == (sum(0 < n < q for n in row) <= 1)
        equal += power == bound
        tested += 1

    # Enclose 1/e strictly by the even and odd alternating partial sums.
    lower = sum(F((-1)**j, factorial(j)) for j in range(14))
    upper = lower + F(1, factorial(14))
    assert F(36787944, 10**8) < lower < upper < F(36787945, 10**8)
    return {
        "grid_denominator": q,
        "list_length": width,
        "lists_checked": tested,
        "equality_cases": equal,
        "crossing_cost_strict_lower": "1/e",
        "reciprocal_e_enclosure": ["0.36787944", "0.36787945"],
    }


def main():
    if not __debug__:
        raise RuntimeError("Run without -O so that all assertions are checked.")
    print(json.dumps({
        "scope": "Scalar bounds and finite entropy examples only",
        "transport": check_transport(),
        "entropy": check_entropy(),
    }, indent=2))


if __name__ == "__main__":
    main()
